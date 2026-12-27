import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136349911810076) (lf 57349) (lf 57349)) (lf 3288703013) (lf 7315628109) (lf 69827243663455)) (node (node (lf 112710479126669) (lf 15436513332) (lf 112710479126669) (lf 112710479126669)) (lf 3691421747) (lf 6241869853) (lf 3326245)) (node (node (lf 837756402579759250) (lf 16108052592) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021021) (lf 132506789404901) (lf 3293515)) (node (lf 1368227) (lf 5167980613) (lf 111225898279995991999184976) (lf 3539321))) (node (node (node (lf 4630585349) (lf 139648580960286) (lf 4630585349) (lf 4630585349)) (lf 15906218125) (lf 14027448519) (lf 70927023743041)) (node (node (lf 18143082831881) (lf 17046683702) (lf 18143082831881) (lf 18143082831881)) (lf 101167217918116) (lf 1144036915530023070) (lf 3457325)) (node (lf 1302559) (lf 69823350956091) (lf 136905372803273) (lf 3490135)) (node (lf 125905424130181) (lf 127007486189767) (lf 1007715) (lf 9663963152))) (node (node (node (lf 13355786375) (lf 1884195) (lf 13355786375) (lf 13355786375)) (lf 16040583343) (lf 132505178595529) (lf 3547567)) (node (node (lf 237593) (lf 1884227) (lf 237593) (lf 237593)) (lf 136902151184537) (lf 13134568226422340206660) (lf 3244349)) (node (lf 1318945) (lf 140200686117051) (lf 62129722466349) (lf 3375461)) (node (lf 1384489) (lf 12101532530700077006856) (lf 17114783975) (lf 86871619387416))) (node (node (node (lf 79791760533807327459983364) (lf 11274838056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 106114751783081) (lf 22952001606) (lf 3490073)) (node (node (lf 119309428007063) (lf 136352864600136) (lf 119309428007063) (lf 119309428007063)) (lf 12550824091) (lf 8781695141208057757862) (lf 3342661)) (node (lf 106113677910169) (lf 11806492703664571285536) (lf 69826572574767) (lf 3375473)) (node (lf 8560081976655523119240) (lf 745551) (lf 8523833403) (lf 16912678936)))) (node (node (node (node (lf 9518817198302440767492) (lf 92369580261406) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234853) (lf 14027432077) (lf 14093889002893577404478)) (node (node (lf 918828892453707908) (lf 16912908340) (lf 918828892453707908) (lf 918828892453707908)) (lf 92484965266054652776169490) (lf 8523604059) (lf 3309863)) (node (node (lf 981886983952621714) (lf 2064619) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557073053) (lf 136905372803303) (lf 3211601)) (node (lf 29140078370853) (lf 6778626117) (lf 111225898279994892218925104) (lf 3342715))) (node (node (node (lf 9463472261) (lf 12080930868) (lf 9463472261) (lf 9463472261)) (lf 7449485359) (lf 16040714439) (lf 3162371)) (node (node (lf 6493974569610265067656) (lf 125357211287616) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 170428463505458) (lf 14899937488) (lf 3375413)) (node (lf 122606352326811) (lf 69823350956079) (lf 9150666052579048063144) (lf 3342685)) (node (lf 8412490009117514285188) (lf 1035937878814244998) (lf 2056439) (lf 9664118800))) (node (node (node (lf 13355901063) (lf 1925283) (lf 13355901063) (lf 13355901063)) (lf 26941189333009) (lf 132505178579145) (lf 3178765)) (node (node (lf 434205) (lf 16107044931) (lf 434205) (lf 434205)) (lf 1116998273120764056) (lf 13134568226422339960868) (lf 3211583)) (node (lf 35736342749201) (lf 140200551866527) (lf 132507057823949) (lf 3539301)) (node (lf 10920940892388331929636) (lf 119311039013001) (lf 25233981561) (lf 98966247473176))) (node (node (node (lf 110512261111943) (lf 15436415016) (lf 110512261111943) (lf 110512261111943)) (lf 132504104607919) (lf 16711885001) (lf 3440927)) (node (node (lf 972878684850667656) (lf 15301697636) (lf 972878684850667656) (lf 972878684850667656)) (lf 35738222026781) (lf 1908841) (lf 3260743)) (node (lf 106113677893785) (lf 869299194305052832) (lf 132507192058063) (lf 3482023)) (node (lf 385069) (lf 12175328519692063703106) (lf 16980599003) (lf 10940022812)))) (node (node (node (node (lf 1597573) (lf 10603749406) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 1062963875027648652) (lf 1148555360443678942)) (node (node (lf 9961593097067841052678) (lf 1597494) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 837768498751226002) (lf 8523603999) (lf 3457321)) (node (node (lf 4093911069) (lf 16913399920) (lf 4093911069) (lf 4093911069)) (lf 139100905971885) (lf 136904835915945) (lf 3391829)) (node (lf 55528894341157) (lf 125907840344261) (lf 132507057856721) (lf 3408255))) (node (node (node (lf 13221601413) (lf 12886237248) (lf 13221601413) (lf 13221601413)) (lf 11879702695) (lf 1712209) (lf 3252619)) (node (node (lf 1204243) (lf 131954281152576) (lf 1204243) (lf 1204243)) (lf 106115288703145) (lf 122060287901856) (lf 3522869)) (node (lf 122606218076303) (lf 69823216705567) (lf 876643) (lf 3277151)) (node (lf 10846892702916925472774) (lf 40136939708425) (lf 2056419) (lf 125353990062096))) (node (node (node (lf 22541666164743) (lf 16644333688) (lf 22541666164743) (lf 22541666164743)) (lf 26941055115281) (lf 14027399313) (lf 3178773)) (node (node (lf 87421443301511) (lf 2064451) (lf 87421443301511) (lf 87421443301511)) (lf 4094124083) (lf 1062977070778040484) (lf 3375425)) (node (lf 10625473221738958618640) (lf 1144019321196232862) (lf 132507057627309) (lf 3309933)) (node (lf 97318121824421) (lf 8560262138234951729288) (lf 136905775325369) (lf 13087473688))) (node (node (node (lf 92919001391241) (lf 16912810024) (lf 92919001391241) (lf 92919001391241)) (lf 106114751766673) (lf 136354006106264) (lf 3211553)) (node (node (lf 32437673631771) (lf 16913301604) (lf 32437673631771) (lf 32437673631771)) (lf 11658630518499585720348) (lf 66527500738633) (lf 3408201)) (node (lf 10805780625) (lf 565315) (lf 132507191861423) (lf 3391859)) (node (lf 10994736881380318609442) (lf 1794243) (lf 139105067180221) (lf 105563585773596)))) (node (node (node (node (lf 1335443) (lf 10604077086) (lf 1335443) (lf 1335443)) (lf 11611185293) (lf 7449862223) (lf 1148553160883421374)) (node (node (lf 96217938911367) (lf 876598) (lf 96217938911367) (lf 96217938911367)) (lf 1387141674136125476) (lf 17114587343) (lf 3244331)) (node (node (lf 87971467575436) (lf 17047715966) (lf 87971467575436) (lf 87971467575436)) (lf 9298023808194401697964) (lf 132506789388457) (lf 3359063)) (node (lf 99517413531813) (lf 1630279) (lf 8892402629997261095088) (lf 3342721))) (node (node (node (lf 4764803079) (lf 13422362659) (lf 4764803079) (lf 4764803079)) (lf 12819226791) (lf 62127843385361) (lf 3350935)) (node (node (lf 945853788618670227) (lf 13422362691) (lf 945853788618670227) (lf 945853788618670227)) (lf 136901614280873) (lf 15504023779) (lf 3506487)) (node (lf 8191210140627843104918) (lf 96111964126363120197550110) (lf 2056427) (lf 3195235)) (node (lf 127004935774343) (lf 12101424440460528091144) (lf 1859763) (lf 136349106503696))) (node (node (node (lf 40133852274697) (lf 17046986878) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446953) (lf 119860928987282) (lf 3375385)) (node (node (lf 2214797321) (lf 125357748158536) (lf 2214797321) (lf 2214797321)) (lf 12819341499) (lf 128108608413863) (lf 3522881)) (node (lf 88521357631633) (lf 11806492703664705601584) (lf 9298240007368015970476) (lf 3260783)) (node (lf 101716168319113) (lf 630851) (lf 136905708208312) (lf 10201423896))) (node (node (node (lf 7379454313395251101828) (lf 12080144436) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132503030800529) (lf 8255168603) (lf 3195173)) (node (node (lf 102815008792731) (lf 16644882552) (lf 102815008792731) (lf 102815008792731)) (lf 106115557187741) (lf 66528037642281) (lf 3539273)) (node (lf 319523) (lf 1630403) (lf 8855513644349823500462) (lf 3424633)) (node (lf 1925293) (lf 6241787981) (lf 139105000063164) (lf 125354795368476))))) (node (node (node (node (node (lf 548869) (lf 16912711708) (lf 548869) (lf 548869)) (lf 4094042157) (lf 6241755149) (lf 69827243532351)) (node (node (lf 95118293049477) (lf 12080472116) (lf 95118293049477) (lf 95118293049477)) (lf 3959857203) (lf 6241755165) (lf 3211559)) (node (node (lf 981871590655615122) (lf 16643981419) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557138605) (lf 136904835916005) (lf 3342667)) (node (lf 1466531) (lf 6778593349) (lf 111225898279995991999184944) (lf 3187075))) (node (node (node (lf 303109) (lf 11274616867) (lf 303109) (lf 303109)) (lf 1433647) (lf 14966989007) (lf 70926621089857)) (node (node (lf 82209907356971112272592904) (lf 12885450816) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 103366241173668) (lf 14967054545) (lf 3457327)) (node (lf 52231030448159) (lf 35738356211759) (lf 136905372803241) (lf 3539287)) (node (lf 125906229502117) (lf 127007083520135) (lf 1007667) (lf 10939924496))) (node (node (node (lf 11208351879) (lf 1884323) (lf 11208351879) (lf 11208351879)) (lf 16040452239) (lf 16174948559) (lf 3383707)) (node (node (lf 204805) (lf 1884355) (lf 204805) (lf 204805)) (lf 136901614182553) (lf 13134568226422340206628) (lf 3277117)) (node (lf 35736342749213) (lf 106115691307167) (lf 13429734148749316948012) (lf 3391845)) (node (lf 22542605918217) (lf 114912455614661) (lf 2039929) (lf 10200834072))) (node (node (node (lf 110510650499207) (lf 13087604776) (lf 110510650499207) (lf 110510650499207)) (lf 97318524493969) (lf 2801758) (lf 3522841)) (node (node (lf 828750302635278472) (lf 16913072200) (lf 828750302635278472) (lf 828750302635278472)) (lf 16845856923) (lf 9076843046387410583718) (lf 3162439)) (node (lf 10805829785) (lf 7121298999747529801888) (lf 13503521126143666798638) (lf 3408241)) (node (lf 8560118005452542083208) (lf 876623) (lf 8255135803) (lf 139648178307096)))) (node (node (node (node (lf 1106053) (lf 98966650126366) (lf 1106053) (lf 1106053)) (lf 4094009357) (lf 15906480325) (lf 14093889002893577273406)) (node (node (lf 1171471) (lf 139650057355316) (lf 1171471) (lf 1171471)) (lf 12550840499) (lf 6376087583) (lf 3326247)) (node (node (lf 1286173) (lf 17046683755) (lf 1286173) (lf 1286173)) (lf 139101174472877) (lf 132506789404873) (lf 3260753)) (node (lf 55528357437477) (lf 5167947781) (lf 132507192107241) (lf 3416479))) (node (node (node (lf 11074084997) (lf 442403) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 16040845519) (lf 3187075)) (node (node (lf 7674638256168252850316) (lf 15436611648) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 170427993702438) (lf 122060287901856) (lf 3391797)) (node (lf 87421577519247) (lf 69823350956063) (lf 8855486620552901755048) (lf 3162463)) (node (lf 1368103) (lf 1035941177349128326) (lf 2023651) (lf 105562780467216))) (node (node (node (lf 13356032135) (lf 16107044899) (lf 13356032135) (lf 13356032135)) (lf 62125695688745) (lf 16174948557) (lf 3211535)) (node (node (lf 434181) (lf 16107724912) (lf 434181) (lf 434181)) (lf 1116994424494424216) (lf 130307766132963) (lf 3277119)) (node (lf 35736342732825) (lf 140200551768223) (lf 132507057823917) (lf 3342697)) (node (lf 10920940888539839889416) (lf 8560262142083443769540) (lf 25233924200) (lf 10200989720))) (node (node (node (lf 92919001325701) (lf 11275165736) (lf 92919001325701) (lf 92919001325701)) (lf 132503030849681) (lf 14564270233) (lf 3490079)) (node (node (lf 7969822190145161576584) (lf 15772450916) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35738221977645) (lf 66528037642341) (lf 3293511)) (node (lf 10805813401) (lf 869299194036617376) (lf 132507192058031) (lf 3506545)) (node (lf 876589) (lf 1695949) (lf 16980598971) (lf 92369446043676)))) (node (node (node (node (lf 1204359) (lf 109961766567966) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 6376005711) (lf 1148555360443678910)) (node (node (lf 9961593105864873598982) (lf 13422362678) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1482805) (lf 12913288357382577569822) (lf 3522857)) (node (node (lf 6241394717) (lf 139654083887216) (lf 6241394717) (lf 6241394717)) (lf 139100905971869) (lf 128108608430249) (lf 3473749)) (node (lf 88253503491431971867082756) (lf 125907571875973) (lf 132507057856689) (lf 3441023))) (node (node (node (lf 13221798021) (lf 548899) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 62127843434569) (lf 3260675)) (node (node (lf 417811) (lf 136352327729216) (lf 417811) (lf 417811)) (lf 106115288703129) (lf 14497218720) (lf 3359031)) (node (lf 122608365592731) (lf 34638307647519) (lf 1007723) (lf 3318163)) (node (lf 10846928735012479320070) (lf 44535120453641) (lf 2056403) (lf 15436218384))) (node (node (node (lf 40133852209159) (lf 2064419) (lf 40133852209159) (lf 40133852209159)) (lf 62125695672361) (lf 16174948497) (lf 3195157)) (node (node (lf 83573018345606) (lf 2064579) (lf 83573018345606) (lf 83573018345606)) (lf 8254890043) (lf 1044961022799544484) (lf 3408193)) (node (lf 10625612834976808796184) (lf 1581121) (lf 139104127590605) (lf 3342701)) (node (lf 101716168335525) (lf 8560262142083443769480) (lf 136904835801273) (lf 109961363914776))) (node (node (node (lf 110511187435657) (lf 139649252048936) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607917) (lf 1794139) (lf 3293473)) (node (node (lf 50029859676187) (lf 139653278580836) (lf 50029859676187) (lf 50029859676187)) (lf 11658630518499585654812) (lf 66527500738601) (lf 3424585)) (node (lf 12953329817) (lf 581699) (lf 140203773452495) (lf 3252619)) (node (lf 1433773) (lf 1053962173398220994) (lf 16980590828) (lf 10469531676)))) (node (node (node (node (lf 1597587) (lf 131951999451166) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 6375989263) (lf 9408965512754617893054)) (node (node (lf 113810124955783) (lf 16107044918) (lf 113810124955783) (lf 113810124955783)) (lf 103916265447589) (lf 14966972575) (lf 3260715)) (node (lf 103364831715482) (lf 9298023808194401632412) (lf 136904835899593) (lf 3408215)) (node (lf 125905692598437) (lf 5302198343) (lf 1085498367919390896) (lf 83572547584016))) (node (node (node (lf 4765048839) (lf 13423108168) (lf 4765048839) (lf 4765048839)) (lf 11745419407) (lf 12396576851988690042896) (lf 3416479)) (node (node (lf 204819) (lf 13423370312) (lf 204819) (lf 204819)) (lf 136901614280857) (lf 1876069) (lf 3522871)) (node (lf 8191210140627843104910) (lf 96114251527134608856825886) (lf 1941613) (lf 3228003)) (node (lf 127005338427527) (lf 99135754491495030974873608) (lf 1126035161941164210) (lf 16912613392))) (node (node (node (lf 40134926016521) (lf 98967321215016) (lf 40134926016521) (lf 40134926016521)) (lf 62125695639569) (lf 761925) (lf 3408153)) (node (node (lf 153933775577096) (lf 15436677192) (lf 153933775577096) (lf 153933775577096)) (lf 12685107355) (lf 131407143297191) (lf 3547567)) (node (lf 106113677910173) (lf 11806492703664705601568) (lf 9298226494919463764140) (lf 3285391)) (node (lf 128104447385737) (lf 745549) (lf 136904768684216) (lf 15771828248))) (node (node (node (lf 9887797121271134789636) (lf 13087703092) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 132504104607889) (lf 14967070875) (lf 3227941)) (node (node (lf 120407194837147) (lf 2064614) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472891) (lf 62129453998121) (lf 3162443)) (node (lf 417827) (lf 1728707) (lf 9372026984762365821102) (lf 3449251)) (node (lf 1532079) (lf 6241755205) (lf 16980476092) (lf 15436316700))))) (node (node (node (node (node (lf 155655) (lf 139648446742556) (lf 155655) (lf 155655)) (lf 7315267629) (lf 14027432133) (lf 69826438225983)) (node (node (lf 112710479093893) (lf 131953475846196) (lf 112710479093893) (lf 112710479093893)) (lf 3959873587) (lf 1567303803656044572) (lf 3227943)) (node (node (lf 981886983952629915) (lf 16644923512) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557138589) (lf 128108608659657) (lf 3359055)) (node (lf 1859747) (lf 4899512325) (lf 111225344864161882050265136) (lf 3219847))) (node (node (node (lf 565253) (lf 11275624488) (lf 565253) (lf 565253)) (lf 3288719399) (lf 16040730831) (lf 1729453183866962032)) (node (node (lf 82209907429028706310520840) (lf 13087801408) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 103366442524836) (lf 14966988961) (lf 3178801)) (node (lf 10551960982613844549658) (lf 35738356211743) (lf 132506789159081) (lf 3178845)) (node (lf 125906229436549) (lf 127007486173319) (lf 811059) (lf 92368640737296))) (node (node (node (lf 13355835527) (lf 1925155) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 14027448465) (lf 3178761)) (node (node (lf 434201) (lf 876611) (lf 434201) (lf 434201)) (lf 864792845361676440) (lf 13134550210374361710628) (lf 3326269)) (node (lf 18144022437905) (lf 140200686117039) (lf 13429720636300764741676) (lf 3457381)) (node (lf 26940786663433) (lf 128106595131529) (lf 206716776947816) (lf 10939990040))) (node (node (node (lf 92919001325703) (lf 109962437656616) (lf 92919001325703) (lf 92919001325703)) (lf 132503030849705) (lf 2801734) (lf 3277083)) (node (node (lf 972865490711134344) (lf 139651399532616) (lf 972865490711134344) (lf 972865490711134344)) (lf 1548349) (lf 9076870068535266164902) (lf 3211591)) (node (lf 10805829777) (lf 869299194305118384) (lf 13503584176538449985582) (lf 3441009)) (node (lf 8560118009301034123400) (lf 745539) (lf 13946306040904549089338) (lf 86871887822876)))) (node (node (node (node (lf 1204357) (lf 10603642910) (lf 1204357) (lf 1204357)) (lf 7315365933) (lf 13758931085) (lf 14093889002892771967038)) (node (node (lf 17043571204103) (lf 12885426230) (lf 17043571204103) (lf 17043571204103)) (lf 12148170899) (lf 8523604047) (lf 3375401)) (node (node (lf 4093878299) (lf 17047576702) (lf 4093878299) (lf 4093878299)) (lf 139101174472861) (lf 132506789404841) (lf 3342673)) (node (lf 55528894308389) (lf 6778560517) (lf 132507192107217) (lf 3359103))) (node (node (node (lf 13221568645) (lf 1335350) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 16040714383) (lf 3195139)) (node (node (lf 7674638256168252850312) (lf 12885778496) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 170428463505446) (lf 14899937440) (lf 3473717)) (node (lf 122606218076311) (lf 34638576148511) (lf 893035) (lf 3211615)) (node (lf 30239724216359) (lf 1646665) (lf 2023635) (lf 9664225296))) (node (node (node (lf 1122313) (lf 16107462768) (lf 1122313) (lf 1122313)) (lf 62126769446959) (lf 14027432081) (lf 3244303)) (node (node (lf 10182836931263069306884) (lf 16643981379) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 1116998273120665752) (lf 130307766132901) (lf 3326271)) (node (lf 35736342732817) (lf 864796144299262110) (lf 139104396091597) (lf 3178861)) (node (lf 10920940892388331929608) (lf 7969930299079227113608) (lf 206716776947816) (lf 105563317338136))) (node (node (node (lf 110511187370117) (lf 131952670539816) (lf 110511187370117) (lf 110511187370117)) (lf 106114751766697) (lf 16711884953) (lf 3522847)) (node (node (lf 972878685320454280) (lf 131956697071716) (lf 972878685320454280) (lf 972878685320454280)) (lf 35738221977629) (lf 62129454227529) (lf 3342663)) (node (lf 10805813393) (lf 869298094524989600) (lf 140203907735759) (lf 3539313)) (node (lf 876591) (lf 1794253) (lf 17114816731) (lf 98966515908636)))) (node (node (node (node (lf 1335431) (lf 125354929586206) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 6375989319) (lf 1148555360443547838)) (node (node (lf 87420906365063) (lf 15301640246) (lf 87420906365063) (lf 87420906365063)) (lf 4094074931) (lf 17114587355) (lf 3162411)) (node (node (lf 51131384602653) (lf 16913465464) (lf 51131384602653) (lf 51131384602653)) (lf 139100905906333) (lf 136905372803301) (lf 3490133)) (node (lf 88255274378863047984037892) (lf 918844288368394372) (lf 1085498367919587536) (lf 3506559))) (node (node (node (lf 1105927) (lf 1335363) (lf 1105927) (lf 1105927)) (lf 11879702671) (lf 62127843418185) (lf 3293443)) (node (node (lf 10403111059) (lf 16913006656) (lf 10403111059) (lf 10403111059)) (lf 136902151184565) (lf 1859683) (lf 3408183)) (node (lf 105014031999119) (lf 69823216672815) (lf 1941739) (lf 3342687)) (node (lf 96218610196615) (lf 44535120437257) (lf 2056371) (lf 15771762704))) (node (node (node (lf 40134925950983) (lf 2064547) (lf 40134925950983) (lf 40134925950983)) (lf 62126769446957) (lf 8855378520966094717072) (lf 3227925)) (node (node (lf 86871553228934) (lf 17046683715) (lf 86871553228934) (lf 86871553228934)) (lf 8254906427) (lf 1062975421309026468) (lf 3440961)) (node (lf 10625612834976808796176) (lf 35738356162593) (lf 139104127590573) (lf 3211631)) (node (lf 101716705222823) (lf 8560262142083443753096) (lf 136905708339416) (lf 125354526933016))) (node (node (node (lf 110512261177481) (lf 12080037940) (lf 110512261177481) (lf 110512261177481)) (lf 106114751733905) (lf 6376104027) (lf 3326241)) (node (node (lf 10404368998033204142098) (lf 1884267) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11658617006051033448476) (lf 57731139051561) (lf 3457353)) (node (lf 1335331) (lf 811075) (lf 140203773452463) (lf 3375481)) (node (lf 1417379) (lf 1679437) (lf 139105000063164) (lf 13087506460)))) (node (node (node (node (lf 873787397950718084) (lf 136350046027806) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992653) (lf 7449731087) (lf 70927023808625)) (node (node (lf 113811198828687) (lf 16643981366) (lf 113811198828687) (lf 113811198828687)) (lf 846777897163571364) (lf 17114587295) (lf 3309867)) (node (lf 103364630364300) (lf 1564735) (lf 136904835899561) (lf 3424599)) (node (lf 99517145063557) (lf 4899528711) (lf 1085498367650955440) (lf 85771570872336))) (node (node (node (lf 10134560903) (lf 15301640227) (lf 10134560903) (lf 10134560903)) (lf 16040452263) (lf 12396716465226540220432) (lf 3449251)) (node (node (lf 237587) (lf 15301640259) (lf 237587) (lf 237587)) (lf 106115288604825) (lf 59930162520133) (lf 3359035)) (node (lf 8191210140627843072142) (lf 96114251522628260181950494) (lf 62129722662989) (lf 3309923)) (node (lf 783718705347707014) (lf 12101532526851584983048) (lf 17114800375) (lf 139647641436176))) (node (node (node (lf 40134926082057) (lf 11274731560) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446929) (lf 22817767492) (lf 3424537)) (node (node (lf 101715094462601) (lf 13422649416) (lf 101715094462601) (lf 101715094462601)) (lf 12819325107) (lf 9076870068535266394310) (lf 3178821)) (node (lf 10805829789) (lf 96718788228421268288176160) (lf 1957999) (lf 3309935)) (node (lf 6789194545579406164104) (lf 876621) (lf 2056315) (lf 131951596797976))) (node (node (node (lf 86321394720901) (lf 109963242962996) (lf 86321394720901) (lf 86321394720901)) (lf 8855301943827497320592) (lf 16846119067) (lf 3260709)) (node (node (lf 120407060603027) (lf 17047535742) (lf 120407060603027) (lf 120407060603027)) (lf 103916399665309) (lf 66527500509225) (lf 3195211)) (node (lf 811043) (lf 1859779) (lf 9372022478413690945710) (lf 3473785)) (node (lf 1053944579064430754) (lf 7315497029) (lf 2089087) (lf 10469859356))))) (node (node (node (node (node (lf 548883) (lf 10603487262) (lf 548883) (lf 548883)) (lf 3020201997) (lf 15906513101) (lf 14093889002893577404510)) (node (node (lf 918828891648401540) (lf 136351522422836) (lf 918828891648401540) (lf 918828891648401540)) (lf 3691405331) (lf 1826911) (lf 3260711)) (node (node (lf 981886983818403986) (lf 2064491) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472885) (lf 128108608659625) (lf 3178833)) (node (lf 1351717) (lf 55530236715013) (lf 111225898279995991730552880) (lf 3309947))) (node (node (node (lf 4630814725) (lf 12080021539) (lf 4630814725) (lf 4630814725)) (lf 4228259887) (lf 14966972615) (lf 1729453183866896448)) (node (node (lf 82209907429036952849072140) (lf 109964048269376) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1396149973036711974) (lf 14564335777) (lf 3277107)) (node (lf 10551960982613844549646) (lf 69823350956087) (lf 136904835670185) (lf 3277149)) (node (lf 6641602578041397330052) (lf 927851487757353094) (lf 203417839222834) (lf 98965710602256))) (node (node (node (lf 11208417415) (lf 1335403) (lf 11208417415) (lf 11208417415)) (lf 35737416622121) (lf 14027432137) (lf 3211529)) (node (node (lf 237573) (lf 1925187) (lf 237573) (lf 237573)) (lf 1116998273120764072) (lf 13134568224772871192612) (lf 3162431)) (node (lf 35736342749209) (lf 140200686117023) (lf 139104396091621) (lf 3506533)) (node (lf 10920688686960707141640) (lf 128107668971721) (lf 206716776947816) (lf 92369177608216))) (node (node (node (lf 110511187370119) (lf 125355600674856) (lf 110511187370119) (lf 110511187370119)) (lf 106114751783057) (lf 22952001606) (lf 3359007)) (node (node (lf 972878685320454294) (lf 15436906596) (lf 972878685320454294) (lf 972878685320454294)) (lf 35738222026805) (lf 9076870067985174806694) (lf 3227975)) (node (lf 12953329823) (lf 869299194305118368) (lf 140203907735783) (lf 3457393)) (node (lf 8560118009301034107016) (lf 876635) (lf 17114833147) (lf 10469269532)))) (node (node (node (node (lf 1335429) (lf 105563719991326) (lf 1335429) (lf 1335429)) (lf 90673421238059478307602444) (lf 15906480269) (lf 14093884496544365527102)) (node (node (lf 43432789811215) (lf 548918) (lf 43432789811215) (lf 43432789811215)) (lf 12550824083) (lf 6375989279) (lf 3408169)) (node (node (lf 6241361947) (lf 136355548954736) (lf 6241361947) (lf 6241361947)) (lf 103915996946589) (lf 136904835915977) (lf 3375445)) (node (lf 55528088969221) (lf 97926681079912863791333380) (lf 132507192107185) (lf 3383707))) (node (node (node (lf 11074117765) (lf 12885426211) (lf 11074117765) (lf 11074117765)) (lf 91277957943850287122137102) (lf 8781650092566125265038) (lf 3227907)) (node (node (lf 7674638256168252833928) (lf 15772155968) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1396149973036711974) (lf 14899871904) (lf 3506485)) (node (lf 105014032031887) (lf 69823216705591) (lf 909419) (lf 3244383)) (node (lf 30239321546759) (lf 44535120453701) (lf 2023603) (lf 13087408144))) (node (node (node (lf 22541129293831) (lf 16643981347) (lf 22541129293831) (lf 22541129293831)) (lf 35737416605737) (lf 16174948553) (lf 3522833)) (node (node (lf 87421443301523) (lf 16644595832) (lf 87421443301523) (lf 87421443301523)) (lf 4228358203) (lf 1062977070778040516) (lf 3350935)) (node (lf 35736342700049) (lf 1144019871287689390) (lf 139104396091565) (lf 3244397)) (node (lf 10920940892388331913224) (lf 8560226109437932765320) (lf 136905775456441) (lf 10201096216))) (node (node (node (lf 110512261111941) (lf 136350717116456) (lf 110512261111941) (lf 110512261111941)) (lf 132503030833321) (lf 136903761928345) (lf 3178785)) (node (node (lf 1269787) (lf 136354743648356) (lf 1269787) (lf 1269787)) (lf 35738221912093) (lf 62129454227497) (lf 3375433)) (node (lf 12953329821) (lf 1597507) (lf 140203907735727) (lf 3359091)) (node (lf 876603) (lf 1794255) (lf 17114816699) (lf 10469425180)))) (node (node (node (node (lf 1597575) (lf 15436333086) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 5302181903) (lf 1148555359906676926)) (node (node (lf 96217938927759) (lf 1884214) (lf 96217938927759) (lf 96217938927759)) (lf 4094074917) (lf 14967070879) (lf 3195179)) (node (node (lf 6241624093) (lf 139654620758136) (lf 6241624093) (lf 6241624093)) (lf 7084401006900703232156) (lf 132506789388489) (lf 3539285)) (node (lf 88255274414894044026257412) (lf 1026932878448541828) (lf 1085498367919587504) (lf 3539327))) (node (node (node (lf 2617319431) (lf 1597603) (lf 2617319431) (lf 2617319431)) (lf 16040468655) (lf 44535388905489) (lf 3326211)) (node (node (lf 12013756563) (lf 139650862661696) (lf 12013756563) (lf 12013756563)) (lf 101716973658265) (lf 13060772240729089523746) (lf 3473719)) (node (lf 8191075032088930599054) (lf 69823216672799) (lf 1958123) (lf 3514795)) (node (lf 127005338443943) (lf 12101532530700077023300) (lf 1859795) (lf 131951059927056))) (node (node (node (lf 22541666230281) (lf 17046683683) (lf 22541666230281) (lf 22541666230281)) (lf 35737416572945) (lf 14698569875) (lf 3326229)) (node (node (lf 1253401) (lf 17047249022) (lf 1253401) (lf 1253401)) (lf 94905178124558541550665754) (lf 1062977070777794724) (lf 3506497)) (node (lf 88521357631641) (lf 11806208975238779502624) (lf 8855504637150434525356) (lf 3244399)) (node (lf 101716705222821) (lf 647245) (lf 136905708339384) (lf 15436283928))) (node (node (node (lf 110512261243017) (lf 105565196386356) (lf 110512261243017) (lf 110512261243017)) (lf 132504104607913) (lf 8255152219) (lf 3178789)) (node (node (lf 87421711769747) (lf 16108011632) (lf 87421711769747) (lf 87421711769747)) (lf 106115557187765) (lf 66528037642313) (lf 3490121)) (node (lf 303139) (lf 1614019) (lf 131407143362735) (lf 3408249)) (node (lf 1532077) (lf 5436448837) (lf 16980590780) (lf 109961632350236)))) (node (node (node (node (lf 73733) (lf 16912728094) (lf 73733) (lf 73733)) (lf 15906349229) (lf 100949364644900102929432590) (lf 70927023808577)) (node (node (lf 783713206245908614) (lf 2064438) (lf 783713206245908614) (lf 783713206245908614)) (lf 103366442524850) (lf 140202699612319) (lf 3326251)) (node (lf 103364831715468) (lf 35738356244535) (lf 128108474212521) (lf 3473751)) (node (lf 125906229469349) (lf 12027628456416746422278) (lf 1085497268139327664) (lf 86871082516496))) (node (node (node (lf 11208302727) (lf 15302156388) (lf 11208302727) (lf 11208302727)) (lf 12819226767) (lf 14027448521) (lf 3514795)) (node (node (lf 434195) (lf 15302418532) (lf 434195) (lf 434195)) (lf 136902151184553) (lf 55531981545509) (lf 3178813)) (node (lf 8191210140077751713934) (lf 106115691405471) (lf 62129722662957) (lf 3342691)) (node (lf 1035923583015338118) (lf 12101532530700077023240) (lf 16712130791) (lf 85772107743256))) (node (node (node (lf 79790579942186610048679940) (lf 105564391079976) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 91882494649641645491191824) (lf 22952001606) (lf 3473689)) (node (node (lf 119307280507017) (lf 131954818023496) (lf 119307280507017) (lf 119307280507017)) (lf 12819325083) (lf 9076870068535266394278) (lf 3227973)) (node (lf 88521357598865) (lf 11806492703664705503264) (lf 69826572574799) (lf 3342703)) (node (lf 8560118009301034123428) (lf 647235) (lf 8523833435) (lf 136349643374616))) (node (node (node (lf 95118293082253) (lf 125356405981236) (lf 95118293082253) (lf 95118293082253)) (lf 1466419) (lf 1126021967331868826) (lf 3309861)) (node (node (lf 120409073885339) (lf 16107044971) (lf 120409073885339) (lf 120409073885339)) (lf 139100906021045) (lf 13282160193960214593576) (lf 3244363)) (node (lf 1351843) (lf 1613893) (lf 1974385) (lf 3506553)) (node (lf 1417261) (lf 5167947789) (lf 70927023595583) (lf 131951865233436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6a2f2c5330bc9 0xa9248dc143064a 0xd140fe491d833a 0x12421743418682) (w 0x8dc084849b027a 0xf3a1a2c1fb0466 0x1e2c3a1491f8a26 0x190c38c84608e87)) (q (w 0x21a230c0db0cb2 0x1e3c38c4921881a 0x1aca492c6ef1247 0x24a632c89278f1e) (w 0x7c419a81ad054d 0x18c433b8699032a 0x24314862f0c56 0x16bc2dc84de9257))) (q (q (w 0x16b42d98610925b 0x47c16d8108925f 0x248c32c49318232 0x16406d893388c6) (w 0x182c2d182a8926b 0x18f431f87930d72 0xaa231ec71d0e42 0x179c2f9463f8502)) (q (w 0x24e63c7878c926f 0x76615181d9053d 0x124449dc63d08c5 0x1a1e3ad8686927b) (w 0x24fe45982c310bd 0x24de44489371115 0x2214444854710fd 0x250e2d485f29283)))) (q (q (q (w 0x251645a8167103d 0x217a075c16301d5 0x7f24a3c2b70566 0x238219fc33f0686) (w 0x1f4a4a4c46d08d6 0x252e4a487df08d2 0x176a4a6c5e70bed 0x1e3c387494f8a4e)) (q (w 0x59c45949518e32 0x1e2c3694953903a 0x255e160893e92ab 0x24fc4ab82bd10dd) (w 0x255e22784a8927f 0x169a4acc3071299 0x21ba3b7c6430ede 0x17da4adc2b70576))) (q (q (w 0x7f24aec5e70622 0x1da438f495f8696 0x258e3c5871092c3 0x259644682bd10b9) (w 0x255435549678f96 0x1f3415f87de92ab 0x1f3249fc93f0f8e 0x25a64a387c70562)) (q (w 0x23924b5c46b114d 0x11ac409496d88d6 0x216c161888692df 0x179c2fa497192b6) (w 0x25d6193860a92e7 0x1b424bbc78f0da1 0x9b40fe4979924e 0x203c15e880892f7))))) (q (q (q (q (w 0x25fe0ab813692fb 0x12ca4c0c40f0bf1 0x11ac3fb4983889e 0x261e2a385fa930b) (w 0x251c43b82bd10b5 0x26260cf829c928f 0xfa434e87330e01 0x15bc0fe498b83e2)) (q (w 0x263e146829e931b 0xd9220bc41708bd 0x15bc2cb499184ee 0x265618385f69327) (w 0x1a7e0f886390d3d 0x265e355878b0eed 0xc1c0cc834106c9 0x266e2d284c49333))) (q (q (w 0x7f24cec3130bed 0xadc42e499f8bd6 0x10141e949a190ea 0x8440fe49a387a2) (w 0x269e3c586aa934b 0x233e42888cf0039 0x17ea4d4c2c31139 0x13ac3ea49ab8a9a)) (q (w 0x25dc3c649ad8fba 0x1c5639b871492ef 0x175a4d7c5bd0bad 0x5cc43b49b18572) (w 0x5fc0c081e29367 0x26de29d85fa936b 0x1de636a877b0ef1 0x26ee1af89b98b8e)))) (q (q (q (w 0x7c24dec21503f9 0x16f42ec469d8d3a 0x58c24e84b0937f 0x144c0dc81e49383) (w 0x271620585949387 0x271e22b80fd08fd 0x167a4e4c2770b39 0x118a4e5c54f04de)) (q (w 0x1ad2321c6430e32 0xa0435582a90c76 0x5a4186836c8d57 0x1ce03980e4939b) (w 0x273e3e582bb10e9 0x1c8a4e8c327054d 0x274e35d84670c82 0x1e4e3c9877b0e39))) (q (q (w 0x15624eac5e70c21 0x275e26784d30436 0x276617f831103f9 0x1bc24edc7730dfd) (w 0x133a4eec7110f16 0x154c26849df8aa6 0x278e14082a693c3 0x2796180831503f9)) (q (w 0xd3a4f3c19f09a1 0x4de09e813705be 0x2e21a7c6390c6d 0x1c4422e40b9851a) (w 0x1cdc39046378c76 0x72231dc6b90c73 0x1c862778711831a 0x16ea4f4c32713c5)))))) (q (q (q (q (q (w 0x13d426249eb8bd2 0xe0c45349ed831a 0x15441f949ef9152 0xde42ce85970842) (w 0x167410a859493e3 0x27d62ca855b13e7 0x75611881d50379 0xaaa4fbc5ef03f9)) (q (w 0x1cdc37b463b8c76 0x198e32086628def 0xdb41b58309067d 0xe0c22e49f982b6) (w 0x27f606087ec93f7 0x18be318862f0011 0x18c611c823106d1 0x165c2ce84070ab5))) (q (q (w 0x17427a83bc93ff 0x21f41c1887e9403 0x22541c188929407 0x1a4e3208692940b) (w 0x7f235dc6410d75 0x19043584a07836e 0x1a6634c81f08d63 0xfa2504c4f511d9)) (q (w 0xbdc0fe46ff8dfe 0xc3c17e81fc9417 0x1d9e3b4876685fb 0x28361c184ed076d) (w 0x283e0c081d50b39 0x127c508c0fb08fd 0x1d0c378449f8bda 0x1c8612c87209427)))) (q (q (q (w 0x1db250ac0c10fed 0x190636c85890c82 0x1bd250bc217053d 0x3144fe4a198ed2) (w 0x287605b82909437 0xd7a50fc27f0545 0x155426846d58daa 0x18ac31480089443)) (q (w 0x18ae19b82ac8c53 0x1192348c7690d21 0x28961408a238c76 0x19724fbc53913ed) (w 0xc94156465d8ef6 0x28a62f38612944f 0xab20eac18103a9 0x1c642324a2b863a))) (q (q (w 0x28be182829e945b 0x283230dc3490c35 0x1e3c3464a0d8dde 0x24f2359c6b31463) (w 0x3ec08d4a33866e 0x28de19289e2946b 0x186a51cc2db0631 0x1dc076461b8bde)) (q (w 0x28f612e835c9477 0x1752505c3031415 0x11a41d34a3f88da 0x1864520c4270baa) (w 0xde40c081bd0472 0x5042574a438096 0x2224512889e948b 0x291e1cc81ab0bce))))) (q (q (q (q (w 0x1842524c4690ba9 0x290c4d88a471482 0xde426d85bf09b2 0x16fc5244a418096) (w 0x291e2df85d49487 0x732512c3991449 0x1a34525c25909f6 0x28b42ce878f1226)) (q (w 0xad445b83a70842 0x21cc2eb823100ba 0x289444589b1037a 0x23941bc83990302) (w 0x12c3f188a11486 0x136c51f8a410356 0x160a26cc5bf09b2 0x1e3c3a04a258a76))) (q (q (w 0x1244195860a945b 0x290e06087ee9483 0x2b2526c4911019 0x3cc4c54a4f812e) (w 0x28b43c640f181e2 0x16fc28485d681e7 0x140c25c84e28f1b 0x15d40fe4a2d8b7e)) (q (w 0x27764ee83c094a3 0x294e1b682110549 0x1c6252ac491122d 0x24245054a319462) (w 0xc240fe4a0b860e 0x127430a42f985f2 0x1bd44b0846494af 0x2586214857a8deb)))) (q (q (q (w 0xef252cc6f50779 0x27bc52c4a5b924a 0x1dec3b24a5d875a 0x297e3b085868ecb) (w 0x1172530c4470965 0x124440f4a6392a2 0x1da43a24a659232 0x1bce3b286f28e8b)) (q (w 0x1d962fb85b5053d 0x299e0d5839909c5 0x118c534c9230ee9 0x1e4c2314a6b8b8a) (w 0x29b607c811a8f27 0x17d2537c4fd11b5 0x8cc4d24a718a8e 0x29ce02084e2934b))) (q (q (w 0xa7c152828b1349 0x12445354a7586da 0x29e62dc829c94ef 0xf0253dc5c109c5) (w 0x16e41504a7d8872 0x2a0620384b294ff 0x145c541c44f0b39 0xd3e1a78008950b)) (q (w 0xf02543c5c109bd 0x13cc4764a8980b6 0x11440564a8b89f2 0x2a3e0d282a0951b) (w 0x19a422e810f0249 0x1c743c7877b0e1e 0x43e1c184630e32 0x352334ca170541))))))) (q (q (q (q (q (q (w 0x17da38cc00d0016 0x1dee2ec871d8b52 0x47a36cc6db0db1 0x50c0874a17805e) (w 0x12443c98a409523 0x2a5612b87b89527 0x244254bc9f70c25 0xf4a54cc7bb04b6)) (q (w 0xdaa54dc44f0a16 0x29da54ec167067e 0x121c2564a778c3a 0xc2c17d81fc953f) (w 0x2a8e25c84dc9543 0x19b2492c925077d 0xe8c54d466d8db6 0x17243bc835e9537))) (q (q (w 0x2a9e30f832b154b 0x186430a856f13ed 0xfa44ed86de9553 0x188c48946df871e) (w 0x188c48849db8c3e 0x13f427c88de9557 0x186c4af8aa8955b 0xdb230dc5c10ace)) (q (w 0x13524afc30304e6 0x1852557c5f30b62 0x2ac64fb81fd0692 0x29d42da85350be9) (w 0x29d61838367053e 0x1862559c61d1231 0x23c230bc6170b52 0x35230cc8e30706)))) (q (q (q (w 0x8640d44ab5851a 0xc44904ab7805e 0x2ade0bf8ab69243 0x15f2148c1830521) (w 0xde41d5457d8a6e 0x15e629b85788757 0x11621d3c379074d 0xddc1cb437b86f6)) (q (w 0xe561bb8394872f 0x6fa0dec1810379 0xde41d441bf8302 0x116629b857a8753) (w 0x15622abc5350aad 0x14d42ad45598a6a 0x6a60bf81a88ab7 0x28720d3c17f034d))) (q (q (w 0x5fc4d2457b85c2 0x258629b8960934b 0x150a2a2c52d0a89 0x5e40d945438a5a) (w 0x6c60bc81b08367 0xe3a144c17b0511 0xdcc1cf438f86e2 0x64e0bb8192873f)) (q (w 0x158a2b2c52f0ac9 0x14c425b45638a5e 0x6560bb8194896f 0x270a0cbc177032d) (w 0x7e44f849c380d2 0x105e246841683f3 0x26621a2c2350689 0x5dc495499982fe))))) (q (q (q (q (w 0x18d631a80089257 0x22316c62d0011 0x1a540f840098c66 0x1a5634b81f08c67) (w 0x83a0f8c69b03e1 0x1a8c117420f8d42 0xa263538288845f 0xfa216bc6bd05ad)) (q (w 0x1bf41f446978df6 0x1a8638083e88d37 0x107a1f4c70307d1 0x1cec25b441f8e0a) (w 0x1a9e39f84b68d47 0x12da35ec739096d 0x1dc42d344b78e7a 0x1bee3c485e48b4f))) (q (q (w 0x199a2f2c7870bc9 0x1e3c16b46678f1e 0x107e3c7841e85af 0x83a2d3c78b0b4d) (w 0x1da4117420f8ed2 0x198639b8660845f 0x193a335c7370cd5 0x1e0c363464f8db6)) (q (w 0x1b6e3c186e28d8f 0x18ca371c7830e55 0x1e0c34b46338f06 0x194e3c286528d2f) (w 0x18b233cc7850cf1 0x1e1434a462d8f0a 0x1a6e3c2869a8d2b 0x195235ec7850d79)))) (q (q (q (w 0x1dcc33d46558ee6 0x1a163b986848cf7 0x1a8a373c7730dcd 0x1d6c33e46a38ee6) (w 0x1bf63ad87588cfb 0x1c2a374c75b0dd1 0x1d6c00447018eb6 0x7c63ad81f08013)) (q (w 0x1baa339c7330ce5 0x1ccc31a46eb8e66 0x1a8639986a08c6b 0x1a02366c6cf0d99) (w 0x1b3c34546818d9e 0x195e36786568d17 0x19d2362c6cf0d89 0xddc00e46758d9e))) (q (q (w 0xdbe1b7801c86ef 0x721bcc3790039 0xfc400e437d86fa 0x1b3e431801c87e3) (w 0x72381c8bf0039 0x229400e47059176 0x1cae469801c8e17 0x72399c8d70039)) (q (w 0x224400e47379196 0x1cee461801c8e73 0x7239ec7d10039 0x1ebc00e473f90f6) (w 0x763fa801c8eb3 0xfca00dc01b07e5 0x441f9475b906e 0x5e00b83f28023)))))) (q (q (q (q (q (w 0x15ea1f9c8490eb5 0x20d41b7457b8306 0xdf60c2837c86df 0x12da353c17d0d4d) (w 0x5f435e44b782fa 0x1a8e0be86a28d7b 0x1c0a367c8250d9d 0x20ec3824703907e)) (q (w 0x1c2e418870a8e0b 0x1cca395c8550e55 0x213439b473390b2 0x1ce641687388e6f) (w 0x1cf239dc8430e75 0x20a439f473d8f8a 0x1d663d187588e7f 0xd1200ec7e90039))) (q (q (w 0xac44cc43458026 0x1da64dc83608eb7 0xc9431f897906ad 0x1dce0c684c88ee3) (w 0x1e0e0c6899b0531 0x200a033c0671535 0x13cc46c478585da 0xac0d4478789fa)) (q (w 0x1e0a3c4c2a10cd2 0x233a3c1c9a70e86 0x241400880170036 0x113c1c983d48f17) (w 0xc94154478f8a2e 0x1ebe35d82a88f47 0x167c2f5826f062d 0x14642a385fb0be6)))) (q (q (q (w 0xa2c2a5831a8fa3 0x29fc15282a109a2 0x165218dc519033e 0x5a3fac5490896) (w 0x17da41bc4950932 0xd6a424c557043e 0xf4a431c5c70ef2 0x165a43dc44f0a4a)) (q (w 0x9041a648918ace 0xd362f389d50c2a 0x2296247848b0d41 0x22ee479838311c9) (w 0x22fe19583251141 0x226c461c2810f45 0x9744dd48cb910a 0x26e448d48d38c46))) (q (q (w 0x2214275887e91af 0x23cc2758912920b 0x2254275889a92f3 0x239427888f29333) (w 0x205427888129337 0x13ac27b88d89373 0x225427888929377 0x287630f891893e3)) (q (w 0x2ae647884eb1221 0x17ca55dc4eb11ed 0x110c25448499092 0x13c443f4abd8932) (w 0x13c44714abf90fa 0xbb43b84ac191e2 0x1dc63bc85c885db 0xa943bccab7023d))))) (q (q (q (q (w 0x17dc10a899e9587 0x179c30a499f8bf6 0x2b1e145829e958b 0x99e138826703f9) (w 0x9c6296852f0b05 0x2b260bc81770391 0x1d4635087510a89 0x23ba565c2870551)) (q (w 0x17da566c4f909de 0x7c43614acf8bd6 0x6c38542f585ea 0xf02361c011002e) (w 0xaaa568c05d0706 0x5c3994ad3835e 0x182a56ac90d0022 0x19b409243318662))) (q (q (w 0x65c31a867e95af 0x2b6e1b8845c95b3 0x1a9256ec2cd0549 0x287a319c25f0c66) (w 0x14c42614adf830e 0x14dc11e89d895c3 0x8941564ae38302 0x61c56e4ae5844e)) (q (w 0xc1c182880295cf 0x2bae16a833a95d3 0x1322576c5670b39 0x18ba577c3fb0802) (w 0x1822578c6ff0176 0x16d42fb43398672 0x2bd61838af38546 0x181e299852f0c0d)))) (q (q (q (w 0x241c45689591215 0x2be62d284c095ef 0x17ca57dc4010981 0x14b45704afd8a76) (w 0x2bfe019837695c3 0x1c0a580c05101b5 0x1c0e008801b002e 0x282a581c6f70efd)) (q (w 0x2b72582c30710aa 0x5fc57f4b078ef2 0x1b0e45786c295ff 0x18da584c1870991) (w 0x9ec4894b0b87ee 0x14c42604b0d8f7a 0x17843044b0f8a5a 0x2c4e2b689d49623))) (q (q (w 0x2c56188854f12e5 0x1a7258bc27f053d 0x17e258cc247049e 0x28641e04b1b8bd6) (w 0xd0454b4b1d8cbe 0x1e2a54bc27304d2 0x8f40fe4b1f8bd2 0x16c42f584e309ba)) (q (w 0x2c862fd85f70a9e 0x2c8e22084490f15 0x1392592c9ab0f15 0x153c2fa4b278ad6) (w 0x2bfa594c1fd13b2 0x5c39c4b2b802e 0x36c49482ac965b 0x2cbe1898af29253)))))))) (q (q (q (q (q (q (q (w 0x2436486801b15a9 0x282256ac3131355 0x9a40fe4a0989f6 0x5fc14e426984e6) (w 0x2c541a04b318306 0x1fa41828b30962b 0x6c00b87369667 0x249c15447379202)) (q (w 0xe5c1e84b358da2 0x27ac1f949a39346 0xfce1be83790306 0x138c26e823d0379) (w 0x197632e86d493d7 0x1b5613580970155 0x2cde2b7834b0c25 0x116259cc5bd0ba9))) (q (q (w 0x61c0f04b3b884a 0x1d1c38a845c967b 0x2cfe19281268e8f 0x1c2a5a0c1bf03c1) (w 0x2b4057809500fa 0x2d160c382a09687 0xdcc1b883b71171 0x137426c84de968f)) (q (w 0x2d262de85fd09b3 0x2d2e24d843f0961 0x3b2045c08b0159 0xc0c5294b4d80da) (w 0x29d44384a538682 0x2d462a385f2969f 0x16025a9c21b12e5 0x10841d34b558ece)))) (q (q (q (w 0x17042b38a9696af 0xfe01f8a72952f 0x1b3a4dfc46d137d 0x13ac4364a738022) (w 0xc4c4384b5990ce 0x33c3674b5b853e 0x5c5394b5d969a 0xf40764a738036)) (q (w 0x29fc269403d81ce 0x18a436e838e96bf 0x152c0d184d096c3 0x2d9627b886c96c7) (w 0x18da5b3c5bf0bad 0x12e42684b698706 0x2db628a85d696d7 0x2dbe2df85030bad))) (q (q (w 0x157c1cd8417083d 0x14ec5aa44179246 0x151c4a18b6c883f 0x185c11b82f89287) (w 0x27e40ad834706ce 0x2dc62de8ac496db 0xefa5b9c95910e1 0x113c2cf4b758dde)) (q (w 0x2de612e858696ef 0xa9a5bdc44f0961 0x1eb25bec17902f6 0x10c422983b900b2) (w 0x17225bfc37106e6 0x2e062328a6994d2 0xb7c4d24b8386e6 0x1dd25c2c36d06ce))))) (q (q (q (q (w 0x2e1e15485c9124e 0x12b25c4c4b90b75 0xa3457f4b8b82e6 0x204257fc2a5053e) (w 0x21825c6c7f301f6 0x2e3e15c80db00ba 0x21e25c8c431095d 0x5042564b93818a)) (q (w 0x21e44ce88d0972b 0x11f406087f3018a 0x124431e8466972f 0x2e6606087f28c7b) (w 0x1fcc3d6825705d9 0x58c0b581711022 0x228c43c88610282 0xb0415d82c3095a))) (q (q (w 0x2e5c3e7847b0bb2 0x11b43e742ed911e 0x12b2176c2ed172e 0xdcc2324b9b82c6) (w 0x2e7e2368b9a973b 0x2e7c5d0c0c10f9d 0x2e8e23d80fb0fe6 0x51c3e7846d0959)) (q (w 0x1c8c33681250282 0x2e8c408849108ce 0xc9c23d80ef06e6 0x21e415a8a2e9747) (w 0x3ec40883370c7e 0x1c8c35d80c10fe6 0x2e2a517c8a3173a 0x228c51787cf08da)))) (q (q (q (w 0x16bc2de88d51746 0xbb623d888f05da 0x4f2517c56f0c2d 0x17225d1c6170486) (w 0x248c2324ba58eea 0x2e9a5d4c775174f 0x3540714ba786e6 0x1fcc15e80fb01fa)) (q (w 0x13f402680c910c2 0x2e9c37783b70772 0x11ac45c84af0862 0x5cc1b88373095a) (w 0x35623d82ed119a 0x5cc41a8a7511a1 0x35606a88790566 0x3f649187750b95))) (q (q (w 0x1f3a5d5cba70e1d 0x130206ac0d5172e 0x14ec2a388bd09e2 0x23025cbc37506e2) (w 0xc9446a88110c36 0x1e0436c835b064e 0x2eb646388350b92 0x15bc30885c11181)) (q (w 0x2eb65d6861f11aa 0xb9416d821f03fa 0x231c41a85f70be6 0x117a5d7c47b08fa) (w 0x95434f87350926 0xc8c193831f064a 0xdcc172835b06c2 0xf94462883307be)))))) (q (q (q (q (q (w 0x1dd436c89230bee 0x188c23e85c90f02 0x20ce4688baf1192 0x2e0a5d3cba70ee9) (w 0x5345c64baf8c46 0x114c2574b8d8292 0x1eb45d788c91763 0x20cc5c6c141171a)) (q (w 0x11ec5c6483388f6 0x2ece22788b8971b 0xbb44668833111d 0x137206ac0d51146) (w 0x17042b982ed8742 0x2ed60cf82a49067 0x159c3084bb7856e 0x2b5c3914bb98b82))) (q (q (w 0x2e5e5cb85f295af 0x40c00880851261 0x18f2498c8c706de 0x2b5c233463d86e6) (w 0x25344684ad786e6 0xc9456b849111aa 0x58c082881105b6 0x2eee077814102d6)) (q (w 0x2182498c01b1261 0x13403583bd09fa 0x425dec37106e6 0x112c4984bbf8886) (w 0x12b42598abd093a 0x2e5c45c4931918e 0x23242f3893108d6 0x187c31188d511a2)))) (q (q (q (w 0x248c3a187750b92 0x3545dd8b9d0e36 0x2b6a498c88f1146 0x441b74bab9756) (w 0x2f062218bbb8036 0x40a5e1c2b306cd 0xef2081c16902c2 0x2f161b8837309fa)) (q (w 0x17ea5e3c21b034d 0xc342fb4bc9861a 0x2d325e6c5e71797 0x22e2081c36f0206) (w 0x2d41b78103177a 0x2322081c0e701da 0x218427c84fd1766 0x1c7c50c8103057a))) (q (q (w 0x12cc256848708be 0x6a081c17306e6 0x167408485490856 0xb7c25181330b3e) (w 0x2ef62258bc08267 0x9dc1b58133095e 0x218445e88c9057a 0x22e427e84f109ee)) (q (w 0x5cc27488c708d6 0x2a844a641038206 0x2e9c08185ca8267 0xa92081c93101aa) (w 0xac41524931970a 0x3f42324b85833e 0xa344ce81069783 0x35415185b50516))))) (q (q (q (q (w 0x1ddc2e54bcf860e 0x13cc262874317a3 0xdbc0ce8bd390c2 0x2f560c3837506e2) (w 0x2dc14f82b117a5 0xdd41b888bd17aa 0x2f025e9c187060e 0xdcc2a388c909f2)) (q (w 0x14144f54bd590c2 0x2e145ea85fa97af 0x23441838bcf17a6 0x2f4e06287ce979f) (w 0x2f3e5e788790206 0x15542f3830b0be9 0x2dfe5bf8bb297ab 0x1c8a5d9c5e71339))) (q (q (w 0x26743f94bd98f5e 0x179c06280c110f2 0x1f3c5c1861f11aa 0x23445e788a30206) (w 0xdd42ee876e8207 0x179c1a58a56979f 0x101c0084bdb8b7a 0x11b45cf84b30936)) (q (w 0xeec27688bc97bb 0x1bbc4648aaf1172 0x1014530804d0056 0x440728bcf0896) (w 0x126c09685f30862 0x11b45cf8bdd0966 0x21e414080c50f9e 0x424083815d0626)))) (q (q (q (w 0xdc4463837305b6 0x21e450b82a28057 0x1c8c35d82a90502 0xc9c084815d173a) (w 0x25342fb88d50bd6 0xb8c2fb412d8056 0xac096810705c7 0x40c46680d5111e)) (q (w 0x2672015c8a306de 0xb84083812d8b6a 0xae06a802b0af6 0xb862da89950af5) (w 0x267a1ddc2b5053d 0x56c4fc83670466 0x20d42fb85eb0212 0x2f4a2bdc30d118e))) (q (q (w 0xeec43c857b0582 0xac06a830d05c2 0xb8a015c103119a 0x354015810705b6) (w 0x11b40b980e68057 0x8cc4de42e18582 0x231c41a836706da 0x1ce0af807285c7)) (q (w 0x21e45d082bb053d 0x11b4259457b8192 0x23243d687cf08a6 0x18840a08149028e) (w 0x2044248863d15ae 0x3bc2bd87f301ee 0x3be46a8327016e 0xeec43c82e117a5))))))) (q (q (q (q (q (q (w 0x179c07788a3016a 0x1e205bc5f7016e 0x38c237826704c2 0xcfc0b080e706d6) (w 0xc2c55082c1020a 0xb6c4638835061a 0x57c03880e280f3 0x11b40b180e681df)) (q (w 0x143c523415f816a 0x15ee2ee85f285c3 0x57c15d80c910f1 0x2e720afc0f70fe6) (w 0xa043d186b90c72 0x2044082831310f2 0x1e445182db02be 0x1e605b80b5001a))) (q (q (w 0x31443c83131731 0xac05b80790f9e 0x40c46680d5111e 0x1e64638bbc8057) (w 0x2d623682c10bb5 0x204419289d30c7d 0x2de2438373093a 0x16fc06ac5090ba9)) (q (w 0x4162818a468207 0x23420afc16f095d 0x10ac22c402b8056 0x18f627184dd0376) (w 0x134a4dec54709a1 0x285e4f089d3872a 0x296256bc16b0959 0x21843e784fb00ba)))) (q (q (q (w 0xdc41b982b90576 0x2e8617285f6973f 0x1d043588bcf0532 0x22f40c689ed0e92) (w 0x1754288850310c2 0xa042df837506e2 0x17645cf887911a2 0x5742564bbd8b7e)) (q (w 0x2ef406a88c897a7 0x16fc44782e11172 0x53c21e83b881ab 0x2e3c5cf88a301b2) (w 0x1c042da87650776 0x1fcc393899d0626 0x21e422e80c1090a 0xdc41ef8373018a))) (q (q (w 0x198c46883e507b2 0x286438d89630e46 0x11b43e78b9d0e3e 0x35606a84691172) (w 0x1dea1dcc05901b5 0x23021ddc2b5060e 0x151c46840d581aa 0x19415e81e487bf)) (q (w 0x1c9e2d18b868e03 0x11f62f5847d020d 0x22f23bdc33f06c5 0xacc53a4b8f930e) (w 0xc1c1598930973f 0x231c0b980c910f2 0x2ef63f980c10f9e 0x258c1ad811315b5))))) (q (q (q (q (w 0x17243c087770db2 0xc741a588d50c3e 0x11ec0b180d1027a 0x276408381010132) (w 0x231c41a82e505b6 0x1fcc06488790026 0x228c009847d0bee 0x1fcc06087cf177a)) (q (w 0x11f606a88cd0056 0x13dc5e78b971191 0x33445c8b470502 0x12b432b843108d6) (w 0x12142438729095e 0x248c37b8adb08be 0x1dd43bf89630e86 0xc1b985c90eee))) (q (q (w 0x35c1f283d9000e 0xd2c5c68108800f 0x15bc05b8617175a 0xb6c4f2831510f2) (w 0x179c4a6899d05ca 0x187c31188d51192 0x4c4638835000e 0x11f40b5810b0056)) (q (w 0x1e44780d5119a 0xe8c25c81b914f5 0x230443088bd07cb 0x13e427588d51172) (w 0x172c30e84e909ee 0xb7c1b346578b92 0x13cc5c742e385c6 0x172c32b88611192)))) (q (q (q (w 0x17ec5d382e3057a 0xac00388a3061a 0x11f40b580d5119a 0x179c4ce8b92800f) (w 0xb8e5c1861f11aa 0x218256dc9591725 0x13a4279842b1392 0x22f423d84c1002e)) (q (w 0x2dfc4c389ab095e 0x5bc1ba8371118e 0x11ee18685fb0a76 0x11ec464861d1705) (w 0xb8c4518adb11aa 0x1c6c38f87431432 0x11f400387cf08ca 0x354466802b06e6))) (q (q (w 0xae54085fa800f 0x13f42e58b031789 0x11f622784ae88f7 0x46a003c00711a1) (w 0x23424e4c16f060a 0x21e44e488a305c6 0x1c06087f3018a 0xc940a3835a85c7)) (q (w 0x232427b85ca95b7 0xdac1208aa09607 0xaf413b859706da 0x13f445e88610a8e) (w 0x2c0c2e584e909e2 0x11ac45c88c7106a 0x2c0e4688ba702e6 0x2dfe2188163095d)))))) (q (q (q (q (q (w 0xa825c6c3731781 0x46418d4b8f833e 0x102c2a383950062 0x2e4e0cf84d309a2) (w 0x61c5e786a90531 0x151c17284d10be6 0x13a44688281130e 0x230425c84f71192)) (q (w 0x22e45c684f1117a 0x223c17187cf08d6 0x21e415b8b92972f 0x13a45818007172e) (w 0x13f443084f71192 0x13c445e88c10972 0x1f3c23588b9171a 0x279c3e84b9385c6))) (q (q (w 0x129c0b588d10a8e 0x218446084b91726 0x13c427e88c9117a 0x2c0c5c684e909ee) (w 0xb8c3e7846b1172 0x13442a3831a85c7 0x5cc0b582b7033e 0x279e11b8594894f)) (q (w 0x261c2a389d916ee 0x231c41a844f11a2 0x22e402d847a9607 0x21840b887ad1606) (w 0x5745cc447b894e 0x2c0e2f38b50894f 0x95c55388d511a2 0x5bc0b688a30f5a)))) (q (q (q (w 0x129c40880c10fe6 0xf7c26844a78282 0x1f3c2538861033e 0x5c03c447b88f6) (w 0x12cc2f4844b0886 0x234446385470be6 0x230203cc2e308f6 0x12ca03cc0790972)) (q (w 0x10c43e787ad02e2 0x2f145a3805d00b6 0x1404460447b9172 0x2a6c460407980f2) (w 0xeac21384a8894f 0x23544ec894c8f5b 0x994451861f11a2 0x20d6463883504ee))) (q (q (w 0x14ec26d8b3d098d 0xdd41b88b770b3a 0x1722263c525089e 0x131c3d644db906a) (w 0x1d0c253887b09b6 0x2e7449187750e36 0x13cc2e544a7889e 0x1dd42538861098f)) (q (w 0x167a253cb9d1246 0xe5c5d3840b09b6 0x129c1e2802d089e 0xf161718079117a) (w 0x129e43084f31719 0xf1603c88bd078a 0x1f3c254848708c1 0x14941ea804d00ee))))) (q (q (q (q (w 0x12cc0a083c5094e 0x22f41718373089e 0x1d4c2a143c580f2 0x64a1ecc3d90d02) (w 0x130410483d908f6 0x1dfc3a186f7098a 0x22e427885cb0eee 0xc03c88bd078a)) (q (w 0xa4c171837506e2 0x187c46a40038afe 0x82600b8bba80f3 0x2c6a1b0c77106c1) (w 0x231c10443c58a8e 0x1b6036878e8413 0x195a1ecc5051181 0x8842ac4461974e))) (q (q (w 0x10fc1ec83d488f7 0x235453b8810894f 0x16ec23f85c1092e 0x2184146845709f2) (w 0x6940cf85e906de 0xeac25c84d313ae 0x231c10483d907a2 0x232423084a7000e)) (q (w 0xeaa104c2e30006 0x111c1e683d50a0a 0x232423084a70412 0x171a104c2e30006) (w 0x218431184f9174e 0xa8415982b71146 0x218427c8b8c87b3 0xa341ec819f094f)))) (q (q (q (w 0x1184104839306de 0x129a104c0031192 0xc464820900ee 0x1fcc4e488a28413) (w 0x1c5c180c10c46 0x134a1b7c0031192 0xdbc3e743d98972 0x13ac5c642098412)) (q (w 0xc4648209117a 0x232427b8b8c8413 0xe10488b90006 0x826159817314e9) (w 0x46a1b7c96317a1 0x3243e787f302d6 0xc43c8007018a 0x228c05b807888c3))) (q (q (w 0x1fcc0b5830d095a 0x118406280c90f9e 0xc43c888f05c6 0x2de22584b280f3) (w 0x135a03cc07911a1 0x13a401788bd07be 0x2d1c490808709e2 0x10c422784531172)) (q (w 0x2dc259811b043a 0x3243f9816b0232 0x17243e7877f0dee 0x21e40038079018a) (w 0xd6203cc2e30006 0x2ebc46440b7864e 0xc34468407980f2 0x1e445180070236))))))))) (q (q (q (q (q (q (q (q (w 0x228c06487f302de 0xe001887900f2 0x1e24a85ed08fd 0x1e621184250c2d) (w 0xaa2171c1630941 0x109614083df864e 0xe00180d51199 0x175a06ac2590b0d)) (q (w 0xc4c4c34461856a 0x129e0b4811a88ff 0x133a26dc1b903c5 0x171e2db84d3178e) (w 0x162232bc44f07a9 0x2bf426047718a76 0x1eb601680e88f1f 0xe9a3e7c24103f9))) (q (q (w 0x1fce27184df0852 0x69a408c4991625 0x20408c48358432 0x228e11b8458911f) (w 0x22e60cf828b0539 0x165a45ec26112f5 0x17ec4f2856b04ca 0x6dc13281e49183)) (q (w 0x10a402083aa918f 0x1372464c3cb07aa 0x70c1de497b8b82 0x100423a83e894ef) (w 0xcbc19a898a9537 0x1fc44ce8876954f 0x69a57ec0c1018a 0x133c10b8b138066)))) (q (q (q (w 0x17cc2d884d11637 0x1fc259ec547130e 0x32c1a74b478626 0x6c39e4b83817e) (w 0x1cf63ed8011002e 0x1f6e2d985ad14ad 0x2e4e21f8447002d 0x7f25cbc4f711ed)) (q (w 0x17cc10f8b9985b2 0x4439b4b9d8bee 0xa40ee47379202 0x29a42314029805e) (w 0x19ec56981949203 0x29a634e86990c6a 0x15e6121842d0af1 0x248c155803b08c9))) (q (q (w 0x2b4e3c087750d76 0x2e9e34689270555 0x148442582591592 0x2eb60bd817909d2) (w 0x17545d7c5bf1081 0x1ae431c84629777 0x24025e2c63f177b 0x14444204bc78922)) (q (w 0x2f461c184c4979f 0x172a5eec17d02ee 0x20e25efc6910efa 0x2f1a5eec83d17ba) (w 0x13c441c4bc78c3e 0x2f8e248846297c3 0x2b221e9c46b07a5 0x2f9e27c8be584b2))))) (q (q (q (q (w 0x67c5f4c54716d5 0x13a4278883d1082 0x2fb65d785d897d7 0x172c3c086bb0555) (w 0x20ac5f7c17b02f2 0x2fce5f6884f17e3 0x276457f4bf589d2 0x231c03383d515ff)) (q (w 0x2104425844f00ee 0x5d427884eb1072 0x2fd45f6884f108a 0x29fc2684bf797e6) (w 0x2bfa5fcc19f0a8e 0x78c26981b70372 0x20e442080770972 0x67c5fc884b09ee))) (q (q (w 0x21140ba8bf7107a 0x2fcc5fa8bed109e 0x133c2b58afe97ef 0x12e403385470b2a) (w 0x210441e884b089e 0x13f427984f91072 0x2fd45f98bf71046 0x2fb4427884502ea)) (q (w 0x5c422984b295ff 0x212c12b87a117db 0x1e865ef8be71592 0x68c2b583c503f9) (w 0x151c26885950536 0x210441e844f0972 0x13f4279884b1072 0x20bc3d084e909f2)))) (q (q (q (w 0xadc159884f1046 0x21140ba8aff0576 0x20ac27e8bee8f43 0x13dc5f5884a9593) (w 0x2b244118bef15ff 0x20e4236884f1056 0xaaa3d0c7a108d6 0x1f9a564c17b02f2)) (q (w 0x179c5efc99d0182 0x172430f8be790ae 0x1f0c56489270eea 0x208a5f5c82b0f42) (w 0x262257fcaff09fa 0x16724c4c8230562 0x113c2a783650f9e 0x208c42582b1117a))) (q (q (w 0x21140ba84f309d6 0x2fc457f883909d2 0x26542f583070bf6 0x26223e7cbeb105e) (w 0x20f42a3884b09f2 0x26542fd85b50f9e 0x2fc45f5882f060e 0x213c5d784608f9f)) (q (w 0x2ebc2eb49898f9e 0x212c4c3883c95ff 0x208c41c84fb09ea 0x213c2748aff0572) (w 0x11a45dd4baf8f9e 0x213c2748baf1777 0x13a45dd4baf8f9e 0x20f25ddc7cf109e)))))) (q (q (q (q (q (w 0x13d4420884b17d2 0xa6c5dd883909f6 0x2bfc15c8823175e 0x2ebe3e7884f09d2) (w 0x1a3449389d117cd 0x5dc0bd81790396 0x2bfc15c8823175e 0x262441787a10f86)) (q (w 0x26263e7884f1056 0x11a42ea85a917bd 0x208c4c4805d1072 0x1e843e18aff0572) (w 0x20ba4c4c7cf109e 0x213c23483bb175a 0xeee41589890f9e 0x20e402e8ba70395))) (q (q (w 0x5dc0bd81790776 0x2ebc3d087c31056 0xeec5e788228777 0xeee3e7884f1312) (w 0x288231dc63b08c5 0x11b42ec47a18346 0x27444df88568f9f 0xd9a4c4c17b02f2)) (q (w 0x170451449d182c2 0x27aa5d6c567174f 0x8dc496463d8c7a 0x2eee29185d6975f) (w 0x18525efc40b0729 0x6dc5934be78b82 0x1dee0b0877a964f 0x2fa615882f71171)))) (q (q (q (w 0x138a1ddc3bb10a5 0x10c44644beb8746 0x2fbe28488409193 0x209a5f8c46d0bb5) (w 0x20aa5f9c3bb018a 0x260a564c9271592 0x20e44258bf588d6 0x2fde35882989073)) (q (w 0x2fe620782210aad 0x20e251dc46b1475 0x22f241cc4f909fa 0xaf44e6836705be) (w 0x5a408d88391046 0x2f820bac84502ea 0x29c40b5883d17ea 0x188c42b884b0bce))) (q (q (w 0x5d441748398c3e 0x32417287e71072 0x31414c85cb0f86 0x2b2435487750b92) (w 0x209c429817702f6 0x2f720bac84f0776 0x1d04420850f0a06 0x5f40bd85dd0ede)) (q (w 0xc343f3417789d2 0xeec41380c90bee 0x2fc4429817502ee 0xb045f987c302ea) (w 0x5de0ba8bf30f86 0x169c42b86b513d1 0x5ec0bc85dd0bce 0x5ee1dd882702fa))))) (q (q (q (q (w 0x5d442085bf147d 0x201a0becbf30f86 0x28dc18e885714ae 0x1a344938b7d13d2) (w 0x2fbc2e7884b17ca 0xb0c411817d09d2 0x2fcc3e1817502f2 0x209c0bb882f02f6)) (q (w 0x2f920bcc8530776 0x262442586b70d22 0x5d40be84e917de 0x2fcc3e18177105e) (w 0x2f3c57f417782f2 0x5d40bc81771046 0xaf44e841759056 0x58c24e84ac82ef))) (q (q (w 0x5ee1318a4e82f3 0x12ca072c07701c9 0xe641e8417d8846 0xf4617289b68777) (w 0x167a211c0330729 0x26aa2e7c54d0896 0x265c2e647c3861a 0xdd425b45cd8532)) (q (w 0x1a8e1ba86a2896f 0x1af2353c3750d4d 0x103c23d437586ea 0x19e235806688f7) (w 0x1b235ec5bf1711 0x1434463406d88d6 0x129e18284a68fcf 0x2a6a403c16d111d)))) (q (q (q (w 0xadc5c748238a5a 0x20ae2868b26904f 0xd12417c147167d 0x13d4568434587de) (w 0x1d46296875087df 0x105a0acc1591685 0x14344604417891a 0x13842d584e49073)) (q (w 0x1396146882689c3 0x2cf2413c3f91615 0x10cc20b483d8a2a 0x210627988e6882f) (w 0x21164378069119d 0x21a2425c01b1655 0xf443b9484f94de 0x47a1e8c7430f06))) (q (q (w 0x215e2fd885397f2 0x1172447c6a70edd 0x2d82460c38313ba 0x57408448c782ea) (w 0x6a408e811f001a 0x17a44ce4989956e 0x10841d28a0e932f 0x20c44558b2109be)) (q (w 0x22aa1d2c571115e 0x1d941d289b78a12 0x16c42f5854f03fa 0x20c44ce85fb0b52) (w 0x265c3618313115e 0x102c2fd43a595aa 0x27462df88aa915f 0xe944eec0c10fe1))))))) (q (q (q (q (q (q (w 0xaec5f843a58f9a 0x11c21d2c9b7074a 0x26de25684af089e 0xb3e16782d1054d) (w 0x2f9a168cab31221 0x23ac3814a0f8bce 0x153c18885fa8e07 0x87c5ce8aa8946f)) (q (w 0x1c0c24a89d50ade 0x20444a685f30a9a 0x23ae2f3883f11d6 0x215a51fc6a1096d) (w 0xadc14f4a4f861a 0x2a6e279887294df 0x2ace34d872d0925 0x130255bc8d51216))) (q (q (w 0x55c0834ac98a7a 0xaaa083c13d027e 0x8b42b2413f850e 0x18a432880cc82af) (w 0x104c1df4ad182ea 0x65a56ac39b08be 0x2ec56c4aff8402 0x72c10080c3018a)) (q (w 0x2b660ba805d039a 0x237a07ec0fd08c5 0x26ee4dd88ed09e2 0x1704273853714a1) (w 0x4400d87588a6f 0x12b23dac7b5002e 0x112c257417d82fa 0x894116858694a3)))) (q (q (q (w 0x2c9e1a38a569617 0x16042c382050ea1 0xa0459a8358840b 0x8745cc4b2b864e) (w 0x25fc08c811b047e 0x14fc4c541398272 0x5d426284c307fa 0x1c9e3938608843b)) (q (w 0xd3c4bfc6ed073d 0x36c01c8b358186 0x2cd259ec1750176 0x48c1568acb0076) (w 0x198c4918465167a 0x3f43c087750d76 0x262a59ac1750b96 0x2cf60ba8489091a))) (q (q (w 0x2cfe22684450021 0x2d0e42485550be5 0x3c25b0c14701b5 0x5d431440f182ea) (w 0x260ba80088c53 0xd3a316c1750c59 0x5d4317434f82ea 0x18d60ba86348c5f)) (q (w 0x1a7a34ec1750d39 0x5d434c469f82ea 0x1a560ba86948d33 0x262a0f8c17503e1) (w 0x5d458c498b82ea 0x18ce0ba86329633 0x2bc217ac17505e9 0x5d45534af182ea))))) (q (q (q (q (w 0x2df60ba8b82954f 0x6c20bac17514d1 0x224a534c6350d12 0x144447b4b8380ee) (w 0x42408e4b898a46 0x1912006c00d005e 0x18d433f4b998c52 0x16fc47e4195832a)) (q (w 0x11242ca4bcf8b7a 0xd3c1f44bdd8a9a 0x2f962a3859e97c3 0x4a608e8129023d) (w 0x47a5f3c5b50be5 0x281a5f7c221043e 0x2fce2708a078302 0x65614c80230329))) (q (q (w 0x85610f821506d1 0x13225fcc2b31699 0x17143bb8743052e 0x1a9a5fdc38309e2) (w 0xc5a5fec39d16fa 0x17325ffc1f303f6 0x158a2e6c4f10322 0x101c25542298452)) (q (w 0x300e31188b49803 0xe9a602c38117c1 0x140426f40418082 0x1bfc373839e980f) (w 0x5160a280da9813 0x118a148c2910b75 0x17043094c0b890e 0x25fe1a7897e981b)))) (q (q (q (w 0x17ca607c39908c9 0x14d648485350a72 0x133a29cc2c10f9d 0x2e02484c4d11626) (w 0x11409b4c118732 0x187c05b40458092 0x13841cc8ba8816f 0x25564aa83589827)) (q (w 0x1e5a030cb9900c1 0x61c14c4b9997ee 0x130450983b697ef 0x284e29e898a8983) (w 0xa6260ac5bf0bb1 0x25dc1ac4c17831a 0x30660c384d492ef 0x306e0c5824f039d))) (q (q (w 0x30760c7838d0989 0xd5a60fc48d07d1 0x1741e04c218db2 0x309622884aa9847) (w 0x309e34c81af0c5d 0xd3a614c03908c9 0xfe42c44c2b8076 0x30be18e835a985b)) (q (w 0x30c619483210d39 0x16c1ac81cf0312 0x6ac1564c3384ae 0x2e1e1408b86986b) (w 0x18d261bc02d0729 0x1c942424c39835e 0x62c34e4c3b8d2e 0x30fe01d81cc987b)))))) (q (q (q (q (q (w 0x1194620c39f0072 0x106420985869887 0x311e0a788d2988b 0x31263b482ef1861) (w 0x160c413853f1679 0xc8419486050b0e 0x4441ac432184e2 0x1212194caa50223)) (q (w 0x231c22e453f87c2 0xe3c23a845c9897 0x23f2370c6e107d2 0x31363fd88fb1766) (w 0x2bee1c48afb08b9 0x14cc0f782890edd 0x276c5d98aaa8513 0x126c5394c4f8ffe))) (q (q (w 0xc4c4cb89b71356 0x1212539c53502ba 0x113c1e74c518e52 0x159c2e089d4879f) (w 0x313e3118c4e98a7 0xe7a62ac6231135 0x12745d846db8db6 0x11940288c3e98af)) (q (w 0x10541cf4c3f869e 0x10546204c5988ca 0x30fc376846308ca 0x1dd449187810d26) (w 0x316e05d80c30b96 0xe6c1f4847508c5 0x27ec4138b0f1402 0x30fc62d83ef0706)))) (q (q (q (w 0x258c3c086930006 0x1dd449187770e86 0x30c2e5877f0dee 0x2cbc3f74c5d8176) (w 0x72c0c3889f18bf 0x2c461148b1098c3 0x3f2144c5310511 0x248c1a786ed18b2)) (q (w 0x2ec06185cb0eea 0x1d5c588869898b3 0x119401d8c608eaf 0x1e043498c5900a2) (w 0x3042e587751246 0xd3c386843c9623 0x209c500839d0736 0x1ddc58883ef0706))) (q (q (w 0x30c2e5877f0dee 0x317412b857f0176 0x11d4578470d8006 0x27ec1ce8827161e) (w 0x1d0c4b183ef0706 0x30c3bf86f70eee 0xc4c5734a01882a 0xec3ff89110396)) (q (w 0x316c4bf825900a2 0x170c23284151402 0x1e04349835301ae 0x30c2e587751246) (w 0x1c3406080fd0176 0xc4c583470d8006 0x21cc5e3880895cf 0xc4c573894d02ba))))) (q (q (q (q (w 0x21c41a980d70b86 0x2bc606087eb0976 0xe2422e470d8e1a 0x1054500897e960f) (w 0x732500c0bb0186 0x6bc02882ad06aa 0x198c35d8a011602 0x119400187810d26)) (q (w 0x172c3ba892308c6 0x1c363868af11623 0x2282578c307168d 0x6ca5a3c307129a) (w 0x31660e581cf044a 0x16d462dc99d0fdd 0xe7a62ecaf10546 0x72a630c465000a))) (q (q (w 0x1442328c638076 0x3194500846498cb 0x1dd449187810d26 0x31a65788adc98cf) (w 0x319c0c38c5d113d 0x172c38680fd0182 0x2cf4364833a98cf 0x2cd41138afb0d2a)) (q (w 0x169414281cd0316 0x144632839d055a 0x1aec50081af15a6 0x1d0c4b187810d26) (w 0x118c23284150eee 0xcee2e587751246 0x1dbc0c38305143d 0x14c457088ad0ffa)))) (q (q (q (w 0x319c060833b0a66 0x1ddc3ba87430006 0x1d9219dc70d0b96 0x26dc42b46c9860e) (w 0xd1c5074a0182de 0x21c42438a0098cf 0x118c06087eb060a 0x217c2e587751246)) (q (w 0x170c25d870d0676 0x18c0ac433b81ae 0x187410240638e16 0x81628b8be482b3) (w 0x1c36479847f1225 0x65c0e681e90365 0x19fc5f2cc5915fe 0x31ae31686350d06))) (q (q (w 0x30fc1a78aff18c9 0x65c6324c3f8d02 0x7ac144867d0012 0x10544bf41979246) (w 0x96433d875683d7 0x8041238aff06aa 0x36c0f58c651882 0x1bb423284151272)) (q (w 0x91e0cb8923187e 0x146123805112fd 0x198c249888d0c3e 0xfa41fc8c230e6a) (w 0x2ec5c68c3f032e 0xcec3c086930186 0x248c23284150526 0x116c07e84750eea)))))))) (q (q (q (q (q (q (q (w 0x91e2e5877f0dee 0x1b0c228834500c5 0x3ec043870b03fa 0x6940d1828b051a) (w 0x31a414f811b023e 0x22d4453831302ba 0x22a4418880f0fe2 0x6bc4bf40638a6a)) (q (w 0x308c0318327055a 0x1bdc35d83f507f2 0xb3422d80c10efe 0x124c06b85c3048e) (w 0x3f4232841508ea 0x2ec5c68c3f0e6a 0x1a4c3ba89230186 0xa4c19d85cb0f02))) (q (q (w 0xa261938608848f 0x1ca406082470909 0x30c05d8b8d187e 0x1e0434987751246) (w 0x11d4149833b0b96 0x2ecc45b424781fa 0x1dba1a2c7f1116a 0x1744bf43558bca)) (q (w 0xd140a38b611602 0x198c12383458922 0x3f423284150182 0x248c06180bb171a) (w 0x91e2e587810eea 0x1b8402e839d18d5 0x18a2f2c49307b6 0x12241f483f50702)))) (q (q (q (w 0xbf2031c8ad0b86 0x9fc273829f0aea 0x12e42e0876f0356 0xe7445586a715b2) (w 0x22dc1ed84790dc2 0x1fc416680630926 0x170c45488ad1062 0x10541cc80c101ae)) (q (w 0x30fc39a80fd08ca 0x248c06180bb171a 0xcec3c086930eea 0x258c123845d0526) (w 0x18e29a85cb0eee 0x187c1f4838100a1 0x119420a86630912 0x2e340cb8923187e))) (q (q (w 0x1e0434980c30176 0x65c2f285cb0eea 0x119420a877712c6 0x2ec5c68c3f0e6a) (w 0x1a4c3ba89230186 0x25fa028c5cb0f02 0x14bc0d783e90702 0x187c1938727055a)) (q (w 0x24e43c086bb0912 0x248c2328415171a 0x73a0cbc5cb0eea 0x9fc1428b19168a) (w 0xe7435386350ede 0xf6c23c86e100ba 0xb340cb849307ce 0x35c2e1806300a2))))) (q (q (q (q (w 0x1cd407e8465082a 0x30c05d8b8d187e 0x1e0434987751246 0x91c22e82930676) (w 0x1462e5877712c6 0x18e48c870d1009 0x142123c517079d 0x3043c08663068a)) (q (w 0x10545c680bb0186 0x172c3ba892308ca 0x2804478405181fa 0x2e4c39c43458ff2) (w 0x14d408d80f7095e 0x265c0d2815b0bcb 0x1fbc449889f18ba 0x35c5748345101a))) (q (q (w 0x31920adc353090e 0x1e043498ad315be 0x2ba44bf87751246 0x119420a85c302b6) (w 0x172c3ba8923171a 0x308c1fc8c5082b7 0x1bdc22d847502b6 0x2e3461f80c10efe)) (q (w 0x1dd449180c30176 0xa4c2e587810d26 0x241c23f88fe8cfb 0x14bc47487fd02b2) (w 0x2923abc48907d2 0x1a7412881cf040e 0xf9c23c876f050a 0x6b404987570926)))) (q (q (q (w 0x1a0c33f815517ca 0x18d456c864b0ce2 0xe7406d86a70c5a 0x56c02e8381075e) (w 0x193c331867d08ba 0x1df43b3877712c6 0x1cd423284150182 0x30c05d8b8d187e)) (q (w 0x1e0434987751246 0x5561a982930b96 0x2cd40adcb47113d 0x2bfc0e64207971a) (w 0x2e5406d46718396 0x81c1d6805d08e2 0x35c2e181550922 0x119420a84870cc6))) (q (q (w 0x172c3c087751246 0x14619d80fd00a2 0x21cc25c85c117ad 0x1b7c01a848910d2) (w 0x21ac4308865118e 0x55620a839910ce 0x11e43b7827f16b5 0x18d41a784b707d2)) (q (w 0x170c1668155073a 0x81e20a886b10c2 0x27ac19385c110e5 0x21a415684b90a0a) (w 0x21740f580350076 0x35c103838110ca 0xe64231886710c2 0xcec42f892308ca)))))) (q (q (q (q (q (w 0x2ec06187810d76 0x172c3ba80c10fd6 0x218461d420780a2 0x248c232841510d6) (w 0x1114217467d88ea 0x7f42ae8099002e 0x3e404385810d9e 0x47c43680fb01ee)) (q (w 0x20240ae8a730236 0x68c4398bc70c3e 0xc4c56e894d034a 0xfd41fc840110e2) (w 0x170c103845d0cfa 0xcec433882501ae 0x1df43b3877712c6 0x118c24380c10fd6))) (q (q (w 0x1dd449184650732 0x14d4028885f0b96 0x115603c8454840f 0x19f61d684710959) (w 0x30c06b85c302aa 0x118c23284870176 0xcec2e587751246 0x3043f5820702de)) (q (w 0x694367475780a2 0x9fc40482a301ee 0xd41ce8ad3166a 0x11d44e483e9069e) (w 0x21ac430875708ba 0x2ec061877712c6 0x248c2318465082a 0xc1442e85cb0eea)))) (q (q (q (w 0xcec43380c10fd6 0x21a3abc051040e 0x12bc0d2847108a2 0x2f2457a8bef095a) (w 0x1d5c1fa811f10e2 0x219c06b85c302de 0x248c23184870676 0x81c18285cb0eea)) (q (w 0x14602880c10fd6 0x2a92103c37312fd 0x31443a433b9892 0x2802539cb110eaf) (w 0x21dc4448a01861a 0x35c2e184bb14e6 0x29ce0628a1b090e 0xfe40d78c23073d))) (q (q (w 0xc9c1f4845d055a 0x1e0435d8489032e 0x1dfc37b877712c6 0x248c23284150dda) (w 0x1b82376c5cb0eea 0x57424983db0cfa 0x220c43c84871016 0x188c56d467d8e6a)) (q (w 0x17cc172867d1282 0x1bb444585e7129a 0x22243ab8465082a 0x258c36c80d70b86) (w 0x30fc4418a1b0eee 0x248c062887914e6 0x172c3c086930eea 0x31407e88770176))))) (q (q (q (q (w 0x44043467d80a2 0x17a4238843f08a2 0x47c25682210aa6 0x2f2418685f7095e) (w 0x2224110c53502de 0x286c539887f0cfa 0x170c06b8051018a 0x19f606180fd090e)) (q (w 0x14433e80c510b5 0x1efc5d987e080a3 0x316a376c7c90fc6 0x5e44074a738bce) (w 0x244a56cc96b116e 0x58c5fa89db01aa 0x35256fc8bb1042 0x2c464428b018c46))) (q (q (w 0x2b0e15983051585 0x22125a2c4950e79 0x2224445887f1606 0xe141cd8be0968f) (w 0x2e36183836c96b7 0x29ee28284b914f5 0x2e56311825904e1 0x179c581899d0ff1)) (q (w 0x237c53d88f697af 0x25643f14a7b91da 0x2b0a61fc7c90fc2 0x25644024ac382d2) (w 0x312661f8ac31006 0x17ec579853b1611 0x12042418be09613 0x8c0e74c51818e)))) (q (q (q (w 0xc4c5844c5b803e 0x315a386c8050e1a 0x207c3dd891102c6 0x14cc298876e98af) (w 0x58c0b8879e98bb 0x31961c083e88f3f 0x5cc634cb3114e9 0x1f2c636c2b318d7)) (q (w 0x92434c4c6f860e 0xacc0b98b8c8493 0xcc62f0833098e3 0x13243c1820d05e5) (w 0x145c1e5420d8e86 0x1821e5c46b089e 0x82c053c1cf014e 0x22d2105c0030406))) (q (q (w 0x2c0c44d4c738c3e 0x31de4508a0518eb 0x14042b384b912f5 0x28fe1cd8a3e98f3) (w 0xe6c51f86a106a9 0x28fe25b876e86ab 0x1f5446c8bf511d9 0x31ee3ea87f902d6)) (q (w 0x223263ec16b17e9 0x1a6263fc7ef061a 0x1512125c2530496 0x31fc2fb4c818802) (w 0x9441244c838bce 0x151c28b84d68493 0x2284641889e84a3 0x89403081ca9907))))))) (q (q (q (q (q (q (w 0xc31786990492 0x227c637887480c3 0x14fe1eb853e844b 0x32164f181c30781) (w 0x7260e481ad0d31 0x312e1eb853f1895 0x11dc643c2d30df5 0x2b6656c87cc9913)) (q (w 0x14d43e281330fc1 0xb2c4fc87c08267 0xb2e29a87c50f7e 0x322e40f88570fc9) (w 0xd1c48c88571009 0xb2c0b983691916 0x1dbc25e8585048a 0x2b64179857f05a6))) (q (q (w 0xb2e25d82e50c4e 0xbac1738b190391 0x278a0e4c2810532 0xb5464245858386) (w 0x11dc24286fb07f2 0x11de064872908b6 0x6b44f182270399 0xe041f485e302ea)) (q (w 0x62423b845d0762 0x73a0bac39b0502 0xbcc22e82030762 0x5d414c82d31912) (w 0x11720bac0c90502 0x5d43b7447798ca 0x1b041408c5d17fa 0xd3c3948c4a82eb)))) (q (q (q (w 0x80c16780608bc7 0x29e00180a680c3 0x80e40f8b031035 0x239c40a849d0c35) (w 0x14d4479883f11da 0x186e2e08b26859f 0x1dba086c10d06ad 0x186a313c2a705aa)) (q (w 0x220a30dc8810bce 0x2f5c53d46c195ee 0x2bde63a889494f7 0x2c661c0839d16b5) (w 0x2aa44ea82d91319 0x133c0bf82170b56 0x29c42a3851704a2 0x1192128c5350bce))) (q (q (w 0x2fc245898d9632 0x2d6e05f898c964f 0x227a5bdc46b16f5 0x17a44864c4b95ee) (w 0x12bc2f9844318cb 0x32162a3816b14a2 0x24644798913100a 0x1440648c4b0fc6)) (q (w 0x1f92625c0fd090e 0x2dec63e8c8982c6 0xe46314c8b9126 0xfa45be8c6388ca) (w 0x1f2a646c48f0916 0xe0c1c48c8d1916 0x3240c684870006 0x63457083d11136))))) (q (q (q (q (w 0x1e0434987770e86 0x227c2e587751246 0x312c02880fd07a3 0xa5c619843c9897) (w 0x2c6402a8c63077e 0x1a6c36f8b7d0e12 0x2fc06583e90d42 0xd6c12b8150887b)) (q (w 0x62414b8c3106b2 0x110c00881a68e13 0x2d4425783150bd2 0x1fdc2a38987155e) (w 0x30c629a8b7b11b2 0x30c4619c16b1911 0x1f4c0ae847c9863 0x11f661887bf0f82))) (q (q (w 0x10f41bf83f50702 0x10f606482930006 0x110c5a885e90f69 0x1e7c5d884af0f62) (w 0x12bc5df83948f6b 0x17a43b4814116f6 0x31ec4c38b5105ca 0x1ed412b8a8908fa)) (q (w 0xa4c07e848700a2 0x14d42e5877f0dee 0x1f040ae89b688fb 0xfd41fc847d0f7e) (w 0x226421e845d1876 0x248c34984870b86 0x12443bf86f70eea 0x1224246861f0192)))) (q (q (q (w 0x1ddc4b18c4b01fa 0xc2e587810db2 0x10f644f889b00a2 0xd3c1f48aef160d) (w 0x2b8463180cb017e 0x1224246843d031a 0x1a4c07e80031896 0x1ddc3a189630f02)) (q (w 0x10f62e587751246 0x11f644a8c7f130d 0x2c1e3df82210fa9 0x227c44d80c908f9) (w 0x14407e843d07a2 0xfdc1fe858887a3 0x2c9c23ec6df087b 0x2efe24580cb188a))) (q (q (w 0x30b661d84011859 0x31142458bbf08ba 0x16c3de4bbf8192 0x69c2f381cf167e) (w 0x17ec2f98187042e 0x224c2c4853b155e 0x12b4257846b0862 0x20343e5853502c6)) (q (w 0xbc41a41a784b2 0x121c23981a6906b 0x69e1bf88950526 0x124c396843d0d35) (w 0x9646228003034e 0x311423a8c2c834f 0x11740d3889e955f 0x248c0018bbf155e)))))) (q (q (q (q (q (w 0xd620d3c0c904b2 0x18141fe875105d6 0x96462280d50b12 0x2df43848c628ea3) (w 0xfdc1f486a10cea 0x69c22e84890ea2 0x31140648bbf155e 0xc12c8623172a)) (q (w 0x1a4c36c80fd00a2 0x248c3bb89630f02 0x172c3be87670eea 0x170444b41a787a2) (w 0x69c0648c828ceb 0x14bc36383388ea3 0x1c9429981ef03da 0x2e420f6c4851876))) (q (q (w 0x14bc3ec858102e6 0x263436f41ef8a5a 0x32c24684891246 0x11ac5c54339817e) (w 0xce41c088930d8f 0x1f45964339890e 0x47c22280fb01ee 0x1fbc3d484af0236)) (q (w 0xfd412d880d18fe 0xce422e81ed155e 0x22340f78b0702e6 0x14400185c30192) (w 0x24e43bb8963090e 0x172c3be87670eea 0x12342448491034e 0xf443a8861d01fa)))) (q (q (q (w 0x11920d3c89f0a6a 0x7ac23241ed882a 0xc05f80cb0706 0x1dd4491818d18c6) (w 0x7be2e587810d26 0xce657784750909 0x2df439481ef08ba 0x69c0c68c630192)) (q (w 0x1e0434980fd0006 0x248c3bb874312c6 0xefa0d3c5cb0eea 0x104c2f1831f0b0a) (w 0x1cd424986fb082a 0x187c38441ef88f2 0x724353876f03de 0x1a4c35d86d90f46))) (q (q (w 0x1dfc37b877712c6 0x2df4064877518ba 0x18a4337862f0c6a 0xc1408ad3017e) (w 0x172c3c086b10196 0xf464bf846483df 0x121605f848f164e 0x16161408479147d)) (q (w 0x1a9c3b782d50df5 0x1dba16ac28113c6 0x70c3538299190e 0x104c2f183bf05aa) (w 0x1cd41408493082a 0x18d45be80c90b0a 0xa0462e8485017e 0x178416b42d59246))))) (q (q (w 0x62414b892b065e 0x24c10541898502 0x1dbc16982f303d2 0xfdc0c482990d4e) (w 0x123407a83e90702 0x12140a982d50912 0x3241408c5d1246 0x18a435f866f16fa)) (w 0x18b432580090cca 0x25fa004c003017e 0x2df4491846502ea 0x49c0bf0c5e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(3,140202431103130),(4,1391947131052039560538594866604990980245880450558754916541521329176580),(6,65893393982529255817584773),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(20,6789194545579405975685),(21,1139529466739392672),(30,972878685320454279),(31,9076843046387410083975),(32,113263121064073),(34,628940642682630719701058314375),(40,92367097757721),(48,1900515973853451041442423496364919258473368922971000848388),(49,9371761210253755842588),(51,1085494517279432839),(54,1085493417767805061),(57,7969898750789071061137),(60,140201759989950),(69,7674638256168252801039),(73,169915421271000922917308744952464781148142422796509631802048036868),(83,1814678264449886429628391664233044392758208296081952915460),(90,136904768495769),(91,96718751587136349269319728),(92,945855437886111891),(106,911162558709727164256689332265),(114,7969898756287098986646),(117,7969822189595405762696),(119,6789163014883583901841),(120,2150128559605231334346751075393563),(121,3137893),(126,8121024606),(129,136905372786904),(130,136904701681880),(131,4503234731298638596562915014361230),(134,96716463925149483541962779),(135,30528845261952103863279645),(136,96718788228421267482746909),(148,1004406081668227212),(150,139100369084573),(153,1148524019529744408),(155,628940642424295230179183345806),(156,4746633541599332956700443394908310),(159,170427993604115),(162,1261024939771830280),(170,27915816387675178209468213299723255812),(171,1648386740299874343),(172,4103510000078896115692321176743685211910930498),(173,106115019817014),(175,122059750908061),(187,7121298999746523029657),(188,140202229358745),(189,62870599741582824055120008),(190,14497210528),(201,10773132750418941878276),(202,51177306242105847302383458256748167174),(203,555361926763833740196267346954354012864516),(211,6198651001499550130217),(212,1026915284316102788),(216,1324083581899038726),(217,1324087980348203014),(222,95668787273862),(223,126455515504774),(228,549962107977742960760864975076935606804516),(234,101716705206406),(236,846776247694729353),(245,28714644866785915709734916),(246,22952009807),(247,2454429083796674144898746511859736),(248,1806001728584532012),(252,72846562326915467196104877),(257,1148543809664974878),(258,9335137994715271078064),(259,2878016373705731522564),(260,1139516820744847513),(261,1814678264449886429630551740868213905272207024698354089988),(262,567643494639579544455698294409163197153308),(263,128452353101016640017170444),(266,1067459227310989472),(270,3969686470582679748221268326546125840978395172),(272,76473708707132228649590936),(274,106106496385048),(276,1648379043718479921),(279,128452426897000134244352014),(291,8892362078356879474824),(292,14610298719827592028177),(293,14610330271413866733609),(296,77078356138427326098120900),(307,8633945523490613641361),(308,8892384591956164354210),(312,13577380161132121882672),(324,115457138711704186097508407),(328,75566940541927565508903058),(357,6268854107402641808629020286150998866926390818258888100114367377147098475939502456856),(359,8412489986024212824094),(360,1144052859924390009),(368,136904701575369),(369,9371950412021949014169),(374,74357719601440902302261449),(378,32038784983802034472189980),(380,8633945525139679756445),(382,8633927506343123763357),(397,623994626029937018011582275740),(400,4650206290807966624812617752350180830123384880),(404,96718788480624496822583325),(408,14093889002891697938463),(412,881518488354874911593370779676),(413,67128610250040862891164607874255290397),(415,8633945526239057166495),(416,9408893426020367302818),(418,614087176448490317032341667868),(422,77078356160941473930887326),(423,1842008532686258180),(426,562167407644506987265062402662039135141938),(432,4722911454162711871520),(439,22885113960),(442,26374602851),(443,887298196832829572),(444,896305396087570564),(445,14631461010),(446,124804368744580),(455,11953940561512800755716),(458,112163609419908),(459,125358017388676),(463,1468216364308684806),(466,9335174030108285902912),(467,113263121064070),(468,126457260597382),(469,126457663250566),(476,1261048029985841169),(477,8560262138234817019975),(482,1139543212245352635),(485,8892362078356879474841),(487,8892375589155761586312),(488,103366035593421751389831172),(489,8560226109437932413064),(492,1044962122512498852),(495,1396185707835744306),(498,77077581330140232613699719),(500,15053020595190753755202),(503,12101519019901194674201),(504,986377388634980484),(505,5132058759699407531524040141357188),(523,1860056472676327497),(527,128457112667268170233217104),(529,112163609419941),(530,1396185707835744309),(542,111225898279992691383640112),(554,77077876378952476202090640),(556,1144046262788145326),(560,1121531562716307637),(571,1010261834662661672072936759362),(573,138554573168781),(574,33615965060128717307392359050545014797190608322564),(575,1139543212245295261),(578,6936846556451733949404567916560388),(591,1148538315596882077),(595,869294244422172825),(603,27112800355),(608,267426484283635819374929559620),(611,206716307021865),(620,75264709141079201391853694),(621,70126220762165797121491079),(624,1071984270166769830),(626,1031423831812808851),(666,235),(667,631419243840446821342454792354),(668,136905708019865),(671,191321265004572),(673,1639371844329504812),(674,1639370194458083372),(683,1080994217999302828),(684,1135039063399170220),(685,1135037413527748780),(689,1648379043718479918),(690,1648386740299874350),(700,131957436235919),(701,16980476027),(702,1144045712428351662),(723,229256362475570),(739,70126147096801536703266948),(742,316949223789671791557744148525),(743,1139543212446818480),(754,4503234734623258391986338714910774),(771,1720445434923409502),(779,140203706269886),(780,138553767559237),(781,9408978994412549038132),(787,124833028297921364977139750),(788,1751936540138848260),(789,1396185707164516383),(790,1769950938648330244),(791,1787965337157812228),(792,869298093920936096),(793,277330607695589446404865884176),(794,1823994134176776196),(795,27985150020),(796,3514711),(797,51680737902630),(798,5152341178370962201361577613508776),(799,170428463505461),(800,97021019899522999416127536),(801,3383390),(807,3547409),(809,3219733),(810,3252501),(811,8892375597402300121224),(814,10367646665915360477216),(816,3514649),(817,3547417),(819,3383583),(820,101167217918125),(821,3514655),(822,3547423),(824,6004316231099598000573751083728900),(825,3318049),(826,17114783798),(828,3219749),(829,3252517),(830,756671264831381529),(832,3350821),(834,3252519),(835,3285287),(837,3350823),(840,3481897),(841,3547433),(842,1769972931565568044),(843,14352044320389790793794),(844,1783483730447679532),(845,14499618272979467206722),(846,1819512527466643500),(847,1842030525603495980),(848,14942340130748496445506),(849,26643038307),(851,27381235811),(853,169878707691573),(856,3547445),(857,2548009),(861,3547447),(862,9224493560170953719986),(864,69276413722676),(865,981897982156210240),(866,3350845),(867,122059281146009),(868,139101174431925),(870,3350847),(871,756685010740740136),(874,72845455265533977341075596),(876,3547457),(877,1751943140833026054),(879,2150183033198643116711202311913476),(880,67797524066769466065261982709740748804),(881,3187039),(883,3252551),(884,3285319),(885,3318087),(886,684616416082755608),(889,3023177),(890,2695238),(891,3514697),(894,3285359),(895,14610298737421724516418),(896,70124818773587398310961287),(897,1026940575633997924),(898,900800198816596040),(901,864771401797632064),(902,7221166768911188023599981050495004),(904,89464348029142593159110694),(906,3514709),(908,10604437637),(910,16980566204),(912,89464680070542517336350758),(915,115457138711703636341669943),(917,138548264091780),(921,1143994578694602878),(923,1080983771162443888),(924,80273342496822),(925,126453636186244),(926,981897982155882520),(927,810728206269186100),(929,3416421),(930,3481957),(931,23958618180),(939,12080037913),(940,657604719426961424),(941,631425893227580086235621040293),(946,139100838887605),(947,3481969),(948,38690090808144070703448096),(951,227057339220018),(952,111229919737759704090804272),(953,107598382910851808959569961),(956,8412562066711552196765),(957,4746561748935957752424567479197849),(961,126034354072493372836585513),(962,1134992872366907445),(963,1026930674324283433),(964,8412544059460740776073),(965,1117012568181407864),(966,136905372786872),(967,107603733124160381808033860),(969,3137630),(975,88520953937936),(976,9335097462319832539309),(977,1396151622304153631),(982,7969880750134456926341),(983,238048428613682),(986,626470505850307387677108060176),(993,1139543210634780829),(999,136905707946137),(1000,626470506108579840553397854364),(1005,140201894068383),(1011,8892371076208741654664),(1017,74357498236005667636035718),(1018,1085498367651127501),(1027,112710479200401),(1032,1148557009711145167),(1041,15053034108739421585474),(1043,27985059917),(1045,9076883578782177681577),(1047,86441664383096057816621070),(1049,9408884439714182586569),(1050,98967322140813),(1051,1148546562806874247),(1052,626470506366951372615381696669),(1054,9335174030110768922792),(1056,1035953266741813289),(1058,74960817064825511073480744),(1060,1139548160786202828),(1061,8634058124478226407589),(1063,1035937876733272169),(1065,8855504633849214927005),(1067,9335133490564545380509),(1073,38690090808144070837764128),(1085,8892303531561723437192),(1095,1860210954664181810),(1096,9408924974860010840240),(1105,1144046262788145329),(1106,14942340133497141215263),(1111,139101979844796),(1116,8449455565305607004329),(1117,1144039663100477509),(1118,8633945523490613698722),(1119,139642339319839),(1120,3837377681476855341064),(1121,1396151622304178207),(1123,247610980104290664207699984388),(1124,72241878047170969462145105),(1125,11438062288574054146079),(1127,1116972980930379896),(1129,36574175475913290428973073),(1131,316949223900316227203116556317),(1141,9408979023553701380196),(1152,8590925918),(1154,8855464075059792781364),(1156,71335183677961894102401192),(1158,1144034165945630846),(1165,96718788228420168440864797),(1166,846777897163497605),(1167,69823140833611887920095368),(1168,108313439240333),(1169,3383639),(1170,12654934852911363571720),(1171,3383607),(1172,2287643984012358393864),(1174,1071984270166614182),(1175,140203706269907),(1176,70729281737446155770658971),(1177,2302046),(1178,423378499294928913),(1179,129754452705332),(1180,3383679),(1181,576530577600528439),(1182,576530575452987423),(1183,833231906056503320),(1184,1067452075250319412),(1185,1139547611097505976),(1186,138549270151198),(1187,833250047998459944),(1188,119307280253000),(1189,119305065267224),(1190,17114833084),(1191,1121515067961442473),(1192,2810197),(1193,1116981226327506974),(1194,11400664334043095466032),(1195,132506051084489),(1196,140204712665269),(1197,833265447134494760),(1198,140204712566957),(1199,8892199939423304261792),(1200,1144046262788087982),(1201,3416405),(1202,833250047998476328),(1203,833201119059836952),(1204,833265441161150488),(1205,977386682523910208),(1206,1144033612632408136),(1207,977367990826237982),(1208,833250051756556328),(1209,140204713017532),(1210,115457138711704185023766583),(1211,14130782456952109105200),(1212,9372026978707803414633),(1213,9408911461862038323398),(1214,6826006960130593456158),(1215,23576710133423741717233668),(1216,1139548158437064845),(1217,132505648308384),(1218,977366891314610204),(1219,139104396026044),(1220,564566551308115938458780082333),(1221,262470492037476332793191841836),(1222,103367068692158524131131410),(1223,103366442524819),(1224,8892199942722308997289),(1225,9408924974860010389679),(1226,139104999710901),(1227,139102919237789),(1228,1080989263015518262),(1229,9371972920119112179817),(1230,139104999612573),(1231,9335106446975810519202),(1232,833250047327371304),(1233,70126110225834137407783044),(1234,1053947328648847525),(1235,3416373),(1236,833258850064728118),(1237,139104395829436),(1238,8855464059666629992472),(1239,140204444549304),(1240,1121531562716209321),(1241,810736453880905780),(1242,1044936279962443912),(1243,1117025213638508696),(1244,8412616104406569263134),(1245,1080989268317249641),(1246,9335137996365948010660),(1247,140204444156057),(1248,1148536666195222681),(1249,8523301086745796616327),(1250,8892402627796627202245),(1251,1126021967331434643),(1252,106115020071066),(1253,9335137996364538290345),(1254,9334921797191997825177),(1255,1121498015665127448),(1256,136905775120448),(1257,70126147164359930502480004),(1258,1148557009711120606),(1259,623994323983129723818510745796),(1260,9335106447525834768546),(1261,1144046255405473857),(1262,105563585773593),(1263,9335097462319832735940),(1264,9335097462319832735908),(1265,1396149973036736550),(1266,9335106447525364908189),(1267,8892393620597372231855),(1268,11437553318590417379366),(1269,74357498236005667501834374),(1270,107598124629397786098835497),(1271,1026930679088717888),(1272,1026930674324283446),(1273,1085498367650955437),(1274,623994626362167588914137268428),(1275,1148555905367113890),(1276,70729281719427357939589277),(1277,186923755470921),(1278,98966515908633),(1279,623994626362167588914137006252),(1280,76473708702628629022220440),(1281,1026930678283411508),(1282,125357747904566),(1283,8634116660276118233255),(1284,1080989261941514281),(1285,869298644079460514),(1286,15200626079025269907526),(1287,1148557008704356542),(1288,9224371956382669463709),(1289,18777556485582551763053622968556306476),(1290,109961632350233),(1291,76473118411324069437014148),(1292,3481929),(1293,12080873497),(1294,1144052852475240513),(1295,103366241058867),(1296,9335097462319832473764),(1297,38486598369318),(1298,111229919737759704493654064),(1299,1396151622304055327),(1300,1148557009711120574),(1301,170437120548902),(1302,1121523316177813670),(1303,1148550411030347951),(1304,2810153),(1305,70377267453983),(1306,986391683225870493),(1307,139104395632813),(1308,9298023808193998979227),(1309,905324691513933977),(1310,792320314938127972792055103505),(1312,14093889002893577035807),(1313,10469425177),(1314,14899871777),(1315,136904768807128),(1316,136905708339401),(1317,89464679944441726964645896),(1318,86869942198326),(1319,9335133490564880924829),(1320,132506050994336),(1321,631420149317294897153206141088),(1322,1144050652847792159),(1323,1148555360443285663),(1324,468414498119122952),(1325,12654934849062871531528),(1326,68915855736172665545162760),(1327,124524082295756912652320816),(1328,118761014763680),(1329,23019094084),(1330,139654889455711),(1331,9076843046387409543207),(1332,19948973304261589440970756),(1333,70376865202270),(1334,846779545021571229),(1335,846776247694729369),(1336,1139548160853319868),(1337,1148557005347536924),(1338,9334921797192333410464),(1339,812120100536059364814025449509),(1340,1022420481855627428),(1341,5172640906439560900463592546566172),(1342,99136086640974748669059080),(1343,124806919266468),(1344,130306625085600),(1345,1085498367650898096),(1346,1085498367449571504),(1347,9408911461862038323366),(1348,99135754491495030840434705),(1349,1080989263015518249),(1350,7416383839136319127688),(1351,1031425481885761669),(1352,30528845261953755143987229),(1353,576530579479601183),(1354,9150233644881339097129),(1355,77077913385045457242562722),(1356,1135039057156775977),(1357,9371702663459204046949),(1358,70729281719427358610702495),(1359,14496825439),(1360,9335106449725394895010),(1361,9076870068535266418886),(1362,4722911454162846089248),(1363,2576128490155799620174094440783916),(1364,77078097884006443725979810),(1365,1135039056150732865),(1366,1080973869852729385),(1367,61147084234341886817455780249299451932),(1368,631423777607526361175199858847),(1369,311992929939422357805041467422),(1370,815249949449183366),(1371,76771438552926975259410462),(1372,1135039062794510441),(1373,1080990362527146085),(1374,140203907547343),(1375,8412616116501197168692),(1376,1135032463845695593),(1377,8412584591856715931801),(1378,1148557009710989502),(1379,103366643876021),(1380,107598567378292548068548676),(1381,170428463505427),(1382,1117018059497611305),(1383,16980082875),(1384,19949194611139032089935876),(1385,207261633232903),(1386,12619050184275017670664),(1387,122060287484057),(1388,7084117217444230316056),(1389,96718788228420168440864793),(1390,74960485212607560323203224),(1391,33617370163613923181022216182276921021219022905374),(1392,1603340298196131876),(1393,1139542110049312935),(1394,170427993694255),(1395,5132063716899214248877074236547224),(1396,106115557138460),(1397,96114251792847536963043358),(1398,9408924972660920287408),(1399,13134550210374026240036),(1400,1139514621720789020),(1401,139100838863012),(1402,139101174407332),(1403,1148557000717402166),(1404,13134568226422339960883),(1405,13135613061535890161741),(1406,1139548157563633689),(1407,10773348927599706152964),(1408,911160443089542838655633596457),(1409,140204713058533),(1410,106115557138606),(1411,626472621470442173132506890264),(1412,107603732844979536310083652),(1413,111225898279992691584786471),(1414,9371815281487770419216),(1415,1603340298196131908),(1416,61149356030105994762009228171599577129),(1417,887308094182588581),(1418,631425893486019157450353451170),(1419,103366442524723),(1420,32039854962522750940889106),(1421,584377824689863841435209760933),(1422,10367538587771379154952),(1423,9335183041156771053688),(1424,5132058769069615777323929222742178),(1425,9150670547930928717944),(1426,76473708761173226027450488),(1427,846783026910630070419324313631),(1428,626473226634512921529914081442),(1429,38690311993429820636045360),(1431,139100368961693),(1432,103366442524835),(1433,869295895300300828),(1434,299612924456388377843566108697),(1435,9408965512754818834591),(1436,140204444549336),(1437,1144046262788169902),(1438,314468810017930061361778638892),(1440,574473697957081921931403395206),(1441,1139548160786006189),(1442,9408843893572164059160),(1443,810717209676251188),(1444,9408961004756541432034),(1445,972891332455694495),(1446,7969898764533436194949),(1447,58337460013468885198307368),(1448,139105000104165),(1449,1148557005818273957),(1450,128453091209504457738747984),(1451,114912388505734),(1452,8855464068462723014696),(1453,103367068692158524131131445),(1454,35893233106135777799276019663875653672),(1455,8560320682280388829348),(1456,1261043631872221192),(1457,8892375604550803300525),(1458,8855193826645483528232),(1459,136904768807096),(1460,229254953140297),(1461,1062977070912282788),(1462,631420150387215060626339782813),(1463,136904701681848),(1464,1148557009912316094),(1465,1148524019999637544),(1466,15200585535083281694728),(1467,1085497268139270320),(1468,911162558709727164256689332241),(1469,1085489569477165209),(1470,224854557499398),(1471,122056462245969),(1472,8590925894),(1473,761192458859642934),(1474,1031430430157873321),(1475,576527276918104117),(1476,136904835407984),(1477,122060287778969),(1478,9334921797192333525152),(1479,1031425481885761705),(1481,1053962173599522951),(1482,111225640025577310529265705),(1483,1080990362527146057),(1484,1724911646188912676),(1485,122060287500441),(1486,9335178529859555410082),(1487,9334921795541790883993),(1488,16980590653),(1489,77077212210581484134981782),(1490,27649900665),(1491,1148557009174192318),(1492,3088454),(1493,753731),(1494,1148557009375518910),(1495,8560329680133324923046),(1496,132506050625681),(1497,140204712566941),(1498,1031427681110368425),(1499,1031427680908943513),(1500,1148555360108077278),(1501,1121531563320213673),(1502,2547806),(1504,8121024582),(1505,7121298999747328344217),(1506,51681207705653),(1507,69827109068831),(1508,139104060186781),(1509,139104999710877),(1510,140204712665245),(1511,16712130686),(1512,13134550210374361751588),(1513,122060287500445),(1514,1148557008569901229),(1515,9408979020800894730268),(1516,188570405363762),(1517,1148557009911931039),(1518,9335137999664684048585),(1519,130305551278212),(1520,262470492037476332790507159556),(1521,22952271903),(1522,402943177485957362418561845933866406166532),(1523,16980476083),(1524,1031430430090764457),(1525,74357498236005667703144583),(1526,132505647915153),(1527,130303739035805),(1528,136904768422041),(1529,589330189420618157237992784041),(1530,132504641339545),(1531,1387199398966370354),(1532,65289410719601851297374341),(1533,38690090826178261294751797),(1534,3689794711241959686197),(1535,864795044384989340),(1536,1067475171974684832),(1537,1135012667871666289),(1538,2150158270770895451292580360273924),(1539,74357830308926942525276326),(1540,262470492037476336092599304198),(1541,2801887),(1542,1148555359906750654),(1543,2801863),(1544,13355712633),(1545,1697987916973531302),(1546,136904701575352),(1547,11363649245956354228265),(1548,1062975421309026341),(1549,89464348029149190027550728),(1550,13134550210374361489413),(1551,123315119551120691390152770),(1552,15975173135897138167840),(1553,99135754491495030840434713),(1554,999917878022242449),(1555,17613609726801645310645872814238875652),(1556,22951305223),(1557,15089756444154457636868),(1559,11806776465076047544352),(1561,88520953937948),(1562,170435509993527),(1563,112163609419913),(1564,122406174453919455710953476),(1565,32039965719552235623956508),(1566,122105418945716624359235621),(1567,869278299422359576),(1568,807226369961993509482862608425),(1569,846849525246439609191826325545),(1570,111225898279992692591681584),(1571,36574175475913290428915729),(1572,564558995263407839904658587672),(1574,126455984930844),(1575,8855252377839759532060),(1576,32039965665502439871234054),(1577,1148557009375518942),(1578,1080934837189615670),(1579,9408974468818124652560),(1580,732949363141852782238491541510),(1581,1333122667527872517),(1582,27716837426),(1583,1139510222533345308),(1584,1540410298191118355),(1585,12618906069084391374855),(1586,9372085538152712339582),(1587,9408979015306088816799),(1588,9334921799391558148256),(1589,9334921799391558148249),(1590,1139516821214765209),(1591,1139516820743962648),(1592,1139516820744962201),(1593,1135012667871715449),(1594,1148557008569237558),(1595,9334953290499256524854),(1596,1148550411634647238),(1597,8412219755750234488856),(1598,132504641314969),(1600,1639370194458222636),(1602,628950013407425894843055022206)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d61548603111d 0x2422e853f0126 0x193c34986bb03de 0x1dfc37b877712c6) (w 0x2df439480c90eea 0x1e0435880cb01fa 0x69c2e5828115a6 0x1602004c0510006)) (q (w 0x54c35f820b0596 0x24e00186290cde 0x1860c680610e21 0xe0c491800307a1) (w 0x12f4049825e82eb 0xb4c0e2876f0146 0x82c03d82f3014e 0x5d4209841b0832))) (q (q (w 0x12140a98061035a 0x248c14983830712 0x3240c6828118ba 0x19bc3248b7d0f32) (w 0x2fc31486bf0d4a 0x122460f40618006 0xce422e838900c2 0x3240c6828118ba)) (q (w 0x7240018b7d0e52 0xa6405f86350c5e 0x31745698009031a 0x170c0d382810196) (w 0x1dd407e80510006 0x193c35886930d76 0x1ddc3a189630f02 0x262e5877d0ece)))) (q (q (q (w 0x2c645fe84790edd 0x2fc491800308ca 0x159c603406198ba 0xfa203dc5c10972) (w 0x24e0018b7d03da 0x28e1ce80550779 0x1b2c0a8833d06b5 0x29e34e81f10ce6)) (q (w 0x54623283b117c9 0x2bdc6278259155d 0x54e00188a117ae 0xcea0bacc751141) (w 0x62630f8257029a 0x1b7c0d3c39d08c9 0x310a0e4c00103da 0x318c05181ef95fe))) (q (q (w 0x1b9405e80c718a2 0x1a8434d8c3b0cfe 0x2bdc031420b88b6 0xb2e2418aae84bf) (w 0x1da20bac1751129 0x54c169c1170226 0x5d45ca82590c46 0x172c3be876710ea)) (q (w 0x123c0e48be082a7 0x25b44ab42d58916 0x2bdc3f1891311ca 0x97c05e82d50702) (w 0x227c44c80250006 0x1a240a8425f890e 0x72436f81518cfe 0x122c2478025114a))))) (q (q (q (q (w 0x2e5412c8623087a 0x1a4c001887504be 0x1d9c3ba89230f02 0x227c0a9845d0efa) (w 0x54e2e5877712c6 0x16220bac175113d 0x17cc29d87cb16fe 0x295a12fc5e7101a)) (q (w 0x2034194831d0cea 0x1b642f3899d0fde 0x188c45085cb0f02 0x54c43a817504b2) (w 0x31bc4464153913e 0x227c0a9817590ea 0x724350815082a7 0x54600180250702))) (q (q (w 0x10c416bca890f4d 0x21f40a884af1762 0x220c243888516f6 0xbce40587c902c6) (w 0x316c001815108f9 0x11741698aae8677 0xbcc169c2590676 0x1e0434980031106)) (q (w 0x1dd4491877712c6 0x1df43b3877f0dee 0x123424484910b96 0x2dea179c1530c3e) (w 0x1ffc3fb833b82c6 0x16c4267433d8fca 0x58c5bd8892877b 0x226444d880d02a2)))) (q (q (q (w 0x1e0434984870f96 0x12442e587751246 0x31420a8c48d0912 0x28c44943d1817a) (w 0x58c3f78b7b07a2 0x225444d880d08fe 0x121c00187cb1132 0x258c22e877f0dee)) (q (w 0x12440a885cb0eee 0x5461798153091a 0x187c0a88b9505a5 0x258c3c086930006) (w 0x1d9c3ba89230eee 0x123424485cb0efa 0x14444f817502a6 0x1dc20a8c00901fa))) (q (q (w 0x188c25785f30862 0x222c5a385e704b2 0x45608a8aa482a7 0x23fa0bac6030edd) (w 0x15d44ea42d380f6 0x106e4ec82f38b82 0xb3c5a8884d11ee 0x179c2fb85f3043e)) (q (w 0x140426742cf8a6a 0x1ed223ec547087b 0x22aa242c79f14a2 0x25644a688310836) (w 0x5d4565441b8a6a 0x151c4584175850e 0x16164ca85f31152 0xd3c01380210395)))))) (q (q (q (q (q (w 0x7b45594021827e 0x9e48387751246 0x188c62d832915a1 0x22122f1c00304b2) (w 0x21fc445888100f6 0x242c16988f48c93 0x2c644bf42d391d2 0x7c1e0464b804a)) (q (w 0x18c5688a7b0ccb 0x117410583d107f2 0x178c32482d30c96 0x289c56581ab035e) (w 0x1aec36c8003064a 0x1ddc4b187810d26 0x11941cc877f0dee 0xb4e2e587751246))) (q (q (w 0x1fb443e80bd1631 0x17dc5c5830d08d6 0xc343f6466f9106 0x117410585f70906) (w 0x222c43b85e70cde 0x19be00187c91106 0x122c23282d30836 0x1dfc37b8491091e)) (q (w 0x1ddc4b187751246 0x121c2e587810d26 0x216410488b68ce7 0xcb41aa46a58fc6) (w 0xb5436f80b31596 0x1194245848f0922 0xd9a16ac0251246 0x14d4159817314a6)))) (q (q (q (w 0x19bc33986a486ab 0x248c3bf86f708ca 0x1a4c3bb89630eea 0x122c16985cb0f02) (w 0xb4e2438491091e 0x178c47d807b1221 0x289c56581ab035e 0x234052466f864a)) (q (w 0x1eec54c80b112fe 0x3b4228872b009a 0xf2c5fc84b1007a 0xe041ff88e308d6) (w 0xdfc01282d507ee 0x1e0432786bb090e 0x248c2328399091e 0x23c448385cb0eea))) (q (q (w 0x23644482b302e6 0x120c5748b3306a9 0xacc046845d0416 0x23c4532866f116a) (w 0xb4c48388890fc2 0xc090848f0916 0x1e0434986bb0db2 0x1dd4491877712c6)) (q (w 0x2362e5877f0dee 0x6bc01cc0390ce1 0x6bc01c8464814b 0x221201cc6790c5a) (w 0x15742f184e10a02 0xab439381ab035e 0xc9c565861f0732 0x58c0a9888108ca))))) (q (q (q (q (w 0x121c3e4887f1016 0x1e0434986bb0db2 0x1d9c3ba89391246 0x54404685cb0efa) (w 0x2c602880fd0012 0xb3c12c86230b11 0x29436d4153875e 0x1b841c786810dba)) (q (w 0x54a105c3db07ce 0x1d9c2f385f30a76 0x30620a9c5cb0efa 0x188c2c481cf0a76) (w 0x11f448942d384b2 0x23f447984b905a6 0x82c1d783b102a6 0x1e0434984870006))) (q (q (w 0x1df43b3877712c6 0x1194012837f0b96 0x1dd4491800901fa 0xe041cf41538b96) (w 0x119462e8ab305ab 0xe437480050166 0x54c249872d0e62 0x1a4c00480fd0006)) (q (w 0x172c3ba89230f02 0x1dd449181ed004a 0x240a8808d0b96 0x54e058805101fa) (w 0x96431182cb1565 0x18a165c475172a 0xb2c1678ab70906 0x1df43b38487082a)))) (q (q (q (w 0x117423284750b96 0xc046877712c6 0x54c2e587751246 0x14407e800902a2) (w 0x6bc1a740b18162 0xc9c5658197055a 0x942e587810d76 0x93c34a41538006)) (q (w 0x158c568875518b6 0x6b429785e307a2 0xab43938285035e 0x187c19380030552) (w 0x45c089835a832f 0x65e0cb845c849f 0x12341938acb02a6 0x1e0434986bb0db2))) (q (q (w 0x1dd449c877712c6 0x6ac03d42cf8b96 0xb4c33b89110ce2 0xe741d783b10c52) (w 0xe439684930416 0x1ddc4b187810d26 0x1df43b387751246 0x12e41bf89190b96)) (q (w 0xebc471420b91e2 0x2aac282855d01aa 0x1ec27184e71222 0x12e4105813f0356) (w 0x1d9c3c086bb0b82 0x246447885cb0efa 0xc23288fb0732 0x2342e587751246))))))) (q (q (q (q (q (q (w 0x54401282cf0162 0x7b402880fd0012 0x3f42e587751246 0x2fd454488e281ab) (w 0xfe4165891118ae 0x117423a802707ae 0x207c48c816301aa 0xc16780b10fc2)) (q (w 0x1dfc37b877712c6 0x2342e5877d0ece 0x14407e800902a2 0x3562b987368163) (w 0x352105c6a51115 0x3562e089d50ace 0xb2e405861b10ed 0xb3e243820b0836))) (q (q (w 0x2214169c4b90879 0xe3e43f88811282 0x7f21a0c5350681 0x14d419f41fd8a6a) (w 0xffe29a875a867f 0x27fa21ec53513f1 0x14d44f2447d8a6a 0xbf629a82fc8bc7)) (q (w 0xbe230dc53513ad 0x14d44fa42f98a6a 0x19be29a89a48c9f 0x2a82338c5351539) (w 0x14d44ec46738a6a 0x1a9629a8ab08cef 0x267a008c5350021 0x14d413346cb8a6a)))) (q (q (q (w 0x5e29a801684cf 0x20da00dc5350035 0x14d459046db8a6a 0x1b7e29a8b288dbb) (w 0x9a2370c53514a5 0x14d458a42698a6a 0x1c2629a8a968df7 0x2db2388c5351261)) (q (w 0x14d45ce47258a6a 0x1d5629a88bc8ea3 0x2e4a3adc5351071 0x14d409c47698a6a) (w 0x1dc629a877a8273 0x2fca3bdc5351095 0x14d450347b58a6a 0x22b40b18b9e8a6b))) (q (q (w 0x20de42387d91032 0x2b9412482010c65 0x29462082850cf6 0x192c58c8ad318c6) (w 0x1a4c35d80390dca 0x943ba89230f02 0x1bac16a86a08493 0x9240028175096e)) (q (w 0x1dd4001838f106e 0x12241bf87810d76 0x19ec1254249891a 0x2b4c0528c41050a) (w 0x192c58c82d58dca 0x248c3c086930072 0x2892319c0250eea 0xcbc3518bc90496))))) (q (q (q (q (w 0x2b2c0ba87ed0c0a 0x220c43b8633017a 0x1d9c3c086bb0eea 0x20e624684890efa) (w 0x92c35085410b05 0xcbc25b86a30d32 0x2b2c0ba81ad0c0a 0x20e441b8633027e)) (q (w 0x122400182490c3a 0x1d9c04682cf091a 0x1dd43c086bb0efa 0x23416742498b96) (w 0x2c40a8867d01fa 0x1992125c1c10012 0xa143b742cf87f2 0x1bac34e83750bc2))) (q (q (w 0xe7c57282530dca 0x25fa129c00118b6 0x1aec129803905aa 0x1dd449187810d26) (w 0x30ec1678ad084a7 0xb3e00180a307a2 0x261c26684e311ed 0x16c42da82a30bf6)) (q (w 0x31ec0d585850b52 0x8c06381cb15e2 0x1a6216ac399003e 0xa1433d8ae50402) (w 0x2b4c63180a51882 0xb5401c897f0dca 0x1aec00182cf04a6 0x1dd449187810d26)))) (q (q (q (w 0x1234244877f0dee 0x1ddc4b1845d0496 0x2c441b8bc10b96 0x3f40048151011a) (w 0x83a01cc1c10cfa 0xe7c1e081c50386 0x1b1434f86eb05e2 0x12dc201840107f2)) (q (w 0x30ec07a81ad065e 0x2cc09f8acb02ea 0x20dc01c8005017a 0x1aec3be87750006) (w 0x2343bf86f70f02 0x122433e80090162 0x258c22e824b091a 0x2f040a885cb0eee))) (q (q (w 0x221201cc1c101fa 0x71424285ff155e 0x2a241e8813f1596 0x21f405182cf0782) (w 0x2e2c257846b0862 0x1f2444188771366 0x121c001845d0072 0x1ddc4b187810d76)) (q (w 0x1df43b3877f0dee 0x240a8808d0b96 0x123424480b10cfa 0xe60e080fd0496) (w 0x248c01c824908c9 0x240a885cb0eea 0x70407e80b10cfa 0x29614286268073)))))) (q (q (q (q (q (w 0x21dc4458c671101 0x2bac3b740f59016 0x23d462988fe838b 0x2b2a107c90b172a) (w 0xd3c0d680b3038a 0x8636680250042 0x210a0e2c1ef18c5 0x20fc42c884d00f6)) (q (w 0x2ec43d341ef8302 0x5460e081508493 0x185c1b385751609 0x1a8c0ba424b868e) (w 0x7241f486ff069e 0x92c48c8489091a 0x23ec40f89450566 0x241c44487e1116a))) (q (q (w 0x121c33e80030012 0x1aec01c81c101fa 0x172c3ba89230f02 0x820bac02502a2) (w 0x19e41ba86e9038a 0x124c39687310e6a 0x1caa010c0251246 0x2fe401e80e7019e)) (q (w 0x251447182b308d6 0x299444487e1116a 0xf6c1c080210bfa 0x2407e817507ae) (w 0xe40e0867d0006 0x1e0434986bb0eea 0x282a010c1510b96 0x5cc1aa836b046e)))) (q (q (q (w 0x23401041758566 0x70433e800901fa 0xb3c0e2402182a2 0x1b9c05e80c707a2) (w 0xfa437f8c3b0d02 0x1a4c33e80030012 0x1bdc3ba89230f02 0x258c22e84750efe)) (q (w 0x70407e85cb0eee 0x21c1338770838b 0xa9407c802f0432 0x2ba459984a7023e) (w 0x120c40188890566 0x207c4a281c507ea 0x2433e87e1116a 0x8422e80390382))) (q (q (w 0x7162e5877712c6 0x7141eb848d004d 0x117423a80390006 0x172c3bb89630042) (w 0x19f4004808d01fa 0x241c0e080fd02a2 0x59c3e040218072 0x5d430b403982e6)) (q (w 0x4439f408d8dc2 0x71612c858882a3 0x820e4c3230d39 0x3162010c1c10162) (w 0x334000801f0046 0x1f244d982488003 0x2c618283668047 0x1f2c4498b7b1135))))) (q (q (q (q (w 0x195434280008433 0x262c1968ab28003 0x8944464253954e 0x8960e0867d0012) (w 0x222216acae91785 0xe416a80f581ea 0x122c2448ad90dda 0x119418e84151812)) (q (w 0xc0028acb017a 0x92c47d42d5890e 0x31a2125c81f1232 0xe4159824b060e) (w 0x121c56c80f5187e 0x123c24586fe81eb 0x92e1c4800301ea 0x89c129848b01e9))) (q (q (w 0xab40c584151882 0x18bc0d78c6308ca 0xb54349824b0dce 0x11741c48003071a) (w 0x248c3bb896313f6 0x131c3c086bb0eea 0x3f400482250042 0x2cf207ac1c10cfa)) (q (w 0xa14156818b066a 0x89e56981af18c6 0x122424686ff0c5e 0xe341c482d501ea) (w 0x258c49189fb08ba 0x1ddc3ba86bb0d26 0x3f411284c70f02 0x70433e80030012)))) (q (q (q (w 0xe741e840f58042 0x119423588e30497 0x1b24013848f095a 0xc62482b30906) (w 0x3f423a84bb090e 0x8426387751246 0x3d433e8c3f02e6 0x1fb2129c1c10012)) (q (w 0x123c01183d1149e 0xb2c50180a31512 0x12bc235843110fa 0x94c444888b1716) (w 0x19f40018c3f02e6 0x1bdc25d80fd090e 0x3d401084c70efe 0x22da011c1c10012))) (q (q (w 0x8c43b88b50836 0x70407e84870012 0x89e11383d08047 0x1f8456188030906) (w 0x1aec07a84bb0006 0x1dd449187810d26 0x12340108225098e 0x70433e80fd0046)) (q (w 0x11c421f873c84a7 0x12b42fd85e9080e 0x1b244ca82b3095e 0x121c2e18253060e) (w 0x3f401184910072 0x2bba129c1c10cfa 0xf4409f8c3b0386 0x280c05183c1059e)))))))) (q (q (q (q (q (q (q (w 0x12bc235843110fa 0xe412987c91716 0x121c33e80030012 0x1aec07a84750976) (w 0x1bdc3bb87430f02 0x8411284c70efe 0x3f4011848d0922 0x6bc0e6413f8382)) (q (w 0x1eac1a7825b009e 0x1b9c458845118c2 0x1bfc1f48bf50962 0xe0c1c489ef12d6) (w 0x12ec2438003071a 0x1e0434980f508ea 0x89426387751246 0x203c0b1848d0042))) (q (q (w 0x1f3407e80230922 0x13e09f81c10cfa 0x11d400182271875 0x1e0434986bb01ea) (w 0x8c24687751246 0x8411284c701fa 0x120c5788b088047 0x21dc45a804f0046)) (q (w 0x131c3bb8743027e 0x840e0800901ea 0x13e5f785568047 0x17cc22784470aad) (w 0x3d62f3895d0952 0x4fe008801b0e71 0x1f2c23580f51141 0x11ac07a41c39126)))) (q (q (q (w 0x121c33e81c2839b 0x258c4fd84bb01fa 0x840e085cb0eee 0x7040048875113e) (w 0x8960ae8ae68387 0x89e0e0867d0f95 0x2433e8c610001 0x1dd449187810d26)) (q (w 0x3f4373848d0b96 0x30943d440018382 0x58c23580010312 0x1244243880d1126) (w 0xe2424686a10dfe 0x70c001848908ba 0x172c3bb896313f6 0x89c07e80210046))) (q (q (w 0x8641c183b68003 0x104c20c81631602 0xc559880d082a 0x19d41a641c3890e) (w 0xbfc0e181210433 0x2284539894d0906 0x227c23a8353090e 0x1d9c3bf86f70042)) (q (w 0x1f2c01185cb0efa 0x70433e80fd0002 0x70e0e0800910ea 0x89625d82250f7d) (w 0x964190811506b1 0x5945d887dd022b 0x120c35081890f36 0xc2e187c1044a))))) (q (q (q (q (w 0xd4c01084870cfa 0x1d9c3bb87810db2 0x423a85cb0efa 0x70407e848d0922) (w 0x227c01181c30c3e 0x2bbc0c38c5e844b 0x3f2113c7431876 0x1ddc0108003022a)) (q (w 0x1df43b387810db2 0x226a08ac61f0b96 0x1e7c08a87a91762 0x89c24186a10312) (w 0x842438003044a 0x423a85cb0eee 0x70c07e848d0922 0x21f2112c89f0046))) (q (q (w 0x221463e8bb105ae 0xe244138401038a 0x922113cc3b0fda 0x45435088850312) (w 0x202c0b182270906 0x123430f82250f92 0x423a81c30922 0x121c33e80030012)) (q (w 0x1bdc3bb802101fa 0x172c3be87670efe 0x289a000c1c10046 0xc5598c09035e) (w 0x27ec00087810d76 0x1ddc4b1845d0712 0x105401080230b96 0x6c395411581fa)))) (q (q (q (w 0x10fc3b480110313 0x207c4e081c3888e 0x3f408a84730916 0x27ec471846b1232) (w 0x842e5877712c6 0x11940e0867d0fc2 0x8962e587751246 0xc8c18f81f10e61)) (q (w 0x16943d182a90926 0x30ec5778afb0316 0x1e0435d80210006 0x172c3bb874312c6) (w 0x3f423a80010046 0xf5c247802683e3 0x169460e862e844f 0x289c3d18acb035e))) (q (q (w 0x120c01386ff064a 0x89423a822703e2 0x1aec010800301fa 0x172c3bb87430f02) (w 0x1192013c0010046 0x1dd44918225822a 0x17043eb42278b96 0x2d4c56e4249958a)) (q (w 0xd2c1a4867703fa 0x89c24587c10492 0x170c3e287c90fc6 0x3f424380090cfa) (w 0x704011802706a6 0x10c42ae8b0084a7 0xcf42e089c113aa 0x267462687e5130a)))))) (q (q (q (q (q (w 0x10fc486425b8bce 0x58c25582cb888e 0xb3e410896d11ca 0x58c16ac46b0959) (w 0xb3c12d880b10fa 0x119408a84730916 0x248c07e84870012 0x9c3be87670eea)) (q (w 0x172c3bb896313f6 0x94c01081c10046 0x6c00b873a822b 0xcec489425b8022) (w 0x236a16bc82111ca 0x12bc235840701aa 0x3562f385f3095a 0x14a4580846b1191))) (q (q (w 0x185c2e0855d11b6 0x188c194831d14ae 0x58c06a857f04b2 0x3562f381c10b86) (w 0x3d64b780f51025 0xbc625d848701aa 0xb3c17880d51015 0x121c004822708e6)) (q (w 0x1e0436c84bb01fa 0x27ec013877d0ece 0x94c010845d06fe 0x172c3bb8963022a) (w 0x89206ac1c10046 0x248c07e80d50916 0x314206ac5cb0eea 0x289c0f88acb035e)))) (q (q (q (w 0x1aec001848f064a 0x401185cb0f02 0x1a9208ac0fd01aa 0x25742e082490696) (w 0x1f243f187d70f82 0x210c33b42258f8a 0x275430b85c10696 0x12bc20388490b1a)) (q (w 0x179c2f9894d02c6 0x205c2e0834c844f 0x89e4a682ff044e 0x10645808adf0e19) (w 0x1ddc3a181f10826 0x1df43b38225044e 0x45433e80090b96 0x8c1a9802701aa))) (q (q (w 0x3f424380210976 0xedc16b41f18382 0x104c20c8b0115be 0x7c42418ab3082a) (w 0x1bdc1a98003044e 0x1df43b382250efe 0x35423a81150976 0x8401185cb004e)) (q (w 0x19f400480fd090e 0x159c58840d58382 0x12bc4ea84310aba 0x202c44081630b82) (w 0x45411280d51116 0x121c004867d004e 0x172c3be876701fa 0x3f2013c1c10046))))) (q (q (q (q (w 0x4011802702a6 0x12341938acb032e 0x258c49c8001004e 0x1dd436c86bb0d26) (w 0x8c2e587810eee 0x70433e800901fa 0x8e42382088003 0x172c3be8767041d)) (q (w 0x3f42438023115a 0x24441867d0fb2 0x2600089070382 0x2e2c47f8b951159) (w 0xe0c46e846b17ea 0x1df43a18767161e 0x20640b185cb0eee 0x43ec80090922))) (q (q (w 0x19f407e84870042 0x1443e340018382 0xd1c05840098002 0x1d52010c15d0562) (w 0xd1c1b5836705ee 0x1f343f187c10072 0x200a011c9690f8a 0x22d4010c81f0042)) (q (w 0x8c48c80c1004f 0x2cd2011c0090002 0x172c3bb896313f6 0x1f8444f80519756) (w 0x2222011c023091e 0x8c06ac7e1018a 0x21dc06287cc8047 0x222c06287e2822b)))) (q (q (q (w 0x65e000887082a7 0x238a0f8c28115a5 0x1ddc4b189fb1476 0x104c1db42098b96) (w 0x7c45be420f882a 0x9dc4af8670844b 0x3c00a872a844f 0xdb418183408493)) (q (w 0xd041b3425386d6 0x94c130826d1416 0x1c141b789fa84a7 0x65c0b98208859f) (w 0x8c0cb82bd0046 0x1dc29286568047 0x229c4b5837f0413 0x21ea178c9fb08ba))) (q (q (w 0xc862358077181e 0x2d7a011c0231169 0x2ba2194c19f0a32 0x23c43f08b850182) (w 0x5bc0b387e4865b 0x24011832c8677 0xdb413683408047 0x8c06a432d86ce)) (q (w 0x60c0bf82a08047 0xd1c0b9808c868f 0x922046c487057a 0x1c9440142498032) (w 0xd5615e8487103e 0x258c4918b5b08b9 0x172c47187770eea 0xc1aa848b1476))))))) (q (q (q (q (q (q (w 0x5cc44480c9057a 0x9240118197011a 0x66c2a584d68047 0xd0c1b5408d8a32) (w 0x2fa45c28a0b0eaa 0x8e0118918832f 0x16bc2da856f0c21 0x2edc18d82a105fa)) (q (w 0x1ac0f34249833e 0xf6c2494343872a 0x8c45a435587ae 0x30453987568047) (w 0xf5e5998a7486eb 0x20a450d87251015 0xf6e060833b07ae 0x142201ca011435))) (q (q (w 0x100c15883db091e 0x121c2e18c3f06ea 0x1efa1bac4bb0012 0xdd406280c91402) (w 0x8c25d84870b86 0xcfc3aa836286eb 0x304500880486c7 0x12ec1ba83db8fc6)) (q (w 0xdd601184870b86 0x121658380c9187d 0x31443f82211435 0xc1c5c28344898f) (w 0x170c24280c1098e 0xdd40048023090e 0xffc1458754868b 0xc1c59882a5053e)))) (q (q (q (w 0xffe37d899086eb 0x1216008801b0d9d 0x258c4fd86c710c9 0x131e00085cb0eee) (w 0xbec1a0875506d5 0xb3a294c32d0616 0x6400780151476 0xb3e15e81730a52)) (q (w 0xffe1838b3107fd 0xc1c59881730659 0x26cc294432d857a 0x14a22a0c2bd1052) (w 0xb3c263458582e6 0xb3e2438023068a 0x216c0648bcd0fd5 0x2f541a0861702ea))) (q (q (w 0x5d6000882510ce 0x3c00a8bcd0039 0x5cc06485290032 0x5d41968541057a) (w 0xd140118487059e 0x46c16f8754802b 0x201418689cd06ce 0x216406b820b0192)) (q (w 0x1b2a00ec173057a 0xc1c5c6817584c2 0x5400e88728417 0x560118001068a) (w 0x1f3408a899d13b9 0x8c00a88b70bce 0x98659b86a4822b 0xb3e33b834b145d))))) (q (q (q (q (w 0xd32196c34b03f9 0x22aa1a2c5af0516 0x15061a684c78b82 0x15041a584c71589) (w 0x121c4a682ff0cee 0x101c2f944c79062 0x1f6c03c849f0d86 0x178c2a085e70696)) (q (w 0x5ac257894d0602 0x131c43b80c90fe2 0x45445b8831090e 0x1f2a00ac0150046) (w 0x45643a8023818a 0x131e3e080c51015 0x2d7a2a0cc29069d 0x23c4471819f0a3e))) (q (q (w 0x2ec2a08b608bc3 0x2acc1f487e10c4f 0x540f686338006 0x1dd449187810cc6) (w 0x1ddc4b1845d004a 0xec44bf46558b8a 0x1e0433180db1852 0x17143ba892308ca)) (q (w 0x1d448f88fa8763 0xdfc25d86190386 0x1dd449184650732 0x2ec1d8814f0f76) (w 0x1ddc4b1845d004a 0x11c460041c38b8a 0x1354187851f0ab2 0xca41528a7f09a6)))) (q (q (q (w 0x5740e188f1033e 0x207c3f080c11006 0x19541f084730916 0x5424385c30012) (w 0x258c22e837f0006 0x1192187c5c50eee 0xc945138acb1856 0x23ea1d8cab307d2)) (q (w 0x67c53f84d30a0e 0x207c0b18a3b0c32 0x227c0f683b10916 0x54000830f10e2) (w 0x248c3c086bb0006 0x1174012837f0eea 0xc3e2e2877712c6 0xe041c4837f0bc1))) (q (q (w 0xc3c438896308ba 0xc3e2e287770002 0x23ec1ecc50707b1 0x11cc0e188f1033e) (w 0x198c00180150c66 0x1174012837f0f02 0x119420a877712c6 0x443882b70fc2)) (q (w 0x17143ba8923061e 0x134c25c88fa8387 0x23c4471819f0a3e 0x21c40e183890702) (w 0x1ddc4b1845d06fe 0x6220e1c0010b8a 0xf3a0c4c011002e 0x2e4292872b00de)))))) (q (q (q (q (q (w 0x26c09a812f08e2 0x10bc30b892f0962 0x29440c4856d0886 0x11cc245881f02ba) (w 0x200c1cc84150762 0x170c3f080c108ca 0xc8430c40b9890e 0x4be1bf82b70652)) (q (w 0x6145b08261103d 0x134c02685ab0b62 0x67c28c808d048e 0xe041cc88f111c6) (w 0x1f8405c84650712 0x11741bf8025025e 0x1aec33189631246 0x172c3c087770eea))) (q (q (w 0x28745558871113e 0x5424380010386 0x11ac07240b98006 0x654100835881cb) (w 0x12dc2d3412f8532 0xaac19181b0826b 0xbac34e41958552 0x1a240ca41c385ce)) (q (w 0x7c414082018c6a 0x444f8889017e 0x943c086bb0006 0x172c3bb896308ba) (w 0xfa205cc0150172 0x28ea123cab30c4e 0x1dc43d426182d6 0x1d42190c46b061f)))) (q (q (q (w 0xf3e4ea8ac50aea 0xf862f387c50b82 0x1f8c05c84870fae 0xec5158a568963) (w 0x13563fd897f0b82 0x1054028899d0fca 0x2e42f38a7308ca 0x248c3c086bb0006)) (q (w 0x30406189fb0eea 0x172c3bb89630176 0x57425745e18962 0x11cc41082cb0c67) (w 0x119420a83b100a2 0x178445088e5100a 0x1e0435d8003090e 0x30c4fd87751246))) (q (q (w 0x258c22e83890182 0x5425885cb0eee 0x14642a384d680a3 0x67c1ec87fa8597) (w 0x2e42f3899d0ff2 0x258c22e837f0182 0x802239c5cb0eee 0xc4c151827f15a6)) (q (w 0x22844798805033e 0x11cc3c086bb0006 0x117401280c10176 0x12c42e5877712c6) (w 0x2e400a800100a2 0x2cc0ca40518012 0xec2002c0cd000a 0x2192100c48f0916))))) (q (q (q (q (w 0x121c0008873039a 0x2812239c0510172 0x28ea0e6c8a1039a 0x248c0f644b182c6) (w 0x1fda2f0c5cb0eea 0x236a32ac7e50962 0xd2c51d8a570b82 0x3d42f382b702c6)) (q (w 0xd1c25d894d0cee 0x12c441040f5856e 0xec424580f51176 0x1dd435d89230bc2) (w 0x121c0e685cb0f02 0xadc00180b9002a 0xe0c1c4838d08e6 0x82207ac0510976))) (q (q (w 0xbfc10c41cd88d6 0x8661b7845c8413 0xd2c56240f581ea 0xa8433b85af068a) (w 0xd160cf8347176e 0x228442e89a1112a 0xdbe14983530002 0x30920aac15508c9)) (q (w 0x162412e87a502e2 0x21b40aa83f707fa 0x121c432846b04a2 0x15120aac86706fe) (w 0x15742c0858704aa 0x21a43a785c113aa 0x9461d7839d0c5e 0xd2430b85790279)))) (q (q (q (w 0xe3635281fd0b82 0x17d21d8c34b1745 0xec433b838d0aaa 0x11921c6c5e702c6) (w 0x248c001886d04a2 0x172c3be87670eea 0x185a128c3810002 0x15bc40483f78696)) (q (w 0x29c4172867711ae 0x1fac05e815504a2 0x21cc43385e7133a 0x248c2438001104a) (w 0x172c3be87670eea 0xadc1a24155804a 0xff62e088e684a3 0x235c40a834b14ae))) (q (q (w 0x25343fc82e50cee 0xd4c2f38251133a 0x23f2239c2b7068e 0x67c53f84d30a0e) (w 0x55415b847311e6 0x21b20aac37f090e 0x11ce43988671606 0x94447683fd11d5)) (q (w 0x23cc19489da87fb 0x188c23982b707fa 0x258c22e837f02aa 0x3d41b785cb0eee) (w 0x541a984870002 0x2212028c0510172 0x1f2207ac7dd018a 0x55650d87bf0192))))))))) (q (q (q (q (q (q (q (q (w 0x5741ad8325098d 0xb9420384af0282 0x179c4a685f31092 0x131c0ae89b702aa) (w 0x170c25d83890402 0xd6e0aa8025090e 0xdbe43f80c50fa9 0x26d42ae83f70bc5)) (q (w 0x10c41e383c90b02 0x57425684af08e2 0x2b6c31f87c8878f 0xf1c07a43c9864a) (w 0x14ec1e48b03098e 0xdbc4a685f305ca 0x1b64001848706b6 0x1dd449187810d76))) (q (q (w 0x2422e877d0ece 0xd4c2e182c9022a 0x258c0a981550bce 0x5402885cb0eee) (w 0xe2410042c98172 0x2c0c0ae836f098e 0xb2431180f5136e 0x170c08a815302aa)) (q (w 0x1aec00180b9090e 0x943ba89230f02 0x172c3bb896308ba 0x155a0a9c01500a2) (w 0x47c2fc807f0102 0x3841dd846480ff 0x6400787388593 0x7f404187388033)))) (q (q (q (w 0x47c08d80f901ee 0xa0c03040198032 0x93412a825d014e 0x2c9c4fd862304be) (w 0x11ac172889318ee 0x1fbc0b584ad129a 0xc24388750192 0x1dd449187810db2)) (q (w 0x258c22e877d0ece 0x5402885cb0eee 0x18605c815301ae 0x280c053c16b05a9) (w 0x29e053886484bf 0x12f40d880a50d31 0x31142c0824d04aa 0x160a052c4130832))) (q (q (w 0xc8c12689e3045a 0xa6417382eb0d32 0x11e42d384bd097e 0x188c14080a51566) (w 0x1a240008194814b 0x117401281f10c6a 0x1ddc4b180bf0006 0x1e0435d80610502)) (q (w 0x121c12f80150b96 0x172c3bb896308ba 0x202a0cac15300a2 0x11ac1c482011736) (w 0x97e2438a0310fe 0x1a244fd80a50679 0x18bc3d187f906aa 0x32405f87350c6a))))) (q (q (q (q (w 0x97c11281f10502 0xc2438001032a 0x248c3c086b10d76 0x943be87670eea) (w 0x172c3bb896308ba 0x1840a9801500a2 0x12e429a8536832b 0xc0418a83991102)) (q (w 0x97e414894d08ca 0x22141cc83cb10f9 0x80446984650702 0x5c440587a7064a) (w 0x1aec001814102c6 0xdfc3ba89230f02 0x1ddc4b1845d004a 0x1840a980150b96))) (q (q (w 0x28ea141c051032a 0x1dc28f80e50592 0xb9e25d8b4685ab 0x311456a825d00bd) (w 0x159219ec6230002 0x1624126c581049a 0x14ec1adc465075e 0x17040ff86a48777)) (q (w 0x20a41ad88810a8a 0xeec4b98bff10fa 0x19143a6875d067a 0x21f425d86290c6a) (w 0xeee24383530c46 0xe041dd82011015 0xb5443e82e7034e 0x97c3f680bd0506)))) (q (q (q (w 0xc05c800110b6 0x1dd449187810d76 0x1df43b3877f0dee 0x258c22e802506fe) (w 0x5402885cb0eee 0x654030815301ae 0x188c19e835a84bf 0x2c0c2f9886d0a76)) (q (w 0x4d2141c5e70002 0x1ddc19e8ab308f2 0x1dfc37b87751246 0x1cd41aa877d0ece) (w 0x1aec14087a3044a 0x18d431486450f02 0x4d605f85cb03e2 0x1f6c03c849f0e6d))) (q (q (w 0x21342a981fd0696 0x17cc1018301062a 0x179c4a684af1606 0xb2c1728bf680f3) (w 0x4d403c87ff14e2 0x19144638c330506 0x1d7c31487a306aa 0xa0406480bf0e6a)) (q (w 0x12ec12f822503e2 0x121c2f38061032a 0x1ac435d80030172 0x1bdc3ba89230f02) (w 0xdfc3be87670efe 0x1ddc4b1845d004a 0x54c06b80150b96 0x27ec05282d680c3)))))) (q (q (q (q (q (w 0x18d4344862f090e 0x258c05f845d004a 0x4d4642891280f3 0xd5403c88f3118e) (w 0x2fc39a87a3100a 0x8940f882810192 0x35c03088a11116 0x1d9c22e802502a6)) (q (w 0x1df435d86b112c6 0x172c3c087770eea 0x5424380010006 0x253200ac0510172) (w 0x29c3f540518bc6 0x25645d987f080c3 0x296167894c80f3 0x29e39c8085027d))) (q (q (w 0x30c3318923048d 0x11d42e587810eea 0x2e62478003002a 0x36c05d80c30a81) (w 0xec061862e826b 0x4d40918acb055a 0x1dd435d86631246 0x48e5e085cb0f02)) (q (w 0x2aac488824d155d 0x22d439889b70dfa 0x207c010849302ba 0x100440184870b86) (w 0x8623a8c3b07f2 0x1eec614805912fd 0x2f040a0816d01b6 0x1dd449187810cc6)))) (q (q (q (w 0x1c444e441358b96 0x55a0a9c2b115d2 0x289c31385810ebe 0x24440a988b51806) (w 0x2ec0108135136e 0x198c49187670186 0x1df420083f90d76 0x172c61d87810eea)) (q (w 0x1f844018bc1082a 0x11d424385c3113e 0x860048003002a 0x8409ac0c10fc1) (w 0x104c20c841e8043 0x17cc62a889b0efa 0x120c05285cb1566 0x2234539880d105a))) (q (q (w 0x179c0018475090e 0x54e00a802112b2 0x2ec31781a709a9 0x1cbc35d89230186) (w 0x172c24987810eea 0x1bb43f28bc1082a 0x55e2f3801508ea 0x2aca0cacb550ef9)) (q (w 0x55c101c4830bc2 0x5423a81531766 0x2e20a9c0210006 0x1f2c539888d0906) (w 0x2e600a802112b2 0x16946278afb17ad 0xc943d182e510c6 0x1d0c57e85f7028e))))) (q (q (q (q (w 0x1e043bb86bb12c6 0x11d43768c3b0b96 0x123c00a89590bce 0x248c063820082af) (w 0x172c3c087750d76 0xfa409187cd0403 0x2e40ab84830dfe 0x844ac8153091e)) (q (w 0x86001801508ea 0x171205cca73113d 0x315444d853b032a 0x29420984190be6) (w 0x56c55985e7111a 0x20b405c8483113e 0x5423a8487101a 0x9c43840b98006))) (q (q (w 0xadc51d402780f2 0x195203cc87111c6 0x1e40308bb3056e 0x1bdc002801f0782) (w 0x172c3c0877f0d76 0x1cc43298687004e 0x124c1fc83fb0e5a 0x11d424380011566)) (q (w 0x2e406b8003002a 0x1c42002c0211866 0x12013c4a7060a 0x2dcc42f40058bc2) (w 0x11d4101800480c3 0xf62002c003002a 0x8244a640b9833e 0x227c0ad84870242)))) (q (q (q (w 0xec1e84121800a 0x248c3f58a2708ca 0x1e043ba899d0d76 0x21c403085cb0bce) (w 0x18624780150002 0x1d0c57d85a50f45 0x1ddc5eb86bb12c6 0x234c2e587ff0f02)) (q (w 0x1fc4401879d064a 0x106c45a41239876 0x120c100817302a7 0x5cc0b581710246) (w 0x5423a84870282 0x22d2091c003091e 0x9e15b80271766 0x9c40189590fe1))) (q (q (w 0x238c12888d8804f 0x7c57d8a3b0782 0x119401d85a515a2 0x1bdc51387a31596) (w 0x1aec4b187431246 0x1e043bb87750efe 0x9c1a983250b96 0xc61d83f907f6)) (q (w 0x94a00fc2b701ae 0xadc0a9895910aa 0x48c00f84830402 0x14247812100c2) (w 0x11d424380030042 0x11ac0744005802a 0x2bec5a3401f80ee 0xc943d18c470b4a))))))) (q (q (q (q (q (q (w 0x5bc40587a710ee 0x55461d815d02da 0x2f0420a84750182 0x1d0c4b187810d76) (w 0x21e43e485cb0eee 0x3045574021802a 0x1df43b3862304ba 0x2f3450d40278b96)) (q (w 0x11443d3802710ee 0x12b4257888508e2 0x1f244448021136e 0x21e400a84870b86) (w 0x98c0544021800a 0x46408f812b0bc6 0x2ee4440406180fa 0x1e9c19288d3110a))) (q (q (w 0x58c0b889b31016 0xbcc44041218282 0x4ae0d383d08247 0x248c43c87ed03da) (w 0x11ac43e85cb0eea 0x22242f38121095a 0x140108015090e 0x121c444812300a2)) (q (w 0xeda010c0051052 0x4863bf86f70496 0x16002802110e9 0x86132826f03f9) (w 0x6641685e30031 0x11d42498b7d0e69 0x14fc11287288247 0x203a091c1f10246)))) (q (q (q (w 0x225a0a9c15d02de 0x20b444f805105e6 0x120abc7ef090e 0x29a20abc1570192) (w 0xaac19980cb017e 0x5400081230c7e 0x1aec001828103e2 0x140ab85cb0f02)) (q (w 0x12b2002c0050192 0x14450415792da 0x201411083da82b7 0x1fa0cac7e30182) (w 0xa7c15285b5033e 0xd4316407f8626 0x124c07b872d0e66 0xbd2100c8d51042))) (q (q (w 0x8043d18adb050a 0x5b408f811b00fa 0x16243de825515ca 0x65445b8623004e) (w 0xc4c20083f90e1a 0x3144028c3b1116 0x116c06180bb0182 0x1b6435d87430ece)) (q (w 0x172c3c087770efa 0x170c3f18bc1082a 0x235400a8475090e 0x9e0ad80051232) (w 0x25b44728399061d 0x244c491812b08ca 0x22fc2e588d30eea 0x208440287bd091e))))) (q (q (q (q (w 0x58c0b58171116e 0x21cc00a814102e6 0x1401388d50002 0x656207808680fb) (w 0x806189812d14dd 0x2354243812b02ad 0x248c00a8201100a 0x1f401385cb0eea)) (q (w 0x1400088731232 0x172c3ba892303da 0x1e8c00e88b680fb 0x324091401d8502) (w 0x172c3c086bb003a 0x56c013807d1116 0x1443988d51232 0x1f32002c001002a))) (q (q (w 0xac44464015987e 0x178c08d401d90ea 0x167c11b8676804f 0x15342248bdd0bea) (w 0x179c2a685f280fb 0x4ae52187ca8247 0x3f20abc1870985 0xbc44544005800a)) (q (w 0x56e22e837f0652 0xf5402485130755 0x7b624c84a5079a 0x17da101c0f70271) (w 0x91e2f382098cee 0x1ac3d884e50eb1 0x3aa125c06500e2 0xca450240eb88d6)))) (q (q (q (w 0x1672126c37f1136 0xf42128c44f0a4a 0x64414c42538736 0x10e45bc419185d6) (w 0xa0e1d8805084bf 0x178a165c2f300a1 0x12e44a684e3036e 0x1212167c5c10a0e)) (q (w 0xb5e53082d5802e 0x7f209fc017027d 0x88c173c5e314da 0x20940b98b4e85e3) (w 0x216c4a380010012 0xbd6000800910be 0x66404385b51301 0xa9408f829f00fe))) (q (q (w 0x3e41b1407f923a 0x280453243058236 0x200a187c487060a 0x5fc0cc830f14ea) (w 0x2ba419d8b85054a 0x1f8401c8a74861f 0xc3e18780c10f8a 0x2bc43f8812d053d)) (q (w 0xc3c3e688b50182 0x124417a85fd0b86 0x884201412d800a 0x22243e4830f82aa) (w 0x170c096832990ee 0x1114056412d890e 0xcce0cc81d7010e 0xaa415583350361)))))) (q (q (q (q (q (w 0xa8c0ec8332867b 0x5c04d833d04fe 0x18b41f4868307ea 0xc3858035069e) (w 0xc7409e409b8562 0x7f413f809d0552 0x20c06982a30022 0x26c005819d010a)) (q (w 0x46c07c80fb01ee 0x1fc45788153023e 0x203c06080bb0186 0x25a41588831116a) (w 0x122424884870002 0x1e0435d8005091a 0x4b400e83290b96 0x3f417a85c3090e))) (q (q (w 0x10e40908636803b 0x200c2e287bb0eee 0xc1448882d104ea 0x299430c82270ee2) (w 0x66451d820b11c6 0x17f41528b8502fe 0x140b9848d0006 0xf441a784768107)) (q (w 0x258c49181a70137 0xb442e287770eea 0x299406380bd044e 0xc1c574885500f2) (w 0xc2fe80010106 0x140b9848d0912 0x147c3aa81e680f3 0xbd2041c19f17d2)))) (q (q (q (w 0x400e894700f2 0x19406880e280f3 0x4b606782028243 0xa7c0ce828d0e15) (w 0x2f404d4153854a 0x7660d3809b818e 0x1ddc3ba89631246 0x80e51d88a70006)) (q (w 0x1d142cf853b0991 0x56c46087130862 0xf441ce8a5c82b7 0x1340ed818702b6) (w 0x38c45489ef0542 0xc06784e5051a 0x22c41328a3b114e 0x2bc410185c50c3a))) (q (q (w 0x54c33b8489091a 0x124440781630242 0x56e41888b5000a 0x89e03587e71155) (w 0x22c4113815b0e15 0x2bc410185c50c3a 0x122409081530cee 0x203c0b18831091a)) (q (w 0x1e445a80050922 0x74000894705ea 0x54e136833e80f3 0x19c20adc17706da) (w 0x5de18582fb0eaa 0x202c444820382b6 0x1e441489b310ee 0x251c17a80050922))))) (q (q (q (q (w 0x82a00ec01d0002 0x190c38740799662 0x7600e80fc844f 0x11ac073803d16b9) (w 0xf7c42e403d82c6 0x26c3f5426d84fe 0xe74136829f0626 0x258c3c086bb08ca)) (q (w 0x17143ba89230eee 0x123424488610c3e 0x1244404803d10ca 0x44388009000a) (w 0x94c12a8aae807b 0xe2c1cf856308ba 0x18b434a86eb0ebe 0x1a0c344868b0d36))) (q (q (w 0x8b4142803b0362 0x119439382a9055a 0x248c3bb8963045b 0x1df43b387751272) (w 0x2b2c246848910c2 0x17143c086bb064e 0x94e00080050c3e 0x3012096c1630259)) (q (w 0x94c4d0426d870a 0x24000801d007a 0x1430f8a6a8013 0x2600e8009007b) (w 0x94e05d80c3069d 0x1d404b82631519 0x9d6189876480eb 0x3ec449800b0bc9)))) (q (q (q (w 0x4f2168c15d0236 0x27421f842f0482 0xb4400c80a701a6 0x46c08f80fb01ee) (w 0x121c095815d0626 0x14248880d0732 0x1dd449184651126 0x34e002861f0b8a)) (q (w 0x1ea42228017014d 0x3ec07b83c100b2 0x46c08f83f507f2 0xc4c1f4845d0956) (w 0x2ec129864b02ba 0x1bdc3bb89630256 0x123424484870efe 0x124440687cb06e6))) (q (q (w 0xeb4238839d000a 0x119444f80d30b86 0x187c2e287751246 0x8b2053c01d000a) (w 0x248c3bb89630002 0x1df43b387751272 0x2b2c001848d0912 0x17143c086bb064e)) (q (w 0x29c069c0050c3e 0x28ec44940a7803a 0x1fbc13a889e845b 0x248c0d342d1856e) (w 0x58c11642f58eea 0xf4417a8305901a 0x7430f85c505a2 0xadc002848d0922)))))))) (q (q (q (q (w 0xb4605380030012 0xebc30081590499 0x33405984650ede 0x1a8434b84b70ca2) (w 0x248c1d683810706 0x12243be87670eea 0xc00482b7091a 0x117401280a701ae)) (q (w 0x17143bb896305a2 0x8b4002801d0c3e 0xadc00284911866 0x2632059c009014e) (w 0xc24487751246 0x1ddc4b182d108ba 0x1400e861f0b8a 0x124418280b3017a))) (q (q (w 0x2405382b7000a 0x6e428381e28013 0x2ce03b80ea814f 0x29ac00e80d30011) (w 0x21d4002801d0c3e 0x24069803c8013 0x2f4c2634009803a 0x121c004829302aa)) (q (w 0x170c23880050922 0x6e400c401d875a 0x16342704019836e 0x226c257850d0eb6) (w 0x80c446403d905a 0x2abc12e80cd92ca 0x225c02f8019007a 0x227c1e086470732)))) (q (w 0xfe43f7862d08ca 0x24c05f80c90196 0xbd449186f70ece 0x17143ba877f0efa) (w 0x122424380090002 0x58c41680d70006 0x14248801d101a 0x33)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8121024553),(1,67),(2,69277353590888),(3,140202431103130),(4,66527567872052),(6,65893393982529255817584773),(8,119860593524869),(10,684616416888258584),(11,119860593524871),(12,28082537858999145107539664023681794102),(13,119860593524883),(14,5608355192243711893577),(15,905324691513876630),(16,1085469776657326242),(17,10200989749),(19,9334836216703376138394),(20,6789194545579405975685),(21,1139529466739392672),(28,106113676853272),(31,9076843046387410083975),(32,113263121064073),(34,628940642682630719701058314375),(39,8855504633850288668829),(40,1148557004878659741),(48,42040263495061917240904103205132107909),(49,9371761210253755842588),(51,1085494517279432839),(54,1085493417767805061),(57,7969898750789071061137),(58,7416379340485500854417),(60,76471679380615644350587040),(61,1148550411634647206),(62,626473226634503924777362038946),(63,626470202364383830412811829405),(65,567037293636411775320296013960),(69,7674638256168252801039),(70,1085493417432424617),(77,841831266569043628779792211974),(81,12101532526851450544135),(82,77078356138423475055640735),(83,69823915520285844989608071),(88,7121298997548305088669),(89,7416419872882080030870),(90,136904768495769),(91,96718751587136349269319728),(92,1040457421158785193),(102,5131868102424550444444096798310440),(106,16912908440),(114,905316444572688534),(119,6789163014883583901841),(120,2150128559605231334346751075393563),(121,3137893),(122,131953476173936),(126,8121024606),(129,136905372786904),(130,136904701681880),(131,4503234731298638596562915014361230),(134,96716463925149483541962779),(135,30528845261952103863279645),(136,96718788228421267482746909),(138,12080840758),(144,6789163015433742393479),(145,140204713058509),(148,1004406081668227212),(149,10470228022),(150,8191084039288386691219),(151,29233467235619820632305282683280144284232951414790),(153,1148524019529744408),(154,16912678941),(155,628940642424295230179183345806),(156,549694344842077496786593980566),(159,119860593524790),(162,1261024939771830280),(168,65894058146388948185825332),(169,7121303497298836471967),(170,12080873624),(171,13134824933800324931682),(173,477901681466841690215594320025),(175,122059750908061),(186,9334921799391088287906),(187,76471679385119243172593823),(188,140202229358745),(189,62870599741582824055120008),(190,14497210528),(196,138553096519884),(200,11363649248705133297709),(201,10773132750418941878276),(202,1067447679351627908),(203,567034875452717635338753015967),(211,22951829511),(212,1026915284316102788),(216,1324083581899038726),(217,1324087980348203014),(222,95668787273862),(223,126455515504774),(225,14905446628856040955950),(226,911162558709718157057434591273),(228,122105418783589787358388268),(230,1085478024269602969),(234,101716705206406),(236,846853749476982461989592252445),(245,28714644866785915709734916),(246,5172566635478107970815207264149640),(247,89618654298212),(248,207261633257479),(252,72846562326915467196104877),(254,102266259734690),(256,1139510222869733529),(257,626455997338361841489957609625),(258,9335137994715271078064),(259,2878016373705731522564),(260,1139548156826337442),(261,76471679362599595768299680),(262,567643494639579544455698294409163197153308),(263,12101532538946816909380),(266,1067459227310989472),(268,66527433556036),(270,3969686470582679748221268326546125840978395172),(272,76473708707132228649590936),(274,1842179509966004277),(275,2793566),(276,1648379043718479921),(278,6789163015433339076662),(279,128452426897000134244352014),(291,1148557005348520098),(292,347129889829852215703151212938066010587289),(293,6678482547141717557264),(295,11806492719058069733405),(296,1085498365570318505),(297,224854557270022),(301,126458468614348),(303,911162558709727164256219570193),(304,905324691513909401),(307,869296994543485073),(308,1085473625552068770),(310,262470492037462823644113813510),(312,13577380161132121882672),(314,139100570427549),(321,631425892784718605332130275478),(324,115457138711704186097508407),(328,75566940541927565508903058),(356,846821111985211681396432756872),(357,9408979015306088562845),(359,631425893117061760725328085149),(361,1085497268072390852),(362,981897982156013608),(363,65894427090289167980298280),(368,136904701575369),(369,9371950412021949014169),(371,76470978332271153312424093),(374,74357719601440902302261449),(376,76470904500257762621759535),(377,1148557008704356527),(380,869298643609600157),(382,851279847053607069),(391,76473708675591087466938393),(397,623994626029937018011582275740),(400,1085478024403820697),(406,9408699767386824523935),(408,14093889002891697938463),(412,881518488354874911593370779676),(413,106113676853276),(414,93702598277636494857666566),(415,869299742987010207),(416,1148524020670759074),(417,4706024168036775800163521241841817),(418,5172640915810248752624191000617113),(419,12349513891),(422,77078356160941473930887326),(423,1842008532686258180),(432,4722911454162711871520),(439,125356406407268),(442,9408978994412817653929),(443,887298196832829572),(444,896305396087570564),(445,14631461010),(446,124804368744580),(454,42374274409554355372751187503551291542),(455,882804490528129076),(458,112163609419908),(459,125358017388676),(463,1468216364308684806),(466,9335174030108285902912),(467,113263121064070),(468,126457260597382),(476,1261048029985841169),(478,1130533264413204676),(482,1139543212245352635),(487,77078356178969069197443234),(488,3911128621277153304582),(489,8560226109437932413064),(491,9334921797192333393948),(492,1040457421158686884),(495,1396185707835744306),(496,9408979015306088480792),(498,77077581330140232613699719),(500,15053020595190753755202),(503,12101519019901194674201),(504,986377388634980484),(505,5132058759699407531524040141357188),(511,77078356138407532338520233),(523,1860056472676327497),(529,112163609419941),(530,1396185707835744309),(542,7121271971551219277981),(554,77077876378952476202090640),(556,1144046262788145326),(560,1121531562716307637),(573,138554573168781),(574,76171219038349435975631020),(575,1139543212245295261),(608,267426484283635819374929559620),(611,98966650945566),(618,28319437908607845186250666683379910217278209277956),(620,75264709141079201391853694),(621,70126220762165797121491079),(624,1071984270166769830),(626,1031423831812808851),(660,77078355922229801415622816),(666,1040433780048076967),(668,136905708019865),(671,191321265004572),(673,1639371844329504812),(684,1135039063399170220),(685,1135037413527748780),(689,1648379043718479918),(701,16980476027),(702,1144045712428351662),(706,77078355922229801415622809),(723,229256362475570),(739,70126147096801536703266948),(742,316949223789671791557744148525),(743,1139543212446818480),(753,1139514621251829917),(771,1720445434923409502),(779,140203706269886),(780,138553767559237),(781,76171182117838041390874820),(788,1751936540138848260),(789,1396185707164516383),(790,1769950938648330244),(791,1787965337157812228),(792,869298093920936096),(793,122059750629533),(794,1823994134176776196),(796,3514711),(797,51680737902630),(798,5152341178370962201361577613508776),(799,170428463505461),(800,97021019899522999416127536),(801,3383390),(804,6641575533350331646004),(805,262470492037453816444859072518),(807,76171219038349435975893196),(814,10367646665915360477216),(816,3514649),(817,3547417),(819,3383583),(820,101167217918125),(821,3514655),(822,3547423),(823,105015844151461),(824,7121271971551890391199),(825,1139516821281816738),(827,1139514621721690274),(837,3350823),(840,3481897),(841,3547433),(842,1769972931565568044),(844,1783483730447679532),(850,77078097798411661318832287),(851,27381235811),(853,169878707691573),(856,3547445),(857,2548009),(861,3547447),(862,9224493560170953719986),(864,69276413722676),(865,981897982156210240),(868,139101174431925),(869,1139514071697440930),(874,72845455265533977341075596),(876,3547457),(877,140202699489415),(878,626472017708684324441637224610),(879,76473782548131927001776290),(881,3187039),(885,3318087),(886,684616416082755608),(889,3023177),(890,2695238),(891,3514697),(895,14610298737421724516418),(896,70124818773587398310961287),(897,1026940575633997924),(898,900800198816596040),(900,9408924972108614082722),(901,864771401797632064),(906,3514709),(908,10604437637),(910,16980566204),(912,89464680070542517336350758),(915,115457138711703636341669943),(917,138548264091780),(923,1080983771162443888),(924,80273342496822),(926,981897982155882520),(927,810728206269186100),(929,3416421),(930,3481957),(931,23958618180),(936,1139548157497426082),(938,869296994543542434),(941,76473450484245340299215005),(946,139100838887605),(947,3481969),(951,227057339220018),(953,107598382910851808959569961),(956,8412562066711552196765),(957,981897982156251301),(961,126034354072493372836585513),(962,1134992872366907445),(963,1026930674324283433),(964,8412544059460740776073),(965,1117012568181407864),(966,136905372786872),(967,107603733124160381808033860),(969,3137630),(976,9335097462319832539309),(977,1396151622304153631),(982,7969880750134456926341),(983,238048428613682),(986,71939646596761015184359593),(993,1139543210634780829),(999,136905707946137),(1000,626470506108579840553397854364),(1011,8892371076208741654664),(1017,74357498236005667636035718),(1018,1085498367651127501),(1027,112710479200401),(1032,1148557009711145167),(1041,15053034108739421585474),(1043,27985059917),(1045,9076883578782177681577),(1047,86441664383096057816621070),(1049,9408884439714182586569),(1050,98967322140813),(1054,9335174030110768922792),(1056,1035953266741813289),(1058,74960817064825511073480744),(1060,1139548160786202828),(1063,1035937876733272169),(1065,8855504633849214927005),(1067,9335133490564545380509),(1096,9408924974860010840240),(1105,1144046262788145329),(1111,139101979844796),(1116,8449455565305607004329),(1117,1144039663100477509),(1120,3837377681476855341064),(1121,1396151622304178207),(1123,247610980104290664207699984388),(1125,11438062288574054146079),(1127,1116972980930379896),(1141,9408979023553701380196),(1152,8590925918),(1154,8855464075059792781364),(1156,71335183677961894102401192),(1158,1144034165945630846),(1165,96718788228420168440864797),(1166,846777897163497605),(1167,69823140833611887920095368),(1168,108313439240333),(1169,3383639),(1170,12654934852911363571720),(1171,3383607),(1172,2287643984012358393864),(1174,1071984270166614182),(1175,140203706269907),(1177,2302046),(1178,423378499294928913),(1179,129754452705332),(1180,3383679),(1181,576530577600528439),(1182,576530575452987423),(1183,833231906056503320),(1184,1067452075250319412),(1185,1139547611097505976),(1186,138549270151198),(1187,833250047998459944),(1188,119307280253000),(1189,119305065267224),(1190,17114833084),(1191,1121515067961442473),(1192,2810197),(1193,1116981226327506974),(1194,11400664334043095466032),(1196,140204712665269),(1197,833265447134494760),(1200,1144046262788087982),(1201,3416405),(1202,833250047998476328),(1203,833201119059836952),(1204,833265441161150488),(1205,977386682523910208),(1208,833250051756556328),(1209,140204713017532),(1210,115457138711704185023766583),(1211,14130782456952109105200),(1212,9372026978707803414633),(1213,9408911461862038323398),(1214,6826006960130593456158),(1215,23576710133423741717233668),(1217,132505648308384),(1219,139104396026044),(1220,564566551308115938458780082333),(1222,103367068692158524131131410),(1223,103366442524819),(1225,9408924974860010389679),(1226,139104999710901),(1227,139102919237789),(1228,1080989263015518262),(1229,9371972920119112179817),(1230,139104999612573),(1232,833250047327371304),(1233,70126110225834137407783044),(1235,3416373),(1236,833258850064728118),(1237,139104395829436),(1238,8855464059666629992472),(1239,140204444549304),(1240,1121531562716209321),(1241,810736453880905780),(1242,1044936279962443912),(1243,1117025213638508696),(1244,8412616104406569263134),(1245,1080989268317249641),(1246,9335137996365948010660),(1247,140204444156057),(1249,8523301086745796616327),(1250,8892402627796627202245),(1251,1126021967331434643),(1252,106115020071066),(1253,9335137996364538290345),(1254,9334921797191997825177),(1255,1121498015665127448),(1256,136905775120448),(1257,70126147164359930502480004),(1258,1148557009711120606),(1261,1144046255405473857),(1263,9335097462319832735940),(1264,9335097462319832735908),(1265,1396149973036736550),(1267,8892393620597372231855),(1268,11437553318590417379366),(1269,74357498236005667501834374),(1270,107598124629397786098835497),(1272,1026930674324283446),(1273,1085498367650955437),(1275,1148555905367113890),(1277,186923755470921),(1278,98966515908633),(1280,76473708702628629022220440),(1281,1026930678283411508),(1284,1080989261941514281),(1286,15200626079025269907526),(1287,1148557008704356542),(1288,9224371956382669463709),(1289,18777556485582551763053622968556306476),(1290,109961632350233),(1291,76473118411324069437014148),(1292,3481929),(1293,12080873497),(1294,1144052852475240513),(1295,103366241058867),(1296,9335097462319832473764),(1297,38486598369318),(1299,1396151622304055327),(1300,1148557009711120574),(1302,1121523316177813670),(1304,2810153),(1305,70377267453983),(1306,986391683225870493),(1307,139104395632813),(1308,9298023808193998979227),(1309,905324691513933977),(1310,792320314938127972792055103505),(1312,14093889002893577035807),(1314,14899871777),(1315,136904768807128),(1316,136905708339401),(1317,89464679944441726964645896),(1318,86869942198326),(1319,9335133490564880924829),(1320,132506050994336),(1322,1144050652847792159),(1323,1148555360443285663),(1324,468414498119122952),(1325,12654934849062871531528),(1327,124524082295756912652320816),(1328,118761014763680),(1329,23019094084),(1331,9076843046387409543207),(1332,19948973304261589440970756),(1336,1139548160853319868),(1339,812120100536059364814025449509),(1340,1022420481855627428),(1342,99136086640974748669059080),(1343,124806919266468),(1344,130306625085600),(1345,1085498367650898096),(1346,1085498367449571504),(1347,9408911461862038323366),(1348,99135754491495030840434705),(1349,1080989263015518249),(1351,1031425481885761669),(1352,30528845261953755143987229),(1353,576530579479601183),(1354,9150233644881339097129),(1357,9371702663459204046949),(1359,14496825439),(1361,9076870068535266418886),(1362,4722911454162846089248),(1364,77078097884006443725979810),(1365,1135039056150732865),(1366,1080973869852729385),(1367,61147084234341886817455780249299451932),(1370,815249949449183366),(1372,1135039062794510441),(1373,1080990362527146085),(1374,140203907547343),(1375,8412616116501197168692),(1376,1135032463845695593),(1378,1148557009710989502),(1379,103366643876021),(1380,107598567378292548068548676),(1381,170428463505427),(1382,1117018059497611305),(1383,16980082875),(1387,122060287484057),(1392,1603340298196131876),(1393,1139542110049312935),(1396,106115557138460),(1398,9408924972660920287408),(1399,13134550210374026240036),(1400,1139514621720789020),(1401,139100838863012),(1402,139101174407332),(1404,13134568226422339960883),(1405,13135613061535890161741),(1409,140204713058533),(1412,107603732844979536310083652),(1413,111225898279992691584786471),(1414,9371815281487770419216),(1415,1603340298196131908),(1417,887308094182588581),(1419,103366442524723),(1420,32039854962522750940889106),(1421,584377824689863841435209760933),(1422,10367538587771379154952),(1423,9335183041156771053688),(1425,9150670547930928717944),(1426,76473708761173226027450488),(1429,38690311993429820636045360),(1431,139100368961693),(1432,103366442524835),(1436,140204444549336),(1437,1144046262788169902),(1440,574473697957081921931403395206),(1441,1139548160786006189),(1442,9408843893572164059160),(1444,9408961004756541432034),(1445,972891332455694495),(1446,7969898764533436194949),(1448,139105000104165),(1451,114912388505734),(1452,8855464068462723014696),(1456,1261043631872221192),(1457,8892375604550803300525),(1458,8855193826645483528232),(1459,136904768807096),(1460,229254953140297),(1461,1062977070912282788),(1463,136904701681848),(1464,1148557009912316094),(1466,15200585535083281694728),(1467,1085497268139270320),(1470,224854557499398),(1472,8590925894),(1473,761192458859642934),(1475,576527276918104117),(1476,136904835407984),(1479,1031425481885761705),(1483,1080990362527146057),(1484,1724911646188912676),(1485,122060287500441),(1488,16980590653),(1490,27649900665),(1491,1148557009174192318),(1492,3088454),(1494,1148557009375518910),(1495,8560329680133324923046),(1496,132506050625681),(1498,1031427681110368425),(1499,1031427680908943513),(1500,1148555360108077278),(1501,1121531563320213673),(1502,2547806),(1506,51681207705653),(1507,69827109068831),(1508,139104060186781),(1509,139104999710877),(1511,16712130686),(1512,13134550210374361751588),(1513,122060287500445),(1514,1148557008569901229),(1516,188570405363762),(1517,1148557009911931039),(1518,9335137999664684048585),(1519,130305551278212),(1521,22952271903),(1523,16980476083),(1524,1031430430090764457),(1525,74357498236005667703144583),(1526,132505647915153),(1527,130303739035805),(1528,136904768422041),(1530,132504641339545),(1533,38690090826178261294751797),(1534,3689794711241959686197),(1537,1135012667871666289),(1540,262470492037476336092599304198),(1541,2801887),(1542,1148555359906750654),(1543,2801863),(1544,13355712633),(1545,1697987916973531302),(1546,136904701575352),(1547,11363649245956354228265),(1549,89464348029149190027550728),(1552,15975173135897138167840),(1553,99135754491495030840434713),(1555,17613609726801645310645872814238875652),(1559,11806776465076047544352),(1561,88520953937948),(1562,170435509993527),(1563,112163609419913),(1564,122406174453919455710953476),(1565,32039965719552235623956508),(1566,122105418945716624359235621),(1574,126455984930844),(1575,8855252377839759532060),(1582,27716837426),(1585,12618906069084391374855),(1586,9372085538152712339582),(1589,9334921799391558148249),(1590,1139516821214765209),(1592,1139516820744962201),(1593,1135012667871715449),(1596,1148550411634647238),(1598,132504641314969),(1600,1639370194458222636)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25944468203113d 0x20340b180190c3e 0x1244000801d105a 0x58c1014019800a) (w 0x6600c8218803b 0xf6304822906b1 0x58c449846b153d 0xa4c00c880d022a)) (q (w 0x6600284910012 0x2172049c443095d 0x7f200cc0010032 0x9dc21e40d3811a) (w 0x58c41680cc81d7 0xdc44c6822c819b 0x12244c6415982c6 0x248c05f801906e2))) (q (q (w 0x187c00485c50eea 0x2034000889f019a 0x225a10cc0050922 0x2e0c07282c90a26) (w 0x248c0ac82191126 0x187c2e28775017e 0x20340b1889f019a 0x122424880090002)) (q (w 0x8c00c837f000a 0x66000885d0012 0xef2011ca5b08bd 0x3365a885190a8e) (w 0x39200cc01901f9 0x2fec2e6415982d6 0x1a5441185a70d4e 0x1a2c1158603065e)))) (q (q (q (w 0xcf415582a90d06 0x424680030502 0x1e0435d877703e2 0x1400480190b96) (w 0x1a24375839e8433 0x8a6232848d067a 0x7c43c086bb0432 0x248c00080050502)) (q (w 0x6400485cb0eea 0x884500421981fa 0x1cf2115c1550443 0x9b4114422d892e) (w 0xa040008489091a 0x1e0435d87751246 0xc0f8845d000a 0x1ddc4b18219017e))) (q (q (w 0x86600480190b96 0x2fbc08f800f0329 0x2f24186820301de 0x204c45388e3057a) (w 0x65661980e50fee 0x125c094840f0e79 0x8ac5e4830d0936 0x1f043e681550fc2)) (q (w 0x86407e4195832a 0xa042ff82a88433 0x242e587810d76 0x1600282190032) (w 0x2614980c90329 0x241a002c00501f9 0x22b415881670416 0x2f8c3048819064e))))) (q (q (q (q (w 0x17143ba89231272 0x662978533108e 0x59c40c849101f9 0x22b448382b10416) (w 0x21ac42380190c3e 0x220c44c8001000a 0x22640024019800a 0xe0c05c88e8832b)) (q (w 0x4002886b11ea 0x2e3c474421986fe 0x55c4634229961e 0x1c1a012c0250542) (w 0x97421d84930dc6 0x29447f82710b02 0xf8c423852d1032 0x242c29783e707ba))) (q (q (w 0x14b401240a5890e 0x65414388c507ba 0x169c13f82290432 0x1ddc3a185310a66) (w 0x220c2e2800110d6 0x2944834025800a 0x94232803b144e 0x1e0435d81950032)) (q (w 0x8643be87671246 0x14cc2d3827f0452 0x21ac3bb87430a62 0x220c2e287750002) (w 0x1400c86c1000a 0x23fc5dc88f4804b 0x6448585e70c46 0x22b2052c005120e)))) (q (q (q (w 0x9448380a506ea 0x242c441800110d6 0x6624380050032 0x61c0cf8ae111d1) (w 0xa8c18987fc804b 0x9fc01289070182 0x1f643bb87430b4e 0x14cc00c82b70b96)) (q (w 0x220c000886b0a62 0x1dd2000c0fd000a 0x226414085cb18ba 0x1fca000c0050002) (w 0x258426f40058a22 0x200406087de8033 0x296234894e804b 0x222207ec51d135d))) (q (q (w 0x3043f1415796e2 0x3043e04195900a 0x66414e42198fca 0x15842af821c8453) (w 0x2d9a10ec5a10bbe 0x66c510422b8a22 0x33c06888ce849b 0xa762b584de850f)) (q (w 0x252c0b18b4d050d 0x2c92168c8e10fbe 0x2ec417ac5e90936 0x1fc48a8313133a) (w 0x8043ef814f0f72 0x50400089150626 0xa42268088860b 0x98c0db80ad0152)))))) (q (q (q (q (q (w 0xa633b8311012e 0x2384044c2d10165 0xc1408988008153 0x126c3c540ad8002) (w 0x267417a89b68167 0x44e0ae89150626 0x574100807f80fe 0x23e2168c9150626)) (q (w 0x2d5c2ce42f58fce 0x76c47c856b0f6a 0x194467828d0542 0xbfc13282f500d6) (w 0x24a0edc8510cee 0x15343c582f58936 0x76c2fb85fb0bd2 0xc160b18bf5146e))) (q (q (w 0x248c20b896303b1 0x23e20ecc6d10da6 0xca642880298052 0x58c12e87b900e2) (w 0x7641ae4333921e 0x101c25741d9864e 0x179c24e88490be6 0xb9419981d8867b)) (q (w 0xcce470890f1002 0x120412e811703b1 0xa940ce828683b3 0x7643dc80ef81de) (w 0x200424088e10666 0xc1419e8917121e 0x76600084bb02c6 0x35c0ec83ad0111)))) (q (q (q (w 0x2b416880250002 0x22740018001122a 0xca407740898002 0x1c60b1820100e2) (w 0xba424485611425 0x118c12f858905de 0x248c20b876706ba 0x1c5c38787130db2)) (q (w 0x9740a689fb0872 0x2a606b80a8815b 0x245c3dc83270159 0x80419e80711002) (w 0x58c25d889d0006 0x4182890f0152 0x1c60448001122a 0x94189815d00fd))) (q (q (w 0x1c6000891500e2 0x14941288ae303c9 0x19dc0ed826500ee 0x1774549407f90a2) (w 0x1fc4a685f7122e 0x92044c001146e 0x253448b40ad8626 0x224056893d01df)) (q (w 0x3c2044c3250002 0x4943068255083a 0x19b43ca835d024e 0x118c39186390db2) (w 0x23e2078c1430922 0x9743dc41d985e6 0x1b64530835d02e2 0x43c39188e11292))))) (q (q (q (q (w 0x21240ec848708c6 0x120c07889170bce 0x227419284bb0006 0x19dc11182e5121e) (w 0xc4c400814310a2 0xe2453141db903a 0x3c624880f108c6 0x7c51d807703d9)) (q (w 0x121c08788e11292 0x17cc424840b03b2 0x245c2f3881d0976 0x20040a181db01e2) (w 0xb9433b83130446 0x243c19288510006 0x444e881d0112 0x18340c3821c81e3))) (q (q (w 0x1e541528a410662 0x118c38d86390e86 0x245400180ef0922 0x243c44e881d064a) (w 0x3c401240ef8002 0x245404480ef0626 0x444e8071103a 0x12443c9860a80e3)) (q (w 0x25642ee8917066e 0x21441058953132a 0x227448a80711166 0x98c0ee40718002) (w 0x23bc0cf87b90496 0x2240a48a3c8113 0x1aec19282af0356 0x26a044c7230db2)))) (q (q (q (w 0x1ac46740ef8912 0x2dd2071c12101c6 0xa92078c4170736 0xa43dc41498626) (w 0x1342014c16310a2 0x3ba0edc5470a32 0x105c4b18463034e 0xd7436886d31246)) (q (w 0x1ac014814d04ba 0x58c05480e3050e 0xc9c27281491002 0x76c48782a505ca) (w 0xa6477819f14fe 0x2074248808908c5 0x9fc0ed890f0052 0xa8453f82e50cee))) (q (q (w 0x23bc0cf8851054a 0x2f9a014c001122a 0x126424a878b0aa6 0x2260cf82a1068a) (w 0xc1a98029122e 0x44778915113a 0x2fa43aa8c708053 0x23bc42880291166)) (q (w 0x5240128001122a 0x448a88ef033e 0x38e2aa81fc8053 0xa20a4ca2103f9) (w 0x144c47c402980e2 0xa8455a804703c6 0x136a038c077003e 0x5cc10541dd8a26))))))) (q (q (q (q (q (q (w 0x109c1f684a083db 0xc8422784a9072e 0x48c1cb4201839a 0x29e40a4421d839a) (w 0x79c11886771172 0x1dc28f814983c6 0x33c39c424b833e 0x97e29185da84ab)) (q (w 0xa4157c22b11f5 0x14442ba8b4885a3 0xc165ef84d085d3 0xca6293846f0bb5) (w 0x101c25982e30951 0x21242f983eb07da 0x1f3c198c5a905c7 0xcce23689bf04be))) (q (q (w 0x137a1a2c7470989 0xccc16843558aba 0x26d40a443338052 0xdf450b4149833e) (w 0x13940a4806b00ca 0xa4199851d033e 0xca6014832905a2 0x1eba199caf90551)) (q (w 0x25fa1adc7170b4a 0xab423283638076 0x1d243a086bb1246 0xe0635a82a886eb) (w 0x1fea1c2c22b112d 0xc4c3fd438b8182 0x8ac3eb80c10eca 0xa616883290052)))) (q (q (q (w 0x26c4168c5af0541 0x772194c51d033e 0xe5c48f41dd80d2 0x8dc4518b3b07d6) (w 0x6e44e183a309c2 0x6640fe439780d2 0xe7e14f82a50516 0x13721d1c0cf0e7d)) (q (w 0x141d381b708b2 0x8ac44043ab8b7e 0xa41d8c887075f 0x15c412840298002) (w 0x153401081fd0f16 0x17dc2fd85eb0bd2 0x149422789cb10a2 0x3045e988008777))) (q (q (w 0x121c49e881d08e2 0x43ef83271276 0x245405683ba878f 0xac4459889d078e) (w 0x70400089710572 0x13c2fc43c78052 0x21a027c2a30b6a 0x6643c583c9888a)) (q (w 0x47c02780fb005e 0x5741fa84ab0236 0x11c406088011876 0x2b4244848d0006) (w 0x24ec24383c7122a 0x22cc193893d103a 0x7044b887df0562 0x401482b9113a))))) (q (q (q (q (w 0xdd40c38aee805f 0xfd405d80c3009e 0x3044008c3b02ba 0xeb4000891511de) (w 0xc48a80ad005e 0x1224246893d103a 0xac445983271276 0x7044b887df113a)) (q (w 0xa415c8001078e 0x69c5858a68805f 0x1aec4918767055a 0x1c4c21880bb0186) (w 0x27ec25587170e1e 0x24ec24388e108e2 0x24f440e802502ba 0xdd600087df064e))) (q (q (w 0x169401d8ac91811 0x1d1415682a908ca 0x1c3c38986bb1246 0x13a1e5c45d0e2e) (w 0x3dc467819d010a 0x94c08f811b006a 0xe241f4803582ba 0xdd41d683cb11de)) (q (w 0xbc0128915015a 0x123424483c7121e 0xc9c49e893b103a 0x1f7c15888b30006) (w 0x23bc44e81c112e2 0xbe00080290572 0x92042c0fb0f15 0x2454056c5e7133a)))) (q (q (q (w 0x7044b8802f122e 0xbe01482b90002 0xdd64fd8951034d 0xd6e22e835b0989) (w 0x83e1cd86f5041d 0x9741e3c65d01b5 0x2cbc01243cb80b2 0x448a819f0002)) (q (w 0x47c1318920879b 0x21140ae81b503c2 0x7f41c9881d119e 0x245c51084d3127a) (w 0x25342dc828b051a 0x70401283130546 0x6d628f819f10a2 0xba056c0ad122d))) (q (q (w 0xa44b882b9079a 0x296a017c1c10002 0x29621e6c1a7073a 0xf3412983e90736) (w 0x6c40f4819287ab 0x19fc34482ad06b6 0x1c4c31a86bb0e8a 0xe0c4fd83750e2e)) (q (w 0x17a400b83aa8327 0x7a622288490b62 0x12bc16587a708a6 0x22244148141029e) (w 0x2c7406d435b8a22 0x12bc16581e887b7 0x1643d3816d1762 0x2204288835b07b6)))))) (q (q (q (q (q (w 0x83c61d83f507f2 0x20a4001848708ea 0x221c44482bf10ee 0xbc3e480c102aa) (w 0x704000802912e2 0xcca0f4c3ad08b6 0x24dc3a086bb0a76 0x118c49d86430e46)) (q (w 0x113c2238848841f 0x11a42ea84a90b52 0x121c0f4887d0a4e 0x21fc43a845b041e) (w 0x401788871112 0x17542df888083d3 0x121c5e9433388d2 0x222c49e893b1016))) (q (q (w 0x149c23485d50b7a 0x2ec061819310fa 0x221c3e481c102aa 0x25c400181e90002) (w 0xa400088750382 0x55a0c9c02f10fe 0xc94445880b093a 0x64c0abc31d064e)) (q (w 0x221c15f887710ea 0x64e01780290002 0x1dac2c081b906a9 0x12e437b88850756) (w 0x22041e08bb1088a 0x14740a780d90f4e 0x6206cc4af075a 0x6c425c8a2d0446)))) (q (q (q (w 0x17f415681ab1102 0x22042ae8aa28033 0x1d9c1db85810732 0x221400c86b71432) (w 0x1e9c31a8bb10d12 0x3641ed805900a6 0x202c0ae84ad0ba2 0xafc43b85fd127a)) (q (w 0x2ec0aa88870a3a 0x44b887c90186 0x6841ca40198382 0x16c426784d1080a) (w 0x249206cc51d0be6 0x2c64136846500a6 0x10c406c853b0032 0x55405d815d095e))) (q (q (w 0x12341d681930006 0x121c49e880b0912 0x25c443a87c91276 0x221c44481c10052) (w 0x192200cc001005e 0xf2a029c9290356 0xf2c02941e9829e 0x5040b687a700b2)) (q (w 0x13404587a680a7 0x2d8449a882f048a 0x19640a3866d06be 0x190c40587230da2) (w 0x121c24e84a308c6 0x2754120805080b3 0x14c02c8889158a 0x25c43e4882902aa))))) (q (q (q (q (w 0x12ec15f88770382 0x14744458b390b7a 0xa400c8001110e 0x660c9802f10ea) (w 0x202c2438bd31435 0x2ce4445893d1276 0x1f2400c887d08d2 0xa443a81c112e2)) (q (w 0xbc44381930a3a 0x21dc43a81570002 0xa40008887057e 0x444e4019805e) (w 0xbe236825e8053 0x14e01482b90709 0x1fa02cc1731305 0x245403fc7650622))) (q (q (w 0x1941be408b8002 0x14640a481db00d6 0x23e20abc19f09ca 0x97e24381939772) (w 0x406082751001 0xd562d88b508623 0xede0cf83ab83b6 0x245404583110fbd)) (q (w 0xc4c1dd408b8002 0x1c643d64311922a 0xcf60b1833c8777 0x21444a681d90ced) (w 0x50c087848703b3 0x200419e881d064a 0x22447785e7133a 0x3082044c3530002)))) (q (q (q (w 0x118c3dc872304ba 0xb94530848702e2 0x243c4a6884903b2 0x20740a183251292) (w 0x179c4ce88010152 0x245c04488e10496 0x1884000891510a2 0x94000808b121e)) (q (w 0x188448b85e7133a 0x448a808b121e 0x22e4ac89168113 0x82c0ecc16f0049) (w 0x245404488b303da 0x442880530032 0x15bc1328a848113 0x15241c884d68797))) (q (q (w 0x124449a87b887bb 0x5f440e814102da 0x265c4d5878b0226 0x238448a87df0626) (w 0x1884487802508e2 0x20021f1c915015a 0x188448783110182 0x2b4188c3e30fbe)) (q (w 0x25c415888b3122a 0x400c81c10112 0x248c12f84628113 0xaba056c9fb0e1e) (w 0xae4017425f8572 0xae411588f70112 0xf8e00c86210112 0x8ac1f3c38b0fad)))))))) (q (q (q (q (q (q (q (w 0xae45dd85a9133a 0x8ac31083e311ee 0x64044825f0572 0x8ac4df88fc87c7) (w 0x30462643eb8572 0xae419443f78fae 0xfac11583f68653 0xf8e04483e30572)) (q (w 0x43a12fc25f0111 0x1fec40b8491066e 0x82c0a0816f02ce 0x236c47388ab1086) (w 0xae411580a50652 0x97c1f1808900a6 0x2564060880480a7 0x22ac183807902de))) (q (q (w 0xfac00a82b90456 0x2241f1825f00a6 0xec2029c889002b 0x12d426040798002) (w 0x167414e83990862 0x8429a856b1056 0x16fc29183010bc6 0x7f429a829c8113)) (q (w 0x2242fb85b10bd6 0x16fc3ad853b0a9e 0x280c06087ed1102 0x221c291882910fe) (w 0x22643e87c90002 0x75c0d085cf0729 0x22041c784b903b6 0x148c2bf80890976)))) (q (q (q (w 0x221c0e0807912e2 0x14c29183330002 0x22600a8001110e 0x29643b82bf075d) (w 0x98c057804d16c1 0x190c3d3865902da 0xd340a38487126a 0x2f6c203840f1016)) (q (w 0xc042f188490be6 0x1f2406087ed0bee 0x70443e807912e2 0x221c2de83531052) (w 0x13644585e70002 0x13429384691671 0x444386211116 0xafc03c404d910a))) (q (q (w 0x13443b8001110e 0x25342f189fc809b 0x1f2444084b905d2 0x188444580fd12e2) (w 0x444388290382 0x224442804d014a 0x6400a888700a6 0x448a40158002)) (q (w 0x3240ac88008033 0x14e2d584d2809b 0xd8a03cc0d104a9 0x119423182ab082a) (w 0xf3401b8a228113 0xc945e240a5873a 0x3ec221878a815f 0x29444288139095e))))) (q (q (q (q (w 0x110c02040fd82d6 0x1f7c4a580588083 0x12543c5405991c2 0xbe161802e8273) (w 0x11b42ed851111f5 0x6600c87e10586 0x620ebc49d17a5 0x77a00cc015018a)) (q (w 0x1212ac17f0302 0x6dc13e40058b7e 0x141c0f181e71442 0x200447c80610972) (w 0xa1c06f81a10192 0xdc1df425f90a2 0x97403087b8806f 0x147c1f2426390a2))) (q (q (w 0xaae320835884fb 0x32041fc86010b01 0xfa422e82eb0b4e 0x192c0978bfd0ea6) (w 0x1b440d3846516fa 0x1ae449387670c72 0xa040e082a90d6e 0x269c244848d064e)) (q (w 0xba600a80bf12c6 0xc9c00a82810702 0xca6193893a85d7 0x1c7c5118a19006d) (w 0x4201bc1a7073a 0x10fc22382e5146a 0xa1c13184ab1656 0x1dc064804d1002)))) (q (q (q (w 0x2f64231404d82c6 0xcce16588f884c7 0x214400c8363922e 0xe060008801090e) (w 0x17c01e825d1655 0xce41e085a1052e 0x1b443cb89fb15f6 0x1aec4b187431432)) (q (w 0xaa435a86b7124e 0x1234244832707d2 0x1ca43af86450702 0xa0401b8b7d0c52) (w 0x252c2188383113a 0x20040b584ad095e 0x70405f80c90196 0x121c3ef88cd002a))) (q (q (w 0xb944a6403d8002 0x58c4a584ac871f 0x1f9c07d8026875f 0x23e43c580e101be) (w 0x243c1fa809301fa 0x122431083e9103a 0x2df41c0848d0922 0x10c44a58281006e)) (q (w 0x5ac25784ad113a 0x6400a80c91002 0x121c3ef8851119a 0x2072013c03d0002) (w 0x5cc101852914aa 0x21440e088b3127e 0x400c80270fbe 0x1aec212889c804f)))))) (q (q (q (q (q (w 0xf648b84630e46 0xccc0008015004e 0x324400801910a2 0x139a06fc001002a) (w 0xf400a4203874e 0x2bc44e403d8002 0x37c01e849d103a 0x9e0008027002a)) (q (w 0xf6470894b14c1 0x2734186827710ad 0x24fc0b980c91002 0x540e080271166) (w 0x425d87df0032 0x37e3108328804f 0xcce2a6875b11f1 0xe065a584970f15))) (q (q (w 0x28a20e4c31f0391 0xc7e2e085750696 0xfd417a8b1f16a1 0x122440e83e904be) (w 0xd4c466848d0922 0x12b4428836301c2 0xba212fc16b090e 0x1ad407e890f0c42)) (q (w 0x97c2488425103a 0x12bc218803716fa 0x2274140848702d6 0x23bc0648801119a) (w 0x5400c87df004e 0x12b44a583630002 0x54064880102d6 0x43ef88510032)))) (q (q (q (w 0xd2c22a4037890e 0x144030846b0aa6 0x2f4c2578b030be6 0x1f7a030c06b0bce) (w 0x184400425f875e 0x3240b1849d050e 0xc9c1928917103a 0x186140885104c6)) (q (w 0x58c24e82831001 0xc9448b881d0192 0xa044288263064e 0x97c01e83808507) (w 0x1f7c0b188e11296 0xa4030828284bf 0x23bc3ef8015006e 0x9e0008019004e))) (q (q (w 0xa64e6830d02e9 0xa401bc0c91001 0x21443ef80150053 0x9c45981c1127e) (w 0x25ca013c0010032 0x112c3bd40618aaa 0x1f4406685e90886 0x17ca066cb510756)) (q (w 0xa0e2a98391077a 0x9e00a80c5004d 0xfe412e805f0781 0xfa432289fb155e) (w 0x18a44b18a190ece 0x29435a86b716fa 0x122424681c1084a 0xe0c06580bf0502))))) (q (q (q (q (w 0x17e00a80c905d6 0x29606780d10e15 0xba63e5802f1135 0x1b72175c2c317e1) (w 0x1f5c2df882b0bc6 0xbac3e287dd0f7e 0x18e423283991712 0xba406484250d72)) (q (w 0x9c00a8019018a 0x1c8c35d842485d3 0x2f4c3e04363834e 0xb0c1c243818f7e) (w 0xa4c08a8027070b 0xc02f83ab802a 0xba43108015018a 0xe0461984ac80bf))) (q (q (w 0x121c248805f1296 0x5406480c50002 0xa04193826280bf 0x37c1c281148703) (w 0x17c00a80270526 0x1c6c231405f85d2 0xba63a1878e81bf 0x16f41c2c2c30f9d)) (q (w 0xec61798750875f 0x1421c2c3850fc5 0x2ba1dec1550f8a 0x2f6c17987c1090e) (w 0x1f5c1dec293077a 0xe165e78385075e 0x621dfc0c91009 0xeac02f8027070a)))) (q (q (q (w 0x6600a80c5002a 0x17e0bf81db1099 0x70449f822b0fad 0x147419843ab8b86) (w 0x1f3c017846d0663 0x70449f85fd05d6 0x23f21e0c3ab0b86 0x8ac1d583c1075e)) (q (w 0xeae0e085c3127e 0x59c1b6815306cd 0x5406283aa82a7 0xeae2df87ce82cf) (w 0x16a42df8bcb0ff5 0x215a1d7c0c90f9e 0xc343c68b670a06 0xebc0aa87d702de))) (q (q (w 0x14ec3b943af8526 0x17521e0c45b0bf6 0x170c3e9850f1296 0x137a1f1c7d70b7e) (w 0x18c40be85770ba6 0x17ac20781fd0e7a 0x2fbc08f85b10bd2 0xc340b78bc90bee)) (q (w 0x16fc3e2829302aa 0xebe1d782c10fae 0xf960d7839d1445 0x16fc287846f0ba9) (w 0x1c6c35f820c87d7 0x98c2318629065e 0x32c064828107ca 0x22a41c1818d017e))))))) (q (q (q (q (q (q (w 0x17542568503090e 0x3243f8816b08da 0x229c2df816710be 0xebc3e688ab07d6) (w 0xfac449420d8006 0x16c53e432f912e 0x142428a88e6875f 0xb041d5889687f7)) (q (w 0x834446820d0f96 0xc742438bc4841b 0xff630989d50757 0x2f541a044018bce) (w 0x4ce2ba81328807 0x16f43e584010fae 0x14e2200c20d0fc6 0x10061068401179e))) (q (q (w 0x22ac2f3857507f9 0x25342f185bd111a 0x22dc41880c90fe2 0x2202106c20d0802) (w 0xad436443fd860e 0x14e2205c7c90803 0x14e42df83fd0e3a 0x1f3a1fec20d0816)) (q (w 0x1f3443b89d10576 0x2922106c20d07fa 0xdc413643fd8a1e 0x7f4318829c84db) (w 0x16c42f5885717de 0xc342fb816f1792 0xad42e988291436 0xf5c5278a1a86e3)))) (q (q (q (w 0x1b2450d43d78182 0xdc43c683d702de 0xc340b7885686e3 0x175415a85091436) (w 0xda21b8c3710bb2 0x18c426f82370482 0x2f242f5855503fa 0x286c18685f702de)) (q (w 0x140c25c84611052 0x1004440437186e2 0xf5e10680c506e2 0x1c72205c0c50419) (w 0x104e2df8881060e 0x1066248833704c5 0xf5e205841307ad 0x2922209c0c10fd5))) (q (q (w 0x574006441b8a36 0x17ec10d88570352 0x72c5188464801b 0x137c26e81ab0732) (w 0x1b0c02e88ab0aee 0x106c2668553114e 0x61c10d81fd001a 0x2bcc2fd85b10bd6)) (q (w 0x20c40b3885f133a 0x1fc44cb8af1074a 0x102c43b820d0182 0x184352400d87ae) (w 0x186562834b0cee 0x140c5a48575048d 0x274400641678972 0x3143ec400d87ae))))) (q (q (q (q (w 0x22b420088830a72 0x16fc47a41cb801a 0x1382006c00d0396 0x153c1a041cb8ad2) (w 0x1f5441e87dc841b 0x252c49f84f509f6 0xdc4440434b8b86 0x11842ea834b018a)) (q (w 0x13a42eb82c1057e 0x31443b42bf801a 0xdc642f89b10697 0xf5e45384e909ea) (w 0x13ec45883a51079 0x22a41b888a70382 0x11a423687cd07ae 0xafc00684e90baa))) (q (q (w 0x13a405a87d6857f 0x3615f85bf001a 0x16fc2d48bcb0715 0x16fc455800d057e) (w 0x15a42ce400d857e 0x1e2c5918269016b 0xafe42885e90bd6 0x24a1b8c17317e9)) (q (w 0x1b742f4878b084e 0xc340b487c30bee 0x221c42880c91002 0x24e00087df0566) (w 0x21640e82f50109 0x16441b483ab095d 0x5a41868bc90b26 0x221c04980c91002)))) (q (q (q (w 0x43ef889d0566 0x12ec42b4093801a 0x221c01b8169061a 0x24c00087df0566) (w 0x24e006800111f2 0x2e9c2ba86731299 0x5a64288bd50682 0x2c4c1ca830b115d)) (q (w 0x140426784d10066 0x41a1c5c4b90a8e 0x5f424d80e1025a 0x7f43c58369046a) (w 0x15542f485eb067e 0xc345e485f70aa6 0x207401b817310a2 0x23bc0b489170832))) (q (q (w 0x221c14088f90126 0x43ef889d0566 0x2f2c4004093801a 0x221c04985a90192) (w 0x3400087df0566 0x41e0d7863a8127 0x1b2a096c2810831 0x31c41b382358466)) (q (w 0x4b41d2c887060e 0x214412f881d113a 0x1f7c0b98169122e 0xd9c11a836c8757) (w 0xc3401b423590a2 0xe940b98001046a 0x442887df02e6 0x1382049c093001a)))))) (q (q (q (q (q (w 0x4b444e42358462 0x2b321d2c25f103a 0xe921d5c86f0756 0x8342cb43a5801a) (w 0x8363848567175a 0x2b34437893f0b09 0x245c0b4820d121e 0x1f7c04984e9074a)) (q (w 0x5a600688f910a2 0x13ec477838b121d 0x1f7c15e893f09ea 0x13d447743a5875a) (w 0xf5e1d6886f0716 0xf5c13b89cd006d 0x343ef8293074a 0x13ec014886e87af))) (q (q (w 0x1f7c1d283d7121e 0x5a4149800d10a2 0xa600688f90126 0x16448781ed0755) (w 0x1663ef82b310a2 0x5a61c981a509a5 0x233a023c04709c5 0x1640494397872e)) (q (w 0x34014888711f2 0xe96457839480b3 0x261c48743ab834a 0xf5e27a84fb11de) (w 0x21441eb81ed10dd 0x221c02c82b3060e 0x24c00687df0052 0x17a42b4877a8053)))) (q (q (q (w 0xc2c1398a710b2e 0x134426783911626 0x1f543ee84b90a8e 0x13a43e384f309f2) (w 0xcfc339836880b3 0x113c12889cb0ad6 0x259c09687c10072 0x9ce13b81c10f8a)) (q (w 0x1f2c19f812d0f81 0x1f141b6836b0616 0x100609687ca87af 0x9dc13983d70072) (w 0x5d60ba836884e7 0xe40ba830d02a9 0x259c09687c1067e 0x12e412681c10f8a))) (q (q (w 0x9cc3ee84eb0faa 0x1f5c3e9829300b2 0xe6049802909d2 0x54c139c4010f81) (w 0x5dc13941538f8a 0x1643e2803902a6 0xa414987d70fa6 0x4cc5d340398126)) (q (w 0x13ac3ea8bd50682 0xe43f1820d0fba 0x24c27487c50fae 0x11042cf40398052) (w 0x17a413483910ef6 0x1e1a02cc4d1099e 0xe2099c8650716 0xa4149813306e2))))) (q (q (q (q (w 0x13a454141538126 0x2024096885c82ef 0x10060b9836c87af 0x209427989bd107d) (w 0x102e274817f030a 0x5de134856b02ed 0x17da20eca8b16b1 0x2d2c39b841f8bd2)) (q (w 0x4b4235881b14c2 0x107c16a44399136 0x11ac4be8a611696 0x10e427c8965025a) (w 0x10ee5568864883f 0x10e220fc173083d 0x18fc42e443982e6 0x5cc35d8367063a))) (q (q (w 0x187427c85c90f02 0x10ec01c841f0872 0xd9e049802902a6 0x107e3f584f90ffd) (w 0x54c1b3830d0192 0x10020a9c0290126 0x28ea1b3c2bd04ee 0x224a0b9c173057a)) (q (w 0x20ec00e8813025a 0xe40a982bd02e6 0x26d43aa81e482a7 0xf142d880588873) (w 0x2dda02cc54714e2 0x151c02c82fb04d2 0x21a442084f911ee 0x225a21ec84309d2)))) (q (q (q (w 0x7440b8447825a 0x210c46d843d057a 0xe4014809302a6 0x10f654d88f282a7) (w 0x4cc2058059041a 0x2534489445589d2 0x13e44a6887288b3 0x13e4489445988b2)) (q (w 0x13e40f7445b90e6 0x115422c4461904a 0x165c2a388f288ab 0x19cc439856b09e6) (w 0x13a42058269041a 0x15d45d3447385f6 0x12ec23084030ce6 0x1154239841d08b6))) (q (q (w 0xaf42c2891288ab 0x11ce15e858488c3 0x11de239817311c9 0x11e641d80771369) (w 0x11da240c57509bd 0x13a422a82bd08f2 0x9a44c944778526 0x151c53882fb0ce6)) (q (w 0x13a442084f911ee 0x21a2241c5e71086 0x23f4421848308e6 0x24c01c815308ee) (w 0x13cc3ea40398052 0x13a43e987c700b2 0x13cc43f41538816 0x216a239c2b3128e))))))))) (q (q (q (q (q (q (q (q (w 0x31ac23bc87f09e6 0xeac43e447388e6 0x151c02c84d1099e 0x102c0a984730972) (w 0xe4014809309d2 0x1f1c27c87dc82a7 0x221427c885a88e7 0x54c2398c6d090b)) (q (w 0x54e01c80290126 0x151c134856b0b2d 0x20a423b84850ce6 0x13a40a982fb060e) (w 0x54e01c80290126 0x1f2415e89b306d9 0x17ac4ca426984ee 0x9444e5856b03fa))) (q (q (w 0x31c413b87d3089e 0xe404984e904d2 0x952134c15304ee 0x9a4245c7c5057a) (w 0x54c04984e904ee 0xaf44d98a3a84d3 0x77a249c7c910fa 0x67c12687550a6a)) (q (w 0x26b224fc4b917d2 0x124c4b4849f03da 0x11e2249c1c109d2 0x124a252c7c5057a) (w 0x129401c802904d2 0x9a604984e902a6 0x21f415e80770871 0xbec18385350f92)))) (q (q (q (w 0x13a40a982690616 0x23da0a9c0390126 0x13a442084f900b2 0x7b443442699086) (w 0x2204159830704d2 0x54c3eb884311b6 0xe601c80290126 0x21cc02c84f311e5)) (q (w 0x54e274820d11ca 0x120e47e848310d1 0x134426783070755 0x219c25c85470716) (w 0xe2e274884f10da 0x151c0d083a5099d 0x10021d2c4b903b6 0x9dc1d287d5057a))) (q (q (w 0x4b444d43ab89d2 0x213415e801d1036 0x7b21d5c3ab0fba 0x122c43f87d50562) (w 0x127a0f6c277074a 0x22144dd884d0562 0x7b627483ab03da 0x13a410683a51335)) (q (w 0xeac23087dc8757 0x1f5a0f6c1ed03de 0xe2c0f68b9706ce 0xeb427e84f709e2) (w 0x1f5438083a683db 0x165c3da85470842 0x122c339856b0b3a 0xbec185853504ee))))) (q (q (q (q (w 0x226c096846083df 0x221415e801d1036 0xc1c0f787dd109a 0x15bc22388fc83df) (w 0x19cc2a388170b2e 0x220413b82bd003a 0x2e5c3eb884311ce 0xe2c0f6830703de)) (q (w 0xeb427e84f709e2 0xa404984e90072 0x21a427c88f6803b 0xe4c0d083d88053) (w 0x24e062801c8073 0x142c3e182bf1339 0x35c42b802483db 0x76606b81d883df))) (q (q (w 0x35c01281ed03de 0x221c47c88e10976 0x7be00e800d0126 0x154c08f8267010d) (w 0xda44ce8bc90bd6 0x76406b802510a2 0xe8400989ea84cf 0x16a42f584a10212)) (q (w 0xcfc4ce82211392 0x35c012899704ce 0x1e8442885fd0382 0x12e40b485050972) (w 0x238400e88ef0a0a 0x221c47c81ef001a 0x221c045800d0126 0xe5a084c00d0126)))) (q (q (q (w 0x144c4c7891d03da 0x17f401282b1176a 0x22c006801d01ae 0x24c443810910de) (w 0x22e00688f911c2 0x24e183830d1435 0x221a045c01d0116 0x145c02c4109818a)) (q (w 0x7b6227820480b3 0x70446d81331559 0x704205884c8267 0x16423b41ef89f2) (w 0x13e40e0887d110a 0x5bc3bc420583de 0x7043fc826795ea 0xe8431e42bf89e6))) (q (q (w 0x267414185a90e6e 0x1643ff89970442 0x70427482690972 0x2ab2134c1ef09f2) (w 0x17f415f8269130e 0x54c22c42698002 0x35c06082690906 0x31410281ef0382)) (q (w 0x5dc44242058002 0x115424141779102 0x4cc062817684d3 0x81417d83070ce6) (w 0x4ce00084f903de 0x6c00880170e09 0xda416f811a82ef 0x15ac0fe8a1b02de)))))) (q (q (q (q (q (w 0x113c12889cb1102 0x216c43e888504ee 0x4cc00084e9018a 0x30413387ea840b) (w 0x4cc102886500b2 0x99e15886c880b3 0x1ffa02cc20500b2 0xac4105816f0182)) (q (w 0x4cc102805910da 0xac4062882880b3 0x213413b820584aa 0x42748059104a) (w 0x187448040598266 0x54c241405980b2 0x8344454153904a 0x427480c51102))) (q (q (w 0x228458b82628417 0xac41ff8365063a 0x9dc10282770416 0x54e00084e902a6) (w 0x244c06289591109 0x5bc0ba415382a6 0x286c1b7888b0806 0x9a427580d7018a)) (q (w 0x21ca0bac00102a6 0x127c47e420592b2 0x256415884e912f2 0x5d4000857f040a) (w 0x253442c415382a6 0x166099805902a6 0x16424380d7061d 0x30411087ea82a7)))) (q (q (q (w 0x4cc0a9826701ae 0x740458059090e 0x7b44724059801a 0x7404980588117) (w 0x74006810880b3 0x165c2b586728127 0x22044a08277074a 0x13a44148abf110a)) (q (w 0x13dc278838b018a 0x74049800109fa 0x2c22049c059075a 0x1e2a099c3830e86) (w 0x265c0ec802b02fa 0x35c1d68471004a 0x1640068093060e 0x99c1c5401d803a))) (q (q (w 0x13c427b84fd075a 0x164049801d0002 0x17a42b486c2803b 0x8444578a710b2e) (w 0x134448484cf042e 0x22c445585470972 0x70427984f91152 0x58c4c1402b89d2)) (q (w 0x203c3e688a712d6 0x16600e8877025a 0xe4052812d0011 0x22c427588a91156) (w 0x21dc096880f00b2 0x22cc000802b10be 0x743e688a7001a 0x72a004c01d111a))))) (q (q (q (q (w 0x741a540598742 0x1d6c3e840098012 0x133c0d08395080a 0x22ac2a384b903b6) (w 0x13dc27888b11152 0x217c2748831075a 0x2f1444640938056 0x2ee45d68487063a)) (q (w 0x2445b85e710ee 0x3445980010126 0x29600e88ab003a 0x17040fe85350901) (w 0x5d61c889de82a7 0xa3c2dd84570d86 0x1c2c126883302a6 0x9f42e084b90072))) (q (q (w 0x22c427588a91156 0x2445b85e7014a 0xac42f8093114e 0x22cc00084e91062) (w 0x2d2004c00d003a 0x15342cf402b8882 0x8401586c30892 0x17dc41885e90bd6)) (q (w 0x13a4279885f1156 0x22cc00084f1114e 0x942049c01d001a 0x24c33b856b04ca) (w 0x13cc42f80091062 0x445584f1114e 0x24e00e800d1166 0x1b0c2b584410b29)))) (q (q (q (w 0x29c41e285e903fa 0x8d2052c5471062 0x15ac2ca85970786 0x133c1c880a50cee) (w 0x229c45584b90f42 0x151c274883109fa 0x134425c88aa814b 0x151c052885f033e)) (q (w 0x427480931152 0x24006801d1166 0x14d42bb84de8127 0x17a42f586c303fa) (w 0x92a052c8310b52 0x217c41887cd12d2 0x288405285f6816b 0x29625c819f13c2))) (q (q (w 0x2d405280c115e1 0x217c45488a71156 0x22c427c84eb09ee 0x427480090126) (w 0x26006801d1166 0xda006c2c516cd 0x291c44387df18fa 0x16fc1fe401d9296)) (q (w 0x2432049c109006f 0x72052c5670ad2 0x153c0fe401d8126 0xd4c06b82c48127) (w 0x2d9c523894b0012 0x238200ec01d11c2 0x7600e85090a16 0x165a05ac56905d9))))))) (q (q (q (q (q (q (w 0x15ac14e81098462 0x76629088da8397 0x236a0edc46d0589 0xa0444b420588d2) (w 0x83623782c48417 0x2ce2084c23d0211 0x236c47e89af041a 0xb144d787e2841b)) (q (w 0x241a9820c8443 0x58c5fa41d983b2 0x31440b87d7041b 0x76446d8897025a) (w 0x2ef431541d9803a 0x76444042358922 0x7600e88f9003a 0x766484821109a1))) (q (q (w 0x1382108c3490659 0x5f4632423d8356 0x11b40b585f71356 0x1f5a12ac7e3100a) (w 0x99e1a982c516ce 0x99c236871d0ba9 0x1fba134c009018a 0x12cc619816b025a)) (q (w 0x1f5c23685fb0b22 0x253412a82690a12 0x23f212ac0c9018a 0x11b4134cb39148e) (w 0x88600483530442 0x12cc5148141185d 0x16f42f985910b16 0x1f5c23688fd0bce)))) (q (q (q (w 0x15fc31282210a12 0x2df43cc86d3018a 0xb943c186f10146 0x13d4001838304aa) (w 0xa62110c009003a 0x1dcc3a486b10416 0x17542d485f30a76 0x634133846d148e)) (q (w 0x2427a8383018a 0x142421288968417 0x1e0c35a82210416 0x13d41c1825505ca) (w 0x239a105c01d0012 0x1f5423683fb148e 0x291a105c20b018a 0x886284878d03b6))) (q (q (w 0x241a9820b1102 0x134445784228417 0x151c53885b1099e 0xd4c0ed42558a2a) (w 0x20f410542678012 0xd4c11088688417 0x183a105c20b0012 0xce429f8563064e)) (q (w 0x1ca43af85a1122e 0x2df44f689fb063e 0x28c3a28715103a 0x1e4435686af0f46) (w 0xa6411186b50de2 0x233417285e30f06 0xe0c0c684f510a2 0xa0400480c91002))))) (q (q (q (q (w 0x1aec3d180848147 0x46c29d87730e92 0xa0405189ab0bf6 0xe0c27a857f113a) (w 0x1f7c064880102d6 0x21647c8009018a 0x23ba051c50111f1 0x2422110c085130e)) (q (w 0xc545a885b10146 0x88404288ef0a8e 0x74105888710de 0x9f62808b6a8147) (w 0x17ac18b821711f2 0x151c004835316a2 0x221c110808511de 0x74105886f0146))) (q (q (w 0x23941f587e2803b 0x23641f5836e810b 0x237c1f587dc8147 0x5f42f4825a8417) (w 0x1f5c0b582e314c2 0x17cc5408848842f 0x1f4c2f3816b0443 0x2162df83fd010a)) (q (w 0x179c0b58a611091 0x21446d88fd0fae 0x216062894b003a 0x121c1408b9912e9) (w 0x12b444985dd05ca 0x18840b582e310ae 0x28c10587d3031a 0x17f406285bf07fa)))) (q (q (q (w 0x28c10b88da8147 0x2400e80850bfa 0x1fea042c0c51296 0x2140aa87f707d6) (w 0x125c16a40858192 0x5745e98a6102fa 0x10fc24d84a88147 0x219401b88688417)) (q (w 0x3cc5704085810a 0x1acc4f140f38c0e 0x85e19181ad0e42 0x70c14c86430d51) (w 0xa040c681070c6a 0x1c6c6314283842e 0x1b4c1ac428f8d1e 0xfa40e183890f06))) (q (q (w 0x2fc0658b7d0c6a 0x1acc39042bf8006 0x85c15f81af084a 0xafe2778259064e) (w 0x9a2071c5eb01c5 0x140c46d42698a36 0x252c13488e51672 0x17ca134c085018a)) (q (w 0xa0408342ed8aa6 0x2e6c4064107912e 0x12b424b873685f7 0x5ac176881b0416) (w 0x16a444d87ff025a 0xcba105c51b0baa 0xd4c2ed82c50652 0xc1e00486210a36)))))) (q (q (q (q (q (w 0x124417d8ba11655 0x9643108307090e 0x176c2d482c50416 0x241a9851b0baa) (w 0x28c1eb420b8192 0x236c064820b0fd6 0x74062894b020a 0xd7a042c269010a)) (q (w 0x1b440e380910142 0x1adc4938691045e 0x19342b081ad13d2 0x96431a862f0386) (w 0xe644f54091864e 0xc9452b880a8143 0xdc44040a3863a 0x216042887d038f))) (q (q (w 0x11b40b581050441 0x82e06480f50ffe 0x1ef2117c9130bce 0x1e0c22686f1075e) (w 0x22ec2f482e5121a 0xb8c259885711e6 0x11b40b5817d020a 0x31406487e3100a)) (q (w 0x9a611784fb075a 0x3c35e83950b8d 0xbb402885030306 0x12e45a485750bce) (w 0x5ac259400f8a06 0xef408a42fb88da 0x17cc424840705f6 0xc1e06285e70012)))) (q (q (q (w 0x2534172878301bd 0x32418387f90706 0x3c236815481bf 0x13ec1d680df020a) (w 0x1d42007c269045e 0x179c06483070fd2 0x2d9c133810481bf 0x2dc42ba80df0a06)) (q (w 0x9a4007848713aa 0x38c2fd400f8b7e 0x23f206fc5e30bee 0xdec14840e3801e) (w 0xd3426584950036 0x5ac59c81d702fa 0xc042f985bd08da 0x75e2f382ed0bee))) (q (q (w 0x2ce2117c0c50fad 0x8bc23681d70a56 0x1fec00483ad06a6 0x3e00780e30192) (w 0x11b40b581d70441 0x31406487c70fd6 0xd4c00788730bce 0x140c006400f8012)) (q (w 0x10cc20b8a0c801b 0xb941e040e38736 0x6ca0ebc7430f06 0x18d41d986891616) (w 0xa3c39081cf08be 0x75c347871b0ec6 0x32c141822713f6 0x96427d8003017e))))) (q (q (q (q (w 0xe0c0c680090c42 0xd6430285868367 0xb943c186d30ec6 0x57425788570862) (w 0x6cc2438491098e 0x3143ec836f0706 0x3d4310825909f6 0xd4c00681550012)) (q (w 0x2a22006c00f0012 0x11343c187b70de2 0x215c218873705ca 0x5ac1c182fb02fa) (w 0x82c3ff88ed0bd2 0x291c27481050192 0x3cc0d941d788da 0x3ce0048621031a))) (q (q (w 0x2254193897712e9 0x177424382e501e6 0x5ac17184ad10ae 0x2431082590bfa) (w 0x6cc24482be8417 0x1ff43fc87ef01c6 0x13a40eb86210416 0x342368a47020a)) (q (w 0x36064800f0012 0x1b4429d857b0edd 0x88c0e183590556 0x37c14083270d4e) (w 0x239c44b8b7d0c6a 0x121c08380f31086 0x5ac17d84ad0862 0x11b400180bf0196)))) (q (q (q (w 0x24310825911ea 0x8bc47b87fb09f6 0x3600780c9001a 0xa04193848704c5) (w 0x5ac42e84ad01e7 0x3143e3800908da 0x3c00680c90fd6 0x105c2af8a5e801b)) (q (w 0x1b6c1d3400f8866 0x6ce4998b60820f 0x2f6c179880b090e 0x1f240aa805d00a2) (w 0xba20ebc8290012 0x118c131871b0b4a 0xec45b8420b8706 0x273c051820b090e))) (q (q (w 0x240eb80d7137e 0x179c44284fb1052 0x412110c8810b7a 0x21fc44081d708da) (w 0x3442d888b0442 0x175a0ebc085003a 0x21fc281810503b6 0x1dac557846283b7)) (q (w 0x230437786f71246 0x17412c84fb07de 0xc9c10742218182 0x10c4257848710ea) (w 0x21e4441815d0442 0x24442862109f6 0x6ca107ca1b0706 0x83c40582278922)))))))) (q (q (q (q (q (q (w 0x24ea107c00900ba 0xc9c4058163153e 0x1f2423688751466 0x244428621041e) (w 0x241a985bf03b6 0x75c440800d10b6 0x3600e8085001a 0x12b40be803d0271)) (q (w 0x20044a5816b010b 0x245c06280c90fbe 0x2c7a09cc00d110e 0x252c01e85f702fa) (w 0x31417287df02d6 0x3444380c91002 0x75e595889c807b 0x21bc12c803d110e))) (q (q (w 0x7448781390c42 0x245a01ec00d0012 0xb2a09cc00d071e 0xf9404841db890e) (w 0x96427d800f025a 0xa5c09c889d0c42 0x244668903052a 0x74487886f007a)) (q (w 0x3444380bf0196 0x121c057881c807b 0x214444e82cb093a 0x221c06488010012) (w 0x3447c800d122e 0x26412182028123 0xf40eb4099813a 0x74487862104b2)))) (q (q (q (w 0x221c004809110de 0x145c1ee403d801a 0x16628580588123 0x17a04ec2b704c1) (w 0x142c05a405f830a 0x20e1588082816b 0x55a09cc2b70495 0x2cc41cf4157856e)) (q (w 0x2a615b80a883af 0x2620adc16102b5 0xac40cb40998476 0x3c621980f082c3) (w 0x2aba0cbc49d0719 0x374164420384e2 0x83e15b824881bb 0x222100c46b0401))) (q (q (w 0xdcc26a40898006 0x7ae1b981ea845f 0x83a0adc2bd02b5 0x121c1e7415782ae) (w 0x90e15d89be841f 0x1f52124c3490dbd 0x1274030424b8486 0x9863e287c100c3)) (q (w 0x12a2131c4751875 0x58c5a54267892e 0x12bc21084dc84d3 0x154c09f849b0aee) (w 0x265c06f815d0bf6 0x9c625c882d0626 0x248c5658c6304d9 0x1db43b086bb0d26))))) (q (q (q (q (w 0x2b2c0d3826c8507 0x73c34689271246 0x61c14181c5076a 0xdfc26784d30a76) (w 0xb52136c25909f6 0x17ec2578553088a 0x24a141c313132e 0x178c2fb85fb0bd6)) (q (w 0xa3e1c287c88127 0x9942cf42918012 0x128c09e40d981b2 0xfc024824102f6) (w 0x25c0028a2d09be 0x59425c85bf036e 0x22043c68884812f 0x5f4530822c82f7))) (q (q (w 0xb5a116c15d17a6 0x58c13382959696 0xa560b18294852f 0x1b2a059c4970165) (w 0x7b42ca82370cee 0x278461b42ab889e 0x12e40cf80b90292 0x16542b58676857f)) (q (w 0x6941ca844b115e 0x140425c827d099e 0x2a243dc42c98a8e 0x23e216bc43108a6) (w 0x9245d642e38592 0x23e4124c5e7063e 0x38425642e990a2 0x65c2d78287151e)))) (q (q (q (w 0x21440b1833d00c2 0x8741dd81cc832f 0x23bc15f88f8843b 0xa1e1d684e909da) (w 0x16401582310379 0x2fb43dc42bf8a16 0x19c15f42fb84ae 0x7341dd82008603)) (q (w 0xadc09c821c8403 0x15c0a783c6843b 0x1dac101845c860f 0x308c37886f712c6) (w 0x80e13683d5086a 0x85c3908c390385 0x446088835e842f 0x9b63e280c10fd1))) (q (q (w 0x1ea185c2ff158d 0x15cc5a4430d8472 0x2622187c4b90a06 0x17ec57985eb0436) (w 0x86e4ce8313132e 0x1c6218ac00d0256 0x3b407481a902c6 0x16bc3c482a10cd2)) (q (w 0x3a615d846d0bb2 0x1e72076ca150fa5 0x10c421b859d04d6 0x53c5d8879c8353) (w 0x15ac0d483db0282 0x122437f85f70cee 0xc1058487091a 0x1ff42848009064e)))))) (w 0x1a98706 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,991336),(1,67),(2,75264155684696198229573766),(3,140202431103130),(4,2072640),(6,1139547607003365496),(7,38690312209626793616416816),(8,119860593524869),(10,92915846938676),(11,119860593524871),(12,92915846938689),(13,119860593524883),(14,1139543208956854392),(15,905324691513876630),(16,1085469776657326242),(17,3837346145833432154120),(18,136349912072312),(19,136350784110696),(20,1080990365681393769),(21,8892375605649040023728),(23,136905372278937),(26,37362456986138809420708510834007412352687574368281),(27,16711999689),(28,1040457421494231173),(30,139100301885560),(31,9076843046387410083975),(32,1085482422584795273),(34,628940642682630719701058314375),(35,74357498236005667501695111),(38,1551071083268925225450414491064301083404182972069113684021),(39,5132043909859028436182789365432477),(40,1148557004878659741),(41,1112516666678870180),(44,1085494517682479270),(47,1139536611148849264),(48,77078356160945321483190431),(49,9371761210253755842588),(51,1085494517279432839),(54,1085493417767805061),(56,5030535289218673172835560244584568),(57,7969898750789071061137),(58,7416379340485500854417),(60,716156463525953590),(61,1148550411634647206),(62,626473226634503924777362038946),(63,626472622171377931484373655672),(65,69218419633349396719222920),(66,77078171558358658321023000),(68,103374594882665907455410180),(69,76776124683523665716822088),(70,1085493417432424617),(72,1085493418036633764),(73,1139543208554152093),(75,41376927459831070891475719171201032337),(76,74357461319985226751139983),(77,841831266569043628779792211974),(78,905323042246467737),(80,74357498236005665488289863),(81,631424986975878622458354786356),(82,8892407130847169839230),(83,69823915520285844989608071),(84,74960079298657450158129224),(86,631424987049940348569582796873),(87,423374102792151071),(88,7121298997548305088669),(89,1117015316825890936),(90,9076883578784056991945),(91,96718751587136349269319728),(92,1040457421158785193),(102,76473450452698703169134748),(105,72846230123374959975014562),(106,16912908440),(108,5132066196709925276580774078177449),(110,103371717771632285326712983),(111,1139536611484385437),(113,572019281861664841),(114,905316444572688534),(116,1121521663688900761),(117,72844901903749110704627869),(118,109961633005640),(119,6896333734051585883214475298054150),(120,4685981958660025819144),(121,1004372540254511157),(122,131953476173936),(126,614091105457250925147466154104),(129,136905372786904),(130,136904701681880),(131,9408843893572164452551),(132,1085497268139057319),(134,96716463925149483541962779),(135,30528845261952103863279645),(136,11806492703664705503261),(137,74962292961989491101466744),(138,12080840758),(144,6789163015433742393479),(145,140204713058509),(148,1004406081668227212),(149,10470228022),(150,69822679785503),(151,29233467235619820632305282683280144284232951414790),(153,126039851594102631224352841),(154,16912678941),(155,628940642424295230179183345806),(156,76473007604734096521314457),(159,119860593524790),(162,1261024939771830280),(164,76473118411300978417803400),(168,65894058146388948185825332),(169,631419546256495266526410383522),(170,12080873624),(171,5172611205249305903495943348830361),(172,905316444371361942),(173,7121289982101438062745),(175,122059750908061),(176,69218124431394424298406047),(179,77078356174457223098310818),(180,8560320698774204096645),(185,110513871986841),(186,9335097462319832735945),(187,981897982156275784),(188,140202229358745),(189,1121497474365521972),(190,14497210528),(196,138553096519884),(200,11363649248705133297709),(201,9408965513854330847352),(202,139648446955646),(203,5172640921553310613686671201476728),(211,22951829511),(212,162917657561393707618281247979062425292688196569468564135991255048),(216,1324083581899038726),(217,423374101181308936),(218,344406966037028563259149392370652255076407),(222,95668787273862),(223,126455515504774),(225,14905446628856040955950),(226,911162558709718157057434591273),(227,136902688014388),(228,14905446628856175190060),(229,74357830299920293160566959),(230,1085478024269602969),(234,101716705206406),(235,846777897163538601),(236,71335183677961894102442152),(237,9408979015302061989983),(238,8523301086745326813319),(244,38689795520627303036166161),(245,3505205672211856277508),(246,1139543212245459120),(247,1139500324043431977),(248,207261633257479),(252,72846562326915467196104877),(254,102266259734690),(256,5152328795343201457773500202991769),(257,52474613196983716375724570340728090814256373971367880411942325445019197186056),(258,136904634474568),(259,2878016373705731522564),(260,1139548156826337442),(261,626473221579506015998273110071),(262,132504641331353),(263,77078356178969069196951647),(264,1148522919883980959),(266,1067459227310989472),(267,3300664114626700120080608365352217005864927236),(268,86871888822302),(269,1139536062198382749),(270,42374274412026305667644953261222641817),(272,21269940107317683262472557523728932889),(274,1842179509966004277),(275,571992888884535304),(276,6936804533563976687785),(277,136904701313193),(278,7969898750789339512856),(279,3456962635328106101837239585373518147319119876),(282,69822679662623),(286,1071984270166769703),(289,140204444131481),(291,1148557005348520098),(292,77078356138428422857965727),(293,9408960999255559667736),(294,9335097462319832473769),(295,11806492719058069733405),(296,1085498365570318505),(297,224854557270022),(298,9335174030110769086652),(301,126458468614348),(303,1116980126815944728),(304,631425893670464073589623865368),(305,32040039520039329344274460),(307,120411020460191),(308,972891332455686297),(310,10940022936),(312,5132058766349421989188282032037942),(313,711652312531509272),(314,139100570427549),(318,1085497268072390820),(321,5132016673363926788083869293879336),(323,5132063703600624350676944742588489),(324,115457138711704186097508407),(327,5132066178271334303407197984841752),(328,626472922152262488208886390808),(330,65894427067753027297550376),(331,65289669010040533357371432),(334,74357830281905344559308966),(341,626470506366942364318762967202),(343,138555176714409),(351,8892371088854870196358),(356,76473450461726244731265186),(357,9408979015306088562845),(359,631425893117061760725328085149),(360,135802035544228),(361,1085497268072390852),(362,981897982156013608),(363,6653244441102725358964401544658985),(368,136904701575369),(369,626472622171580603913771171960),(371,76470978332271153312424093),(372,77078356169959117807673464),(373,136904768299161),(374,139105000005837),(376,76470904500257762621759535),(377,1148557008704356527),(378,132505043992735),(380,869298643609600157),(381,614091105235862954318315790377),(382,851279847053607069),(384,8892371088854870196377),(386,70126147164357731277897860),(387,38688024583647283760013329),(389,139100771778741),(390,9408924972111030116527),(391,1148554809681158351),(392,614072969614570293304333631553),(394,76473745596087086875607094),(397,623994626029937018011582275740),(399,1148557008703971487),(400,1085478024403820697),(404,576530577600553015),(408,5152358512252148733676797597917337),(409,626472622171472500479008940152),(413,106113676853276),(414,9408979020254293516441),(415,869299742987010207),(416,1148524020670759074),(417,4706024168036775800163521241841817),(418,3837377684776195489828),(419,12349513891),(422,77078356160941473930887326),(423,1842008532686258180),(426,139104396026083),(429,22747195277407015798403392247230875854149496610841),(432,4722911454162711871520),(433,4685801793232843481095),(439,125356406407268),(440,132504641609881),(442,55531511816199),(443,887298196832829572),(444,896305396087570564),(446,124804368744580),(448,572008834085085237),(458,112163609419908),(465,54407528636407517608443956),(467,113263121064070),(468,126457260597382),(475,1139543212245295273),(476,1261048029985841169),(479,139648446742581),(484,7711671380095188181124),(485,9408924971009639309481),(486,468414497984413703),(487,77078356178969069197443234),(488,3911128621277153304582),(489,8560226109437932413064),(495,1396185707835744306),(496,9408979015306088480792),(497,136899398795288),(498,328793012723589127),(499,15436316824),(500,15053020595190753755202),(503,12101519019901194674201),(504,986377388634980484),(505,5132058759699407531524040141357188),(507,126455985143934),(521,92369446043673),(524,69822679760927),(525,136905708314825),(526,1080989266169765993),(527,8855193845888011018268),(530,1396185707835744309),(540,70124818818631641123307656),(541,8855337967673156640840),(542,9371972902526926135401),(557,9372026945722454581353),(569,8855193843688987762712),(571,8412526037911579992116),(572,8560118005452340666440),(573,138554573168781),(574,76171219038349435975631020),(575,1139543212245295261),(578,8855247895680609230900),(611,98966650945566),(620,75264709141079201391853694),(624,1071984270166769830),(626,1031423831812808851),(666,1040433780048076967),(673,1639371844329504812),(684,1135039063399170220),(685,1135037413527748780),(702,1144045712428351662),(779,140203706269886),(780,138553767559237),(781,76171182117838041390874820),(789,1396185707164516383),(790,1769950938648330244),(791,1787965337157812228),(793,122059750629533),(794,1823994134176776196),(796,3514711),(801,3383390),(807,76171219038349435975893196),(816,3514649),(817,3547417),(819,3383583),(821,3514655),(822,3547423),(823,105015844151461),(824,7121271971551890391199),(827,1139514621721690274),(840,3481897),(844,1783483730447679532),(850,77078097798411661318832287),(853,169878707691573),(856,3547445),(861,3547447),(874,72845455265533977341075596),(876,3547457),(877,140202699489415),(886,684616416082755608),(889,3023177),(897,1026940575633997924),(915,115457138711703636341669943),(917,138548264091780),(923,1080983771162443888),(926,981897982155882520),(927,810728206269186100),(929,3416421),(930,3481957),(936,1139548157497426082),(938,869296994543542434),(941,76473450484245340299215005),(953,107598382910851808959569961),(961,126034354072493372836585513),(962,1134992872366907445),(963,1026930674324283433),(965,1117012568181407864),(976,9335097462319832539309),(977,1396151622304153631),(983,238048428613682),(986,71939646596761015184359593),(1011,8892371076208741654664),(1018,1085498367651127501),(1027,112710479200401),(1032,1148557009711145167),(1043,27985059917),(1045,9076883578782177681577),(1049,9408884439714182586569),(1050,98967322140813),(1056,1035953266741813289),(1063,1035937876733272169),(1065,8855504633849214927005),(1096,9408924974860010840240),(1116,8449455565305607004329),(1121,1396151622304178207),(1125,11438062288574054146079),(1141,9408979023553701380196),(1152,8590925918),(1154,8855464075059792781364),(1158,1144034165945630846),(1165,96718788228420168440864797),(1168,108313439240333),(1169,3383639),(1171,3383607),(1172,2287643984012358393864),(1174,1071984270166614182),(1175,140203706269907),(1179,129754452705332),(1180,3383679),(1181,576530577600528439),(1184,1067452075250319412),(1185,1139547611097505976),(1186,138549270151198),(1188,119307280253000),(1189,119305065267224),(1190,17114833084),(1194,11400664334043095466032),(1197,833265447134494760),(1201,3416405),(1212,9372026978707803414633),(1213,9408911461862038323398),(1219,139104396026044),(1227,139102919237789),(1228,1080989263015518262),(1229,9371972920119112179817),(1230,139104999612573),(1232,833250047327371304),(1233,70126110225834137407783044),(1235,3416373),(1236,833258850064728118),(1237,139104395829436),(1238,8855464059666629992472),(1240,1121531562716209321),(1244,8412616104406569263134),(1245,1080989268317249641),(1247,140204444156057),(1249,8523301086745796616327),(1250,8892402627796627202245),(1251,1126021967331434643),(1253,9335137996364538290345),(1255,1121498015665127448),(1257,70126147164359930502480004),(1261,1144046255405473857),(1264,9335097462319832735908),(1265,1396149973036736550),(1267,8892393620597372231855),(1268,11437553318590417379366),(1269,74357498236005667501834374),(1272,1026930674324283446),(1273,1085498367650955437),(1275,1148555905367113890),(1277,186923755470921),(1284,1080989261941514281),(1287,1148557008704356542),(1288,9224371956382669463709),(1292,3481929),(1294,1144052852475240513),(1295,103366241058867),(1299,1396151622304055327),(1302,1121523316177813670),(1305,70377267453983),(1307,139104395632813),(1308,9298023808193998979227),(1309,905324691513933977),(1312,14093889002893577035807),(1314,14899871777),(1317,89464679944441726964645896),(1318,86869942198326),(1324,468414498119122952),(1328,118761014763680),(1331,9076843046387409543207),(1332,19948973304261589440970756),(1336,1139548160853319868),(1339,812120100536059364814025449509),(1346,1085498367449571504),(1347,9408911461862038323366),(1352,30528845261953755143987229),(1354,9150233644881339097129),(1359,14496825439),(1362,4722911454162846089248),(1364,77078097884006443725979810),(1365,1135039056150732865),(1366,1080973869852729385),(1370,815249949449183366),(1372,1135039062794510441),(1373,1080990362527146085),(1374,140203907547343),(1375,8412616116501197168692),(1376,1135032463845695593),(1379,103366643876021),(1381,170428463505427),(1382,1117018059497611305),(1383,16980082875),(1387,122060287484057),(1396,106115557138460),(1398,9408924972660920287408),(1399,13134550210374026240036),(1401,139100838863012),(1409,140204713058533),(1412,107603732844979536310083652),(1414,9371815281487770419216),(1421,584377824689863841435209760933),(1431,139100368961693),(1436,140204444549336),(1440,574473697957081921931403395206),(1441,1139548160786006189),(1442,9408843893572164059160),(1445,972891332455694495),(1448,139105000104165),(1456,1261043631872221192),(1457,8892375604550803300525),(1458,8855193826645483528232),(1460,229254953140297),(1461,1062977070912282788),(1463,136904701681848),(1470,224854557499398),(1472,8590925894),(1475,576527276918104117),(1483,1080990362527146057),(1485,122060287500441),(1490,27649900665),(1491,1148557009174192318),(1492,3088454),(1494,1148557009375518910),(1495,8560329680133324923046),(1496,132506050625681),(1499,1031427680908943513),(1500,1148555360108077278),(1506,51681207705653),(1507,69827109068831),(1512,13134550210374361751588),(1517,1148557009911931039),(1518,9335137999664684048585),(1521,22952271903),(1524,1031430430090764457),(1525,74357498236005667703144583),(1527,130303739035805),(1530,132504641339545),(1537,1135012667871666289),(1541,2801887),(1542,1148555359906750654),(1543,2801863),(1544,13355712633),(1545,1697987916973531302),(1546,136904701575352),(1547,11363649245956354228265),(1549,89464348029149190027550728),(1552,15975173135897138167840),(1555,17613609726801645310645872814238875652),(1561,88520953937948),(1562,170435509993527),(1566,122105418945716624359235621),(1574,126455984930844),(1575,8855252377839759532060),(1582,27716837426),(1593,1135012667871715449),(1596,1148550411634647238),(1598,132504641314969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x306c0d682850d31 0x1ad434782ad0552 0x72e2f881ca862f 0x16c418b81330cee) (w 0xe0c1e6862f0352 0x1743fe87f909ea 0xc06180c10176 0x14242df8009064e)) (q (w 0xa1461e83448353 0x29dc1a243178b4a 0xa7427084b50732 0x286418b82a70356) (w 0x27ec38b87130d76 0x15ac111838309ea 0xab45338464854f 0x17dc35a871b0b62))) (q (q (w 0x18d415343238266 0xf32153c00306ea 0x16c40e5405580aa 0x1541e8848d0416) (w 0x2f41918677054e 0x1efc27a8383018e 0x14240d487d90faa 0x24193800304da)) (q (w 0x3a401b80ed0b7e 0x10d411041a98436 0x24ec129848907d2 0xe0c31080f100aa) (w 0x1743fe87f90ffe 0x2419380030182 0x2da436941cb9412 0x38c105c11107a2)))) (q (q (q (w 0xe0c310825900aa 0x1f643ea87bf0fba 0xc0d48a090396 0xdc0768009064e) (w 0x1f1a0d4c21b01d2 0x3a40d481cb8826 0xc540ca83e70436 0x6a6006821b01d2)) (q (w 0x29044068271112d 0x13ec0e7868d1272 0x226c02e862104b2 0x133444988a110ba) (w 0x17ec0c3841b139e 0x16a42da85dd053e 0x267423f831315e6 0x73e004812b0526))) (q (q (w 0x886486857709b1 0x204c24384210c65 0x15dc519893b09ba 0xc9c46f81770c42) (w 0x12bc0a0892884a7 0x137c21384210356 0x27aa138c57709ba 0x9c400b801b07e6)) (q (w 0x884193825300ba 0x111425742218012 0x1ecc40b848702ca 0x18840f48a331276) (w 0xc9c10288f704b6 0x42c0048221189a 0x17542d985b1132e 0x12ba085c99d0b52))))) (q (q (q (q (w 0x57424d811f0792 0x1cf43108a330f82 0xa0a102c7e30fba 0x1e94404848702ca) (w 0x18840f48a331276 0x21cc432886d064e 0x133406f82050216 0x68c0d2841b0aa6)) (q (w 0x2bcc2d485fb02fe 0x267423f8313132e 0xdc3fd410b8012 0x3c4244820282cb) (w 0x188412c84fb1276 0xb2425c85030ffe 0x594076805d0ff6 0x9b400180c10ffa))) (q (q (w 0x1342078c009064e 0x14544a1829b06aa 0x24ea0b2c54704aa 0x258c0d3800301de) (w 0x3be36886d31246 0x96427d8111001e 0xeb40b287dd0c42 0x3c43ec87bf07c6)) (q (w 0x42c0ca81cb064e 0x6a40068009039e 0x3be077811081e3 0x16bc15084cd0be5) (w 0x11b42ec85db0b52 0x340d480f10576 0x267401b83e681e3 0x8cc2ce410b8bce)))) (q (q (q (w 0x142408184a30ea2 0x179c5dc8bad0ace 0x179c5ed82088223 0xb9436b835682cb) (w 0x51c5b085f70cc2 0x9640b28219064a 0x24060805d0ffe 0x51e2f3899d04da)) (q (w 0x127410c83251521 0x92c37683e1090e 0xa4c0048111028e 0x179c4ce826d0bfa) (w 0x4ac08580ed07ce 0x179c4ce80e90396 0x9b40b383f681d3 0x3a42f3899d0bfa))) (q (q (w 0x3600680f10486 0x3a63fb80c910f9 0x1fea076c3bf1115 0x42e44080f18192) (w 0xba2088c21b0079 0xf420a3c03d001a 0xc94056810f091e 0x1540a3881d0286)) (q (w 0x233448184f50706 0x2440088ef10de 0x34088889d0bce 0x6bc2478206815b) (w 0x248c513846308ca 0xb941ab86d1124e 0x20740a0894d064a 0x97c17d8147810a)))))) (q (q (q (q (q (w 0x30443780ad1292 0x2440080bd018e 0x340888025113a 0x44419e8024815b) (w 0xbcc33b4165801a 0x43c2fb88f9090e 0x59440e8143064a 0x179c004880111de)) (q (w 0x444428803d113a 0x51a0b2c00d015a 0x9640b2894904be 0x21bc44e80ad121e) (w 0x2f406380c1004a 0x2400681111002 0x1c4c3a28b08815b 0x240c1cd83d113f6))) (q (q (w 0xf402a8801119a 0x23bc1c1886f09ea 0x3408880251292 0x117c24384ae828f) (w 0x1bc438d82d7028e 0xe0c43784f50266 0x940b188ef1292 0x4ce006803d0222)) (q (w 0x1ee437c814d1841 0x51e2578bb105ae 0x1ee41cc805b0045 0x16c4135823109ce) (w 0x15342f9859b0b52 0x3443780b30946 0x2a540a340238ad6 0x13d440080231762)))) (q (q (q (w 0x23bc4a4838310de 0x940b1889d064e 0x2b448b80090222 0xf4099867705ca) (w 0x1c5a011c00d10a2 0xf4404d83170f5e 0x88c011848d0912 0x214448181330cee)) (q (w 0x2b448b8009064e 0xf444e80550c6a 0x944a484f50706 0x2f406388ef10de) (w 0x3446681111002 0x43a011c00d11f2 0x207424881430656 0x23bc4a4802300b7))) (q (q (w 0x2408880251002 0x8e00680ad122e 0x1b6434c82ef06ad 0x6bc0d687230c5e) (w 0x106411a828508c6 0x12440a1832b113a 0x240c12f82fb103a 0x304012886f119a)) (q (w 0x44440080bd018e 0x3405689170012 0x112c059409b8046 0x43e0b184b3095a) (w 0x23bc011809b00b6 0x2408880251002 0x8e00680ad122e 0xe0c19380550415))))) (q (q (q (q (w 0x233448180e3113a 0x2b34088880111de 0x21bc12c89170c42 0x227202ac009001a) (w 0x97c40e805b9466 0x8c487862100aa 0x30400480ad122e 0x8e00681111002)) (q (w 0x1b4402ac10d0249 0x50c35c89270cd6 0x119c04782068137 0x199c49187b9024e) (w 0xd5c5fa86d102e2 0xa14317869905de 0x18ac3d181af035a 0x240c0a182fb0136))) (q (q (w 0x1244470886f119a 0x2cc257408f866e 0xb3414f409b82ba 0xd4c189899d0b6a) (w 0x940628009110e 0x72056c00d0fbe 0xeb4011885105c6 0x2b406b800d04be)) (q (w 0x3424e8196803b 0x436222878a81c7 0x6942a980870136 0x7cc57985fb023e) (w 0x214406f8313132e 0x227419380ee8137 0x1884007809b1002 0x13ec01e80e3122e)))) (q (q (q (w 0x2400e890f04b2 0x21bc481816304be 0x2b406b8023001a 0x2524047889c803b) (w 0x2c0c48b847f1002 0x23c1d682e2811f 0x11fc40080c7017a 0x2074056802310a2)) (q (w 0x2401e800d003a 0x1b6433680548047 0x83c0a184630e46 0x200419288f90b82) (w 0x21442f3899d113a 0x96401e801d103a 0x344378023121e 0x188402d403d8012))) (q (q (w 0x8c487803d122e 0x3400e881d0012 0xab401d8206801b 0x7656580c308ca) (w 0x13b407a81031101 0x8e0068883002a 0xee201dc0c5038d 0x1c8c1ad87a70cc6)) (q (w 0x167423284a308a6 0x1744415856b0732 0x24c3ad854d04ca 0x13b407a817b1102) (w 0x20a40aa836f0046 0x220c00a84e90012 0x31401d887d001a 0x1b6c00d81508047))))))) (q (q (q (q (q (q (w 0xd342a98499092a 0x222c49b85bd17b6 0x250406c403d83f6 0x20a406f84bb01ea) (w 0x25c3d3405582aa 0x28cc0f481051016 0xc9c02a86211102 0x21f401180df007a)) (q (w 0x5427481150076 0x3406288831052 0x560aa800906a6 0x8b43f1812d098d) (w 0x1f240aa84691672 0x128c508873c8047 0x57417a85b10b6e 0x15ac3e0829d0b3a))) (q (q (w 0x9942df8103036e 0x4b4049875b0a9a 0x13b414880f50fae 0x1f4c3e487c502aa) (w 0x6427481150046 0x5400680090fb2 0x2414781148077 0x36201ec015001a)) (q (w 0x121c19440558a8e 0x2641208049027a 0x6dc26f800509c6 0x18843eb85bf0972) (w 0x1f040ae805501ea 0x1f5406f803d025a 0x13a408a80230076 0x1f143ec87c90032)))) (q (q (q (w 0x5540068009002a 0x17644df8330800b 0xb0c017846d05d6 0xf9a002c00d000a) (w 0xbac4d885a9133a 0x3400282b90456 0x13a447a8018802b 0xae4004822b002a)) (q (w 0x75a002c00d000a 0x121c02640158cee 0x28cc193881d1276 0x21448789170c42) (w 0x24470894b18fa 0x26a4064880102d6 0x1406287df001a 0x3f419980b28033))) (q (q (w 0x8e428810f01c2 0x249c4d386d1025d 0x29a40e189e90d6a 0xbe31a83270502) (w 0xee173822306c6 0x23bc47c84b9049a 0x8c48784ed0c42 0x23340e0812d103a)) (q (w 0x9c274800910a2 0x5ac06580bf1206 0x344d480c91002 0x6400280c50fbe) (w 0x2bc0ed88f8807b 0x244288023103a 0x344d480c91002 0xf448b80c50fbe))))) (q (q (q (q (w 0x7ec0a94023800a 0xbb406f84b91686 0x243c27688ef11f2 0xf448b85e70046) (w 0x9c27488510032 0x3244008903001a 0x15ac3da4019800a 0x1d6c2a782e703f6)) (q (w 0xbd409083a711f2 0x5ac51d84e910a2 0x121c2f381928047 0x207409680af122e) (w 0x9c004889d0046 0x32440080191206 0x1406287df001a 0x188401d881c8047))) (q (q (w 0x214446681c1025a 0x12e412680cb017e 0x243c27688ef11f2 0x8c44e84e911c2) (w 0x20040b580191476 0x9c06287df0192 0x221c004800d1206 0x1264083403b800a)) (q (w 0x179c16582cf05da 0x23bc47c803b122e 0x2384011890f09da 0x1f7c0b580191476) (w 0x221c06480c51002 0x240c006802710a2 0x74c2714019800a 0x16c43c5804f0742)))) (q (q (q (w 0x17e447c83f50b52 0x6d401a885307d2 0x123401384e9119a 0xc9c3ef893b0912) (w 0x57408d80fb0226 0x241888a33103a 0x253448b889d1206 0x644ad80250626)) (q (w 0x8e002800d0382 0x12ac3dc84090219 0x8c470847103d2 0x243c08d811f01f6) (w 0x2074243811302ba 0xc441938a331276 0x2274189894d122e 0x7044ad87df004a))) (q (q (w 0x640048005001a 0x8c13a80188047 0xee10e8200806b 0x94006802300fd) (w 0xf60028019006a 0x245c3378237174d 0xd7429a862103ca 0x1b6417282ff0cee)) (q (w 0x119455a8723053e 0x22741cc8049064a 0x1ee44d1825d11f2 0x5040b8819d0332) (w 0x1dc09c881d00e2 0x2a44a58a3b003e 0xf4487828711c2 0xd440080250182)))))) (q (q (q (q (q (w 0x9c27480190046 0x2144481800d0012 0x1e1c4324005800a 0x20242798814801b) (w 0x7e42088688033 0x1e1c00684f110cd 0x206c27c88088047 0x2ab45b2843a804b)) (q (w 0xd60f78824804f 0x241a985c30599 0x13f4433403d800a 0x1704475404989e2) (w 0x1360028001003e 0x6ac02c849505a9 0x118c39186bb144e 0x121c02684f31342))) (q (q (w 0x9245dc807d0032 0xf401a84e90bce 0x4024800d003e 0xd4c2e182c70526) (w 0x1c0a026c0050012 0xc040b18a6104ce 0x28cc40a844f08d6 0x124006801f112a)) (q (w 0x14004861f0002 0x113c2358296809f 0x13cc4d08a330032 0x13421e861f009e) (w 0x12400682c70526 0x241a980010b86 0x22a00cc03d000a 0x13a40ec887309fa)))) (q (q (q (w 0x151c25c80050002 0x17a405a890c809b 0x10141ca404f8b52 0x6ec0ea85990786) (w 0x7f42b5829d09ba 0xa6c53885a90bd6 0x133c01982c70f42 0x13a42e184b904fa)) (q (w 0x401a800906a6 0xce00c8547000a 0x113c33b856f0b29 0x1562a385e714e2) (w 0xcc42782ab058d 0x13a42e180190a8e 0x401a800906a6 0x13e444d4019800a))) (q (q (w 0x6ac513403390ba 0x1e041cc86bb09c6 0x427485c91702 0x1254179824680b7) (w 0x9402d86230e6e 0x1704419806180c2 0x12e40ba803508b6 0x107427480270052)) (q (w 0x241a985c3058e 0x1400080190066 0x1f624b84ac80e3 0x1f414a84f90e6d) (w 0xa425c817504d2 0x11ac0b1841d09d2 0x28cc012807d804e 0x6401980710c3e))))) (q (q (q (q (w 0x140048001007a 0x1c0c27982d48033 0x17045ee8811092a 0x13a42f385671772) (w 0x4024800d003e 0x13cc44a400d800a 0xc9c5c3403d90ba 0x10f4004861f007a)) (q (w 0x1260028001001a 0xab41cc856b0479 0x13a451b8ba903fa 0x1e0435d801f006a) (w 0xf4193861f0b92 0xc2c006843d0012 0x14000804908ee 0x2244026400d8032))) (q (q (w 0x1400084e903b2 0x6600684b90a8e 0x4245a885a90539 0x151c25c89870cee) (w 0xf658188fc803f 0xe4402a804f0be5 0x12e400c84cf0592 0x401a84e9007a)) (q (w 0x660068547000a 0x12625c8b1b04f9 0x50416d813b1019 0x7f4215831d0656) (w 0x10b41ac8361016e 0x91410982370afa 0x213c22781ed0b2a 0x151c01a84e90092)))) (q (q (q (w 0x17243c086d90bfa 0x7b2024c2e50c3e 0x19dc427844f13ce 0x644c38049003e) (w 0x24274800d0a8e 0x360028001006a 0x107c012831f00a1 0xd400480c900b6)) (q (w 0xa42e0841d0972 0x66002800d0002 0x188c39b8495079d 0x170441980330032) (w 0x5d401a80090bce 0x13a401380290972 0x340008485083a 0x1f42394019800a))) (q (q (w 0x1aec2128032803f 0x276c22d85c90f02 0x400484850032 0xca00cc005001a) (w 0x116c2e0883300c2 0x12e40ba80350012 0x107427480270052 0x640028001001a)) (q (w 0xa6246801c8033 0x248c3c086bb1202 0x7c01ac5c90eea 0xcc1938a33004a) (w 0x9c1d680190c3e 0x140008009001a 0x840fc8152801b 0x31463e87e28033)))))))) (q (q (q (q (q (q (q (w 0x44cd888b01da 0x2f1439f401f800a 0x4fc36d80110036 0x1652012c495090e) (w 0xc74012844b0a9a 0x159c5dc85c11022 0x13a400f85e7175a 0x3c200fc0050002)) (q (w 0x236c06287d718fa 0x239c002800109e2 0x7e00f80279102 0x29a4019c15d05e1) (w 0x7c456580cb02aa 0x7043e5832713d2 0x1e0435d8003001a 0x14004861f0b92))) (q (q (w 0x272c062820d0f8a 0x1400084e9089e 0x153c1734049801a 0x29a40b1875b0446) (w 0x2b2c3e980cb01d2 0xc9c06289e903e2 0x704024883b13e2 0xc00084f1001a)) (q (w 0x187c2e487810d76 0x1260028009003e 0xc9c3e480290c85 0x12455f8875041a) (w 0x1e043ba86bb1246 0x187c00084f10b92 0xa60028009003e 0x1e0435d84251129)))) (q (q (q (w 0x187c014887f0b92 0xa60028009003e 0xe6422f84870951 0x314139846b0642) (w 0x4b44dc4049889e 0x126000804913e2 0x12443a8a331015 0x342e487751246)) (q (w 0x14004801f0c3e 0xba00fc0270052 0x151c3ad40278446 0xd4c066857f00be) (w 0xa600f800d0012 0xf6014803d003d 0xc9c14081f1025d 0x17243c086b10db2))) (q (q (w 0xb9444b80498c3e 0xf400180bf130e 0x340e080050012 0x2204014801f0976) (w 0x2b3c0fe401f8052 0x13c446d40298cee 0x159c543403d91ce 0x1360c0818510b2)) (q (w 0x7ec2b58c0f0f69 0x26ac027405589d2 0x6544ce83130b62 0xde44bd404f9336) (w 0x1b6c00d801106fa 0x2ee409184950932 0x13402785e70ace 0xc9c01a404d89d2))))) (q (q (q (q (w 0x5fc597826c809f 0x28dc02a802880bf 0x187c2e487751246 0x24000800d009a) (w 0x13600f805f000a 0x304626861f009d 0x1f5c01e8897075a 0x140048001009a)) (q (w 0x13c423c404d803e 0x102027c4e9107e 0x1f9c3da859d04a2 0xa40fd82650ad6) (w 0xadc02784e9146e 0x4006804d003e 0x83401d4029800a 0xf201dc2b708d6))) (q (q (w 0xadc027803b0052 0x340028001009a 0x3400f83b7003e 0xa655d88e6803f) (w 0xc741938a0f12f1 0x11942438415003a 0x1aec49189991202 0x313c2e487810eea)) (q (w 0x26b406280c1120a 0xa44dd83ad0012 0xee0028001003e 0x20fa020c46b02f1) (w 0x222026c84d09d6 0x1e043ba86bb1246 0x2a7c057404f875a 0x1043ff881b02d6)))) (q (q (q (w 0x13c2e489db0c46 0x32c4cc828108d6 0x2448280c9017e 0x14000801f1376) (w 0x2e9c4ed40418076 0x8dc3da83991702 0x6dc0f181e50cde 0xadc00a81f303f6)) (q (w 0xec03b804d0082 0x13a400489bb0052 0x7c00680050002 0x54c0178912802b) (w 0x5ac17381fb0446 0x1ffc07a881b03e2 0x23fc42688cb1136 0xc25d801f0382))) (q (q (w 0x9342e487810d76 0x32400084e9001a 0x1400480150972 0x9ca01dc0cb017e) (w 0x1f8c0f8802f0066 0x4540aa87c50fb2 0x172400184bb0382 0x3425c824d0012)) (q (w 0x1400084e9002a 0xbe06580bf018a 0x56403c8a4d08c5 0x1fbc44988a10072) (w 0x30cc01382e68067 0x3a4409883b11ca 0x7c462e804f0f46 0x70401780330502)))))) (q (q (q (q (q (w 0x1e0435d80030976 0x9342e487751246 0x12e406484e9001a 0x32c05f8009002a) (w 0x14000803b09ee 0x54c0fd8050804f 0x222017c82d0fde 0x13dc013802f0502)) (q (w 0x32405f80cb0076 0x1dd449187810d76 0x3425c824d0b92 0x1400084e9002a) (w 0x39406883a2804f 0xd440587c902c6 0xbe43e83271466 0x7ec01286a51015))) (q (q (w 0x54c41980a300b6 0xbc44585e70b82 0x13dc43e803902ea 0x9c442882910ea) (w 0x427484b9049a 0x2400a801f001a 0x13c46d4025800a 0x225c14080bf0196)) (q (w 0x17240128b971102 0x96002801f0002 0x7ec06f80c90ffd 0x13a425c824d02a6) (w 0x276c00a800d0002 0x943118885109a 0x9e00f80050012 0x12b40be84950e6d)))) (q (q (q (w 0x1ffc235816b05da 0x2e5c46f80c901ea 0x188c2f38885004e 0x24000802513b6) (w 0x9600a801f000a 0xa341bb853517d5 0xa8c01c85af0516 0x4ac27b83131126)) (q (w 0x2e40cf882d1136 0x9e27484b9049a 0xa8c031827f07bd 0x1ffc1cc8313059e) (w 0x21343ee80c108ca 0x9c004819f0976 0x3400f8015004a 0x862017c0050002))) (q (q (w 0xc4c2f88195045e 0x741518327064a 0x1194044841504fe 0x240405d80c10186) (w 0x67c27484b909a2 0xbc27b801f004e 0x1e0435d87751246 0x5401280090b92)) (q (w 0x760028001001a 0xc4c08f8075010d 0x1f043df815d05ce 0x9341938a33049e) (w 0x67c27484b913c2 0x258c22e87810db2 0xdfc00485c90eee 0x7c01280270172))))) (q (q (q (q (w 0x743e280050002 0xce00680150072 0x170408b891b04c1 0xd614987e30dda) (w 0x7401a80330fa5 0x1174013802f09ee 0x1b6435d89631246 0x17243c087770eea)) (q (w 0x7c00280090002 0x5401280b906fe 0x1941bb401d801a 0xadc0a4834700d6) (w 0x13a405c801d09ca 0x5400680050002 0x287c044401d804a 0xf9c05d80c30626))) (q (q (w 0x1aec5cb819f0fae 0x17243ba89230f02 0x3400a8025112e 0x1400f801d0002) (w 0x11e409c88da804f 0x745cb8027056e 0x34002800109d2 0x760128015003e)) (q (w 0xbfc45c82b70fb9 0x12e412681530182 0x54006800109d2 0x21340128c4f13b6) (w 0x14004801d0c46 0x7431188f7003e 0x160028009003e 0x304a004c23303f9)))) (q (q (q (w 0x24e439385c90aba 0x6a006c927186a 0x6b44f14015938e 0x255460b401d866a) (w 0x961588228803f 0x1312013c4951771 0xbe27a818f070e 0x32015c50b0055)) (q (w 0x8dc0f04033864e 0x14d40fe803f125a 0x16bc146828b06ee 0xee0d68c26806b) (w 0x78201fc0570289 0x1060d084d3005a 0x13663c804b00f5 0x1caa027c00510a9))) (q (q (w 0x644bd4051800a 0x14342d885ed0bde 0x75a00ccbb90ace 0x246202ac29f175e) (w 0x11c4f54057800a 0x46451c811e808f 0xac413b81de80b7 0x152428c859e80bf)) (q (w 0x18e002888880c3 0x712032c24103f9 0x87c032406b8de6 0x19616c859f0b3a) (w 0xbe4184856b08f9 0x1d62a482d280e3 0x13663c804d074d 0xe5203cc2df0011))))))) (q (q (q (q (q (q (w 0x82018c031081a 0x1f62ce86110bde 0x2616c82130011 0x1fe5a584970311) (w 0x68c268821f0545 0x300c55588b0810b 0x1e1445a408b922a 0x20d4208408f8532)) (q (w 0x360068ba48127 0xc6c26f81b705f9 0x12e40cf82d1176e 0x54a04bc50d056e) (w 0xd0204cc5b10bde 0x5b45d8409b809e 0x10c11d81bc8147 0x92054c4e1085e))) (q (q (w 0x2403240258606 0x19612b83068013 0xd2019c61f0065 0x1dc1e940358306) (w 0x77401c8050815b 0x66c1a1808c8073 0x21c427c8910815f 0x400281730167)) (q (w 0x400280b2816b 0x10e417b8054816f 0x20c01481b91386 0x4274805100d2) (w 0x2ae2014c2b1009e 0x23ea02ac001000a 0x1d540fe81df036e 0x1540cf8be9004a)))) (q (q (q (w 0x13a40028029051a 0x96158804f0002 0x94037808300a9 0x1406a4025809e) (w 0x23ea012c025016a 0x940594029800a 0x16a012c001000a 0x16a02ac47b17de)) (q (w 0x7c40f5405b9242 0x225c034c0bf0196 0x1dd449184631102 0x20e0cd8b6a80df) (w 0x20c48280691331 0x114402a805b00de 0x2e042318399015a 0x13a451d80e501ba))) (q (q (w 0x1dd449183ad0002 0x14012808b0b92 0x15605b809d0b86 0x13940b480a700a1) (w 0x1444482b7033e 0x2dc03b800109d2 0x200a02dc0290972 0x1402d80698192)) (q (w 0x140008ab900aa 0x67c272803880ab 0x23ec0348889056e 0x402a816b1572) (w 0x22201cc0b7000a 0x30c05d808504fe 0x13441c8889f0ab2 0xeb4274819f0172))))) (q (q (q (q (w 0x1dd449187810d76 0x2ae447d84b90fc2 0x172406a8001000a 0xe42e180050116) (w 0x2462012c025016e 0x31e445a889f0066 0x17245c087750732 0xe600084e9000a)) (q (w 0x200c48c83cb05f9 0xac401c8c73009e 0x1406082a30542 0x5a40128b63006a) (w 0x2e400084e90972 0x14d402f4039833e 0x12e45b1819f17d2 0x20cc24a818880ab))) (q (q (w 0x1f8202dca1d0032 0xd401c82a1056e 0x67c05c8b6302d2 0x9400084e9000a) (w 0x31cc60840358972 0x9400283710642 0x17e00287e10073 0x1f8c00c88331689)) (q (w 0x125400c406f809e 0x16c11285c880ef 0x1dc44588b71142 0x19c02883a10036) (w 0x1bc1b8832100da 0x12e4002809100be 0x15fc0e084ff0e96 0xc01a84bb004a)))) (q (q (q (w 0x427483ad009e 0x1401c89188007 0x1ea01cc0050fc2 0xc01c8aed03a2) (w 0x4012844f09d2 0xd406280628007 0x24c04840038006 0x1fc25540358a92)) (q (w 0x3242358c330073 0x2224012844f01aa 0x4b41c88005103e 0xe2028c0051112) (w 0x3242358c33006a 0x207c444844f01aa 0x227c444812d00a2 0xd60018025000a))) (q (q (w 0x200c17280f70235 0x2a9436c814d06b2 0x172419382570f02 0xacc3dd8c73116a) (w 0x58c06780e700e6 0xdc4639403988d6 0xe440f8a3300a3 0x9400280670e56)) (q (w 0x157413d8a848073 0x1e5401f860f0f76 0x168c32186390cb2 0x106419b88b508c6) (w 0x940028bc70922 0x126c1d080a880b7 0x1d202fc44f0ad2 0x304401406d8722)))))) (q (q (q (q (q (w 0x1f84257815d00df 0x113c002881f092e 0x207c02f8189004a 0x227c01c87e100b6) (w 0x5a4001800510e2 0x1b400084e90972 0x31e201ac025006a 0x6c00b801106f2)) (q (w 0xfc3f14011921a 0x2a1415f8b0d00ce 0x1aec3318a27116e 0x121c41084630e46) (w 0x17c43988a10356 0xe8441980590152 0x427480a50022 0x12e4012844f0afe))) (q (q (w 0x1b401a804f0006 0x17b40134003804a 0x9400189190037 0x18ca001c005006a) (w 0xc0144027892e 0x22d44a281608007 0x1409a403581aa 0x9460883208073)) (q (w 0x21c201fc0050fc2 0xfc02cc8f109e6 0xfe0018001000a 0x22da02dc9c50c9d) (w 0x16c2b3805f943a 0x13a402c8371039a 0xfc3f08051089e 0xc0128001000a)))) (q (q (q (w 0xd4410a403f8052 0x9e0fb802702de 0x1413b8aed1231 0x94227800109d2) (w 0x47440140518052 0x303400482df0182 0x27cc010840f0132 0x159c576864f0b2a)) (q (w 0x13c02c805100be 0x113c00084e9000a 0xfc0148003004a 0xda419f84a08043) (w 0xfb40b7807102be 0x1bc028c59f0aa2 0x113c27488550bfa 0xa463982770056))) (q (q (w 0x40018059007e 0x16e0028021004a 0x6242ad802700dd 0x944015856b00b6) (w 0x31cc02c82770b3e 0x13a400280210bfa 0xc012844f0002 0xe2010c03f0052)) (q (w 0x227a013c03f01ae 0x3610a831d001a 0x342ad80511005 0x167c2fe8003000a) (w 0xac227800109d2 0x2f8c013833b0052 0x1dd4491802504ee 0x1442a80210b92))))) (q (q (q (q (w 0xc002800100b2 0x22d4019889e8007 0xa400084e9000a 0xc01085c90eea) (w 0x27dc11884de8007 0x2ee2006c5c10b62 0x159c576800d1816 0x94227800109d2)) (q (w 0x842e487751246 0x1448c8029009e 0xc02b400d8006 0xc2b389f28007) (w 0x942278029001a 0x1c0a001c00109d2 0x112c0bb801109e2 0x159c00d89f30886))) (q (q (w 0x360fa85fd09d2 0xe54005802d1681 0x2340cd859f0896 0x213c01e826f0a96) (w 0x3627481f3001a 0x1264014804d1581 0x460008003000a 0x185c011830d13ed)) (q (w 0x13c2b380191772 0x6e221842e8033 0x16742a481d113a5 0x1c00b40218b2a) (w 0x16ac00d80210896 0x12c02182df0c22 0x6fc0fe89f70016 0x6e30b892f0472)))) (q (q (q (w 0x1f82010c6ab011d 0x8e062811f02d6 0x1c16f83190202 0x1844029819f1102) (w 0x5c1ca80870bda 0x14221844b08a6 0x6401e884f09d2 0x185c108809b125e)) (q (w 0xc006804f0022 0x4e00580130002 0x12bc238816b0041 0xa040038017157a) (w 0x134c0c3819f1102 0x152403c85ab072a 0x4c2ca859d00fa 0x13a42e180050016))) (q (q (w 0x6444b803d109e 0x185c04d831d125e 0xc006804f0022 0x9e404f40138002) (w 0x110c217859d047e 0xa040028020802f 0x68444083f1002a 0xf44278187033e)) (q (w 0x4001825b112e 0x10403c8006802b 0x16ac00a84d3072a 0x5c12d85ed0c22) (w 0x6c00983a90fea 0x24bc18e809b0422 0x213c02784e90c2e 0x340088019007a))))))))) (q (q (q (q (q (q (w 0x472009c0010006 0x1c2db84d30062 0x220200ac2d905be 0x13a400a80f10546) (w 0x642b6825b007a 0x7f416e82d90022 0x13c00680130ade 0x47200ac0010006)) (q (w 0x220407880a3010e 0xb6400a819f0342 0x7f401e884f05be 0x64009804f0ade) (w 0x4001800d0022 0x1c07f80f0802b 0xf4427819f1102 0x15b412d856f03fa))) (q (q (w 0x2aa42d680190026 0x13c008800d002a 0x2d02003c0010006 0xe54016858f0016) (w 0x16ac003805309a2 0x13c27480151552 0x4400c803d109e 0x15bc0018001001a)) (q (w 0x5ac08540078026 0x12bc254847102ae 0x18413b804f0b86 0x213c003803d0896) (w 0x400680110032 0x13dc48840078006 0x14003800d91c6 0xc12003c0030002)))) (q (q (q (w 0x4625c80b9033e 0x3600080050019 0x4e47184fd10e1 0xc0028ac10001) (w 0xb42c781e6802b 0x67c008809709a2 0xadc02a84b90172 0xc407c80d28023)) (q (w 0xb9411180230236 0x22d44f480490362 0x58c3c086bb0976 0x3244018a33103e) (w 0x2fc065862d0d06 0x248c44f81a709fa 0x238c48c85c90eea 0x215400980111112))) (q (q (w 0xc003800d002a 0x14468800109d2 0x5c15e80ea802f 0x4444480c91006) (w 0x28cc40f8855001a 0x4c44f80071232 0x1400084e9002a 0xcc01a40118006)) (q (w 0x28cc3ba881f0022 0x1c48c88550b92 0x540018013113e 0x46002800109d2) (w 0x19c4004844b015d 0x1f840ad82bd06d6 0x4b440f8945018a 0x31cc02a82771112))))) (q (q (q (q (w 0x4c44f8011143a 0x1400a88551232 0x1c006800109d2 0x600288fb0006) (w 0x1762001c2b50161 0x2222003c0630576 0xabc438400981e6 0xae416180d4801b)) (q (w 0x6ca006c871001a 0x2f14003401180ba 0xc9400887e108da 0x342de849d103e) (w 0x16fc0034013890e 0x40c488401591f6 0x562368014802f 0x4c48c84870702))) (q (q (w 0x964310801e8033 0x3447d81031222 0xd6200dc281064e 0x1b5412289110c42) (w 0x4c417282fd0156 0x113404088070252 0x52c0c487bb1006 0x125c24d8141029e)) (q (w 0x1b4432c881f01b6 0x2402e86430022 0x246419380190fc2 0x3442a84870026) (w 0x1eec31080648013 0x46225844d1222 0x23c44fd80c104c5 0x292a009c8d1120e)))) (q (q (q (w 0x31e451689110356 0x11941cc839b0026 0x258c47d805d08c6 0x1a4432c89230cb6) (w 0x28b447840198cbe 0x11941a78399005e 0x122424685a507d2 0x248c3218acb0552)) (q (w 0x6ac0d78743124e 0x36c494865b0cb2 0x23ec02e88d1120e 0x241938011148a) (w 0x463f0800d07ea 0x53c257844d0f75 0x6406d401f8282 0x1740088919003e))) (q (q (w 0xfd4004800d0fc2 0x52008c293002a 0x1ac1f740158526 0xd3c1f484350a7a) (w 0x296406180bb073a 0x241c49d86190912 0xc9c02e83ad11a2 0x188412c84fb001e)) (q (w 0x2c050400f91e2 0x186c1bf839514b2 0x3c25c85030017 0x44081891109f6) (w 0x1741d681c100c6 0x31400688fb0b7e 0x6608288fa801f 0x2bbc2a1401f91e2)))))) (q (q (q (q (q (w 0x1a440c88773042e 0x269c3a1878316d2 0x234448386b50d6e 0xe0c0c684f50502) (w 0x740e1801a8043 0x2df431a87530042 0xf94065801f017e 0x1f8400a88890502)) (q (w 0x344688907001e 0x2540dd8136801f 0x1eec4f58047145a 0x11940a0814f0732) (w 0xd4c330863901b6 0x5628184b90b7e 0x36c14e81410089 0x1c8c31086631222))) (q (q (w 0x10a42328289074e 0x28b426f83990aba 0xaa415685a30356 0x140c00a86b90f2a) (w 0xc9c2fe83530972 0x56113881f0b7e 0x62c347874317a1 0x1694142803b1836)) (q (w 0x6e27a82a9055a 0xfbc23183f90025 0x258c50c863913f6 0x6c35a86b70d72) (w 0x296406180bb0736 0x54478861909ea 0x11b43f0805d11f6 0x23444838327001e)))) (q (q (q (w 0x241d6800d0382 0xe6c4138012801f 0x17452c83ef08c6 0x258c1c184f50976) (w 0x18e435b8a190d6a 0x5ac3c240138d72 0x11b400384ad0f06 0x2435a80130fc2)) (q (w 0x13d400789190b7a 0x207a009c383001a 0x11b400388c31736 0x3c48c85bd0012) (w 0x15d44fb40158026 0x72430a861703fe 0x6c1ce8635063a 0x296406180bb11f6))) (q (q (w 0x4c00a87e100ba 0x234448384f50706 0x16f4004800d10aa 0x2a004c00f1232) (w 0xb14488801109f6 0x12e42818b6f009a 0x35c02e88fb061e 0xeb41a9800d0382)) (q (w 0x23c400789190b7a 0x11b400c400b8012 0x24478800b0fc2 0x1c56b80688013) (w 0x2e236849d0b7a 0x32c47d8217002d 0x106c4788c17017e 0x1adc47189a70d22))))) (q (q (q (w 0xa0446180090d6a 0x26fc160889f116a 0x1c00688d1120e 0x207a003c46d0b7a) (w 0x23ea003c0070016 0x22d2005c46d05c2 0x36160889f001e 0x238a007cc1511f5)) (q (w 0x1c48c800b001a 0x23ea003c46d001e 0x24471400b806e 0x19bc15240098016) (w 0x5bc001836d158e 0xad4060880315d2 0x2445a80c500c6 0xe44f80070fc2))) (q (w 0x1400180011229 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h10 h11 h28 h42 h43 h44 h51 h58 h59 h62 h91 h110 h112 h122 h128
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3958,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1077 21),(R u37 Z1913 37),Z3225⟩,⟨⟨Z288,(R Z4043 u51 51),Z288,Z288⟩,(R u57 Z1239 57),(R u42 Z2336 42),Z3496⟩,⟨⟨(R Z665 u69 69),Z4155,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1536,Z2674,Z3668⟩,⟨(R u85 (R u65 Z868 65) 85),(R u42 Z1723 42),Z2880,Z3864⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3980,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1112 85),(R u101 Z1985 101),Z3273⟩,⟨⟨Z358,(R Z4064 u91 91),Z358,Z358⟩,(R (R Z1338 u74 74) u122 122),(R Z2434 u107 107),Z3531⟩,⟨Z724,Z1557,Z2690,Z3722⟩,⟨Z925,Z1797,(R u57 Z2923 57),Z3898⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4003 u51 51),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1170 85),Z2043,Z3339⟩,⟨⟨(R u42 (R u10 Z472 10) 42),(R Z4089 u51 51),(R u42 (R u10 Z472 10) 42),(R u42 (R u10 Z472 10) 42)⟩,Z1439,(R Z2562 u58 58),Z3601⟩,⟨Z777,Z1583,Z2769,Z3775⟩,⟨Z989,(R Z1844 u44 44),(R u121 Z3036 121),Z3919⟩⟩,⟨⟨⟨Z163,Z4020,Z163,Z163⟩,Z1213,(R (R u43 (R (R Z2192 u11 11) u41 41) 43) u44 44),Z3437⟩,⟨⟨Z601,Z4111,Z601,Z601⟩,(R u85 Z1490 85),Z2643,Z3641⟩,⟨Z809,(R Z1632 u28 28),Z2815,Z3826⟩,⟨Z1038,(R u37 Z1879 37),(R u57 Z3118 57),(R Z3938 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3963,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1083 21),(R u101 Z1935 101),(R Z3233 u59 59)⟩,⟨⟨(R Z298 u69 69),(R Z4048 u62 62),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1256,(R u43 Z2394 43),Z3505⟩,⟨⟨(R Z670 u69 69),(R Z4159 u62 62),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1540,Z2678,Z3690⟩,⟨Z894,(R u42 Z1729 42),Z2885,Z3872⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3984,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1133 21),(R u101 Z1996 101),Z3317⟩,⟨⟨Z400,Z4071,Z400,Z400⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),(R (R u112 (R Z2482 u110 110) 112) u128 128),Z3563⟩,⟨Z754,Z1562,Z2695,Z3749⟩,⟨Z932,(R Z1815 u107 107),(R u121 Z2935 121),(R Z3902 u91 91)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4008,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1188,Z2049,Z3372⟩,⟨⟨(R u42 (R u10 Z478 10) 42),Z4095,(R u42 (R u10 Z478 10) 42),(R u42 (R u10 Z478 10) 42)⟩,(R Z1443 u91 91),(R Z2567 u58 58),Z3608⟩,⟨Z785,Z1595,Z2791,Z3783⟩,⟨(R Z1011 u28 28),Z1862,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59),Z3923⟩⟩,⟨⟨⟨Z177,(R Z4027 u51 51),Z177,Z177⟩,Z1217,(R u112 Z2266 112),Z3463⟩,⟨⟨(R Z615 u74 74),Z4142,(R Z615 u74 74),(R Z615 u74 74)⟩,Z1503,Z2647,Z3647⟩,⟨Z815,(R Z1656 u128 128),Z2838,Z3830⟩,⟨(R u21 Z1044 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z3137 121),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3967,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1103 85),(R Z1957 u110 110),(R Z3258 u128 128)⟩,⟨⟨(R Z322 u5 5),(R Z4052 u91 91),(R Z322 u5 5),(R Z322 u5 5)⟩,(R Z1282 u91 91),(R u43 Z2401 43),Z3512⟩,⟨⟨(R u10 Z683 10),(R Z4163 u62 62),(R u10 Z683 10),(R u10 Z683 10)⟩,Z1544,Z2682,Z3708⟩,⟨Z901,Z1750,Z2897,Z3882⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3988,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1156 85),Z2011,Z3322⟩,⟨⟨Z406,Z4075,Z406,Z406⟩,Z1431,(R (R u112 Z2486 112) u128 128),Z3570⟩,⟨Z765,Z1569,(R u37 (R u21 Z2719 21) 37),Z3754⟩,⟨(R Z959 u51 51),Z1822,(R u121 Z2939 121),Z3910⟩⟩,⟨⟨⟨Z149,Z4012,Z149,Z149⟩,Z1194,(R u112 Z2055 112),Z3412⟩,⟨⟨Z543,(R Z4099 u62 62),Z543,Z543⟩,(R u21 Z1452 21),(R Z2589 u122 122),Z3614⟩,⟨(R Z799 u48 48),(R Z1605 u91 91),Z2795,Z3816⟩,⟨Z1016,Z1868,Z3088,Z3927⟩⟩,⟨⟨⟨Z184,(R Z4032 u62 62),Z184,Z184⟩,Z1222,(R (R Z2273 u106 106) u107 107),Z3470⟩,⟨⟨Z621,(R Z4146 u62 62),Z621,Z621⟩,(R Z1523 u62 62),Z2661,Z3653⟩,⟨(R u112 Z821 112),(R u37 (R u1 Z1666 1) 37),Z2842,Z3835⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),Z3193,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3975,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1108 85),(R u37 Z1972 37),(R Z3262 u128 128)⟩,⟨⟨Z343,(R Z4059 u91 91),Z343,Z343⟩,(R (R Z1310 u28 28) u58 58),(R u112 Z2416 112),Z3521⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R Z4167 u62 62),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,Z1548,Z2686,Z3716⟩,⟨Z920,Z1765,Z2908,Z3892⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3993,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1166 85),Z2030,Z3328⟩,⟨⟨(R Z455 u74 74),Z4079,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1435,(R u121 Z2516 121),Z3578⟩,⟨Z773,Z1574,(R u101 (R u85 Z2746 85) 101),Z3767⟩,⟨Z972,(R Z1840 u44 44),(R u121 Z2943 121),Z3915⟩⟩,⟨⟨⟨Z159,Z4016,Z159,Z159⟩,Z1200,(R (R Z2112 u106 106) u107 107),Z3432⟩,⟨⟨(R u10 Z576 10),Z4106,(R u10 Z576 10),(R u10 Z576 10)⟩,(R u85 Z1475 85),Z2630,Z3619⟩,⟨Z805,(R Z1628 u28 28),Z2803,Z3822⟩,⟨Z1029,(R u37 Z1874 37),(R (R Z3101 u122 122) u128 128),Z3934⟩⟩,⟨⟨⟨Z190,Z4036,Z190,Z190⟩,Z1227,(R u37 Z2290 37),Z3489⟩,⟨⟨Z647,(R Z4151 u51 51),Z647,Z647⟩,Z1529,Z2665,Z3660⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1698 65) 101),Z2855,Z3860⟩,⟨(R u85 Z1064 85),(R u37 Z1907 37),(R (R Z3209 u110 110) u122 122),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3959 u62 62),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1078 21),(R u37 Z1914 37),Z3227⟩,⟨⟨Z290,Z4044,Z290,Z290⟩,(R u57 Z1242 57),(R u42 Z2347 42),Z3500⟩,⟨⟨(R Z666 u69 69),Z4156,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1537,Z2675,Z3670⟩,⟨(R u85 (R u65 Z873 65) 85),(R u42 Z1726 42),Z2881,Z3866⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3981,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z1129,(R u101 Z1986 101),Z3282⟩,⟨⟨Z375,Z4065,Z375,Z375⟩,(R (R Z1339 u74 74) u122 122),(R u112 Z2466 112),Z3540⟩,⟨Z734,Z1558,Z2691,Z3724⟩,⟨Z927,Z1801,(R u57 Z2925 57),Z3899⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4004 u51 51),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1171 85),(R u112 Z2045 112),Z3341⟩,⟨⟨(R u42 (R u10 Z474 10) 42),(R Z4090 u51 51),(R u42 (R u10 Z474 10) 42),(R u42 (R u10 Z474 10) 42)⟩,Z1440,(R Z2563 u58 58),Z3602⟩,⟨Z780,Z1587,(R Z2777 u62 62),Z3776⟩,⟨Z992,Z1845,Z3052,Z3920⟩⟩,⟨⟨⟨Z174,Z4021,Z174,Z174⟩,Z1214,(R (R (R u43 (R (R Z2193 u11 11) u41 41) 43) u44 44) u59 59),Z3439⟩,⟨⟨(R Z612 u74 74),(R Z4112 u62 62),(R Z612 u74 74),(R Z612 u74 74)⟩,(R u85 Z1493 85),Z2644,Z3642⟩,⟨(R u112 Z810 112),Z1653,(R Z2829 u51 51),Z3827⟩,⟨Z1039,(R u37 Z1880 37),(R u57 Z3124 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3964,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1084 21),(R u101 Z1937 101),(R Z3234 u59 59)⟩,⟨⟨Z300,Z4049,Z300,Z300⟩,(R u121 Z1268 121),(R u43 Z2395 43),Z3506⟩,⟨⟨Z671,Z4160,Z671,Z671⟩,Z1541,Z2679,Z3692⟩,⟨Z896,(R u42 Z1730 42),Z2886,Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3985 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1140 21),(R u101 Z1998 101),Z3318⟩,⟨⟨Z403,(R Z4072 u51 51),Z403,Z403⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),(R u112 (R Z2483 u110 110) 112),Z3564⟩,⟨Z761,Z1563,Z2696,Z3750⟩,⟨Z936,(R Z1817 u107 107),(R u121 Z2936 121),Z3903⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4009,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1189,(R u112 Z2051 112),Z3384⟩,⟨⟨(R u42 (R u10 Z479 10) 42),Z4096,(R u42 (R u10 Z479 10) 42),(R u42 (R u10 Z479 10) 42)⟩,(R Z1444 u91 91),Z2568,Z3610⟩,⟨Z789,Z1599,Z2792,Z3800⟩,⟨(R Z1013 u28 28),Z1865,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R Z3924 u91 91)⟩⟩,⟨⟨⟨Z181,Z4028,Z181,Z181⟩,Z1218,(R u112 Z2267 112),Z3465⟩,⟨⟨Z616,Z4143,Z616,Z616⟩,Z1511,Z2658,Z3649⟩,⟨(R u112 Z816 112),(R Z1657 u128 128),Z2839,Z3831⟩,⟨(R u21 Z1048 21),(R u101 Z1889 101),(R u121 Z3138 121),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3969,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1104 85),(R u37 Z1960 37),(R Z3259 u128 128)⟩,⟨⟨(R Z326 u5 5),(R Z4053 u91 91),(R Z326 u5 5),(R Z326 u5 5)⟩,Z1288,(R Z2406 u48 48),Z3515⟩,⟨⟨(R u10 Z684 10),Z4164,(R u10 Z684 10),(R u10 Z684 10)⟩,Z1545,Z2683,Z3712⟩,⟨Z904,Z1754,Z2898,Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3989,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),Z2017,Z3323⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z4076,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,Z1432,(R (R u112 (R Z2487 u110 110) 112) u128 128),Z3572⟩,⟨Z766,Z1570,(R u37 (R u21 Z2720 21) 37),Z3756⟩,⟨(R Z962 u51 51),Z1825,(R u121 Z2940 121),(R Z3911 u51 51)⟩⟩,⟨⟨⟨Z150,(R Z4013 u62 62),Z150,Z150⟩,Z1195,(R u112 Z2057 112),Z3413⟩,⟨⟨(R (R Z562 u91 91) u107 107),(R Z4100 u62 62),(R (R Z562 u91 91) u107 107),(R (R Z562 u91 91) u107 107)⟩,(R u21 Z1456 21),(R Z2591 u122 122),Z3615⟩,⟨(R Z800 u48 48),Z1606,Z2796,Z3817⟩,⟨Z1017,Z1869,Z3098,Z3928⟩⟩,⟨⟨⟨Z185,Z4033,Z185,Z185⟩,Z1223,Z2276,Z3473⟩,⟨⟨Z622,Z4147,Z622,Z622⟩,(R Z1524 u62 62),Z2662,Z3654⟩,⟨(R u112 Z822 112),(R u37 (R u1 Z1672 1) 37),Z2849,Z3854⟩,⟨(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3205 u110 110) u122 122) u128 128),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3977,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1109 85),(R u37 Z1973 37),Z3263⟩,⟨⟨Z344,(R Z4061 u91 91),Z344,Z344⟩,Z1325,(R u112 Z2417 112),Z3522⟩,⟨(R (R Z720 u74 74) u110 110),Z1550,Z2687,Z3718⟩,⟨Z922,(R u43 Z1770 43),(R Z2909 u128 128),Z3895⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3994,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1167 85),(R Z2033 u48 48),Z3331⟩,⟨⟨(R u42 (R u10 Z463 10) 42),Z4080,(R u42 (R u10 Z463 10) 42),(R u42 (R u10 Z463 10) 42)⟩,Z1436,Z2541,Z3579⟩,⟨Z774,Z1577,Z2753,Z3769⟩,⟨Z981,Z1841,(R (R u121 Z2945 121) u122 122),(R Z3916 u62 62)⟩⟩,⟨⟨⟨Z160,Z4017,Z160,Z160⟩,Z1201,(R u42 (R u10 Z2135 10) 42),Z3433⟩,⟨⟨(R (R (R Z590 u11 11) u28 28) u44 44),(R Z4107 u51 51),(R (R (R Z590 u11 11) u28 28) u44 44),(R (R (R Z590 u11 11) u28 28) u44 44)⟩,(R u85 Z1481 85),Z2639,Z3620⟩,⟨Z806,(R Z1629 u28 28),Z2804,Z3823⟩,⟨Z1031,(R u37 Z1875 37),(R (R Z3104 u122 122) u128 128),Z3935⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4037,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1228,(R u101 Z2317 101),Z3491⟩,⟨⟨Z648,(R (R Z4152 u51 51) u62 62),Z648,Z648⟩,Z1530,Z2666,Z3661⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1703 65) 101),Z2856,Z3861⟩,⟨(R u85 Z1066 85),(R u37 Z1910 37),(R (R (R Z3210 u110 110) u122 122) u128 128),(R Z3954 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3960,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1080 21),(R u101 Z1932 101),Z3231⟩,⟨⟨Z291,Z4046,Z291,Z291⟩,(R u57 Z1248 57),(R (R Z2353 u48 48) u62 62),Z3501⟩,⟨⟨(R Z668 u69 69),Z4157,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1538,Z2676,Z3680⟩,⟨(R u85 (R u65 Z875 65) 85),(R u42 Z1727 42),Z2882,Z3868⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3982,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u21 Z1130 21),(R u101 Z1987 101),(R (R Z3285 u48 48) u62 62)⟩,⟨⟨Z376,Z4066,Z376,Z376⟩,(R (R Z1340 u74 74) u122 122),(R u112 Z2470 112),Z3545⟩,⟨(R Z747 u11 11),Z1559,Z2692,Z3742⟩,⟨Z929,Z1810,(R u57 Z2927 57),Z3900⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4006,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,(R u112 Z2046 112),Z3351⟩,⟨⟨(R u42 (R u10 Z475 10) 42),Z4091,(R u42 (R u10 Z475 10) 42),(R u42 (R u10 Z475 10) 42)⟩,(R Z1441 u91 91),(R Z2565 u58 58),Z3604⟩,⟨Z782,Z1588,(R Z2778 u62 62),Z3780⟩,⟨Z995,Z1860,(R (R (R Z3073 u44 44) u58 58) u59 59),Z3921⟩⟩,⟨⟨⟨Z175,Z4022,Z175,Z175⟩,Z1215,(R (R (R u43 (R (R Z2194 u11 11) u41 41) 43) u44 44) u59 59),Z3446⟩,⟨⟨(R Z613 u74 74),Z4113,(R Z613 u74 74),(R Z613 u74 74)⟩,Z1500,Z2645,Z3644⟩,⟨(R u112 Z812 112),(R Z1654 u128 128),(R Z2832 u51 51),Z3828⟩,⟨Z1040,(R u37 Z1882 37),(R Z3129 u62 62),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3965 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1085 21),(R u101 Z1938 101),(R Z3236 u59 59)⟩,⟨⟨Z305,(R Z4050 u91 91),Z305,Z305⟩,(R u121 Z1271 121),(R u43 Z2399 43),Z3508⟩,⟨⟨(R u10 Z677 10),Z4161,(R u10 Z677 10),(R u10 Z677 10)⟩,Z1542,Z2680,Z3696⟩,⟨Z898,(R u42 Z1732 42),Z2888,Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3986 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1142 21),(R u101 Z2000 101),Z3319⟩,⟨⟨Z404,Z4073,Z404,Z404⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),(R (R u112 (R Z2484 u110 110) 112) u128 128),Z3568⟩,⟨Z763,Z1565,(R u37 (R u21 Z2710 21) 37),Z3752⟩,⟨Z941,Z1818,(R u121 Z2937 121),Z3904⟩⟩,⟨⟨⟨Z141,Z4010,Z141,Z141⟩,Z1191,(R u112 Z2052 112),Z3385⟩,⟨⟨(R u10 Z480 10),Z4097,(R u10 Z480 10),(R u10 Z480 10)⟩,(R Z1445 u91 91),Z2580,Z3612⟩,⟨Z791,(R Z1600 u91 91),Z2793,Z3810⟩,⟨(R Z1014 u28 28),Z1866,(R (R (R Z3078 u28 28) u44 44) u58 58),Z3925⟩⟩,⟨⟨⟨Z182,Z4030,Z182,Z182⟩,Z1219,(R u112 Z2268 112),Z3467⟩,⟨⟨(R Z617 u74 74),Z4144,(R Z617 u74 74),(R Z617 u74 74)⟩,Z1512,Z2659,Z3651⟩,⟨(R u112 Z818 112),(R Z1658 u128 128),Z2840,Z3832⟩,⟨(R u21 Z1052 21),(R u101 Z1891 101),(R u121 Z3143 121),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3973,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1106 85),(R u37 Z1969 37),(R Z3260 u128 128)⟩,⟨⟨Z331,(R Z4057 u91 91),Z331,Z331⟩,(R u10 Z1294 10),(R u112 Z2411 112),Z3517⟩,⟨⟨Z687,(R Z4165 u62 62),Z687,Z687⟩,Z1546,Z2684,Z3713⟩,⟨Z906,(R Z1760 u106 106),(R Z2906 u128 128),Z3885⟩⟩,⟨⟨⟨Z88,Z3991,Z88,Z88⟩,(R u85 Z1158 85),Z2023,Z3325⟩,⟨⟨(R u65 Z443 65),(R Z4077 u62 62),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1433,Z2488,Z3574⟩,⟨Z767,Z1571,(R u101 (R u85 Z2736 85) 101),Z3757⟩,⟨Z968,Z1831,(R u121 Z2941 121),Z3913⟩⟩,⟨⟨⟨Z151,(R Z4014 u62 62),Z151,Z151⟩,Z1197,Z2060,Z3415⟩,⟨⟨(R (R Z564 u91 91) u107 107),Z4101,(R (R Z564 u91 91) u107 107),(R (R Z564 u91 91) u107 107)⟩,(R u21 Z1462 21),(R Z2592 u122 122),Z3616⟩,⟨(R Z801 u48 48),Z1614,Z2797,Z3820⟩,⟨Z1020,Z1870,(R (R Z3099 u122 122) u128 128),Z3932⟩⟩,⟨⟨⟨Z186,(R Z4034 u91 91),Z186,Z186⟩,Z1225,(R u37 Z2278 37),Z3475⟩,⟨⟨(R Z640 u5 5),(R Z4148 u51 51),(R Z640 u5 5),(R Z640 u5 5)⟩,(R Z1525 u62 62),Z2663,Z3656⟩,⟨Z830,(R u37 (R u1 Z1678 1) 37),Z2850,Z3858⟩,⟨(R u85 Z1061 85),Z1905,(R (R Z3206 u122 122) u128 128),Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3978,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1110 85),(R u37 Z1974 37),Z3269⟩,⟨⟨Z346,(R Z4062 u91 91),Z346,Z346⟩,(R Z1336 u122 122),(R u112 Z2418 112),Z3524⟩,⟨(R (R Z722 u74 74) u110 110),Z1553,Z2688,Z3719⟩,⟨Z923,(R u43 Z1774 43),(R Z2910 u128 128),Z3896⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4001,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1168 85),(R Z2035 u48 48),Z3333⟩,⟨⟨(R u42 (R u10 Z466 10) 42),Z4087,(R u42 (R u10 Z466 10) 42),(R u42 (R u10 Z466 10) 42)⟩,Z1437,Z2547,Z3589⟩,⟨Z775,Z1579,Z2765,Z3773⟩,⟨(R Z983 u91 91),(R Z1842 u44 44),(R u121 Z3026 121),Z3917⟩⟩,⟨⟨⟨Z161,(R Z4018 u91 91),Z161,Z161⟩,Z1202,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3434⟩,⟨⟨Z599,Z4108,Z599,Z599⟩,(R u85 Z1484 85),Z2641,Z3632⟩,⟨(R u112 Z807 112),Z1630,Z2806,Z3824⟩,⟨Z1036,(R u37 Z1876 37),Z3105,Z3936⟩⟩,⟨⟨⟨Z284,Z4038,Z284,Z284⟩,Z1232,(R u101 Z2322 101),Z3493⟩,⟨⟨Z651,(R Z4153 u51 51),Z651,Z651⟩,Z1532,Z2667,Z3663⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1704 65) 101),Z2858,Z3862⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1911 37),Z3211,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3961,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1082 21),(R u101 Z1934 101),(R Z3232 u59 59)⟩,⟨⟨(R Z296 u69 69),Z4047,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1251 57),Z2382,Z3503⟩,⟨⟨(R Z669 u69 69),(R Z4158 u62 62),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1539,Z2677,Z3689⟩,⟨Z883,Z1728,Z2884,Z3871⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3983,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1131 21),(R u101 Z1995 101),(R (R Z3288 u48 48) u62 62)⟩,⟨⟨Z377,Z4067,Z377,Z377⟩,(R (R Z1363 u28 28) u59 59),(R u112 Z2479 112),Z3559⟩,⟨(R Z749 u11 11),Z1560,Z2693,Z3746⟩,⟨Z930,(R Z1813 u107 107),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3901⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4007,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1187,(R u112 Z2048 112),Z3352⟩,⟨⟨(R u42 (R u10 Z477 10) 42),Z4092,(R u42 (R u10 Z477 10) 42),(R u42 (R u10 Z477 10) 42)⟩,(R Z1442 u91 91),(R Z2566 u58 58),Z3606⟩,⟨Z783,Z1589,Z2790,Z3782⟩,⟨(R Z1010 u28 28),Z1861,(R (R (R Z3074 u28 28) u58 58) u59 59),Z3922⟩⟩,⟨⟨⟨Z176,Z4026,Z176,Z176⟩,Z1216,(R (R u43 (R (R Z2196 u11 11) u41 41) 43) u59 59),Z3460⟩,⟨⟨(R Z614 u74 74),(R Z4141 u51 51),(R Z614 u74 74),(R Z614 u74 74)⟩,Z1501,Z2646,Z3645⟩,⟨(R u112 Z813 112),(R Z1655 u128 128),Z2837,Z3829⟩,⟨Z1041,(R u37 Z1885 37),(R u121 Z3132 121),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3966,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1102,(R u101 Z1941 101),(R Z3237 u59 59)⟩,⟨⟨Z309,(R Z4051 u91 91),Z309,Z309⟩,(R u121 Z1280 121),(R u43 Z2400 43),Z3509⟩,⟨⟨(R u10 Z678 10),Z4162,(R u10 Z678 10),(R u10 Z678 10)⟩,Z1543,Z2681,Z3707⟩,⟨Z899,Z1735,Z2889,Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3987,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1154,Z2009,Z3321⟩,⟨⟨Z405,Z4074,Z405,Z405⟩,(R (R Z1367 u11 11) u59 59),(R (R u112 (R Z2485 u110 110) 112) u128 128),Z3569⟩,⟨Z764,Z1566,(R u37 (R u21 Z2716 21) 37),Z3753⟩,⟨Z944,Z1819,(R u121 Z2938 121),Z3905⟩⟩,⟨⟨⟨Z147,Z4011,Z147,Z147⟩,Z1193,(R u112 Z2054 112),Z3399⟩,⟨⟨Z539,Z4098,Z539,Z539⟩,(R u21 Z1449 21),(R Z2588 u122 122),Z3613⟩,⟨Z794,(R Z1601 u91 91),Z2794,Z3813⟩,⟨(R Z1015 u28 28),Z1867,Z3087,Z3926⟩⟩,⟨⟨⟨Z183,Z4031,Z183,Z183⟩,Z1221,Z2269,Z3469⟩,⟨⟨Z618,Z4145,Z618,Z618⟩,Z1514,Z2660,Z3652⟩,⟨(R u112 Z819 112),Z1659,Z2841,Z3833⟩,⟨(R u21 Z1057 21),(R u101 Z1895 101),(R u121 Z3144 121),(R Z3945 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3974 u51 51),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1107 85),(R u37 Z1971 37),(R Z3261 u128 128)⟩,⟨⟨Z334,(R (R Z4058 u51 51) u91 91),Z334,Z334⟩,(R u10 Z1305 10),(R u112 Z2412 112),Z3519⟩,⟨⟨(R u10 Z690 10),Z4166,(R u10 Z690 10),(R u10 Z690 10)⟩,Z1547,Z2685,Z3715⟩,⟨Z908,(R Z1763 u106 106),(R Z2907 u128 128),Z3886⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3992,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1159 85),Z2024,Z3327⟩,⟨⟨(R u65 Z449 65),Z4078,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1434,(R Z2511 u51 51),Z3577⟩,⟨Z772,Z1572,(R u101 (R u85 Z2742 85) 101),Z3763⟩,⟨Z969,(R Z1839 u44 44),(R u121 Z2942 121),Z3914⟩⟩,⟨⟨⟨Z158,Z4015,Z158,Z158⟩,Z1199,(R u121 Z2109 121),Z3420⟩,⟨⟨Z565,Z4102,Z565,Z565⟩,Z1470,(R Z2593 u122 122),Z3618⟩,⟨Z804,(R Z1627 u28 28),Z2802,Z3821⟩,⟨Z1026,(R u37 Z1873 37),(R (R Z3100 u122 122) u128 128),(R Z3933 u51 51)⟩⟩,⟨⟨⟨Z187,Z4035,Z187,Z187⟩,Z1226,(R u37 Z2284 37),Z3488⟩,⟨⟨Z645,(R Z4150 u51 51),Z645,Z645⟩,Z1527,Z2664,Z3658⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1692 65) 101),Z2851,Z3859⟩,⟨(R u85 Z1062 85),(R u37 Z1906 37),(R (R (R Z3207 u110 110) u122 122) u128 128),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z3979 u62 62),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u85 Z1111 85),Z1983,Z3271⟩,⟨⟨(R Z347 u69 69),(R (R Z4063 u62 62) u91 91),(R Z347 u69 69),(R Z347 u69 69)⟩,(R (R Z1337 u74 74) u122 122),Z2424,Z3525⟩,⟨(R (R Z723 u74 74) u110 110),Z1554,Z2689,Z3721⟩,⟨Z924,(R Z1788 u51 51),(R Z2911 u128 128),Z3897⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4002,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1169 85),(R u112 Z2042 112),Z3337⟩,⟨⟨(R u42 (R u10 Z469 10) 42),Z4088,(R u42 (R u10 Z469 10) 42),(R u42 (R u10 Z469 10) 42)⟩,Z1438,Z2551,Z3598⟩,⟨Z776,Z1582,Z2766,Z3774⟩,⟨(R Z988 u91 91),(R Z1843 u44 44),(R u121 Z3027 121),Z3918⟩⟩,⟨⟨⟨Z162,Z4019,Z162,Z162⟩,Z1206,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3436⟩,⟨⟨Z600,Z4110,Z600,Z600⟩,(R u85 Z1487 85),Z2642,Z3635⟩,⟨Z808,(R Z1631 u28 28),Z2814,Z3825⟩,⟨Z1037,(R u37 Z1878 37),(R u57 Z3117 57),Z3937⟩⟩,⟨⟨⟨Z287,Z4042,Z287,Z287⟩,Z1235,(R Z2325 u110 110),Z3495⟩,⟨⟨Z654,Z4154,Z654,Z654⟩,Z1533,(R Z2670 u51 51),Z3665⟩,⟨(R u85 (R u65 Z862 65) 85),Z1712,Z2859,Z3863⟩,⟨Z1076,(R u37 Z1912 37),Z3221,Z3957⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
