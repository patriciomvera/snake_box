import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2236182 : Store4 := (node (node (node (node (node (lf 2113540) (lf 14564368585) (lf 3408183) (lf 2113540)) (node (lf 1351817) (lf 15436906723) (lf 3416479) (lf 1351817)) (node (lf 8523341883) (lf 69826572574823) (lf 8523341883) (lf 8523341883)) (node (lf 13758931085) (lf 1153060608667254972) (lf 13758931085) (lf 13758931085))) (node (node (lf 13356032135) (lf 53332555702301) (lf 3424585) (lf 13356032135)) (node (lf 15906218149) (lf 127008828350631) (lf 109961632350236) (lf 15906218149)) (node (lf 55531042086981) (lf 1974385) (lf 55531042086981) (lf 55531042086981)) (node (lf 1712209) (lf 17249067233) (lf 1712209) (lf 1712209))) (node (node (lf 696341) (lf 123709890928797) (lf 3318163) (lf 696341)) (node (lf 7583703087) (lf 16175145191) (lf 116561655005256) (lf 7583703087)) (node (lf 127007486189767) (lf 811091) (lf 127007486189767) (lf 127007486189767)) (node (lf 6107603027) (lf 3514795) (lf 6107603027) (lf 6107603027))) (node (node (lf 6778363941) (lf 140202833862863) (lf 3457383) (lf 6778363941)) (node (lf 16845889723) (lf 68727060930637) (lf 138553498501216) (lf 16845889723)) (node (lf 8560262142083443769480) (lf 16980599003) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 972894631594852500) (lf 3211559) (lf 972894631594852500) (lf 972894631594852500)))) (node (node (node (lf 9798992004) (lf 16846151899) (lf 3522871) (lf 9798992004)) (node (lf 163831125229612) (lf 13134550210374361710628) (lf 3359103) (lf 163831125229612)) (node (lf 8523341883) (lf 69826572574767) (lf 8523341883) (lf 8523341883)) (node (lf 6376005711) (lf 1720444884831944766) (lf 6376005711) (lf 6376005711))) (node (node (lf 13490004103) (lf 68725718556701) (lf 3244363) (lf 13490004103)) (node (lf 4228259887) (lf 1044962122311188646) (lf 126454307012636) (lf 4228259887)) (node (lf 125908377215173) (lf 62129722499121) (lf 125908377215173) (lf 125908377215173)) (node (lf 53331750395977) (lf 17248952545) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 117108525670533) (lf 139103053717709) (lf 3473761) (lf 117108525670533)) (node (lf 12550824083) (lf 1908967) (lf 131954818023496) (lf 12550824083)) (node (lf 15503843527) (lf 1859795) (lf 15503843527) (lf 15503843527)) (node (lf 1794259) (lf 3375385) (lf 1794259) (lf 1794259))) (node (node (lf 15369281669) (lf 1843297) (lf 3285391) (lf 15369281669)) (node (lf 499771) (lf 139104396091621) (lf 138553766936676) (lf 499771)) (node (lf 1695949) (lf 2072701) (lf 1695949) (lf 1695949)) (node (lf 122060287918278) (lf 3244331) (lf 122060287918278) (lf 122060287918278)))) (node (node (node (lf 4630585349) (lf 68725987057755) (lf 3473729) (lf 4630585349)) (node (lf 12483674284) (lf 1062977070777794724) (lf 3506559) (lf 12483674284)) (node (lf 21475344444) (lf 132507192058063) (lf 21475344444) (lf 21475344444)) (node (lf 7449862223) (lf 1153061709118554302) (lf 7449862223) (lf 7449862223))) (node (node (lf 12013707411) (lf 105181121531399715324264476) (lf 3375445) (lf 12013707411)) (node (lf 4228243471) (lf 62129454243941) (lf 1638472) (lf 4228243471)) (node (lf 954875284611965060) (lf 13577312604388730732592) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 62127843385361) (lf 3227907) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 120407060603027) (lf 8265136760400524181660) (lf 3375461) (lf 120407060603027)) (node (lf 20670021652) (lf 1908965) (lf 125358553464916) (lf 20670021652)) (node (lf 44535120437257) (lf 17181769944) (lf 44535120437257) (lf 44535120437257)) (node (lf 51132995510293) (lf 3490073) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 161635054764071) (lf 193520556818512) (lf 3482023) (lf 161635054764071)) (node (lf 1024061) (lf 139104127590605) (lf 139653412798566) (lf 1024061)) (node (lf 6241787981) (lf 1711436585126035516) (lf 6241787981) (lf 6241787981)) (node (lf 14899888326) (lf 3178801) (lf 14899888326) (lf 14899888326)))) (node (node (node (lf 13221601413) (lf 53332555767885) (lf 3211591) (lf 13221601413)) (node (lf 7315234853) (lf 13208364209916567371814) (lf 116557896908816) (lf 7315234853)) (node (lf 46734412161093) (lf 140203773452495) (lf 46734412161093) (lf 46734412161093)) (node (lf 14966972615) (lf 17249067261) (lf 14966972615) (lf 14966972615))) (node (node (lf 237589) (lf 121510733455517) (lf 3539285) (lf 237589)) (node (lf 12819226791) (lf 132506789404901) (lf 1884262) (lf 12819226791)) (node (lf 56630151028807) (lf 9445818464106941382832) (lf 56630151028807) (lf 56630151028807)) (node (lf 132506252353741) (lf 3326211) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 103914654638229) (lf 69825498701903) (lf 3539301) (lf 103914654638229)) (node (lf 4228341787) (lf 1941613) (lf 139652204838996) (lf 4228341787)) (node (lf 12101532530700077006856) (lf 8389615675) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 12544200348022960848916) (lf 3490077) (lf 12544200348022960848916) (lf 12544200348022960848916))) (node (node (lf 1368229) (lf 9445746396616225063072) (lf 3187075) (lf 1368229)) (node (lf 139100905906333) (lf 1080994217999302828) (lf 139100905906333) (lf 139100905906333)) (node (lf 14832771277) (lf 1153060609606910172) (lf 14832771277) (lf 14832771277)) (node (lf 15101272265) (lf 3473717) (lf 15101272265) (lf 15101272265))))) (node (node (node (node (lf 1106053) (lf 6376104027) (lf 3424567) (lf 1106053)) (node (lf 1044931881714614408) (lf 1876069) (lf 3441021) (lf 1044931881714614408)) (node (lf 516143) (lf 62129856897103) (lf 516143) (lf 516143)) (node (lf 15906611405) (lf 2089087) (lf 15906611405) (lf 15906611405))) (node (node (lf 4899020805) (lf 68725987057693) (lf 3457353) (lf 4899020805)) (node (lf 15906349229) (lf 131407143297191) (lf 116558702215196) (lf 15906349229)) (node (lf 55531042021381) (lf 62129856946225) (lf 55531042021381) (lf 55531042021381)) (node (lf 53331750412361) (lf 141304358904033) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 5704491029) (lf 139103322218701) (lf 3375457) (lf 5704491029)) (node (lf 7583703085) (lf 132506789404873) (lf 123158724870216) (lf 7583703085)) (node (lf 15503794375) (lf 2056419) (lf 15503794375) (lf 15503794375)) (node (lf 1745107) (lf 3547567) (lf 1745107) (lf 1745107))) (node (node (lf 6778298373) (lf 17114587355) (lf 3539303) (lf 6778298373)) (node (lf 12550824091) (lf 68727060930605) (lf 139653010145376) (lf 12550824091)) (node (lf 8560262142083443753096) (lf 16980598971) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 990910679573102740) (lf 3309863) (lf 990910679573102740) (lf 990910679573102740)))) (node (node (node (lf 1089541) (lf 9224371956933029675162) (lf 3375425) (lf 1089541)) (node (lf 1433773) (lf 1062977070778040516) (lf 3383707) (lf 1433773)) (node (lf 8523341871) (lf 69826438291535) (lf 8523341871) (lf 8523341871)) (node (lf 7449747535) (lf 1720444884026638398) (lf 7449747535) (lf 7449747535))) (node (node (lf 13490069641) (lf 105181121531399715726983196) (lf 3260747) (lf 13490069641)) (node (lf 7449485359) (lf 1071984270166769830) (lf 131951865233436) (lf 7449485359)) (node (lf 117111478853765) (lf 13577312605488510992464) (lf 117111478853765) (lf 117111478853765)) (node (lf 62128917192781) (lf 1157564759124345056) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 85771907383428) (lf 121510330736797) (lf 3490145) (lf 85771907383428)) (node (lf 12483715218) (lf 15638257865) (lf 138551887888456) (lf 12483715218)) (node (lf 15503777927) (lf 1728691) (lf 15503777927) (lf 15503777927)) (node (lf 1728659) (lf 3408153) (lf 1728659) (lf 1728659))) (node (node (lf 125355869642884) (lf 1585320401457348688) (lf 3375473) (lf 125355869642884)) (node (lf 8389107771) (lf 139104396091597) (lf 139653278580836) (lf 8389107771)) (node (lf 1794253) (lf 1711436586065690716) (lf 1794253) (lf 1794253)) (node (lf 14899937490) (lf 3309867) (lf 14899937490) (lf 14899937490)))) (node (node (node (lf 2483200005) (lf 53332555816989) (lf 3506497) (lf 2483200005)) (node (lf 3288703013) (lf 1892455) (lf 3539327) (lf 3288703013)) (node (lf 21475344432) (lf 132507192058031) (lf 21475344432) (lf 21475344432)) (node (lf 14027448519) (lf 1153061709118423230) (lf 14027448519) (lf 14027448519))) (node (node (lf 14161191059) (lf 139103322218715) (lf 3391829) (lf 14161191059)) (node (lf 91277957943850287122137102) (lf 57731273498697) (lf 1736788) (lf 91277957943850287122137102)) (node (lf 1026932878649892996) (lf 141303419363565) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62128917192721) (lf 3252619) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 1286173) (lf 9298167940976811278492) (lf 3391845) (lf 1286173)) (node (lf 20669825044) (lf 16175145161) (lf 126458065109076) (lf 20669825044)) (node (lf 57729259970569) (lf 2056315) (lf 57729259970569) (lf 57729259970569)) (node (lf 1531274456545771588) (lf 3522841) (lf 1531274456545771588) (lf 1531274456545771588))) (node (node (lf 15503581351) (lf 193520556802128) (lf 3539313) (lf 15503581351)) (node (lf 8389107757) (lf 139104127590573) (lf 138554572243056) (lf 8389107757)) (node (lf 6241755205) (lf 141304224768237) (lf 6241755205) (lf 6241755205)) (node (lf 15101272277) (lf 3375413) (lf 15101272277) (lf 15101272277)))) (node (node (node (lf 13221666949) (lf 68725987057749) (lf 3342663) (lf 13221666949)) (node (lf 7315365933) (lf 13208364209916567142438) (lf 125353990062096) (lf 7315365933)) (node (lf 42336097181701) (lf 140203773452463) (lf 42336097181701) (lf 42336097181701)) (node (lf 16040714439) (lf 141304359002353) (lf 16040714439) (lf 16040714439))) (node (node (lf 5704491029) (lf 139103053766813) (lf 3277149) (lf 5704491029)) (node (lf 16040452263) (lf 15638257893) (lf 1966192) (lf 16040452263)) (node (lf 179225630408775) (lf 9445818463007429755056) (lf 179225630408775) (lf 179225630408775)) (node (lf 123709085556881) (lf 3350935) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 8117414155484147122316) (lf 15101321435) (lf 3359079) (lf 8117414155484147122316)) (node (lf 8254873627) (lf 68727060930661) (lf 125359358771296) (lf 8254873627)) (node (lf 110514274869385) (lf 8523833435) (lf 110514274869385) (lf 110514274869385)) (node (lf 1531274456545656852) (lf 3522845) (lf 1531274456545656852) (lf 1531274456545656852))) (node (node (lf 1450151) (lf 1859683) (lf 3219847) (lf 1450151)) (node (lf 103916332482716) (lf 1135039063399170220) (lf 103916332482716) (lf 103916332482716)) (node (lf 15906513101) (lf 1153060609606910140) (lf 15906513101) (lf 15906513101)) (node (lf 1843417) (lf 3506485) (lf 1843417) (lf 1843417))))) (node (node (node (node (lf 1204357) (lf 8255135771) (lf 3473719) (lf 1204357)) (node (lf 385069) (lf 13134568226422340206660) (lf 3506557) (lf 385069)) (node (lf 1040447) (lf 62129856897071) (lf 1040447) (lf 1040447)) (node (lf 1695823) (lf 1720444884832075870) (lf 1695823) (lf 1695823))) (node (node (lf 4899086345) (lf 68725718556749) (lf 3162443) (lf 4899086345)) (node (lf 1433647) (lf 1071984270166999238) (lf 123155772080156) (lf 1433647)) (node (lf 117111747322053) (lf 62129856716849) (lf 117111747322053) (lf 117111747322053)) (node (lf 62128917192783) (lf 17249050865) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 5704425477) (lf 123709890863261) (lf 3408225) (lf 5704425477)) (node (lf 7583703057) (lf 16175145191) (lf 125357748158536) (lf 7583703057)) (node (lf 13490512007) (lf 2056403) (lf 13490512007) (lf 13490512007)) (node (lf 14698586323) (lf 3383707) (lf 14698586323) (lf 14698586323))) (node (node (lf 1315106069726666756) (lf 17114587343) (lf 3178861) (lf 1315106069726666756)) (node (lf 16845856923) (lf 13429734148748914294828) (lf 126459138850916) (lf 16845856923)) (node (lf 745549) (lf 17114816731) (lf 745549) (lf 745549)) (node (lf 14564352199) (lf 3162411) (lf 14564352199) (lf 14564352199)))) (node (node (node (lf 872488965) (lf 1810525) (lf 3408193) (lf 872488965)) (node (lf 1532077) (lf 1062977070778040484) (lf 3408255) (lf 1532077)) (node (lf 12819316910) (lf 69826438291503) (lf 12819316910) (lf 12819316910)) (node (lf 6375989319) (lf 141304358887647) (lf 6375989319) (lf 6375989319))) (node (node (lf 113261375774854) (lf 105181121531399715726917660) (lf 3293515) (lf 113261375774854)) (node (lf 3154436111) (lf 1071983720075411622) (lf 138548935098396) (lf 3154436111)) (node (lf 125908377247941) (lf 13577312605488510992432) (lf 125908377247941) (lf 125908377247941)) (node (lf 62128917192777) (lf 3162371) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 18790645768) (lf 139103053717661) (lf 3514795) (lf 18790645768)) (node (lf 4093943829) (lf 16175145189) (lf 139651399532616) (lf 4093943829)) (node (lf 1035941177416278150) (lf 137454121795762) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 14698569875) (lf 3424537) (lf 14698569875) (lf 14698569875))) (node (node (lf 1368103) (lf 193520556818524) (lf 3408241) (lf 1368103)) (node (lf 499757) (lf 139104396091565) (lf 131956831289446) (lf 499757)) (node (lf 1794255) (lf 1711436586065690684) (lf 1794255) (lf 1794255)) (node (lf 14497235142) (lf 3326251) (lf 14497235142) (lf 14497235142)))) (node (node (node (lf 4630814725) (lf 68725718605909) (lf 3522881) (lf 4630814725)) (node (lf 4094042157) (lf 61029942616103) (lf 1179664) (lf 4094042157)) (node (lf 21475328048) (lf 140203907735759) (lf 21475328048) (lf 21475328048)) (node (lf 14966989007) (lf 1153061708313116862) (lf 14966989007) (lf 14966989007))) (node (node (lf 12013756563) (lf 123709890977949) (lf 3473749) (lf 12013756563)) (node (lf 12819243183) (lf 62129454243913) (lf 1835104) (lf 12819243183)) (node (lf 1026937276964839556) (lf 141303419363537) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 132506252353743) (lf 3260675) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 10478164998020038606868) (lf 1826911) (lf 3424613) (lf 10478164998020038606868)) (node (lf 169328817504276) (lf 1974505) (lf 131955623329876) (lf 169328817504276)) (node (lf 12101532530700077023300) (lf 8523849851) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1531274456545771540) (lf 3244315) (lf 1531274456545771540) (lf 1531274456545771540))) (node (node (lf 15503515783) (lf 9445746397716005191888) (lf 3252619) (lf 15503515783)) (node (lf 8389107741) (lf 130307497500845) (lf 139654083887216) (lf 8389107741)) (node (lf 7315628109) (lf 141304224653533) (lf 7315628109) (lf 7315628109)) (node (lf 14564368585) (lf 3391797) (lf 14564368585) (lf 14564368585)))) (node (node (node (lf 13221798021) (lf 53332555767837) (lf 3375433) (lf 13221798021)) (node (lf 12685025453) (lf 131407277777095) (lf 139647641436176) (lf 12685025453)) (node (lf 55531042054213) (lf 1080995317645164718) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040845519) (lf 141304359002337) (lf 16040845519) (lf 16040845519))) (node (node (lf 172037) (lf 123709890928845) (lf 3293533) (lf 172037)) (node (lf 16040583343) (lf 128108608659657) (lf 2064508) (lf 16040583343)) (node (lf 179227241070663) (lf 1007715) (lf 179227241070663) (lf 179227241070663)) (node (lf 123709085524113) (lf 3416479) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 123705863938193) (lf 15101321423) (lf 3408231) (lf 123705863938193)) (node (lf 12819341499) (lf 62129722662989) (lf 126458870415456) (lf 12819341499)) (node (lf 8560262142083443769540) (lf 8523833403) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 990910679573217476) (lf 3178789) (lf 990910679573217476) (lf 990910679573217476))) (node (node (lf 1368201) (lf 6913040483) (lf 3375485) (lf 1368201)) (node (lf 1564735) (lf 1135037413527748780) (lf 1564735) (lf 1564735)) (node (lf 14832738501) (lf 1153060609606779068) (lf 14832738501) (lf 14832738501)) (node (lf 1777865) (lf 3522869) (lf 1777865) (lf 1777865))))) (node (node (node (node (lf 1204359) (lf 14967087323) (lf 3506487) (lf 1204359)) (node (lf 483375) (lf 13134568226422340206628) (lf 3539325) (lf 483375)) (node (lf 8523341871) (lf 69826572574799) (lf 8523341871) (lf 8523341871)) (node (lf 5436465223) (lf 1720444884832075838) (lf 5436465223) (lf 5436465223))) (node (node (lf 1188989885118226436) (lf 51132995575837) (lf 3195211) (lf 1188989885118226436)) (node (lf 3288719399) (lf 1071984270166999206) (lf 125354795368476) (lf 3288719399)) (node (lf 125907840344261) (lf 62129722695729) (lf 125907840344261) (lf 125907840344261)) (node (lf 53331750412305) (lf 17249050849) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 117108525670547) (lf 139103322218653) (lf 3440993) (lf 117108525670547)) (node (lf 11216124826914795126800) (lf 15638257865) (lf 126457259802696) (lf 11216124826914795126800)) (node (lf 127007083520135) (lf 2056371) (lf 127007083520135) (lf 127007083520135)) (node (lf 14295916691) (lf 3178761) (lf 14295916691) (lf 14295916691))) (node (node (lf 15369347237) (lf 1144037465621479630) (lf 3309933) (lf 15369347237)) (node (lf 1548349) (lf 13429788193594314162220) (lf 131956697071716) (lf 1548349)) (node (lf 181425459019852) (lf 17114816699) (lf 181425459019852) (lf 181425459019852)) (node (lf 14967054535) (lf 3195179) (lf 14967054535) (lf 14967054535)))) (node (node (node (lf 2483101701) (lf 53332555817045) (lf 3440961) (lf 2483101701)) (node (lf 1532079) (lf 1044961022799544484) (lf 3441023) (lf 1532079)) (node (lf 175926021685296) (lf 69826438094895) (lf 175926021685296) (lf 175926021685296)) (node (lf 7449731143) (lf 1153061709118554334) (lf 7449731143) (lf 7449731143))) (node (node (lf 7674638247921714299016) (lf 105181121517887267174711324) (lf 3342667) (lf 7674638247921714299016)) (node (lf 7449468967) (lf 1908841) (lf 139648446742556) (lf 7449468967)) (node (lf 125908377182341) (lf 13577312605488242360368) (lf 125908377182341) (lf 125908377182341)) (node (lf 53331750363153) (lf 3187075) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 155037179789339) (lf 139103053652125) (lf 3539297) (lf 155037179789339)) (node (lf 20670021668) (lf 15638241481) (lf 123159530176596) (lf 20670021668)) (node (lf 1646665) (lf 2105561) (lf 1646665) (lf 1646665)) (node (lf 1744981) (lf 3473689) (lf 1744981) (lf 1744981))) (node (node (lf 6912598055) (lf 1585320401457348688) (lf 3457393) (lf 6912598055)) (node (lf 499741) (lf 132507057627309) (lf 138553901154406) (lf 499741)) (node (lf 14631420108) (lf 1711436586065559612) (lf 14631420108) (lf 14631420108)) (node (lf 14899937478) (lf 3457327) (lf 14899937478) (lf 14899937478)))) (node (node (node (lf 13221568645) (lf 51133398294557) (lf 3547567) (lf 13221568645)) (node (lf 7315267629) (lf 13208364209916567371846) (lf 109960827043856) (lf 7315267629)) (node (lf 1613893) (lf 140203907735727) (lf 1613893) (lf 1613893)) (node (lf 16040730831) (lf 1148555359906676926) (lf 16040730831) (lf 16040730831))) (node (node (lf 1220629) (lf 139103053766869) (lf 3490133) (lf 1220629)) (node (lf 16040468655) (lf 62129454227529) (lf 1867876) (lf 16040468655)) (node (lf 1630279) (lf 9445818464107210014896) (lf 1630279) (lf 1630279)) (node (lf 123709085573265) (lf 3293443) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 10478164998020038557708) (lf 69825498701915) (lf 3457381) (lf 10478164998020038557708)) (node (lf 20804255782) (lf 1908937) (lf 138552693194836) (lf 20804255782)) (node (lf 12101532530700077023240) (lf 8389615707) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1531270608053633044) (lf 3277083) (lf 1531270608053633044) (lf 1531270608053633044))) (node (node (lf 127005338427527) (lf 9445746397716005191840) (lf 3449251) (lf 127005338427527)) (node (lf 139100906021021) (lf 139104127393965) (lf 139654889193596) (lf 139100906021021)) (node (lf 14027432133) (lf 141304224653501) (lf 14027432133) (lf 14027432133)) (node (lf 1777877) (lf 3424565) (lf 1777877) (lf 1777877)))) (node (node (node (lf 13355786375) (lf 68725987057741) (lf 3408201) (lf 13355786375)) (node (lf 15906250925) (lf 128108608413863) (lf 1277980) (lf 15906250925)) (node (lf 46734143692805) (lf 1144046262788145326) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040714383) (lf 17249067249) (lf 16040714383) (lf 16040714383))) (node (node (lf 5704425477) (lf 139103322218709) (lf 3342685) (lf 5704425477)) (node (lf 1450033) (lf 15638257893) (lf 2080894) (lf 1450033)) (node (lf 13893181639) (lf 1007699) (lf 13893181639) (lf 13893181639)) (node (lf 8855446076609906966728) (lf 3449251) (lf 8855446076609906966728) (lf 8855446076609906966728))) (node (node (lf 1351717) (lf 17114603743) (lf 3424615) (lf 1351717)) (node (lf 12819325107) (lf 62129722662957) (lf 131956428636256) (lf 12819325107)) (node (lf 8560262138234951729288) (lf 17114833147) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 990910679573217428) (lf 3309861) (lf 990910679573217428) (lf 990910679573217428))) (node (node (lf 1450149) (lf 15504023779) (lf 3391869) (lf 1450149)) (node (lf 516155) (lf 1957999) (lf 516155) (lf 516155)) (node (lf 15906480325) (lf 1139548160517701820) (lf 15906480325) (lf 15906480325)) (node (lf 123709622493385) (lf 3359031) (lf 123709622493385) (lf 123709622493385))))))
set_option maxRecDepth 65536 in
private def p2236182 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e61e68477088d 0x114a27dc33f0711 0x13f623684538902 0x7a227fc04101a1) (w 0x122c1ff450184ca 0x1416240847e8a07 0xf740324507888a 0x41d683af0a13)) (q (w 0x143618083868a17 0x22287c345071d 0x7740ef801b008e 0xde41a281de8a23) (w 0x14561af83788a27 0x11f428bc48b0911 0x146e01c80d08a33 0xa5a28ac3990a29))) (q (q (w 0x1204206451d84fa 0x14861af837c8a3f 0x148e244848b0885 0xe641a8452584e2) (w 0x14a623b83f68a4f 0x9ca295c4810865 0x35a296c3bd088a 0x14b4219452f87fe)) (q (w 0xf14244838a8867 0x50c154452d8886 0x112e226844a8a63 0x147c1fa45338826) (w 0x81406d804e8a6b 0x8160a181ec81b7 0x10dc1e083fb01a5 0x14be1e2852e8a6f)))) (q (q (q (w 0x77229cc4810889 0xd7c1bd453b824a 0x14fe08283888a7b 0x44a2a0c48b0815) (w 0x150e24483c50816 0x35a2a2c5030815 0x1332056c0b1015a 0x44a058c4cb0732)) (q (w 0xf041ec45478a8a 0xfac220842c87b3 0x222a4c08902ce 0xeec1f6454b828a) (w 0xc041c543ed8112 0x153e12681de8a9b 0x154611c824b02dd 0x57e0af817702c1))) (q (q (w 0xe022a9c48107e9 0xfea2aac24f05d6 0x75a2abc437089a 0x11c0f145378a6e) (w 0x75a125c1250496 0x1504244455989f6 0x15062a1838a8913 0x10da219c43303b5)) (q (w 0xb641c04543889a 0x116e245845a8ab7 0x82a1adc35b0711 0x8ec0b7448b86c2) (w 0xfae1f580888abb 0x1460e680510415 0x15a0e6c3bd0801 0x151408840578446))))) (q (q (q (q (w 0x157e0e181ea8a8b 0xdbc06885290905 0xe411180f50a53 0x158e2a885108ac3) (w 0x11f22b2c4770905 0x4141b780d70a06 0x41406b456786aa 0x4142a280d68ad3)) (q (w 0x11fe28f847e8a8b 0x70c2b1451f8222 0x11dc210456b8042 0xe3a2b7c4470adb) (w 0x11dc201457186be 0xec22b9c0d7091e 0x41f4847588ea 0xa3c05082fa8aeb))) (q (q (w 0x11d421440a18516 0xdba23ac1670002 0x15e613985778a0e 0xa322bdc1050225) (w 0xd8c1a6457d85e2 0x3e4048457f8192 0x93c2ae40f781ee 0xee61dd83b881f3)) (q (w 0xeac06583650699 0x4c400282fb011a 0xeee0b780a10392 0x2422c0c3610699) (w 0xd841b1816f05ee 0x3e407b838106fa 0x16161aa836e8b07 0x9ca29cc53907e9)))) (q (q (q (w 0x14cc08845878a0e 0xd422c4c26d0a67 0x14e4068458b83ce 0x147e28f836e8a73) (w 0x3442c6c5350221 0x164602080f10b1f 0x5ba2c9c1ad04e5 0xce419b819305de)) (q (w 0x15de2bb826c85df 0xe3a2cac58b0729 0x434070858b8b16 0xd42070c5950172) (w 0xa7c070459783ee 0x11fc1b640e18546 0x166e07885448b33 0xf4a2cec2e306d9))) (q (q (w 0xcfc0ea43d38786 0xf04241843706de 0x13fc1fb83fb077e 0x10410d83c181e2) (w 0xecc1d8800087ef 0xce40bd82fc8763 0x68419c42fd866e 0xf0602083c08767)) (q (w 0x242204c3c30811 0x104069443780e6 0xf0e1e183fc8907 0x5521fec5750111) (w 0xfa40444575835a 0x167e19e828487d3 0xdc2214c42902cd 0x11c4237447f88fe)))))) (q (q (q (q (q (w 0x5522d0c44908df 0xadc139856f8ade 0x10ca2d1c1ad023a 0x13a42d2c11d0082) (w 0x47415b81548b4f 0x13a41cc84ea8b53 0xe641cf84f28b57 0x13dc1d284f48b5b)) (q (w 0x168c05845ad8b5a 0x162a2d7c5ab0b5a 0x1334265858b86be 0x169c1d984f28b63) (w 0x1ec2c584e90b46 0x1ec19c43b3826e 0x168c2d284f50342 0x16bc2d883b309d6))) (q (q (w 0x1cc2c143b3826e 0x168e10e84f7095e 0x432297c52f0839 0xbf617e85a5811a) (w 0x13cc2d3c1ad0b51 0x13a403d852f05fa 0x16542c580fd0172 0x1b409b85b10b46)) (q (w 0x5240a182a3053e 0x1b407e852e85fb 0xd3c0f58345072e 0x9c412a82a309ee) (w 0x16a421083bf088e 0xe5e09b85ad035a 0x2c41cb8399097d 0xa7c1d982fd0b56)))) (q (q (q (w 0xa32058c1430546 0x1e40b7809105ea 0x2e41c7836506ce 0x2e61a8859503ce) (w 0xa34147817f0775 0x13dc05c839f00f2 0xa84151829f04d2 0x15fa05cc1490286)) (q (w 0x19c00480910396 0x87421942f580d2 0xd34071805b095e 0x4c40e4801b0032) (w 0x45c020809102de 0xdd41b982f305e2 0xbd4146828f06ee 0xe6426681ad00e6))) (q (q (w 0xa8414f80210b5a 0x2c405c81490286 0x6b4219405b839e 0xba408b821d09ea) (w 0xa3414784af0082 0xbd603980790b06 0xbf61fa84810795 0x16c2d8858b05e9)) (q (w 0xa8c14f80b10172 0x5240a181cf0542 0x7341fa80d280b7 0x15a2058c04101ae) (w 0x2c205cc3c507fe 0x110a058c06d020a 0xd3c0f541cd8172 0x9c4106825506fa))))) (q (q (q (q (w 0xbd61a5834704e6 0x7ac0a882550ab1 0xd9e1d2834f0992 0xd9c19c85830955) (w 0x6861a582f50342 0x160c04882ef0955 0x7941a6836106c6 0xcfc1c342ef86a2)) (q (w 0x31c08e80ab03ae 0xebc1ee83f100ca 0x13240128001075a 0x2fc0d082ef074a) (w 0x123c0268113001e 0xf2420584310886 0xffc20183c5077e 0x15a407380ef01da))) (q (q (w 0x1b402081050a8a 0xfdc02d80730162 0xa8c15081430292 0x151c2b440ab853e) (w 0x11c421140bf820a 0xf22177c3cf0343 0xbd6020804d0172 0x13201ac0350195)) (q (w 0x169c03242ef85de 0xebc1e383dd004e 0x1342418001075a 0xf141e483f3083a) (w 0x2fc1ff80c3018a 0x9e082804101ae 0x24005806d026e 0x2e0f581cb0042)))) (q (q (q (w 0xce62628063004d 0x6b40e6c1cd04e1 0x4dc058833906cf 0x2c612a814300da) (w 0x7340d681b3092d 0x640df802d005e 0x2c4147857d0262 0x1f41a7800b04aa)) (q (w 0x84036826900f6 0x5240a181cf0542 0xc8414f807300f2 0x2e1fb805b0156) (w 0x1284016c0ef0a89 0x9a03cc06d0b06 0x2c03c82f50046 0x1b409b80730156))) (q (q (w 0xfdc02d81490286 0x9e20781128017 0x16e02684f904e5 0xf2a03cc2f30519) (w 0x2c25e40ab8a56 0x11dc1e6400b87ee 0xe420d9c40f0163 0x3bc25141bf86be)) (q (w 0x162c2c184d90a8a 0x1cc151806d0292 0xd440fb829f0016 0x2c25941cd853e) (w 0xdc10681de8017 0xa8e0fb855e8543 0xd9c25542f584aa 0xe9417a802d0942))))))) (q (q (q (q (q (q (w 0x70c288402d80da 0x840168321849a 0x7dc0e6800b0286 0x14e4138402d8016) (w 0xce601c80ef035a 0x7dc266856b095e 0x2c17a81430292 0xda401683990b5a)) (q (w 0x4bc147402d839a 0xd54082851e825f 0xd9e01e804c839b 0x9b41bbc25503d5) (w 0x3bc2b184ac872f 0x84036859b0a8a 0xb40a481c303ee 0xfd406843ad8016))) (q (q (w 0x7dc2b543af877a 0x127c00581490767 0x7dc0e183968777 0x3441fa83bd088a) (w 0x3c41dd80390446 0xddc19c43978016 0x70c26583b3095a 0x2c0a1814903ee)) (q (w 0xeb41cb85ad005a 0x2e14f800b0b2e 0xdaa016c58d019d 0x38c1a6433985b6) (w 0x7ec1a840e581ca 0xa7c00580e109c6 0xa7e0bf828c81c3 0x12d21bbc241095d)))) (q (q (q (w 0x2c07084bf0742 0xe5e180838481c3 0x123a1d6c22903a9 0x9fc15443b388ee) (w 0x159422a43bb8576 0xefe12e81e8877b 0xf16185830d0a91 0xa5a196c4fd0659)) (q (w 0xecc22f43c7867a 0xf3623884608767 0xf7612d823504ed 0x115a1fac2db06d9) (w 0x7cc2af43ff88e2 0x103e174837a8807 0x107626a830109a5 0x2210c17b04f1))) (q (q (w 0x97c0f743b98772 0x115613e82988847 0xcc220ac4170829 0x10c1d644578362) (w 0xd60718034875b 0x2071c3b70001 0xf940444001876a 0x2261f38088876b)) (q (w 0x59a059c3ef0165 0x109c0b343b7884a 0xf9e215816687cb 0x59a1f7c42d02cd) (w 0x11c40594167885e 0xf4622683d08167 0xed21edc41707b5 0x11e41db43b588f2))))) (q (q (q (q (w 0x22623d8088876f 0x21f2c47b07c9 0x11a41f3400188d2 0x105e220843c87cf) (w 0xfba071c44101c5 0x3c425643ef8882 0x28c1be442581de 0x5fc1a2842785f2)) (q (w 0x8fc28981df03c6 0x31416d84568857 0x13ac08e84cc885b 0x109e2138378885f) (w 0xdaa21ec1dd02fe 0x114c2828287067a 0x11360e084748883 0x76a0acc1ad02b1))) (q (q (w 0xe4a055c04d0156 0x95c1ad445786be 0x6940d5816686b7 0x11861e9847288bf) (w 0x95c1ad852304d9 0x95c1364469841e 0xbe223bc20f08e3 0x13ec0ea44798306)) (q (w 0x1114221852b0a2e 0x84c238447b84da 0x11c60c1837c8427 0x14ea240c13f0a01) (w 0xc0414b448f8492 0xb64195449784fa 0x6ac13944ad8a7a 0x13ee1aa83f48357)))) (q (q (q (w 0xb9a27ec35906dd 0x15c2173c3b708ca 0xe6c22b43b78736 0x13f607584fc88cb) (w 0x7540ed81210899 0x144e13e82848a23 0xa9228fc1a30851 0x167c1b645238286)) (q (w 0x70c0fa82048a5f 0x4dc12a81ee8a73 0xd761ae83868a8f 0x94e0f0817d04a5) (w 0xb922acc3150ae1 0x132172c3ef08ce 0xd8c1bf41b38366 0xe2628b838888cf))) (q (q (w 0x4ca1dec3bd0509 0x157e0ef81e102fa 0x77c0f0817d02dd 0x118e20484628ac7) (w 0xfba2b2c5990221 0x10a22b5c25904ae 0x77a2bec25904ae 0x165a2bfc1c303ee)) (q (w 0x124c1c54583873e 0x14f61cc853c8b17 0x13e602684f904e1 0x5ba2c6c4530509) (w 0x11fc08a4595827e 0x9a23fc0f305c6 0x5c0ae40278162 0x4d40ae40b182c2)))))) (q (q (q (q (q (w 0x166605e831c826b 0x22238c4710a79 0xe7c1a8453d8396 0x168e0cb831e8b3f) (w 0x5522d3c17f0265 0x1bc06b413d827a 0x61c14b45a98206 0x98c0f4418b8316)) (q (w 0x48c01f81da8b57 0xa9407082a68b5f 0x3c41b640e18706 0x6be0d782708b63) (w 0xdc22d9c2e906f1 0xef607882db077a 0xa760cd829d0639 0x16d60f581990299))) (q (q (w 0xa5a2dbc1cb03da 0xdc22dcc3030272 0x2c15345878b0e 0x9fc14645bb854a) (w 0xaec13f828a8b7b 0x17060e181ec8b7f 0x16ee15d827f0b75 0xb9a1c2c3070709)) (q (w 0x70c0ee40998132 0x170e11f838085cf 0xa1a2e2c11d03b5 0xdc2143c27d0562) (w 0x87c17085930a0e 0x141e13f834c843f 0x6e0ee801b03bd 0xee01d821d03b5)))) (q (q (q (w 0x78a2e3c55701a1 0xa92024c0490256 0x78e18c812b8282 0x7822e4c04301a1) (w 0x9341bf45cb8252 0x2c605881348b9b 0x7b209ac3c308b1 0x167a2e7c1eb0332)) (q (w 0xe6422b45d185a6 0x175616383508ba7 0x57a129c25303bd 0xd422ebc143058e) (w 0xaec1a842c18582 0x176e1d083508bb3 0xc7a2eec0f109fd 0xaa41528077033a))) (q (q (w 0x177e0fe835080ef 0x17860fd83a906a1 0x7ec21181ef00ee 0x16641c940778296) (w 0x7d4247438f871e 0xd140f544238386 0x108621083808b33 0x77a2f1c25f04e9)) (q (w 0x9fc14745e5838e 0x7741a283788bcf 0x16720bbc17702f6 0x6c419740f381e6) (w 0x7240f541b1818a 0x162e204858a8b3b 0xb9a292c5250715 0x8fc0ee42e78252))))) (q (q (q (q (w 0x99e0b582668bd3 0x442130c2610ab1 0x52c29e455981e2 0xc7a29ec1ef03d6) (w 0x80c0b345eb816e 0xad42dc45ed82ea 0x24407b84668b73 0x28c06e809088cf)) (q (w 0x16aa051c37d06f2 0x8f429d45ab8392 0x70c0fa85ca8a77 0x148e13f85228b97) (w 0x6aa2f7c4090ad1 0x65413c41ab8432 0x17ce0b8822e8be3 0x17d608b803703c1))) (q (q (w 0x108200ec01d0261 0x7d417344218486 0x175e0fe85d685cf 0x125a0bbc17902ed) (w 0xadc21644978562 0x16de00385b6885b 0x11fa238c35f08e1 0xe64238447f8186)) (q (w 0x83c10c816688e3 0x17e603180d28bef 0xe022fdc39d0ae1 0x5f400e45fd82fe) (w 0x34c09a82888bff 0x180605480d6826b 0x161e0d682db0b0d 0xb6c2c984410889)))) (q (q (q (w 0xb7616e82848883 0x9da301c31b0555 0xcfc1c242778be2 0x6ec0db816e870b) (w 0x9c40b8826c836f 0x17c61d283508377 0xf8e07183e300e1 0x17cc302c3e70875)) (q (w 0x148e15e85228be7 0xcba303c0410b1d 0xba419d4609835a 0x17f60be85fc8677) (w 0x182e02080390945 0x33c06880130a15 0x22c04780fa8027 0x1d40a582a88c1b))) (q (q (w 0x172607785c880eb 0xa3223ac11908e9 0xd54286460f803a 0xb8e17185488c23) (w 0x8fc309c1c30035 0x3a407683ec8c2b 0x43e29a810e8c2f 0xdae1ab821506d5)) (q (w 0x1522010c02103d9 0xfd40094305860a 0xf0c1aa80f101e6 0x184424685050926) (w 0x1041d74013820a 0xfd6225859281e7 0x117a14dc4630535 0xd541cb453587da)))))))) (q (q (q (q (q (q (q (w 0x22604483e0872f 0x4421f0c1710661 0x224038461181fa 0x41c08083ea80e3) (w 0x4061e3850c8113 0xcc2083c33d0531 0x1ac041409b8136 0x6440c4832e80d7)) (q (w 0x6461ce84568313 0xa661f3843b0459 0xe1a197c35906d9 0x3ac1974331820a) (w 0x61c0c7832a81d7 0xa640ba83e0830f 0xa2a0bac1890406 0xfaa0c4c27f0572))) (q (q (w 0x3c41b8418f8206 0xcbe15f85e68533 0xf1e07480ed07d5 0x142a144c27d0511) (w 0x12ba00ac01501da 0x47c23a43e1843a 0x10ee01f83b887cf 0x1e223ac3990a41)) (q (w 0xc4c153406780ce 0xc4e20a847280f3 0xb8a22ac46308a9 0x9140b742e185c2) (w 0xc4c0894235846a 0xb8e0608112848b 0x55a050c1310141 0x81c12841578342)))) (q (q (q (w 0x24421b807884a3 0x16c203cc34306c6 0x27c17d44638646 0xbee20485a8813f) (w 0x1522239c3070a91 0x44210ac225042a 0xecc2a641b38366 0x34400a84828767)) (q (w 0x3fc0c740158082 0x142e1e184fe831f 0x148619585a104e1 0xd7c1c8819d08ad) (w 0x10dc18d82a68723 0xbb404844578122 0x4ae188812a8b43 0xa2c14685fd0039))) (q (q (w 0xba41d2840f0686 0xae42de401d859a 0xc4618e81be8573 0x11ca18ec32d050d) (w 0x93c1bc432d8612 0x5ec213424f85e2 0xc461c88310881f 0xde207dc0dd01f5)) (q (w 0x3041e3440f881e 0xc0e1818304884f 0x43e082810f01a1 0x9820f9c1f30c29) (w 0xb0c0954261873a 0xb0e03786008257 0x1102182c2b10639 0x5d40ed431d856e))))) (q (q (q (q (w 0xe041b185a082eb 0x1321cec0f706fa 0xc640704025804a 0x1502220c27f0576) (w 0x162c2d444738612 0xb022c5c105061a 0xbe423345a1874a 0x30c06083ec88cf)) (q (w 0x16f6082838a8b63 0xfaa100c20106a1 0x3a4076808908e6 0x71c2a743eb884e) (w 0x109c08941c7808e 0x11ce04484278222 0x1aa05ac0b50121 0x55c1e7406b8116))) (q (q (w 0xf3e061808882af 0x4be13f8069025d 0x179e11f82470945 0x4522fec3c701a1) (w 0xf1a1e7c111079e 0x21623983cf010a 0x4520b1c1bd02c5 0x24e07680d50126)) (q (w 0x35607680c3021d 0x147a0dec12d02dd 0x84e0dd82710426 0x5ba1e7c1330bd1) (w 0x3bc21085e704ee 0x7140ee427781ce 0x22c2d241c5846e 0x55e0ab804c8117)))) (q (q (q (w 0xd1411f801b079d 0x169c1a285e8879f 0xf3a210c5c306fa 0x5de11f840f02ee) (w 0x8860d4822104e5 0x45408880c3031d 0x103e302822e879f 0x11ce07185a90bf9)) (q (w 0xfc20bfc17f06fd 0xaa2063c0c7076a 0x176a165c1430596 0xb1c152437f83f6) (w 0x121c231838687e3 0x43c1f983c30a2e 0xeb2087c35501a2 0x7a2021c0430b8e))) (q (q (w 0x474289413f827e 0x9740fc813e875b 0x7e612d859c827f 0x118e12c83070715) (w 0xfc026801103b5 0x1114295844f07a6 0x64612f81908a3f 0x20a288c5af0a21)) (q (w 0xa3e034828f002e 0x113203cc2c500f1 0x1340ed81d50022 0xe261c4840a858b) (w 0x11361ac835705c1 0xae22d2c3a90581 0x97c2fd42b985d2 0x62c09c81548b4f)))))) (q (q (q (q (q (w 0x62e122860882ab 0x100a084c10906b9 0x164210424584be 0x10ac0bb804b04f2) (w 0x7441b84059847e 0x746062811482ef 0x165a11fc55b0509 0x2ec18f42858732)) (q (w 0x7821aec2a9054a 0x5f40bf442183ee 0x504058417f8686 0x154c06740b1858e) (w 0x10e07a80428283 0x5062c981410889 0x33a016c0f10059 0xb6c14384590786))) (q (q (w 0xa1e0e18420819f 0x7b410381990379 0x7a20ccc1c30a7a 0x7ba103c2a5033a) (w 0xefa0f7c19b033a 0x16dc02c43bf8292 0xe9c2cb82d50592 0xd0411f405983e6)) (q (w 0x114c07981d701ce 0xea413a40f38a56 0xb4c2f841b5836a 0xe42c741f383fa) (w 0x5a40cb80b0847f 0x12a058c3f106ba 0x102406b42d38006 0x1660fd80588843)))) (q (q (q (w 0x144a215c2d50bc1 0x1742289c2db0562 0xa740f4453d83fa 0xa761c9834506a2) (w 0xd321a2c573070d 0xc601881eb0412 0xc40ef819903c1 0xec20ccc27f0386)) (q (w 0x143c28041df8046 0x64e0cb819303d7 0x8260fb81c303d1 0xc0422d85170201) (w 0xd3619f83308203 0x108c094859502b9 0x5a4133438783ea 0xc5413283b684cf))) (q (q (w 0x9640d1826a862b 0x9fc15f807484d7 0xede084854880eb 0xb4a287c14b03d9) (w 0x15f41094007800e 0x28c05e85708427 0x14ba051c35f0726 0x6c2169c4530a0a)) (q (w 0xafc0334393856e 0x604098406784fe 0x56c19740198032 0xb3c03e80810552) (w 0xccc04f415b84fe 0x2d2041c2a70106 0x4d204ec0dd013a 0x594115409f8682))))) (q (q (q (q (w 0x7242c040b58462 0x6060de828a82cb 0xae2115c0390099 0x62617481890bfe) (w 0x4ba118c3a90bb1 0xe7c160412f857e 0x7fe0ff853a8517 0x81a0c9c2650325)) (q (w 0x9940f542078292 0x5c60b885f283d7 0xdba079c04101e5 0x13215cc3570406) (w 0x8c1dc42bf8876 0xd5419c42c1857e 0xce607a851a8667 0xaf613f82bd0a61))) (q (q (w 0x1782023c0470bc9 0xf740db439f859a 0x174123843b84f2 0x1741d383dc88a7) (w 0x6dc1d3827887bb 0x6de02e824707ba 0x1732123c1df07d1 0x3142bd427981ee)) (q (w 0x7540e083e687bb 0x14e425143e783b6 0x5ec148451b8942 0x49c0af815d0102) (w 0xa2c0a685aa8103 0x40c1da412782da 0x5760c68296829b 0x57e2a480c105c9)))) (q (q (q (w 0xd420b6c5330b25 0xbf4115417b859e 0xb0c059418d8672 0x42c056830d00de) (w 0x98c028854a815b 0x104269405186ca 0x1e40c485b28167 0x3a427f410b80ce)) (q (w 0x8ae03986028313 0x21214bc0f10b0d 0x9ec2c642c38ad6 0x9c40708117088a) (w 0x70c12a838d03ba 0x22070c3510546 0x5240f5427b808e 0x9342bf41eb8632))) (q (q (w 0x7f40a180b0859f 0xd2410242e5858e 0xed61fb84b286cb 0xd42297c5510035) (w 0x63c1714531874e 0xb8e07183cf078e 0x7721e7c2c906a1 0x34229cc1c303ee)) (q (w 0xbfc198453b81e2 0x11f40368517054e 0xa9e1aa85850ace 0xcb223ec105021d) (w 0x8ac07b432d81da 0x149c051837d03ce 0x8ae164839906be 0x98c0b280df0ba5))))))) (q (q (q (q (q (q (w 0xd8c064850681bf 0x124c1a681d28193 0x32421b82bc83a7 0x19c00281cb0262) (w 0x102429581d2800b 0x7b2098c5690802 0x129a0e9c14303fa 0xcba1a6c4d10b92)) (q (w 0xe64051429f853e 0xe361c682668ab7 0x8429c82ad0266 0xab600181c30412) (w 0xa722b2c2db0ac9 0x10ea14ec3950636 0x9fc14f431b80ba 0x9942b8429f8576))) (q (q (w 0x15f413643198632 0x14ac0d4844503be 0x4742e280ab0866 0xe5620a86108157) (w 0x30c0608325076d 0x6ac139857b08c6 0x1114206810508ee 0x14b41364325891a)) (q (w 0xede0fe84b084db 0x62a11fc0ef047d 0x4f221dc0a7015e 0x183c2df413d82e6) (w 0xeea0b9c2bb04fe 0x5cc0f382f3086e 0xedc0a7816b0916 0x5ae01a834b03ee)))) (q (q (q (w 0x5bc178834f06f1 0xcc20b5c34702d6 0x3a403843478a2e 0x15ec0888569012a) (w 0xcc424984150812 0x7942838353020a 0x12fc18f835d014a 0x5940b782f10a2a)) (q (w 0x16ec17f829302d6 0xf9a038c2bb04fe 0x8fc25583250a56 0x3bc0b6416b820a) (w 0x9640b584d50946 0x115c25f810504da 0xaec13f83b700ce 0x182c10685bb05fe))) (q (q (w 0x19e0fb807101f2 0xedc0a783a50215 0x19c25a407183ee 0x1292033c1fb00e2) (w 0x82c07c8105047e 0xd7418f81e70b76 0x72406f80e5097e 0x23c15d827f03f6)) (q (w 0x37e038806706c6 0x1a400481cb0191 0x1d406f816f053e 0xd3c1be406780ce) (w 0x2441b1854501ce 0x5a40b982f30176 0xa9425f83bb00da 0x53c15d827f0292))))) (q (q (q (q (w 0x19c22081f7076e 0x135406284988123 0x1ec0178131017e 0x6400b8091041a) (w 0x24034832f022e 0x1b422084bf0396 0x67c0cb82ff0776 0x9fc0a482a500ea)) (q (w 0x1c41db814f0576 0x6740f8806703ee 0xaec0338149054a 0x106c09e401984fe) (w 0x164c13882c308c6 0x112c205849307da 0x3a407680c10342 0x101420385030812))) (q (q (w 0x6b42b48545017e 0x7dc259402f820a 0xe04176807880cf 0x163c10680e706fa) (w 0x12d402081050156 0xe9403381fb076e 0x17e2038c019096e 0x1e6011836705fa)) (q (w 0x149203dc09f0a6d 0x10a41f481a3061e 0x8641d880918afa 0x3a423480ab00f2) (w 0x104082858f01da 0xf4420982c2813f 0xec40ef836709f2 0x2460d681050122)))) (q (q (q (w 0x24410c81190865 0x3b404f84e7035a 0x4142c7846901d2 0x18c03d40918082) (w 0x19c0388090813f 0x5d2055c3b70032 0x1034208852b08de 0xfa404283eb0182)) (q (w 0x163c07483b101c6 0x184082823f0082 0xadc020807b00c6 0x2ac26d84df023a) (w 0xedc1b4806700e2 0x12d2038c01903f6 0x8ac24f407b83f6 0x150c01d85c5041a))) (q (q (w 0x1c425f84ff07f6 0xedc08e807b0082 0xc642ae849e8077 0xdf403884bf0732) (w 0xec07380ef08e2 0x1c425f839906be 0x7dc2598019096e 0xee01e80788033)) (q (w 0xbe017843b07c5 0xb2429384bf020a 0x168426a82b70526 0x74a038c03b0032) (w 0x149c03cc0b10692 0x1c426082c70286 0x1c600c85a10506 0x99c15582c70265)))))) (q (q (q (q (q (w 0xe2c010814b05fe 0x14e400d82550012 0x12fc00c81c30546 0x4142b484090926) (w 0x9a41418399097e 0x861268019038e 0x84042c019079d 0x2ae0a582ac8043)) (q (w 0x2aa058c0e90b1d 0x2429c813302fe 0x93400c81c704d2 0x184a055c283010a) (w 0xf41f140bb8032 0x294062c1050b1e 0x2ec05580e701ee 0xe6425f824d0526))) (q (q (w 0x1aa055c021010a 0x58415585a3016e 0x1240048029028e 0x8403680ab058e) (w 0x93400c81c70b42 0x1c414180850732 0x8dc124816e8043 0xadc01d802e8053)) (q (w 0x8fc255851b020a 0xe6425f8293020a 0x642d08021010a 0x2141d384b48043) (w 0x6f2010c021005f 0x4bc29c80090332 0xaec103802900ea 0x8fa035c1c304fe)))) (q (q (q (w 0x143c1904071820a 0x70c00c8071094e 0x1ac0428399097e 0x8601084b30032) (w 0xfca035c01903dd 0x14dc241833f068e 0x45c002829f00be 0x12fc17f8041039e)) (q (w 0x2c2f5828f0012 0x842dd806b06ba 0x1d413f82bb0a4e 0x16f2002c0190b42) (w 0xfcc105851704aa 0x5bc2838483006a 0xbc41ba837300be 0x72c00285bf065e))) (q (q (w 0x17ac005828f0012 0x168403a806b06ba 0x16ec17f827f0042 0x176415d8527097e) (w 0xd9417240058032 0x140e780190b42 0x12c401080850732 0x2141cc84bf0122)) (q (w 0x1401080190b42 0x16ac0b74005805e 0x58419a81970b46 0xaf4040815b00e6) (w 0x176416381430a46 0x1f419a81608017 0x17540a183f10552 0x16ac1ae4019858e))))) (q (q (q (q (w 0x5bc0a18019058e 0x4ac0f183aa8033 0xb1c00285d50032 0x1425e401986ca) (w 0xd241c681e88043 0x175c03e82cb0556 0x6416385d50286 0xbe0e182048033)) (q (w 0xbc2d285db00f1 0xb1c0a180190016 0x36c2b0400b83fa 0x154006800107ae) (w 0xf441ec804d00ae 0xce407a822307f6 0x54413940018072 0x12f2006c04d03b6))) (q (q (w 0x35a00cc005031a 0x13c04380d907c6 0xe41d8805507aa 0xf641f9850301ea) (w 0x704008833907f6 0xa4c114804303b6 0xce41fd85430072 0x1425e80190966)) (q (w 0x4b427d84b68023 0x12fc11e81dd0976 0x100c12d825f02de 0x442d281c3077e) (w 0xce41e1848701ea 0x7dc00284bd096a 0x425e40118022 0x14ba000c011000a)))) (q (q (q (w 0x460e181f70b9e 0x14e200cc3f70041 0x6f40b781810306 0x4bc10380090332) (w 0xaec13f81f70386 0x2600c84b300ea 0xbe0fb828b0975 0xa5c10682c901c1)) (q (w 0x6b40fb82b705b6 0x12fc01784b70962 0xbe010800b020a 0x12fc16d81270955) (w 0x7341b884a704a6 0x157c10680030022 0x103401b85050afe 0x70c01785590b1e))) (q (q (w 0x3c400484b303ee 0x9a400580050032 0x1692001c0010042 0x4142c8400983f6) (w 0x13442b284d48023 0x2407881050022 0x2600284bd06aa 0x135424c846f0859)) (q (w 0x181c20884c109a2 0xc6c07e80f10222 0x7ac1458235053a 0x2425f83a104be) (w 0x12f424f81fb0016 0x3c423e4009800a 0x97c01b84bf0976 0x90420185a50afe))))))))) (q (q (q (q (q (q (q (q (w 0x12f40fd849f0012 0x9ea004c4b5000a 0x83403b849f025e 0x12fc13f80f1054e) (w 0x460fd82bb06fe 0x28414f805f0059 0x9fc118800b000a 0xdfc25f810503f6)) (q (w 0x17bc243400b8576 0xb64041836d00da 0xcbc14f828d002e 0x3c4008800b00d2) (w 0x7ec2ec827f000a 0xaec1bf84bf06aa 0xc25e8009096a 0x1562000c001000a))) (q (q (w 0xd5408283310912 0x166c05780c48007 0x13ea001c0f10006 0x342002c3970a32) (w 0x154c28282d302ee 0xc0c0c3851c8013 0x3ac1b58225042a 0x2e15882db06e2)) (q (w 0x16a4005850b090d 0x24200845d08da 0x33c03082b105b6 0x2e16a85f08013) (w 0x4613e82b10779 0x163a00bc0f10399 0x14d42924019820a 0x8608283010b16)))) (q (q (q (w 0x30c16f80610609 0xbe22a8568805b 0x4fa01ac0ff0299 0x18c09a40438386) (w 0x6f429c404f8246 0x66c2b840578052 0xb12031c2650a02 0x9740da40698082)) (q (w 0x1b6131859c80d7 0x15da038c1ad0add 0x24a039c3570422 0x3c06940758072) (w 0x1de1778158801f 0x1e603780c1017d 0x15ac2fb851f0355 0x185c071802104b2))) (q (q (w 0x181c06a83c701d2 0x1da010c4690082 0x152401e80230236 0xad428b810907fa) (w 0x6b4292825704b2 0x185c2f640778602 0x11ac08885930656 0x96403b840b0886)) (q (w 0x1e40c585250186 0x6b40828301056a 0x26078800880ef 0x1f60e181f50901) (w 0x10c0b7825b0545 0x41a021c1c303fe 0xc042028345079a 0x1422040c1050ad2))))) (q (q (q (q (w 0x27419b4035806a 0x18c02b4083837e 0x2160d6852480af 0x7e2012c0410049) (w 0x11840d8408783f6 0x27607780188123 0xdf2050c1050221 0x2ae1af83110c1a)) (q (w 0x2be1bd847906f9 0xeb205bc2a106dd 0xd0c1bd40bb8566 0xba416683a5051a) (w 0x8c1d88212817f 0xf44225804d0442 0x1e408280208187 0x130410e84a08043))) (q (q (w 0x32621e8378818b 0x154c28280b701a1 0x13ac28984f0816f 0x5ba067c4f709ea) (w 0x178a06bc26304ca 0xae403940db8746 0x37e01b801880e7 0xe3a070c11d01e5)) (q (w 0xcc01840e58002 0xce022804e8063 0x20a022c0f1021d 0x10c02c404f8736) (w 0x20e04b815e80b3 0xafa007c03f001d 0x1aa013c103004e 0x1544024403f83f6)))) (q (q (q (w 0x16ac11c80508093 0x15a028c07d0092 0x16d42e040578386 0x25e168835080d7) (w 0x145c2a685470201 0x3ce189839281d7 0x4dc12a83b3092d 0x1aa07ac5c10546)) (q (w 0x7c2e0406b8386 0x39c02f80be803f 0x14ec06880d309c2 0x98c11d80a280bf) (w 0xa240aa8098817f 0x2ba04cc27d0176 0x2be086808b01ba 0x2ee121823302dd))) (q (q (w 0x59a069c0e3084d 0x185c0b340dd8b62 0x25604a809a81ff 0x16e204dc09307f9) (w 0x98405d41018682 0xbac0b740a38146 0x28a05fc0bf0177 0xb72051c25f0746)) (q (w 0x6e40b741078242 0x42e1cd833a8213 0x5ba04dc5a90135 0x92c2ca410d830a) (w 0x7d402480510a96 0x86c259404980fa 0x43e1f084d880a3 0x21612c83070109)))))) (q (q (q (q (q (w 0x14942a081a501b9 0x46e058858f065a 0xfa409c81df02ad 0xc0c0c580c101ba) (w 0x39c076847509e2 0x40d6858f0162 0x38c049818e8183 0x113c01184150786)) (q (w 0x486020827109f2 0x48412a855b097d 0x30602080c1035a 0x302069c41501a5) (w 0x30610c820f041a 0x3742a483090315 0x41404280b101aa 0x30410782190082))) (q (q (w 0x149c25f40858976 0x30625882d703fa 0x10341d88553001d 0x3742a48427004e) (w 0x83c2fb83ef0852 0x3b402080b10432 0x21406040278c0e 0x9c12c811a8183)) (q (w 0x4140208219041e 0x31a060c0c1004f 0x14942c58541034e 0xa6a06ec10504b2) (w 0x10642d4806f0276 0xf1406e83e50a92 0x41430380b101da 0x149c27684f50082)))) (q (q (q (w 0x132416b81fd0002 0x86410780850182 0xc5405f8514810b 0x4342a440bf874a) (w 0x30607380ed0aaa 0x24e20a83c30125 0x39c1be83610181 0x29402086070162)) (q (w 0x12fc08283a5073a 0x48c04f40a5817e 0x124c0538420813f 0x964187838b0a82) (w 0x29404240bf820a 0x216106820f0432 0x9640d1830b0a49 0x17dc30b858e8183))) (q (q (w 0x11741ff809881bb 0x3441d783f9083e 0x10400c4099823a 0x69c07680c6821b) (w 0xc2c292858f0a82 0x37605880dd04b2 0x425882b50971 0x86404280a50976)) (q (w 0xd9a08dc20d041e 0xee42a983d1001e 0x16a42fb8401080e 0x10408280dd017e) (w 0x12fa007c4ed09ea 0x7f4293800f004e 0x29400082af0236 0x8341078219010a))))) (q (q (q (q (w 0x9c430b8532801f 0x9640d180bf087e 0x216082840f045e 0x6bc07680e9018d) (w 0x105422581110226 0x95c1ad84930922 0x110c14a80b8814b 0x2e608281bb0a4a)) (q (w 0xe9416a85970965 0xe540df40bf801e 0x148413882ff089e 0xe6426a84c1035a) (w 0x31c16b85de818f 0xe6416c825501ce 0x136428a855b08ea 0x37600784b2818f))) (q (q (w 0xd7c06b824f0191 0x70c1b484f50b5a 0x9c2089c1f70546 0x1702038c1ad00e2) (w 0x12c4038c071026e 0x46e08b825503ee 0x32c046808f08cd 0x5840ca816f02ca)) (q (w 0xb9c16b81450502 0x7c25d811b0846 0x14e40fb8321008e 0x2fc00080dd0546) (w 0x2e404240dd841a 0x41406080a502e2 0x5140f640858b16 0x13b408980850992)))) (q (q (q (w 0x70c000805306d2 0x7dc10682a304aa 0x133417384ea810b 0x29627882b50562) (w 0x113c011810501a5 0x12c40d6827109f2 0xbe413c40b984aa 0x594065808d011e)) (q (w 0x5840ca816f06c2 0x108c17381450502 0x7c04280a50172 0xa141908047006e) (w 0x12cc15181f70afe 0x405f80dd055e 0x104a007c20d001e 0x127a00fc0a10186))) (q (q (w 0x98c05d4047843a 0x21618a85150ab6 0x182c042801f09b1 0x31402384a301de) (w 0x3ea00fc20d03e6 0xe6406b80ab05ee 0x428a855b08ea 0x87401384aa808f)) (q (w 0x83400f8047021e 0x11a00fc00f0966 0xa040184027810a 0x108c173803182de) (w 0x1c025806b0b9e 0x7dc2bf801b0386 0x3c000801f0386 0xad4038400f841a))))))) (q (q (q (q (q (q (w 0x425d84b90962 0x45c151825503ee 0x35c1d5401f8a72 0x11e16b8201024a) (w 0x8341518539003e 0x12f4007805104d2 0x160c25f401f801e 0x7c10d84b305aa)) (q (w 0x14fc05b848c803f 0x3c406f857e80a3 0x86c106801f0966 0x35a007c00f097a) (w 0xd7c2ad8399049e 0x70c1af83990192 0x1784267401f83ee 0x1c61d282d50b2e))) (q (q (w 0x12d2046c05909b5 0x7dc047c2d10a62 0xb404480f48143 0x23427184df0602) (w 0x7dc00f80a100b2 0xf7200fc0010972 0xb626a841d01e6 0x1364044c25f0ab5)) (q (w 0xb5c26884c1005a 0x114c298849905a2 0x7c26781fb074e 0x2d420b80710002) (w 0x14c007820d06d2 0xb60438108803f 0x1784271835500a1 0xa8c0fb858304aa)))) (q (q (q (w 0x12cc16a80f10386 0x12ec00284b880a3 0x1612a80f1096e 0x33c22c83c30a75) (w 0x96c12f81bd000a 0x45c01b84b504ba 0x415185390afe 0x16640724005897a)) (q (w 0xe8412f82750326 0x14400284b280a7 0x3c106801f097a 0x7e21584b4800b) (w 0x3aa012c0910049 0x38c2fe4051820a 0x144019858b07e6 0x8b2038c2b104fa))) (q (q (w 0x11442fe8107082e 0x204028806f07e6 0x12d2040c2b104fa 0x9424a408d801e) (w 0x14c415783010962 0x22425f402583f6 0xc6c16b84bb004a 0x2340fd83a70a62)) (q (w 0x3c10684b9003e 0x442002c0050002 0x3c41aa81050712 0x36c13a8255097e) (w 0xea4043816f0372 0x12da00fc1fb007e 0x4c25d40098012 0x7c00084b9004b))))) (q (q (q (q (w 0x14e0fd8052807f 0x23400f803f097e 0x161068005097a 0x173c17381250061) (w 0x6c003804b00d6 0x70c29c81f70afe 0x138a003c4b30002 0x3bc25e80270032)) (q (w 0x10410684a50452 0x9d40da802c8033 0x7ec1d0825f00a6 0x89c07780988037) (w 0x12ac27384c9042e 0x80c040401f89da 0x27425484a700e2 0x10a200fc041003e))) (q (q (w 0x107c22e83b102aa 0x89c13e80e10066 0x13ac21784cd042e 0xb5c00f84af09e2) (w 0x14c400582af05a2 0x7ec00084bd074e 0x7e10680190036 0x12a4257842b0049)) (q (w 0x6400d801f0452 0x4007820d000e 0xcfc2864005800a 0xf24295851703ae) (w 0x77c08f804d0796 0x1e405883e90762 0x1e020810501aa 0xb8a007c1a90af9)))) (q (q (q (w 0x1054049804d0046 0x662c9844f07a6 0x13405480d9048d 0x44403a8055022a) (w 0x3fa00dc0ef0072 0x9cc13580a70352 0x15a41ad81110af6 0x140c28b8413089e)) (q (w 0x4141e483d107a6 0x112c0d48272803f 0x16241d884130afa 0x42012c1050222) (w 0x18c0144027822e 0x1041f3402d8192 0xe12018c1050182 0x145c0ea82c50586))) (q (q (w 0x110c20a83d30a56 0x9cc08c844f088a 0xce02081ad0866 0x40198021098d) (w 0x11142958030807f 0x11a40b3403184e6 0x7e082801f0582 0x14033803f0975)) (q (w 0xf0c0c483fc807f 0x137400384de8097 0x401f84c3099e 0x1a2003c1fb03ee) (w 0x116c08c81d50202 0x110c21983d30a56 0x1040d6844f088a 0x13d426684d90b26)))))) (q (q (q (q (q (w 0x1400384f109c6 0x1e0fd81f70002 0x120a01fc01909a9 0x38c04a83df00ca) (w 0x54c1e183af08de 0x47c22784450892 0x10cc2c9805b023a 0xfe01f804d835a)) (q (w 0x7dc029c4bb000a 0xbfc07384ac80ab 0x99407e85710222 0x3e420a846f0722) (w 0x164c063844f0892 0x134c15a83830732 0x16e26a81ad0002 0x18e18e80cd0b0d))) (q (q (w 0xcf42dc80830229 0xa6410f857900e6 0x116c27e806301e2 0x111422184150a0a) (w 0x42698593089e 0x135c031c1ad0082 0x10426a805b00cb 0x7dc00280550c16)) (q (w 0x1e03d84b1000e 0x139419983f50909 0x427684f109de 0x153c01b801880ab) (w 0x105400d84a90386 0x113c1e183db07a6 0x6e00084ed0b26 0x6c1d5809700a9)))) (q (q (q (w 0x13b4278803309a6 0x6200dc2690002 0x1dc2574033800a 0xb3c03b84d880ab) (w 0xcc01b803900aa 0xce00280070036 0xcc026c0410099 0x68c00f4033800a)) (q (w 0x12ea02ac0310352 0xa5c27540338066 0x13ca033c07709ee 0x25c03384f5002e) (w 0x1400d80330756 0xb200dc269000e 0x16a016c35f0386 0xb4029860b0082))) (q (q (w 0x1c0028399012e 0xd40a040338036 0x3c423f803d02da 0x140201ac4ef0032) (w 0x6f4029c575026e 0x6401b81e1022e 0x70c2c984470ada 0x41418035056a)) (q (w 0x135c0318018806b 0x1b40028035009a 0xd601980070036 0x13615a82b709c9) (w 0x7842b1811700a5 0x111c2b68019006e 0x13403681c30b26 0x10403240198002))))) (q (q (q (q (w 0x1401a8019007e 0x12ec019801b000e 0x6e1cc80568033 0x3d200cc0190961) (w 0x13742718033820a 0x4047805909b6 0x14c41688058806b 0xfc01a84de807f)) (q (w 0xe6400d802c806b 0x76a00dc03500da 0x1441f98431002a 0x138c26782b50082) (w 0xa0c168853109ba 0x425c40158002 0xd340db849a805b 0x1042e2403589b6))) (q (q (w 0x17413b403f899e 0x171407784990946 0x114c24c405381a2 0xe9c02980410c16) (w 0xf7401a803f010e 0x14420583f30862 0xb425f8001009a 0x64002801b002a)) (q (w 0x2f40574015800e 0x12d41af81910b4e 0x12ec00a8399012e 0xa6200ac019000e) (w 0x121c2d485b9089a 0xf0c19e840108ba 0x3c429d8529075e 0xe41bb857e8037)))) (q (q (q (w 0x5c278801b006e 0xd604b83ab0002 0x13ac00d85f50021 0x70c000801709e2) (w 0x13d2008c4bd006a 0x4625e8011002e 0x5400882450969 0x4600280070032)) (q (w 0x136201ac3c109a5 0x401a80130782 0x4400a8005097a 0x1341e084d4809b) (w 0x4400a84bd000a 0x1461e084ce809b 0x12ca029c2d10bb6 0x401a801b0082))) (q (q (w 0xd62ab85dc8037 0x104273811d03b6 0x13400d84d500a6 0x1400a84bd0022) (w 0x1e2588019000e 0x4616b83ab0b2d 0xe1c2ca81950411 0x4a417381c50052)) (q (w 0x12dc0fe81c3091e 0x12ca00ac1fd0066 0x1c16b80150042 0x5625a802d097e) (w 0xe278800309dd 0x66009802109ad 0x6427b83f709b1 0x133a001c0010006)))))))) (q (q (q (q (q (w 0xc26e84e10012 0x5400883ab02f6 0xe00381fd0002 0x41400980b30089) (w 0x45c01581628013 0xcfc0e881d9093a 0x154c2948543081a 0x136427f804107f6)) (q (w 0x14c425e80f10012 0x400280030086 0x12ec00382d703fa 0x82402381dc8007) (w 0x12f2004c0490aa2 0x460fe82d70a4e 0xa6419482f504dd 0x10342228487022a))) (q (q (w 0x4429d83af0786 0xb9c01b8551084a 0x1f40fe85270b96 0xdfc004401385ae) (w 0x1f40fe82d70a4e 0x57427240098386 0xb6c170832304de 0xfb414c832708be)) (q (w 0xd640818487022a 0x111422e833d06ae 0x14a42c783c3081a 0x5623f853b075e) (w 0xa1c25380270951 0x4400a80370072 0x2421280010026 0x12d40fe82d70a4e)))) (q (q (q (w 0x12f2004c2d706fe 0xb5c2938011876a 0x1382009c00903fa 0x149c1bf801300a2) (w 0x1400481fd05ae 0xe25d80070006 0x1e278801709dd 0x12f4004c017097d)) (q (w 0x133400b84ca8027 0x138c00b84bc802b 0x7dc00580128033 0x13bc073801c8027) (w 0x13c42698017021a 0x8c0d9401b8002 0x8626c8105004a 0xf2c22285430019))) (q (q (w 0x8427f83af07f6 0xf401284d8801b 0x13da006c00d0082 0x7407884d700aa) (w 0x4c00d800d01ce 0x74073810c8037 0x133426083f70996 0xcc200dc0130036)) (q (w 0x7541f3833f0616 0xfcc1fd85170a86 0x41cf84dd00be 0x138c26184cf0082) (w 0x4e1cf80130036 0xf1c186806f005d 0xacc01d802501c6 0x5c000800709d2))))) (q (q (q (q (w 0x7dc0058015097e 0xec4007847a800f 0x47401d80410866 0x3e08284e509a6) (w 0x12cc01881a9003d 0x4082800f0182 0xf0c2fc809a801f 0x144421c84150812)) (q (w 0x414058847b04b2 0x131c26284c10082 0x4c0038001001e 0x10e417d83e8801f) (w 0x3a401d85c50762 0x13ac006804101da 0x3c27884cd09b2 0x1e00980070002))) (q (q (w 0x7dc00585e10031 0x184025400d85aa 0x27c09a8409015a 0x4740208439086a) (w 0x133c01f827d0566 0x136c27184c309ba 0x4c000800b03f6 0x133a005c007001a)) (q (w 0x2c25e83c10856 0xc0028007001a 0x2e16a8582800f 0xa42006c08b01f5) (w 0x5e40be810b00fe 0x3dc006846504a2 0x74174804f062e 0xb540058269010a)))) (q (q (w 0x11ca006c00b0022 0xec21c84090786 0x10425884b70b8a 0x3400084b90966) (w 0x1400180070016 0x361cf84b48003 0x167a007c0a30969 0xd401f401183f6)) (q (w 0x4426784db0986 0x2c16a800f097a 0x1c0028001001a 0x7cc25e40018006) (w 0xc00080050012 0x180010a7a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2236182 : (runProg 5 (evenMask 217) (s2236182,get4 s2236182 0) p2236182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h11 h12 h16 h20 h27 h28 h44 h58 h59 h64 h79 h92 h122 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u9 := (R u27 (R u12 (R u11 Z515 11) 12) 27)
  have u15 := (R u27 (R u12 (R u11 Z518 11) 12) 27)
  have u3 := (R u27 (R u12 (R u11 Z520 11) 12) 27)
  have u43 := (R u27 (R u12 (R u11 Z522 11) 12) 27)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u107 := (R (R (R Z3971 u15 15) u43 43) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u124 := (R (R (R Z3978 u15 15) u60 60) u79 79)
  have u90 := (R u124 (R u92 (R u84 Z1435 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1438 84) 92) 124)
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u26 := (R (R (R Z3964 u15 15) u79 79) u90 90)
  have u32 := (R (R (R Z3966 u15 15) u79 79) u96 96)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2236182 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R u124 Z2263 124),Z3574,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u92 (R u84 Z1029 84) 92),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3875,(R u92 (R u84 Z1029 84) 92)⟩,⟨(R u32 Z1557 32),Z2811,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u101 Z1938 101),(R Z3210 u122 122),(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨(R u65 Z130 65),Z2344,Z3654,(R u65 Z130 65)⟩,⟨(R u85 Z1109 85),Z2636,Z3949,(R u85 Z1109 85)⟩,⟨Z1729,Z2859,Z1729,Z1729⟩,⟨Z2011,(R u124 Z3296 124),Z2011,Z2011⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z2368,Z3756,(R u26 (R u12 Z475 12) 26)⟩,⟨(R u32 Z1191 32),(R u124 Z2678 124),Z4103,(R u32 Z1191 32)⟩,⟨Z1797,(R u57 Z2926 57),Z1797,Z1797⟩,⟨(R u57 Z2070 57),Z3337,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨(R u26 Z901 26),Z2416,Z3789,(R u26 Z901 26)⟩,⟨(R u85 Z1488 85),Z2767,Z4139,(R u85 Z1488 85)⟩,⟨Z1869,(R u121 Z3137 121),Z1869,Z1869⟩,⟨(R Z2167 u122 122),Z3500,(R Z2167 u122 122),(R Z2167 u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u101 Z2316 101),Z3579,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2565 u58 58),Z3880,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u27 Z1566 27),Z2815,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 Z1960 37),(R (R Z3234 u59 59) u64 64),(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨(R u84 Z177 84),Z2348,Z3665,(R u84 Z177 84)⟩,⟨(R u21 Z1131 21),(R Z2644 u123 123),Z3954,(R u21 Z1131 21)⟩,⟨Z1752,Z2875,Z1752,Z1752⟩,⟨Z2022,(R u124 Z3307 124),Z2022,Z2022⟩⟩,⟨⟨Z503,Z2372,Z3761,Z503⟩,⟨(R u121 Z1280 121),(R u124 (R u84 Z2682 84) 124),Z4110,(R u121 Z1280 121)⟩,⟨(R u107 Z1808 107),(R u121 Z2942 121),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 (R u107 Z2102 107) 121),Z3432,(R u121 (R u107 Z2102 107) 121),(R u121 (R u107 Z2102 107) 121)⟩⟩,⟨⟨(R u84 Z925 84),Z2435,Z3823,(R u84 Z925 84)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z2790,Z4146,(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u101 Z1889 101),Z3158,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R u107 Z2217 107) u123 123),Z3521,(R (R u107 Z2217 107) u123 123),(R (R u107 Z2217 107) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2332,Z3617,(R u1 Z39 1)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2593 u122 122),Z3885,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2838,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64)⟩,⟨(R u37 Z1972 37),(R Z3259 u123 123),(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨(R u65 Z440 65),Z2355,Z3707,(R u65 Z440 65)⟩,⟨(R u21 Z1143 21),Z2648,(R (R Z3969 u15 15) u79 79),(R u21 Z1143 21)⟩,⟨(R Z1760 u97 97),(R Z2885 u64 64),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2030,Z3321,Z2030,Z2030⟩⟩,⟨⟨Z651,Z2377,Z3775,Z651⟩,⟨(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58),(R u124 (R u84 Z2688 84) 124),Z4116,(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58)⟩,⟨Z1831,(R u124 (R (R Z3099 u122 122) u123 123) 124),Z1831,Z1831⟩,⟨Z2135,Z3437,Z2135,Z2135⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u20 20),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3830,(R (R (R Z959 u3 3) u17 17) u20 20)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z2796,Z4153,(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u37 Z1907 37),(R (R Z3184 u58 58) u64 64),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R (R u107 (R Z2222 u75 75) 107) u123 123),Z3545,(R (R u107 (R Z2222 u75 75) 107) u123 123),(R (R u107 (R Z2222 u75 75) 107) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2340,Z3644,(R u65 Z68 65)⟩,⟨(R u21 Z1083 21),(R Z2616 u59 59),Z3907,(R u21 Z1083 21)⟩,⟨Z1723,Z2849,Z1723,Z1723⟩,⟨(R u101 Z1995 101),(R u124 Z3291 124),(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨(R u26 (R u12 Z471 12) 26),Z2362,Z3715,(R u26 (R u12 Z471 12) 26)⟩,⟨(R u85 Z1166 85),Z2674,(R (R Z3974 u15 15) u79 79),(R u85 Z1166 85)⟩,⟨Z1771,Z2910,Z1771,Z1771⟩,⟨Z2051,Z3327,Z2051,Z2051⟩⟩,⟨⟨Z709,Z2390,Z3783,Z709⟩,⟨(R u21 Z1461 21),Z2753,Z4123,(R u21 Z1461 21)⟩,⟨(R Z1844 u44 44),(R u57 Z3112 57),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2142 u58 58),Z3456,(R Z2142 u58 58),(R Z2142 u58 58)⟩⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),Z2487,Z3866,(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1546,(R Z2802 u117 117),Z1546,Z1546⟩,⟨(R u101 Z1933 101),(R Z3205 u122 122),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u107 Z2254 107),Z3568,(R u107 Z2254 107),(R u107 Z2254 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u37 Z2278 37),Z3575,(R u65 Z19 65)⟩,⟨(R u84 Z1038 84),Z2541,Z3876,(R u84 Z1038 84)⟩,⟨(R u32 (R u27 Z1558 27) 32),Z2812,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨(R u101 Z1939 101),Z3211,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R u12 Z156 12),Z2345,Z3656,(R u12 Z156 12)⟩,⟨(R u85 Z1111 85),Z2639,Z3950,(R u85 Z1111 85)⟩,⟨Z1732,Z2863,Z1732,Z1732⟩,⟨Z2016,Z3298,Z2016,Z2016⟩⟩,⟨⟨(R u26 Z478 26),Z2369,Z3758,(R u26 Z478 26)⟩,⟨(R u32 Z1197 32),Z2679,Z4105,(R u32 Z1197 32)⟩,⟨(R u107 Z1799 107),(R u121 Z2939 121),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 (R u107 Z2093 107) 121),Z3339,(R u121 (R u107 Z2093 107) 121),(R u121 (R u107 Z2093 107) 121)⟩⟩,⟨⟨(R u26 Z903 26),(R u107 Z2420 107),Z3792,(R u26 Z903 26)⟩,⟨(R u85 Z1490 85),Z2768,Z4140,(R u85 Z1490 85)⟩,⟨Z1870,(R u121 Z3138 121),Z1870,Z1870⟩,⟨(R Z2169 u122 122),Z3505,(R Z2169 u122 122),(R Z2169 u122 122)⟩⟩⟩,⟨⟨⟨Z35,Z2325,Z3614,Z35⟩,⟨(R u85 Z1060 85),(R Z2588 u122 122),Z3881,(R u85 Z1060 85)⟩,⟨(R u27 Z1571 27),Z2823,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u37 Z1961 37),(R (R Z3236 u59 59) u64 64),(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨(R u84 Z186 84),Z2352,Z3666,(R u84 Z186 84)⟩,⟨(R u21 Z1133 21),(R Z2645 u123 123),Z3957,(R u21 Z1133 21)⟩,⟨Z1753,(R Z2880 u64 64),Z1753,Z1753⟩,⟨Z2025,(R Z3314 u96 96),Z2025,Z2025⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z2373,Z3762,(R (R Z506 u76 76) u90 90)⟩,⟨(R (R (R Z1282 u81 81) u90 90) u91 91),(R u84 Z2683 84),Z4112,(R (R (R Z1282 u81 81) u90 90) u91 91)⟩,⟨(R u107 Z1811 107),(R u121 Z2944 121),(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨(R u121 (R u107 Z2106 107) 121),Z3433,(R u121 (R u107 Z2106 107) 121),(R u121 (R u107 Z2106 107) 121)⟩⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R Z2456 u44 44) u64 64),Z3826,(R (R Z934 u81 81) u90 90)⟩,⟨(R u32 Z1504 32),Z2793,Z4147,(R u32 Z1504 32)⟩,⟨(R u101 Z1891 101),(R (R Z3179 u58 58) u64 64),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R u107 (R Z2219 u75 75) 107) u123 123),Z3524,(R (R u107 (R Z2219 u75 75) 107) u123 123),(R (R u107 (R Z2219 u75 75) 107) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2333,Z3618,(R u1 Z43 1)⟩,⟨(R u21 Z1077 21),Z2594,Z3886,(R u21 Z1077 21)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2839,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64)⟩,⟨(R u101 Z1985 101),(R Z3260 u123 123),(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨(R u65 Z441 65),Z2358,Z3708,(R u65 Z441 65)⟩,⟨Z1154,Z2650,(R (R Z3970 u15 15) u79 79),Z1154⟩,⟨(R Z1761 u97 97),Z2887,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2031,Z3322,Z2031,Z2031⟩⟩,⟨⟨Z671,Z2379,Z3776,Z671⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R u124 Z2690 124),Z4117,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z1834,Z3105,Z1834,Z1834⟩,⟨(R (R Z2138 u44 44) u58 58),Z3439,(R (R Z2138 u44 44) u58 58),(R (R Z2138 u44 44) u58 58)⟩⟩,⟨⟨(R u84 Z969 84),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3832,(R u84 Z969 84)⟩,⟨(R u32 Z1515 32),Z2797,Z4163,(R u32 Z1515 32)⟩,⟨(R u37 Z1910 37),Z3186,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u107 Z2250 107),Z3563,(R u107 Z2250 107),(R u107 Z2250 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2341,Z3651,(R u65 Z70 65)⟩,⟨(R u21 Z1085 21),(R Z2619 u59 59),Z3910,(R u21 Z1085 21)⟩,⟨Z1725,Z2850,Z1725,Z1725⟩,⟨(R u101 Z1996 101),Z3292,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R u12 Z472 12),Z2365,Z3746,(R u12 Z472 12)⟩,⟨(R u85 Z1168 85),(R u124 Z2675 124),(R (R Z3977 u15 15) u79 79),(R u85 Z1168 85)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u43 43),Z2911,(R (R (R Z1787 u3 3) u33 33) u43 43),(R (R (R Z1787 u3 3) u33 33) u43 43)⟩,⟨Z2052,Z3328,Z2052,Z2052⟩⟩,⟨⟨Z722,(R u107 Z2409 107),Z3784,Z722⟩,⟨(R u21 Z1467 21),Z2764,Z4133,(R u21 Z1467 21)⟩,⟨Z1848,(R u57 Z3117 57),Z1848,Z1848⟩,⟨(R (R Z2143 u44 44) u58 58),Z3458,(R (R Z2143 u44 44) u58 58),(R (R Z2143 u44 44) u58 58)⟩⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),Z2488,Z3868,(R u92 (R u84 Z1020 84) 92)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z2803 u117 117),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u101 Z1934 101),(R Z3206 u122 122),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u124 (R u107 Z2255 107) 124),Z3569,(R u124 (R u107 Z2255 107) 124),(R u124 (R u107 Z2255 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u37 Z2296 37),Z3577,(R u65 Z21 65)⟩,⟨(R u21 Z1044 21),(R Z2562 u58 58),Z3878,(R u21 Z1044 21)⟩,⟨(R u32 (R u27 Z1560 27) 32),Z2813,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z1958,(R (R Z3232 u59 59) u64 64),Z1958,Z1958⟩⟩,⟨⟨(R u12 Z159 12),Z2346,Z3661,(R u12 Z159 12)⟩,⟨Z1129,(R Z2641 u123 123),Z3952,Z1129⟩,⟨Z1749,Z2869,Z1749,Z1749⟩,⟨Z2019,(R u124 Z3301 124),Z2019,Z2019⟩⟩,⟨⟨(R u26 Z479 26),Z2370,Z3759,(R u26 Z479 26)⟩,⟨(R u32 Z1202 32),(R u84 Z2680 84),Z4106,(R u32 Z1202 32)⟩,⟨(R u107 Z1800 107),(R u121 Z2940 121),(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨(R u121 Z2096 121),Z3341,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R u107 Z2425 107),Z3810,(R (R Z906 u17 17) u20 20)⟩,⟨(R u85 Z1493 85),(R Z2776 u53 53),Z4141,(R u85 Z1493 85)⟩,⟨(R u37 Z1875 37),(R u121 Z3143 121),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u107 Z2198 107),Z3517,(R u107 Z2198 107),(R u107 Z2198 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2329,Z3615,(R u1 Z36 1)⟩,⟨(R u85 Z1062 85),(R Z2589 u122 122),Z3882,(R u85 Z1062 85)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z2824,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u37 Z1969 37),Z3245,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z2353,Z3668,(R (R Z352 u69 69) u79 79)⟩,⟨(R u21 Z1141 21),(R Z2646 u123 123),Z3959,(R u21 Z1141 21)⟩,⟨Z1755,(R Z2881 u64 64),Z1755,Z1755⟩,⟨Z2028,Z3317,Z2028,Z2028⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z2374,Z3763,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u26 Z1305 26),(R u124 Z2684 124),Z4113,(R u26 Z1305 26)⟩,⟨(R Z1814 u97 97),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u121 Z2109 121),Z3434,(R u121 Z2109 121),(R u121 Z2109 121)⟩⟩,⟨⟨Z936,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3827,Z936⟩,⟨(R u32 (R u26 Z1511 26) 32),Z2794,Z4150,(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u101 Z1895 101),(R (R Z3180 u58 58) u64 64),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R u107 (R Z2220 u75 75) 107) u123 123),Z3525,(R (R u107 (R Z2220 u75 75) 107) u123 123),(R (R u107 (R Z2220 u75 75) 107) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2335,Z3619,(R u1 Z45 1)⟩,⟨(R u21 Z1078 21),Z2601,(R (R Z3897 u15 15) u79 79),(R u21 Z1078 21)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2840,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩,⟨(R u101 Z1986 101),(R Z3262 u123 123),(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨(R u65 Z449 65),Z2359,Z3712,(R u65 Z449 65)⟩,⟨(R u85 Z1157 85),Z2653,(R (R Z3972 u15 15) u79 79),(R u85 Z1157 85)⟩,⟨(R Z1763 u97 97),Z2893,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2045,Z3323,Z2045,Z2045⟩⟩,⟨⟨(R Z694 u16 16),Z2382,Z3778,(R Z694 u16 16)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u58 58),(R u124 (R u84 Z2691 84) 124),Z4120,(R (R (R u26 Z1314 26) u28 28) u58 58)⟩,⟨(R Z1839 u44 44),(R u57 Z3106 57),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2140 u44 44) u58 58),Z3445,(R (R Z2140 u44 44) u58 58),(R (R Z2140 u44 44) u58 58)⟩⟩,⟨⟨(R u84 Z972 84),Z2482,Z3854,(R u84 Z972 84)⟩,⟨(R u26 Z1519 26),Z2798,Z4164,(R u26 Z1519 26)⟩,⟨(R u37 Z1913 37),Z3198,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u107 Z2251 107),Z3564,(R u107 Z2251 107),(R u107 Z2251 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2342,Z3652,(R u65 Z71 65)⟩,⟨(R u85 Z1104 85),Z2626,Z3917,(R u85 Z1104 85)⟩,⟨Z1726,(R Z2855 u117 117),Z1726,Z1726⟩,⟨(R u101 Z1998 101),Z3293,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨(R u26 (R u12 Z473 12) 26),Z2366,Z3747,(R u26 (R u12 Z473 12) 26)⟩,⟨(R u85 Z1170 85),Z2676,(R (R Z3979 u15 15) u79 79),(R u85 Z1170 85)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u43 43),(R u57 Z2923 57),(R (R (R Z1791 u3 3) u33 33) u43 43),(R (R (R Z1791 u3 3) u33 33) u43 43)⟩,⟨Z2055,Z3331,Z2055,Z2055⟩⟩,⟨⟨Z818,(R u107 Z2413 107),Z3786,Z818⟩,⟨(R u85 Z1475 85),Z2765,Z4134,(R u85 Z1475 85)⟩,⟨Z1865,(R u57 Z3118 57),Z1865,Z1865⟩,⟨(R Z2164 u122 122),Z3488,(R Z2164 u122 122),(R Z2164 u122 122)⟩⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),(R u57 Z2490 57),Z3873,(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1553,(R Z2804 u117 117),Z1553,Z1553⟩,⟨(R u101 Z1936 101),(R Z3207 u122 122),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u124 (R u107 Z2257 107) 124),Z3570,(R u124 (R u107 Z2257 107) 124),(R u124 (R u107 Z2257 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u101 Z2304 101),Z3578,(R u65 Z25 65)⟩,⟨(R u21 Z1050 21),(R Z2563 u58 58),Z3879,(R u21 Z1050 21)⟩,⟨(R u32 Z1562 32),Z2814,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u37 Z1959 37),(R (R Z3233 u59 59) u64 64),(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),Z2347,Z3663,(R (R Z164 u3 3) u20 20)⟩,⟨(R u21 Z1130 21),(R Z2642 u123 123),Z3953,(R u21 Z1130 21)⟩,⟨Z1750,Z2872,Z1750,Z1750⟩,⟨Z2020,(R u124 Z3302 124),Z2020,Z2020⟩⟩,⟨⟨Z492,Z2371,Z3760,Z492⟩,⟨(R Z1205 u20 20),(R u124 Z2681 124),Z4107,(R Z1205 u20 20)⟩,⟨Z1801,(R u121 Z2941 121),Z1801,Z1801⟩,⟨(R u121 Z2100 121),Z3351,(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩,⟨⟨(R u84 Z922 84),(R Z2432 u79 79),Z3816,(R u84 Z922 84)⟩,⟨Z1500,(R Z2777 u53 53),Z4144,Z1500⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3144 121),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,⟨(R u107 Z2201 107),Z3519,(R u107 Z2201 107),(R u107 Z2201 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2330,Z3616,(R u1 Z38 1)⟩,⟨(R u85 Z1066 85),(R Z2591 u122 122),Z3883,(R u85 Z1066 85)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2826,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨(R u37 Z1970 37),(R Z3258 u123 123),(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨Z402,Z2354,Z3670,Z402⟩,⟨(R u21 Z1142 21),Z2647,Z3960,(R u21 Z1142 21)⟩,⟨Z1758,(R Z2884 u64 64),Z1758,Z1758⟩,⟨Z2029,Z3318,Z2029,Z2029⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u15 15),Z2375,Z3764,(R (R (R Z644 u5 5) u9 9) u15 15)⟩,⟨(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58),(R u124 Z2687 124),Z4115,(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58)⟩,⟨Z1818,(R u124 (R u92 Z3097 92) 124),Z1818,Z1818⟩,⟨Z2117,Z3436,Z2117,Z2117⟩⟩,⟨⟨(R u27 Z954 27),(R (R Z2459 u16 16) u64 64),Z3829,(R u27 Z954 27)⟩,⟨(R u32 (R u26 Z1512 26) 32),Z2795,Z4152,(R u32 (R u26 Z1512 26) 32)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3181 u58 58) u64 64),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,⟨(R (R u107 (R Z2221 u75 75) 107) u123 123),Z3540,(R (R u107 (R Z2221 u75 75) 107) u123 123),(R (R u107 (R Z2221 u75 75) 107) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2336,Z3620,(R u65 Z65 65)⟩,⟨(R u21 Z1080 21),(R Z2615 u59 59),Z3906,(R u21 Z1080 21)⟩,⟨Z1712,Z2841,Z1712,Z1712⟩,⟨(R u101 Z1987 101),(R Z3263 u123 123),(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩,⟨⟨Z459,Z2361,Z3713,Z459⟩,⟨(R u85 Z1159 85),Z2659,(R (R Z3973 u15 15) u79 79),(R u85 Z1159 85)⟩,⟨Z1765,Z2907,Z1765,Z1765⟩,⟨Z2046,Z3325,Z2046,Z2046⟩⟩,⟨⟨(R Z697 u16 16),Z2385,Z3780,(R Z697 u16 16)⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R u124 (R u84 Z2693 84) 124),Z4122,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59)⟩,⟨(R Z1843 u44 44),(R u57 Z3111 57),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R Z2141 u44 44) u58 58),Z3446,(R (R Z2141 u44 44) u58 58),(R (R Z2141 u44 44) u58 58)⟩⟩,⟨⟨Z981,Z2484,Z3861,Z981⟩,⟨Z1536,Z2799,Z4167,Z1536⟩,⟨(R u101 Z1932 101),Z3199,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u124 (R u107 Z2252 107) 124),Z3566,(R u124 (R u107 Z2252 107) 124),(R u124 (R u107 Z2252 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2343,Z3653,(R u65 Z118 65)⟩,⟨(R u85 Z1106 85),Z2630,(R (R Z3940 u15 15) u79 79),(R u85 Z1106 85)⟩,⟨Z1727,(R Z2856 u117 117),Z1727,Z1727⟩,⟨(R u101 Z2000 101),(R u124 Z3295 124),(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩,⟨⟨(R u12 Z474 12),Z2367,Z3749,(R u12 Z474 12)⟩,⟨Z1182,(R u84 Z2677 84),(R (R Z3980 u15 15) u79 79),Z1182⟩,⟨(R u107 Z1796 107),(R u57 Z2924 57),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2058,Z3333,Z2058,Z2058⟩⟩,⟨⟨Z883,(R u107 Z2414 107),Z3787,Z883⟩,⟨(R u85 Z1484 85),Z2766,Z4137,(R u85 Z1484 85)⟩,⟨Z1868,(R u121 Z3132 121),Z1868,Z1868⟩,⟨(R Z2166 u122 122),Z3495,(R Z2166 u122 122),(R Z2166 u122 122)⟩⟩,⟨⟨(R u92 (R u84 Z1026 84) 92),(R u121 Z2516 121),Z3874,(R u92 (R u84 Z1026 84) 92)⟩,⟨(R u32 (R u27 Z1554 27) 32),Z2806,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨(R u101 Z1937 101),(R Z3209 u122 122),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2260,Z3572,Z2260,Z2260⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2236182 ok2236182)
