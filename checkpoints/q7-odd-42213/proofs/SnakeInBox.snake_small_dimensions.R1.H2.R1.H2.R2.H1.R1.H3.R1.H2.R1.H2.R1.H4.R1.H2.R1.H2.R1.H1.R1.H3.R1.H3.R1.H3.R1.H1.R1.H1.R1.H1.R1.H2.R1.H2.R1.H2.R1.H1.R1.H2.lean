import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506553) (lf 57349) (lf 57349)) (lf 92919941079177) (lf 1794243) (lf 1049465172316979368)) (node (node (lf 110512261111941) (lf 125354929586206) (lf 110512261111941) (lf 110512261111941)) (lf 4362477613) (lf 5704933395) (lf 1135043460841767092)) (node (node (lf 117108525670547) (lf 12080472116) (lf 117108525670547) (lf 117108525670547)) (lf 106115557138605) (lf 123709890928845) (lf 3178761)) (node (node (lf 846763051944411276) (lf 123159530176596) (lf 846763051944411276) (lf 846763051944411276)) (lf 125907840344261) (lf 141302345490641) (lf 3162443))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (lf 1925293) (lf 15906480269) (lf 68726792429613)) (node (node (lf 112710479093893) (lf 1597603) (lf 112710479093893) (lf 112710479093893)) (lf 1482805) (lf 52232641372183) (lf 1711436586065690684)) (node (node (lf 10256632915856606773254) (lf 16643981366) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 69823350956063) (lf 53332690034775) (lf 3326241)) (node (node (lf 999886538786652302) (lf 125359358771296) (lf 999886538786652302) (lf 999886538786652302)) (lf 56630687883271) (lf 59930162274341) (lf 3473751))) (node (node (node (lf 1105927) (lf 138548129792016) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 16040714439) (lf 1144045712696983726)) (node (node (lf 927837191354310790) (lf 16643981347) (lf 927837191354310790) (lf 927837191354310790)) (lf 4362526773) (lf 123709622509781) (lf 140754603065534)) (node (node (lf 118757323341960) (lf 13422362691) (lf 118757323341960) (lf 118757323341960)) (lf 1581121) (lf 105785658228184424664121374) (lf 3473717)) (node (node (lf 319523) (lf 139653412798566) (lf 319523) (lf 319523)) (lf 44535120453701) (lf 131407277777095) (lf 3228003))) (node (node (node (lf 13356032135) (lf 126454307012636) (lf 13356032135) (lf 13356032135)) (lf 7449468967) (lf 6510223377) (lf 1007699)) (node (node (lf 10134659219) (lf 15436415078) (lf 10134659219) (lf 10134659219)) (lf 68723570860085) (lf 16711950553) (lf 1157563659344150720)) (node (node (lf 981886983952629915) (lf 16644595832) (lf 981886983952629915) (lf 981886983952629915)) (lf 581699) (lf 140202699579551) (lf 3522881)) (node (lf 125906229502117) (lf 128107668906121) (lf 8121032805) (lf 3375473)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (lf 97318121808009) (lf 5436448837) (lf 909419)) (node (node (lf 13490266249) (lf 136350046027806) (lf 13490266249) (lf 13490266249)) (lf 106114751783081) (lf 186922681647172) (lf 17249018073)) (node (node (lf 12147925125) (lf 139650057355316) (lf 12147925125) (lf 12147925125)) (lf 139101174472877) (lf 123709890863261) (lf 3522835)) (node (node (lf 990895282651824268) (lf 15772319828) (lf 990895282651824268) (lf 990895282651824268)) (lf 117111747289221) (lf 9445746397716005191888) (lf 3293515))) (node (node (node (lf 78582687194285503361908741) (lf 10939924496) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1532067) (lf 7449747535) (lf 1957999)) (node (node (lf 1171471) (lf 14228414548) (lf 1171471) (lf 1171471)) (lf 3557072917) (lf 1540282755446259734) (lf 1153060608667254972)) (node (node (lf 14429708439) (lf 13087801408) (lf 14429708439) (lf 14429708439)) (lf 69823216672815) (lf 69825498701911) (lf 3211559)) (node (node (lf 18144022470673) (lf 136354475212896) (lf 18144022470673) (lf 18144022470673)) (lf 118211393167559) (lf 13134568224772871192612) (lf 3391835))) (node (node (node (lf 2617434119) (lf 10940022812) (lf 2617434119) (lf 2617434119)) (lf 12684992677) (lf 16040714383) (lf 7449976913)) (node (node (lf 97316511015049) (lf 17046683683) (lf 97316511015049) (lf 97316511015049)) (lf 171528109342772) (lf 123709622509769) (lf 141304359002361)) (node (node (lf 17044376608787) (lf 14362001475) (lf 17044376608787) (lf 17044376608787)) (lf 11806208975238779502624) (lf 123710025195679) (lf 3424567)) (node (node (lf 1368227) (lf 16913358972) (lf 1368227) (lf 1368227)) (lf 99135754491495030974873608) (lf 130857454854342) (lf 3391845))) (node (node (node (lf 1188959098322862084) (lf 139648446742556) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11879702671) (lf 123709085556937) (lf 679987)) (node (node (lf 1220629) (lf 16912810108) (lf 1220629) (lf 1220629)) (lf 68723839311917) (lf 8255168603) (lf 3227907)) (node (node (lf 18143888236565) (lf 17047249022) (lf 18143888236565) (lf 18143888236565)) (lf 1630403) (lf 9371954918371161129118) (lf 3342661)) (node (lf 8412526040113556504708) (lf 8560262138234951729288) (lf 136904835916005) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (lf 1044931881915957412) (lf 14832771277) (lf 1958123)) (node (node (lf 24740957921293) (lf 1376419) (lf 24740957921293) (lf 24740957921293)) (lf 97318390276241) (lf 1531270608053633044) (lf 8523849851)) (node (node (lf 117108525670533) (lf 13422362678) (lf 117108525670533) (lf 117108525670533)) (lf 139100905971869) (lf 139103053717661) (lf 3227927)) (node (node (lf 52231030448159) (lf 123159664394326) (lf 52231030448159) (lf 52231030448159)) (lf 1630279) (lf 1153045214430691536) (lf 3391829))) (node (node (node (lf 13221568645) (lf 105562780467216) (lf 13221568645) (lf 13221568645)) (lf 3288703013) (lf 7449862223) (lf 8523735119)) (node (node (lf 87420906365063) (lf 15033720928) (lf 87420906365063) (lf 87420906365063)) (lf 12685058197) (lf 119311441649815) (lf 1720444884832075838)) (node (node (lf 963857191810515078) (lf 123158187999296) (lf 963857191810515078) (lf 963857191810515078)) (lf 106115691307167) (lf 69825498701855) (lf 3244331)) (node (node (lf 53330676293663) (lf 15301697636) (lf 53330676293663) (lf 53330676293663)) (lf 127007083520135) (lf 61029942616135) (lf 3318163))) (node (node (node (lf 10134560903) (lf 105563585773596) (lf 10134560903) (lf 10134560903)) (lf 15906349229) (lf 5436465225) (lf 7315726385)) (node (node (lf 936828446616682632) (lf 12886278208) (lf 936828446616682632) (lf 936828446616682632)) (lf 94905178124558541550665754) (lf 14564384969) (lf 141304358969537)) (node (node (lf 10404369013426501148690) (lf 15301640259) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 141300197728433) (lf 140202833862863) (lf 3227961)) (node (node (lf 10773132750418740527108) (lf 139654620758136) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 128107132035271) (lf 130857387475110) (lf 3539301))) (node (node (node (lf 11342520455) (lf 10603642910) (lf 11342520455) (lf 11342520455)) (lf 16040452263) (lf 1008921229322191048) (lf 2040021)) (node (node (lf 46731190509573) (lf 12080144436) (lf 46731190509573) (lf 46731190509573)) (lf 68723570810909) (lf 14967070875) (lf 3350935)) (node (node (lf 10478020867438799962132) (lf 125357748158536) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 55531042054213) (lf 193520556818512) (lf 3293511)) (node (lf 56628540137479) (lf 12175328519692063703106) (lf 136904835915945) (lf 3424627)))) (node (node (node (node (lf 873787397950718084) (lf 3383707) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736881380318609442) (lf 15906480325) (lf 7315693613)) (node (node (lf 95117487743109) (lf 1335350) (lf 95117487743109) (lf 95117487743109)) (lf 3691421747) (lf 121510330671253) (lf 8523833403)) (node (node (lf 30238650327047) (lf 15301640246) (lf 30238650327047) (lf 30238650327047)) (lf 69823350956091) (lf 9298167940976811278492) (lf 3522845)) (node (node (lf 87421577519247) (lf 15772336214) (lf 87421577519247) (lf 87421577519247)) (lf 47833655336967) (lf 59930162520133) (lf 3539285))) (node (node (node (lf 11074183301) (lf 117657408552976) (lf 11074183301) (lf 11074183301)) (lf 3020201997) (lf 14966989007) (lf 110621361574202983892762670)) (node (node (lf 96217938911367) (lf 15436374118) (lf 96217938911367) (lf 96217938911367)) (lf 3691307031) (lf 122060287959190) (lf 141304358887647)) (node (node (lf 14563844233) (lf 15772155968) (lf 14563844233) (lf 14563844233)) (lf 140200551768223) (lf 69825364418639) (lf 3506477)) (node (node (lf 53330676293649) (lf 139653278580836) (lf 53330676293649) (lf 53330676293649)) (lf 7896134315035445444742) (lf 13208364209916567371846) (lf 3473761))) (node (node (node (lf 11208351879) (lf 116558702215196) (lf 11208351879) (lf 11208351879)) (lf 3288719399) (lf 6510223437) (lf 1657385143260282928)) (node (node (lf 1204243) (lf 14228455508) (lf 1204243) (lf 1204243)) (lf 104466222637210) (lf 14564368585) (lf 141304224555201)) (node (node (lf 102814874558611) (lf 1925187) (lf 102814874558611) (lf 102814874558611)) (lf 140750441922736) (lf 122610245099679) (lf 3350935)) (node (lf 99517145063557) (lf 114912455598217) (lf 57731273498697) (lf 3457383))) (node (node (node (lf 92918464454789) (lf 109961766567966) (lf 92918464454789) (lf 92918464454789)) (lf 8781505959783715618958) (lf 1008921229322158224) (lf 2072757)) (node (node (lf 10537312403) (lf 117659824472116) (lf 10537312403) (lf 10537312403)) (lf 106115557187741) (lf 123709890977949) (lf 3482023)) (node (node (lf 103914386186389) (lf 136352864600136) (lf 103914386186389) (lf 103914386186389)) (lf 55531042021381) (lf 1585320401457250336) (lf 3424585)) (node (lf 127004935774343) (lf 1925325) (lf 128108474212521) (lf 3408249))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 155653) (lf 155653)) (lf 97318121824393) (lf 1925339) (lf 1117020815994978472)) (node (node (lf 11342585993) (lf 126454441230366) (lf 11342585993) (lf 11342585993)) (lf 3288702993) (lf 6107619411) (lf 2039929)) (node (node (lf 10537312389) (lf 15772057652) (lf 10537312389) (lf 10537312389)) (lf 106115557138589) (lf 139103322218709) (lf 3211529)) (node (node (lf 990878240020267148) (lf 125358553464916) (lf 990878240020267148) (lf 990878240020267148)) (lf 112713432342661) (lf 123709890961617) (lf 3195211))) (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (lf 1433763) (lf 1695823) (lf 139104127393965)) (node (node (lf 112711552966797) (lf 13422362659) (lf 112711552966797) (lf 112711552966797)) (lf 33538661834773) (lf 1540282755446358086) (lf 208915598884924)) (node (node (lf 10671546515) (lf 16912449590) (lf 10671546515) (lf 10671546515)) (lf 69823216705591) (lf 69825498701915) (lf 3178789)) (node (node (lf 999903581552459926) (lf 126458870415456) (lf 999903581552459926) (lf 999903581552459926)) (lf 98530627489893313900199942) (lf 13134568226422340206660) (lf 3490135))) (node (node (node (lf 1543577607) (lf 139647641436176) (lf 1543577607) (lf 1543577607)) (lf 12685025453) (lf 13893165199) (lf 1076488969238724782)) (node (node (lf 1187857) (lf 16644333688) (lf 1187857) (lf 1187857)) (lf 8120623157) (lf 119311441764553) (lf 140754602934462)) (node (node (lf 14496743560) (lf 13423370312) (lf 14496743560) (lf 14496743560)) (lf 35738356260913) (lf 105785658223678075989245982) (lf 3506485)) (node (node (lf 417827) (lf 16643981419) (lf 417827) (lf 417827)) (lf 57729259987013) (lf 131407277777063) (lf 3309923))) (node (node (node (lf 1122313) (lf 15771861020) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 123709085573321) (lf 1007667)) (node (node (lf 10403094675) (lf 1376363) (lf 10403094675) (lf 10403094675)) (lf 68723570860061) (lf 16711885001) (lf 3162371)) (node (node (lf 981886983818403986) (lf 16912449603) (lf 981886983818403986) (lf 981886983818403986)) (lf 680003) (lf 140202699514015) (lf 3547567)) (node (lf 125906229436549) (lf 8560262142083443769540) (lf 7047258185) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (lf 128104984289445) (lf 7315529805) (lf 876643)) (node (node (lf 7379454313395251101828) (lf 138549069316126) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 97318524493969) (lf 1531270608053633044) (lf 16712016089)) (node (node (lf 14295408773) (lf 12885426230) (lf 14295408773) (lf 14295408773)) (lf 139101174472861) (lf 139103322218653) (lf 3178773)) (node (node (lf 1302559) (lf 136353669906516) (lf 1302559) (lf 1302559)) (lf 7822338331541218279556) (lf 1013431976714764496) (lf 3342667))) (node (node (node (lf 9463472261) (lf 11275468816) (lf 9463472261) (lf 9463472261)) (lf 1925307) (lf 6375989319) (lf 8523735143)) (node (node (lf 17043571204103) (lf 14362001443) (lf 17043571204103) (lf 17043571204103)) (lf 33538661720085) (lf 12617996332616565440534) (lf 2089087)) (node (node (lf 14429642887) (lf 109964048269376) (lf 14429642887) (lf 14429642887)) (lf 69823216672799) (lf 53332690001951) (lf 3227943)) (node (node (lf 35736342749213) (lf 138553498501216) (lf 35736342749213) (lf 35736342749213)) (lf 127007486189767) (lf 13134568226422339960868) (lf 3440987))) (node (node (node (lf 4764917767) (lf 11275567132) (lf 4764917767) (lf 4764917767)) (lf 11611185293) (lf 8781650092566125265038) (lf 7449944145)) (node (node (lf 114908697059465) (lf 17046986878) (lf 114908697059465) (lf 114908697059465)) (lf 1531963) (lf 136904298930391) (lf 141304359002337)) (node (node (lf 32437673631771) (lf 14362894422) (lf 32437673631771) (lf 32437673631771)) (lf 106115691421873) (lf 123710025162959) (lf 3473719)) (node (node (lf 1351717) (lf 17046683755) (lf 1351717) (lf 1351717)) (lf 12101532526851584983048) (lf 130857454854310) (lf 3424613))) (node (node (node (lf 9731907719) (lf 10940039198) (lf 9731907719) (lf 9731907719)) (lf 16040468655) (lf 114912724066449) (lf 1666398938913718322)) (node (node (lf 46731190509587) (lf 17047027838) (lf 46731190509587) (lf 46731190509587)) (lf 68723839311901) (lf 12765696389844703002650) (lf 3252619)) (node (node (lf 33537319477275) (lf 116561655005256) (lf 33537319477275) (lf 33537319477275)) (lf 1613893) (lf 9371950412022486253726) (lf 3162439)) (node (lf 1368103) (lf 8560262142083443769480) (lf 128108608659657) (lf 3506545)))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (lf 1044928033423917192) (lf 15906513101) (lf 1941613)) (node (node (lf 42333143965709) (lf 12080021539) (lf 42333143965709) (lf 42333143965709)) (lf 106114751766673) (lf 186922681532436) (lf 8389615707)) (node (node (lf 7822230220957683957892) (lf 14227767350) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 9298023808194401697964) (lf 139103053652125) (lf 3277083)) (node (node (lf 34636696870935) (lf 125358687682646) (lf 34636696870935) (lf 34636696870935)) (lf 47834058006599) (lf 6913040483) (lf 3424597))) (node (node (node (lf 10000375941) (lf 13087408144) (lf 10000375941) (lf 10000375941)) (lf 4094042157) (lf 7449731087) (lf 8523735087)) (node (node (lf 96216999387271) (lf 15301640227) (lf 96216999387271) (lf 96216999387271)) (lf 103366241058964) (lf 122609976533143) (lf 1720444884831944766)) (node (node (lf 10134659209) (lf 125357211287616) (lf 10134659209) (lf 10134659209)) (lf 140200686117039) (lf 69825364451415) (lf 3309867)) (node (node (lf 35736342732817) (lf 15772450916) (lf 35736342732817) (lf 35736342732817)) (lf 127008023109831) (lf 57731273252903) (lf 3375457))) (node (node (node (lf 11208302727) (lf 10469531676) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 6510223439) (lf 7315529777)) (node (node (lf 936845489248256140) (lf 1376323) (lf 936845489248256140) (lf 936845489248256140)) (lf 12819341499) (lf 16711885015) (lf 141304358772929)) (node (node (lf 87421711769747) (lf 15302418532) (lf 87421711769747) (lf 87421711769747)) (lf 106115624304816) (lf 123710025097375) (lf 3391803)) (node (node (lf 10773348923200854310916) (lf 139654889193596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 128107668906183) (lf 1908841) (lf 3359079))) (node (node (node (lf 13490004103) (lf 105563719991326) (lf 13490004103) (lf 13490004103)) (lf 12819226767) (lf 8265082710607389065360) (lf 2039989)) (node (node (lf 46732801187861) (lf 13087703092) (lf 46732801187861) (lf 46732801187861)) (lf 68723570745373) (lf 122060556427418) (lf 3391749)) (node (node (lf 10478020865789331144716) (lf 126457259802696) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 46734143692805) (lf 1585320401457250336) (lf 3342663)) (node (lf 10846928735012479320070) (lf 1695949) (lf 128108608430249) (lf 3506547)))) (node (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (lf 1433773) (lf 13758931085) (lf 8389501005)) (node (node (lf 95118293082253) (lf 12885426211) (lf 95118293082253) (lf 95118293082253)) (lf 3557187603) (lf 14832803989) (lf 2072701)) (node (node (lf 47830836371463) (lf 15435874358) (lf 47830836371463) (lf 47830836371463)) (lf 35738356211743) (lf 9298154428528259072156) (lf 3408159)) (node (node (lf 105014032031895) (lf 136353804124246) (lf 105014032031895) (lf 105014032031895)) (lf 56629748359175) (lf 59930162520101) (lf 3359063))) (node (node (node (lf 13221666949) (lf 125353990062096) (lf 13221666949) (lf 13221666949)) (lf 7315234853) (lf 16040730831) (lf 140203773452495)) (node (node (lf 113810124955783) (lf 1925155) (lf 113810124955783) (lf 113810124955783)) (lf 34638307680279) (lf 118761685827734) (lf 141304358887615)) (node (node (lf 10067542152) (lf 136352327729216) (lf 10067542152) (lf 10067542152)) (lf 864796144299262110) (lf 52232641437727) (lf 3211569)) (node (node (lf 10625612834976808796176) (lf 15772467302) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 8486430125394151096454) (lf 13208364209916567371814) (lf 3490145))) (node (node (node (lf 13355835527) (lf 117658213859356) (lf 13355835527) (lf 13355835527)) (lf 4228259887) (lf 6510223433) (lf 1657385142991847472)) (node (node (lf 1543675923) (lf 14362673238) (lf 1543675923) (lf 1543675923)) (lf 1548349) (lf 16711885013) (lf 141303956119745)) (node (node (lf 120407060603027) (lf 1597547) (lf 120407060603027) (lf 120407060603027)) (lf 140750441906352) (lf 140202699612319) (lf 3375425)) (node (lf 125906229469349) (lf 128107668906181) (lf 8121032807) (lf 3506535))) (node (node (node (lf 110510650499205) (lf 116558836432926) (lf 110510650499205) (lf 110510650499205)) (lf 1450033) (lf 1008921229187940496) (lf 1876181)) (node (node (lf 12147925139) (lf 123157382692916) (lf 12147925139) (lf 12147925139)) (lf 139101174472891) (lf 139103053766869) (lf 3514795)) (node (node (lf 121506572230797) (lf 138551887888456) (lf 121506572230797) (lf 121506572230797)) (lf 97926681079912863791333380) (lf 193520556703776) (lf 3457353)) (node (lf 783718705347707014) (lf 1695939) (lf 136904835670185) (lf 3424633))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104984289447) (lf 1053962173398220994) (lf 1925227)) (node (node (lf 13490069641) (lf 10604077086) (lf 13490069641) (lf 13490069641)) (lf 4362477585) (lf 5839151123) (lf 25233924200)) (node (node (lf 12147990677) (lf 136351522422836) (lf 12147990677) (lf 12147990677)) (lf 139101174472885) (lf 123709890928797) (lf 3326221)) (node (node (lf 990895282651873428) (lf 126458065109076) (lf 990895282651873428) (lf 990895282651873428)) (lf 117111478853765) (lf 141302345474265) (lf 3244363))) (node (node (node (lf 4630683653) (lf 85771570872336) (lf 4630683653) (lf 4630683653)) (lf 1532079) (lf 5436465223) (lf 1067481769849749676)) (node (node (lf 918828891648401540) (lf 13423108168) (lf 918828891648401540) (lf 918828891648401540)) (lf 4094074917) (lf 1540282755446358038) (lf 1711436586065690684)) (node (node (lf 14429642899) (lf 17046683702) (lf 14429642899) (lf 14429642899)) (lf 69823216705567) (lf 53332690034719) (lf 3227941)) (node (node (lf 999903581552459918) (lf 15033262176) (lf 999903581552459918) (lf 999903581552459918)) (lf 98531217785703672605851654) (lf 13134568226422340206628) (lf 3539287))) (node (node (node (lf 2617319431) (lf 86871887822876) (lf 2617319431) (lf 2617319431)) (lf 11879686285) (lf 16040845519) (lf 1144045712696787118)) (node (node (lf 26940249612297) (lf 16912449571) (lf 26940249612297) (lf 26940249612297)) (lf 8120705079) (lf 136903762043093) (lf 1153061708313116862)) (node (node (lf 14496727176) (lf 14227767363) (lf 14496727176) (lf 14496727176)) (lf 35738356260897) (lf 123710025195735) (lf 3522869)) (node (node (lf 811043) (lf 16644923512) (lf 811043) (lf 811043)) (lf 40136939708425) (lf 128108608413863) (lf 3342691))) (node (node (node (lf 40133315338247) (lf 136349911810076) (lf 40133315338247) (lf 40133315338247)) (lf 11879702695) (lf 114912858284177) (lf 811091)) (node (node (lf 10403111059) (lf 1925288) (lf 10403111059) (lf 10403111059)) (lf 35738221977629) (lf 9150593986187843240136) (lf 3187075)) (node (node (lf 981886983952621714) (lf 16913031292) (lf 981886983952621714) (lf 981886983952621714)) (lf 811075) (lf 9371954918371161194702) (lf 3178821)) (node (lf 6641602578041397330052) (lf 7969930299079227113608) (lf 66527500738633) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (lf 128104984289417) (lf 7315497029) (lf 1007723)) (node (node (lf 1155085) (lf 139648580960286) (lf 1155085) (lf 1155085)) (lf 106114751783057) (lf 186922681647124) (lf 141303956185305)) (node (node (lf 14295670933) (lf 548918) (lf 14295670933) (lf 14295670933)) (lf 103915996946589) (lf 139103053717709) (lf 3227925)) (node (node (lf 34636831121431) (lf 138552693194836) (lf 34636831121431) (lf 34636831121431)) (lf 8412634141899923931268) (lf 1153045214564942040) (lf 3359055))) (node (node (node (lf 10000343173) (lf 98965710602256) (lf 10000343173) (lf 10000343173)) (lf 1053944579064430754) (lf 7449731143) (lf 7449927759)) (node (node (lf 25840603766799) (lf 14362632278) (lf 25840603766799) (lf 25840603766799)) (lf 11363464594523139899412) (lf 122610110881991) (lf 69826438225983)) (node (node (lf 118208171532435) (lf 116561118134336) (lf 118208171532435) (lf 118208171532435)) (lf 106115691405471) (lf 69825498701903) (lf 3162411)) (node (node (lf 53328528793629) (lf 139653010145376) (lf 53328528793629) (lf 53328528793629)) (lf 127008023060679) (lf 1062977070777794724) (lf 3490139))) (node (node (node (lf 4765048839) (lf 98966515908636) (lf 4765048839) (lf 4765048839)) (lf 15906218149) (lf 1712209) (lf 7449944113)) (node (node (lf 97316510998665) (lf 12080971828) (lf 97316510998665) (lf 97316510998665)) (lf 4228358203) (lf 15101272279) (lf 141304359002305)) (node (node (lf 50029859676187) (lf 15033172035) (lf 50029859676187) (lf 50029859676187)) (lf 141300197744829) (lf 140202833862871) (lf 3506487)) (node (node (lf 55528894341157) (lf 17047576702) (lf 55528894341157) (lf 55528894341157)) (lf 12101532530700077023240) (lf 1071984270166769830) (lf 3457381))) (node (node (node (lf 92918464454791) (lf 11275583518) (lf 92918464454791) (lf 92918464454791)) (lf 12819226791) (lf 123709085556881) (lf 2072825)) (node (node (lf 46732801122323) (lf 12080037940) (lf 46732801122323) (lf 46732801122323)) (lf 33538661785629) (lf 14967087323) (lf 3293443)) (node (node (lf 33537051025429) (lf 117661166649416) (lf 33537051025429) (lf 33537051025429)) (lf 46734412161093) (lf 1843297) (lf 3211591)) (node (lf 56628540203047) (lf 8560262142083443753096) (lf 128108608659625) (lf 3359091)))) (node (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (lf 1044931881915957384) (lf 14027432077) (lf 8389501029)) (node (node (lf 9887797121270329483268) (lf 12080930868) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751733905) (lf 14832836821) (lf 8389615675)) (node (node (lf 1237015) (lf 14362001462) (lf 1237015) (lf 1237015)) (lf 9298010295745849426076) (lf 9298167940976811344076) (lf 3293467)) (node (node (lf 86441664369572614550798358) (lf 126458199326806) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 56630151028807) (lf 106993846205060452603936802) (lf 3473749))) (node (node (node (lf 11074117765) (lf 109960827043856) (lf 11074117765) (lf 11074117765)) (lf 7315267629) (lf 100949364644900102929432590) (lf 69826438291535)) (node (node (lf 96217938927759) (lf 15302156388) (lf 96217938927759) (lf 96217938927759)) (lf 3691405335) (lf 122060287959238) (lf 1720444884026638398)) (node (node (lf 14563860629) (lf 126456722931776) (lf 14563860629) (lf 14563860629)) (lf 140200686117023) (lf 52232909938719) (lf 3326251)) (node (node (lf 53328528777233) (lf 136354743648356) (lf 53328528777233) (lf 53328528777233)) (lf 118211393151111) (lf 56631493189671) (lf 3408225))) (node (node (node (lf 13355786375) (lf 13087506460) (lf 13355786375) (lf 13355786375)) (lf 8707709976289488437388) (lf 53331750395977) (lf 1657385143260479568)) (node (node (lf 936845489248256136) (lf 1597608) (lf 936845489248256136) (lf 936845489248256136)) (lf 12685107355) (lf 123709622493385) (lf 141304224751841)) (node (node (lf 102815008792731) (lf 15435874371) (lf 102815008792731) (lf 102815008792731)) (lf 140750441922748) (lf 140202833862815) (lf 3473723)) (node (lf 99517413531813) (lf 119310502125705) (lf 7047274597) (lf 3408231))) (node (node (node (lf 110512261111943) (lf 10603749406) (lf 110512261111943) (lf 110512261111943)) (lf 16040583343) (lf 941365585509941392) (lf 2072805)) (node (node (lf 46732801122309) (lf 109963242962996) (lf 46732801122309) (lf 46732801122309)) (lf 95507501207548606221221916) (lf 123709890978005) (lf 3416479)) (node (node (lf 10478020867438799912972) (lf 13422649416) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 55530236715013) (lf 193520556818464) (lf 3375433)) (node (lf 96218610196615) (lf 1679555) (lf 136904835899593) (lf 3252619)))) (node (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (lf 1417379) (lf 15906611405) (lf 8389500973)) (node (node (lf 112710479126669) (lf 12886237248) (lf 112710479126669) (lf 112710479126669)) (lf 3959873587) (lf 990910679573102740) (lf 68727732019261)) (node (node (lf 47832447049751) (lf 876598) (lf 47832447049751) (lf 47832447049751)) (lf 69823350956087) (lf 9298167940976408625308) (lf 3440927)) (node (node (lf 105014031999119) (lf 138552827412566) (lf 105014031999119) (lf 105014031999119)) (lf 56630687948871) (lf 55531981545509) (lf 3408215))) (node (node (node (lf 13221798021) (lf 15771762704) (lf 13221798021) (lf 13221798021)) (lf 7315365933) (lf 14027448463) (lf 140203773452463)) (node (node (lf 113811198828687) (lf 1335403) (lf 113811198828687) (lf 113811198828687)) (lf 34638307581975) (lf 999917878962077846) (lf 141304358756543)) (node (node (lf 118757323341960) (lf 138551351017536) (lf 118757323341960) (lf 118757323341960)) (lf 1144019871287689390) (lf 69825364418591) (lf 3326257)) (node (node (lf 1335331) (lf 136354877866086) (lf 1335331) (lf 1335331)) (lf 8486466157489704943750) (lf 13208337187768711561254) (lf 3514795))) (node (node (node (lf 11208417415) (lf 123155772080156) (lf 11208417415) (lf 11208417415)) (lf 7449485359) (lf 53331750363153) (lf 1657384043480219696)) (node (node (lf 1812111379) (lf 15033761888) (lf 1812111379) (lf 1812111379)) (lf 68723839311931) (lf 136904298930377) (lf 1157564759124410592)) (node (node (lf 102815008776339) (lf 1925315) (lf 102815008776339) (lf 102815008776339)) (lf 1597507) (lf 140202699579599) (lf 3408193)) (node (lf 125905424130181) (lf 128107668971721) (lf 7047274569) (lf 3285391))) (node (node (node (lf 11342520453) (lf 117658348077086) (lf 11342520453) (lf 11342520453)) (lf 4362477615) (lf 5839167571) (lf 1876149)) (node (node (lf 14295408787) (lf 125356405981236) (lf 14295408787) (lf 14295408787)) (lf 103916399665309) (lf 121510733455517) (lf 3547567)) (node (node (lf 121506572181645) (lf 139651399532616) (lf 121506572181645) (lf 121506572181645)) (lf 97926681115943859833552900) (lf 141302345490653) (lf 3490121)) (node (lf 1035923583015338118) (lf 1794255) (lf 1117020816129425608) (lf 3449251))))) (node (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (lf 128104447402121) (lf 1679437) (lf 893035)) (node (node (lf 110512261177481) (lf 15771877406) (lf 110512261177481) (lf 110512261177481)) (lf 11215908654132681342992) (lf 1744981) (lf 17249018089)) (node (node (lf 14295474325) (lf 138550545711156) (lf 14295474325) (lf 14295474325)) (lf 106115557073053) (lf 139103322218701) (lf 3424531)) (node (node (lf 990895282651873420) (lf 14227955796) (lf 990895282651873420) (lf 990895282651873420)) (lf 125907571875973) (lf 141302345474257) (lf 3260747))) (node (node (node (lf 4630814725) (lf 86871082516496) (lf 4630814725) (lf 4630814725)) (lf 1925295) (lf 6376005711) (lf 1135037413930401964)) (node (node (lf 918828892453707908) (lf 14227767331) (lf 918828892453707908) (lf 918828892453707908)) (lf 4094074901) (lf 1540278906820018198) (lf 208915598770236)) (node (node (lf 10671546503) (lf 12885450816) (lf 10671546503) (lf 10671546503)) (lf 34638307647519) (lf 53332690001999) (lf 3309861)) (node (node (lf 999903581552427150) (lf 15772418144) (lf 999903581552427150) (lf 999903581552427150)) (lf 98531217821735768159698950) (lf 13134550210374361710628) (lf 3359067))) (node (node (node (lf 4764803079) (lf 10469269532) (lf 4764803079) (lf 4764803079)) (lf 15906250925) (lf 14966972559) (lf 7449976937)) (node (node (lf 114908697059469) (lf 16912769148) (lf 114908697059469) (lf 114908697059469)) (lf 8120705077) (lf 14564384981) (lf 140203706269886)) (node (node (lf 1269787) (lf 14228676692) (lf 1269787) (lf 1269787)) (lf 4362575921) (lf 140202833862875) (lf 3408183)) (node (node (lf 1351843) (lf 16912449643) (lf 1351843) (lf 1351843)) (lf 12101532530700077023300) (lf 131407143297191) (lf 3375461))) (node (node (node (lf 40133315338245) (lf 138548935098396) (lf 40133315338245) (lf 40133315338245)) (lf 12819243183) (lf 123709085573265) (lf 811059)) (node (node (lf 84672462880915) (lf 16644374648) (lf 84672462880915) (lf 84672462880915)) (lf 68723839311925) (lf 1794139) (lf 3195139)) (node (node (lf 1286173) (lf 17046683715) (lf 1286173) (lf 1286173)) (lf 1614019) (lf 8265145767599913156766) (lf 3227973)) (node (lf 8412490009117514285188) (lf 8560226109437932765320) (lf 8121032777) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (lf 792726454291169416) (lf 14027432133) (lf 1941739)) (node (node (lf 15944059559941) (lf 1376291) (lf 15944059559941) (lf 15944059559941)) (lf 106114751766697) (lf 1531270608053633044) (lf 140754200363224)) (node (node (lf 99516339626117) (lf 1597494) (lf 99516339626117) (lf 99516339626117)) (lf 139100905971885) (lf 121510330736797) (lf 3211543)) (node (node (lf 52229017165847) (lf 139652204838996) (lf 52229017165847) (lf 52229017165847)) (lf 8412670172895966150788) (lf 1153045214564909264) (lf 3375445))) (node (node (node (lf 11074084997) (lf 9664118800) (lf 11074084997) (lf 11074084997)) (lf 1417261) (lf 5302181903) (lf 7449927727)) (node (node (lf 43432789811215) (lf 15033172003) (lf 43432789811215) (lf 43432789811215)) (lf 103915996881045) (lf 122610110881943) (lf 1720444884832075870)) (node (node (lf 118208171532423) (lf 117660629778496) (lf 118208171532423) (lf 118208171532423)) (lf 140200686117051) (lf 53332689936415) (lf 3195179)) (node (node (lf 53328528793617) (lf 126459138850916) (lf 53328528793617) (lf 53328528793617)) (lf 118210990497927) (lf 1892455) (lf 3211615))) (node (node (node (lf 9597689991) (lf 10469425180) (lf 9597689991) (lf 9597689991)) (lf 12684992653) (lf 53331750412361) (lf 7315726417)) (node (node (lf 792713258540826760) (lf 1376310) (lf 792713258540826760) (lf 792713258540826760)) (lf 8254890043) (lf 136903762043081) (lf 141304358969569)) (node (node (lf 10404224882845128286226) (lf 15033983072) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 141300197744817) (lf 123710025162911) (lf 3522871)) (node (node (lf 55528894275589) (lf 138555109113976) (lf 55528894275589) (lf 55528894275589)) (lf 12101532530700077006856) (lf 127558852591782) (lf 3506533))) (node (node (node (lf 110510650499207) (lf 98966650126366) (lf 110510650499207) (lf 110510650499207)) (lf 11745419407) (lf 123709085524113) (lf 2040037)) (node (node (lf 29139004465157) (lf 105565196386356) (lf 29139004465157) (lf 29139004465157)) (lf 68723570810925) (lf 14832853147) (lf 3326211)) (node (node (lf 33537319477269) (lf 123158724870216) (lf 33537319477269) (lf 33537319477269)) (lf 55530505183301) (lf 53332689952801) (lf 3227975)) (node (lf 56628003266567) (lf 647245) (lf 136904835915977) (lf 3391859)))) (node (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (lf 1044931881915941000) (lf 14832738501) (lf 7315693645)) (node (node (lf 86321394720901) (lf 442403) (lf 86321394720901) (lf 86321394720901)) (lf 797232803100295312) (lf 14564368533) (lf 8523833435)) (node (node (lf 47832446984211) (lf 15033172022) (lf 47832446984211) (lf 47832446984211)) (lf 1564735) (lf 9298167940976811344028) (lf 3440925)) (node (node (lf 86441664369572614550765582) (lf 14362173526) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 56630687899719) (lf 1876069) (lf 3490133))) (node (node (node (lf 13221601413) (lf 116557896908816) (lf 13221601413) (lf 13221601413)) (lf 4094009381) (lf 14027448519) (lf 69826438291503)) (node (node (lf 113810124972175) (lf 15435874339) (lf 113810124972175) (lf 113810124972175)) (lf 4228309015) (lf 999917878962077846) (lf 14093884496544365527102)) (node (node (lf 14563860617) (lf 12885778496) (lf 14563860617) (lf 14563860617)) (lf 140200551866527) (lf 69825364451359) (lf 3440941)) (node (node (lf 53330676293661) (lf 138553766936676) (lf 53330676293661) (lf 53330676293661)) (lf 127008023044231) (lf 61029808136231) (lf 3440993))) (node (node (node (lf 10134610055) (lf 109961632350236) (lf 10134610055) (lf 10134610055)) (lf 1433647) (lf 5436448841) (lf 1657385143260479536)) (node (node (lf 936845489248239752) (lf 13423149128) (lf 936845489248239752) (lf 936845489248239752)) (lf 12819325083) (lf 15101272277) (lf 141304224751809)) (node (node (lf 120407194837147) (lf 15436636262) (lf 120407194837147) (lf 120407194837147)) (lf 1153027620231151792) (lf 140202699612375) (lf 3178813)) (node (lf 125905692598437) (lf 128106595147913) (lf 66527500755045) (lf 3424615))) (node (node (node (lf 9731907717) (lf 13087522846) (lf 9731907717) (lf 9731907717)) (lf 16040452239) (lf 1008921229322190992) (lf 2072789)) (node (node (lf 10182836931262867980292) (lf 116560312827956) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 106115557187765) (lf 139103322218715) (lf 3449251)) (node (node (lf 86322065875085) (lf 15772221512) (lf 86322065875085) (lf 86322065875085)) (lf 55531042086981) (lf 1585320401457250336) (lf 3408201)) (node (lf 127005338443943) (lf 1794253) (lf 136904835899561) (lf 3375481)))) (node (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (lf 1532077) (lf 14832738445) (lf 68726792429645)) (node (node (lf 95118293049477) (lf 1335363) (lf 95118293049477) (lf 95118293049477)) (lf 3691405331) (lf 1761367) (lf 208915598884972)) (node (node (lf 47832446984199) (lf 1925174) (lf 47832446984199) (lf 47832446984199)) (lf 69823350956079) (lf 1826911) (lf 3522847)) (node (node (lf 855771350710796430) (lf 139652339056726) (lf 855771350710796430) (lf 855771350710796430)) (lf 47834057990151) (lf 59930430971973) (lf 3424599))) (node (node (node (lf 7231862348606289805445) (lf 136349106503696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 90673421238059478307602444) (lf 14966972615) (lf 140203773255855)) (node (node (lf 927837190414786694) (lf 1925283) (lf 927837190414786694) (lf 927837190414786694)) (lf 11437260579116744491030) (lf 122060220711062) (lf 140754603065566)) (node (node (lf 14496743572) (lf 139650862661696) (lf 14496743572) (lf 14496743572)) (lf 1144019321196232862) (lf 69825364353055) (lf 3424565)) (node (node (lf 303139) (lf 138553901154406) (lf 303139) (lf 303139)) (lf 1646665) (lf 13208364209916567142438) (lf 3539297))) (node (node (node (lf 13355901063) (lf 125354795368476) (lf 13355901063) (lf 13355901063)) (lf 4228243495) (lf 5436416017) (lf 1007715)) (node (node (lf 82814444134824463330082835) (lf 15302197348) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 33539064504349) (lf 15101272265) (lf 1157564759124213952)) (node (node (lf 981871590655615122) (lf 16643981379) (lf 981871590655615122) (lf 981871590655615122)) (lf 565315) (lf 122609976598687) (lf 3506497)) (node (lf 99517413499013) (lf 128107132035209) (lf 66527500755017) (lf 3342703))) (node (node (node (lf 13490004101) (lf 123155906297886) (lf 13490004101) (lf 13490004101)) (lf 3288719377) (lf 6107603027) (lf 1745077)) (node (node (lf 99516339626131) (lf 126455917625396) (lf 99516339626131) (lf 99516339626131)) (lf 139100906021045) (lf 139103053766813) (lf 3383707)) (node (node (lf 121508719730837) (lf 117661971955796) (lf 121508719730837) (lf 121508719730837)) (lf 117111747322053) (lf 141302345490649) (lf 3539273)) (node (lf 97318121824421) (lf 1925327) (lf 1117020816129425576) (lf 3473785))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128a4eac2c5119d 0x149c25149d7872e 0x176c48d49d9873a 0x43c0ec82b293b7) (w 0x277e34886b293bb 0x11f425249e18656 0x924125818093c7 0x1a7c330848893cb)) (q (w 0x1be4407879513cf 0x16ac3e587cd0dee 0x27a630a83710bc6 0x27ae19783330459) (w 0xf9a4f6c6610d65 0x1b4c2c849ef8be6 0x27ce40687c893e3 0x19fc1c749f58fc6))) (q (q (w 0x157425a49f78cfa 0x27ee40c879a93f3 0x202a4fec53113c1 0x28063da89ff901a) (w 0x28162ba8a038d3e 0x2fa503c20306a5 0x18ac3584a0984ee 0x62416a81649417)) (q (w 0x11f42464a0d8306 0x284609484b8941f 0x2024509c819102d 0x14f435186b3142b) (w 0x49c00c4a178d22 0x286e04b8a198246 0x287623e811d094d 0x1a7c50fc9ff0fc5)))) (q (q (q (w 0x19e44e74a218caa 0x24c2512c6731447 0x24f2513c6d70daa 0x289e51389ab0db6) (w 0x28a619683310459 0x25aa515c5930b71 0x262a516c4db09c6 0x28be516897909b2)) (q (w 0x28c627184e112dd 0x28c44d484df12f1 0x23d426c88f69467 0x205c40c87f6946b) (w 0x1e6c40c878e946f 0x1bfc3f6866a9473 0x1d76406875c8fdb 0x1b2636886c91279))) (q (q (w 0x1b244e986d7127d 0x28f640387829477 0x28fe46c84d711b9 0x205c520c8190f65) (w 0x1632522c5791487 0x1b3c3474a478da6 0x1bd43da85769493 0x24242b084b89497)) (q (w 0x196a526c8f910de 0x1eec2bc4a4f8bb6 0x13444c84a518df6 0x137c4b64a5392de) (w 0x1b0a529ca53099a 0x295e2b08a55866a 0x273c4e886cd1275 0x1fa43d04a599476))))) (q (q (q (q (w 0x17ec3474a5b8fb2 0x297e490891114bb 0x21b2530c6650b4d 0x298e444887914ba) (w 0x1ed4532c80d0f21 0x11f42b9848b14cf 0x2906520879a8917 0x1ed42bd4a698ae6)) (q (w 0x29b63c886f514d7 0x173a537ca410945 0x1ef43dd4a71875a 0x292e525879094e7) (w 0x1aba53ac3ad0975 0x1ff43c94a778d22 0x5d4248871714f3 0x29f62a784b894f7))) (q (q (w 0x128c53fc6610d5d 0x292e52584929503 0x2a0e49584df1261 0x2a164be84df1359) (w 0x2a1e43c84df10fd 0x8b225ec3af0979 0x71c0ea81db1366 0x2a2e18e86b29513)) (q (w 0x1c3c0904a8d8d22 0x213408688588e1f 0x2a46147822c951f 0x2a4e47a84e31209) (w 0x22a44c489eb131d 0x2a5e1bf849c952b 0x2a6642b84df10b9 0x2a6e46c810d1199)))) (q (q (q (w 0x2a764b5810d11e9 0x241a54fc8190fc1 0x2a8e3398aa18cda 0x2a96482810d1315) (w 0x19b4553c6771315 0x2aae33b88f69553 0x1ec43c44aad8cf2 0x2abe10c83f10e66)) (q (w 0x2ac633c866d1209 0x2332559c67311e9 0x10cc5404ab58ce6 0xebc00c442f885e) (w 0x2a0619a83588867 0x1cd610c86f10e69 0x4ea55bc9ed0921 0x15845084ab981f2))) (q (q (w 0x1c463fa87109423 0x2a3c082810711ed 0x2aee31586b4951f 0x2af61f4840f07d5) (w 0x6255fc2410459 0x266a4b0c8c312c2 0x25b2560c4d109c6 0x2b0e560897909a6)) (q (w 0x2b163e687e90f29 0x17545104ac7891e 0x2b2634886150c56 0x2b2e15686690921) (w 0x1e5a566ca6d0925 0xda42194acf8f7a 0x71c0e482128867 0x2b4e3fe87fa95a3)))))) (q (q (q (q (q (w 0x12da56aca650ff1 0x20643e94ad78a9e 0x2b6634b86b28fa7 0x205a399c7330431) (w 0x1ad45278a9f953e 0x2a7c3584adb8c56 0x17cc0fc821495bb 0x2b8637c87fe95bf)) (q (w 0x85a571cad50d09 0x1292572c28f03aa 0x49400c4ae793da 0x4140a24ae98256) (w 0x21ac43b801895d7 0x4a4095812510ef 0x252c50c887c95db 0x21ea576caed115a))) (q (q (w 0x2bbe4a388a91432 0x25b2578c30b06b5 0x203a579c3b30756 0x143c54b4af58ffa) (w 0x2be606a883895ef 0x15da57dc6150d4d 0x196441c86ad036a 0x216c226827b052a)) (q (w 0xe408183ed042e 0x28640a282bf0076 0x27f443e8143022a 0x72404489150532) (w 0x2140a14afd83d6 0x2c0609481a695ff 0x62581ca150d41 0x263a582c10301f2)))) (q (q (q (w 0x202a583c92d0da2 0x40c0a2475d8eba 0x2c2e27885649613 0x2074586c7fd0f3d) (w 0x1de2588c4a3161f 0x2c563db8b138ffa 0x1d2258bc579079a 0x1fd437447498ffa)) (q (w 0x2c6e00287311633 0x189c123824d042d 0xbfc187822c963b 0x1458c878485ff) (w 0x280c2b8430f87e2 0x1bd440586a29407 0x2c7e50086a29633 0x1fd43c24b218af6))) (q (q (w 0x2c9632f85a49647 0x1dda593c5290945 0xf1c594c791101a 0x2cb603c82169657) (w 0x2cbe0ab84ff09e5 0xcf2598ca430d65 0xcf60d381a105ae 0x168a377c6f10ddd)) (q (w 0x1f2424486f18cca 0x15c23e4c6f50f22 0x14c4599c82114e6 0x27ec4044b3593fa) (w 0x19243574b378d3e 0x202440e85710d3e 0x1e7c37f86f70f66 0x2cee2518b398f36))))) (q (q (q (q (w 0x1d3459ec7bd0f45 0x1a8c1a289de967f 0x1ecc404881d0aea 0x1e6c3cf86ff0dee) (w 0xd16348847d0946 0x12323cfc6910d3d 0x1a443514b4181e6 0x2d16500857a9687)) (q (w 0x2d1e35f84ad0d1d 0x15d25a4c8090d45 0xdc44954a6f94de 0x299c2ba4b4b9266) (w 0x2d3e30a8918969b 0x15d25a8c47d0945 0x29042ba4b53963e 0x1df63de877c96ab))) (q (q (w 0xd6c1ac83071451 0x28a417c835496af 0x15e25acc28f045a 0xeb44884b5b88c2) (w 0x11f41b8891516bb 0x12225afc48d0926 0x29e44074b6186e2 0x12325b2c49316c7)) (q (w 0x1e5c5b3c6a30cc2 0x1d0c37b86fb101e 0x2d7c48c473f8e7e 0x1bac37480048e87) (w 0x123451c8b268dd3 0x19bc46f46eb88fa 0x2da60aa81a296bf 0x25c25b5c2db0d45)))) (q (q (q (w 0xdc447e4b6d8c2a 0xdc44884b6f91ea 0x103434f4b719232 0x2dd6074849296e7) (w 0x1d3a5bbc45d1059 0x7dc1164b798dfa 0x2df630a88fc96f7 0x1ac25bfc61511bd)) (q (w 0x1d125c0c353062e 0x203c34f46fd8dfa 0x1d0c3c98b4f0dee 0x1d0e14a83528def) (w 0xf1a3a2cb1b0431 0x178c22d86f50eee 0x2df45b7869f1016 0x7ea58dc8f511fa))) (q (q (w 0x2c542bd4b83844a 0xdc45958492970b 0x25f44dc85e308b6 0x2e2622d83c6970f) (w 0x1be43bd892b0bc6 0x24cc5a584930f2a 0x86237ccb870da2 0x2d8c24647318e62)) (q (w 0x1a7a5c6c69f1717 0x1e3c404848d0cc2 0x2e4632f85a2971f 0x8b23c2c78507e1) (w 0x27fc3bb4b9385ee 0x18541b883c70d3e 0x215c5cac5e308b6 0xbf41164b9790be))))))) (q (q (q (q (q (q (w 0x1d7435342fd861a 0x1d760e481fa861b 0x2e6624486610d45 0x2e6e37a87911016) (w 0x1ee45cec7e90fcd 0x2e862bd865d173f 0x178c2bd8b15078d 0xf1a58ac45b06e2)) (q (w 0x116c5d1c3710bc6 0x2e9e22d8acc974b 0x1dea5d4c9f30eed 0x2ca4247477b8fd2) (w 0x116c23088349757 0x2ebe04b8188975b 0x1b8e37286e30009 0xd4a372c1530345))) (q (q (w 0x2ece13d8bb185b6 0x29ba1a2c5290689 0x156c3634bb588fa 0x2ee63378992976f) (w 0x2ef64058bbb95f6 0x1bfe37f879b094d 0x23425dfc48d0f1e 0x2d545934bc183ee)) (q (w 0x11f45934b558a52 0x2f0e298887a964f 0x1a7a37dc6fb1025 0x1bd630a86f51016) (w 0x2f1608a851f0971 0x2bca5e3c1530309 0x4540d34af388b6 0x236c29488ea9793)))) (q (q (q (w 0x2f360a980e69797 0x8b45e7c3370d8d 0x35404e847097a3 0x116c5344bd3819e) (w 0x14a44898911164e 0x2f5607986ea94d3 0x16aa5ebc66d11d1 0x3425ecc7bd0f9e)) (q (w 0x45409d4bdb80ee 0x2f7e16088ce97bb 0xcf40418a1b01a1 0x6e4438884f105e) (w 0x245453481b1036e 0x10fc1c881c90582 0xda41dc8443086e 0xcf61a086ab00c2))) (q (q (w 0x28ea50dc2c11249 0x29b45a04a698582 0x1e3c2444be188fa 0x274c593879b1032) (w 0xee41b8843f0d7e 0xe4434784e312f6 0x171c2e2806106d2 0x267423e866f136e)) (q (w 0x2f8e3368671131a 0x1a3a5f2c4e30d1d 0x2f8e2e28be309a6 0x14c425c81291115) (w 0x1edc2b84be78a3e 0x116c5d187790ffa 0x19bc4db839117ce 0x25ec3448671131a))))) (q (q (q (q (w 0x248c1d68a690cda 0x29a65f18aa30cda 0x2f9e49182c10d91 0x23a4445807d1431) (w 0x51408a82bf0656 0x2d044338b05027e 0x20643de878f0e9a 0x274c593879b0f46)) (q (w 0x29a44ce847d17ce 0x263414c8be30d12 0x2a8c33686711246 0xda41c881c903d6) (w 0x2244be474d80c2 0x1a8c353869116fe 0x123424482a706e2 0x4fa534c8090f1e))) (q (q (w 0x23ac0448b8701d2 0x1e6c2538b27022a 0x1a243378a691032 0x4540a14a6988fa) (w 0x11f45f3c4a717c7 0x12341538afa97d3 0x1e6c40c88090f1e 0x11f43448a6917d2)) (q (w 0x2bee582813e94d3 0x1e6c15388191691 0x26e43488b270dd6 0x29a6337839114d2) (w 0x206c57e8ba512d9 0x1d1c3bb87b50fc6 0x185434f880b101a 0xe44160892f11b6)))) (q (q (q (w 0x264c34485c506d2 0x267c3a686910cde 0x12a2534c74d14d2 0x2bf60a18115166e) (w 0x110c09f80e30341 0xee400c8a19087e 0xe4457e808900fa 0xafa57ec97f06d2)) (q (w 0xcac08e882316f2 0x185457e887b13c2 0x260c348852911b2 0x7ac534897f131e) (w 0x19bc3a680610392 0x29a614c86890ce2 0x116c0a180630799 0x1d3c15f81150bc6))) (q (q (w 0x208c40c87630eea 0x14c44f0832b102e 0x19c44c182990d12 0x116c1e64afd8cde) (w 0x203403187770bc6 0xbc4351880b0286 0x21ec0948afb10b2 0x260c4b5869115fa)) (q (w 0xe440e481eb131e 0x19c4337806106d2 0x20c0fd4afd8d12 0xc5c0cf826f017e) (w 0x38c406881b0d66 0x1a8c37c80191016 0x4fc17880f3005a 0xe441a08143172e)))))) (q (q (q (q (q (w 0x1843448afb0cde 0x1a8a59bc1c906d2 0x214417880f316ca 0x2cdc160866f1696) (w 0xda4030868915f6 0xb0437c4b378392 0x2cdc348886901e6 0x4a425c8afb0a3e)) (q (w 0x1841b483910392 0x2bee57e86890cde 0x1e4440687771749 0x26e44be83710912) (w 0x23aa59bc6610d22 0x6bc0a288430106 0x25f437c80e9162a 0x1a2433789b9111a))) (q (q (w 0x20c58288249693 0x6bc08a8143027e 0x15d415f82f116fe 0x1ecc3a786a30d3e) (w 0x208c40c87631012 0x14c44fe832b102e 0x1841b481c903d6 0x1d3e14c86890cde)) (q (w 0x1d3c4408b9510f1 0xe443378b371692 0xecc57e8afb0582 0x1d3e3a68a69075a) (w 0x15c448a845b16b9 0x20343ce87b5164e 0x14c45a7869f1016 0x2c9a534c6910722)))) (q (q (q (w 0x202c48a880d0f3a 0x2d3c09f869f0252 0x19bc1c886f701d2 0x1a4433889130d12) (w 0x244c4928a6910e2 0x19c4337874d0e9e 0xbc40d68b528def 0x29a630a869e8e9f)) (q (w 0x2c9a57dc2c1125d 0x2bf629486911672 0xbbe30e82ef0d41 0x4ea59bca410ae1) (w 0x6c45374b3980c6 0x20c4684b498a56 0x21445828689028a 0x2ed40d781ad1062))) (q (q (w 0x72423e852b1692 0x1b4403083690722 0xb0448a4b498dee 0x1b445a4892f16cb) (w 0x28f43d74b498dee 0x122423f854307e2 0xfb43fe836b0f26 0x20e45dd8085101e)) (q (w 0x116c2308ac312da 0x15ec226842708b2 0x265c4a486830aea 0x25b404281448a87) (w 0x6e441c86831586 0x2e5604b8bda947b 0x28f422d8ba31771 0x150c0db885b160a))))) (q (q (q (q (w 0x2ef440687770f6a 0xe440e4892f05ce 0xc4a2a1c06106d2 0x60c1218a3d85aa) (w 0x512069c0d30312 0x2e0a066c0cd0d12 0x54c4364b838392 0x20c5c18313030a)) (q (w 0x34c04d80cd01aa 0x7245828b950032 0x33636882a10d36 0x2f42069c0831095) (w 0x3540688265048a 0x334069c84501a6 0x625c1c1b70392 0x2e5e09d815300fa))) (q (q (w 0x2e0c5dcc2c1105d 0x10fc21b84430a2a 0xee41ff83f307fa 0x15b40308369077e) (w 0x2e0e0dc84870d36 0x5125ddc26f017d 0x2f462718bbd8112 0x209441a8b051056)) (q (w 0x6dc03083690392 0x2c140c24bdb8372 0x156c27684f1108a 0x35423584050d8e) (w 0x994137826d0626 0x72410d8225044e 0x2f440fd4313810a 0x1841b481c9160a)))) (q (q (q (w 0x2fa6271814489e3 0x1a9c30a866f10bd 0x12343c987fd101e 0xc4c2788be901d2) (w 0x1841b483ab010a 0x1d34150869b0b8e 0x28640a981a08f27 0x10dc2218b950032)) (q (w 0x21e442b8a19887e 0x2e0c5ed87930772 0x171c03083690392 0x1b445a4854308fa) (w 0xb9c2e286f70d56 0x28625c1c1b70e9a 0xc4c2784a1986d2 0x20343ce8be68627))) (q (q (w 0xe443c98b410f22 0x1e4e04284e308fa 0x24425edc66f1101 0x2f841608be788b6) (w 0x1841b480cc97d3 0x2fa40698443086e 0x10fc21b84430a2a 0xee41ff83f307fa)) (q (w 0x1841b481c90f26 0x121c34d856d0b8e 0x1aac3688b490a86 0x1d3417385c50dee) (w 0xa141a440cd9706 0x2fa6160891081a7 0x1eec2bd84611771 0xb04142882e9773)))))))) (q (q (q (q (q (q (q (w 0x147c36383170692 0x2ee43de875f14de 0xe441738b83019a 0x2d242a1847d0b8e) (w 0x1d3437b86ab0da2 0x19bc5a540cd8b8a 0x2c143c88bd10912 0x2f843da8851101a)) (q (w 0x21425c1c47d0af6 0x24ac3c984f105e2 0x2e0c230845b1062 0xda40e4826d03f6) (w 0x171c363874d00c2 0xbc418988509707 0x171c03083690f26 0xeac150874d0d36))) (q (q (w 0x2c145e888d08627 0xc4c41881b510a2 0x2e0c03083690392 0xafc59f84a68f27) (w 0x2e0e5828b96967f 0x58c0718689027d 0x2cfc08a81a11706 0xc5c48581fb0532)) (q (w 0xff42218bc10d8e 0x7ac5e787930772 0x1841b483910392 0x1aac2a1847d0b8e) (w 0x2d2443985c50e9a 0x1e4e37b86d1019a 0x1ecc40c879b16a1 0xc4c41884610ae2)))) (q (q (q (w 0x1e4c28f843f0772 0xe445a48543019a 0x1d342e2806106d2 0x33637b86d10d56) (w 0x1bdc36886711259 0x6743634313819a 0xee404284e30286 0xda41378443017e)) (q (w 0xb04189419d80c2 0x150e33889128627 0x244a066c0cd0626 0x6c458a43138582) (w 0x21c448889190f27 0xb04269866f1422 0x2c1a5cbc3911693 0x5125dcc6ab0626))) (q (q (w 0x2ba40748bc180fa 0x7ec33784b90df2 0x7245a486c704da 0x24ca37cc4d30d56) (w 0x1de45d18ae98cde 0x116c2b887b70ffa 0x1be45cb851f1256 0x3341d686711772)) (q (w 0xda41c886f70da2 0x21ba066c5c700c2 0x19bc50888fd0f26 0x23d436888ef09a6) (w 0x6dc5a946f78ce6 0x19bc58d46f985d6 0xe4437b89090d22 0x19c447b46f78ce6))))) (q (q (q (q (w 0xeb433986f70f27 0x233237bc0cd0e9a 0xee258dc0cd03ee 0x213441684f11432) (w 0x6c40db81b910de 0x13c603083690392 0x242250cc81314d1 0x2ed428f83450d8e)) (q (w 0xe4433888f709e2 0x2e0c0d04b4991f2 0x129c1758115109a 0x20643af879b0692) (w 0x15ec3dd87b30f7a 0x33a3afc28508c2 0xa4404182170496 0x7ec0ce875f105a))) (q (q (w 0x2d245e78317045a 0x2ed428f852b10de 0xd144848b1b09e2 0x1841b483910392) (w 0x11f43a689030b8e 0x23e42e2867111ee 0x2cea0cec0cd0dee 0x1b4448486910a52)) (q (w 0x23dc23e819d11de 0x3343a6839111f2 0x2e4a066c6710dee 0x19cc066419d8602) (w 0xd1419e88f8819b 0x1840e481fb0722 0x13c650d8908868b 0x2bf44974345868a)))) (q (q (q (w 0xd161c88345127e 0x23dc496833d131d 0x1840e481fb068a 0x1d3c0d2887a867b) (w 0x263c42c85290d22 0x264a1a2c8f712fe 0x2c9c5618af31746 0x202c40687770f3a)) (q (w 0x1bde1c886910d46 0x242443480f3170d 0xb541a286f78dee 0x10fc1c882f905a6) (w 0x1bda1a2c2db0886 0x6d45a946f78722 0x20dc3afc5290d22 0x25fc3ddc98f10b2))) (q (q (w 0x90c10b80830dee 0xd1411683070492 0xcfa1a2c3ff05b6 0xd6c1aa82d716b2) (w 0x280a405cb05030a 0x14a422d86150d22 0x25fc4b58983131e 0x1bac0b78b549437)) (q (w 0xbc447c890908fa 0x21a457e885a8dd7 0x202c50d86f70dd6 0x145435f833d068a) (w 0xffc1f983fd087e 0x19bc26984e30772 0x7ec33986710d1e 0xda41c886830392)))))) (q (q (q (q (q (w 0x15b42e385c500c2 0x7ee066874d0d36 0x134c1c88afd11b5 0x2a7c32b433d91d6) (w 0x19c446c43458d5e 0x1bac19e868e8dd7 0x7ec0fb826d0d82 0x1d342e285c7019a)) (q (w 0x7ee270868e819b 0x10fc1dc433d935a 0x1a3c5a384e30d7e 0x334030833d06d2) (w 0x13c219ec5c50b8e 0x1b6c278c93f0ce6 0x171619e80cd135a 0xdc43538b630911))) (q (q (w 0xb0433988fa8dd7 0x1b4437bc931122e 0xcf42e286cf019a 0x171640c87c6867b) (w 0x1d3629e83210d65 0x3cc5078b630d45 0x9bc060480b85e2 0x2b7656e86569437)) (q (w 0x129c579c6650b71 0xd54146819c95fb 0xa4c4f54b0586b2 0x35258dc35506b6) (w 0x18ac3574b3b816a 0x52c0a68aae968f 0x205e2e288169693 0x2d563578a9f0cb5)))) (q (q (q (w 0xa5a5acc7fd1039 0xd641aa826b0486 0x2e1e59483ce9707 0x1a845c9caf50f95) (w 0x152c25a4b978b56 0x2ee62a284b4976b 0x2fae1ad82410565 0x12325f6c53d13a1)) (q (w 0x6725f7c9e31472 0x8b25f8c3051392 0x1b0a5f9c2f9060e 0x2e2c3514bf58aaa) (w 0x129a5fbc6911717 0x2fee2df8bf994b6 0x16225fec1cb0565 0x11043224bff8a36))) (q (q (w 0x300e5d483ca9803 0x301631a8637155d 0x1f92603c6650b79 0x1f5c32b8c098ffa) (w 0x14c0a14c0b8b76 0x11f41cb8bbe981b 0x18ac30a8c0a977f 0x14f44f04c0b8b26)) (q (w 0x1adc33182be981f 0x1ff43f4881d0e96 0x195a3a5c7d70fb2 0x1f6c2de4c1193ea) (w 0x199e3d186670f7a 0x1e8e07982f11595 0x2cfa565c65f0b71 0x1642333c4a70cce))))) (q (q (q (q (w 0x304e2838b3f88d2 0x1a923a5c74b0b75 0x305e2488c1596c6 0x168a3e5c7fd0f95) (w 0x2d643eb4ac5958a 0x2d563488b5496b3 0x2c223ecc7e90fb1 0x2b45a44c1980fe)) (q (w 0x2ac05687449837 0x6540cb814b0292 0x185435040ab8352 0x307631486be8297) (w 0x2e5e1b88615172d 0x2f6630a8bd90f2d 0x4fa3e6c7e90f99 0xaca3f4c143005a))) (q (q (w 0x30243bc4c1f820a 0x308613283588ef3 0x308e180819d1452 0xd541ad82931451) (w 0xa3405a8278984b 0xc040ce8c231452 0xa4c1ad4c23984a 0x2c1419989eb033a)) (q (w 0x203c3c88b98984f 0x1fec3fc87fd101a 0x2bd43fd47918d0a 0x2e6634286a315eb) (w 0x301c2534c298d22 0x30ae4fd87f6980f 0x30b61cb86850952 0x1292617ca370d09)))) (q (q (q (w 0x11f4615c6851856 0x30ce0aa82d89863 0x277a61acb0f13c5 0xbc1594c37985e) (w 0x3a45fe4c39805a 0x1a1456a848c9877 0x30f6315898495ab 0x169c2e2c5c50f35)) (q (w 0x164c1cb8371094e 0x2afe1338abe8f37 0x47429e8c35181d 0x30fe074848c986b) (w 0x310634f8a1f0cb9 0x1b02621c45f079d 0x31164f5835904d6 0x285a623c4130b21))) (q (q (w 0x1bbc0024c498656 0x5d40488b488ddf 0x3102625c1a902e2 0x4745df4c4d8d22) (w 0x2d241798c4a989f 0x65c0ca80af015a 0x2b60d487170e3a 0x1c5e3538af50d09)) (q (w 0x314616d831706a9 0x285a629c0b101a9 0x1de41e64a178642 0x1de622f862b0cb6) (w 0x16ea38bc6150e2d 0x11f456a4c558b26 0x1f9c570868498af 0x1fee60487fa8fcf))))))) (q (q (q (q (q (q (w 0x4c2570c7f90d09 0xf2a604c009000e 0x18ac32b4c599756 0x2ff616d8bfc98b7) (w 0x285a62ec6290d8d 0x1d8c3b04a1785d6 0x317e22f865c8ec3 0x31861cb85930b79)) (q (w 0x30a2587cb0f0949 0x2dc2254c6385b6 0x18ac1cb8bfa98cb 0x14c02c80ce97f7) (w 0x31a6514835898cf 0x123a635cb590d69 0x1ff43eb4bd997b2 0xc2417d822c8faf))) (q (q (w 0x86c112831498db 0x2fbe23e8bee862b 0xc3630a830d0691 0x1bee3cb86fb0d4d) (w 0x1c7a3cbc691172d 0x1a443a6471f8ec6 0x248c175884e8e9b 0xfc4591876698df)) (q (w 0x186c638c37b1647 0x4744914c738c2a 0xcdc3614c759116 0xdc44db4c77845a) (w 0x14f44ef4c7992f6 0xd412581e698f7 0x31fe19986c298fb 0x286a504c4491411)))) (q (q (q (w 0x1645dd4a1b80b2 0x31f60e38c7c9777 0x190a1dec3690779 0x184432046438c22) (w 0xeee1b483ba8c83 0xe3a1dcc3690771 0xd9c4fb438f86ce 0xe2e1b3838a93ef)) (q (w 0x7f21c6c3670719 0x184432241fd8392 0x189630786248c8b 0x79a313c60f0c4d) (w 0x71c0f241e7838e 0x7a60e381e883cb 0x300255fc1c7157d 0x7040f94c018c22))) (q (q (w 0xdf61af837c83e7 0xe8a1bdc35f06f5 0xd841d343a386c2 0xe961b083a4874f) (w 0x18e20e8c1bf03a1 0x182c2ca46398c12 0x74e0df81d28b2b 0x318256fc07515bd)) (q (w 0x183c58e4c618bb2 0x2c763698c268c1f 0x1e5a605c5d51815 0x14e421747978bc6) (w 0x2e5e2f18b96885f 0x2fea613c60718e5 0x18246024bfb8bba 0x1de62ee8778980b))))) (q (q (q (q (w 0x12376c6ed0009 0x1bcc01440058dce 0x1b9e38380de8053 0x86206fc70901bd) (w 0x1cbc10c46f38e5a 0x1c1e39b823e8433 0xb4211fc739047d 0x1d5416847098ea6)) (q (w 0x1cb63c083f085a3 0xfc2397c78307e1 0x1e241f847378f0e 0xfc63c583f08e73) (w 0x13aa21ac78d0869 0x1ea427547538f4e 0x1e063d684ea8eab 0x1652275c7ab09d5))) (q (q (w 0x1f142ca47838f82 0x16563e185948f0f 0x19aa3c4c7ef0cd5 0x1fcc335478b8fe2) (w 0x10d640c84348cd7 0xa23a9c8190ea5 0x20343844029901a 0x1d5640687548e13)) (q (w 0x1b9a3c4c80d0f11 0x1ff43c546e78ffa 0x1e063de87808f17 0x37a38cc7630e31) (w 0x20143b540df8ec6 0x1bce40286f28ec7 0x12396c8050e59 0x201c10c4005900e)))) (q (q (q (w 0x1cbe403872e8433 0x1c92386c7f50e19 0x1fd439547258fea 0x1d463fa87508e57) (w 0x1dba3b3c7f50ecd 0x1fd43c1476b8fea 0x1cde3ee87368edf 0x1dc238ac7b10e29)) (q (w 0x1ec437647718f62 0x1ce63d887388ddb 0x1c82382c7590e09 0x1d6439e47218eb2) (w 0x1d664ae80188e7b 0x621fdc3fb0031 0x256c00c436786ce 0xd761ae80188f07))) (q (q (w 0x621b4c3690031 0x100400c43f587ea 0x1e3646a80188803 0x623d3c9530031) (w 0x251c00c47a99286 0x1eb649480188f57 0x623d8c9650031 0x252c00c47bd92d2)) (q (w 0x1f0e48780188f83 0x623e2c9570031 0x23cc00c47dd929e 0x1fc641980188fdf) (w 0x101200cc8550031 0x22842024017802e 0x3600684048fe7 0x1fca009c0130809)))))) (q (q (q (q (q (w 0x22fc3ac4405917e 0x1e0e45e87828eb3 0x1e1a1aec89f06b9 0x7142ca4787838a) (w 0x1dbe0e2876e8b2b 0x1e9a3c6c8910f19 0x22943d447a7916a 0x1eae45487aa8f53)) (q (w 0x1ec23d6c89d0f59 0x232c3de47b1918e 0x1f0645687c08f7b 0x1f123e1c8990f85) (w 0x22c43ee47c59172 0x1fbe44a87ee8fbb 0x623f8c8290fe1 0x177c61640199092))) (q (q (w 0x1fd61af8c268fe7 0x25823cdc5d90f35 0x27140068013002e 0x151c2a880128ffb) (w 0x84c12081e8900b 0x7e42f98adf100f 0x3f4085878c901b 0xa1430a8c5e9033)) (q (w 0xb1416388ec9053 0x23d41cb88fe9067 0x1b0c13a833a9093 0xe6437448558d7e) (w 0x228625284a9090a 0x25f246ac62b11fd 0x2492479c9b906e2 0x23f2487c3210636)))) (q (q (q (w 0x178448c49298bc2 0x17842f389709287 0x24642f28910928f 0x260c2f2896a9297) (w 0x254e2f089b6929f 0x255e17382eb1099 0x256e47a85e511f9 0x25764db85e512f5)) (q (w 0x25961bc808f14f5 0x2bc0ca8c1b032d 0x1fec32e4195832e 0x65e2f3845f0d0a) (w 0x33a3fdc7cd0b49 0x1a7a133c26704e6 0x27fc2d289698cbe 0x11fc1874a7b93e6))) (q (q (w 0x116c1e74c1b8902 0x2e165c283ce984f 0x199415981cb0b4d 0x30b6249848901d2) (w 0x8b262fca6513e6 0x2b62639c293051a 0x11641f84c818a46 0x185c32a4c8388a6)) (q (w 0x18a428f86be990b 0x2cbe2ac8b2e990f 0x3fc0a9812d01cd 0x2714639883e9913) (w 0x290c2ba4c8b9186 0x323e2918574991b 0x3246492833510e1 0x1ff2649c9ed0919))))) (q (q (q (q (w 0x1b3452b4c958aae 0x325e12081e694af 0x106c64cc293014d 0x32763158c549937) (w 0x327e19585310d69 0x1ff2650c3a913f1 0x16e2651c55f0ab2 0x1eb2652c5930c56)) (q (w 0x329e0068013002e 0x35a654c371079d 0x1b0a03dc09700f6 0x1bc6294cab8d9a) (w 0x32b604d80ce98a7 0x11642bd4caf8162 0xc9619286b29963 0x6fc0e285a51165))) (q (q (w 0x32d621886549967 0x25444b186150b45 0x52a65bc35f06ca 0x1d5c17a4cb98d22) (w 0xb3e16786f305eb 0xb3a3abc61514f5 0xb3e353869f0c1a 0x32ee20d80370719)) (q (w 0x1a8a65ec60d0d3d 0x33061718cbf8d2a 0x1ee03d8c5312c1 0x314e12d825d0d61) (w 0x330e1b1835f0911 0x32f2662c3ad0969 0x8cc3534cbd8c0e 0x187c1bb87c8998f)))) (q (q (q (w 0xb7616e8cbe9993 0x3152665c04b0b79 0x219a666c25d04b2 0x332a667c3050606) (w 0x164c2d14ccb8092 0x183430486ae99a3 0xc6434c86b299a7 0x335e33c89c699ab)) (q (w 0x21c266cc3ad0b91 0x8cc3504cdb8ac2 0x2e443504cdd8c42 0x336e66d89249723) (w 0x33763108b2519b9 0x3400b80130f4d 0x331e11a8cc699bf 0x30da670c4c314e9))) (q (q (w 0x231c5f84ce38a62 0x24e46534bf1860a 0x339634c86b0994f 0x279a673c01706d1) (w 0x1d12674c4090816 0x4c3e04ceb85d2 0x33b64cc8017001a 0x1ff2677c47f0911)) (q (w 0x168a678c51309fe 0x33d634f8cf39726 0x1cca261c4c31989 0x11342b94cf78652) (w 0x33ee1d683ea99f3 0x33f6244859f0d3d 0x274a646cc8d13bd 0x1ce267fc88b0a62))))))))) (q (q (q (q (q (q (q (q (w 0x1e12680c52d0a46 0x21e2681c52d0a46 0x1972682c97d0ac2 0x10dc2384d078c2a) (w 0x2c1413a819c9a13 0x2732611cc251846 0x1b12685c6110d7e 0xc040ce89eb0c7a)) (q (w 0x317c16d8b9a9a1b 0x344630a87c89a1f 0x20da689c9f30b45 0x22a44c4887b1846) (w 0xea41d78ce69a2b 0x19745cf857699cf 0x3466349869e9a2f 0x346e1d4855f0969))) (q (q (w 0xfa2037c06f07d5 0x1d7268ecabd071e 0x347e2e785c904e2 0xf8a690ca670925) (w 0xf8a691c3eb0062 0x299c2464d25871e 0x9d43214d278aea 0x34ae36186bf1a53)) (q (w 0x1aba696c05107c9 0x340a697c5751486 0x10ec3224d318dd2 0xdbc30f85a29a67) (w 0x34de66189449a6b 0x279a1d1c04d0745 0x27fc532861f06ee 0x10a421285b89a73)))) (q (q (q (w 0x34ee29785788853 0x74269ec5570969 0x19845cc4d3f8476 0x350656986849733) (w 0x35162ba8d438f6e 0x1aac2e4833d0b95 0x352617386a09a8f 0x352e2e084410775)) (q (w 0x17c21f84b30771 0x59607281649a9b 0x145a6a7c45b0ae1 0x21b228bc51d07ee) (w 0x118c2c7451d8a56 0x28826a9c5531aa3 0x23aa6aac62b0d22 0x23a430a8d5514aa))) (q (q (w 0x342a4858d09ee 0xef41f2844d08d2 0x17d447088df1aa6 0x1b6c34785d30bde) (w 0x42446682c111a2 0x233c03f81450076 0x48c09381290f1a 0x2fa6abc4e111ca)) (q (w 0x35660d181a104e6 0x11a400b8d5b8a92 0xff46ad4d5d88c6 0x162c36a851a9ab7) (w 0x154e00b85531aa6 0x2f5a5efcbdf11a1 0xd243ad8a1313be 0xb9614281b305ca))))) (q (q (q (q (w 0x277c2c987891035 0xa6447088df0d22 0x233c2f785f511d2 0x234436d868f1826) (w 0xd62172c31705ca 0x233c16088d10db6 0xb940cf80bf04d2 0x155446d88eb08fa)) (q (w 0xfcc6ac851f0a9e 0x212c4668d5b0aa6 0x3e407d88d91aba 0x1e3440c882b01c6) (w 0x4fc0a18073010a 0x137c4728d570fd2 0xb960a486e684d3 0x153e150866d0629))) (q (q (w 0xd1631586910689 0x18541a286c111d5 0x9ac2a7830b11d2 0x90c13d85d3052e) (w 0x17bc470835506b2 0x1b6c34785f511be 0x190c360454f8a3e 0x18541a288eb0aa2)) (q (w 0x153c1468c6d11d2 0xd5444888e50a3e 0x23841ac827b0ba6 0x1a3c2fa88df0bde) (w 0x34089428d8db6 0x38418a850309ee 0xa5c0a2814302fe 0x11bc231846907be)))) (q (q (q (w 0x90c146858f0b1a 0x1b6c1aa868f06b2 0x2f7c15084df11ca 0x1b3c2b5417f956a) (w 0xfdc20b85910b16 0x90e1f2838f07e6 0xa3646782c11569 0x5c429d80931691)) (q (w 0x1c7c38c80ab02ea 0x2054353454f8352 0x47423e89650a9e 0x18540d4827f0506) (w 0xf442c7454f81e6 0x153c46d854d096a 0xc5419f867111b2 0x238c469888f0d36))) (q (q (w 0x17d446f831710da 0x233c16982db0d1e 0xd6c5eb884b119a 0x137c46886db04f6) (w 0x1a4458186b08a9f 0xccc30a88eb0c56 0x153c5788bf311d2 0x237c18b889111ca)) (q (w 0x9ec1ad82db0bea 0x1b6c34785ef11c2 0x153e33984df11a2 0x111c13980570181) (w 0x3542c781430aa7 0x153c415846f010a 0x234436d84df04f6 0x107c0be80a68a9f)))))) (q (q (q (q (q (w 0x34406a82450066 0x5140a1855302fb 0x11bc042858f0b22 0x10fc1de424589be) (w 0x1e3401d83e50966 0x1264121455381c2 0x1c095805f07ca 0x137c0a281430aa6)) (q (w 0xe740f68aae8487 0x12ac15f86930d2a 0x2b458687490f16 0x101c284884b01e6) (w 0x27ac2a8822f002e 0x185414c834511d6 0x19b433988e9119a 0x238c469888f11ca))) (q (q (w 0x147c2c983171122 0xd6a056c47d09da 0xa5e10f82d3052e 0x236c46c811d0159) (w 0x233c19f854d0ce2 0x90c03f80730f1a 0x174c436858f0b22 0x17d446f85ef11c2)) (q (w 0xa5c41584df0d1e 0x4c2056c6db048a 0x1b6c35f88050a9a 0x5140a180e1067e) (w 0x118c23483df0c86 0x17bc4728297015a 0x1b6c12284df0d1e 0x18543488adc815b)))) (q (q (q (w 0x23ac3158bd70487 0x237c2a780ad0666 0x174c2f785f511c2 0xa3446886db0d1e) (w 0x137c134817f062e 0x5fe16188ce815b 0x239c33c8245919a 0x1cc3c64269815a)) (q (w 0xa3609f814301f6 0xa5e03f81090289 0x27dc1f4428d851a 0x163c2348c570ba6) (w 0x147c29e88eb0da6 0x4ac02f88db17de 0x2a6c07d81330f1a 0xa5c146811501d2))) (q (q (w 0x2faa1efc4df119a 0x153e36989eb0602 0x23642a78c3511d5 0x1e34092867f11b6) (w 0x23441ef814500e6 0xa5c14688cf13aa 0x9a4474817f119a 0x239c26f889111ca)) (q (w 0x2382134c86d015a 0x30c42e985db0b96 0x9ac13286c50a3e 0x1b4c1aa8359033a) (w 0x19e44748c3511d6 0x236c466867f11b2 0x275409282c311a2 0x1fc039878d119e))))) (q (q (q (q (w 0x239409f8145022a 0x2b447384df1122 0x6721efc26910da 0x1b141aa835904d6) (w 0x2fbc475851f0da6 0x4ac46888db186a 0x4543c688cf13aa 0x2a6c14b828d01f6)) (q (w 0x137c44888e5119a 0x9a443680ad11ce 0x239c0bf83df01d2 0xc14122417f815a) (w 0x275446886d906aa 0x239c134817f11d2 0x49c3c6417f815a 0x233414b828d0246))) (q (q (w 0x239c0bf88cf0586 0x239a056c4df015a 0x233c4ea82c1156a 0x1a12134c8d102ff) (w 0x3c045428d8bbe 0x1fa409f81430226 0xb0c33688e687bf 0x154e4678679119a)) (q (w 0x2b822b5c8210d69 0x239a373c3711a1e 0x2754468474993aa 0x1e2e33888e68eb7) (w 0x174446f86290485 0x1bc424848058cde 0x1a9c4078a790f96 0x259615286a49033)))) (q (q (q (w 0x204c2d185ab0cbe 0x123c3ca8acf0f9a 0x305a4fbc37108fa 0x1a9256ec65f0cca) (w 0x2b3c40884910cc2 0x2c0e2d187cf0f9a 0x212c5efc2f11031 0x236c095878d0206)) (q (w 0x38433988cd13ee 0x13840a2814301d2 0x154c47486150c06 0x2b446b88df06e2) (w 0x168c3308ac68c07 0x1a3a5f5cadd0d4a 0x168a60bc4e10db6 0x27cc570496992d2))) (q (q (w 0x3504407896915c3 0xdc43018c1711ce 0x5fc46880ad11ae 0x154c47488df0c2a) (w 0x233c161878a8c07 0x28fc0a28a9b0f17 0x180e2b6860311b2 0x236a51fc67b11b1)) (q (w 0x1e345328a0f0256 0x233434281090ff2 0x50c07080e90586 0x315c46d4a9b919e) (w 0x2a6e0748a9b099a 0x1b4c2a78d0d06a9 0x78c63182b29a1b 0x21b409181270f1a))))))) (q (q (q (q (q (q (w 0x233468688eb186a 0xe5c47088cf0586 0x1a143fb89fb094e 0x236c618847d0a3e) (w 0x51409d84cd022a 0x28fc33788e71536 0x235c44888e50c06 0x23442a988e9015a)) (q (w 0x305c473460382fe 0x180c51fc5d30bce 0x5fc46880ad11ae 0x21b461a88ce8c07) (w 0x34366a586be9537 0x233c15982c31199 0xd541ad832d157e 0x22a6a0c8e518c6))) (q (q (w 0xd3c0d3804f0192 0x18541b885aa809f 0xd4c51481e111be 0x30e415981cb009e) (w 0x91446b889111ca 0x27cc6a0857f18c6 0x4dc47386850ff2 0x5fc46884e10272)) (q (w 0x2b42a988e90c06 0x355e0748c569a83 0x1a926accd41027e 0x1fb440982ad0b36) (w 0x1e643c78acf0dfa 0xa645af8371091e 0x1a441aa82db119e 0x2fda352c6db08fa)))) (q (q (q (w 0x1de26adc47d05b6 0x20144704779872e 0x22c02980550ef2 0xd6c612827b1056) (w 0x239435283171ab6 0x1b6c46b80631122 0x3a46ac88e7156a 0x23a4056813f0fd2)) (q (w 0x180c0bf88d10aa6 0xaa43cb408b9a82 0x237c30a89f7054e 0x23a433988cd0cde) (w 0x1a9605688d70aa6 0x1fe461c89ff16d5 0x239c1618685119a 0x154c47486910d4a))) (q (q (w 0x144091878d119e 0x23a454d86030116 0x1541dd408b8aa6 0x12e425d854b0d4b) (w 0x27cc4ff89688ef3 0x4a453e48058c2a 0x206c4f04969899a 0x154c47488cf100a)) (q (w 0x235c33788df06e2 0x236c4b4886d015a 0x1dc23a4a7d8116 0x104421b81250f1a) (w 0x12d42c784b900be 0x29f254dc4cd0b1a 0x2b436d8a9b0a3e 0x236c301817f11a2))))) (q (q (q (q (w 0x25a44364a7d8116 0x30dc55ac8cf0656 0x35061c884b4984b 0x13343018063079a) (w 0x1a7a6acc0ad11ae 0x1ac46ac8d5b8c92 0x1df4612851f156a 0x1fdc40089ff1426)) (q (w 0x29f447386850ff2 0x23a4348808b11b6 0x179c473408b8aa6 0x235c51f808a94fb) (w 0x22e0bf88d1015a 0x23440568a3f11ad 0x6741224a3f82fe 0x23941ac835b0666))) (q (q (w 0xe643a24ab59122 0xf3430e80eb01e2 0x117c0cb8c571982 0xc0c41582571096) (w 0x223c4728b1d033a 0x27fc44888e311a6 0x1a14400877d0ff2 0x1b4c55a827b048a)) (q (w 0xb0c33e88cc8e8b 0x2c7633788e7119e 0x185458d81971055 0x239455a827b0e8a) (w 0x23a430180631122 0x5fc46886d30aa6 0x235c04588eb147e 0x1d1658e88df015a)))) (q (q (q (w 0x1ddc15489f30b55 0x20ac22f83cf13ee 0x1b4c44888e51636 0x212a55ac61506e2) (w 0x27de5f989f701e6 0x224447286c10c7a 0xccc4fb4c258da6 0x180430a8ab5184a)) (q (w 0x237c46b889111ca 0x239c60b8673119a 0x23a40568b1d0e8a 0x234430180630aa6) (w 0x22c4758a3f02fe 0x1d1621b84b48aa7 0x154c46d854d1535 0x2b404588eb0da6))) (q (q (w 0x22e301817f11a2 0x2332029c0530ba1 0x233c16180ad8cfe 0x5fe473808b11b2) (w 0x154e0e586fd0559 0x22c46c867102fd 0x5fe15c85bc8117 0x1f4c25184a90cca)) (q (w 0x27ec252460393f6 0x1a443a749f78f66 0x2a6e5008576947f 0x1a9a55ac6610949) (w 0x2c76173861519e6 0x23a24fbc9f70ae9 0x350c2bc4c259686 0x35762f088de9ab3)))))) (q (q (q (q (q (w 0x28fa6afc45d11ad 0x2c6440d4a3f8a62 0x358e4ef86911ac3 0x19845a94d6585e2) (w 0x147628e88da9acf 0x1a126b4c6cd0d81 0x116c6ac4d6b8bce 0x1dc0a24d598bce)) (q (w 0x1e326b7c1031adb 0x1b4452a4d7181f2 0x35d628f8bcb1ae7 0x212c30a86fb1681) (w 0x237c13582db17e6 0xd64360835511d2 0x1b4419a866d0cde 0x35de23e889111ca))) (q (q (w 0x284c25282b70d65 0xa9c2464d7993f6 0x35e4404878f0d46 0x2f5c6bdc47d0d22) (w 0x23446ba8d7711d6 0x237416188e70582 0x236c3c588d90116 0x174c3ab4bd7919e)) (q (w 0x1b44337868f11be 0x27f424688eb0552 0x2994410866d11d2 0x14ac252879d167a) (w 0x11f45eb886d023a 0x236404588dd11b6 0x239c16088d10f16 0x190a5ebc8cf0586)))) (q (q (q (w 0x31fc35f84410b82 0x118432e4c7f896a 0xd6c415827b1aeb 0x35de44888e51636) (w 0x31161838c4517e5 0x35dc3f5846114a1 0x174c30a8c7f0a3e 0x23944488b1b1056)) (q (w 0x311458d882b035e 0x22444728a1110da 0x12ec02a8d708fd7 0x4a40a187e9027e) (w 0x35c637a881a94a3 0x1a44528886d13fa 0x19b447487eb11d6 0x1fae33788df0d1e))) (q (q (w 0x320c04ac7050129 0x147c2bb846108b2 0x7340a688eb18fe 0x5d40b889fd039e) (w 0x1c645098a73055a 0x205440488130dfa 0x234c0d686150d4e 0x19bc46f829911c6)) (q (w 0x53617888d901e6 0xf7c0cf80c906b1 0x1fa409f811301c6 0x147c6b283170286) (w 0x12ec25c88eb07ae 0x21b40948a110286 0x1a3c3f5884b029a 0x53633688e90542))))) (q (q (q (q (w 0xeb446f8ba511ad 0x1abc31588e10cde 0x12ec25c83910a3e 0x2c4c4fe886d0252) (w 0x1a8c404880f1426 0x23ac34888d905e2 0x19b4474814d0da2 0x1a7c3378b7e87bf)) (q (w 0x21b44fe881b13fe 0x1a441ef884b14a2 0x23a40a686d111d6 0x23444738bd70cda) (w 0x1e2c46782c10586 0x79a0a6c08b11ba 0x1e3407289e50cfa 0x4fc0288c390566))) (q (q (w 0xf7e0828aeb0606 0xf7c46886730e91 0x2e821efc14d119a 0xeea382c28508c2) (w 0x1e2e25d84b9087e 0x48c09380770f19 0x50a3f5c13f028a 0x294603589e5824e)) (q (w 0x2dfe31683950b71 0x1fac08480fb0f19 0x6d4436882b14a2 0x14ac4f147eb835a) (w 0x2f5e43688db174b 0x31fe08a8123024a 0x35726b2c11d13c5 0x53446686850cfa)))) (q (q (q (w 0x35f63db8ad31aef 0x454093812b17ad 0x357e6af882a97af 0x2f5c0a1806b00e6) (w 0x360607d813e9aff 0x360e6c087e90f19 0x51414b80771abd 0x360c63f878d0212)) (q (w 0x1fac6be857b1afe 0x233446c83df1096 0xf7e04588dd029a 0x147609181250a39) (w 0xf7c4fd87f71aed 0xb6c1828c2487bf 0x309602a84ba8fd7 0x239a63fc67911d1))) (q (q (w 0x23341ef8d5f8ce6 0x350c2bd43df829a 0x4fc02881449aef 0x2d4c33089f69afb) (w 0x275c64385b89aff 0x19fc1ef4c87872e 0x1c5a0a6c14d119a 0x239c47488df1aba)) (q (w 0xb6c33e814d09c6 0x239c4ea88d1060a 0x1fe238bc14d09c6 0x23a42f086850eae) (w 0x72c0f186cd11be 0xcd438b82b306aa 0x14ac43689d511a2 0x236c04588dd1796)))))))) (q (q (q (q (q (q (q (w 0x53427188e709a2 0x27562f08c308e2f 0x138c3a44d8391be 0x19f46c14749829a) (w 0x236409d81150e2e 0x236c27188e709b2 0x1c5e03f814d09a2 0xdac6c1c44d07cd)) (q (w 0x30c424485710ba6 0x27ec2958a650f66 0x17c5eb886d0f3a 0x1cc09d8115024e) (w 0x1d941bd4bd788fa 0x2d143534d858dc6 0x69c50486c69b0f 0x4ec19a80851b13))) (q (q (w 0x2f2c295851d10da 0xc3a28ec8db0a3e 0x1fb41bc89d90d26 0xad469c8d0f13f6) (w 0x30c43fc87f7023e 0x11f42eb85930d0a 0xf841ea8d1e856b 0x4ec08a89d4861f)) (q (w 0x23a415a88e1061e 0x238c469888f0cf2 0x19f428e88df01b2 0x2f5c38b878d119e) (w 0x236427188e711b6 0x23740a684d109b2 0x138c473875b0116 0x326c06842b5829a)))) (q (q (q (w 0x21b41f380b101aa 0x6d40d6844d1056 0x128c2ba85710722 0x11842bd430f9096) (w 0x2c441583d5836a 0x14ac4368335034e 0x2344187851f1796 0x29944fd87b50e92)) (q (w 0x315c24685d30f1e 0x41407d884b0f1a 0x3a409a81390212 0x11f404588dd056a) (w 0x134446d84d911b2 0xad60a684e311ce 0x912187ca651681 0x53427188e7056a))) (q (q (w 0xad66a18570848b 0xdc45af43e18a56 0x15c43da8a650912 0x186c557451d88fa) (w 0x27fc66086a70c3a 0x212c12b86850ff2 0xc14181819d11d2 0x234c44788e505b6)) (q (w 0x139238bc89111c6 0x22c34182c3015a 0x2b64678245029a 0x239c3a4c6d10d85) (w 0x14ac4368335015a 0x147c04588dd11b6 0x21b413b8b00815b 0x212c2bd81ad0d8e))))) (q (q (q (q (w 0xc04181819d13d6 0x2f3a3adc89111ca 0x9ec639865b0c52 0x20ac436833506a6) (w 0x23942bd81b5035a 0x317432d48e19122 0x30b24eac35304f6 0x27ac0f088df06e2)) (q (w 0x212c08282b313aa 0x29cc5ce875b11c2 0x20043ff8a6513e6 0xb0c34288cd0ff2) (w 0x134c46c88e70bce 0x239422d80ad098e 0x53404588dd1122 0x147c467824511ae))) (q (q (w 0x18c65488de815b 0x786159813b03c2 0x12041b683731a61 0x1e34020848d0926) (w 0x223c07480fb0212 0xd4a3adc8e311a6 0xbc5148355009e 0x1d6c159813b03c2)) (q (w 0x1fe44008a650efa 0x116c2f386850e2e 0x147c46b889111ca 0x14c4436852d0a46) (w 0x239c298886d0252 0x233426388d909a6 0x2f2c26988e70586 0x22c46e80ad11d6)))) (q (q (q (w 0x13e4678245029a 0x29f2056c4ad034d 0x179c6af41e18da2 0x35e440487ea8e2f) (w 0x136c46d88d908fa 0x13c467814d09a6 0x1d6e18288e90d22 0x1c5e122871711ad)) (q (w 0xb6c3ad8c2911cd 0x14723adc30511d2 0x2364582882b08ba 0x134c26d86d111b6) (w 0x353a3f5c89111ca 0x237e342880114e6 0x23ac4f587eb11ce 0x239418087170eb6))) (q (q (w 0x53404588dd1122 0x1c5e027824511ae 0x14723adc11d17dd 0x136c46d88d908b6) (w 0xb0c473851d89a6 0x22c46e8717119a 0x233c12288d7029a 0x35646af4717809e)) (q (w 0x20ac0d7886c8fd7 0x23941aa8b1b066a 0x78446f482b9122 0x1fac33988e71056) (w 0x91446b808b11ba 0x31fa0f0c717009e 0x284c1aa831713be 0x237422d85710f66)))))) (q (q (q (q (q (w 0x13c12288d70116 0x1c5e0f088eb0e2e 0x116c3f5c5e70569 0x237436b88e71057) (w 0x13c12288d70116 0x236428e86dc91b3 0x22c46e81e10e2e 0x534027824511ae)) (q (w 0x22c28e88dc83c3 0x239c027824511ae 0x233c0f088cd0586 0x3a459c404f829a) (w 0x123c15485a6829b 0x172406685ca83c3 0x18ac59e856a848b 0x27cc0f0451d93ae))) (q (q (w 0x179437341e194ca 0x13e02782688ad7 0x9a608180770275 0x12a2373c4450c85) (w 0x17846a14717872e 0x237e598857491b3 0x1aba2f4c5e90489 0x10bc21a48e18c62)) (q (w 0x284c4fd86310726 0x238e52d85b8885f 0x2d1c4eaca9f0ca9 0x9ac5f94a7d8c56) (w 0x2d5c19a83550d8a 0x2c066398352953f 0x2bf64fd87d315f9 0x123a58dcb590d61)))) (q (q (q (w 0xdc42494b31958a 0x164c2ea85a49673 0x148424189f696b3 0x2f2e50086a696bf) (w 0xd6c1aa82d7157d 0x31fe36d858c97af 0x23c264dc07d1611 0x19b44b14ca98ce6)) (q (w 0x249c1608ca89a3f 0x1e745328cc29a63 0x362e3ca8cc29abf 0x17a26c6c2c1124d) (w 0x138463f4d8f8c52 0x1b1413b81a698ff 0x364e0d78b5a9b23 0x33126cac2c311e1))) (q (q (w 0x6b44fb4d9789a2 0x366e08e8d998a56 0xd7c1b085e71711 0x18ec1d585c89b3b) (w 0x36860ed82b29b3f 0x234a506c0a11419 0xd842534da38112 0x7fc2e54da586c6)) (q (w 0x5c006835c9b4f 0x36ae03183ca9b53 0x34da6d6c30b0d51 0x250269bc7f914ca) (w 0x135c26c894d1b3a 0x34de400877d1a6e 0xaca6cec0890281 0x348c6924bd797ae))))) (q (q (q (q (w 0x12e421f84ba9a47 0x3496270813e887f 0x234a6d7c0830275 0xa643f64db18bf6) (w 0x4a426984b89b67 0x36de0d885749b6b 0x36e61d685ef1579 0x16e26ddc66f12a1)) (q (w 0x17c44694dbd8c52 0x23c46d987c69b7f 0xd8c339866f196e 0x36fc4aa4db386ca) (w 0x258c3488db29b7f 0xd8c14c866a9b67 0x25026e0c69106ca 0x30742dc4db19b62))) (q (q (w 0x30761b283610fa6 0x370e25a805f0971 0x2e226e2c21f03cd 0x249a5c4c35f06c2) (w 0x371e4b382e70da2 0x168a6e4c0710285 0xedc2e7469d8d3a 0x373602e84ba9b97)) (q (w 0x373e2d189f50ca9 0x251417386fb1985 0x1854339867111e2 0x36ee33689631b76) (w 0x19c44a28d5f16a1 0x1b6c6984d5f86c2 0x174c3368db29a63 0x2ea465b4db38d1e)))) (q (q (q (w 0xd844a885e3078e 0x14a45464dd186be 0x1df440086849ba7 0x375e03882149bab) (w 0x376626880730285 0x173a6edca2906a5 0x1aa26eec3b103f2 0xa643c44c47988e)) (q (w 0x4ac6d289489bbf 0x35ac4a04da5822a 0x39a69bcd3709be 0x84a6f0c12501f6) (w 0x4c6d44de38396 0x84413683589b53 0x36a64ac8da89bcb 0x512313c2530c4d))) (q (q (w 0x368e69b810d1b46 0x3a433c8ac7196d 0x25442f0835f06c6 0x2b1e6d189450cfa) (w 0x368c69b8bbd07bd 0x18c0a243df958e 0x1a14400877d0796 0x25042f3835f06c2)) (q (w 0x50a563c3df1a6e 0x36941e58da380c6 0x3ec4fd877b06ba 0x123c3c787950212) (w 0x2b1c074810d128a 0xd841ef89410bce 0xd7669b835f06c6 0xf7e2a2854b1b51))))))) (q (q (q (q (q (q (w 0x2b1e21c843b0d89 0xd7447882c31219 0x34de04483ea86bb 0xb0449386db0b1d) (w 0x32da6d2c67311e2 0x1a3c3e685d30bee 0x3cc248808b0f2a 0x214c654835f06c6)) (q (w 0x141c284857d128a 0x3632045cda50a02 0x19cc47885910db6 0x24341ae895f0116) (w 0xf7c5a889488117 0x32944b38c1d0a3e 0x25443e989fb06c2 0x19c433789451b7e))) (q (q (w 0x174c045835d12be 0x22e1ae895f0d1e 0xf7e1ae868f12bd 0x19bc65b85d512a1) (w 0x117c32d457d8cda 0x15f44af4853850a 0x36fc04587c706ba 0x34c41ae895f07be)) (q (w 0x22e1ae895f121a 0x16042a38db312cd 0x18546aa896687bf 0x258c4aa89511a56) (w 0x19b42e985f10bee 0xf7c1fe844d0d1e 0x24341ae895f0116 0x257c4868d3111a6)))) (q (q (q (w 0x1afc4b343df86ba 0x10e421d8d311b66 0x257c48683df1b52 0x37421efc08b06ba) (w 0x257c347866d0bee 0x11a44a0844d06ba 0x34c4469808b07be 0x13841ae895f121a)) (q (w 0x2532045c35d12be 0x1dec2e9808b1712 0x362c269868f1b62 0x21d21aec671128a) (w 0x14a4295896714aa 0x36ec6af89270a3e 0x22c4a6835d1292 0x37046e386a68117))) (q (q (w 0x254456786151026 0x19cc3378cc311e2 0x22c4868671128a 0x291435a408b9a3e) (w 0xf7e295857486bb 0x6122bec3bb0969 0x17844a84875820a 0x249e0fc821291a7)) (q (w 0x22c4af867d11a5 0x2506571848891a7 0x22c4af835f06c6 0x253433f8944929b) (w 0x22c4af8d9511a6 0x1794342408b921a 0x243616986a891a7 0x162a4a6c1ad1a89))))) (q (q (q (q (w 0x2240a149518a3e 0x1afa4b3c4df12ab 0x57416c4a458a9a 0x29560ac82d882bb) (w 0x4c00680170f55 0xcdc6194b899312 0x3ec08487aa983b 0x3e408187aa9953)) (q (w 0x330e1358644996f 0xe3a548c2891521 0x2d3224cc03b0932 0x2aba5a6cb41035a) (w 0x214268fc3230652 0x9840f94d318622 0x168a6afc5b90b7a 0x1a7a6c5c61515c2))) (q (q (w 0x11946324d8d8c36 0x34be3488d2e98cb 0x1bba5bfc5dd16fd 0x58a6cac0ed01ea) (w 0x11a400942d785ae 0xb4c1164da588c6 0xd4015820e9b53 0xe4016820e9b63)) (q (w 0xb5e16b81a09b67 0x1a446ddc2f10d45 0x22426c81449b7f 0x11740d785789b83) (w 0x4fc04284e49b8f 0x11243214dd18276 0x17dc4474de784ee 0x1e6e23e879a9bd3)))) (q (q (q (w 0x228a6f5c5fb111d 0x17c44474ded93d2 0x2fe65fc85bc9bdf 0x16f26f7cdef116d) (w 0x37c60e281c1072e 0x1a7a6f9c0e9141d 0x22cc30a8cb31726 0x18545708cb29beb)) (q (w 0x37de1b885a695c3 0x30c26fcc1c5037e 0x29fc2524dfb8a56 0x37f620683c694ff) (w 0xaca6ffc1b516b5 0x31ac2dd4e018212 0x37a66f48df498d7 0x7140e1847d0f11))) (q (q (w 0x2d1c6c788b69c07 0x14a43574e058d5e 0x11742bd4e078d22 0x22cc30a8cb29c13) (w 0x22cc2f08ae09967 0x19cc4608679118a 0xb0c44b4ae18cfa 0x224c33888c11c17)) (q (w 0x224a706c8a715c2 0x32ca705cae11c16 0x383e44785d30bee 0xfb2705ce0b1181) (w 0x37c46f74e118826 0x225c160889a9bdf 0x37ae6f588a29be3 0x38142b8864b1be9)))))) (q (q (q (q (w 0x1ed434885291c0e 0x37b44594e059036 0x1b44347866f09c6 0x22bc7028ded9192) (w 0x22be70681bf182e 0x381657082c11125 0x22bc70186911bd9 0x38340df8e051136)) (q (w 0x37b64f98e0e915f 0x174c6f687d51bdd 0x22be4578deb115e 0x224c45782c31181) (w 0x1892457c89715c2 0x2ef2460c42104a6 0xb0444b4bbd89be 0x4ec04484e4912f))) (q (q (w 0x37e44594deb827e 0x19b47054ded9146 0x2cea457c8af118a 0x10e42c84b3b8516) (w 0x380e34b87889bdf 0x224a67cc51f19f1 0x37b244bcae1112e 0x229c2e985f70bf6)) (q (w 0x178c6fc4ded8ce2 0x22cc4518671114e 0x22ac347866f099e 0x19bc4594df9915e) (w 0x2314348869f0c2a 0x37e436886d71192 0x20543a087cd1bda 0x223c44b889b0dfa)))) (q (q (w 0x23143488de88e83 0x174c36886d71192 0x37a657088931be2 0x514622820d06b5) (w 0xab43cb80e91192 0x211c45d81bd0386 0x17ec45183710f46 0x32cc3e78acf1166)) (q (w 0x1d042e98de90cde 0x134c33688c5037e 0x2b8444988af1156 0x225c44d8671114e) (w 0x387 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14499438098204019703812),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(20,126033025614159698469126149),(39,168),(41,1071983718195863687),(55,70125667467947571359654023),(61,5030552625516973389041000359534712),(69,67),(74,15089778950056423038980),(85,3189150858733221330172583010611119795462086660),(86,65592158710366117957910670),(102,1121523314164293729),(105,11806208975238779371537),(111,130869245464505973024653331),(165,1711436586065633340),(166,10066501641),(174,855787295844065427),(178,981886983952621719),(190,8154397711225463095432),(191,108202698242201285109932055),(202,26125523834744210752942738446213621525698821931025),(203,544994933439070225),(206,8633945525140149616802),(225,1121524411661778979),(232,1315079681447600132),(233,1315106069726666756),(240,1032473428562000832011971362869),(242,810742502202318980),(243,1026915284316102788),(244,1026919682631049348),(249,1324087980348203014),(253,140754200363233),(254,126455515504774),(268,14499618255385133416482),(287,129359047465727611898200076),(289,38388006954236044078727216),(290,1121527164670107745),(307,860283745827127432),(308,86321730297989),(326,206716307038281),(331,118760746164357),(346,544992736026804304),(359,7707625167040814653217575153188892),(360,128150638163960843855085594),(363,549711270947250233615007760526),(366,208915598417979),(370,1042370297902406326266942881811),(375,1711436586065240109),(378,117268165960611931365933084),(382,8633927506343123763357),(383,9335106447525834768546),(390,37782658398028115705462816),(391,1878047779361038365),(393,116553870221365),(394,1135011022027219100),(402,14093884496543291498527),(414,1121523314164293758),(418,38388006945228844958466096),(430,38387453493361538668937248),(435,887298196832829572),(436,896305396087570564),(445,11953940561512800755716),(446,11953940565911115702276),(453,954875284611965060),(454,1026932878649892996),(455,1026937276964839556),(465,12027664488512367419431),(466,12027736546106405347334),(467,12027736550504854511622),(476,963883583378350214),(477,1035941177416278150),(478,1035945575865442438),(490,193520556285969),(495,1585320400987095071),(496,4464580493531111096351),(504,15053020595190753755202),(506,923326993851793540),(509,932334193106534532),(512,986377388634980484),(514,119860593524899),(532,13208337187768711651407),(535,124826276771591383612514377),(537,7933005284632488460420),(538,124825649582289029129879566),(543,118761685901462),(581,240188780588241035894852943892),(588,1026942224767164565),(606,8191327264457543041159),(609,1040453574143418569),(629,15495814512753716641818),(632,139654688407678),(651,1135030266232471708),(654,38387195225429859696713790),(673,16710795318),(679,631420150497895528918162882708),(681,15975623494759893843988),(693,6678284371163511169097),(702,69521425955105635424600198),(714,1819510331262394434),(738,2924887),(756,1121527164602982497),(769,124825428261900238379860023),(775,9298226493818341236872),(786,130307430383788),(787,138554371571853),(796,13503584176538181550126),(800,139654017630382),(801,131407076245678),(802,139654017433774),(819,2109625640725028670359478737354774),(821,1927607717301207090),(846,881451091441421184915596673085),(850,1035941177416278153),(868,1157565308677881920),(881,14351864145614343290884),(882,8191210140077953040531),(883,131407076384942),(884,14647012050793696116740),(885,37782916814587380084842556),(886,14942159955973048942596),(887,15089733908562725355524),(888,13134568226422340083780),(889,14352044302795457003554),(890,229256563998821),(891,136904231616608),(892,4612235510914549817373),(893,187475122028604),(894,3547445),(895,1860034480363323414),(898,3984965147613185966097),(899,126941195826498353548787724),(900,126035017979635242799349786),(902,3252501),(903,14462490564662384541702),(904,3252503),(906,3318043),(907,12618036868861838041110),(908,3547421),(911,3547423),(912,3350817),(914,3252517),(917,3252519),(918,14352044320389790793794),(919,14499618272979467206722),(920,14610298719827390726178),(921,14905446625006743552034),(922,15089914065743839068194),(923,14794766178158820032578),(924,14942340130748496445506),(926,3350833),(927,1391681010038964244),(929,869299194304995473),(930,999917878962168015),(932,1148554809076883646),(933,21103725755664602793293956060455157782),(934,14093884498192089227295),(935,37783433305411991298629661),(936,3252537),(937,15237560095721782919194),(938,15385134048311459332122),(939,1878069771070382116),(940,129202415255684),(941,3468379745757912358932),(942,95668787273862),(943,38388006895679900322340881),(944,3547457),(945,3187015),(947,3252549),(949,3252551),(951,1787985133870800962),(952,3318087),(956,69521536635570077278847113),(957,3481929),(958,3514697),(960,15827855906080488570906),(961,80273342496875),(962,14610298737421724516418),(963,1837524729771876418),(964,1878068121400131634),(965,8486475169636828758150),(966,92368775725188),(968,4612231011162609188924),(969,136901277941812),(973,31133566489239492302766102),(975,208915733127276),(979,1026900988382969956),(980,900800198816596040),(981,954843394345042004),(982,864771401797632064),(984,1134987379439861884),(989,5152256973057601479186210794143804),(990,1143994578694602878),(992,963850593599782998),(993,80273342496822),(994,1035908187637710950),(996,15385071003414905397316),(997,3449189),(998,3481957),(1001,3383655),(1003,3449191),(1004,3481959),(1006,1008886589873487968),(1011,24764162152),(1012,14496743557),(1013,544988887534665801),(1014,1860053722890649650),(1015,810728206269186100),(1016,657604719426961424),(1017,4464575988282216226838),(1018,37782953658532082641051652),(1021,15680218908594258329636),(1022,1117012568181407864),(1026,1878069771070382148),(1027,574473093641759578005508784260),(1029,4612235505416387600413),(1030,571997214337965579348380541060),(1035,3137893),(1036,309517654655852341340257353748),(1044,111225787558994202944086033),(1045,66526963810377),(1049,12080586817),(1060,8486403092793753395252),(1065,13577299091388744867857),(1066,9445881505702947012766),(1082,990895284262510746),(1083,711649014467035166),(1099,532515),(1104,8052963392049551181626759792738308),(1111,712739),(1120,15906668685),(1129,206716307021897),(1130,1035926878865449012),(1132,23690420325),(1135,4686022487209387999264),(1136,1720444884831944783),(1137,12654961887705280823366),(1145,9371972920119111884869),(1158,9445872506202152755387),(1159,139642339319839),(1171,8560329674634894049415),(1172,1026919679208005684),(1184,544992735221399620),(1185,125352446599222),(1187,125357748330601),(1189,1026930674324283446),(1190,4464580493531580456989),(1191,8412670170691841892436),(1192,1013430876934635615),(1193,1135032458745421929),(1194,118760746066070),(1195,810733703222796349),(1197,8412616116501197168692),(1198,9298185943824139755625),(1200,1116972980930379896),(1202,14020088513050138026021),(1203,123708548391062),(1204,15101255839),(1258,1724939137671037008),(1259,12618036868861838114889),(1260,12618036870511105556559),(1261,126451958226998),(1262,846776247090651269),(1263,1720444885033271358),(1264,14093884498192558907423),(1265,1540282755446382614),(1266,118757927223431),(1267,14021056788619290386500),(1268,563005484463366180),(1269,9408893426020367302818),(1270,1720444882952806462),(1271,69823140833611887920095368),(1272,9408852908468805959873),(1273,3416421),(1274,3023205),(1275,3579091736498884837398),(1276,1148536666665377990),(1277,3383639),(1278,14093884498192760234015),(1279,3416445),(1280,3121505),(1281,4612235516962065334352),(1282,4612235516962065334304),(1283,7121298999746523095177),(1284,131401304367238),(1285,1720444884832018494),(1286,544759511306613043529272934533),(1287,186922815889428),(1288,140202229817503),(1289,3383679),(1290,3137917),(1291,4686035992508765560861),(1292,235303877951589),(1293,113260906135695),(1294,12617964806318856790047),(1295,3121521),(1296,4612235518062315241552),(1297,136351589564536),(1298,12147720312),(1299,1157562001754161216),(1300,8633945526239057166495),(1301,13208364209916567396422),(1302,136903760969800),(1303,119305065365576),(1304,136903761068104),(1305,119305065463880),(1306,977380080823631924),(1307,3137913),(1308,2810197),(1309,1157562001888608320),(1310,9298023808193998979227),(1311,4686035998005518393373),(1312,2892119),(1313,3137889),(1314,1153061708313141463),(1315,9408852909568586088641),(1316,1148554809748234456),(1317,29319919496390568237596692),(1318,65288635762665729982627870),(1319,13577348634285194215472),(1320,118757927297159),(1321,119303454769224),(1322,855787295844049043),(1323,1148557007630377119),(1324,1157494381789249600),(1325,2941271),(1326,1153058408301666473),(1327,9445705836175588655158),(1328,13134550210373355077668),(1329,9445705830128274702366),(1330,3416405),(1331,2892117),(1332,208915598884965),(1333,228704928792608),(1334,187473242751008),(1335,3579091736498885148704),(1336,1044962121573015718),(1337,3514721),(1338,1040450275608436886),(1339,1720444885033402462),(1340,3449173),(1341,15385147566807795408932),(1342,38387896264764402701156432),(1343,115465033918161135642271766),(1344,1153061705292841119),(1345,977386678698704960),(1346,1144033610820223048),(1347,977367987001032734),(1348,6863004042621361627236),(1349,14093884496543291547703),(1350,14093884498192558989367),(1351,81919253839900),(1352,8633945523490613698722),(1353,977380083239551028),(1354,7822288786995836600404),(1355,8117540287063462060180),(1356,977366887489404956),(1357,1715924790650994720),(1358,900801844728102964),(1359,633902377769191265085330546845),(1360,136901278269492),(1361,16711122996),(1362,1116974629257904180),(1363,139104864895060),(1364,16979525716),(1365,139100301197364),(1366,16979230772),(1367,2150158270771006118241827568320546),(1368,16979525684),(1369,136902620020788),(1370,1540298698834763798),(1371,945888953394594153323787960340),(1372,86321730314376),(1373,1720444883556876350),(1374,8560262140434176327816),(1375,1053947328648847525),(1376,119310501478486),(1377,119305065381960),(1378,12581165904211053658180),(1379,1153061706366836926),(1380,572025879065829456),(1381,13208422760010325221446),(1382,3579051200253008281620),(1383,3514709),(1384,127554691555464),(1385,3449209),(1386,544992735221399572),(1387,8302007728899599098006),(1388,1720444882952871998),(1389,38387859348752758043295792),(1390,37782916805580179890470932),(1391,1040442026653720711),(1393,22885113960),(1394,8560158544446727987336),(1395,115465033918152339079282710),(1396,136902083379264),(1397,118759403790472),(1398,83021986971678),(1399,954846142989500446),(1400,1153060605781213341),(1401,13208364209916567248966),(1402,3121529),(1403,7969952819276588228756),(1404,64685205987628932890542096),(1405,963875879145365557),(1406,124825649627337670324174870),(1407,118760745910417),(1408,70729281746455554384216209),(1409,2535568626940742438815529783754772),(1410,77379886400861957086527633),(1411,9482747966750613733440),(1412,118757793005701),(1413,9371954918370892693659),(1414,3449175),(1415,1724930340168548374),(1416,1724930340168548422),(1417,3449161),(1418,3726679198787328065568),(1419,257520848090832965900962103304),(1420,229256563998780),(1421,1616862093402554430),(1422,37782769240641936294420533),(1423,194072191909948),(1424,4612235510913610252320),(1425,11990861078954968186946),(1426,13134635782615975370788),(1427,12618144956902162473030),(1428,2793801),(1429,12581147876616525365316),(1430,8560081976655388745861),(1431,1139531116677685405),(1432,267426484283635822124312592404),(1433,210562987049040),(1434,4686035998007330529311),(1435,188572754493520),(1436,1531279404348022804),(1437,7674633757517367353480),(1438,3514711),(1439,9445746396616225038537),(1440,1531270608053510173),(1441,208915733127228),(1442,209463475306528),(1443,1720444884832018526),(1444,17613853160286055090968586459025743899),(1445,8412616123095850721344),(1446,29319919496391666742583325),(1447,125352715067446),(1448,1540282755446382662),(1449,4612235510914549776416),(1450,38388006954236043609112624),(1451,77379886400854259230040221),(1452,1603340847884836900),(1453,1585320401456857105),(1454,1040449724777824310),(1455,436899197472735254),(1456,1531279404348096585),(1457,3121493),(1458,117653516066869),(1459,14021056788617746677780),(1460,8191210155471250104470),(1461,208919893876858),(1462,1026930674592751688),(1463,8412616116498780954676),(1464,1026930671908069430),(1465,1711436586065436741),(1466,186926976639044),(1467,6641476438213530296372),(1468,3547447),(1469,70730683680981960566825122),(1470,1026919679476473908),(1471,1612345298024783945),(1472,115459537063183033564086382),(1473,9445809432165856116880),(1474,31435650338658765123092488),(1475,12581147876616525348872),(1476,981901280825409620),(1477,4612235504316674703380),(1478,4612235516961259929620),(1479,1855551773201834004),(1480,940942028867007175288410374204),(1481,3121509),(1482,936835043887792261),(1483,37783433323421443348201508),(1484,563016480854794300),(1485,1878069769795043388),(1486,3481969),(1487,3023201),(1488,3984965147614192730144),(1489,12101519022650443767878),(1490,12618009843415648559126),(1491,3579051196404717584404),(1492,2924873),(1493,1481731012152557588),(1494,109960827248721),(1495,8117414155483744444549),(1496,106115624206397),(1497,106115623264305),(1498,1013428677844263110),(1499,1148548761561579679),(1500,1013430327178879174),(1501,113260906021007),(1502,123708548391060),(1503,3800421139085892173844),(1504,118758598410373),(1505,7822131125819473125460),(1506,118761684983831),(1507,8117414156583860076691),(1508,999903581552361495),(1509,194072191795260),(1510,716158662482231443),(1511,1148548761762881695),(1512,136902687924372),(1513,554659404659050865896937603208),(1514,38386973832974677473402909),(1515,77379886400860857574842516),(1516,309516445619280203025519771668),(1517,136899801677854),(1518,9933226007),(1519,2535568626940742380259387772215316),(1520,29319661241973535297241117),(1521,14496628759),(1522,140754200363209),(1523,109957673001014),(1524,109955995148341),(1525,7707625167042290613441295746039828),(1526,9372062948129113825311),(1527,423386199433068564),(1528,869298644079460476),(1529,8633945525139679756445),(1530,1153061707440439455),(1531,4686035991410395021332),(1532,257522661627167870579594543126),(1533,38387195193901912921784342),(1534,99515734925349),(1535,42540407589477549259031706479166587036),(1536,139654017376430),(1537,13171443683126738976776),(1538,2576140873485644109582156943425570),(1539,886468435123296013548869959702),(1540,117658348609669),(1541,4686036001307274641446),(1542,118758464209031),(1543,14093884498192089145375),(1544,1607845547359404080),(1545,9445872500154570481865),(1546,1535796200598241340),(1547,136904768757953),(1548,118760745967749),(1549,2150145892881844370974053398265860),(1550,1148521271623147677),(1551,103366241058973),(1552,1153027620231045287),(1553,77379886400857008009109649),(1554,972895727079465095),(1555,12101532540045925842952),(1556,572025880273813564),(1557,4464580491881843671062),(1558,881516073602648979636755275844),(1559,25703686248),(1560,4464580491881843695638),(1561,855787295844065437),(1562,4686035992510107934751),(1563,4686036011203080994878),(1564,103366240837765),(1565,103366240018453),(1566,1035944471051493460),(1567,186926976639058),(1568,4612235516962534981680),(1569,12101532526851450347528),(1571,77380587521268441148924092),(1572,4686035992508430213151),(1573,3166850110876437549465608523531967169692860433),(1574,4686036004056255299632),(1575,31133049971391630902812692),(1576,140750440882237),(1577,1720444884831576111),(1578,13208364209916567396390),(1579,544992735355641876),(1580,257517220870620737397615394824),(1581,13577375654783514107952),(1582,140202632265839),(1583,126037453485805520191922244),(1584,13208332683068834390054),(1585,851250156950986856),(1586,71939277553794800009076881),(1587,792725353370058887),(1588,77379886400854259901153439),(1589,314470019275912684102266372134),(1590,9335106449725394895010),(1591,1134992872366907446),(1592,2150183033198643116711202311913476),(1593,8633945523490613641361),(1594,1134993975838171159),(1595,633902377769191254640641196191),(1596,9298185943824139460677),(1597,14093884498192089202719),(1598,125355601207437),(1599,1121520017173348545),(1600,1720444883154198590),(1601,15053020599039849799746),(1602,13577299091390624038989),(1603,59489890029361807156232181240839159881),(1604,968373436358566035),(1605,9150454357554480742416),(1606,4686035998008270110752),(1607,1585336894333083680),(1608,869299739899117598),(1609,115464960131176044106858516),(1610,77078171589914098054824056),(1611,1026918033095172228),(1612,61662338040781445480423556),(1613,118758598484101),(1614,13208440771110232694822),(1615,14093884489946423025695),(1616,1148536666665377993),(1617,9150589481488032718968),(1618,13208440771110232694854),(1619,981897982156210240),(1620,954862636805177428),(1621,1148557008100139198),(1622,6494033123002691993736),(1623,53199119352651849338519687),(1624,193520556679200),(1626,13577290084190966644815),(1627,954849442665644116),(1628,1711437685778587708),(1629,125357748953229),(1630,25502392427),(1631,208915598377019),(1632,208915598368797),(1633,139654017433777),(1634,1040453574210543817),(1635,208915598286893),(1636,15385147564608570695757),(1637,13208337187768711176199),(1638,13208337187768912715823),(1639,869298644079050780),(1640,13134568226422474448964),(1641,210015244607582),(1642,1720444882952659003),(1643,12147720299),(1644,1071984270166909129),(1645,1004420922859765790),(1646,940942028866989159237143601188),(1647,8634103167071704154212),(1648,1040449725718405270),(1649,38388007003775639711367199),(1650,1720444884026376251),(1651,579421832775745762476176982148),(1652,14021056788617746849869),(1653,170158797070213366351379405195609278300164),(1654,981902380337037398),(1655,186923084324932),(1656,9335169515514481582200),(1657,14056905430107817787460),(1658,37783433354957087979618372),(1659,1000293939048353528887267131426),(1660,1585389678407458848),(1661,70126220906306276918108296),(1662,940937193163791767716250689618),(1663,9372080983420290474079),(1664,122408425186410819356295234),(1665,119688342092277903713206338),(1666,8228216240753963761694),(1667,13577366645385034596400),(1668,1008921229187940551),(1669,140753260757118),(1670,77380661344274631443931270),(1671,126037194979186909125451844),(1672,15385147564608570695748),(1673,15385071003414905503812),(1674,77379074744117759553290256),(1675,32644834489263165574348832),(1676,208915598770267),(1677,972895730905194655),(1678,574473094970082794893887996036),(1679,21103644591356310488466181658901839906),(1680,194069507112980),(1681,574473094970082798742581878982),(1682,136904298381460),(1683,3579091735399373209620),(1684,131407076245695),(1685,1153061707776245966),(1686,65289669010057028514799751),(1687,4686036005155297280032),(1688,9334917296341484306460),(1689,139654017458350),(1690,107599010100150317097787465),(1691,8560262142083443769513),(1692,1878069770868924493),(1693,12986944721041146249247),(1694,1148538315999994054),(1695,1315111018065862660),(1696,122060287959111),(1697,23690420328),(1698,544992736026804256),(1699,1148554810150944999),(1700,14020088513050138124341),(1701,1076488417469587590),(1702,122608969900183),(1703,193520556818505),(1704,9445746397715736682697),(1705,9445746394416597770399),(1706,4686036004056255488080),(1707,671102871911718997),(1708,544988887534608416),(1709,1711436586065715281),(1710,125355600846953),(1711,886453928013460644046087569414),(1712,210564866326588),(1713,572025878461530172),(1714,12617996332616766644255),(1715,4612122919273859874848),(1716,1148557009173881022),(1717,25233924169),(1718,118757189099653),(1719,118757793079429),(1720,210564866326629),(1721,1148554809076883615),(1722,13577290084191100600337),(1723,544992736026689568),(1724,124826276897696021939372087),(1725,38388006882169103118164021),(1726,14496727175),(1727,37782510954693659118010390),(1728,118759403733139),(1729,8560194582591139020881),(1730,2028429149014349121198275170451460),(1731,4612172460518827065376),(1732,77077212210572687370748038),(1733,4612231011163683176516),(1734,208915598884941),(1735,1121523316177100897),(1736,77380661294717441678762134),(1737,1585320401456848913),(1738,123615801299355078483943430),(1739,127008492937417),(1740,3579060208549291597846),(1741,3579060208550902226973),(1742,972888031773245588),(1743,1148545463832142025),(1744,1031427680908943508),(1745,14496743433),(1746,8634089656273023344775),(1747,8781695141204769185957),(1748,8633936517940425097378),(1749,12101681162681919782980),(1750,9445872506202152771741),(1751,92918800089233),(1752,792726454290980997),(1753,792726454291046533),(1754,136904097587359),(1755,1585320401457127455),(1756,75264155639668450709282952),(1757,1711436586065240093),(1758,13208945174268498165830),(1759,1711437685778194461),(1760,117111478624404),(1761,122060287959175),(1762,1026923530653311108),(1763,12986944728737324982289),(1764,118758598426759),(1765,1044962121572728967),(1766,972895730300936327),(1767,33249445004552116728627268),(1768,74961665921338909268279441),(1769,115457101809195093984813111),(1770,22079807592),(1771,1044931881915957383),(1772,118210990096519),(1773,70729281737441757120184479),(1774,1044962120633229447),(1775,15385134050509878386741),(1776,118209647952019),(1777,1044928033423687717),(1778,77379812613877965264330916),(1779,16040902799),(1780,141303956185123),(1781,74961665921338910543364244),(1783,9445746398265761005775),(1785,186926976655445),(1786,1026889442705342499),(1787,107598235323386772274618404),(1789,36573843403006862436851734),(1790,99135939067026007887781958),(1791,1585320401456832529),(1792,103366241058949),(1793,15385156568508619440178),(1795,14093884498193632993367),(1796,1585320400047570961),(1797,2031651),(1800,71637415074307212777652360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a44605832f1191 0xb6c1ad835504f6 0x7042f888b70386 0x19bc45988bb037a) (w 0x226c33688c51bd2 0xfa20dec88f112e 0x16a404483ad06d6 0x1f2c44788a3116e)) (q (w 0x37d440785e30baa 0x232430a86910d3e 0x231433786d11166 0x6fc269866d0d1e) (w 0x6f445788ab038a 0x6f444b889a837b 0x6fe0928a74837b 0x311a0e0c4d114e9))) (q (q (w 0x19ec65d41c38a0e 0xb6c0e2c189093a 0x6f60de8e0a865f 0x1dba2cac3650b29) (w 0xd943c345a986ca 0x1086210862686cb 0x32a224cc4170931 0x13440df4627821a)) (q (w 0x1d062678db8837f 0x32923b7c30310e9 0x178c41447878baa 0x1e2e007878a8f2f) (w 0x35ea3d1c0071019 0xa246f2480d8a52 0x211e2f08d8a9053 0x10ba43ac23119b9)))) (q (q (q (w 0xfcc23c442f8a72 0x1d43d1447988f6 0x1476294851c88f7 0x3472217c451085d) (w 0x20fa3d1c3e90076 0x321a447c8e7010e 0x622449c7d50f3a 0x16a244bc6a91182)) (q (w 0x98c1668731180a 0x1a7c4ef86af047a 0x1e243aa8821197a 0x278c3ce8b3d13fe) (w 0x22c14f811701ba 0x1cc206ec1bd08fa 0x1abc11e8263059a 0x208465e869f13be))) (q (q (w 0x129c3ce8b3d13fe 0x1c343718399023e 0x1c360de808b0e16 0x277c11e82cd19ed) (w 0x27fc4108cbd0d3e 0x1d560de879d167a 0x334c34f823d0e61 0x1e243f6881b1012)) (q (w 0x6f415d82cd0652 0x3dc0b687809137 0x1e2465e82a307e2 0x1acc40d882113fe) (w 0xe4c1cb83651136 0x1bb437787550946 0x1c34045811f0dd2 0x5b40a7470d837a))))) (q (q (q (q (w 0xb34318873909d6 0x1c5465e89df0d5e 0x2c343aa89ff1042 0x1c344f1879d167a) (w 0x30d423e808b01ba 0x3761b6837306e2 0xaec37783650fd9 0x277c1cc8397022e)) (q (w 0x27ec50984a3094a 0x12320a7c1bd0116 0x20243c786a301ba 0x11f41b88373029e) (w 0x1cd430a836481bb 0xb34194823d0cd6 0x1a7c35183970576 0x128c25289df19a6))) (q (q (w 0x2b3c4fd8a131026 0x11f406e84890f1e 0x2e1c24440dd837a 0x5b623e8371029f) (w 0x1aa215dc1bd1b09 0x17dc108466b8832 0x116c30a8d868e1b 0x1cd61cb85b88e2b)) (q (w 0x9ac69947558b26 0x226e4d98cde8f03 0x1892451c66515a9 0x4943de46258826) (w 0x1c08948a78256 0x1ebc2a048ab801e 0xe5c25345418e5e 0x22be30b85a28f5f)))) (q (q (q (w 0x1222459c66506de 0x2dcc24448b78576 0x33aa45dc9ff14ca 0x123424486a3004a) (w 0x23060de89ff14ca 0x6f4371870b01ed 0x1c2e0848d6c81ef 0x512462c1251b01)) (q (w 0x6d46bb48c989ae 0x9c41074ae188ba 0x14c4295899e96e7 0x21f4294888c970f) (w 0x14ac6ac4b87970e 0x311631e86c6980b 0x2b9a0cbc615032d 0x2b9e08e853d0656))) (q (q (w 0x311e29e832b186d 0x1f72592cb250295 0x32960938c878246 0x32a641381b51089) (w 0x32a40d681af1049 0x25dc6398834904b 0x1fc2654c45b08c2 0x20f4009800d002e)) (q (w 0x32ee6f7858c9967 0x15c4520ca4113c5 0x45c08f80f699bb 0x964130865a99bf) (w 0x98633088e084b3 0x1a8a470c33517e9 0x93c6d44bf585d2 0x6840c1818504e6)))))) (q (q (q (q (q (w 0x15425b424f8346 0x18645574ceb80a2 0x6f42d385a5081a 0x34ce1d68bb899ef) (w 0x35b634b85330d5d 0x13a3b9c7730749 0x2aba6bdc4df12aa 0x36060de85330a72)) (q (w 0x2d22055c1bd0155 0x6f46254b49837a 0x1b8e0de86e29897 0x306a002c1bd0009) (w 0x6f43774c1b837a 0x1ba60de86e88ddf 0x1cca376c1bd0dd9 0x6f40ca4733837a))) (q (q (w 0x1cc60de8730832b 0x862379c1bd0de5 0x6f44504219837a 0xb3e0de82ce9143) (w 0x347a557c1bd155d 0x6f46ca4d1f837a 0x136c263899a837b 0x362e33b89229b0b)) (q (w 0x26ba6cac0f912c1 0x25fa6d4c5f10bee 0x40c4b04db989a6 0x175c48d4de581f2) (w 0xb044904de99232 0x37be2f58cd89bdb 0x36e26f8c6ed0e65 0x85a6dcc6831b0a)))) (q (q (q (w 0x83a6fac5fb0112 0x11744204df98106 0x7ac64e4e0592f6 0x17cc04489bd041e) (w 0x17546354c9d8ba6 0x1c02635c5930c56 0x1cac0f94e0b8dc6 0x116c32d41f38e62)) (q (w 0x383e2908d269c1b 0x5c00680130fb9 0xa8c07b4e13934e 0x166406d804b0f12) (w 0x128c4f1802502de 0x123424486a30d3e 0x207453289ff161a 0x1a446978e071036))) (q (q (w 0x34be294847d0116 0xd6a70ac6ef07e1 0x116c6384e1797e6 0x19ae20b866a9c33) (w 0x386e10a802f0421 0x62270ec4cd0b21 0x2dea128c25304a2 0x2dee2e682538392)) (q (w 0x4f2601cc030b45 0x33a675c12b19d6 0x387e03b8c730132 0xe640f786370b7d) (w 0xfc43c281bd0b52 0xe4c25141ef955e 0x6f41b245a98a72 0x1c3a31bc3970732))))) (q (q (q (q (w 0x7e46e5470f800a 0x388606d80f69b97 0x35dc246844f1835 0x1e12711c36d06e6) (w 0x32712c5270a42 0xdb470a4e279a16 0x122407880eb1c53 0xe641c9847d141e)) (q (w 0x42c26c849c9c57 0xb41f24e2d870a 0x2392016c385093a 0x18441228e2f8be2) (w 0x38c427089a69c63 0x38c4717868e9c63 0xb0c48f4e31869e 0x38c471ac9c51c67))) (q (q (w 0x38e63ae85d09c6f 0x38ee71b867f1205 0x369e308820b1b4d 0x18442e580610b91) (w 0x81610288e49c7b 0x17c4cc8d570275 0x8142e883b700aa 0x27143088e3d0ba6)) (q (w 0x15ac4e44e3f9312 0x100c33e86791136 0x39064bb83ff07f2 0x271472085f311c9) (w 0xacc6ab89989c87 0x1d7472081ff19b2 0x89c3088e430b96 0x178471d89890696)))) (q (q (q (w 0x38dc481867d1136 0x27141ff83f90806 0x38c471d8e3f1c62 0x1e143b583a499b3) (w 0x369c2588e38874b 0x424159813b028a 0x369e61c82270c22 0x138c4c4879b12ed)) (q (w 0x14a46854e3189b6 0x137c7098c310a3e 0xffc1fc879b12ee 0x1e6e71889c50806) (w 0x42415981d911c9 0x38de33e89b29c63 0x271471cc9770ad6 0x134c26384d11312))) (q (q (w 0x262271dc6791392 0x38fe074810d18ae 0x376348852901b9 0x273468583350acd) (w 0x2f72685c40307fe 0x72c0f3879b0412 0x27142eb8e3f0566 0x19f433989891136)) (q (w 0x88471d89990cfe 0x38c420183ff07f2 0xd3c1a58cd91376 0x51410481e68f37) (w 0x226c2eb8e3f0566 0x100c1ff83f90442 0x1e6c66c89bb1c62 0x239271dc67d0696))))))) (q (q (q (q (q (q (w 0x1d64095814300e2 0x271471d8ced118a 0xfe4718879b0ce6 0x1e6e1a5840307fe) (w 0x1e6c718ce331205 0x50c07081449c67 0x390610688e49c77 0x26ec2fd8bbf12ed)) (q (w 0x19c44c488e519b2 0x3a43ac812b1332 0x50c0a28e3b022a 0x38cc4e2868f1c82) (w 0x18545814e33869e 0x19b44e44b0385e2 0xdc42c98b031c83 0x29742fb89771136))) (q (q (w 0x174c20183ff07f2 0x391616189c49c87 0x42c10989891c86 0x218c0a280e90072) (w 0x7f41a78c9b00fa 0x240c7198007044e 0x33644dd891f0f36 0x14746854e3391ca)) (q (w 0x25dc709899908fa 0x138c27084d31312 0x100c1ff83f909b6 0xd3c71a851d862e) (w 0x1e6c4818cd91376 0x1a44505479b9c66 0x90e315824299b3 0x1d62685c66f1365)))) (q (q (q (w 0x38ce71d81430256 0x206c4ff8b6b06a9 0x390e4cc86911c0e 0x1b02723c61d155d) (w 0x3f43ac4e498da2 0x5140858e329c97 0x393e1c887869c9b 0x23226c1c3911b05)) (q (w 0x394e03f8e518216 0x240a72ac6791391 0x18443604e578586 0xffc15a8e129cb3) (w 0x1b1a72dc40307f2 0x39244e28e5b0a3e 0x1b4c70984610c22 0x100c1ff8cb31cb2))) (q (q (w 0x176c472829507f2 0x18443cd8e49138a 0x396e72a8e309cb3 0x272472d866d1389) (w 0x226c30a8d549cb7 0x25dc2e985f708be 0xffc1fc8a5d0d1e 0x1a445344e5d8806)) (q (w 0x39861cb83c69cbf 0x27fc3378e5f1135 0x177422f865b0fc6 0x18ac20183ff07f2) (w 0x133c7218e129cc7 0x3974731897709ba 0x18ac20183ff07f2 0x118426f89a69c87))))) (q (q (q (q (w 0x1a143ff8b9d149e 0x397672189c50c56 0x1134230858f134d 0x2e745a38a4f0a3e) (w 0x18ac3fb87ff1426 0x176c72e86850d22 0x39644e68e43138a 0x100c1ff82951966)) (q (w 0x9ec3cd88e507f2 0x2b4c6b54e5d9cb6 0x25dc22f8a4f0fca 0x9ec72189c51cba) (w 0xffc14a8cb30f36 0x396c31583f90806 0x1f9672c89cd11ca 0x14a4298803b15d9))) (q (q (w 0x138c5aa814307da 0x11842fd808917a2 0x398c709847712ee 0x100c1ff8cb30db6) (w 0x1d62721c62b07f2 0x50c1f6805f0076 0x2ef426f83eb1c76 0x26cc4bb85f90112)) (q (w 0x293c30a844d08be 0x1a143ff8b9d18b6 0x32cc72189c50dba 0x18ac1fc840307fe) (w 0x2712527c9cd0d36 0x17542ed89b30cde 0x239414a827b149e 0x1f963f28e5b1cb2)))) (q (q (q (w 0x1f944dd85ef0d1d 0x1f9471789ba949f 0x1b6c265868e98b7 0x38f412283b9134e) (w 0xffc3088c5b0b92 0x293a62dc7e51376 0x9144d386db09ba 0x26ec3088c5b0bde)) (q (w 0x1bbc3b94a4f8fca 0x8ac45f8ca88ee7 0x305c1228e1298b7 0x32ce2f086849953) (w 0x26cc48f867d1cad 0x38bc6544e439966 0xfe43088e43138a 0x1f944dd840307fe))) (q (q (w 0x100c6548e349c87 0x26ec30883f907fe 0x40c09d4e358fca 0x396608b84a49caf) (w 0x38d447285f11c89 0x38d648f87e51376 0x1b0436386d30acd 0x18440c58ae7139a)) (q (w 0x159e24f840307fe 0x11f428f8bc9094d 0x19fc5dd898916a2 0x38f41c8875d052a) (w 0x240c11385cb0b92 0xffc2b388871c6a 0x27ec509891f0c22 0x1f944dd8e430fee)))))) (q (q (q (q (q (w 0x4243ac4ae78f36 0x16c0d34bc981f6 0x48c09f4e3d80be 0x396e14b836901f6) (w 0x1f944dd86110b95 0xeb457389989cbb 0x50a573c7e51376 0xa5410180bf015a)) (q (w 0x2b9c1dc81290eba 0x1e6c1ff82271cba 0x41407d8162815b 0x69c05f80c90276) (w 0xffc11582270346 0xda205fc79b0806 0x2fc25687e9118a 0x396a05fc8bf0252))) (q (q (w 0x2b405f83b907a6 0x4fa056c3ff117e 0x38d448140bf81fa 0x284c2b340ad815a) (w 0x390c3fb891f13f6 0x2b4443879b1332 0x353428d858c815b 0x1fa4182830306a2)) (q (w 0x133446283691b4e 0xeb420183f9117e 0x240c3f289bb015a 0xdc471b40c99c6a) (w 0x3244d38c5b078e 0x38d44818391090e 0x179c72188010efa 0xeb44bb8a4f138a)))) (q (q (q (w 0x2b63f289bb015a 0x2b4064c67f1311 0x221a056ce351206 0x2d4450e851f1c7a) (w 0x390c3fb891f13f6 0xedc4cc83910f36 0xf4e3f289bb015a 0x38d4481810d0275)) (q (w 0x2624056805f00aa 0x8142e440ad87a6 0x2d0c5f842058ba2 0xdc44d943d385b6) (w 0x26ec30882048acf 0x3032056c0ad0fca 0x3f40a0420580ba 0xb04481479b824a))) (q (q (w 0xb1448f47e58ce6 0x2e8a527c9c5117f 0x22fc49c4ae78722 0x2b41628938917f) (w 0x30343f289c4981b 0x2b648f80ad1272 0x4ea3f2c10b1c95 0x18445224c0d8252)) (q (w 0x240c160891e948b 0x61262dc9390ce6 0x90a6a6c1870066 0x76410942438baa) (w 0x2141f54da780fa 0x15f66e1857c9c6b 0x301a71ac4d11c69 0x1d62603c3a1023e))))) (q (q (q (q (w 0x293c49c4e3d81f2 0x7443928730949f 0x392e09484b69c87 0x2aba6e6c0611b99) (w 0x38942b84e5b8c5e 0x398e34886a09cbb 0x32a44dd851d06b1 0x2b420183ff07f2)) (q (w 0x168a28ec68f0c22 0x11f43754ca98f8e 0x134c271899912ee 0x26cc4c482e70c2a) (w 0x19bc33889c91206 0x147449c866d0ce6 0x34bc685451d8d1e 0x184412289bb0c56))) (q (q (w 0x1b6c4d386d1139a 0x24e628e86d71392 0x20f43e98e4f1c69 0x116c230880912ee) (w 0x288434f8999089a 0x262430a85d51272 0x1a4433786711366 0x26ec31586d71392)) (q (w 0x184436d89a7048a 0x147628e86d1139a 0x316a49cc08907d1 0x34443da451d8a3a) (w 0x342e717851c98b7 0x1c2c3ac806b1c65 0xc0c4314e2f918a 0x185422d8d549c67)))) (q (q (q (w 0xdc462d85709c6b 0x275c332873498b7 0x381c40e8b0d0fae 0x316c4c44e658a52) (w 0xffc69586710a3e 0x17dc4d98d0b0ba6 0x14742fd897708b6 0x273262dc66d1392)) (q (w 0x19b44e48c5b1c6a 0x26cc68589bb0ba6 0x14742fd89770bee 0xdc43018ca89393) (w 0x26644c4891f072e 0x34ac52286710a3e 0x17ec4bb85d307fe 0x269c68589bb0b26))) (q (q (w 0x26cc72086151392 0x33d2301c51d0bee 0x1a44338898906e2 0x390430a8603139a) (w 0x17ec4d989770b26 0x26ec28e85d30bee 0x14a42b846039a16 0x282a62dc45b1393)) (q (w 0x207c0a586570686 0x1f4c3ec89ff0fc2 0x1a4431586150faa 0x168c5d483c68687) (w 0x239434386029753 0x41c09f451d8a3a 0x186430b8aae8c07 0x32a65b18b608c2f)))))))) (q (q (q (q (q (q (q (w 0x2c445a34cf58d3e 0x19943eb87349623 0x18ac5a38b11103a 0x1ac0a14d0b872e) (w 0x16e02d83ba9c6b 0x168a720c371091d 0x1aba69fc5a71a7e 0x128a733c52d0c6a)) (q (w 0x39a61cb84830a66 0x98621282610945 0x1a822c5c46f0b15 0x2d1a735c69505c2) (w 0xdc44234e6d8d22 0x10ac1e34e6f8b26 0xc643994e71884e 0x11f445d4319863e))) (q (q (w 0xc5c5b583529177 0x17425b5c691015a 0x4fc26f8e738772 0x89c3088bc90eba) (w 0x154029475d87fe 0x135c4c48d570276 0x14e28e89c50c22 0x15628e8e3f1389)) (q (w 0xee42e882070b91 0xffc30880530eba 0x4fc26f813b093e 0xdcc377405380aa) (w 0x1ebc1e5811f022e 0xfc402989bb072e 0x25dc4c4847d1176 0x4ec26f84d700c6)))) (q (q (q (w 0x247c4ac8605027e 0xc424e405380aa 0x1b642858dac840f 0x50c0388bc88773) (w 0x1474527475d827e 0xf4e1e982b29377 0x48c093875903b2 0x1ac4218853300a6)) (q (w 0x303c5b5888713be 0x27ec509877d123e 0x1fe43fb880113fe 0x271411380550d0a) (w 0x14e72a86910a3a 0x4ac5e48bc10eb1 0x2664266875d118a 0x38c402789bb00a6))) (q (q (w 0x14e4d3851d138a 0x14744e2851f1861 0x184435f84d71312 0x247c5408887023a) (w 0x53a527c0ad0da6 0xdc423e89f1089a 0x19fc4d989890a36 0x13c5de867d12ee)) (q (w 0x293c158814500c6 0x1b4c34d835b0606 0x100c1fc89bb1caa 0x14c4e689a7015a) (w 0x26ce28e89c51c62 0x247c4f8c51d1c89 0x291436988be949f 0x14c4e689b31332))))) (q (q (q (q (w 0x14e4d3851d138a 0x14744e285e11c6d 0x240a029c053117f 0x37aa029c053149e) (w 0x197c2dd49a7820a 0x3224d9c62b168e 0x271448f82b71862 0x14c4e685290a3a)) (q (w 0x32461b8e548193 0x14744e28a4f1206 0x32602989cd0a52 0x1fd2522c07d1cad) (w 0x129c3498e2b0a4e 0x1a8c3538863094a 0x37ac16d8303022a 0x2564302833506a6))) (q (q (w 0x11f4244849f015a 0x39542b6867f1312 0x37ea527c51d00a6 0x945278887023a) (w 0x262423e8c570912 0x27fc4fd88e50cfe 0x1a143fc87f714ca 0x14c48189bb00aa)) (q (w 0x247c064851d138a 0x32608f86e880ab 0x16ea527c1f1180d 0x15212fc25f04c6) (w 0x14744e2891f0586 0x2dae085814080ab 0x2b40da8e3306a5 0x36b6029857500a6)))) (q (q (q (w 0xd4c2688e3917e1 0x29cc6d6883d1c5e 0x19fc4c486851002 0x37ee2688d9c9b5b) (w 0x271405682271b59 0x26ec02a89990a3a 0x38ce268813e9b5b 0x38cc0828dff10c5)) (q (w 0x14c2688e2f107a 0x83c59c8a889c5f 0x8ac11380e90272 0x159c1e74a89815a) (w 0x20c41e845d0cfa 0x20f22b3c05300c6 0x29c2ba8c67036a 0x4145e48a8910c6))) (q (q (w 0x1d742b3813b0212 0xfe41108e2f12ee 0x262402a8999015a 0x1afa717c0530cfe) (w 0x51415984af069a 0x2f243ac807d03b2 0x4a40958125067e 0x29943be8a731c5e)) (q (w 0x239434287f91002 0x8ac11386111b5a 0x1544cc851d138a 0x14744e28e311376) (w 0x147434289c49377 0x38be0e5820e9b5b 0x298271bc4d112a9 0x40c71e4a6186e2)))))) (q (q (q (q (q (w 0x147c30886c69c73 0x273419d86119376 0x4ea19dc8870a62 0x25dc3be85678ace) (w 0x36b40828dfb1002 0x36b647280551332 0x14c11582270675 0x36b4718433b9376)) (q (w 0x20926d6c51d138a 0x388c02c8c670342 0x38dc3ae89771512 0x266405689590c0a) (w 0x23944dd851f00aa 0x1fe453280e90926 0x14c28e89c50d0a 0x4240538bc90082))) (q (q (w 0x3ec0b1822107f2 0x8866d684030456 0x884719856712ed 0x266434288010efa) (w 0x239428e89c500aa 0x8844f889028443 0x131c25c4221923e 0x266411089890acf)) (q (w 0x8864dd851f00aa 0x8ac0b28e390309 0x1d6428f8e27069a 0xfe41ff812b024a) (w 0x2734308833b0806 0x88409488870a62 0x14c4dd80551332 0x118406a883c8c0b)))) (q (q (q (w 0x218c0d68d77089a 0x1454472807d0c0a 0x3042b680ad090e 0x147c71386cd044e) (w 0xffc09581250eb2 0x14c44e6840307f2 0xcec02989bb110e 0x1544cc82210252)) (q (w 0x1462056c51d138a 0xc4015849d0302 0x262426387e51c9a 0x18441a686cd015a) (w 0x1d6429889cd1c4e 0x4940b288870676 0x147c11081290256 0x8ac02a89991376))) (q (q (w 0x15b420183ff07f2 0x3d4374402b80a6 0x38c445f802a8063 0x196a015c51d138a) (w 0x3882029c431084e 0x1b2c36140558096 0x33a430d865c815b 0x8862168a7682cb)) (q (w 0x173a113c3051a61 0x9ec1ab422b83d6 0x8ce119865c8677 0x67a1fcc6791245) (w 0x22ec1f843ff82aa 0x100e29985390d22 0x14761b983931c29 0x181618286d906b5))))) (q (q (q (q (w 0x274c44586d31501 0x10b432a46118c0a 0xdb41f84425884a 0xc9634c83248eb3) (w 0x1acc216869707e1 0x1a5c3f6442d8d6a 0xdc41b6851d0c6e 0x165231bc0ed08fa)) (q (w 0x16561c983970e72 0x38aa3acc7590911 0x335c480475d8d26 0x128c01280548fcb) (w 0x1fdc53289fb0912 0x11f43428c310ff2 0x2fc415940558116 0xdb41cc851c907b))) (q (q (w 0x69c22486c690c7 0x129c08d81bc8893 0x11f41b6886307e2 0x28c0c4488781da) (w 0xfc4206865c8147 0x45c25348bf9906 0xac2a7835491cb 0x247e33a88fc9207)) (q (w 0x8b24acc02b13d5 0xac514422d8056 0x26260158b5692ef 0x67217ec02b05f9) (w 0xac5f9419d8056 0x26ee0158abe9333 0x31b24e2c02b18d1 0xac17f49cd8056)))) (q (q (q (w 0x27ae0158c7685ff 0x324f8c02b1609 0xac639400d8056 0x4e01580129453) (w 0x153a00bc02b002d 0xac611454f8056 0x2afe0158ce69513 0x2f5a580c02b1601)) (q (w 0xac54f4b058056 0x2a460158a90953f 0x93a5abc02b1b49 0xac6ed424f8056) (w 0x2f5e0158e169793 0x387a5bdc02b16f5 0xac1294bf38056 0x94e14e87ec8057))) (q (q (w 0x6dc1f884090af5 0x9404580f70dde 0x22c06d870e81ef 0x308e09187b08e1f) (w 0x240c1ac826b0339 0x1a541294c678da6 0x319e63386c484a7 0x1b4c54f4c698a9e)) (q (w 0x31ce00687ee98db 0xb745fa88bb155d 0x2ff43534c7793fe 0x1bcc17a4bfd94f6) (w 0x335e07d87ac85eb 0x339e00680170f85 0xf8a674c0170f61 0x8dc0e84d318be6))))))) (q (q (q (q (q (q (w 0x27fc30a87570d4e 0xd541448bf0846f 0x5260a480de97e3 0x1a9a5fec9ff17f9) (w 0x7ac62a4da58556 0x38943a882c89b5b 0x22c23e894106ee 0x301c4df42c98542)) (q (w 0x3ac0f581f70dd2 0xacc1448ccf041e 0x49c3d881d9107a 0x25ec0448deb0246) (w 0x389439282371116 0x2d84244837906ee 0x1fdc53289fb0fa6 0x121c07486850ff2))) (q (q (w 0x22c341847d093e 0x13c164856d0542 0x1b4c63342c998ae 0x224446e854f8a9e) (w 0x1a145fe87f88ea3 0x1b4c5f8483d8c2a 0x222c4d58611066a 0xb246ab8751107a)) (q (w 0xb0c64842c98a3e 0x1d5c6d282368c23 0x248a11bc9ff0c2a 0x2fc648387518586) (w 0xddc7128725046e 0x1fe4532848906f2 0xb24045847d0d0a 0x2a7c4254bfd98ae)))) (q (q (q (w 0x237446686d301e6 0x2d82425c89110da 0x109c65a486d94ca 0x301e30a8d190a82) (w 0x319e4d58bbd12f5 0x2d842448377180e 0x1ffc53289ff173a 0x212c342808b0ff2)) (q (w 0x2ff4164851f08fa 0x242a164cc5701d2 0x2ff6477884b8586 0x1fe47128725046d) (w 0x315c342837906ee 0x8de045847d1282 0x2b8c5b04c07927a 0x24aa6edc47d196b))) (q (q (w 0x23440748ddb177a 0xb246038c571262 0x2ef465a897c8593 0x315c475847d01d2) (w 0x274c11b88d1935a 0x3a441e42378592 0x1b4c4638c688593 0xb2607482c91356)) (q (w 0xd641ad830112b1 0x6744ac8354980f 0x301e6038289051e 0x2562164c2c918ad) (w 0x31a61ac835b060e 0x1fe44ff8da514f5 0x23ec62b86150d0a 0x28e651c87ae996b))))) (q (q (q (q (w 0x2dba6d2c2c30fdd 0x29ec3e486a70556 0x185434287f913fe 0x32d42cb80e9177a) (w 0x13c5f8852b18ae 0x8dc295851f0592 0x8de11b852b11a2 0x2ff46ab883d1279)) (q (w 0x32c470c4237846e 0x2004539835f1aee 0x5bc16742ab8d0a 0x1a9c32a8cc704ba) (w 0xd7c63887f502ca 0x19f445a42c9804a 0x1a542068e46859f 0x266435186a704ae))) (q (q (w 0x4c63948d185b6 0x256265ac01718e7 0x376e1aa835b051e 0x218c0dd80650799) (w 0x22fc6388721037a 0x3cc012808b02ca 0x19f44d0416581da 0x139464d885e917f)) (q (w 0x49c1df8e2b0f4e 0x26dc44082c90246 0x22c341849f090e 0x12243ff8b9d13fe) (w 0x45425387f914ca 0x11f434287f713f6 0xaac2b78deb0cfa 0x1fe45328489004a)))) (q (q (q (w 0x14ac29385210d0a 0x11f424f84870ada 0x22fc07482a10d06 0x147c07482cf0a9e) (w 0xd4c6198a908a9f 0x1fba70bc335117f 0x5146be812300fa 0xefc2728e19827e)) (q (w 0x121c483886f0592 0x9ec0b242c981d2 0xcd470b835310ce 0x1df43fc89ff14ca) (w 0x1a143ff8b9d1002 0x18441a94e1f81e6 0x387c445816504f6 0x2e74400877d13fe))) (q (q (w 0x122401282ab0ffe 0x11f434287f914ca 0x1c8413f81ba8c23 0x1a5420683f1155e) (w 0x59435186a7198e 0x20043be89ff0116 0x9415587ff173a 0x1a143fc8a650912)) (q (w 0x1d4470fc0f308fa 0x2eca308c61105b6 0x21dc0b28e1f066a 0x5400580110f62) (w 0xaac2b782c90c22 0x1df45ce8489004a 0x20043ff8a6513fe 0x149c29086850ff2)))))) (q (q (q (q (q (w 0x11f424f856d0a56 0x8dc027854f0d06 0x2a0413d805282cb 0x1b4c045886f0a82) (w 0x38ac42642ab91f6 0xaac29d8a1d11a2 0x1a8c1b684e911da 0x27fc5cd89fb173a)) (q (w 0x1fdc3ff82db14ca 0x1a146ed88f50ff2 0x225447d86d3177a 0x2172155c08b120e) (w 0x376c369887f1c2e 0x2a1c6368a988593 0x18c04483cd09ca 0x129c08a813f0276))) (q (q (w 0x10342a0842b084e 0x122435186a709d2 0x29944ff89fb0efa 0x1a143fc87f71002) (w 0x22c341849f090e 0x11f428f82c905b6 0x222c63688668593 0xb2628f82c91356)) (q (w 0x1fd4213c2a70d4d 0x27fc4fd8489110e 0x1a143fc87f714ca 0x14d429d80f508fa) (w 0x3cc04582c90ea2 0x8dc2a781650556 0x1f0a164c04f01d2 0x2c00884e98586)))) (q (q (q (w 0xaac1648541802a 0x13c11b854f02ca 0xb0c492416581d2 0x19f4164c9090557) (w 0x5960b282371372 0x5400580110f85 0x5960b28c568a9f 0x594499867d17f9)) (q (w 0x2a441a94165846e 0x217a308c977046f 0x1e323a8c881153e 0xd62443c00d002e) (w 0xbec468c9591522 0x2a1e3668ddb0612 0x153c5434a99912a 0x13c33c8a990586))) (q (q (w 0x75c10b4c6d82ca 0x19e41644e1f9792 0x84a164c16518da 0x19e45fe4c6d83ba) (w 0x389e19c822c9c47 0x5961648e2302c9 0x49c05d82d7034d 0xb5e6658d5e8593)) (q (w 0x1a9a665c097007d 0x3ac3774d5f85ce 0x38ae33e89189c47 0x38aa718c2c51249) (w 0xb1462b80e9107a 0xb144914e2b82ca 0x38ae0b28e2b1c67 0x33a6006801319d1))))) (q (q (q (q (w 0x20ca71cc4df1b39 0x38ae33c81651c56 0x169a71ec399094d 0xce46c845a78b26) (w 0x311619c8c449b23 0x38f271fcd9113d5 0x20cc0b24e3d823e 0x20c0a241659c56)) (q (w 0x39163698c069c57 0x2372633cc6711d1 0x18542d548dd9bd6 0x395633e8b4a9c9b) (w 0x234273ac6791279 0x23466ed82f9060e 0xb144774e778da6 0x3e408187dc9cf3))) (q (q (w 0x39f616189169cf7 0x8b273fc2c71215 0x39dc4854e8182aa 0x233e44c88cf109e) (w 0x2a0e54189551255 0x8da2c5c4df0b15 0x2cac247423782aa 0x1c3e07a870e9d07)) (q (w 0x37aa742c4410d7d 0x121c62b8e8781d2 0x3a262b68683093e 0x3a2e6188115009e) (w 0x3a22746c0f9027d 0x3a2a744cc31022a 0xb0c4774e8b82ca 0x3a46230882e9d1f)))) (q (q (q (w 0x3400b80130031 0x3a5608a8c309d27 0x5416783710f51 0x1f403880891c8a) (w 0x299409d8deb0912 0x1a1462b87f901d2 0x1a0c23e849f090e 0x299472a84889d2f)) (q (w 0x1a141df847d0ff2 0x45474b8a831d33 0x54c1274e979862 0x3a2c74b804e849f) (w 0x1d7447a4e9782ca 0x27ec5de86a30946 0x1fe43fb80e913fe 0x11f43428c5715c6))) (q (q (w 0x21346ed82db0116 0x2a6473b86d3120e 0x3a5c477889511f6 0x1d767458165009e) (w 0x1a4c28e86150575 0xbac35386a3081a 0x122406d805501e2 0x27fc532808b091a)) (q (w 0x27ec251804b0ff2 0x30c423e86850fee 0x10362f685c880ab 0x147643c8b611101) (w 0xfe254cc67d18f1 0x1560b2875d00aa 0xfa41f285f90c49 0x152312c08909be))))))))) (q (q (q (q (q (q (q (q (w 0xb14476875d058a 0xa6c0a440558eba 0x1547458e7c8293 0x15407988ce8537) (w 0x315c02a82c30536 0x1d7632186be8537 0x339a443c013110d 0xb1c14d48cf8026)) (q (w 0x3a244d6405580aa 0xa6e02a88eb02ca 0x2a16542895512f9 0x117c1e7867d11e5) (w 0x36bc09d884300c6 0x20043be8d57077e 0x30c408a8a851ad6 0x594484829b0ada))) (q (q (w 0xaaa0b2c05511d6 0x68a02ac16500aa 0x18420b2c1a500ae 0x25dc0b2429b82aa) (w 0xa6c0c241658536 0x2a161a9828f0c23 0x292571c0a10019 0x6041a9841f052a)) (q (w 0x184614d89770c22 0x21fa673c0e30345 0x1fc246ec8dd194a 0x49c3d387a9032e) (w 0xa54104813b0246 0x7546d08bc904f6 0x14745de82b303b2 0x36840ec88dd177a)))) (q (q (q (w 0x11f424f84870566 0x1a143fc8a650d06 0x154294853d18c6 0x71c11183d2832f) (w 0x1a143fc89ff032e 0x317c3fc419780aa 0x19e463c89b70d0a 0x36840ec88dd177a)) (q (w 0x1a0c24f84870566 0x65c02a85290a7a 0x38f4377875887a7 0x1fe43fb8a6513f6) (w 0x319c07880eb0d0a 0xfe41e98305199e 0x22c23e80e9032e 0x15429485390a66))) (q (q (w 0x24ca0cbc04f18ae 0xf4e4958da116c2 0x147603881270275 0xf4a127c123049d) (w 0x24c423e8bbd18c6 0x14a434287f914ca 0x65c73a8d5700aa 0x2d842ca4197809e)) (q (w 0x6c377829f0f12 0x45409184a70fde 0x38f4532851d0116 0x122214fc47d11da) (w 0x1fbc06c86e906e6 0x38f414f813b00fa 0x1474045847d11da 0x22ec4fd878514ca))))) (q (q (q (q (w 0x1a143fc87f70806 0x14e4299808b0d22 0x2ef447a853d10de 0x154294804f11f6) (w 0xa3c4bb429f832e 0x27121e9c35506b6 0xc2417d84039522 0x165636c82fb87a6)) (q (w 0x16544838d57053d 0x225447d88ef10de 0x154294853d032e 0x8241a94197809e) (w 0x4ec631829f8566 0x30dc6188317022a 0x1d66027819700aa 0x31d409d8977053d))) (q (q (w 0xacc0ea81c7022a 0x310a14fc6791862 0x36bc03188411532 0x200408a877d0276) (w 0x319c5de86851862 0x1d6414f83051356 0xa7e02781971d12 0x7d60fa8071041d)) (q (w 0x24c214fcd57053d 0x3a6449547599d12 0x13c0cb8759177a 0xefc72a48dd853e) (w 0x4545328a83091e 0x11f43428c310ff2 0x1d642b688dd01d2 0xa7e0cb804f053e)))) (q (q (q (w 0x127c2438e951bd5 0x8342e647598d06 0xc5c3148353140e 0x23b246ecc3714ee) (w 0x241c2ca886f023a 0x237644a88dd140f 0xb6c5038c2900a9 0x128c1c8884911ba)) (q (w 0x4544fd8a130276 0x11f43428c310fee 0x1d645de88ef112a 0xa7c02a804f032e) (w 0xdcc71441979aae 0x1d6631986b0853f 0x27fc5fa8c770632 0x1a4445d87391426))) (q (q (w 0x245c5de891091bb 0x14cc46e87f6940f 0x1a143fc808b0a72 0x93a46ec055032e) (w 0x23741fc4a83802a 0x230246ec197058a 0x1fe43488c37063e 0x12c1b08a1319aa)) (q (w 0x1fdc4fd847d0946 0xfe402a8c310d0a 0x65c46e8c3101b6 0xd9470140db98ae) (w 0x65c16280da863f 0x197c35940db91da 0x65c16280da86cb 0x65e2ca890a81b7)))))) (q (q (q (q (q (w 0x4ea1fcc47d1281 0xb1c06d48c181d2 0x8de4cc823691bb 0x1fb4503859903dd) (w 0xbbc15182e101d2 0x1f4c6148c570f3e 0x1fe43fb89ff1176 0x36c23e86910d0a)) (q (w 0xfe41af85390a66 0x65a0f7c0550a52 0x7bc49188dd1132 0x14f42948871122e) (w 0x8420cbc04f00aa 0x2dc20f7ce1b03d2 0x64c3a942a38cea 0x18dc14f842d0cc6))) (q (q (w 0x3b4244836d0b52 0x128c02581bd1426 0x64e23e848d13f6 0x30c462b81151d0d) (w 0x38e4341849f090e 0x12c38781931222 0x3a453289fb0946 0x315c3fc87f7022a)) (q (w 0x65c02a86851862 0x13c23e80db0116 0xa7c377831e80ab 0x36a0c9c37306e2) (w 0x2ef202ac0550586 0x32f43f240db820a 0x15434287f913fe 0x1e2414c891c832f)))) (q (q (q (w 0x11f430686850ff2 0x15602a81970c16 0x30520cbc2891331 0x318218fcb4105e2) (w 0x172a1fcc7af14b6 0x39416c442d9802 0x16a626e8a5c8b33 0x16b4210c421007d)) (q (w 0x18de5cf865a8c17 0x27da387c5f111fd 0x2d8c53447538362 0x6b4444478996c2) (w 0x98c11e82f48fcb 0x1a8c34f82cd11bb 0x250634889df14ee 0x281e34882eb1715))) (q (q (w 0x16a252dc51f18b9 0x379c0d24a998d9e 0x2556271895496c7 0x2d1c3578d8f11fd) (w 0x2fd650f814a973f 0x2d0e1758ca91685 0x258260ac0e91779 0x2e32618c123024e)) (q (w 0x5bc4a04c15982a 0x27fc41086a3151a 0x278c4fb879d167a 0x1a4423e852917de) (w 0x1a4423e878882df 0x1e2460a89788f13 0x4540b789a90c2a 0x154490869108fa))))) (q (q (q (q (w 0x38e45b089789283 0x2e3440780e914f2 0x2e32546c61514d2 0x2a346f580e90c2a) (w 0x11f424386911282 0x369a4a0c49f00aa 0x26f41fc81eb0bfa 0x30c44ee82fd188a)) (q (w 0x25e408a85971186 0x119c23687fc87f3 0x30563bd8daa951b 0xb6c375c6150dd5) (w 0x72c4f44c5788fa 0x25e40828c570566 0x30741164c5780aa 0x319e57e87e0983b))) (q (q (w 0x222206dc0db18ad 0x278c28f852b07f2 0x343c3ce847d022a 0xfe602a897906e2) (w 0x2e9262bc1b91c11 0xfe44d34ba5823a 0x1544d4849f090e 0x9c41358db087f3)) (q (w 0x147c1b586c5007e 0x27ec53c89e30912 0x18543538809101e 0xb6c17e83390dc2) (w 0x22461881d913ba 0x1a6c461847d020a 0x9ae1a08055022a 0x2224362c52b0ea5)))) (q (q (q (w 0x1544d4847d04d6 0xc0c70b426b822a 0x72c3ab879c8ea7 0x41429582b313c6) (w 0x24ec18187531112 0x26a4461811504d6 0x2f32135c3f900aa 0x121c4d340ff81fe)) (q (w 0x1b12135c26b093e 0x3a1c5f743f9823a 0x36c13546c58a56 0x36e02a894113a2) (w 0x15b451982971861 0x11f4375426b92f2 0x29e461f8bbc8dd7 0x25e430a86a7101e))) (q (q (w 0x219423e82eb0dd6 0x391449d475380aa 0x25044e888c30ea6 0x1c523a9c05501b6) (w 0x26f24d3c2eb036e 0xdac07b89ef0742 0x1234244839101d6 0x27ec53c8a73094e)) (q (w 0x20244078813089a 0x2d7c17586a71b0e 0x6dc23e89f70a4e 0x269c4bc80890c2a) (w 0x36c43287531352 0x30fc6e840f780aa 0x203c2308a79107e 0x45430a86a71b0e))))))) (q (q (q (q (q (q (w 0x11f424f848701ee 0xbac3a989a9036e 0x3de02a80db10ca 0x1c2c4d3cc310285) (w 0x6d40b6883f00c6 0x15ea4eec0550ade 0x1ed44f189dd08b6 0x13941b88d0f0f3a)) (q (w 0x26a424f848712f2 0xf7410b49dd80aa 0x30fc053814503b2 0x33c06a8a7908d6) (w 0xc0435380b5101e 0x18541a982db033a 0x6d441f888f052a 0xf7619a88651186))) (q (q (w 0xd4c06a80b50339 0x1134230883f052a 0x2ecc5d0488f9186 0x1854044888f1b0e) (w 0x219423e89dd07ba 0x277619a80551352 0x223c27283dd0af5 0x299403887b50286)) (q (w 0x3ec0848c3f12c2 0xcd44ee81151bd6 0x26a423e849f090e 0x366c44443dd80aa) (w 0x3dc49d83dd111f 0x36c43287531352 0x248423e894113a2 0x9ac4b340db80aa)))) (q (q (q (w 0x116c53640f792f2 0x156c3fe426b96c2 0x11f451c8b6087bb 0x15406d8a228ea7) (w 0x4ec03e896081b7 0x1b465749418a3a 0x27763158aca80db 0x26d2188c311183d)) (q (w 0x36e02a80db0cfa 0x1e8a511c2850619 0xa7a51cc5f30762 0x48c3e14a6d822e) (w 0x17c431e8d469597 0x1f403887b096bf 0x20245098cd89743 0x41417e82b29767))) (q (q (w 0x31d661a8882983f 0x29b2135c1b704d5 0x27643d783c70a42 0x11f471e839713ae) (w 0x31de5338b6094db 0x26fa06dc67301b5 0x18ac7324c7598ea 0x248c48889171236)) (q (w 0x32a61188656994b 0x199e1d081f10ccd 0x2702036c29100d9 0x16ea657c9350da2) (w 0x391a66ac62f03da 0x1b542d44d0f8c36 0x363e07481449aaf 0x164c6018b3100c6))))) (q (q (q (q (w 0x23d423e88ff1092 0x24142708b6f11fa 0x48c3f7484980aa 0x326c692851d1b4f) (w 0x1c44934dab89c2 0x3e45ec87ef0396 0x213464d8dab01d2 0x242461a8b4310de)) (q (w 0x305c34788ef0d9e 0x138430a88490be2 0x154482847d11f6 0x21265b788fd11ea) (w 0x17c447f845b14d9 0x3832493c055120a 0x9940fe82450c52 0x2d0e109821704f6))) (q (q (w 0x7ac0fc8c6111fd 0x5b25a1c2131686 0x2dde031808316ee 0x24144f481cb1685) (w 0x249c5ce87d300aa 0x1e3c4fd87950ef6 0x22c476847d16c2 0x23b442480db16ee)) (q (w 0x212606d88fd11ea 0x249e27c8509002d 0x19bc06d8849120d 0x212606d8055120a) (w 0x1fbc50381031099 0x2f4471d812701d2 0x23bc61a886f12ce 0x11f454c8c171212)))) (q (q (q (w 0x5ba503c0890bf6 0x2b14244416f97c6 0x1844038214958b 0xfa421b83bd000e) (w 0x164c562836b07da 0x17ec23e849f11fe 0xef647e8055120a 0x2b14567865f1431)) (q (w 0x286630a88078912 0x84c3f181cb0ead 0xfa4226833d0caa 0x18a450c836b07da) (w 0x23f430a83bd048a 0x15448285fb08fa 0x281c47d816f0cde 0x1544828a930112))) (q (q (w 0xefc06d890711da 0x197c67b416f9092 0x213418588ee867b 0x2414336816e877b) (w 0x1fba06dc0db00aa 0x201a0b7cc191c76 0x1b1a30fc61f06ee 0x15443fe48078c7e)) (q (w 0x158c1ee48498a8e 0x281e1b88ac487bb 0x31ca549c4e314b9 0x32d2493c4f9124e) (w 0x37b25a1c4f70a0e 0x36a5bbc0db00aa 0xb044914be39bda 0x308a6d5c0db18e7)))))) (q (q (q (q (q (w 0xe5c3c34c23824e 0x380e16089189b63 0x1b1a704c05f0f61 0x16b26f3c1a71bce) (w 0x385e2fc81dd070e 0x25042c2857f049d 0x3852127c8c3027e 0x3a412743998732)) (q (w 0xe1c2108e169283 0x326c3d8442183ba 0x2b2e0938aca9c37 0x49c714c1230f79) (w 0x391e16089169c73 0x39562f885fb12e5 0xb0473acbd11221 0x203c53c848d01d2))) (q (q (w 0xb9c30a86eb1abe 0x36c701847d01b6 0x3a262958db69d0f 0x1c12745c7771745) (w 0x36bc41a47058372 0x3a542718d9c9d2b 0x3a1e7438b769d2b 0x397258dcb1b18a9)) (q (w 0x3a1c6394e5d9906 0x40c7044e8781b6 0x17ec5e880e10f46 0x3a0a74bc08909c6) (w 0x11f41b8845b072e 0x99613281fc9d07 0x3a1a74cc2170426 0x29b2743cb770cde)))) (q (q (q (w 0x1e3c3ca89fb0ef6 0x3a6e64d885c94db 0x202c3d680f910a1 0xbbc68f86b09d3b) (w 0x14cc40488bb1042 0x2bf43ce8b3d0a72 0x18ac3d78d0b072e 0x61245dc69108fa)) (q (w 0x83a0cdca850336 0x1bac0fb89b503ba 0x66c16d83511332 0x326c2c288bb137a) (w 0x36c40588650206 0x45434888c30116 0x30d44448c3100fa 0x66e02a86d313a2))) (q (q (w 0x2194542c2f117ed 0x28cc0a28c9b01d2 0x11f4618807d0336 0x274461a888901b6) (w 0x66e02a89a90da6 0x284c2df82bd0d61 0xa7c247878f0fa6 0x22ec29c8533022e)) (q (w 0x11f43158d0b072e 0xd440b245bf8d22 0xdc45ec4165851e 0x375c0e585ed136a) (w 0x26f40fc8165041e 0x1c40a1857f0b7e 0x93c07c89610082 0x202c4328a451282))))) (q (q (q (q (w 0x22240cd896712f2 0x1b4c4e88691186a 0x230c4d4893b1242 0x22c02a80db08fa) (w 0x21440748a848337 0x1eb403e8c9b028a 0x30d443981270246 0x1384367890b127e)) (q (w 0x3a6a127c47d0db6 0x1f74348880b0d12 0x30d443f81270246 0x245c49886d1135a) (w 0x36c743819b049e 0x1c474e813e849f 0x24fc348814300fa 0x250636d84e10d9e))) (q (q (w 0x12244608c150f29 0x45c08f829f0b7e 0xe5c45d85390a66 0x1a44045847d1a16) (w 0x3a1c344819a8b7f 0x4fc0388e7a9183 0x202c42e88c10286 0x24c436889ad0d22)) (q (w 0x3a1c0cd824f1282 0x9ec32d419b81b6 0xd4414d8186849f 0x185459848c1851e) (w 0x66c51389ce9283 0x1b720cdce8700aa 0x2862542c56d0d56 0x385c4da4bd986e2)))) (q (q (q (w 0xa542f68216982b 0x20fc4de89b51d37 0x6d401c8bbf0dd6 0x5140798be105e2) (w 0x30c464d807d10ca 0x139466e852b1112 0x127c24383bf08b6 0x45402a856d01b6)) (q (w 0x11343148a208dd7 0x26f42f989ef0b92 0x1fb425385930722 0x1854534880913f6) (w 0x1f2c15485a493df 0x109e30a8427101e 0x204c2d282a50d4d 0x12343ca8acf0f9a))) (q (q (w 0xdac4f7865f084e 0xa6423e86151432 0x109e02a897901b6 0xe1c30781351c21) (w 0x26d42fc8e170842 0x22408a89cf084e 0x1ff24f7c05512f2 0x27427383e70886)) (q (w 0x35c1b58c710bf2 0xa5406a8489136a 0x3d441f8a65084e 0x113422c84530f3a) (w 0x278c5f78865035e 0x14ac6cd89f719ba 0x2244f78c311112 0x257c23e86eb12f2)))))))) (q (q (q (q (q (q (w 0x24ec08a8921139e 0x15406d819b1d0e 0x13946d1814e813b 0x121c1df845b10c6) (w 0x257c2b6847d093e 0x1641b349ef80aa 0x184c10985ad1c2e 0x17e415686a70396)) (q (w 0x219414482369b47 0x368c16d82f106a6 0x22421389b5046f 0x38c06f89ef12f2) (w 0x69c0d184a7028e 0x148437e89fb1026 0x1e643c78acf0a3e 0x37ac074848d17de))) (q (q (w 0x11f424f8487066a 0xa6402a88c30ada 0x1b1444440df81b6 0x2a144e8892101be) (w 0x24ec2b6849f090e 0x3a1c04e819b139e 0x15b436e414780aa 0x18c14f83ca884f)) (q (w 0x50c29385210942 0xefc22d84e50ae2 0x257c2b6849f090e 0x1bbc72e46c580aa) (w 0x29a41bc86930dd2 0x187e23e8a190c3e 0x69c0d180e3046d 0x360a11bc0e91186)))) (q (q (q (w 0xf7425185710702 0x26d42fc82370a3e 0x1b144bc80890c3e 0x248414c8117023e) (w 0x27ec3bd87b51026 0x1e545328acf0dfa 0x3a424687990f1e 0x127c24383351bd6)) (q (w 0x273c4af856d08fa 0x66c04e8427028e 0x154743893b01b6 0x222408e8920813b) (w 0x1540a3809d046f 0x116c5e8892a813b 0x51e5f78cdd01d2 0x109e4998b4b1431))) (q (q (w 0x3cc42886891935 0xefc33784268c3f 0x1a2649e842788fa 0xfa4499836b1431) (w 0x24ac2fd84e30cde 0x27ec25383910d12 0x1f430f848d0f1e 0x21cc09381230f5a)) (q (w 0x11f408a81470a56 0x2cdc4eb4147927a 0x2cac244461f88b6 0x149c29084a1053e) (w 0x2554495468988fa 0x66c06d8147084e 0x51e743809d127a 0x109e3488d5b1c0d))))) (q (q (q (q (w 0x1a4470386491719 0x1bfc5c746c588fa 0x2f443d180e90722 0x286447985fb09c6) (w 0x1f433789b90c2a 0x2e1c09381230f7a 0x11f424f84870a52 0x109c4be46ef822a)) (q (w 0x116c5e889ff1042 0x3374074879d167a 0x4543778bef13c6 0x2740a386d1084f) (w 0x19bc4dc46ef8336 0x11f44f7cbd90dff 0x1b44294895512fa 0x116c2308e949433))) (q (q (w 0x2a165f78cdd01d2 0x17a450986291c0d 0x316c65289190f66 0x11f41df80dd17b2) (w 0x299445b45e98ada 0x280c3da861b0c2a 0x3d474a84610ae2 0x1b142b848b781d2)) (q (w 0x1e3c5328a130f6a 0x22da362c47d091a 0x3a423e8e75023e 0x1a442f486c501da) (w 0x27bc4be45e9950a 0x11f450c85e912aa 0x2740a386d101b6 0x51e04586ef0336)))) (q (q (q (w 0x299423e8b61136d 0x3a5a377c66f0f3a 0x219c377897b0cde 0x278c3ce8a651682) (w 0x36c23e8487022a 0x51c52c8529013a 0x22de0cd80551d0e 0xe5c4eb865f11c5)) (q (w 0x18ac29488e39a16 0x29940c9848893df 0x45c1c985710f6a 0x1bbc4f184a31c7a) (w 0x22c23e845b13de 0x25ea0c9c2990a52 0x22dc491819312aa 0x36c02a814714b2))) (q (q (w 0x27604e819b1d0e 0x2da20a3c5290d89 0x37b449d419b866e 0x1bbe02a80db0d8b) (w 0x22de4908c351111 0x230c40588651312 0x37449049ef8d22 0x203640689209433)) (q (w 0x2a4443282f907a5 0x30d44f7880b1112 0x27aa4f7c8c30d22 0x2a165408555051e) (w 0x20fa1a5c34b0d85 0x83c03180831886 0xd6418b82bf03d6 0x147c29a88630696)))))) (q (q (q (q (q (w 0x47450e814917de 0xab40e58a851112 0x2de437e89fb0ef6 0x2d043cc878f0f2a) (w 0x219418a82db01e6 0x27bc4e88e771bb6 0xa8423e89210532 0x273c37788c312be)) (q (w 0x52602a80db013a 0x14d62468a670ae1 0x3a408b811f0d12 0x257c23e813f01be) (w 0x37e375845b00aa 0x2224295811d19b9 0x28644e8892101be 0x5244d484e508b6))) (q (q (w 0x1bbc24f8487077e 0x30c206fc055139e 0x22243098615182a 0x27443488c35171a) (w 0x526074897908fa 0xc544558a850261 0x24840a48e771bb6 0x28cc4b38bbd1c76)) (q (w 0xa8424f84871352 0x25e404489cf1186 0x1a2640689d08293 0x219423081b517c1) (w 0x2a4414a82f9107e 0xbe64618a8107a6 0x3544cc827306b1 0x118441f8ddb052a)))) (q (q (q (w 0x366c66e8865089a 0xbe4444852b023a 0x2240a486891242 0x36c23e80df12f2) (w 0x1544e788c3013a 0x17c434740df8dde 0x36a41b889408293 0x53460142f99caa)) (q (w 0x31cc49e46899662 0x1bbe31587548dd7 0x2fa43aac47d17b1 0x37c04e8a9301b6) (w 0x218e3378918901b 0x203406d80df0582 0x2a4c3aa892a901b 0x2ba4406809d01be))) (q (q (w 0x24f2406c80d01be 0x2622406c80d1b56 0x21840cbc3d3032e 0x1a4418f8c751283) (w 0xbe24f7c8b908fa 0xb6c43080f315ba 0x27bc4e08ddb1cee 0x22e448d8c170c2a)) (q (w 0x305a17cc47d1346 0x26646ed49ef8be2 0x299e0798bde9433 0x2d7c30a8a1910ba) (w 0x27bc4588789135a 0xbe61b882f906e2 0xbe45198e550d1d 0x18c62c42f980aa))))) (q (q (q (q (w 0x1384692814301d2 0x18541b886888f13 0x11f41cb8753022a 0x2b12344c2f90b26) (w 0x25f24f7c59308fa 0x48c73b8879186a 0x215c03e87a9002a 0x3cc69281451afa)) (q (w 0xb6c0a54a8581d2 0x1fb4531880907a6 0x298e23e8691186a 0x335429d81cd155d) (w 0x1bf43e98bef055a 0x1e3c3498695023a 0x2d0418f88790f32 0x376c42b82db11c2))) (q (q (w 0x11f4531897d1cee 0xddc14c859300aa 0x2a142cb8b6d13de 0x37c406809d14ba) (w 0x297c4b788a501b6 0xbe43448a3314ba 0x203404e80db00aa 0x1bea17cc08b01be)) (q (w 0x1bee5a0868985e2 0x1bec42b88a51431 0x34bc4be8b5f16da 0x2a4c4b982450c52) (w 0x27be72a859708fa 0x25f252fc62b1a5d 0x1bec42b8a5f11a2 0x11f454988a516da)))) (w 0x1d2237dc9ef0b2e 0xa244ac8e490dce 0x6e7851e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(20,126033025614159698469126149),(21,1040433780048076967),(22,66498890031625530464845957),(24,119989023840511190087385094),(39,168),(41,1657381843852976176),(42,66527433515093),(45,1035941177416278159),(54,6383334645262242160775),(55,70125667467947571359654023),(61,5030552625516973389041000359534712),(69,67),(74,15089778950056423038980),(78,77682781830419692210806869),(81,8117490733721517793428),(85,389300641935207681905832873525591345864708),(86,1148557008301703358),(95,118761551216787),(100,119989097627488584571437060),(102,1121523314164293729),(105,11806208975238779371537),(109,6235476935654773530676),(110,38388006895679902000422967),(111,76171476981948816066011221),(123,74961702666184630087909448),(127,815238954265788563),(163,4686035998007800537108),(164,1153058409308422313),(165,1711436586065633340),(166,10066501641),(167,31435207625812043975131144),(174,855787295844065427),(178,5213128971853123712801857791565959),(182,31435797944143150066507784),(183,65289410661041860391256116),(190,8154397711225463095432),(191,108202698242201285109932055),(201,2810232837356321484894226291814010970536599605),(202,3189150858733424164177580376726053472253952017),(203,9445602253386978418845),(205,9408839379524156366998),(206,869298644079460514),(222,15089819494550180372486),(223,127008023060627),(224,127008023060630),(225,9445872500154570481852),(226,66498890031621131545583764),(232,1315079681447600132),(233,1315106069726666756),(240,1032473428562000832011971362869),(242,810742502202318980),(243,1026915284316102788),(244,1026919682631049348),(247,70126110063690805182537894),(249,32038674285319895036256262),(250,792729753027379335),(253,140754200363233),(254,126455515504774),(258,14496882823),(259,8117540287059636330629),(268,1769972931565568044),(272,14093884498192559104071),(275,1139514621720789020),(277,127558852591655),(278,102266259734690),(281,13577290084189959856173),(283,1116979577060253719),(287,129359047465727611898200076),(289,4686036001307274756144),(290,1121527164670107745),(295,1657421977034227792),(296,1067474069576982676),(297,15237573608719084118071),(300,1657381842846081063),(303,13208337187768711503919),(304,115465033918152339079438415),(306,126455716831366),(307,860283745827127432),(308,86321730297989),(309,30528955996470739517055005),(326,206716307038281),(331,118760746164357),(333,477901681024119832446497955995),(335,2150158272886700121074969509773318),(337,1139520662592331830),(341,139646433435701),(346,544992736026804304),(349,247610980104290664207699984388),(356,67103426701360601070977159),(359,12148039780),(360,128150638163960843855085594),(363,886453928013460644046087569431),(366,208915598417979),(370,1042370297902406326266942881811),(375,1711436586065240109),(378,262462633392378466706752110620),(380,5111585681636342446498304389472341),(381,9445872482559229968543),(382,851279847053607069),(383,1139514621721690274),(390,37782658398028115705462816),(391,1878047779361038365),(392,139100368961693),(393,116553870221365),(394,1135011022027219100),(396,14905541226988472623148),(399,37783433354946641343717405),(402,1720444882952609823),(407,66498890031621129465135165),(413,1153027620231151665),(414,484582529526044505097337471571690489495588),(417,108505778346414825594986561),(418,38388006945228844958466096),(421,9445881505703014146225),(430,38387453493361538668937248),(434,1720444883288440894),(435,887298196832829572),(436,896305396087570564),(445,11953940561512800755716),(446,11953940565911115702276),(453,954875284611965060),(454,1026932878649892996),(455,1026937276964839556),(460,17614096576439607659686152916426702852),(465,12027664488512367419431),(466,2150187984958800258232302042628102),(467,12027736550504854511622),(476,1139540463197888669),(477,1035941177416278150),(478,9334903780586948034588),(489,9445602263832808669343),(490,193520556285969),(494,9408956492908697215096),(495,1585320400987095071),(496,4464580493531111096351),(504,15053020595190753755202),(506,923326993851793540),(508,3579060208551573512223),(509,932334193106534532),(511,7010605008561659625614),(512,986377388634980484),(513,77378373736312819101745311),(514,119860593524899),(518,1071983720276738217),(528,76170776149823840748372101),(530,1657384043480211527),(531,5152348584549775765494979042664533),(532,13208337187768711651407),(534,9371990951564951273638),(535,1860056470931497033),(537,7933005284632488460420),(538,124825649582289029129879566),(543,118761685901462),(548,9408839390521353035926),(572,123159329702032),(573,8523422693281852891271),(581,240188780588241035894852943892),(588,125359158239381),(606,8191327264457543041159),(609,1040453574143418569),(628,657599221734514741),(629,15495814512753716641818),(632,139654688407678),(651,1135030266232471708),(654,92919404068999),(666,3579091735399373602836),(672,10939736117),(673,16710795318),(679,1335350),(681,15975623494759893843988),(691,122060220833942),(693,6678284371163511169097),(702,8486502191785355886792),(709,1013431976714641553),(714,9335065917327406284959),(716,855787295843999891),(723,13134550211474074664996),(724,1153058408905646249),(735,204190524182559838798166147127272337236021),(738,2924887),(756,23021427460794743663940061895298473913727322701877),(769,118761551274134),(770,1139534413736353968),(773,623991905946860888497117528197),(775,9298226493818341236872),(776,3914970570949589667401711255453828),(779,269902968825080357342314709038),(783,3800466180030908219465),(786,71637156752332337806934185),(787,99515802632276),(795,1589831148581290032),(796,13503584176538181550126),(800,139654017630382),(801,131407076245678),(802,139654017433774),(819,257522661221316971963724513287),(821,1153060606586691772),(836,1535796199658266653),(846,881451091441421184915596673085),(850,1035941177416278153),(866,136352327729205),(868,1157565308677881920),(881,1751936540138848260),(882,8191210140077953040531),(883,77078208514915346291171490),(884,1787965337157812228),(885,138551351017525),(886,1823994134176776196),(887,108203546796935026236383305),(888,13134568226422340083780),(889,1751958533056086060),(890,229256563998821),(891,136904231616608),(892,4612235510914549817373),(893,348490519863333307113749121516666631028789),(894,3547445),(895,139654687866980),(898,486445940870750225),(899,126941195826498353548787724),(900,126035017979635242799349786),(901,118759403692165),(902,9187509969790390550692),(903,9187527986387922763828),(904,3252503),(906,4612140935320965709856),(907,12618036868861838041110),(908,3547421),(911,3547423),(912,3350817),(914,3252517),(917,3252519),(918,14352044320389790793794),(919,14499618272979467206722),(920,1783483730447679532),(921,1819512527466643500),(922,108202919607636519910301769),(923,14794766178158820032578),(924,14942340130748496445506),(926,3350833),(927,1391681010038964244),(928,9187518998432538239112),(929,869299194304995473),(930,999917878962168015),(932,1148554809076883646),(933,21103725755664602793293956060455157782),(934,14093884498192089227295),(935,37783433305411991298629661),(936,5192928276871826114157080117231644),(937,3800484190580992712726),(938,4612154448319810805833),(939,1878069771070382116),(940,1720444884831682607),(941,3468379745757912358932),(942,9445881510103006953646),(943,38388006895679900322340881),(944,3547457),(945,3187015),(947,3252549),(949,3252551),(951,990898033041580186),(952,3318087),(953,252563344724350999821138575364),(956,69521536635570077278847113),(957,3481929),(958,3514697),(960,139654017458353),(961,80273342496875),(962,14610298737421724516418),(963,1612358492500041798),(964,5050877109665499897853549017088068),(965,8486475169636828758163),(966,92368775725188),(968,4612231011162609188924),(969,136901277941812),(971,13577366643733887983633),(973,972895731307405448),(975,208915733127276),(977,574473094970082794893888102536),(979,1026900988382969956),(980,900800198816596040),(981,954843394345042004),(982,864771401797632064),(983,12618036865013211799574),(984,1134987379439861884),(989,5152256973057601479186210794143804),(990,1143994578694602878),(992,963850593599782998),(993,80273342496822),(994,1035908187637710950),(996,15385071003414905397316),(997,3449189),(998,3481957),(1001,3383655),(1003,3449191),(1004,3481959),(1006,1008886589873487968),(1010,9150296695278269636637),(1011,24764162152),(1012,14496743557),(1013,544988887534665801),(1014,1860053722890649650),(1015,810728206269186100),(1016,657604719426961424),(1017,4464575988282216226838),(1018,37782953658532082641051652),(1021,15680218908594258329636),(1022,1117012568181407864),(1026,1878069771070382148),(1027,1148539964663251119),(1029,4612235505416387600413),(1030,76169410946612560596230229),(1035,3137893),(1036,309517654655852341340257353748),(1042,711654512695975969),(1044,9445777906967457898660),(1045,66526963810377),(1049,12080586817),(1054,6678387956155306279013),(1059,563016480653590596),(1060,9408956494009484279928),(1061,105561236963381),(1065,13577299091388744867857),(1066,9445881505702947012766),(1073,16710926390),(1078,1878056575655624777),(1082,114861087508177387602190381),(1083,711649014467035166),(1091,119860593524904),(1095,614066016483078868890773020701),(1097,8438116297492067398187389888905289),(1099,77380587534779238151594132),(1101,1026940575633997924),(1104,983027757818548728225922727940),(1105,544992736160948244),(1107,1144032512986611838),(1109,954862087519248519),(1111,13134550210374361784388),(1113,13134550210373355151433),(1115,74959230559260181256659029),(1117,1416267478904535608510110252956667307350204438),(1119,58337681405923516860326045),(1120,5213124020092966571280758195069068),(1122,118761685688467),(1124,123709353525384),(1127,119860593524790),(1128,9445881489758484709533),(1129,206716307021897),(1130,1035926878865449012),(1132,23690420325),(1134,2251617368972795316747496375877660),(1135,4686022487209387999264),(1136,1153061707440464031),(1137,314470019275912681902773518409),(1138,12617964804669589348371),(1145,9371972920119111884869),(1153,633902377437019264621860896916),(1158,9445872506202152755387),(1159,139642339319839),(1167,139100301328436),(1171,68010231742057156204273716),(1172,1026919679208005684),(1180,8560262138234951729321),(1184,633894820469946951785922740252),(1185,125352446599222),(1187,125357748330601),(1189,1026930674324283446),(1190,4464580493531580456989),(1191,8412670170691841892436),(1192,1013430876934635615),(1193,1135032458745421929),(1194,136902687924374),(1195,810733703222796349),(1196,1148524020670759074),(1197,8412616116501197168692),(1198,9298185943824139755625),(1200,1116972980930379896),(1202,14020088513050138026021),(1203,123708548391062),(1204,15101255839),(1211,869299742987010207),(1220,9445602257235269116061),(1228,869298643609600157),(1235,9150557925499751923832),(1241,115465624213968196417077286),(1245,105015844151461),(1250,9445602257235940229279),(1252,1585336894333050960),(1254,1139516821281816738),(1258,1724939137671037008),(1259,12618036868861838114889),(1260,12618036870511105556559),(1261,126451958226998),(1262,13208440781555660283974),(1263,1720444885033271358),(1264,14093884498192558907423),(1265,1540282755446382614),(1266,118757927223431),(1267,14021056788619290386500),(1268,563005484463366180),(1269,77380661294708645384437919),(1270,1720444882952806462),(1272,9445602264933125603473),(1273,3416421),(1274,3023205),(1275,3579091736498884837398),(1276,1148536666665377990),(1277,3383639),(1278,14093884498192760234015),(1279,3416445),(1280,3121505),(1281,4612235516962065334352),(1282,4612235516962065334304),(1283,32644834507279763442909257),(1284,131401304367238),(1285,1720444884832018494),(1286,544759511306613043529272934533),(1287,186922815889428),(1288,140202229817503),(1289,3383679),(1290,3137917),(1291,4686035992508765560861),(1292,77380661164104255989366941),(1293,113260906135695),(1294,12617964806318856790047),(1295,3121521),(1296,4612235518062315241552),(1297,37782658398028115705331729),(1298,12147720312),(1299,1157562001754161216),(1300,869296994543485073),(1301,13208364209916567396422),(1302,136903760969800),(1303,119305065365576),(1304,136903761068104),(1305,119305065463880),(1306,977380080823631924),(1307,3137913),(1308,4685801184391266585330841166086279),(1309,1157562001888608320),(1310,9298023808193998979227),(1311,4686035998005518393373),(1312,1589822351347458070),(1313,3137889),(1314,92919269867653),(1315,9408852909568586088641),(1316,1148554809748234456),(1317,29319919496390568237596692),(1318,65288635762665729982627870),(1319,108211478896886720403791879),(1320,118757927297159),(1321,119303454769224),(1322,855787295844049043),(1323,1148557007630377119),(1324,1157494381789249600),(1325,140200484135007),(1326,1153058408301666473),(1328,107598235323379625314820132),(1330,3416405),(1331,309517654655852341340257296413),(1332,208915598884965),(1333,228704928792608),(1334,464162762860729858046886694381160548024375),(1335,3579091736498885148704),(1336,1044962121573015718),(1337,3514721),(1338,1040450275608436886),(1339,1720444885033402462),(1340,3449173),(1341,15385147566807795408932),(1342,38387896264764402701156432),(1343,115465033918161135642271766),(1344,1153061705292841119),(1345,8191345248066774139027),(1347,1148557006153785506),(1348,9445602259984048185489),(1349,14093884496543291547703),(1350,9150598490336890331256),(1351,81919253839900),(1352,869296994543542434),(1353,140754200109225),(1354,7822288786995836600404),(1355,8117540287063462060180),(1356,1148554809278275753),(1357,1715924790650994720),(1358,900801844728102964),(1359,77380661294719090073788573),(1360,136901278269492),(1361,16711122996),(1362,1116974629257904180),(1363,139104864895060),(1364,16979525716),(1365,139100301197364),(1366,16979230772),(1367,262470492037476332793191841836),(1368,16979525684),(1369,136902620020788),(1370,1540298698834763798),(1371,945888953394594153323787960340),(1372,86321730314376),(1373,1720444883556876350),(1374,8560262140434176327816),(1375,65894390187793823386845316),(1376,119310501478486),(1377,119305065381960),(1379,1153061706366836926),(1380,572025879065829456),(1381,87421308928054),(1382,3579051200253008281620),(1383,3514709),(1384,127554691555464),(1385,3449209),(1386,544992735221399572),(1387,8302007728899599098006),(1388,1720444882952871998),(1389,38387859348752758043295792),(1390,37782916805580179890470932),(1391,1040442026653720711),(1392,4464580493530171154449),(1393,981897979001675909),(1394,8560158544446727987336),(1395,12101960384210354700361),(1396,136902083379264),(1397,118759403790472),(1398,83021986971678),(1399,954846142989500446),(1400,1153060605781213341),(1401,13208364209916567248966),(1402,3121529),(1403,7969952819276588228756),(1404,64685205987628932890542096),(1405,963875879145365557),(1406,124825649627337670324174870),(1407,118760745910417),(1408,7121298999747663904913),(1409,2535558722513623052041774440882196),(1410,9445602263833613918356),(1411,9482747966750613733440),(1412,118757793005701),(1413,9371954918370892693659),(1414,3449175),(1415,1724930340168548374),(1416,38387896242240905932324934),(1417,3449161),(1418,3726679198787328065568),(1419,257520848090832965900962103304),(1420,229256563998780),(1421,314473646274736963223181312038),(1422,37782769240641936294420533),(1423,194072191909948),(1424,4612235510913610252320),(1425,11990861078954968186946),(1426,940942028867007175288410308644),(1427,12618144956902162473030),(1428,2793801),(1430,8560081976655388745861),(1431,1139531116677685405),(1433,210562987049040),(1434,4686035998007330529311),(1436,1531279404348022804),(1437,7674633757517367353480),(1438,3514711),(1439,9445746396616225038537),(1440,1531270608053510173),(1441,9335065932723052249140),(1442,209463475306528),(1443,1720444884832018526),(1444,2150128559605231334346751075393563),(1445,8412616123095850721344),(1446,29319919496391666742583325),(1447,125352715067446),(1448,1540282755446382662),(1449,4612235510914549776416),(1450,38388006954236043609112624),(1451,1013429776953188487),(1452,1603340847884836900),(1453,1585320401456857105),(1454,1040449724777824310),(1455,1148554809680715945),(1456,1531279404348096585),(1457,8818579617206003556506),(1458,117653516066869),(1459,14021056788617746677780),(1461,972894627567829125),(1462,1026930674592751688),(1463,8412616116498780954676),(1464,1026930671908069430),(1465,8818336396986193051784),(1466,186926976639044),(1467,74959636293042663605313601),(1468,3547447),(1469,71939646596761015184359593),(1470,1026919679476473908),(1471,1612345298024783945),(1472,115459537063183033564086382),(1473,9445809432165856116880),(1474,31435650338658765123092488),(1475,1144031963700273247),(1476,981901280825409620),(1477,4612235504316674703380),(1478,4612235516961259929620),(1480,940942028867007175288410374204),(1481,3121509),(1482,936835043887792261),(1483,37783433323421443348201508),(1484,563016480854794300),(1485,1878069769795043388),(1486,3481969),(1487,7748497031952146794153034841309236),(1488,1135000024628928636),(1489,12101519022650443767878),(1490,12618009843415648755743),(1491,3579051196404717584404),(1492,267426484283635819374929559620),(1493,1481731012152557588),(1494,109960827248721),(1495,8117414155483744444549),(1496,106115624206397),(1497,1715941285405974590),(1498,1013428677844263110),(1499,1148548761561579679),(1500,1013430327178879174),(1501,113260906021007),(1502,123708548391060),(1503,3800421139085892173844),(1504,118758598410373),(1505,7822131125819473125460),(1506,118761684983831),(1507,8117414156583860076691),(1508,7121289985950399873183),(1509,194072191795260),(1510,716158662482231443),(1511,1148548761762881695),(1512,136902687924372),(1513,554659404659050865896937603208),(1514,38386973832974677473402909),(1515,9445602257236074447005),(1517,136899801677854),(1518,9933226007),(1520,29319661241973535297241117),(1521,614069341029123350863834423361),(1522,140754200363209),(1523,109957673001014),(1524,109955995148341),(1525,7707625167042290613441295746039828),(1526,9372062948129113825311),(1527,423386199433068564),(1528,138550545711225),(1529,58337533764413083341668485),(1530,1661896990164557884),(1531,4686035991410395021332),(1532,257522661627167870579594543126),(1533,38387195193901912921784342),(1534,105565196853312),(1535,42540407589477549259031706479166587036),(1536,139654017376430),(1538,4464548962835221446687),(1539,9445881489759290073250),(1540,117658348609669),(1541,4686036001307274641446),(1542,118208171507848),(1543,14093884498192089145375),(1544,1607845547359404080),(1545,9445872500154570481865),(1547,136904768757953),(1548,118760745967749),(1549,262468981064678267941168398340),(1550,77075957759925228714320029),(1551,815247201072857245),(1552,1153027620231045287),(1553,1134994527406293116),(1554,972895727079465095),(1555,12101532540045925842952),(1556,572025880273813564),(1557,4464580491881843671062),(1558,881516073602648979636755275844),(1559,25703686248),(1560,1116980128896811128),(1561,855787295844065437),(1562,4686035992510107934751),(1563,4686036011203080994878),(1564,103366240837765),(1565,103366240018453),(1566,1035944471051493460),(1567,186926976639058),(1568,4612235516962534981680),(1569,12101532526851450347528),(1570,1148544913472086175),(1571,38388007003775639040221215),(1572,4686035992508430213151),(1573,386578382675346380550001040468561434411025),(1574,4686036004056255299632),(1575,31133049971391630902812692),(1576,140750440882237),(1577,1720444884831576111),(1578,13208364209916567396390),(1579,1585320400047841297),(1581,1585336894333050953),(1582,140202632265839),(1583,126037453485805520191922244),(1584,13208332683068834390054),(1585,851250156950986856),(1586,71939277553794800009076881),(1587,111527465611576749402406934),(1588,9445881489758954471581),(1589,4685936921015491215398),(1590,8560320667435773526149),(1591,1134992872366907446),(1592,2150183033198643116711202311913476),(1593,138546787131445),(1595,1589826199503913033),(1596,9298185943824139460677),(1597,14093884498192089202719),(1598,125355601207437),(1599,1121520017173348545),(1600,1720444883154198590),(1601,15053020599039849799746),(1602,13577299091390624038989),(1603,8264857500384752599136),(1604,968373436358566035),(1605,9150454357554480742416),(1606,4686035998008270110752),(1607,1585336894333083680),(1608,869299739899117598),(1609,115464960131176044106858516),(1610,77078171589914098054824056),(1611,1026918033095172228),(1612,61662338040781445480423556),(1613,118758598484101),(1614,59487983425897504250148460536150294629),(1615,14093884489946423025695),(1616,1148536666665377993),(1617,9150589481488032718968),(1619,981897982156210240),(1620,13577299093589848334373),(1621,1148557008100139198),(1622,6494033123002691993736),(1623,9482747976646218530880),(1624,193520556679200),(1625,25233924197),(1626,981897982156111924),(1627,954849442665644116),(1628,1711437685778587708),(1629,1153045214430691535),(1630,25502392427),(1631,208915598377019),(1632,208915598368797),(1633,139654017433777),(1634,1040453574210543817),(1635,208915598286893),(1636,15385147564608570695757),(1637,59243416400319521383055493),(1638,13208337187768912715823),(1639,869298644079050780),(1640,13134568226422474448964),(1641,210015244607582),(1642,13208337187768711438383),(1643,7084364957759631818816),(1644,1720444885033345086),(1645,1004420922859765790),(1647,215421516141055859897210675204),(1648,1040449725718405270),(1649,38388007003775639711367199),(1650,1720444884026376251),(1651,8191210140077483270291),(1652,1135026966690889852),(1653,999917878961668231),(1654,981902380337037398),(1655,186923084324932),(1656,9335169515514481582200),(1657,14056905430107817787460),(1658,37783433354955437638303817),(1659,484579704875981214396874133141171615416356),(1660,1585389678407458848),(1661,70126220906306276918108296),(1662,940937193163791767716250689618),(1663,9372080983420290474079),(1664,122408425186410819356295234),(1665,119688342092277903713206338),(1666,8228216240753963761694),(1667,13577366645385034596400),(1668,1008921229187940551),(1669,38387896246749453831823433),(1670,77380661344274631443931270),(1671,309517956961044677848063229998),(1672,15385147564608570695748),(1673,15385071003414905503812),(1674,77379074744117759553290256),(1675,32644834489263165574348832),(1676,208915598770267),(1677,972895730905194655),(1678,574473094970082794893887996036),(1679,2576128490155799620174094440783916),(1680,194069507112980),(1681,574473094970082798742581878982),(1683,3579091735399373209620),(1684,131407076245695),(1685,1153061707776245966),(1686,65289669010057028514799751),(1688,69823436013043914066395305),(1689,8523409192380991725769),(1690,107599010100150317097787465),(1691,8560262142083443769513),(1692,1878069770868924493),(1693,12986944721041146249247),(1694,1148538315999994054),(1695,881501563393400308432514744324),(1696,122060287959111),(1697,23690420328),(1698,544992736026804256),(1699,1148554810150944999),(1700,14020088513050138124341),(1701,1076488417469587590),(1702,990895282651873413),(1703,193520556818505),(1704,9445746397715736682697),(1705,9445746394416597770399),(1706,4686036004056255488080),(1707,1139547610023534761),(1708,544988887534608416),(1710,125355600846953),(1711,1711436585125814325),(1712,210564866326588),(1713,572025878461530172),(1714,12617996332616766644255),(1715,4612122919273859874848),(1716,1148557009173881022),(1717,25233924169),(1718,1720444884026613847),(1719,118757793079429),(1720,210564866326629),(1721,1148554809076883615),(1722,13577290084191100600337),(1723,544992736026689568),(1724,124826276897696021939372087),(1725,15101141142),(1726,14496727175),(1727,37782510954693659118010390),(1728,2576128491667288936085707345477676),(1730,119311306784854),(1731,4612172460518827065376),(1732,77077212210572687370748038),(1733,14295203894),(1734,208915598884941),(1735,14496628757),(1736,9445881505701805940886),(1737,1585320401456848913),(1738,9150292207624044707960),(1739,127008492937417),(1740,3579060208549291597846),(1741,3579060208550902226973),(1742,972888031773245588),(1743,1148545463832142025),(1744,1031427680908943508),(1746,6641485465757173096503),(1747,6641544021898312056884),(1748,1121524411662123108),(1750,13208620918393929523301),(1751,92918800089233),(1752,13208440770560342548553),(1753,792726454291046533),(1754,136904097587359),(1755,1585320401457127455),(1756,136903760986196),(1757,1711436586065240093),(1758,13208945174268498165830),(1759,1711437685778194461),(1760,117111478624404),(1761,122060287959175),(1762,1026923530653311108),(1763,12986944728737324982289),(1764,118758598426759),(1765,1044962121572753543),(1766,118761685573767),(1767,33249445004552116728627268),(1768,74961665921338909268279441),(1769,115457101809195093984813111),(1770,22079807592),(1771,1044931881915957383),(1772,118210990096519),(1773,9445881489759759835298),(1774,1044962120633229447),(1775,15385134050509878386741),(1776,118209647952019),(1777,1044928033423687717),(1778,1116979029250982008),(1779,9408875427564709208214),(1780,1035953266741813302),(1781,74961665921338910543364244),(1782,136347495440437),(1783,1071983720276877513),(1784,262463237744553761983627837444),(1785,186926976655445),(1786,1121506819946389668),(1787,107598235323386772274618404),(1788,792726454291169425),(1789,968384432145875092),(1790,99135939067026007887781958),(1791,1585320401456832529),(1792,103366241058949),(1793,125351036985397),(1794,9298059812248247607377),(1795,14093884498193632993367),(1796,9298055312498387615868),(1797,1193490186344906756),(1798,13577299091390355546160),(1799,29319808824936074953621524),(1801,1008926177124515936),(1802,262470492037476332790507159556),(1803,1062975419631083653),(1804,7969804180694857056308),(1805,76170296390356139020173436),(1806,1153045214430683344),(1807,4706086062922787807425692590923912),(1808,19949194611138482535448580),(1809,123615801299341883471872004),(1810,119687567288493311217205314),(1811,9408699767386824523935),(1812,9371662144807325696126),(1813,118758598410385),(1814,120960574890117),(1815,792726454290939941),(1816,139646433435713),(1817,138546787590209),(1818,118757323317383),(1819,118210990252182),(1820,1144001726661034110),(1821,14496718984),(1823,77380661294707545201696918),(1824,12544240880419607224340),(1825,32038674276312695781498884),(1826,9408852893623049855138),(1827,123151745294389),(1829,999917878962077855),(1830,13134644787616005259300),(1831,1612398076529270885),(1832,123709353427077),(1833,123709353959557),(1835,86321730224261),(1836,12617996332616565317651),(1837,2251609940426824538008949281472556),(1839,208915733127269),(1840,99135754595085519656919108),(1841,1711437685778645052),(1842,314474552969101674194794111049),(1843,14093884496543895789647),(1844,12618144960200965808201),(1845,1711436585125765173),(1846,1720444885033345118),(1847,4612231010613927256137),(1848,12101532538946816909380),(1849,71939609626716073085943942),(1851,9408852893622244491421),(1852,864790092622258228),(1853,1008892638194090080),(1854,123153423269941),(1855,105561236881461),(1856,6420241645857945133211),(1857,257522661737893373767911546900),(1858,1153061707239252167),(1860,1585320400987365407),(1861,15348145979623324852294),(1862,118757793120403),(1863,864790092622331959),(1864,79171347423286),(1865,981897982155915292),(1868,8560325171035266678918),(1869,69823915560818241636016264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36c17c87550df5 0xbe606f880d013a 0x8460e381c90421 0x19bc37dca9312e1) (w 0x22ec08a85be93df 0x36c2fb8da91232 0x305c4d045bf8116 0x16fc52fc66f1177)) (q (w 0x16fe06f880d05f2 0x1bec531c5f70d1d 0x313c44046fb9466 0x39dc42f88e101e6) (w 0x24644d088b51372 0x16fc52f85f71b52 0x27406d80550df6 0x16fe17c80df101a))) (q (q (w 0x14a435584270bd1 0x16fc04580df01b6 0x14ac5a08750884f 0x11f430f8a6d0a3e) (w 0x2a022f4c45b116a 0x1e544408b9d049e 0x286442f8b411b36 0x26bc1228b5f0c52)) (q (w 0x116c48c85e91b52 0x36c23e88b51372 0xbe4213808b101a 0x19bc04e80df0b7e) (w 0x37c04e89ef01be 0x2cf43d7424f85f2 0x1bbc3c487db022a 0x26fc4db8c79072e)))) (q (q (q (w 0x11f460b85f10bee 0x19bc4db42f992f6 0x26ac0c98922884f 0x36c549897b05f2) (w 0x93c06f880d013a 0x164c0f088928327 0x26dc63c85f1137e 0x25ec23e866f182e)) (q (w 0x6d424542f99526 0xa541a588410a3e 0xb6c15681cb042e 0x18c2f88ddb01e6) (w 0x116c7418c27137e 0x25ec1b889230532 0x1e6437e80f31526 0x219c5a087950ef6))) (q (q (w 0xbe44d588c711a2 0x274c33789b708fa 0x27406f880d0326 0x24ea04ec0db049e) (w 0x27406d86d90582 0x219206fc0551352 0x278c64d879d061e 0x64e23e81151862)) (q (w 0x18c0748bab184d 0x121c0c981431bd6 0x15b402a847d093e 0x78441083648327) (w 0xcac4f1879d167a 0x14a40c98889023a 0x64e1b8805508fa 0x13940c982c114b1))))) (q (q (q (q (w 0x121c49080df0ada 0x27434d80db093e 0x26d206fc05512f2 0x27406f81938cea) (w 0x1b6436240df80aa 0x27406d805503c3 0x20fc14a807a849f 0x48c2b8844d08c2)) (q (w 0x33dc2f98de280f7 0x18cc4de865f03d6 0x1acc64082bf0c62 0xcac64f83251576) (w 0x2d04432807b1112 0x29944f987b31042 0x1e744fd8b3d16f2 0x11f408a89e30f4a))) (q (q (w 0x14a4044805512be 0x2fba17cc0db0532 0xae4635430f8a52 0x196a1a5c30f0a52) (w 0x1f4c41f87e108c2 0xd4c62a827b052a 0xc3c1a58317057a 0x258423d89bd0c56)) (q (w 0xa841858a4501f2 0x165c02a809d01b6 0x85a15ec0e905f2 0x27345e4824b193a) (w 0x20fc14a80d71676 0x15d42b881b5089a 0x1e3c53287d30f6a 0x37ac15e88651682)))) (q (q (q (w 0x36c23e849f090e 0x14a404488c3013a 0xd2e02a89a905f2 0x2d3443282bd1bd5) (w 0x248417c834b1112 0x26a42948b771276 0x11f424f8487049e 0x2a42127c0db00aa)) (q (w 0x17c1b4834f0b32 0x7ac4de85cd042a 0x327c15f8abb0c52 0x248460482990656) (w 0x1b14185807b1112 0x1ecc4108b4110ca 0x27ec59e8b7914ca 0x4544f187a50f3a))) (q (q (w 0x224461847d093e 0x7844d485290bf2 0x29146ca42bd80aa 0x29446042f99bd6) (w 0x111c2b283f709fe 0xd3c0b2829b033e 0xc2c70f828f052a 0x1d6c4444165948a)) (q (w 0xbe46f580e902ca 0x1aac461849f090e 0x387a0b2c9a90a52 0x20fc14a8b3b139a) (w 0x15d42b881b5089a 0x2d3453288890f6a 0x24840b288651682 0x26a429482bd0d8a)))))) (q (q (q (q (q (w 0x93c4da85f903c2 0x230c04e80db08fa 0x29620b2c08900aa 0x2740b2869b17c6) (w 0x17e46ee416580aa 0x37e0b280de83c3 0x8b20b2cb9d0cb9 0x2222127c2910516)) (q (w 0x24ec2ca8a8717da 0x11341e3429b9186 0x354c27b87fc857b 0x25e45198c130b1a) (w 0x26a45bb829a8697 0x24ea14dc055013a 0x27445bb88c3150e 0x15404e829b0a52))) (q (q (w 0x25e45198c128537 0xc2c44b43659352 0x3a407988650a16 0xee414786248917) (w 0x4c4089805f15e2 0x2ef44b38e3b1812 0xdc44bc8a330112 0x2994245848f06d6)) (q (w 0x24ec2ca89e30f3a 0x11f424f848716ee 0x230c04e80db0542 0x26a414d859701be) (w 0x15243fe448b80aa 0x165411b448f9aa6 0x26a42458b771276 0x122e02a88c3013a)))) (q (q (q (w 0xf4c41f8d931111 0x2194578830b052a 0x27ec53287b31682 0x230c23e89e30f3a) (w 0x27406d8b771276 0x122c14d805501be 0x18f419c86c08537 0x152602a89208917)) (q (w 0x37ac522847b1b29 0x47417d88888acb 0xa6c5bb893b0a92 0x15406f88c3013a) (w 0xa6e1a589a881bf 0x28cc14d8365091d 0x64a14dc9a912f2 0x37e02a809d01be))) (q (q (w 0x1eb204ec09d0cda 0x163a1a5c123024e 0x18ac471436589c2 0x15265498972891f) (w 0x327a2cac0f310d1 0x1666294811d161e 0x24622dfcc770ae1 0x1a3a2f4c9110bea)) (q (w 0x335a2fac4e30bea 0xd2c0a1813f00e6 0xd7c14f46c5852e 0x1bbe05c822c853f) (w 0x2aba3a8c07f1cad 0x1ad41bb84530c66 0x12242b883251902 0x2cf453287b31042))))) (q (q (q (q (w 0xcf23adc79d13f6 0x1ad435986330c62 0x6d4693433d864a 0x1e96039813a8f13) (w 0x15406fc0df11cd 0x114c2b8480d8cda 0x192c6b683a49127 0x9862b8845904c2)) (q (w 0x159408a8a4100f5 0x1ee2b6849f090e 0x27ec50987b504c1 0x2fbc3c78a650096) (w 0x11f40798b4117aa 0x23411f42618a52 0xaa415386470c9a 0xcac2cc875b0302))) (q (q (w 0x4c444480f901ca 0x2fbc490847d00f6 0xbe408a89e3167a 0xa842cb847b0ada) (w 0x14a4243849f11ce 0x26f413088650616 0x22c406819312f2 0x19d423d407b8cda)) (q (w 0x2244b38e3b0262 0x28cc36c829b11ce 0x26f424f807b1352 0x1ee33689790542) (w 0x1ec4e88a8711cd 0x64a03dc66d1186 0x178c4da423f8bc6 0x203411f807a84c3)))) (q (q (q (w 0x250a03dcab10cda 0x244211fc2c30cea 0x8fc03d429b8586 0x2a4410a423f901a) (w 0xb0c48d42a995a2 0x159631e8d6885f3 0x2b422ccc5e11341 0x172a326c8a50112)) (q (w 0x19d4494475b8c7a 0x8fc03d8679112f 0xb0c4a1407b901a 0x203601582a8847f) (w 0x26c2460c7b50ae1 0x270c02a85e10cea 0x203203dc07b0cda 0x270c06f480d8112))) (q (q (w 0x37c2ea819281bf 0x26ca06fc66d00f6 0x152471c7d31426 0x1ec06f89b18bb6) (w 0x37e326889080f7 0x24e0ba80931895 0x1592216c42d0b9d 0x15964e6830912b2)) (q (w 0x5c00680130f51 0x27be2ed89ae9367 0x19b403d8e8f1275 0x1d6a03dc07b1216) (w 0x28e2015c22d0056 0x19e403d407580ea 0xcde19b8e2680f7 0x4fa3adcc1116b1))))))) (q (q (q (q (q (q (w 0x286660c8d7d1c52 0x2eba51cc62d1cb5 0x9dc7394a418206 0x32da05ec0bd0172) (w 0x13246994277820e 0x22ce2f188b294bf 0x1e6a470c6d311c1 0xd8c60d479b898e)) (q (w 0xaee1af82ba94db 0x38821a1c5d50685 0xd843b94a858116 0x2ac617e8c1c8ee7) (w 0x2032210c0810841 0x2c5f9480d8be6 0xd7e1af8c70958b 0x240a1d2c3610749))) (q (q (w 0x3c16449038da6 0x2b463038d0e8593 0x1bea30bc6070c2d 0x47c33346fb8d06) (w 0x28e63048a388ccf 0x2c0a05ec26f0179 0x120c707426f81e6 0x2c3e2ee8d0a9607)) (q (w 0x1d6a247c5dd091d 0x6a40ca475b8baa 0xb261fe82c8832b 0x20f2541c0f91505) (w 0x178c04e483d8bc2 0x242c2f48c169657 0x1ec6f689048bd3 0x18ac3b94b318cda)))) (q (q (q (w 0x19e459847738c62 0x2cde0bc819e9663 0x201a59dc697155d 0x213a403c5630672) (w 0x3cc47a4b4d81e6 0x3cc4304b5f90ae 0x235e2f388d696d3 0x1ee598883300f5)) (q (w 0x1ea5bbc5b10945 0xb146f4407b8cf2 0x27be2f089ee971f 0x22d25d5c5e110bd) (w 0x176c47f4baf8bc2 0x2f660938da697ab 0x15e25efc5db12e5 0x10e406a46378c6e))) (q (q (w 0x2aa205bc0b7034e 0x1a5c2754be380f6 0x1e12275c5330906 0x129445084831166) (w 0x4060808bc69143 0xf3c1e6836f0731 0xd841b184a28733 0xd8e3b2837c86c3)) (q (w 0x13ee27d850d1969 0x14cc286c4830949 0x2f1e2428e588a67 0x244a425c2c71095) (w 0x262c03d8bed8586 0x19b403d867711ee 0xd6c13689cc97e7 0x840e94c0386b2))))) (q (q (q (q (w 0x67c58581a69823 0xcfa0cfc0b5016e 0x24fa585c21b043e 0x17cc69b4c158582) (w 0x2f7e2f38bde9837 0xef222ac4550af5 0x19842474227844e 0x1ac09d43bd961e)) (q (w 0x18b41ce8a2a891f 0x129402583a4961f 0x41c24e4c1d8946 0x313e03b87a89897) (w 0x273262ac10b0fdd 0x3541ad835904e6 0x2282139c2950106 0x37e43f848a18726))) (q (q (w 0x2c00881c70392 0x13646ce4c59802a 0x32608b80c898e3 0x182630386090ca9) (w 0xf341e3801f06f9 0x1424288e486fb 0xf3400f80690e06 0x22c1cb8a4f078e)) (q (w 0x121631f8278800b 0x2462381c5e71221 0x175c49948e5858a 0x17944954a4f926a) (w 0x177c47a4c759266 0x17844994c7791fe 0x312e26c8c4a993b 0x1fca0e2c1070389)))) (q (q (q (w 0x228425447f38a7a 0x329603887dc9143 0xa219ecad90679 0xdd4077808f00ce) (w 0xc8c3594029839e 0xdc468840678d32 0x13bc28a408f8bc6 0x153426484b481df)) (q (w 0x182622d860895b3 0x12d25b5c07f16d5 0x352449b44c18982 0xdc41374cb79202) (w 0x33762f785c899af 0x1a9a67bc2f116a5 0x157c1dd4d0b93fe 0x2c6a687c4b90976))) (q (q (w 0x280a58dc32903da 0x12e43d3851f0c2a 0x118406e87c10cde 0x305c3f887dd0f52) (w 0x83413b8de501f2 0x1a440a1813f0112 0x3744564a03948a 0x229436d84d31162)) (q (w 0x4e430888c31152 0x3743e046118112 0x1b6c26987a91cf6 0x9dc6f280f912aa) (w 0x291450186110276 0xd4c14783550e86 0x14f46b24277862e 0x2cc445b89ce8c23)))))) (q (q (q (q (q (w 0x15562aa8a9e916f 0xeea501c26d1841 0xb1448a4a9f9b86 0x308627b858c9663) (w 0x24b4692c2c51225 0x34ce18486a89a5f 0x34de47b807b11f1 0x12d25f1cbe31335)) (q (w 0x27cc6684d498752 0x356e1b88cd09aa7 0x35226b6c77713e6 0x2926a4c54b0992) (w 0x61e0c381850066 0x3546264854b1aa1 0x44a6c1cc13110e 0x1ec5c44d93802e))) (q (q (w 0x4c1dd4b8999da 0x36cc0534d95886e 0x9cc601826708da 0x2bc40a28309139a) (w 0x20c1ad835918b2 0x29e36c80c3052a 0x387428184f71b25 0x1334053867908ea)) (q (w 0x1b64027828915e2 0x20fc161882c84cf 0xb446f84273905e 0x18c40558b490232) (w 0x284c15686b7039a 0x1dec38f86fd0052 0xf243bf87770eea 0x274443289b506e2)))) (q (q (q (w 0x262c4e1888912f2 0x113418b82990586 0x140e6ea83c885a3 0x2484488891316e2) (w 0x23d45b785028d6f 0x19d433c8aad120a 0x1cc408c86e88a07 0xa415681cd0156)) (q (w 0x1dfc3bb871f0dfa 0x26d434c83710792 0x22244bc89d110ca 0xa64161860d1552) (w 0x9cc35b850305a2 0xe4433a85cb0ba6 0x38ec03184bb0ef2 0x147c08980d9024a))) (q (q (w 0x38742c6844d0cee 0x3a413384070a0e 0x29c33c866d0116 0xbec5018257099a) (w 0xb6c5788223150e 0xd6413a831706b6 0x99e02786d90512 0x4943e18da512c1)) (q (w 0x1334133813f1afa 0x2f02133c6790cda 0xa2450182671b66 0x99e02784cd0db2) (w 0x70a139c5451841 0x1b64005800d139a 0x225416188c285a3 0x13340e189cd1132))))) (q (q (q (q (w 0x70e33c86d90cda 0x299450980f31925 0x147c3fc87f71d26 0x163c2f386850a16) (w 0x19dc3d584751c3a 0x2a1c43b87bd0656 0x26cc00988cf05f6 0x101465a80170ffa)) (q (w 0x19b413382d10386 0x29c33c86d904e6 0x163a053c4cd009e 0x1334053854b0e8a) (w 0xa2410740a78db2 0x304c50188870112 0x29c6a884cd04e6 0x360c05341c38db2))) (q (q (w 0x99e36c84cd04e6 0xa3c08986250771 0xd6c1338bbd0cf2 0xd9c33b8abf139a) (w 0x340098017080a 0x354426682731826 0x44a133c6d9014e 0x2ef433c828915e2)) (q (w 0x26ec1aa42d18db2 0xb440f28605060a 0x99c10d82250386 0x9cc00680170cee) (w 0x1b640538c131aa2 0x17e402740a7899a 0x796107804e8387 0x1722133c5dd1cc1)))) (q (q (q (w 0x2a3a168c63b0766 0xbee48088f901b6 0x275a056c54d0159 0xee623e8d5b0b8a) (w 0xf26416808511e9 0x1fc41381230fe1 0x48c6274503810a 0x35f42818879106a)) (q (w 0x12d2281c145027e 0x19fc3d5450b86d2 0x245403d89128b8b 0x189602a892e8c0b) (w 0xef235bc4591909 0x1a4c56843bd8a52 0x1d1666086a30dd3 0xd52374c6950dd1))) (q (q (w 0x34d455747799332 0x209e03e8ca48eff 0x221e2ae85571969 0x233244cc6771a6d) (w 0x7242e848cf8be2 0x2ab616087c29407 0x2252601c5f71169 0x1eb41608c138ce6)) (q (w 0x3086008800b002a 0x153a627c66d118d 0x1e3262cc7ad0582 0x30844614c85813a) (w 0x5400580110f86 0x2c00a878c9843 0xb143e14c938022 0x34d6266858e994b)))))))) (q (q (q (q (q (q (q (w 0x440058ca50f59 0x194c1be4d37802a 0x104420246538c2a 0x280a6a8c58f0b1a) (w 0x17cc0274a03875a 0x308669b8c209b07 0x22522d0c5a10d4d 0x177c06f4d378cfe)) (q (w 0x3b40184d938ba6 0x11fc12f8aae8063 0x97e45e889f0cca 0x232c33782430f4d) (w 0x5433686d1118e 0x1e9a6cec0110016 0x35b41e74da386e2 0x1e9c22f83710c2a))) (q (q (w 0x54108870d0ba6 0x7240e380110016 0x1b4413b88ca8423 0x8343478d9d06a2) (w 0x20c3f8821104f6 0x50c463811300c6 0x134c33687a9027e 0xb0c02788c31c6e)) (q (w 0xa84008800b002a 0x1f0443584871842 0x2c5768011002a 0x9de16189608423) (w 0x5410887ab0ce2 0x230a108c0110016 0x1932386c2c30ce2 0x22d2326c3bf0bf6)))) (q (q (q (w 0x177422d816d0cde 0x305c15488b100c6 0x1ea461082290392 0x54008800b0c9a) (w 0x5b42e9809c82db 0x8440b6cc93117a 0x15245ac70d1152 0x22d44614c939b26)) (q (w 0x84438688a91926 0x232c22d8b348423 0x147c25a470d8da2 0x2ea43da83910ae2) (w 0x18541b8808f08b6 0x19bc2e987a70b26 0x19b4463870d0d1e 0x19343d484d31842))) (q (q (w 0x1c3600a80110016 0x18c0418c430fe1 0x22d6008800b002a 0x2b3c45a8b750289) (w 0xdc46ad87cf0efa 0x19bc2e987a70c2a 0x1ea438688b1182e 0x308433688c70c9a)) (q (w 0x8440b687c109a6 0x1e3400880150016 0x5b6008800b002a 0x5b4108c6710f55) (w 0x9dc008800b002a 0x5b600880150016 0xeea06fc5d301bd 0x118c202470d886e))))) (q (q (q (q (w 0x16342c784f50a02 0x2cfe2808b3e916b 0x22d42a88547080a 0x19343c644058da6) (w 0x193245ac8a50c9b 0x2dd6008800b002a 0x2c00a816d0f85 0xcac66c416d8022)) (q (w 0x22a464987c315da 0x54008800b0cfe 0x2ea471b878c9753 0x22a464987c1185e) (w 0x54008800b0cfe 0xb3a5d4c8951b26 0x1ea444a82cf8ad6 0x225433f88a91752))) (q (q (w 0x2ea600a80110016 0x22a26b6c2db1731 0x231c44a867f059e 0x1e9c158883c859f) (w 0x4400580150cfa 0xbcc12f82be9b3b 0x2e6466081f10232 0x123400c8a6d0cd2)) (q (w 0x30b4074810506f2 0x21dc6648d9d0566 0x1f4c33e8a110f4e 0x2de453289f313fe) (w 0x1a1440187f90fee 0x229426887c3117a 0x231c5d487bd059e 0x22a464987c11b26)))) (q (q (q (w 0x71c0b688950cfe 0x46600880150016 0x230a12fc6791129 0x225412f81190ce6) (w 0x2dd4452411982da 0x97c5d488c682db 0x5b44b0854106f3 0x5b6008800b002a)) (q (w 0x164c29784290ae1 0x19f450887a710ee 0x1fdc40087d314e6 0x324c3e0868509a2) (w 0x46444a867f1152 0x540b687bd114a 0xb0c06f800b0022 0x193446140df8a9e))) (q (q (w 0x2c00a88a501be 0x14bc2b840df8022 0x29b63e98b7e8c9b 0x17641b883c70eea) (w 0x22a433787a70b26 0x4400580150ce2 0x46406f8395089e 0x44005801504ee)) (q (w 0xb3c4b042778a9e 0x5413b825f1826 0x37e06f80110016 0x231c3ec881f1cd9) (w 0x300c448425f8cda 0x12da13bc5d31456 0x14e429f87c115da 0x4400580150a3e)))))) (q (q (q (q (q (w 0x305c12f8276859f 0xb3c31a83951842 0x4421183bf0776 0x37c45884e10b5e) (w 0xee4456425f8232 0x34ac30a851f0a9a 0x19bc33887a71152 0x2c00a825f0f7a)) (q (w 0x46421185af0022 0x305c2e9866d118e 0x308406f88b10db6 0x440058015116a) (w 0x1f042a6875c84bf 0x1b4c20288a91926 0x229426f816d0f7a 0x46421185af0446))) (q (q (w 0x258461080df1162 0x4400a800b04be 0x153469e8d5082db 0x19fc6d24277899a) (w 0x9dc4568c930f56 0x37c458854f0da6 0x2c12f89611842 0x5b41df83bb002a)) (q (w 0x16bc00881190846 0x4666178a7681bf 0x37c46584e906f1 0x2c00a825f12c2) (w 0x153469a40df8022 0xd04610416d8da6 0x59630a816484bf 0x369213bc08f1181)))) (q (q (q (w 0x1cec14342cf8cfa 0x19bc46142198432 0x116c13b43799056 0xee6690857084ef) (w 0x19b446382770421 0x20ac46183790f4e 0xde6008800b002a 0x21ac202c3350d8d)) (q (w 0x147c12f889d0a56 0x2e7432a83790c52 0x185422d85e30ffe 0xa1e39e828684bf) (w 0x97c29cc4c70f81 0x35ac008800b002a 0x232c29485388e77 0x4400580150e76))) (q (q (w 0x39ac69b453986f2 0x397c3d3473b955e 0x1cf6008800b002a 0xe441e3836f0e75) (w 0x232c12f87c1096a 0x10c412e85390e7a 0x346432e865510ea 0x27cc4ff877d173a)) (q (w 0x35ac3fc88010ffe 0x178c30a867112c2 0x4400580150f4e 0x147c22d88bd113e) (w 0x97e33d88c706f2 0x97a1b7c32319c9 0x83c448425f8cee 0x19741e7827b00c6))))) (q (q (q (q (w 0x23c30a87770fc6 0x178c22d81c9038e 0x313c12f88a906e2 0x4400580150f4e) (w 0x22cc00e8e148393 0x227c5b08b390902 0x299467789f3117a 0x11c1bc8e710ff2)) (q (w 0x20043be83cf1746 0x178c0e489610d0a 0x2c00a87a706e2 0x116c12f88a90022) (w 0x2c00a82ce8393 0x186c4f3425f8022 0x97c4b042cf86da 0x153c008800b002a))) (q (q (w 0x7260e4866f0392 0x37c45c880d0f19 0xe8c2dc425f9842 0x87412f43798b76) (w 0x54008800b0452 0x1fea0e4c1c9114a 0x1b6c2d4421d8cbe 0x305c2f888b88453)) (q (w 0x724458889101be 0x1a445fa865684bf 0xe8e30a85d50c56 0x2c00a825f18b1) (w 0x5433987ef0022 0x191212fc0110016 0x88c50183ad15b2 0x20f44b042239a92)))) (q (q (q (w 0x4400a800b04be 0x231c33e82b10f4e 0x4400a800b0cf2 0x10c633e8bae8563) (w 0x258421880550b89 0x4400a800b04be 0x124c6d187a88a73 0x22a407482230cfa)) (q (w 0x37c33f82b31172 0x71c34287f914ca 0xac421881c91162 0x97c4b085390f82) (w 0x72600880150016 0x1fba111cb9915a9 0x97c4b081c90a82 0x72600880150016))) (q (q (w 0x12d212fc4e90fdd 0x4a456b42b18996 0x18546ad4431899a 0x12d467c83e48a73) (w 0x153e33987ee8a83 0xfec65287fd155a 0x16ee0e4840107ea 0x29f41e0c3c10b45)) (q (w 0x1e9c30a87870b26 0x174c2fd85f70f52 0x17c42e4473b8d22 0x1ad455d86290f8a) (w 0x1f1239ec1c906d2 0x14c4709473b8e76 0x12fc2858aed099a 0xfd41fd83690802))))))) (q (q (q (q (q (q (w 0x20ac3d4475d893e 0x134c2688e1312c2 0xfd420083fb099a 0x1f0a3e2c51f0392) (w 0x1fee24f8aed0656 0x1fec0e483690975 0xda43fd84bf0f8a 0x1d8c1d347c58392)) (q (w 0x172413886448ec7 0x1dac1bc47fb8b9e 0x284c39e878c9057 0x17c439d473d8f66) (w 0x20744f987d7009e 0x19b43d889df1036 0xda4158851f182e 0x10041fd85bb194e))) (q (q (w 0x1cee3e281c907ea 0x127c1b48aed0975 0x1cf42b8486b8392 0x133c3d4845b0f8a) (w 0x1cec709818b10d6 0x72420083f507f6 0xfec39d86ab0ad2 0x142a39ec1c90802)) (q (w 0x142e0e4873d09a6 0xd6a39ec3031d25 0x1d723e2c3551376 0x142e0e4850b0a3e) (w 0x29a43aec67d1135 0x1d762f0875c90d7 0xfd41fd840110d5 0x1a143fc89ff0392)))) (q (q (q (w 0xfec3d886910eba 0x25840e483f50802 0x258412f86790a16 0x353c3d4450b8a16) (w 0x147c1b484bb09a2 0x142c3de854d1c26 0x72420083fb07ea 0x384c28f8d4e90d7)) (q (w 0xfd428587bd0a9a 0x22460e4840107f6 0x2bac2a081ad0031 0x1e3444889b30112) (w 0x13a43f7886b095e 0x158443b836906ce 0x142c3de854d1c26 0x7241fa840107f6))) (q (q (w 0x26cc26889388a83 0x1a142e985e70f1a 0xd9c2a087b715a6 0x10041fa83fb06d2) (w 0x9dc3d445418392 0x19bc3d3804f1526 0x19b433887b10f56 0x384c2a087fd0da2)) (q (w 0x16ec653851f0a9a 0x7241fa840107f6 0x3682285c50b0f7a 0x35dc44d81ad0e7a) (w 0x1e3433c87b1107a 0x116c2f382c30fde 0x258470987a90f86 0x13342688aed026a))))) (q (q (q (q (w 0x142c25a84bf09a6 0x16ec653849f06d2 0x7241fa840107f6 0x133c52e804e8a17) (w 0x1cf62a682b08a83 0x12345c6821d0f29 0x185468587f8843b 0x312c00c868505e2)) (q (w 0x19dc4b087b10bc2 0xd9c33d87a70ce2 0xfd41fd84011366 0x126c6e0486b8392) (w 0xfd41fd84011366 0x21ae435878d0392 0x226c33784e912c1 0x7241fd83f50802))) (q (q (w 0x142c5c4868089d3 0x7241fd83f50802 0x21de19a87428d03 0x13a42cb84e30d01) (w 0x100443582a11366 0x13a60e483fb07ea 0xd9c02a85d31271 0x26cc2858ced06d2)) (q (w 0x7241fa83fb0802 0x13a443587ab0f1a 0x1ff42fd89388d03 0xd9c3c684e90d02) (w 0xfec20089b306d2 0x153c1b3c1c907ea 0x1d7406d85c489d3 0x33b43c184e912c2)))) (q (q (q (w 0xfd41fd84010a16 0x1e341b387ef0392 0x13a628f8d2a86cf 0x32122a7c66f1135) (w 0x17162858ced0f06 0x1a0622d808f1d15 0x10041fa83fb0b89 0x153c1b385e30392)) (q (w 0x72420083f507f6 0x14842b842118422 0x19fc12f454f88b6 0x25842f380550f56) (w 0x142c67683670422 0x72420083fb07ea 0x97e2a58dc28423 0x129a1fdc5451b85))) (q (q (w 0x2ca413344018cc2 0x281a285c47d0912 0x397a2e2c6610cbe 0x1a7a3aec7f913fe) (w 0x4243e047838b8a 0x41409d478d81f6 0x1dc03587c090d7 0x1c403e87c09123)) (q (w 0x17bc1d58d229137 0x198c3348b8a8757 0x1222334c73f055a 0x1cfe53289f314c2) (w 0x33a44ec671131d 0x12e244fc0d7087a 0x198c0a548b38ab2 0x172422284b4916b)))))) (q (q (q (q (q (w 0x110422284b69183 0x143c27e800c8883 0x232e1d98bb4888b 0x24e6179861d0d4d) (w 0x60e0c18a3d0311 0xab24d9c0391781 0x1f3437e8811116a 0x1f4630a8b590fa2)) (q (w 0x22d61098dcd1d31 0x1a724ddc0f901cd 0x11a4307469d8cbe 0x279e1c38e1707da) (w 0x14620c9c66d0325 0xf22501c3f307fa 0xea40064a078372 0x10ec1d543a9957e))) (q (q (w 0xeae66e87fb07e6 0x13b421c84111969 0xe8c628824289db 0xc5c5d986a08487) (w 0x9ec1ad835905b6 0x90e34886150486 0x24041d1c0db1199 0x23e4270868f0ba6)) (q (w 0x32d251ec79312d2 0x2832236c46d08ce 0x20b2284c3f70a12 0xfb41a4846f0366) (w 0x23b4426803b063a 0x178c47a8c19177a 0x283603e890101b6 0xd240d58c9b1099)))) (q (q (q (w 0x25a443788ed0636 0x5121a4ca0d11f2 0x1f413d82170072 0x20543b08348941b) (w 0x283434886150d42 0xd2464d89568693 0x19bc47e84e1119a 0x23dc5518c1711de)) (q (w 0x292448443498ce2 0x29221a4c4e10692 0x142449346a189c2 0x35a284c0090206) (w 0x356a493c1450066 0x2062506c80f0f96 0x40c47b895716de 0x206647e80e90216))) (q (q (w 0x514524c07d009d 0x185440c84e114c3 0xd242e98aa311fa 0x12d447c48198cde) (w 0xc54169833e955b 0x313413d835b06b2 0x14246a586bf1212 0x174c00388cb096a)) (q (w 0x171467a42d38d36 0xb4c47c847d062b 0xd242e9867111ee 0x185451e84e111ea) (w 0x1134551866f11fa 0x206447786db06ca 0x146c69e813085a7 0x2f0464d89090216))))) (q (q (q (q (w 0x23fc300870d0486 0x23f41b2841105a6 0x1a6c1a480070012 0x1b6c51e84e10fd2) (w 0x2a8c337881911de 0x1b6c51e8c0885a7 0xcfe27087e911de 0x14263488d7113c1)) (q (w 0xcfc0b6890911da 0x21bc169851f09da 0x206447786db147a 0xb4e551866f11fa) (w 0xb4c19fc5fb1199 0xcfc1a442d38692 0x1534686873c867f 0x19c447b80db11f2))) (q (q (w 0x174c00389010d9e 0x336239ec33f0692 0x23dc18e8d5b102e 0xe4447c84c111da) (w 0x23bc1a187871b62 0x23d416985d318fe 0x19bc47e8615067e 0xd242f888ff1546)) (q (w 0xb4e466873d1212 0x117c13d89271059 0x147c53e8345089a 0x1cf4484869105a6) (w 0x23342f8807d11fe 0x19bc47e84e10c2a 0x23d455183490ba6 0x36c47b42d3867e)))) (q (q (q (w 0x174c46689010ce2 0xcfe47c89090d42 0xcfa1a2cb830d81 0x23ba19fc9090a9a) (w 0x21bc51e8a8b0db6 0x2024509851f0a12 0x23f419f869114d2 0x233219fc8ed0cde)) (q (w 0x90c387434980e2 0x19bc47e8c170db6 0xcfe19f8aa28983 0x1c3e19f84e10b19) (w 0x10ec69485ef16dd 0x27cc35f85a30d86 0x31043f189090cbe 0x1854142865d189a))) (q (q (w 0x1cf622685d311fa 0x10ec69485ef08e9 0x138434786bf0e92 0x242426088cc902f) (w 0x20b439e88ef102e 0x1384347866f11ee 0x1c3c19f83650822 0x1d542e08aac8983)) (q (w 0x19bc47e8d2b0d7e 0x138434785d311ee 0x130423788f508ce 0x23fa260c33f06ca) (w 0x13044848d55119e 0x1a3c2e98365089a 0x241c30a833f09c2 0x19c4336866f11fa))))))))) (q (q (q (q (q (q (q (q (w 0x4ac09287ee8983 0x1c3e1a187868b83 0x233239ec5c10971 0x18443c947558112) (w 0x21bc607881d161a 0x1cf447c8bd911da 0x1b3c48486d5120e 0x1384169833f0982)) (q (w 0x178c1d187928983 0xcfc39e88f91202 0x138433788fd05a6 0xb4c6bd88f485a7) (w 0x197c68942d38982 0x185432a8a210fc6 0x13062988508867f 0x2d1a308c12910dd))) (q (q (w 0x1dac3978d030d2e 0x20ac398473d8eda 0x205e57388fc8edb 0x97c158870d0b1d) (w 0x7a2158c4cb0a96 0x8a40274819851e 0x1f2c1e08a2a9057 0x164c404880f0fa6)) (q (w 0x232e33788fc8783 0x4a425f48cf8bc6 0xe4447c886f124f 0x1a0406d851f0a62) (w 0x23f447b85e304ee 0x2a84480866f0ce2 0x2a2e14a8b2c947b 0x284c5348b9f11f9)))) (q (q (q (w 0x2ab63da87b313fe 0x24141698a3d11f5 0x23ec13b8792947b 0x2a8433788fd05a6) (w 0x1afc314833e9577 0x2a8428f88fd119e 0x2aec33888f716de 0x116c1df86d10cde)) (q (w 0xb4c47d8a3d1212 0x23b219fc8cd120a 0x28f6094886f0982 0x23f451e89551199) (w 0x28f647a8aa10cde 0x23dc426847d0f11 0x3a41b380fd01f2 0x1fa409f83c900e6))) (q (q (w 0x2ab23c4c8f50286 0x2f62556caa10d22 0x21bc4268abb9832 0x11842bb81af036a) (w 0x6b45ec886e957f 0x2b5647b8a8f0216 0x354068837f1931 0x113402f805707ca)) (q (w 0x41c085857706ce 0x3a418788f715aa 0x20b41e48e3b028a 0x1e2408a8aad157e) (w 0x138c51e88f90a52 0x1754668430f91ea 0x349a51ec6150f13 0xc3c47d4aad88fa))))) (q (q (q (q (w 0x241419f88f51056 0xeb43c388fe861f 0x29744664abf8722 0x2b5e47a86d1099e) (w 0x23f447b85d50745 0x23fc480866f0ce2 0xc3c4848ad711f2 0x2f921d1c905067e)) (q (w 0xcfc47a83a30bde 0x241418789090da2 0xcfe58f8570861f 0x95c35386e90d45) (w 0x36a1d1c2db1332 0x233e4668901119e 0xbd6191832905e9 0x213256bc45b0ca9))) (q (q (w 0x86c0f74ad9835a 0x1cf639e837883df 0x1e0a573c7d31426 0x19946794a0d941a) (w 0x2ca633d8928963f 0xedc596c5c10975 0x221c25c4b758fde 0x2a7e54f8d3c96ff)) (q (w 0x23d25c1c83311dd 0x15447b4b898bce 0x2e2e26684d711f2 0x103c1ec867b0719) (w 0x20c466438d893a 0x10dc276892687b3 0x21bc29887ea924f 0x23d447d844d124e)))) (q (q (q (w 0x249e26384b48fd7 0x20b409481af10dd 0x1fac2688465096e 0x1fae21b88fb09da) (w 0x6bc43784d11c95 0x225c4168d77173f 0x1134231846511f6 0x2ea621b889909da)) (q (w 0x2ebe44c80a71705 0x2ece2e985c918ed 0x2ed644c8a571705 0x35dc5da87eb1211) (w 0x10dc5d48bb3089a 0x1fae44c843b0ada 0x10dc3f5843111f5 0x14c415a47eb9132))) (q (q (w 0x10dc5d48bb3089a 0xad621d8baf11f6 0x1b3447781b11aed 0x113415a89090d7e) (w 0x23ec21b8ba91766 0xad6276843b175e 0xad615a87eb10dd 0x23d41e38371123d)) (q (w 0x50a3f5c391089a 0x32c25f87eb09a2 0x20b43be81290342 0x6b40da880110de) (w 0x13b42268d770d0a 0x13fc42684ef1132 0x13ec47b8411196a 0x32e15a8b4311f6)))))) (q (q (q (q (q (w 0x32a15ac1b71aed 0x12c54240cb912e 0x122425189e3004a 0x1ecc53289fb091a) (w 0x11f429485710f6a 0x29144dd87ee89f7 0x68423980b1119a 0x23e409484ed09de)) (q (w 0x2cd4437816709f6 0x23b447d8907089a 0x23dc208851507fa 0x2f52239c0cb0a2e) (w 0x21bc09484730382 0x113427d8b3511f2 0x23b40b388fb120e 0x70647b80cb0a2e))) (q (q (w 0x20344ac899905b1 0x85c10a81d703ee 0x24a473c8087052a 0x11c423b88cd17aa) (w 0x13bc47681c11212 0x225428a851707fa 0x7062e980cb0822 0x279c71d81131779)) (q (w 0x233449484f90112 0x10445c48463196a 0x7042c185d30196 0x118c52f8cb48383) (w 0x256c33d81c088e7 0x28d424d814489f7 0x13ec0448487077e 0x24220e0c8cd0382)))) (q (q (q (w 0x29cc2b88529080a 0x6e4437880111de 0x20b46bb83e10d0a 0x10ec231846511f6) (w 0x704208844d196a 0x101627684c311f2 0x18a432a867b16f9 0x14a448483350d8e)) (q (w 0x23bc5398b9d0ae2 0x6dc43788010ffe 0x21346bb83e10d0a 0x101427a84fd11f6) (w 0x13b422684c311f2 0x101606589070382 0x365a24dce1711f9 0x23dc02a88f909da))) (q (q (w 0x13a202c1c1080a 0x26cc74d44c38bda 0x2e8c47e88cd00ee 0x1a1447788010efa) (w 0x17044768391058a 0x15447c84b9096a 0x32d423a84f511ee 0x70420884ed089a)) (q (w 0x13ee2c1840511ea 0x1a5413f82830efd 0x29a432e865f0d26 0x1fe44ff89f30c2a) (w 0x23f2141c7ff173a 0x24044788283081a 0x10dc21d8423089a 0x23343428467105a))))) (q (q (q (q (w 0x32c48381c109f6 0x682206c40511ea 0x5ee04b817b17b2 0x33c51486e10d7d) (w 0x21bc4848bcf02f6 0x113444a83e118b6 0x10ec47d88f50d06 0x280c23c83d9087a)) (q (w 0x11c4342880114e6 0x13b42088405081a 0x23e20bdc0cb0382 0xff428a817b124e) (w 0x13b420684711a12 0x5ee20280cb0822 0x17041ecc10b0289 0x35544848b7f080b))) (q (q (w 0x21433d88fd0c2a 0x241c208844d08ee 0x5ec47f81c10196 0x126c466440d87fa) (w 0x24246aa86130c2a 0x119e47f85c11a56 0x35da24dc4d10971 0x306428b44fb835e)) (q (w 0x126c2e084d1081a 0x13b420888950752 0x161c233440d8196 0x113421b849b081a) (w 0x704065890709da 0x13b426884b502f6 0x119e5b186c6881b 0x22ac675449b866a)))) (q (q (q (w 0x1fae1ca829e8eff 0x23ba386c77f0e19 0xb6c4ab831706ae 0x34f44848c2919b2) (w 0x28e432d827b0e1a 0x21341678cc11272 0x139c27a84f911ee 0x704276844d11e2)) (q (w 0x284c3fc89ff14ca 0x35ac3ff8b9d0fee 0x5ec47f840d11ea 0xd5e2c380cb120e) (w 0x196c18b833b11dd 0x235466c82db10a6 0x20b44fc89091852 0xd5c65a846d1b2a))) (q (q (w 0x704208844d0b0e 0x1ffc5ce87f71426 0x23fc20688f51ad6 0xd5e065890702f6) (w 0x23b411e831d05e9 0x24246148d5519b2 0x3424501816713f2 0x1134480835708e2)) (q (w 0x1fdc50981c10822 0x23fc20688f51ad6 0xbd6065890702f6 0x11c41fe84c70a29) (w 0x104420682f50b06 0x136460c42f58196 0x22545ec8b0108f2 0x6940aa886f11de))))))) (q (q (q (q (q (q (w 0x21bc1d18335034e 0x32d41f08423087a 0x23c428284fd11f6 0x1044276844d112a) (w 0xbd447c805511ee 0x70434287f913fe 0xd5e47780cb120e 0x23343d78d6d1bb5)) (q (w 0x23d419a886f023a 0x13d465a8463158e 0x23dc20888950b0e 0x27ec17a88f900aa) (w 0x241c0e086850fee 0x23bc0bd88ff0196 0x13bc24d886e8747 0xe8c47d851907c2))) (q (q (w 0x1134477835711da 0x23e40bd841109da 0x20cc06581c105ea 0x196c13f8d8086af) (w 0x33044168b470c36 0x13d4426846d11aa 0x8f44e488fb0a0a 0x284c5398b9d0f3e)) (q (w 0x1fdc40087ff13fe 0x1a4461486850ff2 0x15447b83571212 0x5ec47f82f511f2) (w 0x23c406589070382 0x23ea065c44d1202 0x5ee065890505a6 0x27e20e0c43b0d7d)))) (q (q (q (w 0x19c428a423d886e 0xbd626284b484ff 0xd5e2948b331ba5 0x3e408180b106cd) (w 0x138c55d813d0342 0x241418788ef140e 0xcdc0d2413d877e 0xb6c0c0809b018e)) (q (w 0x27dc29387f50d4e 0x123401280e919be 0x1ed453289ff0912 0xfe4437813d0af6) (w 0x59c27e88f708fa 0x139c276889511e2 0x11c41df847709de 0x23b465a83571212))) (q (q (w 0x1134550830f11de 0x15b420880cb120a 0x19c428b40c782f6 0x5ec2b6869b018e) (w 0x31e06589051542 0x104406383fd04fd 0x2a8434d817b0ada 0x1452063c0cb120a)) (q (w 0x34241fe813d85ea 0x4f213fc41108e2 0x4f620883fd086e 0x9fa17acdb510dd) (w 0x2a8434d817b0ada 0x23e4065890509da 0x6c417a427f818e 0x241418788ef168a))))) (q (q (q (q (w 0x19541bb8a3885eb 0x1f4c4f987e119a2 0x1a7219bc5d50faa 0xd1c1bb865d13ea) (w 0xba419b85b91472 0x29a42ea85930d4e 0xb7433788fd0c2a 0x23c4550830f11de)) (q (w 0x23fc17a8793120a 0x133c25a8391075a 0x4f465a84e704fe 0x5ec2b680c711f2) (w 0x32c4828aa10d36 0x31e22684ed0822 0x23f2065c8331209 0x19c4482413d8cf6))) (q (q (w 0x9fe55080ca82f7 0x351217ace0b00d1 0x116c15a43378a3e 0x14c430884b686af) (w 0x19dc48343678a3e 0x241c1bb8aaa8747 0x1036555890687c3 0x2dbc55f84d11a61)) (q (w 0x233432e844d081a 0xdac1f08aaf0462 0x18c446a86170b46 0x2404478833d0c66) (w 0x1a5c32f86b500ce 0x241c44c832b0d66 0x1fdc3e987f913e6 0x241434287ff173a)))) (q (q (q (w 0xcf62cb89e11542 0x6bc5cf855910dd 0x2a8444b890487c3 0x157c65a440d8d36) (w 0x1a6c13f446d8ab2 0x11de09687ee84ff 0x23521afc02506bd 0x50a24dc6291bde)) (q (w 0x21c02744c58252 0x13602681f2810f 0x2262276ca370d69 0x13be13f88ef014e) (w 0x4a4236844118c9 0xcf45ad886f105a 0x1fdc4008a1314e6 0x19d447e840d0d0a))) (q (q (w 0x32d4650890906ce 0x13bc47d88950752 0x1a6c55089051132 0x4a423684b68883) (w 0x110622088ec88db 0xe3c5ca84470969 0x213423283e50cee 0x6bc0d6882d0792)) (q (w 0xea4220846d10de 0xefc44c8895196a 0xe3e27788fb0cea 0x89c27f8a411659) (w 0xf840d6882d109a 0x226427788fb04fe 0xd9c48443a990de 0x34ac48443679a7a)))))) (q (q (q (q (q (w 0xd9c1d68abf07c3 0x19d447e88990a3e 0xd9e1fe84ef11f6 0x295c2368abf1211) (w 0x23bc33a88fd1132 0x221c695444184fe 0x111e1d68abf1212 0x110422383a91a89)) (q (w 0x1a143fb87d306ce 0xff447e840d1132 0x13bc47d8675071e 0xd9e34d8aa1120a) (w 0x144c1c7cad90ae9 0x147c18486230d52 0x1b04695886f12b2 0x28ac484862914ae))) (q (q (w 0x20043e98a73157e 0xeb447f86850fee 0x23f420688950722 0xfcc13f88ef0cea) (w 0x241427788fb1132 0xf821d4c69b1542 0x17fa1f0c51f0a62 0x104c1f183e50112)) (q (w 0x89c289866b0d52 0x9fc1f0894d109a 0x19d420683a907e6 0x241427788fb06ce) (w 0x15c21f0c69b1542 0x235439e84530a5a 0xf844378a571212 0x240447888ff0b26)))) (q (q (q (w 0x9fc47783bf093e 0x1fdc50987d3080e 0x1034342880114e6 0x22641b3867511fa) (w 0x2a8448284ef11f6 0x4a453a43e18d36 0x195a1f1c89907c2 0x25646b486290676)) (q (w 0x144c35486130c46 0x15a44a68565109a 0x12d428f83e310de 0x1a143ff8b9d07c2) (w 0x9fc477840d112a 0x23ec44c83f707e6 0x1a6c550890509de 0x23b219dc3670752))) (q (q (w 0x1a143fb8a13067a 0x241433a88fd081a 0x2424298869b1542 0x9fc477833b0d9a) (w 0x1fba13fc4ef11f6 0x38dc466433b81fa 0x9fc43788990252 0x15c213fc89909a2)) (q (w 0xe9a19ec52d089e 0xd9e1e383cf008e 0x284c34f88dd14ed 0x1fe43fb82cd13fe) (w 0x1a443428c371852 0x81463b8b8a859b 0x7e418788fb12ce 0x118456d43a780ba))))) (q (q (q (q (w 0x21bc18b882d0a62 0xd54484827b052a 0x26644688bd707a6 0x121d4c30f112a) (w 0x27ec3e9877d089a 0x1fdc400829501aa 0x31dc5708685105a 0x131c26c8a3511f2)) (q (w 0x3c0b38113090e 0x7e447f8059000e 0x4ec1d3830f11da 0xe9e102805d00e2) (w 0xbea1e3cc3510dd 0xf8618784d117aa 0x16f4240847f0fd5 0x2994451848d0926))) (q (q (w 0x1a143fb87d30ff2 0x2a3c1f088f518ee 0x2404102813b01d2 0x1740f580710082) (w 0xe9c18781f911fe 0x21bc6718906874f 0x262457885d3062e 0x89414482a906b2)) (q (w 0x225446883a91212 0xea61d38071061e 0x2ce059848517a5 0xccc05984fb1059) (w 0x15b4341869b0dba 0x2ce47a845b061e 0x1a1446a853109d9 0xd4c484831707c3)))) (q (q (q (w 0x2cc48382270d9a 0x2ce187884d0682 0xcc405c8b371791 0x2cc4378bd90a3a) (w 0xaa40f485d30bf2 0x86c112828903ea 0xe9c0388007112a 0x2ce42688ff0752)) (q (w 0x22544268999117d 0x116c6bb830e844f 0x20b4113886f035e 0x2cc4cc8353052a) (w 0x31dc47a884d112a 0xf8443740b3861e 0x75c4ac89771212 0x2cc18b834f041e))) (q (q (w 0x23fc1d483a700e2 0xc3c63b884d112a 0x85440c82128167 0x1a0c05985fd044f) (w 0xc3c1d38071000e 0x23dc5478dc08167 0x23e40958e368753 0x2cc5ea83a901b6)) (q (w 0x11ea059c30f1202 0x372a1f0c0b303c2 0x299459c43e38bda 0x23d42f386850ff2) (w 0x3a41f188fd061e 0x36c47c812b0276 0x1c418789010bce 0x2cc1f083f791ea)))))))) (q (q (q (q (q (q (w 0x23e40d78c0487c3 0x89c14a83e3105a 0xe9c003830f042a 0xdd4450440d80e2) (w 0x19944f989fb108e 0x1a1461587f90fee 0x226447e852b120e 0x103426385ed11f2)) (q (w 0x23d443781150bce 0xea40a2851d0276 0x2cc1f088f7151e 0x1c4187890111e2) (w 0x5142e082fa8167 0xf1a17dcb8b0286 0xea448388ed17b2 0x23d447c889912ce))) (q (q (w 0x242449485e707c6 0x23ec17d88951cee 0x1c038884d0166 0x23ec17d8bd5061e) (w 0x1c4003830f0166 0x179c0f088f48167 0xc3c2e9822717aa 0x7861d38071000e)) (q (w 0x23e406d867b11ed 0x1c480822707c6 0x2dd217dc3a700e2 0xdd6003800f098e) (w 0xa543fc8e2f14f5 0x241c41686850c2a 0x23dc1ba889915c2 0x17cc47e88f507ee)))) (q (q (q (w 0x1c418782fb0bda 0xbee0f080b3074e 0x2b8422d800511d9 0x1fdc3e989fb0166) (w 0x78434288010efa 0xc3c47c82fb11fe 0x2b541ef886e85f7 0x28d46e0814317b2)) (q (w 0x200453982fb11ea 0x23e406d88f70d0a 0x78403880071202 0x131c08942fb861e) (w 0x3c095813b0286 0x33541d2400f800e 0x197c349853b155e 0x1a8c25284a70c36))) (q (q (w 0x330449c8b990d4e 0x1f4c4fd87f913fe 0x376c16d86850fee 0x23c462389090da6) (w 0x23e402088951202 0x21bc08a8899120e 0x2e2c0a188ed17b2 0x59c00782fb11f6)) (q (w 0x1c18781e10166 0x31c2c6437580e2 0x52c09e43a58b1e 0x27fc4fd84a50cc2) (w 0x147c6b587f90fee 0x1b4c6ed82db074a 0x23b41ba8c471212 0x50c08a8bd910de))))) (q (q (q (q (w 0x241c47d88f71716 0x23e444c82fb01b6 0x225448081e1001e 0x59c0388007061e) (w 0xcac1ae400f8166 0x52e32285cc8167 0x31b20f0c3b70975 0x29242e042fb8102)) (q (w 0x81a1d3c56706eb 0x4ce26385c10266 0x1fba103c10b040d 0x14040998207017e) (w 0xe9c2a58545196a 0xe3a099c349098e 0x12e45bf851f0a1e 0x284c53989fd1212))) (q (q (w 0x2ca434287f71002 0x15c2103c4c70746 0x147c1a4ca770c92 0x284c539879f0972) (w 0x1fe43fb880113fe 0xdd45268b290d0a 0x19dc48384c7093e 0xe8e3aa88f4871f)) (q (w 0x23b41ba8207071d 0xe9e041804e840f 0x1dec3dc8dc7105a 0x12e41c8851f0796) (w 0x81c24e836b0976 0x18c26387ef01fa 0x3092103c3a31652 0x147c58b43a9898e)))) (q (q (q (w 0x6bc25d84b90722 0x81c03b882d08ba 0x18c26383a30752 0x4cc47d42079652) (w 0xe3c47d4207840e 0xdd40bd82070266 0x81e6a987e28267 0xdd626381330809)) (q (w 0x15341c7c6d30749 0x42c00787ee8747 0x1e6c0a088cd11de 0xdd409984c71066) (w 0x140465a413382f6 0xdd6097847682f7 0x5ea1d2c75d0d09 0x21dc36e417b89ea))) (q (q (w 0x1a4467b43a987a6 0xf2e25686c6878f 0xf7e4f989ff1721 0x18542f186550fc6) (w 0x1754103865687c3 0x106c1c542078c56 0x1bc47204037806e 0x27cc53283710c2a)) (q (w 0x12ec1eb86a48717 0xcb41ff43d7887e 0x199416b432d9452 0x1f4c4fd84a90946) (w 0x43e087803e87c7 0x239a1fbc52b1299 0x15447c43ff91ae 0x266a202c8f7120a)))))) (q (q (q (q (w 0x1ffa206c98b00f6 0x13645b5416582ca 0x3f408589608837 0x11063118d32887f) (w 0x2562223c127091d 0x36f436344658392 0x102c6fe446d8cbe 0x1df43fc89ff0f3e)) (q (w 0x29da23bc6851002 0x1ff2131c9df04c6 0x69223dc4f50a02 0x19b45f1448582aa) (w 0x12b610f8ac4891f 0x2302224c5630891 0x11a423944ed8766 0x13be0e48e3e88e7))) (q (q (w 0xf0227cc3710e7d 0x2044f343c18bb2 0x24e0d4809289f7 0x22820d4c6510ca5) (w 0x137c1f5436186c2 0x19f44a144fd8112 0x15416382c511da 0x3272287cbfd09ff)) (q (w 0x13fc02a850f0cfa 0xa5c11f892889ff 0x38ec03a87a306d2 0x22426f8bbd13de) (w 0x251c02785d30392 0x24442ef891a847f 0x143e161870286d3 0x145611f867d1712)))) (q (w 0x276c11284630295 0x17c16182a909fa 0x84473b800f040a 0x13ec33e8e3b0226) (w 0x22426f8bbd1af6 0x13fc0e4823f0a2a 0x174c03d8487009e 0x14b80aa))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,59489890207579535826670932936966463504),(6,119860593524869),(7,869293695471509556),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(20,126034243265919892595023877),(21,77077581330116591167545506),(22,66498890031625530464845957),(24,14647097636781151133702),(27,116561655931021),(38,32039153918684608174850087),(39,168),(41,1657381843852976176),(42,66527433515093),(45,1035941177416278159),(51,1720444882952609847),(54,6383334645262242160775),(55,70125667467947571359654023),(58,571997214891512034342143697031),(61,16979255381),(67,13490069641),(69,67),(71,1878069770868924489),(73,47189743978921096183509524786616369169),(74,15089778950056423038980),(78,761166618121920597),(81,8117490733721517793428),(83,139103322169537),(85,389300641935207681905832873525591345864708),(86,1148557008301646014),(89,314470019017617724775464173599),(91,62568921720526025079791752),(94,8523359642336978264207),(95,118761551216787),(99,121510062096436),(100,14647106643980540108804),(101,136351521972276),(102,1121523314164293729),(105,11806208975238779371537),(109,6235476935654773530676),(110,38388006895679902000422967),(111,1335399),(119,9298167940976408625307),(123,74961702666184630087909448),(127,815238954265788563),(128,8117526762517597233299),(135,59244043621148172366184581),(140,4686036011203483730014),(153,118211795648564),(158,117110068772916),(163,4686035998007800537108),(164,1153058409308422313),(165,123703179010133),(166,10066501641),(167,31435207625812043975131144),(174,855787295844065427),(178,13909408038711806525488),(182,1148541614467711169),(183,65289410661041860391256116),(189,8302030245798761365556),(190,8154397711225463095432),(191,108202698242201285109932055),(193,623988277804270929959699251340),(195,66498447197157976588894352),(201,16979525732),(202,389300641935232441916208542080267184160785),(203,9445602253386978418845),(205,9408839379524156366998),(206,869298644079460514),(207,42207532655818064223487422192606650504),(212,6653432572926158456982218486628401),(222,15089819494550180372486),(223,127008023060627),(224,1153061707239268559),(225,15638241481),(226,8117540287063126409373),(228,163),(232,1315079681447600132),(233,1315106069726666756),(240,1040450275608019079),(242,96768164659336),(243,1026915284316102788),(244,1026919682631049348),(247,70126110063690805383864486),(249,32038674285319895036256262),(250,792729753027379335),(253,140754200363233),(254,126455515504774),(258,14496882823),(259,4685959440113609506864),(264,9798992004),(268,32038895664264827462058000),(270,309517654655852341341196681236),(272,14093884498192559104071),(273,4612231011162609123348),(275,574473094121388434720839237764),(276,1121520015763841193),(277,127558852591655),(278,102266259734690),(281,13577290084189959856173),(283,1116979577060253719),(286,1148536666665394383),(289,9445602230294750748773),(290,1121527164670107745),(295,837766848812695697),(296,1067474069576982676),(297,15237573608719084118071),(300,1657381842846081063),(303,1013428677844263047),(304,1117018059967373385),(305,1720444885033271343),(306,126455716831366),(307,12101528030949210136644),(308,86321730297989),(309,30528955996470739517055005),(311,309516445619338751469943169053),(313,9445872500154771898583),(315,4612140935322375200841),(319,139101711269940),(321,62642404865039341095808133504650723345),(323,15089724909611687182352),(326,206716307038281),(331,118760746164357),(333,109959283540021),(335,262470492295739760873408970758),(337,1139520662592331830),(341,139646433435701),(344,77380439969836598321340616),(346,4464580493530641211421),(349,30225949719762040749342724),(350,12102005421855090458692),(356,999912927401312391),(358,2576175541247500710422227242614812),(359,14021056788617746817097),(360,1148545463832207567),(361,136904298627124),(363,886453928013460644046087569431),(366,208915598417979),(370,1042370297902406326266942881811),(375,1711436586065240109),(378,2435051291319650533380),(380,126451958202421),(381,8560320685028161142917),(382,851279847053607069),(383,1139514621721690274),(390,37782658398028115705462816),(391,106114952658996),(392,139100368961693),(393,116553870221365),(394,37782916828106975261376585),(396,14905541226988472623148),(399,37783433354946641343717405),(402,1720444882952609823),(406,477898356109135971996419629198),(407,66498890031621129465135165),(411,1004369244337217568),(413,7859123705255805616180),(414,1585336894332985417),(415,4612235510914549940284),(417,13245334270802523889729),(418,9445881489759894044816),(420,115465402853050857177227358),(421,864778549764063296),(427,4464580493530171449373),(430,38387453493361538668937248),(431,262473514794756239832910438421),(432,7221384601927126756510013545693188),(433,14315123807345938309124),(434,1153058408905818320),(435,6653437518339196800118881595760708),(436,1035937873579024438),(439,1720444884026351671),(442,7932910687049342812212),(444,7261909808262209505806627541467208),(445,11953940561512800755716),(446,6653432566578965862614287772098630),(453,126035128849273411139608596),(454,66498890031626076663390340),(455,77077323035183656671281204),(460,29961965646353279914391515904291907012083186728964),(465,77077323008161509151244340),(466,572025880273813605),(467,1187977),(468,5111781306086673683852392511299729),(469,5152348603593309367409524061315270),(476,3579091735399239286804),(477,1035941177416278150),(478,572013784035156041),(480,115154243088435036375621705),(483,38388006895683748143300637),(484,810723254305456144),(485,9408911453614627152062),(489,9445602263832808669343),(490,193520556285969),(491,8597218685024631701641),(492,118761551102085),(494,9408956492908697215096),(495,126035128867289459990233148),(496,37782990601560925539958844),(497,1022627332334852472087108960310),(504,15053020595190753755202),(506,923326993851793540),(507,4464580493531110694941),(508,3579060208551573512223),(509,1013430327178879111),(511,136352864993385),(512,1540298698364862486),(513,77378373736312819101745311),(514,9150548947440507879476),(518,1139547059529613432),(525,117111478468741),(528,9298190447976543060101),(530,1657384043480211527),(531,138555176222820),(532,13208337187768711651407),(534,1144041864204501158),(535,1860056470931497033),(536,123709488152735),(537,7933005284632488460420),(538,124825649582289029129879566),(543,1117009815576559736),(544,9445872497405053116589),(546,995412629462950021),(547,87421107708039),(548,1148531717184938134),(554,1585320400316342304),(562,140200686117036),(563,9408875427564709208218),(566,886442145340542829720847048774),(569,69823768085966836477624372),(571,38388007003775638369280070),(572,123159329702032),(573,9150598491986426708088),(578,8191210155471250104462),(581,1153061707842969759),(583,16980295800),(588,125359158239381),(589,69218936178211705030828084),(598,869289845570257029),(606,8191327264457543041159),(608,4686036000207494635551),(609,15638257893),(610,118761685508232),(628,1153061707776114783),(629,1891581668591591450),(630,1044962121640239311),(631,9445881505701604614294),(632,139654688407678),(636,15385052987366054633508),(637,623991905946991521477170634885),(638,8560302674480090103977),(641,972858888204566544),(644,4686036000207293308959),(645,3800421139086362353732),(646,1540282755714834454),(647,109959283810357),(650,1013426477813669993),(651,1135030266232471708),(654,92919404068999),(665,1540300897656692758),(666,3579091735399373602836),(668,107599010100151416810807369),(672,140754200223945),(673,16710795318),(676,9445854488501685108808),(679,1585320401255981129),(681,15975623494759893843988),(682,77380661308229888955900061),(693,6678284371163511169097),(702,8486502191785355886792),(709,1013431976714641553),(714,9371648620261259255829),(716,1026943868463816800),(720,14020088501502648746021),(723,13134550211474074664996),(724,1153058408905646249),(733,80273342496833),(735,30528956037004786034933833),(736,968372886065676340),(738,4538385488073689047113),(756,9187491913603928817718),(762,140754200338633),(769,118761551274134),(770,139102583947318),(772,1657383493724545097),(773,623991905946860888497117528197),(775,9298226493818341236872),(779,32946955232168386186657838),(783,3800466180030908219465),(786,7896071221203576725568),(787,99515802632276),(795,33249297399070480161701920),(796,13503584176538181550126),(800,139654017630382),(801,131407076245678),(806,1585320400517718047),(819,31435871731117794429165575),(820,4612068857384620294164),(832,4612140935321771122758),(836,1535796199658266653),(848,140204444549345),(859,13577299091390624178253),(866,7969898768932892041280),(868,1157565308677881920),(881,1751936540138848260),(882,8191210140077953040531),(883,77078208514915346291171490),(884,4612240021110173220910),(885,138551351017525),(886,1823994134176776196),(887,6862963503626974257287),(889,1751958533056086060),(890,229256563998821),(891,136904231616608),(892,4612235510914549817373),(893,9445854454961949900872),(894,3547445),(895,139654687866980),(897,109959283810358),(898,486445940870750225),(899,126941195826498353548787724),(900,126035017979635242799349786),(901,118759403692165),(903,4686036001307274821697),(904,3252503),(906,4612140935320965709856),(907,12618036868861838041110),(908,3547421),(911,3547423),(912,3350817),(914,3252517),(917,3252519),(918,14352044320389790793794),(919,14499618272979467206722),(920,1783483730447679532),(921,1819512527466643500),(922,108202919607636519910301769),(923,14794766178158820032578),(924,14942340130748496445506),(925,75263934274198028650840191),(928,9187518998432538239112),(929,869299194304995473),(930,940872212810493491212571754525),(932,1148554809076883646),(933,21103725755664602793293956060455157782),(934,14093884498192089227295),(935,37783433305411991298629661),(936,110511455912069),(937,3800484190580992712726),(939,1878069771070382116),(940,1720444884831682607),(941,4058770141607484588068),(942,207266465685605),(943,38388006895679900322340881),(944,3547457),(945,14352026303792258015238),(947,3252549),(949,3252551),(950,3991983132392807325053002493891056829720805420),(951,990898033041580186),(952,3318087),(953,38387490274247046858850308),(956,9445602264932655841437),(957,3481929),(958,3514697),(960,139654017458353),(961,114852565035854140124340297),(962,14610298737421724516418),(963,1612358492500041798),(964,1603340847884836932),(965,8486475169636828758163),(966,963869836059918422),(968,4612231011162609188924),(969,136901277941812),(971,13577366643733887983633),(973,118211795378312),(975,208915733127276),(977,574473094970082794893888102536),(978,110510986133639),(979,1026900988382969956),(980,900800198816596040),(981,954843394345042004),(982,864771401797632064),(983,12618036865013211799574),(984,1134987379439861884),(989,5152256973057601479186210794143804),(990,1143994578694602878),(992,963850593599782998),(993,80273342496822),(994,1153027620096917669),(996,15385071003414905397316),(997,3449189),(998,3481957),(1000,37782732347132897147518996),(1001,3383655),(1003,3449191),(1004,3481959),(1006,1008886589873487968),(1010,9150296695278269636637),(1011,24764162152),(1012,14496743557),(1014,1860053722890649650),(1015,810728206269186100),(1016,657604719426961424),(1017,38387859348748909282582550),(1018,37782953658532082641051652),(1021,1144041864204763334),(1022,1117012568181407864),(1026,1878069771070382148),(1027,140201625510047),(1029,4612235505416387600413),(1030,8523301091694270054569),(1035,812157581885542330200725463092),(1042,711654512695975969),(1043,1008899235062554720),(1044,9445777906967457898660),(1045,136904298799297),(1054,815232904804114533),(1060,9408956494009484279928),(1061,12885893173),(1066,9445881505702947012766),(1073,16710926390),(1077,99516339634312),(1078,1878056575655624777),(1082,114861087508177387602190381),(1091,9408843898519966613556),(1095,614066016483078868890773020701),(1096,963850594338021462),(1097,193520556818511),(1100,139102583685172),(1101,963863238788849750),(1102,139654687866964),(1103,932341889620869256),(1105,544992736160948244),(1107,1144032512986611838),(1109,954862087519248519),(1111,13134550210374361784388),(1113,986407080079646870),(1114,70126184012818126881456264),(1115,9150296699128104280149),(1117,9187523509178185056352),(1122,118761685688467),(1124,123709353525384),(1125,136901278072884),(1127,9187289244474744053812),(1128,9445881489758484709533),(1129,206716307021897),(1130,1035926878865449012),(1132,23690420325),(1135,4686022487209387999264),(1136,140202833617055),(1137,15237582619218283315238),(1138,125352446558273),(1145,9371972920119111884869),(1153,77077322904563873509294228),(1158,9445872506202152755387),(1159,139642339319839),(1172,1026919679208005684),(1180,208915598254109),(1184,633894820469946951785922740252),(1185,125352446599222),(1187,125357748330601),(1189,1026930674324283446),(1191,8412670170691841892436),(1192,1013430876934635615),(1193,1135032458745421929),(1194,136902687924374),(1196,1148524020670759074),(1198,9298185943824139755625),(1200,1116972980930379896),(1202,14020088513050138026021),(1203,123708548391062),(1204,15101255839),(1211,869299742987010207),(1220,9445602257235269116061),(1228,869298643609600157),(1235,9150557925499751923832),(1240,66527366406229),(1241,118758598549637),(1250,9445602257235940229279),(1252,1585336894333050960),(1254,1139516821281816738),(1258,1724939137671037008),(1259,12618036868861838114889),(1260,12618036870511105556559),(1261,126451958226998),(1262,13208440781555660283974),(1263,1720444885033271358),(1264,14093884498192558907423),(1265,1540282755446382614),(1266,118757927223431),(1268,563005484463366180),(1269,77380661294708645384437919),(1270,1720444882952806462),(1271,126459139006569),(1272,9445602264933125603473),(1273,3416421),(1275,3579091736498884837398),(1277,3383639),(1278,14093884498192760234015),(1279,3416445),(1280,3121505),(1282,4612235516962065334304),(1284,131401304367238),(1285,1720444884832018494),(1286,37782916828108075846770761),(1287,186922815889428),(1288,140202229817503),(1289,3383679),(1290,3137917),(1291,4686035992508765560861),(1292,76774759444279741933322366),(1293,113260906135695),(1294,12617964806318856790047),(1295,3121521),(1296,4612235518062315241552),(1297,37782658398028115705331729),(1298,12147720312),(1299,1157562001754161216),(1300,869296994543485073),(1302,136903760969800),(1303,119305065365576),(1304,136903761068104),(1305,119305065463880),(1306,977380080823631924),(1307,3137913),(1308,33551491928950896100589612),(1309,1157562001888608320),(1310,1603350193733673028),(1311,4686035998005518393373),(1313,3137889),(1315,9408852909568586088641),(1316,1122437),(1317,29319919496390568237596692),(1319,8486529200182671515712),(1320,118757927297159),(1321,119303454769224),(1322,855787295844049043),(1323,1148557007630377119),(1324,1157494381789249600),(1325,140200484135007),(1326,1153058408301666473),(1327,1040455223679312073),(1328,14496727173),(1329,1153058409174204585),(1330,3416405),(1331,309517654655852341340257296413),(1332,208915598884965),(1333,228704928792608),(1334,1860043277530161225),(1335,3579091736498885148704),(1336,1044962121573015718),(1337,3514721),(1339,1720444885033402462),(1340,3449173),(1341,15385147566807795408932),(1342,38387896264764402701156432),(1343,115465033918161135642271766),(1344,1153061705292841119),(1345,999920074226901139),(1347,1148557006153785506),(1348,9445602259984048185489),(1349,8560158537849054044293),(1350,9150598490336890331256),(1351,81919253839900),(1352,869296994543542434),(1353,140754200109225),(1354,7822288786995836600404),(1355,8117540287063462060180),(1356,1148554809278275753),(1357,1715924790650994720),(1358,900801844728102964),(1359,631418941461512557183219908808),(1360,136901278269492),(1361,16711122996),(1362,1116974629257904180),(1363,139104864895060),(1364,16979525716),(1366,3579091736499086163988),(1367,262470492037476332793191841836),(1368,77075699505508196780597405),(1369,136902620020788),(1370,1540298698834763798),(1371,945888953394594153323787960340),(1372,86321730314376),(1374,8560262140434176327816),(1376,119310501478486),(1377,119305065381960),(1380,572025879065829456),(1381,87421308928054),(1382,3579051200253008281620),(1383,3514709),(1384,37782953658532082238308398),(1385,3449209),(1387,13577299093589848760393),(1390,37782916805580179890470932),(1391,1040442026653720711),(1392,4464580493530171154449),(1393,981897979001675909),(1394,8560158544446727987336),(1395,37726427260665894096484820371928320017662910988354),(1396,136902083379264),(1397,118759403790472),(1398,83021986971678),(1399,954846142989500446),(1401,13208364209916567248966),(1402,3121529),(1403,7969952819276588228756),(1404,64685205987628932890542096),(1405,963875879145365557),(1406,124825649627337670324174870),(1407,118760745910417),(1409,3579078225700204052500),(1410,9445602263833613918356),(1411,9482747966750613733440),(1412,118757793005701),(1413,139650795937950),(1414,3449175),(1415,13208337187768913027151),(1416,38387896242240905932324934),(1417,3449161),(1418,3726679198787328065568),(1420,229256563998780),(1421,314473646274736963223181254703),(1422,37782769240641936294420533),(1423,14056905430107817664580),(1424,4612235510913610252320),(1425,11990861078954968186946),(1426,940942028867007175288410308644),(1427,12618144956902162473030),(1428,959365684797448244),(1429,6235476934005506089033),(1431,1139531116677685405),(1432,117655865049153),(1433,210562987049040),(1434,4686035998007330529311),(1436,1531279404348022804),(1437,2576170584952838601561957374214188),(1438,3514711),(1439,9445746394417000456393),(1440,1531270608053510173),(1443,1720444884832018526),(1444,2150128559605231334346751075393563),(1445,8412616123095850721344),(1446,702608274738290709),(1447,125352715067446),(1448,1540282755446382662),(1449,4612235510914549776416),(1450,38388006954236043609112624),(1451,1013429776953188487),(1452,1603340847884836900),(1454,1040449724777824310),(1455,7379508363184359145493),(1456,1531279404348096585),(1458,117653516066869),(1459,14021056788617746677780),(1460,8486204891529061244949),(1462,1026930674592751688),(1463,8412616116498780954676),(1464,1026930671908069430),(1465,8818336396986193051784),(1467,103367253227169749989515346),(1468,3547447),(1469,71939646596761015184359593),(1472,115459537063183033564086382),(1473,105565196853300),(1474,31435650338658765123092488),(1475,1144031963700273247),(1476,900818889641631796),(1478,4612235516961259929620),(1479,1035953266741813313),(1481,3121509),(1483,37783433323421443348201508),(1484,563016480854794300),(1485,1878069769795043388),(1486,3481969),(1488,1135000024628928636),(1489,12101519022650443767878),(1490,12618009843415648755743),(1491,3579051196404717584404),(1493,1026906485068472348),(1494,109960827248721),(1496,106115624206397),(1499,1148548761561579679),(1500,1013430327178879174),(1501,113260906021007),(1502,123708548391060),(1503,3800421139085892173844),(1504,118758598410373),(1505,7822131125819473125460),(1506,118761684983831),(1507,1540282755446136851),(1508,7121289985950399873183),(1509,194072191795260),(1510,716158662482231443),(1511,1148548761762881695),(1512,136902687924372),(1513,554659404659050865896937603208),(1514,1035926878462746676),(1516,810735354235617332),(1517,136899801677854),(1518,9933226007),(1519,126457259958377),(1520,29319661241973535297241117),(1523,109957673001014),(1524,109955995148341),(1525,7707625167042290613441295746039828),(1526,116556353404981),(1527,423386199433068564),(1528,138550545711225),(1529,16980017239),(1531,4686035991410395021332),(1532,257522661627167870579594543126),(1533,38387195193901912921784342),(1535,42540407589477549259031706479166587036),(1536,139654017376430),(1539,9445881489759290073250),(1540,117658348609669),(1541,4686036001307274641446),(1542,118208171507848),(1543,14093884498192089145375),(1544,1315106069726666765),(1546,1144019866924539957),(1547,136904768757953),(1548,118760745967749),(1549,8523368653936024666281),(1550,56826647007791321735487001621160362056),(1551,815247201072857245),(1553,1134994527406293116),(1555,12101532540045925842952),(1556,572025880273813564),(1557,4464580491881843671062),(1558,881516073602648979636755275844),(1559,25703686248),(1560,1116980128896811128),(1561,855787295844065437),(1562,4686035992510107934751),(1563,4686036011203080994878),(1564,103366240837765),(1565,103366240018453),(1566,1035944471051493460),(1567,186926976639058),(1569,12101532526851450347528),(1570,1148544913472086175),(1571,38388007003775639040221215),(1572,4686035992508430213151),(1577,1720444884831576111),(1578,7859123705256610938932),(1579,1585320400047841297),(1582,140202632265839),(1583,126037453485805520191922244),(1584,13208332683068834390054),(1585,851250156950986856),(1587,111527465611576749402406934),(1588,9445881489758954471581),(1589,4685936921015491215398),(1591,1134992872366907446),(1592,959377232891134100),(1593,138546787131445),(1594,8412616123098266935360),(1596,9298185943824139460677),(1597,14093884498192089202719),(1598,125355601207437),(1600,1720444883154198590),(1601,15053020599039849799746),(1603,8264857500384752599136),(1604,968373436358566035),(1605,9150454357554480742416),(1606,4686035998008270110752),(1607,1585336894333083680),(1608,869299739899117598),(1610,77078171589914098054824056),(1611,1026918033095172228),(1613,118758598484101),(1614,1026926276277772352),(1615,14093884489946423025695),(1616,1148536666665377993),(1617,9150589481488032718968),(1620,13577299093589848334373),(1621,1148557008100139198),(1622,6494033123002691993736),(1623,9482747976646218530880),(1624,193520556679200),(1625,25233924197),(1626,981897982156111924),(1627,114855037223830736656498795),(1628,1711437685778587708),(1629,1153045214430691535),(1630,25502392427),(1631,208915598377019),(1632,208915598368797),(1633,139654017433777),(1634,1040453574210543817),(1635,208915598286893),(1637,59243416400319521383055493),(1638,13208337187768912715823),(1639,869298644079050780),(1640,13134568226422474448964),(1641,210015244607582),(1642,13208337187768711438383),(1643,309516445619338751470278713373),(1644,1720444885033345086),(1645,1004420922859765790),(1648,1040449725718405270),(1650,1720444884026376251),(1651,8191210140077483270291),(1652,1135026966690889852),(1656,9335169515514481582200),(1661,70126220906306276918108296),(1662,940937193163791767716250689618),(1663,9372080983420290474079),(1664,122408425186410819356295234),(1665,119688342092277903713206338),(1666,8228216240753963761694),(1667,13577366645385034596400),(1671,69521204589664901790875782),(1672,15385147564608570695748),(1674,77379074744117759553290256),(1675,32644834489263165574348832),(1676,208915598770267),(1677,972895730905194655),(1678,574473094970082794893887996036),(1679,2576128490155799620174094440783916),(1682,116556353404993),(1685,1153061707776245966),(1686,65289669010057028514799751),(1687,116561118437460),(1691,14295523380),(1692,1878069770868924493),(1693,12986944721041146249247),(1694,1148538315999994054),(1695,881501563393400308432514744324),(1696,122060287959111),(1697,23690420328),(1698,544992736026804256),(1699,1148554810150944999),(1700,123709488226505),(1701,1076488417469587590),(1702,990895282651873413),(1703,193520556818505),(1706,4686036004056255488080),(1707,1139547610023534761),(1708,544988887534608416),(1709,107598382910852910686052425),(1710,125355600846953),(1711,1711436585125814325),(1712,210564866326588),(1713,572025878461530172),(1714,12617996332616766644255),(1715,4612122919273859874848),(1716,1148557009173881022),(1717,25233924169),(1719,118757793079429),(1721,1148554809076883615),(1722,13577290084191100600337),(1723,544992736026689568),(1724,124826276897696021939372087),(1725,15101141142),(1726,14496727175),(1727,37782510954693659118010390),(1729,15638257865),(1730,119311306784854),(1731,4612172460518827065376),(1732,77077212210572687370748038),(1733,14295203894),(1734,208915598884941),(1735,14496628757),(1736,9445881505701805940886),(1739,127008492937417),(1740,3579060208549291597846),(1741,3579060208550902226973),(1743,1148545463832142025),(1744,1031427680908943508),(1748,1121524411662123108),(1750,13208620918393929523301),(1751,92918800089233),(1753,792726454291046533),(1755,1585320401457127455),(1756,136903760986196),(1757,1711436586065240093),(1759,1711437685778194461),(1760,117111478624404),(1761,122060287959175),(1762,1026923530653311108),(1763,12986944728737324982289),(1764,118758598426759),(1765,1044962121572753543),(1767,33249445004552116728627268),(1768,74961665921338909268279441),(1770,22079807592),(1771,1044931881915957383),(1772,118210990096519),(1774,1044962120633229447),(1775,15385134050509878386741),(1776,118209647952019),(1778,1116979029250982008),(1779,9408875427564709208214),(1780,1035953266741813302),(1781,74961665921338910543364244),(1782,136347495440437),(1785,186926976655445),(1786,1121506819946389668),(1787,107598235323386772274618404),(1789,968384432145875092),(1791,1585320401456832529),(1792,103366241058949),(1793,125351036985397),(1794,9298059812248247607377),(1795,14093884498193632993367),(1796,9298055312498387615868),(1798,13577299091390355546160),(1802,262470492037476332790507159556),(1803,1062975419631083653),(1804,7969804180694857056308),(1805,76170296390356139020173436),(1809,123615801299341883471872004),(1810,119687567288493311217205314),(1813,118758598410385),(1814,120960574890117),(1816,139646433435713),(1817,138546787590209),(1818,118757323317383),(1819,118210990252182),(1820,1144001726661034110),(1821,14496718984),(1825,32038674276312695781498884),(1826,9408852893623049855138),(1827,123151745294389),(1830,13134644787616005259300),(1831,1612398076529270885),(1832,123709353427077),(1833,123709353959557),(1839,208915733127269),(1841,1711437685778645052),(1842,314474552969101674194794111049),(1843,14093884496543895789647),(1844,12618144960200965808201),(1845,1711436585125765173),(1846,1720444885033345118),(1847,4612231010613927256137),(1851,9408852893622244491421),(1853,1008892638194090080),(1854,123153423269941),(1855,105561236881461),(1856,6420241645857945133211),(1858,1153061707239252167),(1860,1585320400987365407),(1862,118757793120403),(1864,79171347423286),(1868,8560325171035266678918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89639c87590e65 0x12242468cbd06bd 0xaa63038cb6847f 0x8421afcb7714ed) (w 0x2b443cf44ff801a 0x2ce29880b28a77 0x60c0c48249007d 0x24ba0c1c411081e)) (q (w 0x156649d892d0296 0x1f722b1c1091781 0x29c22b2c1250256 0x9d432045678bd6) (w 0x4bc1da81a70896 0x8862158220825f 0x13344c6814b1339 0xf446a5427589ae))) (q (q (w 0x2ee46e186bf0d1e 0xd94208823d19d2 0x132c2a686cf0b1a 0x112e04e899c87a3) (w 0x19c44c685d3138e 0x15a41eb81428ad3 0xb922b4c5f10d16 0x1ccc38e86ed0902)) (q (w 0x1f2c38340ab8156 0x73404882ed1ab6 0xb2c42080ab0c32 0xb0449e8a91052a) (w 0x7c40f68db304f6 0x12d428f874b03d6 0x326c1dd80e910ce 0xcac00d82b1028a)))) (q (q (q (w 0x248c39d862b0532 0x4ac4e9888b1742 0x271c1e88969024a 0x263455188c712c6) (w 0x1a1c34585d30ce2 0x26fc2c985fb12f6 0x45433789b70be2 0x271c2e9844b0ad2)) (q (w 0x1baa048c671131a 0x23a40488aa3182e 0x2ae63c83ce8123 0x24f2158c7d31b59) (w 0x52c4e742e59c66 0x3a45ee43cf8122 0x254c33e8bf087a3 0x16fa225c9cf00aa))) (q (q (w 0x55c233456988b6 0xe8408f8bf882af 0x23a44e3809c88cf 0x109e2f184268b07) (w 0x12222c3ca9312f6 0x4544aa897b0786 0x29944fd8b5113c6 0x14a42bc87b50f66)) (q (w 0x26ac23e834114b2 0x23a42258683079e 0x112c47485870dd6 0x38ec70d43c38b06) (w 0x38ec01d8e088b0f 0xfac1f68bd112aa 0x21044bd808309c6 0xf0c226846108b6))))) (q (q (q (q (w 0xf3c4d585830ba6 0x21021e1c44b11d2 0x6c40d7893d052a 0x308c02e888b042a) (w 0x1760448c190b0e 0xe449e8a8b1081 0x219c08981b7036a 0x2f444aa8e3b00ba)) (q (w 0x17604485fb09c6 0x112c4e384270139 0x23a402e897b11d2 0x121c1e789ab0896) (w 0x112a02ec3c30542 0x4fa02ec05d1546 0x1054674427584ea 0x33c0d380d50ab6))) (q (q (w 0x4943d840b7816e 0x19f44ae43c38256 0x26741e18e36879f 0x42433f898d00ba) (w 0x26742688089028a 0x109e33f898d00ba 0x26744628ba10289 0x112e33f898d00ba)) (q (w 0x210444581291b5d 0x116c6bb81b5035a 0x1744ce82e5199e 0x2634213897b079e) (w 0x19f405545838cfe 0xf3c03180831c0a 0x19fc4c6842712f6 0x13342c189aa8157)))) (q (q (q (w 0x1744ce82b30896 0x2aa225c67f131a 0x109c1e7813b1baa 0x263402e899d0786) (w 0x2ae22581d90cfe 0xf0c05582751355 0x1744ce844b03b2 0x2ae512867f131a)) (q (w 0x9d64bd845b1aed 0xa540588335016d 0x6d40d688411116 0x219c3d882e504ea) (w 0xf3c26689ab020a 0xf0c0a184d3139e 0x2ac07d8ba10212 0x19fc4c6805d133a))) (q (q (w 0x120414f40b7884e 0x124c19e827588fe 0x20045328a73187e 0x2dc4e986850ff2) (w 0x134c4d589cf079e 0x1ec40208143099a 0x42407d83c31742 0x109c4bd80ab01d2)) (q (w 0x263402e899d138e 0x9d424640ab8cfe 0x4ac6ec40b78926 0x2ae05588e884eb) (w 0x29943fc85150d09 0x1422172c3bf016e 0x19f44c9849912a2 0x19e44ce899f089a)))))) (q (q (q (q (q (w 0x2bb402f891507ca 0x11344c88a530286 0x4243e0896d00e6 0x29a41bd43c381f6) (w 0x109e0838144879f 0x15d4614816b0599 0x20045398ad309d6 0x14bc449416b8a52)) (q (w 0x29cc35186a70dd2 0xb363fc880113fe 0x1184225c1af0af5 0x15c452d865a8933) (w 0x1ffc5ce880114e6 0x134413a816e89d7 0x23d40d6884d0792 0x14565ea868482df))) (q (q (w 0x1a7c33086931839 0x197422d845908a6 0x1fe44ff89071202 0x1ffc5ce87f713f6) (w 0x161e51c87348b07 0xe3e47d838f11dd 0x842037c3b100dd 0x50c60c8e3b00be)) (q (w 0x102468c8aae80bf 0xe261c4849c8813 0x104c1c3808107d9 0x7f410a45bf9c2e) (w 0xe0c0f482410436 0xfac1f688b5075e 0x177e2fd80890e82 0x24222f6c3750971)))) (q (q (q (w 0xe4438785ed0ac2 0x1a0c18788ef1542 0xdd425d83ad11fe 0x177e33785de86eb) (w 0x3354174852f155d 0x288c68b82dd1a32 0x1f8c3f089ff0fa6 0x23fc2c985d51aea)) (q (w 0x18544788901075a 0xb4c47d81b91542 0xc3c477831b050a 0x22455e42dd8d06) (w 0x17ec1ba886f05ba 0x1134203866f11fa 0xb762ef846b105a 0x27cc5ac81cb1d31))) (q (q (w 0x23fc2ea8d750fc6 0xb7400380810e82 0x177c235882d050a 0xc3c47782d311f6) (w 0x23f430a85fb0d06 0x1a9a142caa10cde 0x1f8c408865d068e 0x72c5ac87570f9a)) (q (w 0x175430a844d116a 0xc3c4778aa111fe 0xf474c42dd8d06 0x17ec1d682dd07da) (w 0x204003866f11fa 0xba62d78e9885bb 0xeac31d8d3d0019 0xf417488ff048a))))) (q (q (q (q (w 0x20416e83e9070a 0x17ec16988fb000e 0x242216ec2850cde 0x2a8428f88870a12) (w 0xd1e09284b885d3 0xba425a83af0b76 0xa1416e837510de 0xc3c477866f11fa)) (q (w 0x3502142c8ed0d06 0xb7613b86810a3e 0x19c447b866f11fa 0xb4c47d828511ea) (w 0x107c0c042859542 0xa1446642e9830a 0x19bc5b788f6850b 0xe40f4430f8ce2))) (q (q (w 0x33410a82130482 0x3365e885fb0f46 0x23ec2cb85d511fe 0xa1447c80db05a6) (w 0x906465890111ee 0xdd60318671119a 0x23d414288cf11f1 0x9021bac79306ea)) (q (w 0x23d446680890ce2 0x116c2f1814e8483 0x19c418788f708fa 0x9041df837511fa) (w 0xb4c47d828511f2 0x198458c414f8cde 0x233c47b42418f6a 0x53c26984db11f2)))) (q (q (q (w 0x53e0a784e311ea 0x15e2142c63d04f1 0x28dc28a42d3889e 0x23540a789051c0e) (w 0x15c4205869e861f 0x31c420d833a86eb 0x102e55c87ee870b 0x11ae249814d184d)) (q (w 0x346434f8661047d 0x85c4d98bd8847f 0x21bc51a80890286 0xefc4668a1313fa) (w 0x9fc48388ed090e 0x18542c1450991f6 0x19ec13d88fd1252 0x16bc29487f70a12))) (q (q (w 0x9fc483830f0be6 0x23e447d814f120a 0x1a12187c8cd0266 0x53c482830f1652) (w 0x1e7c32789c8861f 0x23dc02a88090f66 0x23ec13f8907061e 0x14a46bc814f120a)) (q (w 0x23dc34888ed08fa 0x9fc48388fb061e 0x5be0d7816e861f 0x21bc195853111be) (w 0x23b404484d1098a 0x23ec34883bf119a 0xc3c47c827f120e 0x397c24d88fc861f))))))) (q (q (q (q (q (q (w 0x241a13fc27f120e 0xb6c1e9449b8cea 0x1aac34d8c290dba 0x4a42358b6f0936) (w 0x116c2b8853110de 0x299447b88cd112a 0x2004539877d0ff2 0xc3c47a81330d0a)) (q (w 0x241447682c511de 0xc3c5c488fb029e 0x398a235c14f120a 0xdd45688d1f0466) (w 0x27fc2178a73173a 0x1ffc0b583230652 0x30dc3fc87f71002 0x24045c4845b1ad6))) (q (q (w 0x1a4429488f511e2 0x53c48288ed058a 0x11ac47c8899120e 0x224a0b5c8fb061e) (w 0x23ec29388fb0f66 0xe7c01282ba8467 0x11f45a8848d0912 0x23f46b5867b11ee)) (q (w 0x1edc46c8a6515a6 0x2f1c1f785710f6a 0x53c482823313f6 0x23ec229852711da) (w 0x32e0a780ca8467 0x4ec15dc0fd18a9 0x15c425083cd00c6 0x23d45c4845b080a)))) (q (q (q (w 0x1df40a78905093e 0x23da187c11514e6 0xca61c2813b1be6 0x23ec08a830f0112) (w 0x233406588ef001e 0xc3e3fc8a651002 0x32c477800f0651 0x1082194c8cd0112)) (q (w 0x11f4246892901d2 0x226446688f7080a 0xdd60a78905093e 0x2f641ba810b1b81) (w 0x4f2194c8cd0652 0x8cc47889010506 0x241c6b585e7080a 0x241422d849f1132))) (q (q (w 0xafa09ec8fb029e 0x1ba4275825904b6 0xb6c35186a70cc6 0xcd409e882d0752) (w 0x2e742b8852b10de 0xc3c5bc89ff14e6 0x200c3fc88010ffe 0x225422d8d6b0bce)) (q (w 0x5ac48488ed11e2 0x241424f8899120e 0x23bc11988fb029e 0x4ea09ec8cd0196) (w 0x96e5ec87ef19ce 0x2eec2df8135034d 0x108417d8a8b0c1e 0x367c12d81dd1c2e))))) (q (q (q (q (w 0x29943fc86851252 0x14ac43783350652 0x22640b589090a3e 0x23ec0a78905093e) (w 0x22406588ef001e 0x233409e88f50be6 0x1a9c16d83a88507 0x1a14230864f105a)) (q (w 0x1ed43fc88130ae2 0x22541948a65159e 0x241424f8899120e 0x32c47788fb029e) (w 0xbee09e88f5119a 0x15c422c864f047d 0x27ec53289ff0f66 0x19ec47b8d650f3a))) (q (q (w 0x241c47689290bc2 0x53c482849f1132 0x21bc09e823311f6 0x23f2119c28305f6) (w 0x19ec3fc86610dea 0x8cc20286851856 0xa0c17d886f023a 0x127c44c890711da)) (q (w 0x4c2119c14f120a 0x2994194823f9c76 0x10143fc84d9070a 0x2241198bd50a2a) (w 0x23bc007813d11ea 0x53c482849f0196 0x5bc47d40cb919a 0x21ba09ec0cb11f2)))) (q (q (q (w 0x15d409ec13d1422 0x5ac484880114e6 0x23e447d84d1077e 0x1454482416f8196) (w 0xe1c4944233829e 0xeb40df83e90fde 0x174c477800f0466 0x13440b78685058a)) (q (w 0x23e446688ed0112 0x5be0a789050196 0x5bc0a78b891209 0x5bc6a788f48467) (w 0x8cc342880114e6 0x5be0a7890511f6 0x147c33a8817097d 0x23e409988f702de))) (q (q (w 0x8ce47d845b0196 0x1fba141c391097d 0x38ec0a280d70066 0x20b41e484d1052a) (w 0x113422d846111ea 0x3c06588f911f6 0x365c5ea42fb919a 0x23e40a789051712)) (q (w 0xc3e0b7851f0196 0xc3c6bb82fb1705 0xbee0a7890511f6 0x23e41df84d10279) (w 0xbec0b589090196 0x1fbc0818182827b 0x31c21e8a8308e2 0x26c03680d7019e)))))) (q (q (q (q (q (w 0x4f40a786e109de 0x4a40cd824f0106 0x5bc28f80cb11f2 0x6c443781b7109a) (w 0x6e4416816b1212 0x225417d88fb11de 0x4a4119406d919a 0x20043be813d11ea)) (q (w 0x53c482830f0d0a 0x23e40d8886f00da 0x23ec17d88ef0196 0x4a419a844880db) (w 0x25c2e0840a8137 0x20b44268295113e 0x26c4378499035a 0x2004539816b1212))) (q (q (w 0x23ec17d830f0d0a 0x53c48280cb11f2 0x26e466806d001e 0x95c1998bb10599) (w 0x213414a8bd30182 0x21bc24c81ad105a 0x1a144008a7311e2 0x53c48288fb061e)) (q (w 0x2a1c483800f027a 0x5ac48482fb00da 0x26e04d8895119a 0xb6c0da83a91059) (w 0x3a40818223109a 0x4a419a813b04b6 0x147c0a789050136 0x32c47c813311ee)))) (q (q (q (w 0x3c187816f11f6 0xbec0368a87120e 0x2254466816b1212 0xf342e0828280db) (w 0x23d4036806300fa 0x1a14400877d027a 0x23e428f88cd061e 0x15bc0a789050196)) (q (w 0x1b647d816f05f6 0x133447b814b11f1 0x1b40a7890509ae 0x394c19d8dc08137) (w 0x23bc036804f001e 0x53c48288ed058a 0x13c00782ba818f 0x241447682c511de))) (q (q (w 0x386402740cb829e 0x311c437413d8136 0x31c5c480cb027a 0x22640a5890711ee) (w 0x23b40a7890511f2 0x2f042e040c780da 0x4f604d804f027e 0x8845578d1f0eb1)) (q (w 0x123416783cd08fe 0x29944ff8a130efa 0x200422f82e305e6 0x20b411187f90fee) (w 0x18c041884d0d0a 0x50c07c88f51712 0x24042e087ef1af6 0x13c007809b11e2))))) (q (q (q (q (w 0x241c348813311ee 0xb14477806d014e 0x3a40a7890511da 0x892007c0c7027a) (w 0x29944ff8a13059e 0xb8c179853f0a6e 0x30a461b87f90fee 0x240447a8b891ad6)) (q (w 0x1a440a7890511e2 0x1ac20b5c8ed0656 0x1fdc4ff8a1304fe 0xeb460d416f8ff2) (w 0x5ac0b7851508e6 0x4f4081884d0d22 0x29c483813311ee 0x1f4262886f0656))) (q (q (w 0x26c036804f001e 0x241416288ef018e 0x1272007c8ed029e 0x32c0bd8591081e) (w 0x23e465a814b11ee 0xe3c1d185470aa2 0x23bc00789090da6 0x53c48282c50136)) (q (w 0x3e036856d11da 0x862036c3fd1a55 0x26e32a865b046a 0xb2202dc44300b5) (w 0x33c20a84710872 0x1ae058806b01aa 0x17ac0398b5707d5 0x25b452984e70762)))) (q (q (q (w 0x18ac1728ad1132a 0x25244cb86310c66 0x2c62b6804112fe 0x31e41c845f0785) (w 0x50c2c5805702f9 0xb94448896d14a6 0x147c029844d018e 0x264c05886af0cb6)) (q (w 0x10407489970eba 0x1aac07d81090f82 0x284c13d856d0d22 0x1e7c3ff8b9d0fee) (w 0x25fc34287f913fe 0x1fe44ff8cc1021a 0x14e082885b0d0a 0x1a8c05882db1701))) (q (q (w 0x1d744ff89930f3e 0x3302058c6910ff2 0x1a143fc80b113fe 0x4243e080e900a6) (w 0x41442d810d01f6 0x178433e899280a7 0x2c461780528163 0x14c33c80aa80a7)) (q (w 0x2c65c38c8c80a7 0x3a063c547148d 0x19f400740cb833a 0x4f6182800e8267) (w 0x53e1fd825f0025 0x1a6414e83230e11 0x27cc4fd836082d7 0x5ee13e8aae82df)))))))) (q (q (q (q (q (q (q (w 0x32520bec3311331 0x27745a341838aba 0x4743308d98833b 0x216429589130e9e) (w 0x1984590421990f6 0x1ed453282f11682 0x19c406642218af6 0x1ce03989e4844b)) (q (w 0x1cc119c1230421 0x96e339800e849f 0x97e4ce805d1319 0x7f213fc55700d9) (w 0x155c25c41fd84da 0xa762808a9684db 0x231415dc2750421 0x35f410842c9852e))) (q (q (w 0x37ac28e8232859b 0xb9615981d905c7 0x37ea164c4d10591 0x13ea179c0fb024a) (w 0x52c4c742fb8bf2 0x52c42c4305933e 0x135414e430f90b6 0xc8e1788222853b)) (q (w 0xd22194c53113bd 0x29cc3fb8a130a62 0x1fe44ff879f1002 0x39ac55743318d0a) (w 0x77e0ef8e008677 0xd266cc81ad1acd 0x9dc29a847d1325 0x774027436188b6)))) (q (q (q (w 0xdd604889aa83bb 0x24ac4978b2b1265 0x178c18a4385926e 0x147c6b943158c2a) (w 0xc542718910871f 0x150c269891508fa 0xe7e491866f1232 0xe7a1d1c47d0629)) (q (w 0x2d743fd439f8cda 0x381c48a84ed05ba 0x18a472f88091426 0x249448b82451226) (w 0x248c36886db0ce2 0x24642f8866d0292 0x3321d4c39f0cde 0x121c33980cd8112))) (q (q (w 0xec648b839f0cde 0x19b41e1c2dd1245 0x24442f1809d122a 0x19bc48c891d0762) (w 0xec62a18917073e 0x20bc35681b31445 0x9ec226846f0cb2 0xec4278df507da)) (q (w 0x2ef402f84ab0072 0x21c44b381151596 0x27ec5098b9d0e9a 0x32e423e88091022) (w 0xe441d682e7122a 0x244c1d5800f124a 0x19c433980891532 0x17c433689230c2a))))) (q (q (q (q (w 0x242c1cf866f1232 0x2b7201dc3b10752 0x1e5c4178e2b01d2 0x20443e58b9d0b46) (w 0xb9c5b88cb9101e 0x3c4898615124a 0x19cc33880910d9e 0x178c2f8868f0cda)) (q (w 0xec33789191222 0xe7c1d4890b0762 0x1a4c2908a048077 0x24946b98870873f) (w 0xea628f85290a56 0x13a1d8c9d51c0d 0xeb41d5403b8076 0x1ae41e4c5ef099e))) (q (q (w 0xeb412284b50d1e 0x274a1f7c5ef099e 0xfba1fdc97d05ba 0x12c3b944058ce2) (w 0x14a45938e0713c6 0xf1e0da83c68097 0x18544f989ff1649 0x19bc18a89b88817)) (q (w 0x25f403d805d08fa 0x10e64cf84e3082b 0x3054221c6db0291 0x892235c03b0893) (w 0x26b4238c0890cde 0x267c007841508d6 0x60220ac6730872 0x105447540ef81de)))) (q (q (q (w 0x10e62658448882b 0x1126475803b082a 0x26b420a83fb0dfd 0x19b4224841509a6) (w 0x110e265844287f7 0xfba1fdc3fb04b5 0xfee20a83fb090e 0x3c1fd84391359)) (q (w 0x23ac20a803b0ce6 0x14321fdc89d0cde 0xb0400744158a42 0x112632f86a28873) (w 0x5be3f1816f0fc1 0xe2600684450711 0x28bc30a85e315ad 0xc5442f44459306))) (q (q (w 0x11ce17886a688d7 0x18543f1885913fe 0x11164c1844511a2 0x18541b0838f1101) (w 0x2b3c40986a716da 0x3cc1788b411b36 0x3c337849f0076 0x215a1b0c47d0ce6)) (q (w 0x2a4c468836108d6 0x11f4368866f0392 0x19c40e48683088a 0x524339800f0cde) (w 0x17c412286290da2 0xe3e339843886c3 0x1a4c19f44458076 0x1224012804a88d7)))))) (q (q (q (q (q (w 0x27ec5098a79178e 0xcea025c809101e 0x18a4122433b85de 0x185422d85e30762) (w 0x25ac04482248763 0x19bc4c183b1145a 0x26044bf836107f6 0x19b44c685f1182e)) (q (w 0x8963398445125a 0x25ac22d85e31441 0x101431486910c2a 0x19bc1228b071306) (w 0x260411284d30d1e 0x24b43368c17131a 0x89633884450be2 0x14a40a3847d0095))) (q (q (w 0x290c703404b81ba 0x27432786471392 0x1a440258cbd0d3e 0x89401d836107f6) (w 0x25b4339847086c3 0x2c7a1d8c6831586 0xdc430a8e5f0bc6 0x19bc4c98405862a)) (q (w 0x19b412f83fb0762 0xbc41f043b1890e 0x216c314837108b6 0x3c6a389931586) (w 0x19cc337814911a2 0x1a0c1b083b10da2 0x894243866d04be 0x26421b0c5f10392)))) (q (q (q (w 0x269459543b1982e 0xab42ce8adc87c3 0x205440486fd0fda 0x11c607982f10d46) (w 0xa64238805f10b9 0x224339800f0756 0x18541f0896f1466 0x11f424386831176)) (q (w 0x305c348803b044a 0x97c33785f107f6 0xec411284870cda 0xc7a1f0c5f106c2) (w 0xc7e2f186150b8a 0x72460b88d110b9 0x22ec519831f0da2 0x19cc3378149001e))) (q (q (w 0xec423e83e10da2 0x1a0c336825f06c2 0x52611284870be2 0xd860a484451261) (w 0x17c4044805f0755 0x11c442883850cde 0x24cc14c86910c2a 0x1b3c337800f07f6)) (q (w 0x11f40fd84e10ce6 0xec1b08445125e 0x52411284870be2 0x7ec336837483f7) (w 0x19cc57d800e83f7 0x3341c243618076 0x3c337803b0582 0x8940a484870ce6))))) (q (q (q (q (w 0xb0449540cd83f6 0x24ac18a8ae883f7 0x138c0a4847d088a 0x5241b08225019a) (w 0x7402382f4819b 0x2c545c28acd0902 0x19b412f401d84d6 0x3361128487019a)) (q (w 0x300466185c703dd 0xb7436441498ff6 0x52436889331256 0x894243824507de) (w 0x1114337868f0ce6 0x3342f884d309da 0xafc5e289e083df 0x91619587471036))) (q (q (w 0x27cc4ff89651c99 0x172c2f181eb048a 0x1854348892b1696 0x21cc1fd83c90292) (w 0x24cc49889690d9e 0x1a3c3378225090e 0xa6426984ed088a 0xec2f88673001e)) (q (w 0x33433681ef06ea 0x326c2b2813e8077 0x178c533885d1cf6 0xf2430a896f06e2) (w 0xec22186d11176 0x3c6e581ef06ea 0x19cc347866f0cda 0x89424380cd09a6)))) (q (q (q (w 0x4ac108403b8be2 0xee01d804e819b 0x52630a837107bd 0x3a0f7c0cd0971) (w 0xd1c0f742258cfe 0x916616800e83df 0xc0c4628c390599 0x1fa2135caeb020a)) (q (w 0x6b446f42cd8252 0x397a17ac5310656 0x168420543478096 0xd864ff861507be) (w 0x4e00b801309fd 0xe2c72682db1875 0x178c1b889f30292 0x18ec2ae86be8293))) (q (q (w 0xe2e2348012870b 0xd8a1d5c29506b5 0x3a142be43638e5a 0xb0455943c9896a) (w 0xf7e35085fb1222 0x2ffa1f0c54d0791 0x34ac35f83f30876 0x147c5f743ef80da)) (q (w 0xf844b6811d07de 0x23845af891110f2 0x39dc01d866d0ce6 0x24ac338896b0392) (w 0x1a842fd86cf07be 0xf7e2b686831466 0x27fc3378e5f12e1 0x25f43488b471036))))))) (q (q (q (q (q (q (w 0x147c1ef803b12e6 0x24641758cb887f7 0x246a205c9251216 0x202450989251cda) (w 0xfec33782290816 0xec1ef851f0122 0x10ee50a8cb88817 0x102c42744439cda)) (q (w 0x39b41788d608817 0x3c21c893510a2 0x24434882290076 0x2441fd851f0ce6) (w 0xe3c49f44398816 0xfec11483df0872 0x13f21fdc40b0122 0x102e2c0808900be))) (q (q (w 0x24442fd84dd0b52 0x1094204443987f6 0x2c6c53e87891cd6 0x18ac04586150f0e) (w 0x2e7440e87d713e6 0x27fc34882ef103e 0x1bea177ce6d1036 0x13742fd856d0816)) (q (w 0x175417743fb87f6 0x10e4048851f07f6 0x24fc49b803b126a 0xe3c12d83df0452) (w 0x90c37d42ef8872 0x2acc160892b0db6 0x10e4177897312fa 0xf7c2b6803b0122)))) (q (q (q (w 0x15b451842ef8cda 0x1dc4118831887f7 0xde466c8b590cae 0x10a450987cb173a) (w 0x2884404880f1022 0x18ac1a185931cbe 0x24434885d50c2a 0x25d436d86d51256)) (q (w 0x163a118c03b12e6 0x8c425a857d086e 0x175404e803b12da 0xec4b9897505de) (w 0x25ac1fd83df12fa 0x2acc60b81fa8463 0x8c44b889110bee 0x1b6c12142318ce2))) (q (q (w 0x11341b58dce85df 0xe4404484fd07d2 0x164c30a85d50e1e 0x13742fd88630c56) (w 0xc66118838f0122 0xec1a1c2c11235 0x19b418c825b06f3 0x24cc72787a28633)) (q (w 0x2f4471d811305f6 0xbc435188090fa6 0x22401d893510a2 0x289c11486911aae) (w 0x15b426e85fb0d1e 0x19bc3d142fb8542 0x22417d805f17a2 0x96c11884dd0bf6))))) (q (q (q (q (w 0x13c217dc3190ce2 0x175458e42298452 0xbec11443198b26 0xd7a114c23107be) (w 0x33f2118c9fb1426 0x1a4411888090f1e 0x24bc294809d08fa 0xbee49b803b126a)) (q (w 0x2f4471d80390f59 0x17ec04488b504ea 0x24c449682fb0076 0x8a449e866f1266) (w 0x202422c8ae685f7 0x18542ea8a691442 0xd7e34885930c56 0xd7a17dc66d05f5))) (q (q (w 0xcea1afc6911cce 0x1adc32b8425199a 0x1f5c5ce8d190f0e 0x206c40e881f13fe) (w 0x2514339800f06be 0x17541148981130e 0x1854348803b130a 0x26cc02f8d1c8677)) (q (w 0x220451f885f116a 0x17ec33984c5001e 0x297436b89b70112 0x3a45e843df8076) (w 0x26dc1ef8993028e 0x246a1efca5d0dae 0x72c5ac88830982 0xec04484c5116a)))) (q (q (q (w 0x185434f880f0f96 0x26521fdc5fb0d22 0xec1fd899706be 0x1a7c4048a130116) (w 0x2721fdc6910c2a 0x381c4e48cd30c96 0x284c53983fb0a52 0x185434f88091026)) (q (w 0x26cc11343fb8d22 0x22d41958c6b03d6 0x131467f888b1246 0x26fc12f80ab0112) (w 0x17ec01d83df07f6 0x297436b866f0d56 0xdac3c4422785f6 0x206c22689f307da))) (q (q (w 0x1a442ea8e6d14fa 0x7ac60543df8c2a 0x17ec6fa821304f6 0x36b410a43ed8112) (w 0x1d6c3e3827b0fa6 0x2241f681cb16b2 0x268431585d50c2a 0x17ec01d89a3144e)) (q (w 0xcec29483de87db 0x30f44c1898d0112 0x1b5c1f68227130a 0xec33782fb14ba) (w 0x1222113c5fb0452 0x19bc30042fb88fa 0x3a19dc03b0d1e 0x151c03643038606)))))) (q (q (q (q (q (w 0x2ccc73643df8076 0x185430d837c87db 0xd7c50a8e5e86fb 0x2ce31580b286bf) (w 0xfee22985270ae1 0x112a204c129027d 0xe5421a440b88ba 0x10960838af6872b)) (q (w 0xcd42b0812d0dc9 0x186465485a4825b 0x416082800e886b 0x10de22c861b1b0d) (w 0x10e61fe8557153d 0x36fa222c69316a5 0x196a225ce6d142a 0x2fca238c63318a6))) (q (q (w 0x19e4007447f8cf2 0x89224dc2c30903 0x8f40b644a185e2 0x1e6440a8b66847b) (w 0x12d438c8174896b 0x7560ea800e8983 0x3a17bc2f7001d 0x43400743018602)) (q (w 0xace159800e821b 0x3a089c2a10225 0x42400740fb81f6 0x7660ec800e8213) (w 0x3a0edc1db001d 0xa840f441e383c6 0xabe157800e83d3 0x3a265ca25001d)))) (q (q (q (w 0xbf400744e795ca 0xbfe17f800e85fb 0x3a276c9f1001d 0x317c00744ef9912) (w 0x13ee68a800e89e3 0x3a27eca89001d 0x36840074297852e 0x1426582800e89ff)) (q (w 0x3a286cde1001d 0x1dbc00745158c4e 0x150e462800e8a6f 0x3a2b2c70b001d) (w 0xa84455456b8ad6 0x15e6481800e8adf 0x3a2bec83d001d 0x2ac400740f781ee))) (q (q (w 0x3fe07f800e8b03 0x3a2c1ce45001d 0x307c007458b980e 0xc46188800e8b2f) (w 0x2d7a2cec6c5001d 0x21ac00745a18542 0xa8615082a88b53 0x3a087c10f001d)) (q (w 0x2ac00742a98ac6 0x158e700800e8157 0x3a172c2e5001d 0x14c00742c98592) (w 0x16ee3c6800e80a7 0x3a0efc1df001d 0x9ac00742f385e6 0x3e0a4800e84d7))))) (q (q (q (q (w 0x5264c5803b1309 0xd9221cc4cd0871 0x22dc4e843658db6 0x15bc6be45bf9336) (w 0x126e24d86048adf 0x3c4c98c6309fd 0x25b42f38d6b0ff2 0x160c1828053177a)) (q (w 0x22b402789150586 0x14e24d825f12fe 0x24224dc2c31229 0x8a402740918cda) (w 0xe2e231838a8b83 0x1b2231c4c919f5 0x15342c7838b14be 0x171654d8dbe80db))) (q (q (w 0x171e6688b9317d5 0x26d22efc6610df1 0x2ee41c545eb91ca 0x892016c4c9005a) (w 0x246c33889bd0586 0x35240098a5f0bdb 0xf9402882108bdf 0x33841d6802d01c2)) (q (w 0x11a41bf829d0bda 0x12ea016c4c90bde 0xfd2028c3af1a5a 0x14471680fd01be) (w 0xa74264846906fe 0xb14499402d805a 0x13240a7821080a3 0x13ca070ce2d005a)))) (q (q (q (w 0x5c2a284b901ca 0x13240168d4901c2 0x13d46a48012802f 0x390a00bc0170a02) (w 0x29ec4028cc1004e 0x1812013c61513fe 0x1ec02e402d8cee 0x386187886480bb)) (q (w 0x32b20a7c2c30265 0xa7610f883f1916 0xfcc1fe851b1975 0x5b42088a46861f) (w 0x2d9412d43f38a9a 0x17742c98cd687fb 0x282c6728b3a88d3 0xa0422884571426))) (q (q (w 0x81c6e787c704fa 0x17642c983711ab6 0xff44cd42078c56 0xa06247899c84fb) (w 0x264c01d899505de 0xff64cd827d125e 0x39dc1b8826f10b5 0x26542c988ad0452)) (q (w 0x15b41d885d30076 0x25fc46d866d133a 0xff44cf825b0ce2 0x266c4c9827d125e) (w 0x266a137c99b0cde 0xe3c4cd427d8cde 0x1854506438f925e 0xe3c48a43b18bba))))))))) (q (q (q (q (q (q (q (q (w 0xff61d8897e871f 0xd7a228c7cd0b4d 0xff44b644578762 0xec4ca8a930ce2) (w 0xff64cd827d1326 0x267c22b867112fd 0x9f44c983fd0da2 0xec4ca8949132e)) (q (w 0xe3c4cd826f1322 0x15c45218c9e84df 0x9be137828084fb 0x1fa2140c1b50441) (w 0x9bc46d438f9812 0xacc0ea88da84df 0xff613782c308ca 0x43422bc2c304dd))) (q (q (w 0x118457c44f387fa 0x174c02c8d77089a 0xa3c44d84e7041e 0x6b446d826f03aa) (w 0x4142dd80fb10b6 0x13cc029899108ae 0x21f4137846507fa 0xb0c06543fd866a)) (q (w 0x22b419983fd09cf 0x22b427343fd84de 0x59434244e784de 0x118422b81331326) (w 0x9ec14a89911072 0x139c1aa83530da6 0x22b4543899d07fa 0x88a0b2c26f133e)))) (q (q (q (w 0x25fc4c9857d01d2 0xb6c13782250266 0xa241a9826f0586 0x22b4543899d02ca) (w 0x264a0b2c99f07fa 0x9bc0b285e1029e 0x4140a2414f91b6 0x213c178892282cb)) (q (w 0xff620885188447 0x163a0edc1db009d 0x13a22bc8490da6 0xa5402740818102) (w 0x1f4c57984a289cf 0x149c316839d13f6 0x27ec2948a7e89e7 0x19c39945199426))) (q (q (w 0x14c4192451b8dda 0x169e50b805c8a8b 0x3ba2ddc041016d 0x3be28b8037082e) (w 0x2e9a20bc031016d 0xa240274517836e 0x25e438b899a8bdb 0xb0c053848e8bdf)) (q (w 0x17c66338654891f 0x253a247c48f0901 0x76415945f38266 0xb04336893a8bf3) (w 0x12041618481091e 0x18060ec804e8bff 0x11443ca45638ac6 0x114659c83710bb2))))) (q (q (q (q (w 0x127c4bc8ac30979 0x37402e44bd8256 0x75e0eb804e8bb3 0x1a4c351425584aa) (w 0x119452a802a8c1f 0x184673587328057 0x1ee4c7807b133d 0x622311c1b51b0d)) (q (w 0xf5441b40ef81de 0x244c0a589148c4f 0x13345e04631922e 0x19064ea86b08c77) (w 0x24bc355814f1229 0x264c2f0826e8c8b 0x264c13783a50266 0x19144cf46478266))) (q (q (w 0x2672322c3410c8e 0x3852322c6450902 0x4240a2464783e2 0x193e10b804e8c93) (w 0x243248827009d 0x1b1c257813a8c93 0x1f4144820f04e2 0x32c4ac804f03b2)) (q (w 0x1946084800b0602 0x1944329c5f9009d 0x4f432946518212 0x15ac4d046538212) (w 0x42415981e30caf 0x1f414482168cb3 0x268402785d303c6 0xb6c065856b1852)))) (q (q (q (w 0x26b432980ab0cb2 0x294c26989a90ca2 0x89432289810c92 0x18ec02741e38016) (w 0x78e322810903c6 0x17962f281330f4d 0x18ee26685430421 0xaca324c1331341)) (q (w 0x15f432446518606 0x1f7407d84810156 0x192632281e30c76 0x26a2329c1d5009d) (w 0x78c31d864904b6 0x1c402741e38c8a 0x4ac324c1430c77 0x198e0fc804e8cb3))) (q (q (w 0xf92332c4810155 0x2aa20cc4190826 0x25bc24081330cae 0x260412d82751352) (w 0x9d6322822503c6 0x4ac13a84cd0c91 0x22e20f1c64503c6 0x41432840df81be)) (q (w 0x77e18081de84eb 0x194643c833112f9 0xb6409d80e50199 0x25641a98a910412) (w 0xc0c13a85f903aa 0x1b1a066c1c9020a 0x12bc065835116e6 0x1f45e085f912b2)))))) (q (q (q (q (q (w 0x4ac10881df03b2 0x1f60e4858b024a 0x12fc31e863f0775 0x20946a240e58d8e) (w 0xd34072851f0ac2 0xb244a381c90196 0x77e4ac835281cb 0x39415981d50412)) (q (w 0x4ec03880830266 0x7242c580cd00fa 0x15842ab815e80fb 0xed41db864281cb) (w 0xb6407286c7097e 0x7241a98a910512 0x83c03084be81cb 0x119435e834f03aa))) (q (q (w 0xabc1a881f482bf 0x1c40af80e50196 0x42407d82110256 0x3340e4858b00fa) (w 0x37ec084821080fb 0x1f432240cd85e6 0x25f203ec1e3009e 0x2e644dc898f16c2)) (q (w 0x179457040e59852 0x6600c87a90fe2 0x57e4c78c3d1c19 0x15ac4dc83311101) (w 0x82c216415f82be 0x35dc412827503fe 0xbdc1e98289052a 0x15b424086dd1522)))) (q (q (q (w 0x57a0fac1c90d06 0x251c32881f50fce 0xbdc0998bad07a6 0x72413d8a91052a) (w 0x120405586830dba 0xd6a0afc56d044a 0x1fe453280e505b6 0x4cc11289470d0a)) (q (w 0x1a0c2b686dd02be 0x1f416484810156 0x1f60f18645009e 0x25c401d835f12e5) (w 0x3964bc897512fa 0x27440afc4051369 0x22c072825b1316 0x78c03e82c9044a))) (q (q (w 0x7d633281330c8a 0x20fc0da845d1641 0x12ea0ffcc0d00ee 0x230c4bc8ac30866) (w 0x2b32105c9610256 0x2582107c37108ba 0x91213ac1250256 0x25e2122ca790f96)) (q (w 0x8944c583710592 0x1a9c40787cb147a 0xb6c09989b50c2a 0x96c4de813d0156) (w 0xabe13a84b88513 0x13a16cc27103c9 0x18f42e881f783ee 0x96c46180cb0512))))) (q (q (q (q (w 0xfd2179c7e90966 0x1434179827503c2 0x15842ab818302c2 0x230c14482f70606) (w 0xa2431e86c704b6 0x230c18089590196 0x7fc3f241e184b6 0x26d20ffc45b1642)) (q (w 0x198418a82898266 0x96c432810903fe 0x1ecc53686e883ff 0x2c842bd8d870cbe) (w 0x26f46f38889035a 0x95c16d86c70c7a 0x22c0ff827508b6 0xc044ac80cb05b6))) (q (q (w 0x262c18188651186 0x2ac12d81e1098e 0x9dc14441ff827a 0x2b0c4c581ff0a3e) (w 0x4f405581e1098e 0x19140fa825b03c6 0x18543c141e180fa 0xdc4122880f0996)) (q (w 0x13a0ffc9b504c2 0x4cc0ff424589fe 0x2b0c12d82251316 0x5820ffc07d03c2) (w 0x3ec28682b31b8a 0x25e410583af019a 0x284425d89b505ba 0x158c13a826d0266)))) (q (q (q (w 0x262c0ff84cb04d6 0x7d40f0825b044a 0x1f632281e300fa 0x13a066c0f11c45) (w 0x1a9c16d81618e86 0x204c2958889066a 0x1ed41ea883f159e 0x78603e8a0f14ca)) (q (w 0x27440f086150511 0x41429a814710ca 0x78603e847d01d2 0x4f446186dd09d9) (w 0x7d6112898a83c7 0x274416d875f00f9 0x4f44e7830310ca 0x7fc0f1883e83ff))) (q (q (w 0x15b4461830112ee 0x7fe09387a483c7 0x1f424f822505c9 0x260a135c04f0417) (w 0x15f4440426d8afa 0x16645d589431b36 0xa26136847d00aa 0x17e40158ddd0f4d)) (q (w 0x27bc4a38d5d03aa 0x71c4c180550ba6 0x2ac11282b30afa 0xae03e81330902) (w 0xa2402a820b1ab9 0x15e403e802b04da 0x89412d82b3038e 0xae09984810156))))))) (q (q (q (q (q (q (w 0x20fc0ea829503bd 0x4744fb81af11ce 0x2224295847d1242 0x71c2bc89a904d6) (w 0x77e12d807d0566 0x26a4490888f10c9 0x96c0fa420b88fa 0x20ba015c02b03be)) (q (w 0x77e48b88710932 0x9ae4c0852b10f5 0x1f412d820b03e9 0x7d4112828883eb) (w 0x7d6122807d0cca 0x31f420f83ab0149 0x87c29b8181006a 0xacc09987c50a12))) (q (q (w 0xac12d86dc806b 0xd624081f5006a 0x17cc3188c4710f5 0x15b424f814b060a) (w 0x6062df898a814b 0x29603e849f014a 0x325c0f38b0b06a5 0xacc0a2802f0266)) (q (w 0x1384052402f8056 0xac01784d709be 0xbe01a84810156 0x96c052c2250149) (w 0x2ef424080ab0056 0x2a42015c035005e 0x25dc5e4821102ba 0x71c0ea85f90a3a)))) (q (q (q (w 0xae027802b0566 0x2602017c94f188d 0x245c61a8035844a 0x57603e89ad10fe) (w 0x16fa0eacbbd009d 0x311a0f3c49f0296 0x21ec489898f0bce 0x79c0fac96b1316)) (q (w 0x1d740998982843f 0x262c4c78d6b048b 0x4cc13042b392d6 0x270c07b80db05cb) (w 0x89410f82b30296 0x2ac03e86d30db6 0x13c0ea802b027a 0x79c461840281ef))) (q (q (w 0x1f40a582f70602 0x271411281f48567 0x71e18081c70412 0x7d60e488290195) (w 0x29609e80a50155 0x62c4bb8d3715dd 0x7d41068359014a 0x51409f82a9038e)) (q (w 0x4f4055830100fa 0x13c07b825b0566 0xba052c02b03aa 0x2a444e2887b0266) (w 0x22a44c58913131e 0x1f415980a509ae 0x4f405582f70602 0x3dc12d81d50056))))) (q (q (q (q (w 0x179406d402f809e 0x34dc45288c30f56 0x540058011117a 0x13c12d802f0b06) (w 0x62005c07d03aa 0x5445888c30106 0x162c6be81450552 0x2c272802b0606)) (q (w 0x46243807d093e 0x25641ac8a290689 0xac17b83011186 0xffc02a40158022) (w 0x96c03e8011002a 0x82c4f780548023 0x4cc4068a911502 0xbdc180830300fa))) (q (q (w 0x4402781c904b6 0x22a2008c00b0056 0x25641ac40159a6e 0xac00880150602) (w 0xbe548804e8033 0x4400a801905ee 0xfec3a240118056 0x8943dd40198d4e)) (q (w 0x2ac18182db00fa 0xd62052c035027a 0x312443f8977005e 0xb6c03e89ad122e) (w 0x440e482f70602 0xac09e80ab0016 0xcfc0258e90805f 0x3de34885290d46)))) (q (q (q (w 0x1cc429380c913ed 0x1ba430e8a0f004a 0x361c5328b9b0d2a 0x11840da87b51642) (w 0x2494434884307aa 0x11f401780f71396 0xb6c03e808b014a 0x2c09e80ab0606)) (q (w 0x72406582570022 0x366c44640258056 0x358c017c92510d2 0x29623e849f170e) (w 0x26b448b8c4910fd 0x6b405840a5814a 0x89442c898f09f6 0x13b418b80a502ba))) (q (q (w 0x72401280c309fa 0xc0c16d807d093e 0x2c015813d0156 0x78c4d440118022) (w 0x2c633d89b4804b 0xc0c16d80a50069 0xcac355813d0156 0xac03e887f122e)) (q (w 0x4cc14440a58016 0x1b444d480cb844a 0xc0c03e80a5135a 0x2c015813d0156) (w 0x32c03e40a58022 0x2c09e80ab0606 0x4741a440cb8056 0x222449088650a56)))))) (q (q (q (q (q (w 0xb6c03e86d10196 0x4409e80ab0606 0xbd2065c0a50056 0x2164489887b0d22) (w 0x2d1c48d40f7931e 0x1a8c404804b1426 0x3dc23e802f0d22 0xb6c36e803b044a)) (q (w 0x2c09e80ab0606 0x32c5c3802b0022 0xbe03e849f014a 0xe442d88b7b1309) (w 0x14644f184a90c52 0x1a8c2e9880913f6 0x8946f581151852 0xbdc18082db093e))) (q (q (w 0x1a0c29486910016 0x1f4015813d0156 0x39944b5404b809e 0x8ca052cc3d0292) (w 0xbc28e813f0552 0x3de0ec82168197 0x57609181370422 0x5746d78bad067d)) (q (w 0x14745e880cb0d1a 0x14a40258025009e 0xb6c03e86ab0d22 0xd44005813d0156) (w 0x96017802b0022 0x272c4be85dd01b5 0x1b445e88b07195e 0x12e03e83410076)))) (q (q (q (w 0x71e02a89c301b5 0x174c0e3826d1315 0xb8c272815d0842 0xd4409e80ab0196) (w 0x37ac28e802b0022 0x1f424f8225005e 0x44112804b0016 0x32e14b824e8097)) (q (w 0x13a09ec4e3027e 0x13a012c0250096 0x25bc2ee803501b6 0x1f401d89a3027a) (w 0x2c01289a5005e 0x13c41380f6806b 0x262e983510012 0x13c28e8c871bd5))) (q (q (w 0x8944c080550012 0xbc01280351352 0x1f424f800b0022 0x14f422140098056) (w 0x1b4c2c5804e8017 0x1f412d81c68023 0x175412d89b4804b 0x4cc03e89b1004a)) (q (w 0x33544894025809e 0x27fc3e98939004e 0x2a9465987f90fee 0x2ac2ea859304b6) (w 0x2a3c4c384811306 0x240868133004a 0x20ec3da83d4804b 0x375c246829514ca))))) (q (q (q (q (w 0x4cc0fc885f1342 0x11f4004810501d2 0x9e03e804f0296 0x17840138133135d) (w 0x2407d81090422 0x782013c5d3004a 0xa54519883f08c2 0x4340998adf00ea)) (q (w 0x4244b0807d00ba 0x944de800901f6 0xae013804f077e 0x9c01582e512f1) (w 0x9c0e3804e804f 0x4cc03a402780fa 0x2408689850a2a 0xae26f804f004a))) (q (q (w 0x260c14a88d90c4d 0x2a3c027813315be 0x940a489850a2a 0x2408680271302) (w 0x9aa015c0270056 0x2b842b8883714a2 0x179c272898108b6 0x127c6b5880114e6)) (q (w 0x441228304805f 0x11fc0558d6b005e 0x2a3c24f802b153a 0x9403e8149002a) (w 0x2408680270a2a 0xc7c4d7400984b6 0x11f401d80090cde 0x1b44270833a8023)))) (q (q (q (w 0x96468804e802b 0x1b4406f801110c2 0x152402740118076 0x46368803b0022) (w 0x215c5b686890919 0x19bc54988d10b42 0x1b44004803b01be 0xae23e804f004f)) (q (w 0x18243c280c90751 0x12345df8795173a 0x149c290847d0116 0x199c442829e805f) (w 0x1d2418b83351922 0xdb41b9802f01da 0x147c29585210a4e 0x177422d861f0a16))) (q (q (w 0x44355847d0012 0x147c3a4402f8056 0x12343c789fb13ae 0xac008847d01e6) (w 0x234442f40358012 0x1b4401d80df0cde 0x174c5b882bc8097 0x245c60b866f06ca)) (q (w 0x31844404075877e 0xd415c83350cde 0x275c28f8075023a 0x1e544fd87d30ef6) (w 0x3cc2468bbf0f1e 0x441cb847d0012 0x211201ac02f0056 0x12c0274075804a)))))))) (q (q (q (q (q (q (w 0x37c03a811d0ea6 0x1d2419a86d10076 0x12c1b88a3c80eb 0x275c3ce89f3009e) (w 0x4401a80750a3e 0x52008c02b08fa 0x5601d80df0dce 0x245c00a8c69109d)) (q (w 0xefc01780350022 0xec06f86d10056 0x2cf44108e6c8023 0x246c23e853d13ae) (w 0x65c027402b8076 0x24940158871005f 0x4401d80df1222 0x90c42f402b909e))) (q (q (w 0x17a201ac86110d2 0xefc492891b0486 0x4401d83410056 0x1ecc0ef4075922e) (w 0x2b2c04289e313f6 0x3a409f8145022a 0x249460c8529028e 0x15b4008803b006a)) (q (w 0x1d401585f509c6 0x1da41e782fa8057 0x11640de8a6513fe 0x2d1c1f683a11036) (w 0x1a4423e83bd1622 0x1d60a380f50a52 0x249401d808b1236 0x13a03ec0110012)))) (q (q (q (w 0x1f448b40db844e 0x2fda015c02b0db6 0x3cc03ec2f108fa 0x4449280090056) (w 0x177404e804e8057 0x28642ca40f79396 0x38e4746410d81d2 0x335209ecc190f7a)) (q (w 0xbc46dd80190cbe 0x1ed4409813d10d2 0x1e3c5328acf0fa6 0x1d4039810d141e) (w 0x210a086c08b0012 0x3a40d78145010a 0x223408e8bef13ee 0x21623e849f170e))) (q (q (w 0x21408685d50dfd 0x1d407b897d09c6 0xac00880090116 0x4fc60c824e80eb) (w 0x220c0748b6909c6 0x37461a814712e6 0xec00480751382 0x26e203ac02b0022)) (q (w 0x13c4be8a63063e 0x1384004847d1056 0x4403a89ad0db6 0x27cc29c89b8810b) (w 0x2874027879d14c6 0x214434802f111a 0x1b6c2e985c1072e 0x26b44e08c1709c2))))) (q (q (q (q (w 0xac008803b01be 0x30d4440402f80ea 0x216017802b05de 0x2140cb880b0069) (w 0x24008803b01be 0x17dc36d802f0d22 0x25044414011982e 0x446d48c35063e)) (q (w 0x37c0048c170db6 0xbc015847d0076 0x268c2ee809c8023 0x1d400889a50076) (w 0x8a4113896e8023 0x121c1a080111462 0x46027802f00ea 0x1aac11380e512dd))) (q (q (w 0xae11484870d06 0x21a41b5805f07d1 0x198417882a70922 0x2b3c4088a690d4e) (w 0x72c5ac87cf0f9a 0x32bc4dc88b50c2a 0x17ec54980890da2 0x134c004803b0682)) (q (w 0x1a0c008826f0cde 0x147c3a78d04805f 0x23441e4866110ae 0x25bc4be86d1004e) (w 0x19bc114802b005e 0x240458341009e 0x9bc269803b01be 0x38ea013c6830022)))) (q (q (q (w 0x1712015c12507ae 0xa0442f402f8a62 0x1bfa01ac66f1076 0x1a0c13784d305ba) (w 0x1b44025833a80eb 0xd40b380750097 0x134c00482dd08b6 0xefc341801104de)) (q (w 0x38d41084035804e 0x134c01d878b0fd2 0x1d46b788a680eb 0x134c16e804b10d2) (w 0xefc341801104de 0x2f6a025c035004e 0xb7422d8221035a 0xefc03a812909a6))) (q (q (w 0x9bc01a804b004e 0xd600486830022 0x12b406b843d0181 0x12e03b821b0526) (w 0x1d636d86d11359 0x326c10888a71b91 0x26e4234802b10d2 0x1a3c01d80091382)) (q (w 0xd403a833b0cde 0x1a0c008826f09a6 0x268203bc027077e 0x23444d1885d08d2) (w 0x2419d807707c2 0xefc269803b01be 0xd403a866f004e 0xd6341801104de)))))) (q (w 0x1c60a180711a1d 0x1d601384050069 0x134c01d812900e1 0xec092878a80e3) (w 0x4ac6e4407789a6 0x10b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,59489890207579535826670932936966463504),(4,1581108),(5,38388006922709196480151583),(6,119860593524869),(7,15385147562958229413940),(8,1121502418476654677),(9,14631420108),(10,9408960997607568056497),(11,123709488275657),(12,7708187196957802591970401326579741),(14,1159776240518442114299983595387091657406259216),(18,1153061705292726429),(19,1121502418476638280),(20,126034243265919892595023877),(21,1049465171511795859),(22,16980295734),(23,314474552489378214395135647773),(24,14647097636781151133702),(26,1121502418544074837),(27,116561655931021),(29,2040039),(37,58337054081503826298323077),(38,32039153918684608174850087),(39,168),(40,1026926276277731383),(41,8301998720050741059670),(42,66527433515093),(45,126457260597391),(46,8322211925),(47,972888033786568840),(51,1720444882952609847),(53,67707225388769673665978503),(54,9445881507353825304777),(55,70126220906302428157190279),(56,1121514518138396831),(57,118760745984135),(58,1121502418476769365),(59,136903627702419),(61,1144053407936053374),(62,38388006850642804067246100),(64,13490004101),(66,118761685590151),(67,13490069641),(69,67),(71,1878069770868924489),(72,16711950460),(73,47189743978921096183509524786616369169),(74,15089778950056423038980),(77,7464199112992829002551229451452432),(81,8117490733721517793428),(82,38219605244866709221265711800066433108),(83,139103322169537),(85,16912449588),(86,1148557008301646014),(88,136353737015396),(89,38387195238936808475852831),(91,102762605759835960454053894),(94,8523359642336978264207),(95,118761551216787),(99,9408852908469007352001),(100,14647106643980540108804),(101,972888031102165044),(102,15089819494548569759750),(105,11806208975238779371537),(109,75263602219324139096309824),(111,1884323),(112,9150598488138068492316),(119,5111721881338268821715183434104972),(125,10000425012),(127,716158662482223156),(128,8117526762517597233299),(130,10537312308),(132,10000310324),(135,59243416400315122732539956),(137,7822122130718134927413),(140,4686036011203483730014),(150,9408807857625299656851),(151,5152301558848911588035202345189511),(153,1876020),(163,4686035998007800537108),(164,116556286443604),(165,123703179010133),(166,10066501641),(167,963876431585787959),(171,77077507502626042832740509),(175,74961813103430500593868873),(176,106115624304785),(178,118757793005620),(181,15385156547615750807578),(182,1148541614467711169),(183,913631789253496119636640579588),(189,2150158270771006118245676664365100),(190,7121303503895436451997),(191,108202698242201285109932055),(192,9372062999814012649592),(193,9408956492909435781240),(195,66498447197157976588894352),(201,16979525732),(202,389300641935232441916208542080267184160785),(205,9408839379524156366998),(206,115465624213968196417077318),(207,42207532655818064223487422192606650504),(212,6653432572926158456982218486628401),(222,15089819494550180372486),(223,127008023060627),(224,1153061707239268559),(225,15638241481),(226,8117540287063126409373),(228,163),(232,1315079681447600132),(233,1315106069726666756),(235,15369347237),(237,15369281588),(238,15369281669),(239,1585390224741105718),(242,96768164659336),(243,9372063005857702142037),(244,1026915284114505781),(247,122060287959172),(249,32038674285319895036256262),(251,15503581351),(253,900825483422654517),(254,126456656355462),(255,110511590113415),(258,14496882823),(259,21103685195797155757734567359212429374),(263,30528955996465788962897937),(264,9798992004),(268,524934334982823168692584087605),(270,309517654655852341341196681236),(271,628948501659778992909654663255),(272,37782510914157413711216669),(273,1134992872098414645),(274,1744948),(275,616559429380703370570405314624),(277,127558852591655),(278,102266259734690),(280,1022576860456655824562393112658),(281,87421308944516),(283,1116979577060253719),(286,9408852906269715587265),(287,7969957297034336731270),(288,194072191590460),(289,9445602230294750748773),(296,1067474069576982676),(297,15237573608719084118071),(298,8707894630471481794700),(300,1657381842846081063),(301,2039860),(303,138552828133500),(304,1117018059967373385),(305,1720444885033271343),(306,126455716831366),(307,12101528030949210136644),(308,86321730297989),(311,14362280022),(313,9445872500154771898583),(314,1117010915222388856),(315,4612140935322375200841),(318,38387453493361538668879903),(319,1153061707776221399),(320,37782510914157413711192081),(321,122060220317767),(322,77077544251975361669415054),(323,15089724909611687182352),(326,206716307038281),(331,118760745771060),(333,109959283540021),(334,614076596539625614927100575760),(335,262470492295739760873408970758),(336,14020390255875379257397),(337,1139520662592331830),(341,139646433435701),(343,9150584978438899138680),(344,15237762766501980201061),(346,4464580493530641211421),(349,118210990063748),(356,14430052404),(358,118761685508229),(359,14021056788617746817097),(360,1148545463832207567),(361,12986944728737727979552),(363,886453928013460644046087569431),(364,1076457079710187656),(366,65289926922147155810099273),(372,923341288241315988),(380,126451958202421),(382,851275997957562420),(383,1139514621251829812),(390,37782658398028115705462816),(391,77380550627778094438146204),(392,139099228053556),(393,116553870221365),(394,563005484463439945),(396,4612149944718908203061),(399,37782658488111104241606685),(401,37783396443444093468778516),(402,1720444882952609823),(404,14093884498192760291359),(406,477898356109135971996419629198),(407,66498890031621129465135165),(411,1004369244337217568),(413,1153058408301658280),(414,1585336894332985417),(415,4612235510914549940284),(417,126450682830901),(419,38388006913699798202359863),(421,864778549764063296),(427,4464580493530171449373),(430,38387453493361538668937248),(432,1878069771070382140),(433,2150183033198864486649485104529412),(435,6653437518339196800118881595760708),(436,1035937873579024438),(439,1720444884026351671),(442,138555176222816),(444,136896043294773),(445,11953940561512800755716),(446,6653432572926158547058609550336070),(450,1153061707843297487),(452,65894427121817113412665477),(453,123709689569481),(454,66498890031626076663390340),(455,118761618391173),(458,1022571721710216170903888797710),(460,29961965646353279914391515904291907012083186728964),(463,4612172460519565484064),(465,563005484597682249),(466,572025880273813605),(467,1187977),(472,563006585048834121),(476,3579091735399239286804),(478,572013784035156041),(480,115154243088435036375621705),(481,623987069726645717114083156022),(483,38388006895683748143276049),(484,77380661330763833635692744),(485,9408911453614627152062),(488,9126993941),(490,193520556285969),(492,118761551102085),(494,9408956492908697215096),(495,1153061709051338971),(496,77380661330765482903134408),(497,1022627332334852472087108960310),(502,4686036001307006582864),(503,5192928284125676323898215729103004),(504,15053020595190753755202),(505,9408852906269715570881),(507,4464580493531110694941),(508,3579060208551573512223),(509,193520556761167),(510,9298167940976811319452),(512,1540298698364862486),(514,572025878931480649),(516,118761685508244),(517,1585320400047562769),(518,1139547059529613432),(522,1540284404982276118),(523,8052958443916097734495101457440774),(524,8744729581171271843976),(525,117111478468741),(530,972894631259349149),(531,118761551274120),(532,13208337187768711651407),(535,1860056470931497033),(536,123709488152735),(537,7933005284632488460420),(538,111234309981779505667915821),(539,563003284903133216),(540,9408875429215923265736),(541,1724948484660699196),(543,1117009815576559736),(544,9445872497405053116589),(546,4612122919274396745760),(547,87421107708039),(548,208915598696508),(549,4686036001306804920349),(552,3800484189480675475476),(554,1585320400316342304),(555,631424381738367772259096469624),(561,70126220946838673564442760),(562,140200686117036),(563,257522661627167870578587910151),(564,37782732347146642385182749),(565,4612122919274396909628),(566,886442145340542829720847048774),(568,115465993148859566279753775),(569,1711436585125715997),(571,38388007003775638369280070),(572,123159329702032),(573,9150598491986426708088),(576,2072628),(578,8191210155471250104462),(581,1153061707842969759),(583,139103321989175),(588,193520556302353),(589,117655865049141),(592,117106377465885),(602,1945623764205535252),(606,9150584977883774517320),(608,37782068079683264107937804),(609,15638257893),(610,118761685508232),(627,12953460881),(628,1153061707776114783),(629,113950667193897501902635056),(631,968361341596360756),(632,126037453139026698543071284),(633,15237479035876695269455),(636,15385052987366054633508),(641,972858888204566544),(645,3800421139086362353732),(647,109959283810357),(651,29319587400947448666103828),(653,519972560299795228375286837202176205438980),(665,1540300897656692758),(666,3579091735399373602836),(669,940872817863753158678865723438),(672,140754200223945),(673,118761685409844),(674,1720444883153936415),(679,1585320401255981129),(681,15975623494759893843988),(682,77380661308229888955900061),(684,9150598488138068787264),(689,12617556020),(690,118756987674676),(691,1040457422434017446),(692,3726679203735935795273),(693,4612231009513341788212),(695,972894078214660149),(704,77075441242078467832651828),(707,487301631484059936213763192646213011193900),(715,783716505988866100),(716,1026943868463816800),(718,7969898768931414868020),(723,4685864854623413854237),(724,86321730224180),(733,102763675765571676409503764),(736,16711950408),(739,2535568626940816239302623504072724),(748,4685909891720541708343),(751,4612122919273859915805),(757,136354743484481),(758,12953460911),(759,846825948168123464490605592598),(760,272379453477299941392855384086),(767,16980385847),(768,11074052148),(769,118761551274134),(770,139102583947318),(772,1657383493724545097),(773,623991905946860888497117528197),(775,208915598630972),(776,1000370404307623117354906796076),(779,32946955232168386186657838),(783,3800466180030908219465),(785,37782916796570231319535633),(786,7896071221203576725568),(792,963886876610789430),(795,33249297399070480161701920),(796,13503584176538181550126),(797,1122439),(800,38387896273773801046147134),(803,17614360255192095367082411884791611396),(804,14496743559),(806,1585320400517718047),(807,127555161325704),(809,11611185204),(812,14497276039),(817,15503515783),(818,1015860),(820,4612068857384620294164),(868,1157565308677881920),(881,1751936540138848260),(883,77078208514915346291171490),(886,1823994134176776196),(887,6862963503626974257287),(889,1751958533056086060),(891,136904231616608),(894,3547445),(897,109959283810358),(898,486445940870750225),(904,3252503),(906,4612140935320965709856),(908,3547421),(911,3547423),(912,3350817),(914,3252517),(917,3252519),(919,14499618272979467206722),(921,1819512527466643500),(923,14794766178158820032578),(924,14942340130748496445506),(936,110511455912069),(937,3800484190580992712726),(940,1720444884831682607),(944,3547457),(945,14352026303792258015238),(947,3252549),(949,3252551),(950,3991983132392807325053002493891056829720805420),(956,9445602264932655841437),(957,3481929),(958,3514697),(960,139654017458353),(961,114852565035854140124340297),(962,14610298737421724516418),(968,4612231011162609188924),(971,13577366643733887983633),(973,118211795378312),(977,574473094970082794893888102536),(983,12618036865013211799574),(993,80273342496822),(996,15385071003414905397316),(997,3449189),(998,3481957),(1000,37782732347132897147518996),(1001,3383655),(1003,3449191),(1004,3481959),(1011,24764162152),(1012,14496743557),(1017,38387859348748909282582550),(1018,37782953658532082641051652),(1021,1144041864204763334),(1022,1117012568181407864),(1027,140201625510047),(1029,4612235505416387600413),(1042,711654512695975969),(1045,136904298799297),(1060,9408956494009484279928),(1061,12885893173),(1066,9445881505702947012766),(1073,16710926390),(1078,1878056575655624777),(1082,114861087508177387602190381),(1103,932341889620869256),(1105,544992736160948244),(1111,13134550210374361784388),(1113,986407080079646870),(1124,123709353525384),(1128,9445881489758484709533),(1129,206716307021897),(1135,4686022487209387999264),(1136,140202833617055),(1137,15237582619218283315238),(1145,9371972920119111884869),(1158,9445872506202152755387),(1159,139642339319839),(1180,208915598254109),(1185,125352446599222),(1187,125357748330601),(1189,1026930674324283446),(1196,1148524020670759074),(1200,1116972980930379896),(1204,15101255839),(1211,869299742987010207),(1220,9445602257235269116061),(1228,869298643609600157),(1235,9150557925499751923832),(1240,66527366406229),(1252,1585336894333050960),(1254,1139516821281816738),(1260,12618036870511105556559),(1261,126451958226998),(1263,1720444885033271358),(1264,14093884498192558907423),(1265,1540282755446382614),(1268,563005484463366180),(1269,77380661294708645384437919),(1270,1720444882952806462),(1271,126459139006569),(1273,3416421),(1275,3579091736498884837398),(1277,3383639),(1279,3416445),(1280,3121505),(1284,131401304367238),(1287,186922815889428),(1289,3383679),(1293,113260906135695),(1294,12617964806318856790047),(1295,3121521),(1297,37782658398028115705331729),(1303,119305065365576),(1305,119305065463880),(1308,33551491928950896100589612),(1309,1157562001888608320),(1310,1603350193733673028),(1311,4686035998005518393373),(1315,9408852909568586088641),(1316,1122437),(1317,29319919496390568237596692),(1319,8486529200182671515712),(1320,118757927297159),(1323,1148557007630377119),(1324,1157494381789249600),(1327,1040455223679312073),(1328,14496727173),(1330,3416405),(1332,208915598884965),(1333,228704928792608),(1335,3579091736498885148704),(1337,3514721),(1340,3449173),(1342,38387896264764402701156432),(1344,1153061705292841119),(1345,999920074226901139),(1350,9150598490336890331256),(1353,140754200109225),(1354,7822288786995836600404),(1362,1116974629257904180),(1363,139104864895060),(1364,16979525716),(1366,3579091736499086163988),(1367,262470492037476332793191841836),(1370,1540298698834763798),(1371,945888953394594153323787960340),(1374,8560262140434176327816),(1376,119310501478486),(1380,572025879065829456),(1381,87421308928054),(1382,3579051200253008281620),(1383,3514709),(1384,37782953658532082238308398),(1385,3449209),(1390,37782916805580179890470932),(1393,981897979001675909),(1396,136902083379264),(1402,3121529),(1406,124825649627337670324174870),(1407,118760745910417),(1409,3579078225700204052500),(1411,9482747966750613733440),(1412,118757793005701),(1414,3449175),(1415,13208337187768913027151),(1417,3449161),(1422,37782769240641936294420533),(1423,14056905430107817664580),(1424,4612235510913610252320),(1425,11990861078954968186946),(1431,1139531116677685405),(1432,117655865049153),(1434,4686035998007330529311),(1436,1531279404348022804),(1439,9445746394417000456393),(1440,1531270608053510173),(1444,2150128559605231334346751075393563),(1445,8412616123095850721344),(1446,702608274738290709),(1447,125352715067446),(1450,38388006954236043609112624),(1452,1603340847884836900),(1456,1531279404348096585),(1459,14021056788617746677780),(1464,1026930671908069430),(1468,3547447),(1474,31435650338658765123092488),(1478,4612235516961259929620),(1479,1035953266741813313),(1483,37783433323421443348201508),(1484,563016480854794300),(1485,1878069769795043388),(1486,3481969),(1488,1135000024628928636),(1489,12101519022650443767878),(1490,12618009843415648755743),(1494,109960827248721),(1499,1148548761561579679),(1503,3800421139085892173844),(1505,7822131125819473125460),(1509,194072191795260),(1510,716158662482231443),(1511,1148548761762881695),(1513,554659404659050865896937603208),(1519,126457259958377),(1520,29319661241973535297241117),(1523,109957673001014),(1524,109955995148341),(1526,116556353404981),(1527,423386199433068564),(1533,38387195193901912921784342),(1540,117658348609669),(1542,118208171507848),(1543,14093884498192089145375),(1544,1315106069726666765),(1548,118760745967749),(1550,56826647007791321735487001621160362056),(1555,12101532540045925842952),(1556,572025880273813564),(1560,1116980128896811128),(1561,855787295844065437),(1567,186926976639058),(1569,12101532526851450347528),(1570,1148544913472086175),(1579,1585320400047841297),(1582,140202632265839),(1584,13208332683068834390054),(1588,9445881489758954471581),(1591,1134992872366907446),(1593,138546787131445),(1594,8412616123098266935360),(1597,14093884498192089202719),(1600,1720444883154198590),(1601,15053020599039849799746),(1607,1585336894333083680),(1608,869299739899117598),(1613,118758598484101),(1614,1026926276277772352),(1615,14093884489946423025695),(1616,1148536666665377993),(1617,9150589481488032718968),(1621,1148557008100139198),(1624,193520556679200),(1625,25233924197),(1628,1711437685778587708),(1631,208915598377019),(1632,208915598368797),(1634,1040453574210543817),(1635,208915598286893),(1637,59243416400319521383055493),(1638,13208337187768912715823),(1642,13208337187768711438383),(1644,1720444885033345086),(1645,1004420922859765790),(1656,9335169515514481582200),(1664,122408425186410819356295234),(1665,119688342092277903713206338),(1667,13577366645385034596400),(1672,15385147564608570695748),(1677,972895730905194655),(1678,574473094970082794893887996036),(1682,116556353404993),(1685,1153061707776245966),(1687,116561118437460),(1692,1878069770868924493),(1693,12986944721041146249247),(1694,1148538315999994054),(1695,881501563393400308432514744324),(1697,23690420328),(1698,544992736026804256),(1702,990895282651873413),(1703,193520556818505),(1706,4686036004056255488080),(1708,544988887534608416),(1711,1711436585125814325),(1716,1148557009173881022),(1717,25233924169),(1723,544992736026689568),(1727,37782510954693659118010390),(1729,15638257865),(1730,119311306784854),(1731,4612172460518827065376),(1732,77077212210572687370748038),(1733,14295203894),(1734,208915598884941),(1735,14496628757),(1736,9445881505701805940886),(1753,792726454291046533),(1755,1585320401457127455),(1756,136903760986196),(1757,1711436586065240093),(1759,1711437685778194461),(1763,12986944728737324982289),(1768,74961665921338909268279441),(1775,15385134050509878386741),(1778,1116979029250982008),(1779,9408875427564709208214),(1780,1035953266741813302),(1782,136347495440437),(1787,107598235323386772274618404),(1791,1585320401456832529),(1793,125351036985397),(1795,14093884498193632993367),(1798,13577299091390355546160),(1810,119687567288493311217205314),(1814,120960574890117),(1816,139646433435713),(1821,14496718984),(1827,123151745294389),(1832,123709353427077),(1839,208915733127269),(1841,1711437685778645052),(1844,12618144960200965808201),(1846,1720444885033345118),(1847,4612231010613927256137),(1854,123153423269941),(1855,105561236881461),(1856,6420241645857945133211),(1860,1585320400987365407)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27633780711101 0x1a0c008826f009e 0x3060138075077e 0x14c459a83ed1235) (w 0x9c01d845b0182 0x19bc4d740c1806a 0x326c10840dd8076 0x19bc042885f01cb)) (q (w 0x206c4ff8dbf009e 0x24431832b19b2 0xefc03b803509a6 0x9bc03a80dd004e) (w 0x84201ac6830022 0x1b6c32c887f059a 0x30401a809d0676 0x9c1df807700ea))) (q (q (w 0x1a0c008826f09a6 0xefc038804e8023 0x174137866d1116 0x25ea013c6830022) (w 0x134c243803581b6 0x9c341805d04de 0x9e008866d0682 0x13c433808501c9)) (q (w 0x1dc49180b3035a 0x26fc26983bf08b6 0x19b41ba80270076 0x44341805d04de) (w 0x134c2438341006a 0x1a0c02e826f0cda 0x7f46d940278022 0x2e841088359028a)))) (q (q (q (w 0x37c19d80850dce 0xd0451d868f0056 0x134c336802713a6 0x1a0c008805d04de) (w 0x9c51d85410076 0x4402e826f0682 0x19c44c640118d06 0x97a013c66d0022)) (q (w 0x120c323402b8ce2 0x1f5c2558c61161e 0x1c6c38e8029161a 0x38ec0418837032a) (w 0x844117840701b2 0x2a54009851f023a 0xfbc43d838f062e 0xd6442c856f061e))) (q (q (w 0x5446883df1502 0x260412184e1131e 0x1a6c01d80df0116 0xe5c24f85d5130e) (w 0x9c0278a9312d6 0x19bc4c180091226 0x5600886830292 0x1c5414a81b5106d)) (q (w 0x216410c82f11502 0x541de898f11a2 0x2a4c4b5803b01be 0x260c0048027009e) (w 0x4434181490cde 0x6b45e58576802b 0xf2442c851f05e2 0x36e401d80df11a2))))) (q (q (q (q (w 0x54137807110f6 0x13c549896b08b6 0x260c00480270c2a 0xd600886830cde) (w 0x263c348853114f9 0x25ac2ea845b006a 0x54137807110f6 0x9c30a804f1526)) (q (w 0x1a0c0a4866f1306 0xf844c740358022 0x36e401a89810486 0xec549801504de) (w 0x19bc4c18027009e 0x5634180110292 0x9bc53e80711785 0xec4b580a508b6))) (q (q (w 0x260c30a804f0baa 0x260434181490cde 0x5458386910db6 0x9e01383410022) (w 0x9c1df84e3044d 0xd040278015160e 0x19ec48c40118022 0x9e2fd804e802b)) (q (w 0x50a008c6710021 0x1e6c3e180358256 0x1d6161800880e3 0x842041c213009d) (w 0xd6268879b006a 0x8f2042c1bf0421 0x179c4de409d899a 0x6c442240a58bba)))) (q (q (q (w 0x52c41b40b3836e 0x346a060c839107e 0x183415040db89a2 0x37e088838881bb) (w 0x3312072c4d5167d 0x132403640f78aba 0x43626683f280db 0x1552088c80b00b9)) (q (w 0xd1c02e413d8da6 0x1e003804a82bb 0x119a025c0090b39 0x2564361416783e2) (w 0x71e61f8aa4832f 0x6a20abc55b02ad 0x2ec09741a98c36 0x5ee11a817a825f))) (q (q (w 0x13a0eac28f009d 0xa2c02741d98522 0x78e101804e83c3 0x13a044c089009d) (w 0x804027407980f2 0x13e10a804e83e3 0x7d6268808907d1 0x35a0fcc2f10c45)) (q (w 0x1e604c81d900f2 0x80601d80111269 0x67641087db0339 0x80e09485611bcd) (w 0xdea104c4531a75 0x182a105c61b0c2a 0x2c2106c1dd070e 0x14140e242139972)))))) (q (q (q (q (q (w 0x84c16d84a110ca 0x1b4c4e886d9139e 0x206c4ff84d70db6 0x22244e8821f181e) (w 0x1b644cd8921139e 0x1d40e2c6db0da6 0x141426b832e842b 0x19ec5a74217820e)) (q (w 0x27fc10b8e630433 0x249438186850ff2 0x85e36c89230da6 0x27fc10b82230d45) (w 0x1a4400486850ff2 0x248c49286310e06 0x1b642b681c5042a 0x179c61441c58da6))) (q (q (w 0x85e5248e50842b 0x85210dc63b0421 0x245c0e2835505b6 0xc5c29e818d1ab2) (w 0x127c016892318f6 0x1a143fb8a130586 0x14ec48585330bce 0xc94016892304c6)) (q (w 0x27fc4fd8a13085e 0x179c34287f90fee 0xb0c163808b093e 0x21c416189110a7a) (w 0xe9c0a1418d8586 0x87e0938232842b 0xf920acc15901cd 0x16c0d3422787fa)))) (q (q (q (w 0x20c0ea81e88453 0x4437b4235809e 0x193c1328082847b 0x55437782108487) (w 0x9160d181a702a6 0xb1416180091261 0x8f611e89a9122e 0x1292003c099000d)) (q (w 0x1a9a04cc4a70856 0x7342d2424f8b3e 0x72c0f242638c42 0x9ae184835a84cb) (w 0x9b628384f70025 0x3442a84131219 0x7bc4b482730b12 0x9b405684cd014e))) (q (q (w 0x4a006c54d070a 0x65a056c27f021a 0x25a40f78475000e 0x274266816d021a) (w 0x2b2003c54d0392 0x75c0f240ad813a 0x27421c801282db 0x135c2c7409d821a)) (q (w 0x163427a838a821b 0x4a0cbc4d50b1e 0x3940cb85510a8e 0x24441ab884e81cb) (w 0x8420cbc9171216 0x193a136c63b1492 0x33a123c247049a 0x92c067c89f1436))))) (q (q (q (q (w 0xe9c0ec864f009e 0x92e73f848083b3 0x25d2126c6830dc2 0x189449642738c12) (w 0x165c0948d9084ff 0x6c40ed887119b6 0x116c6bb8919032e 0x2444489891b0762)) (q (w 0x2f7c0e486ab1216 0x39fc12580ab049a 0x15448a4197922e 0x2f7c0cb81db9226) (w 0x92e3168394832f 0x165a126c2c3032d 0xb140cb42898ca6 0xa2e0998932832f))) (q (q (w 0x1204055828f8ad6 0x9340cb892d1256 0xb6c07480ee832f 0xdac01b8b9b0926) (w 0x113c326424d94ca 0x153436583c88523 0x2cc4149c0ab099a 0xa5642581970296)) (q (w 0x246c73781331231 0xa5614a884b058a 0x1fe4149800f0515 0xa542ac8935051a) (w 0x3e42581970d06 0x3c49582c51221 0x49c504400f9a5e 0xa261448580832f)))) (q (q (q (w 0xa2e0ea846506a9 0xa4e3668c690616 0x116c42781ad1aed 0x295c149891710e2) (w 0x2f7c00789230392 0x3c00482c31222 0x228c15386a2852b 0xf3402285bd0cbe)) (q (w 0x14943c284170736 0x116c6a782cf0522 0x1fe44ff8a65122e 0x29cc3be87f70fa6) (w 0xc8a022c6851002 0x22c02242a181e6 0x21c2022c91d0012 0xaa63558c910406))) (q (q (w 0xaa448880451235 0xcd4101404597be 0xa5403a80448407 0x116007809d001e) (w 0xd4c13d8c5d1c19 0x240228bec80eb 0xb0c0ed4045801e 0x92022c04517be)) (q (w 0x11400440258da6 0x38ec15d400f801e 0xa5626880459832 0x832154c2a7141d) (w 0xb24007420d8386 0xddc45742b39096 0xacc598827e8577 0x186c35342b380aa))))))) (q (q (q (q (q (q (w 0x2d9a15ec60f0f0a 0x293a166ca6513fe 0x4cc5c742cf8266 0x212c16782b31096) (w 0xb1431842b38566 0xace1598d2e859f 0x592171c1250421 0x50a0b2c4df0112)) (q (w 0x90a065c4df0196 0xa52030c08300c2 0x19d449142958112 0xa54161884f0542) (w 0x76a172c00f0bb6 0x26c4172814f829e 0xbe415986ab0bb6 0x1b3465084e885cb))) (q (q (w 0xa840d689230aea 0x29cc427891710e2 0x27bc34282c31002 0x22426884c505ca) (w 0x53c00782b3052a 0x1aac17289ef00aa 0x2b4029400f8566 0xacc00786d30296)) (q (w 0x14e0a58052801f 0x21e27380870c9d 0x2fb4159800f0011 0xd642f68778801f) (w 0xacc0078008815b 0x53e38181da801f 0x212006c6cb0019 0xeb46c181f5070e)))) (q (q (q (w 0x4a042c5670cc6 0x134469e80f7157a 0x3de1d68d830112 0xace4a58b710f21) (w 0x213c43881ad1599 0x116c1498a57169a 0x7244888b711246 0x245c49186751096)) (q (w 0xacc15289e88527 0x1d2152c9111232 0xace35c86bb0fce 0xacc145c28b18d1) (w 0x3c0e4863d1332 0xf2c25981428567 0x78e1a981e30d8e 0xcd40ec8d4303bd))) (q (q (w 0x77e00784c308ca 0x17240fb899903c5 0x130c0ef82b30b96 0x1c0c150884f054a) (w 0x212c00781c91222 0x3dc16189170526 0x17424d41df801e 0x6bc53741e383be)) (q (w 0x173c2738391105e 0x27da149c52b009e 0x11840d7853507a2 0x1192152c52b08fa) (w 0xa94417816103b2 0x62c14981f71332 0x266461941d988fa 0x13c0ea85ed045a))))) (q (q (q (q (w 0x754619822c8527 0xa4c0fb899906a6 0x1aac0ec8c9110e2 0x21c41741d98112) (w 0x19a43da81cb07aa 0x2d34111884f059a 0x76c0a785d303b2 0x3c0e4823d122a)) (q (w 0x78c34d81df1096 0x514091826c829f 0x53e161814e83b3 0x1e36980f7000d) (w 0x3c425814f00a6 0x24620a7c66500a7 0x77e09989110ad6 0x78e49582dd1265))) (q (q (w 0x3dc0a7805303bd 0x3dc49541df801e 0x14c00782c5051e 0x76a0a7c14f03be) (w 0x32720efc1331286 0x77c162827f0266 0x14c004814f00a6 0x44a0a7cbed00a7)) (q (w 0x44e71d8145071e 0xce405a81e104f1 0x24b205ac63d03ee 0x15940f741df8012) (w 0x14c692427f899a 0x14e0a7805303be 0x32fa0a7c1291bcd 0x42c53041df85c2)))) (q (q (q (w 0xa3e02984c703de 0x842149c76b06cd 0x1e6c0a282a58216 0x153419b89168567) (w 0x37c03842dd851e 0x6b4417884f074e 0x1c0c26382dd035e 0x14c355891719b6)) (q (w 0xa3c2ab855d0a9a 0x37c1714071877e 0xaca06fc4c70c06 0x6be2638825074e) (w 0x14c11282c300e1 0x19dc212897a80e3 0x38b4259822685bb 0x22401a82278836))) (q (q (w 0xb7433b897b06fe 0x4c2a68053098e 0x1c4147855d0aae 0x1c6038829a806b) (w 0x2243cd82270421 0x196406f807106fe 0x4c2a68053098e 0x1a6c147855d0aae)) (q (w 0x6b44394035806a 0x892038c0b310a2 0xaac01ac053006a 0x2dc02082108167) (w 0x10607480f90206 0x30340c2815304d9 0x4a45e6826c81bf 0x14c44388185981a)))))) (q (q (q (q (q (w 0xa3e5f38570844f 0x299448e8041044e 0x2004539833d0ff2 0xa6c16180b30d0a) (w 0xd4492404197da 0x124c15189228167 0x29944278b4d0542 0xb0c02086850ff2)) (q (w 0x106161870317da 0x2c2026c2590099 0x842058c9bd0baa 0x112113c44704d2) (w 0x19c418940458112 0x9a6315864084b3 0x6742a284350099 0x14c4315859311c6))) (q (q (w 0x2482026c5d51426 0x2964145419d891e 0x18ec6f2428b93a2 0xa2a14dc4c50812) (w 0x72449d89cf0616 0xa8e66a876c8517 0x61e0e48e81030d 0x832009c8b30025)) (q (w 0x72411640818102 0x8b60e48976841b 0xbf216ec1c91311 0x7244cc42e38392) (w 0xbbe0e489cc85cb 0x27aa179c1c905fd 0x72409e42f58392 0xbde0e4832c827b)))) (q (q (q (w 0x10ca0bec1c902f9 0x72412242fb8392 0x960e48024848b 0xa22056c1c90159) (w 0x72463442898392 0x7f626181fc8393 0x17f438085af0ec5 0x72c0e7864f00d2)) (q (w 0x185a023c04700c6 0x16ac32f82df08e2 0x139c0238df7055a 0xf5419e8523107e) (w 0xa644af849f0ae2 0x1e3c50987990dfa 0x29943da8b9d0f9a 0x1dec613845b1746))) (q (q (w 0x9840798b390f2a 0x11e4bc89b506e2 0x32ac23281d504d5 0x22240d685730a3e) (w 0x11c4e88a5914ae 0x26d459c8a650f6a 0x2aa407989210cea 0x25e422d893b10ca)) (q (w 0x9b2023c69b1352 0x4a40a1840901fa 0x9d413683d880d3 0x15dc28f84b9024a) (w 0x1854239881314e6 0x1a40d7867b136a 0x219424f8d850cb2 0x26a44e7897908b6))))) (q (q (q (q (w 0x26d40fe8358835f 0x193c35584050dba 0xbc433481cb03ca 0x20fc27383a701e6) (w 0x26a44e7845b0502 0xb545db8162839f 0x68c1a985c301c6 0x73c4e88335029e)) (q (w 0x303403581290a3e 0x22246a7864f03ca 0x1ed40e583a709ce 0xb34334883f035a) (w 0x262c07982810442 0x25e422d893b035e 0x11c4e7886505e2 0x6b401740479352))) (q (q (w 0x18ac64f8920805f 0x13144448085137a 0x1ecc50984d10112 0x18ac64f804c81c7) (w 0xcac55b404d9426 0x360c0fa892106d6 0x26d402689bd075a 0x27cc5098b9d01c6)) (q (w 0x1ecc3dc8a7314ca 0x2aa44e185770f6a 0x22426288890a62 0xcc13a404d89a2) (w 0x139c57f80d7028a 0x13442268461107e 0x328469540338112 0xbb415c819481af)))) (q (q (q (w 0x18b46b48093062e 0xe442dc85bd0c52 0x270c57f84bb107e 0x224262888912be) (w 0x1c7c55480f309a2 0x1f4c66a87bf0e32 0x9c413240e38f66 0xbbc36082ad0bda)) (q (w 0x1104354846505b6 0xe0c20c83e50822 0x22426882750966 0x3cc14c80e30306) (w 0x26d42c985d51552 0x147c07b89bd0cea 0x1efc37e8183080e 0x35c28f89210aee))) (q (q (w 0x1344e88a5901ee 0x6b455480f30066 0x219404484c51112 0x11c268893b1352) (w 0x1fa4108404d8d36 0x35e268812900e6 0x22426886590565 0x90c0ee82ae81c7)) (q (w 0x22426883bf097a 0x154c030414f8386 0x60c2bb8abd0f7e 0x248414c814f0a3e) (w 0xcc04484d10386 0x82412e8b48829f 0x29cc0b88d070caa 0x204c1bb8719173a)))))))) (q (q (q (q (q (q (q (w 0x171c0e688151022 0x18542ea87d108e6 0x262c079814f136a 0x6b401789d101c6) (w 0x22401984c51112 0x134449d895f1386 0x38e43289bd05e2 0x35c4e8802f1111)) (q (w 0x6fc49d80f70066 0x11c02689cf01c6 0xbe6f689a910ca 0x222421881290451) (w 0xc5c28f89210656 0x20245098cd91cda 0x2744e886910d46 0xce05389cf137a))) (q (q (w 0x7ac41f84e703c9 0x3cc01c82bf0126 0x1fa44c58145022a 0x14fc0f782171492) (w 0xcac4f087590a3e 0x13344af89c30532 0x1c645bc89691112 0x1a8c4048a13102a)) (q (w 0xbc400389d10d22 0x2484003c0a7139e 0x29c4e782f10066 0x219401782c11276) (w 0xcac44440339242 0x22450984c519b2 0x11e4908dbf1012 0x26f2026c6d300d9)))) (q (q (q (w 0x27444908047000e 0x24ec05389cf009a 0xbc01982c1099a 0x682003c92110ca) (w 0x4a40a984bf00b6 0xbdc0bb889e805f 0x4bc05d84790342 0xbc1368c0d1bca)) (q (w 0xbe09480070abe 0x72c3c782b10105 0x3a409c84511672 0x19d406f89b50bfa) (w 0x25e42ee802f19e2 0x262c4de89d10c56 0xbe003830b098e 0xd52019c53104f9))) (q (q (w 0x17b40ea82e5045a 0x13636e804785ba 0x116c0198889005e 0x274431589a912f2) (w 0x2222017c007137a 0x116c017829b0066 0x274431589a912f2 0x24ec4908007137a)) (q (w 0x16ec6f2402f9bda 0xf3202dc9c301d2 0x16c09d80630506 0x262c00384230aba) (w 0x2c4c3da8a65098e 0x2bc125406d8f6e 0x183a041c45b0a5e 0xe6c14f80b7054e))))) (q (q (q (q (w 0x9b462183cd01b2 0x20c02d813b00c6 0x1edc53289ff1626 0x270c24c87b50f66) (w 0x11b2041c45b0bba 0x16dc0eb869f08ca 0x7b404d81e515a2 0x204c15f81df03d6)) (q (w 0x2b3c5bc87d3173a 0x16c3cc878f0f2a 0xa4428f8525031e 0x270c4af8d4f0af6) (w 0x26d414c845b0bba 0xe9c09d84e70762 0x24e49d8083107e 0x16c054852f0495))) (q (q (w 0x1ecc0368a6517a6 0x116c2ee80070f6a 0x131c4c589791352 0x24a02dc3a70276) (w 0x16c6a7857b0322 0x116c041883f09ce 0x1aac14589a912f2 0x262c003893b1242)) (q (w 0xb64172405b898e 0x1b0c03a86c706a2 0x2e7401f809f08ca 0x1a6c3da87b9049a) (w 0x33c0f2403f83ba 0x126441f84e7012e 0x9d425781dd007e 0x26d402d8135026e)))) (q (q (q (w 0x1774263898b0762 0xa2c444893b12f2 0xfe4d486ab000e 0x50c09f80f904d9) (w 0x9d41368b0880b7 0xfc036c05b024a 0x26f449d8203000e 0x1a017cded005e)) (q (w 0x1d6268803f80da 0x133401f402f805e 0x12fa017c02f0107 0xbc65187fd0766) (w 0x340c3bd82928127 0x2ce41dc87950a5a 0x101c28980df01d2 0x26d413083710126))) (q (q (w 0x127c1858b2f0cea 0xbc2d789c312be 0x262c003893b08b6 0x1344e8803f098e) (w 0x24e003893b1352 0x284c4f685690325 0xcac59a87b3139e 0x222429889210ae2)) (q (w 0x131c4c5845b0126 0x24e4d489d1007e 0x2de415f81eb0ba1 0xcc2b886290f7e) (w 0x248429882990656 0x45409484b11112 0x116c01789d10126 0xd4a019c03f1352)))))) (q (q (q (q (q (w 0x5e4049c24503aa 0x9b46068103012f 0x158419a812d0346 0xedc25f409b800e) (w 0x26d426185ce813b 0x198c04e851f04ee 0x56c073409d876e 0x9442d6409f8ffa)) (q (w 0x130c0fb81f1041a 0xb94051820c8153 0x130c05485cb0c7a 0x172c31e820c8147) (w 0x10742d681f103ae 0x130c168809f0146 0x1ed4047824d136a 0xe9c0ac883f0816))) (q (q (w 0x2746f2813b04da 0x24ec017809b1112 0x1a6c01f84c71316 0x25e401986ab0516) (w 0x3ba04dc9a9000e 0x182c31e803705ca 0xde26181dd0b92 0x185418a8b1f0f05)) (q (w 0xdc4da826106e2 0x4d409b82750962 0x1aac145869b0136 0xfc263898b0066) (w 0x25e401780071276 0x1e03a80831bda 0xbe2ee85e3135d 0xce49e81e31259)))) (q (q (q (w 0x185472f83c11aa9 0x24fc49a80378c56 0xf8201fc02f1266 0x391c49840758d9e) (w 0x24641e189128107 0x4433780330582 0x20c33884d30cda 0x2b72019c0070022)) (q (w 0xdc430a8b1d1b1e 0xb9c0178985135e 0x263c47983188107 0xdc701409b9372) (w 0xbc01f80830136 0x9b433780110076 0x19b42b6837500ee 0xcc03a867109a6))) (q (q (w 0xbe00384d30076 0xbc0088be91255 0x1b242a0402f800e 0xefc2e086de8067) (w 0xfe33685410022 0xdac0e5806103e9 0x18540448a3d16b2 0x11cc022885080eb)) (q (w 0x185403a87cd1022 0xec01982011266 0x133c013866f0022 0x19b46394033807e) (w 0x1d41a1403f8066 0x18546af880f0f96 0x9c019803f1c06 0x1c017803b0cde))))) (q (q (q (q (w 0xbe1728352800f 0xcd42f682ef06a9 0x2224019c6cd1502 0xfe294852b13a2) (w 0x50c0a2810b1861 0x1be037823e808b 0x266c4e7805d1551 0x28046a74075800e)) (q (w 0x2cd444440779b7e 0x116c348833e8107 0x1c4cd852912f2 0x18bc00c88648137) (w 0x27fc57e87b902a6 0x1ddc3ba877b0346 0x18c13683cd0246 0x266c1cb845b12be))) (q (q (w 0x17c200cc979000e 0x1b1c4da86290c2a 0x26f405883970cf6 0x266c28f897908b6) (w 0x8bc1434063800e 0x2f3c31c820d0fbe 0x1954683862904ba 0x20fc40880b5173a)) (q (w 0x98430a81f908e6 0x149c28f845b136a 0x1c4cd852b1112 0xa1204ec9d10b5e) (w 0x83204fc5ed03ee 0x55404f802f03aa 0x3622017c3350332 0x9b431d83a70246)))) (q (q (q (w 0xbc1728d4c813f 0x27409d88651862 0x19ec24a8497188a 0x25e4031809f008a) (w 0x14ac44483350a3e 0x26c4e880071336 0x363a031c93b00ea 0x26f40528bbf0032)) (q (w 0x1c27289791336 0x20fa00cc98b0ada 0x2194327828109ce 0x30c40938de50072) (w 0x130c04f8143028a 0x13941d189b50032 0x25e422d856d1316 0x14ac44483350a3e))) (q (q (w 0x274403180071336 0x6649d80750136 0x196c1be862d1645 0x2ad435140398cba) (w 0x1ed43d989ff13f6 0x130c0f440639a9e 0xc1c0fb81e5009e 0x26e273816105ca)) (q (w 0x1d44bc801900c5 0x20fa00cc0071336 0x37fc046844d01a2 0x1c6453981750aee) (w 0x6b423988151026 0x41c098886500ae 0x5140a18e3b01d2 0x26d444486150a56))))))) (q (q (q (q (q (q (w 0x266c26c867b008a 0x70c4da4063800e 0x11cc41f8615010e 0x1ed40e5881307aa) (w 0x2d041668669159e 0x1c4cd847d01e6 0x23604480631316 0x4ec0d18751012d)) (q (w 0x98c55740978112 0x164c1298cd50576 0x172204ec7d30baa 0x361c0dd80c31412) (w 0x1c841f381a5089a 0x26f41f88d83005e 0xe4404e836b06ee 0x29e43e584a70912))) (q (q (w 0x1a9c404880f13f6 0x40c04089b50c2a 0x149c04b8c31024e 0x270c4af851f0a42) (w 0xcd40c5899b08fa 0x15b402386dd1242 0x262c04688650d36 0x1d400c808900c6)) (q (w 0x1fd2017c0071276 0x1ecc30786a707f6 0x1e744fd89ff1736 0x2fbc4f1808181ea) (w 0x1c4cd83bf005e 0x6404480631316 0x2045f7402f80ea 0x266c2958921174a)))) (q (q (q (w 0x262c0178889000e 0x641df808900c6 0x28bc022401980ea 0x1364213402f9316) (w 0x30c405f89608103 0x116022807300fe 0x1fe4e78033046d 0x168a04ec3a7033d)) (q (w 0x197c30b8399078a 0x1acc64080670946 0x284c2178b1313da 0xadc4f9802913f6) (w 0x37fc3da87b30f6e 0xbbc12b809d107e 0x4544e1895f06a6 0x27444e7803f0ada))) (q (q (w 0x45c4bc845b00fe 0x1c4cd811d1112 0x197430c873280cf 0xa45ce86330dda) (w 0xb2c3da87b90c6e 0x20fc1068dff036a 0x9ec27385ed03aa 0x25e422d89c312be)) (q (w 0x1ac21f813a813b 0x18cc28d406b874e 0x1ecc1ae80291426 0x20fc6ff81b50f6a) (w 0xc5c116822f00d6 0x257c432809d00ce 0x116c01f840d1386 0x9844da811f022e))))) (q (q (q (q (w 0x274408e88890cea 0x4544e7899b00fe 0xfe4bc80070ada 0x41c080826d0275) (w 0x222401f830b0a22 0x103408a899b023a 0x24ec4908007139e 0x11c432403f8032)) (q (w 0x274436e852900ee 0x1c4cd869b0ada 0x15c4120861e80cf 0x125c272406b88b6) (w 0x147c04f813b0286 0x19c19a8019022a 0x25e42b68007007e 0x19ec4c540779276))) (q (q (w 0x26d41c98785082e 0x198430a861b0946 0x27fc4fd86a30d4e 0x15c43da87b314ca) (w 0x257c22d807708d6 0x47c01f89791386 0x2484003899b0032 0x64003899b046e)) (q (w 0x1740178236807f 0x2241df80071336 0x16b41c083dc80ef 0x26d419a81c3012e) (w 0x47430986151112 0x72c40989210d4e 0x283c33489d1159e 0x219409d80e9028e)))) (q (q (q (w 0x266c031808d1316 0x1dc0448115000e 0x6600c893b007e 0x1c4cd85d9154d) (w 0x20a01fc97913a2 0x116c01f89cf00ce 0x24844e889791276 0x1b1c0cb8484807f)) (q (w 0x30cc10640638336 0xcd41a985ed03aa 0xbc4432803f05b6 0xfe49d801900ea) (w 0xc9c261822b057d 0x29a456889b500cf 0x19841c883930d3e 0x105425284a9137a))) (q (q (w 0x2de44ff89fb0bde 0x353c3df87b50f66 0x257c4908299023a 0x6403a82e112f2) (w 0x266c01f88890a56 0x18c432403f800e 0x17b40ea82f1041a 0xcc1a989cf09ce)) (q (w 0xce49d833505b6 0x14a429589d11112 0x64003899b0a3e 0x174517804480c7) (w 0x103401f83bf1336 0x132022c007139e 0x219434d893b0ada 0x13600c804505e2)))))) (q (q (q (q (q (w 0x14d40aa80e905d1 0x20fc23e820d08c2 0xbc1ee85ed03aa 0x224019835302c2) (w 0x266c01f83bf05b6 0xbc44328063000e 0x13419a8019008a 0xa9c5f7402f9276)) (q (w 0xbc4448063023a 0x2044c580071336 0xbc4432803f0112 0xb0449080750032) (w 0x3f415240199242 0x6dc2ef8a6e805f 0xfe01781448067 0x1d94105404594a2))) (q (q (w 0x27fc5cd86e31abe 0x1ed407680f50236 0x6c46db8aad1afe 0x4fa026c05d05ce) (w 0x30c4031c649005e 0x1d64d4821709ae 0x303c40d89ff0425 0x273c003899b13a2)) (q (w 0x222400c89a9033a 0x9b410281e480ef 0x11ea03fc0fd005e 0x147c523810d0382) (w 0x1c0e2807709ae 0x6744e782f100ea 0x248449d80191352 0x1fc12484648107)))) (q (q (q (w 0x1fe26b835906b6 0x19743f1802902dd 0x19ec4da82610c2a 0x20fc24e807f04f6) (w 0x11344248a8d081e 0x270c2c8858d018e 0x6744e780071336 0x644d484d71276)) (q (w 0x15440e084568053 0x20c014847b0a02 0xbc44bc81c500ee 0x135c49d819d139e) (w 0x1d4444811d1352 0x1c4cd89210032 0x1de21d8c0e8053 0x274403fc6d301c9))) (q (q (w 0xa433d89b500ee 0x1c4cd80751112 0x6744e782f11242 0xa600c89a91276) (w 0x3cc003807d1335 0x26a449d819d139e 0x19c56840778032 0x2efc04c8391137a)) (q (w 0x27ec40986a7143a 0x1a543c78acf16f2 0x283c25a89b50d26 0xa644af831f0222) (w 0x474079847d05e2 0x19e003899b1242 0x25e451980890225 0x2744470888900ce))))) (q (q (q (q (w 0x2194014898b00ee 0x24ec0ce89cf000e 0x1642014c0191352 0x2324044838d038a) (w 0x141410b8075020e 0x19e4d4893b09ae 0x8b41a7817704a9 0x1d60d381a102fa)) (q (w 0x24c116834f02d9 0x16602c80b905ca 0x174c26182691379 0x184c14e824708be) (w 0x69c03a8317045a 0x40c6f2813500b2 0x7ac5fd89bc80b3 0x1d632781e50986))) (q (q (w 0x62405081d5030d 0x1d427385ed06a2 0x4ec08a8c3103ba 0x1614541826d00b2) (w 0x11c003899b0afe 0x273c09e89d10d22 0x644d4893b033a 0x30c45248b0880b3)) (q (w 0x1640af407580b6 0x266c033898b08fa 0x273c09e89d1000e 0x644d4893b033a) (w 0x1d4519802900ea 0x119202cc0290032 0x7140e480ad03aa 0x24ec26f818100eb)))) (q (q (q (w 0x1d603a81e680ef 0x17341f58781009d 0x12ac2da89bd1b06 0x2de46ef8b0d057e) (w 0x14f4411881b103a 0x27443488c0f0656 0x11f40ce89cf0532 0x17c4908889023a)) (q (w 0x2240a28de5040a 0x1dc4cd898b00ea 0x1c014806700b2 0x9400c89a91276) (w 0x24ec00c89a90052 0x2c8200cc9210582 0x19b400c402985e2 0x19e003826e80b3))) (q (q (w 0x2ba203ac2c10401 0x4449e82f10e2a 0x11203bc0190582 0x5fa022c3a709b6) (w 0xb345df865f0faa 0xbc41cb80f30222 0x1f4022892c80fb 0x44038893d1062)) (q (w 0x6dc0da80750bba 0x6402c806700ee 0x2e7451c865a808b 0x1a5430e861b02f6) (w 0x15ec0148d870f72 0x149c008890b036e 0x116c2ee806b0a42 0x247448d89230446))))))))) (q (q (q (q (q (q (q (q (w 0xec0458067008a 0x2142014c0590032 0x213c022c0110582 0x7ea014c0190052) (w 0x244401480190022 0x24da014c23d0052 0x4449f40598022 0x1d6008893280d7)) (q (w 0x64003866d0055 0x1de294844a8057 0x1a3a03ec20100d6 0x252041ca2f160e) (w 0x116464180210472 0x2c0c260866908c2 0x8617880f317c2 0xefc01386710105))) (q (q (w 0x236008892c8107 0x1aac02c80210105 0x1f6045801900fa 0x2472049c2590031) (w 0x22c04980210582 0x19c015802900fa 0xc38981508043 0x30440e9873702e6)) (q (w 0x330439286150c36 0xaf430784731272 0x2b3c3ce881313b2 0x283c16686690e32) (w 0x20c23e80f3096a 0x80403b805905e2 0x840db81ad0032 0xac03380290116)))) (q (q (q (w 0x213c02280188043 0x8611e80210053 0x116489846910c5 0x6202cc0910031) (w 0x4400c40778ce2 0x20e337807480fb 0x24ac03b892d08d2 0x16400c820100fa)) (q (w 0xb04022407d8042 0x6402c83790ce2 0x642e0807d0042 0x170400c40458042) (w 0xa40108045077e 0xa6336899c8043 0x244a022c1d900b5 0x287c13940598bfe))) (q (q (w 0x44495407d81ba 0x4600888728123 0x59c4ff82a70891 0x2efc25380310f3a) (w 0xc623e83970192 0x24404683a30105 0xac00c800704de 0xde400c408380ee)) (q (w 0x18746af40918106 0x19a456781d31026 0x161a04ac2e7141e 0x1a8c0ef861d0cbe) (w 0x1e844ff87d91abe 0xdb42ee82e70f3a 0x187c290845b0a16 0x197c16b409788fa))))) (q (q (q (q (w 0x1dd44ff87d30d46 0x1ebc02183cd0eee 0xc404a81bd012e 0x38941f887250e56) (w 0xdb41b985210a4e 0xc4c23e850b0c3e 0x17741cb845b00fa 0x2fa404582e70682)) (q (w 0x8f4015808300ee 0xc6048800704de 0xac03b83b10625 0x111c66582328087) (w 0x3a40e588790276 0xe9c5078b591d12 0x20d453c87cb14e6 0x1c14407881306d6))) (q (q (w 0x10c4b58d5f0632 0x24401886150baa 0xac04180770042 0xc6003826f047a) (w 0x1e8c10e81cb00c1 0x18542ea814501d2 0x224271866f00ea 0x80423e803b004e)) (q (w 0x1c1378077011a 0x10e01880190056 0x3a2407480451105 0x204c53c8a73141e) (w 0x26bc30a8d5f101e 0x186271803b0cde 0x138c044866f1a39 0x409084a70722)))) (q (q (q (w 0x1c9404a801b0006 0x357c15e86150e22 0x1ed440989d91d12 0xb341608acf0f3a) (w 0x11f41738077141e 0x640108061004e 0x8f413780430126 0xac018808b000e)) (q (w 0x138c02288708003 0x8400082c101d2 0x601880430032 0x112001c52b0099) (w 0x22145c684e301d2 0x6400086070c1a 0x24c001847d0042 0x22c003823d04de))) (q (q (w 0xc41df80430056 0x1dc04680188003 0x6e36d80468007 0x16c02281030695) (w 0x46008801b09c2 0xafc25585b316a9 0x13c5bc8b0d04f6 0x11341028823103a)) (q (w 0x18ac29e8c0f0656 0x1ac14c83eb0422 0x242c08a805f1c76 0x16c60c80890d9e) (w 0x24d423e80110d1e 0x1374013882b125e 0x6401d80070106 0xc000802b0042)))))) (q (q (q (q (q (w 0x2462003c0930007 0x16c33781150ea6 0x1c1bc82c109c2 0x84000800300ce) (w 0x400c85c10032 0xe29084448003 0x2003c2c30001 0x21d43084011858e)) (q (w 0xd8c3b38ccd0352 0x7c3c287390072 0x140f94019879a 0x331c06285bd0092) (w 0x197432f84010c5e 0x32c46c681df0caa 0x99c1e680190c36 0x660598914800b))) (q (q (w 0x6e4c880351359 0x1ce200fc02d1245 0x11546478d0105a6 0x297c1c584628043) (w 0xae029807a804f 0x244a016c053131d 0x200bc915002e 0x1c48d40318936)) (q (w 0x264c04480268073 0x17842e989470b32 0x2c2410840278002 0x16c092812b04da) (w 0xc4042850e8077 0x9e01c8001004e 0x10e49180a71215 0xb0c02183a51231)))) (q (q (q (w 0x440008031004e 0x1141618018808b 0x1160008e7d0002 0xa84024c03b109d) (w 0x133400080431226 0x9c33d80110586 0x39f40008031008a 0x250c00040278002)) (q (w 0x85c5658062808b 0x8d2026c4d710e2 0x85c464802f0cc6 0x6340448d831216) (w 0x8f4000804d0316 0x401380110586 0x16e1618630809f 0x4013849f009e))) (q (q (w 0x234c1b087f8809f 0x9403f82231222 0x242c00f89251232 0xb433b849f008a) (w 0x8f4000814b009e 0x41618011004e 0x9c24f805b0cf6 0x9e00082f90002)) (q (w 0x4600880071215 0x1b745d6870309d5 0xd4c1aa816104f6 0x15b400086831922) (w 0xa3a022c5af004e 0x29cc2d780270a56 0x24446b58801008a 0x440008677000e))))) (q (q (q (q (w 0xccc05e8278808b 0x13e31e85ed03ee 0xe9c04d8c090275 0x21c42958dc7105e) (w 0x35ac4008a73009e 0x9c24f83331222 0x249408380010b5e 0x44003804505ca)) (q (w 0x27fc10c8472808b 0x44888d6b0ff2 0x1160038045109e 0x2d3c2398af51965) (w 0x224040884f002a 0x400380450cf6 0x6400386771246 0xfa022c001000e))) (q (q (w 0x19ec4a5403f80e6 0x213c023818c809f 0x15b434186dd0002 0x11400086770d56) (w 0x4400385af004e 0xbc40278c28808f 0x1c0228001008e 0x1cc0178502808f)) (q (w 0x213c51f83c710e2 0xefc26c80890102 0x9c0228529008e 0x1c49180070b5e) (w 0x136401f402f8cee 0xbe0178030807f 0x1a44388a3f0091 0x9c0178047898e)))) (q (q (q (w 0x362c00380450b5e 0xaa4351402f800e 0x126404878f008b 0x401780531249) (w 0x27fc022404f800e 0x192c703404594ca 0x1143da881b1392 0x40ed825f0d22)) (q (w 0x16bc01386051226 0x24540278007005e 0x36c0094045800e 0x292a009c4d10252) (w 0x21c5848825169a 0x4c43885310022 0xfac1b5803d089a 0x244c00c81f5157a))) (q (q (w 0x2246c183ad1a3a 0x127c02084d1010a 0x9c0178007008a 0x12009c0010b5e) (w 0x22c2a7845b09e6 0x4c48d8397123a 0x27ec3fc89ff13e6 0x29cc3be87f70fa6)) (q (w 0x1a143ff8b9d1002 0x2e643d740058002 0x940318223022a 0x27ec002823d09ae) (w 0x249448886850fee 0x121c009891b06d2 0x440008677000e 0x8f2002c007003e))))))) (q (q (q (q (q (q (w 0x213c03f800107ee 0x44928de910e2 0xfc00380130cf6 0x4400280890102) (w 0x1cba002c007122a 0xf8c4fd87291cd2 0xe5c3fb863508ee 0xda448886850232)) (q (w 0x14a4003891b123a 0x96009808b0002 0x1c48887f30099 0x8f426b8063022a) (w 0x40028025004e 0x7e161801e804b 0x213a012c001004a 0xbe0038871147e))) (q (q (w 0x13400a82230015 0xbc013823d000e 0x19dc002803f0102 0x400f80250112) (w 0x3c15540058062 0x2e0008013000a 0x122007c0130071 0x244c0ed847d0462)) (q (w 0x4294800f000e 0x16c0058691000a 0x400f80050002 0x2e01d80058062) (w 0x21c40d685311a89 0x22400584c5109e 0xd4003892509a2 0x102007c001000a)))) (q (q (q (w 0x4002800f0cee 0x3c0238040802b 0x1c49280151246 0x276c0008005006a) (w 0x3e00980070002 0x10c24f82a1002d 0x2c42780010682 0x140078917099a)) (q (w 0x24444ed80070022 0x36ec4078ad3051a 0x10c0058691109e 0x246c0078917099a) (w 0x441a08007124a 0x400280350026 0x96a002c1330003 0x292412140078002))) (q (q (w 0xb1400c400b8422 0x4004892e801f 0x4e02e80288023 0x3ea00ac2c51315) (w 0x408440178002 0x7e00081d08033 0x892012c0010901 0x417140278002)) (q (w 0xbe00082f28053 0x13ba018c001038d 0x427840358002 0xf600082968073) (w 0x159201fc0010a85 0x42b540418002 0x11600080fe8087 0x12a023c0010621))))) (q (q (q (q (w 0x42d440498002 0x136000810e8097 0x2aa027c0011a7d 0x4164405b8002) (w 0x186000810480bf 0x1802004c0010011 0x42b140638002 0x1a6000816480cf)) (q (w 0x32a035c0010511 0x413f40758002 0x84400b813e8003 0xf6039803d043e) (w 0x262a039c375139d 0x1c4de4077800e 0x2224044807480f7 0x97c009840c80fb))) (q (q (w 0xb6016898a8027 0x1b200dc01b1351 0x7840f2406d899a 0x6cc069407f874e) (w 0x97c01580128103 0x1aac48783288027 0x20e162826e8057 0x9c4968d251315)) (q (w 0x18c10d813a810b 0x4a4023803500c2 0x20e0418914808f 0x21e4978b311335) (w 0xac046c02500b5 0xae34287f71426 0x213a048c7a30289 0x116c02d8047056a)))) (q (q (q (w 0x17c5b889111a22 0x32cc01587f910e2 0xb1448c89171286 0x13a015c005010a) (w 0x198443640478e4e 0x13e46f85750f6a 0x20fc0948035044d 0x25e201ac1b91112)) (q (w 0x6c401a4093852a 0x614444403580c2 0x24c01a804f0a62 0xc744da808500c2) (w 0x1401589a91242 0xac02f89788127 0x1bb42cd804680bf 0x1944f984f90f92))) (q (q (w 0x2e143da80f101d6 0x6dc22e8c57041e 0x5345c2404786e2 0x4a422d85e30a2e) (w 0xdc402785311112 0x24c43281b700be 0x2144da8921063a 0xae002802b1352)) (q (w 0xa5449580430119 0x21449d80051266 0x124038404f8056 0x293c1d680908093) (w 0x1404484d10ba6 0x5c00c82fa80bf 0x21cc0948141096e 0x17c6a2851f0a62)))))) (q (q (q (q (q (w 0x121c26880890092 0x5a40b540179262 0x1c8c39386f30042 0xb6c017801f04ae) (w 0x29cc59c80230476 0x299427c87c90072 0x10c3fc880100b6 0x31d44958b4b0d0a)) (q (w 0x214449b8933002e 0x22c02780051262 0x214015893b1216 0x246200bc009010e) (w 0x1c00b401f800a 0x1402889b4802f 0x5600a892c8043 0x5600a815d0041))) (q (q (w 0x248424f85e103b5 0x5c0138015003e 0x5611e8009000e 0x5e0a187e90435) (w 0x7e00480071275 0x86a010c4cd0075 0x19c618804b008a 0x25e4519803c8047)) (q (w 0x127c00485588057 0x9d400c8a60805f 0x200bc03f002e 0x2044ef882f0a3e) (w 0x205440487611426 0x31bc4388cb90642 0x544b48919109e 0x5a00cc0050d36)))) (q (q (q (w 0x13340468019058a 0x1c04180150042 0x860e5807e8033 0xeb4662854b0ff5) (w 0x5426486ab1b06 0x1400389b48073 0x10d41b782a28077 0x284c3e58b9d0852)) (q (w 0x202440788110fa6 0x270c1df8e5f1592 0x17542c9862b000e 0xdc4bc403f8076) (w 0x1c01d85d5007e 0x64012893c806f 0x24cc1d2803f8012 0x240028019193a))) (q (q (w 0x9c20280768087 0xdc03d803912f2 0x10c01d80071242 0x4600c8011007e) (w 0x127c2b68027059d 0xba00cc0150022 0x1a0c0088015004e 0x16403940198032)) (q (w 0x4400a856d00ba 0x84060402f8032 0xa43cb8b9703ee 0x8c4de87e305b6) (w 0x25e40f38207011e 0x127c00a86ab00d2 0x270c348808b0022 0x1854490831d1316))))) (q (q (q (q (w 0x9c0178019136a 0x10144bc4021800a 0x8407085a700fa 0x127c00a89b51316) (w 0x9c01780190022 0x7a008c007000a 0x17aa008c0110032 0x440074015800a)) (q (w 0x266c5608016801f 0xec40164017801e 0x23400b8979004e 0x3e008800f002a) (w 0x15400bc0270059 0x4400780150bae 0x55c571804c8033 0x18c00583db100e))) (q (q (w 0x4ec19c8c310246 0x18403581ff007a 0x2e008808913a2 0x86293839d0065) (w 0x4c2011c07905e9 0x85406a8e3b00ae 0xc3441f827b08de 0x222418d81ab1446)) (q (w 0xac17580891242 0x27fc1278b9a8053 0xe840b384a70f3a 0xae23e8593023e) (w 0x203c53c80cd141d 0x185421b86a707e2 0x840db80030056 0x2224005886505d6)))) (q (q (q (w 0x54046808b07f2 0x6449089c30b5e 0x3c013802d08fa 0xa443240038022) (w 0xc11e8a3300d2 0x127c0468015077e 0x1f52001c019001e 0x1d4c15c8c6110da)) (q (w 0x25e4013802d08fa 0x248400780150006 0x38c2001c0110032 0x9c029400b8022) (w 0x23c535400b8016 0x26d40128035139e 0x3dc4bc814908b6 0x27444cd8003137a))) (q (q (w 0x72007c0050022 0x3c43281b7008e 0x116c013814906e2 0x25e413089b50116) (w 0x266c00189bd01ee 0x44002800b13a2 0x6ac1758a22801f 0x22244e7883f0636)) (q (w 0x25a400688650002 0x3c00d806d0a9a 0x26f449089d1136a 0x44005899b0006) (w 0x34e43da4001800a 0x1044d3400d9962 0x1ed462b883f074e 0x25e42728b6114ca)))))))) (q (q (q (q (w 0x127c1fc8889136a 0x52423e89210ada 0x2c0008003004e 0x8c618400f800a) (w 0x30740188dd10a3e 0x11844fd8a79107e 0x2024407844d08a6 0x341cf86a71b0e)) (q (w 0x1ac43281b705d6 0xefc37086150916 0x11f41fc8889001e 0x9c0a48013081a) (w 0x26f44da89c30682 0x248424f89d10006 0x44000800b0ada 0x1bc10a400d800a))) (q (q (w 0x6ac511883f08de 0x1d418d886505d6 0x22403e84df00d2 0x26f449089b51b06) (w 0x524009800d1352 0x424f8003004e 0x3600280110016 0x424f83a30025)) (q (w 0x5244da800d12f2 0x44001800b004e 0x24fa000c007000a 0xe00880010012) (w 0x7a002c011002d 0xc002848700a6 0x70002 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h46 h56 h58 h59 h64 h76 h80 h91 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3863,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1018,(R u101 Z1898 101),(R Z2696 u120 120)⟩,⟨⟨Z183,Z3973,Z183,Z183⟩,(R u56 Z1197 56),(R u57 Z2074 57),(R u122 Z2998 122)⟩,⟨⟨Z492,Z4044,Z492,Z492⟩,Z1537,Z2366,Z3351⟩,⟨⟨(R Z718 u80 80),Z4115,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1750,Z2469,Z3661⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1064 85),(R u101 Z1941 101),Z2771⟩,⟨⟨Z291,Z3992,Z291,Z291⟩,Z1288,Z2188,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z533 u12 12),(R Z4062 u91 91),(R Z533 u12 12),(R Z533 u12 12)⟩,Z1563,Z2383,Z3475⟩,⟨⟨(R Z772 u80 80),Z4133,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1785,Z2560,Z3721⟩⟩,⟨⟨⟨Z88,Z3916,Z88,Z88⟩,(R u85 Z1103 85),(R u101 Z1996 101),(R Z2854 u120 120)⟩,⟨⟨(R Z352 u69 69),Z4011,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u28 Z1395 28),Z2250,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4079,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,Z1606,Z2406,Z3568⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4153,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1819,Z2626,Z3769⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3954,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1142 21),(R u56 Z2031 56),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z434 65),(R Z4027 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1507,(R u76 Z2268 76),(R Z3316 u120 120)⟩,⟨⟨(R Z668 u69 69),Z4098,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u37 (R u1 Z1672 1) 37),Z2427,Z3619⟩,⟨Z927,Z1864,(R u56 Z2658 56),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1027,(R u37 Z1906 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u76 Z187 76),Z3978,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1213,(R (R (R Z2138 u44 44) u46 46) u58 58),(R u122 Z3090 122)⟩,⟨⟨(R u76 Z499 76),Z4049,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1541,Z2370,Z3410⟩,⟨⟨(R Z723 u80 80),Z4119,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1756,Z2482,Z3668⟩⟩,⟨⟨⟨Z61,Z3899,Z61,Z61⟩,(R u85 Z1069 85),(R u37 Z1961 37),Z2806⟩,⟨⟨Z300,Z3996,Z300,Z300⟩,(R u28 Z1302 28),(R (R Z2195 u44 44) u59 59),(R Z3208 u125 125)⟩,⟨⟨(R u76 Z545 76),Z4066,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1571,Z2388,Z3500⟩,⟨⟨Z779,Z4138,Z779,Z779⟩,Z1796,(R Z2566 u58 58),Z3735⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3942,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1107 85),(R u101 Z2000 101),(R u56 Z2862 56)⟩,⟨⟨Z385,Z4015,Z385,Z385⟩,(R u28 (R (R Z1415 u12 12) u20 20) 28),Z2254,Z3291⟩,⟨⟨Z619,Z4083,Z619,Z619⟩,(R Z1630 u64 64),Z2412,Z3575⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4159,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1841,(R (R Z2641 u113 113) u123 123),Z3776⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3960,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u85 Z1158 85),Z2048,(R u57 Z2928 57)⟩,⟨⟨Z459,(R Z4032 u20 20),Z459,Z459⟩,Z1515,(R u37 Z2290 37),Z3321⟩,⟨⟨Z672,Z4102,Z672,Z672⟩,(R u101 (R u65 Z1698 65) 101),Z2432,Z3641⟩,⟨Z934,Z1868,Z2675,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1037 u92 92),(R u101 Z1933 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z261,(R Z3982 u20 20),Z261,Z261⟩,Z1220,(R (R Z2142 u46 46) u58 58),(R u57 Z3106 57)⟩,⟨⟨Z503,(R Z4053 u91 91),Z503,Z503⟩,Z1545,Z2374,Z3425⟩,⟨⟨Z734,Z4124,Z734,Z734⟩,Z1765,(R Z2487 u80 80),Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3903,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1077 21),(R u37 Z1972 37),(R u56 Z2814 56)⟩,⟨⟨Z331,Z4000,Z331,Z331⟩,(R u122 Z1333 122),Z2205,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z564 u91 91),Z4070,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1587,Z2392,Z3521⟩,⟨⟨Z787,Z4142,Z787,Z787⟩,Z1801,Z2600,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3946,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1111 85),(R u56 Z2017 56),(R u56 Z2872 56)⟩,⟨⟨(R Z401 u80 80),(R Z4019 u20 20),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1470,(R u76 Z2258 76),Z3297⟩,⟨⟨(R Z644 u5 5),Z4087,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1647,Z2416,Z3583⟩,⟨⟨(R Z904 u20 20),Z4166,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1850,(R (R Z2646 u113 113) u123 123),Z3783⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z3965 u91 91),(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1168 85),(R Z2058 u120 120),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z477,Z4036,Z477,Z477⟩,Z1519,(R u101 Z2317 101),Z3328⟩,⟨⟨(R Z694 u46 46),Z4106,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1726,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3649⟩,⟨Z956,(R u37 (R Z1888 u5 5) 37),Z2682,Z3837⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3881,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1937 101),(R u56 Z2766 56)⟩,⟨⟨Z285,(R Z3986 u91 91),Z285,Z285⟩,(R u57 Z1239 57),Z2161,(R u57 Z3118 57)⟩,⟨⟨Z529,(R Z4057 u91 91),Z529,Z529⟩,Z1557,Z2379,Z3458⟩,⟨⟨Z761,Z4128,Z761,Z761⟩,Z1774,Z2547,Z3715⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3908,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1082 21),(R u101 Z1986 101),Z2832⟩,⟨⟨Z343,Z4004,Z343,Z343⟩,(R u28 Z1349 28),(R (R Z2219 u105 105) u123 123),Z3245⟩,⟨⟨(R u76 Z606 76),Z4074,(R u76 Z606 76),(R u76 Z606 76)⟩,Z1599,Z2399,Z3533⟩,⟨⟨Z797,Z4147,Z797,Z797⟩,Z1813,(R Z2615 u59 59),Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3950,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1130 21),(R u56 Z2025 56),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z406,(R Z4023 u20 20),Z406,Z406⟩,(R (R Z1496 u89 89) u125 125),(R u76 Z2264 76),Z3306⟩,⟨⟨Z650,Z4092,Z650,Z650⟩,(R (R Z1657 u80 80) u92 92),Z2421,Z3613⟩,⟨Z923,Z1857,Z2650,Z3789⟩⟩,⟨⟨⟨Z179,Z3969,Z179,Z179⟩,Z1180,(R Z2062 u120 120),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u76 Z486 76),Z4040,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1529,Z2359,Z3335⟩,⟨⟨Z703,Z4111,Z703,Z703⟩,Z1732,(R (R Z2460 u44 44) u64 64),Z3654⟩,⟨Z972,(R u101 Z1892 101),Z2689,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1021,(R u101 Z1901 101),(R Z2699 u120 120)⟩,⟨⟨(R u76 Z184 76),Z3974,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u56 Z1198 56),(R u57 Z2076 57),Z3052⟩,⟨⟨(R u76 Z496 76),Z4045,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1538,Z2367,Z3352⟩,⟨⟨(R Z719 u80 80),Z4116,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1751,Z2472,Z3663⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1065 85),Z1958,Z2799⟩,⟨⟨Z293,Z3993,Z293,Z293⟩,Z1294,(R (R Z2191 u44 44) u59 59),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R u76 Z539 76),(R Z4063 u91 91),(R u76 Z539 76),(R u76 Z539 76)⟩,Z1566,Z2385,Z3488⟩,⟨⟨(R Z773 u80 80),Z4134,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1787,(R Z2562 u58 58),Z3722⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3917,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1104 85),(R u101 Z1997 101),(R Z2855 u120 120)⟩,⟨⟨Z353,Z4012,Z353,Z353⟩,(R u28 Z1398 28),Z2251,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z4080,(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,Z1608,Z2408,Z3569⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4156,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1821,Z2627,Z3773⟩⟩,⟨⟨⟨Z141,Z3956,Z141,Z141⟩,(R u21 Z1144 21),Z2042,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z437 65),(R Z4028 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1510,(R u76 Z2269 76),Z3317⟩,⟨⟨(R Z669 u69 69),Z4099,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u37 (R u1 Z1677 1) 37),Z2428,Z3620⟩,⟨Z929,Z1865,(R u56 Z2659 56),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1028,(R u37 Z1908 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z190,Z3979,Z190,Z190⟩,Z1214,(R (R Z2139 u44 44) u46 46),(R u122 Z3092 122)⟩,⟨⟨(R u76 Z500 76),(R Z4050 u91 91),(R u76 Z500 76),(R u76 Z500 76)⟩,Z1542,Z2371,Z3412⟩,⟨⟨Z724,Z4121,Z724,Z724⟩,Z1760,(R Z2483 u80 80),Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3900 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1073 85),(R u37 Z1969 37),(R u56 Z2811 56)⟩,⟨⟨Z305,Z3997,Z305,Z305⟩,Z1305,(R Z2196 u59 59),Z3211⟩,⟨⟨(R u76 Z547 76),Z4067,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1572,Z2389,Z3501⟩,⟨⟨Z780,Z4139,Z780,Z780⟩,Z1797,(R Z2567 u58 58),Z3737⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3943 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1108 85),Z2009,(R u56 Z2865 56)⟩,⟨⟨Z386,Z4016,Z386,Z386⟩,Z1447,Z2255,Z3293⟩,⟨⟨Z621,Z4084,Z621,Z621⟩,Z1634,Z2413,Z3577⟩,⟨⟨Z883,Z4160,Z883,Z883⟩,(R Z1842 u44 44),(R (R Z2642 u113 113) u123 123),Z3778⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3962,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1159 85),Z2050,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z466,(R Z4033 u20 20),Z466,Z466⟩,Z1516,(R Z2299 u46 46),Z3322⟩,⟨⟨Z674,Z4103,Z674,Z674⟩,Z1712,Z2434,Z3642⟩,⟨Z936,Z1869,Z2676,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1039 u92 92),(R u101 Z1934 101),Z2753⟩,⟨⟨Z262,Z3983,Z262,Z262⟩,Z1222,(R (R (R Z2143 u44 44) u46 46) u58 58),(R u57 Z3111 57)⟩,⟨⟨Z510,(R Z4054 u91 91),Z510,Z510⟩,Z1548,Z2375,Z3446⟩,⟨⟨Z736,Z4125,Z736,Z736⟩,Z1770,(R u57 Z2490 57),Z3710⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3905,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1078 21),(R u37 Z1974 37),(R u56 Z2815 56)⟩,⟨⟨Z332,Z4001,Z332,Z332⟩,(R (R Z1335 u89 89) u92 92),Z2214,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u76 Z593 76),Z4071,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1588,Z2394,Z3524⟩,⟨⟨Z791,Z4143,Z791,Z791⟩,Z1808,Z2604,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3947,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1112 85),(R u56 Z2019 56),(R u56 Z2875 56)⟩,⟨⟨(R Z403 u80 80),(R Z4020 u20 20),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u85 Z1475 85),(R u76 Z2259 76),Z3300⟩,⟨⟨Z645,Z4088,Z645,Z645⟩,(R (R Z1653 u80 80) u92 92),Z2417,Z3591⟩,⟨⟨(R Z906 u20 20),Z4167,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1852,Z2647,Z3784⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3966,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1169 85),Z2059,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z478,Z4037,Z478,Z478⟩,Z1520,(R (R Z2325 u105 105) u125 125),Z3330⟩,⟨⟨(R Z696 u46 46),Z4107,(R Z696 u46 46),(R Z696 u46 46)⟩,Z1727,(R (R Z2457 u44 44) u46 46),Z3651⟩,⟨(R Z957 u20 20),(R u101 Z1889 101),Z2683,Z3840⟩⟩⟩,⟨⟨⟨⟨Z35,Z3882,Z35,Z35⟩,(R u85 Z1060 85),(R u101 Z1938 101),(R u56 Z2767 56)⟩,⟨⟨Z287,Z3987,Z287,Z287⟩,(R u57 Z1245 57),(R u122 Z2162 122),Z3158⟩,⟨⟨Z530,(R Z4058 u91 91),Z530,Z530⟩,Z1559,Z2380,Z3462⟩,⟨⟨Z762,Z4130,Z762,Z762⟩,Z1775,Z2548,Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3910,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1083 21),(R u101 Z1987 101),Z2849⟩,⟨⟨Z344,Z4006,Z344,Z344⟩,Z1353,(R (R Z2220 u105 105) u123 123),Z3246⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4076,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,(R Z1600 u91 91),Z2400,Z3546⟩,⟨⟨(R Z798 u12 12),Z4149,(R Z798 u12 12),(R Z798 u12 12)⟩,Z1814,(R Z2616 u59 59),Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3951,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1131 21),(R u56 Z2028 56),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u1 Z408 1),(R Z4024 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1500,(R u76 Z2265 76),Z3309⟩,⟨⟨Z651,Z4093,Z651,Z651⟩,(R (R Z1658 u80 80) u92 92),Z2424,Z3614⟩,⟨Z924,Z1858,(R u56 Z2652 56),Z3791⟩⟩,⟨⟨⟨Z180,Z3970,Z180,Z180⟩,Z1182,(R Z2063 u120 120),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u76 Z488 76),Z4041,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1530,Z2361,Z3337⟩,⟨⟨Z706,Z4112,Z706,Z706⟩,Z1735,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3656⟩,⟨(R Z983 u91 91),(R u101 Z1894 101),Z2693,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3866,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1022,(R u101 (R Z1904 u69 69) 101),Z2700⟩,⟨⟨(R u76 Z185 76),Z3975,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u56 Z1202 56),(R u57 Z2080 57),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u76 Z497 76),Z4047,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1539,Z2368,Z3380⟩,⟨⟨(R Z720 u80 80),Z4117,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1753,Z2473,Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3896,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1066 85),(R u37 Z1959 37),(R Z2802 u120 120)⟩,⟨⟨(R Z296 u69 69),Z3994,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u28 Z1299 28),(R (R Z2193 u44 44) u59 59),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u76 Z542 76),(R Z4064 u91 91),(R u76 Z542 76),(R u76 Z542 76)⟩,Z1569,Z2386,Z3491⟩,⟨⟨(R Z774 u80 80),Z4135,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1788,(R Z2563 u58 58),Z3724⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3940,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1105 85),(R u101 Z1998 101),(R Z2856 u120 120)⟩,⟨⟨Z370,Z4013,Z370,Z370⟩,(R u28 Z1401 28),Z2252,(R Z3261 u125 125)⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z4081,(R (R (R u76 Z617 76) u80 80) u92 92),(R (R (R u76 Z617 76) u80 80) u92 92)⟩,Z1609,Z2409,Z3570⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4157,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1822,Z2630,Z3774⟩⟩,⟨⟨⟨Z148,Z3958,Z148,Z148⟩,(R u85 Z1156 85),Z2044,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z443 65),(R Z4029 u20 20),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1512,Z2270,Z3318⟩,⟨⟨(R Z670 u69 69),Z4100,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u37 (R u1 Z1678 1) 37),Z2429,Z3632⟩,⟨Z930,Z1866,Z2661,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1034,(R u37 Z1911 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z247,Z3980,Z247,Z247⟩,Z1216,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3095⟩,⟨⟨(R u76 Z501 76),(R Z4051 u91 91),(R u76 Z501 76),(R u76 Z501 76)⟩,Z1543,Z2372,Z3415⟩,⟨⟨Z730,Z4122,Z730,Z730⟩,Z1761,(R Z2484 u80 80),Z3680⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3901,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1970 37),(R u56 Z2812 56)⟩,⟨⟨Z308,Z3998,Z308,Z308⟩,(R Z1313 u58 58),Z2201,Z3231⟩,⟨⟨Z551,Z4068,Z551,Z551⟩,Z1582,Z2390,Z3517⟩,⟨⟨Z781,Z4140,Z781,Z781⟩,Z1799,(R Z2590 u113 113),Z3739⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3944,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1109 85),Z2011,(R u56 Z2866 56)⟩,⟨⟨Z391,(R Z4017 u20 20),Z391,Z391⟩,(R u21 Z1449 21),(R u76 Z2256 76),Z3294⟩,⟨⟨Z622,Z4085,Z622,Z622⟩,Z1636,Z2414,Z3578⟩,⟨⟨Z901,Z4161,Z901,Z901⟩,(R Z1843 u44 44),(R Z2643 u113 113),Z3780⟩⟩,⟨⟨⟨Z173,(R Z3963 u20 20),Z173,Z173⟩,(R u85 Z1166 85),Z2052,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z469,(R Z4034 u91 91),Z469,Z469⟩,Z1517,(R u101 Z2304 101),Z3325⟩,⟨⟨Z677,Z4104,Z677,Z677⟩,Z1723,Z2435,Z3644⟩,⟨Z954,Z1870,Z2677,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1040 u92 92),(R u101 Z1935 101),(R u56 Z2764 56)⟩,⟨⟨(R Z270 u5 5),Z3984,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1225,(R u122 Z2155 122),(R u57 Z3112 57)⟩,⟨⟨Z512,(R Z4055 u91 91),Z512,Z512⟩,Z1551,Z2376,Z3447⟩,⟨⟨Z747,Z4126,Z747,Z747⟩,Z1771,Z2511,Z3712⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3906,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1080 21),Z1983,Z2823⟩,⟨⟨Z334,Z4002,Z334,Z334⟩,(R u28 Z1344 28),(R (R Z2217 u105 105) u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u76 Z595 76),Z4072,(R u76 Z595 76),(R u76 Z595 76)⟩,Z1589,Z2395,Z3525⟩,⟨⟨Z792,Z4145,Z792,Z792⟩,Z1809,Z2610,Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3948,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1128,Z2022,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R Z404 u80 80),(R Z4021 u20 20),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u85 Z1481 85),Z2260,Z3302⟩,⟨⟨Z647,Z4089,Z647,Z647⟩,(R (R Z1655 u80 80) u92 92),Z2418,Z3594⟩,⟨Z920,Z1853,(R u56 Z2648 56),Z3786⟩⟩,⟨⟨⟨Z177,Z3967,Z177,Z177⟩,(R u85 Z1170 85),(R Z2060 u120 120),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z479,Z4038,Z479,Z479⟩,Z1521,Z2356,Z3331⟩,⟨⟨(R Z697 u46 46),Z4108,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1728,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3652⟩,⟨Z968,(R u101 Z1890 101),Z2687,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1061 85),(R u101 Z1939 101),(R u56 Z2768 56)⟩,⟨⟨Z288,Z3988,Z288,Z288⟩,(R u57 Z1248 57),(R Z2165 u105 105),Z3167⟩,⟨⟨Z531,(R Z4059 u91 91),Z531,Z531⟩,Z1560,Z2381,Z3463⟩,⟨⟨Z767,Z4131,Z767,Z767⟩,Z1782,Z2551,Z3718⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3913,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1085 21),(R u101 Z1988 101),Z2850⟩,⟨⟨Z346,Z4007,Z346,Z346⟩,Z1358,(R Z2221 u123 123),Z3247⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4077,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,(R Z1601 u91 91),Z2401,Z3551⟩,⟨⟨Z830,Z4151,Z830,Z830⟩,Z1817,(R Z2618 u59 59),Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3952,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1133 21),Z2029,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u1 Z411 1),(R Z4025 u20 20),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1504,Z2266,(R Z3311 u120 120)⟩,⟨⟨Z656,Z4094,Z656,Z656⟩,Z1659,Z2425,Z3615⟩,⟨Z925,Z1861,(R u56 Z2653 56),Z3823⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3971,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u56 Z1191 56),(R u57 Z2067 57),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u76 Z489 76),Z4042,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1532,Z2362,Z3339⟩,⟨⟨Z715,Z4113,Z715,Z715⟩,Z1737,Z2464,Z3658⟩,⟨(R Z988 u91 91),(R u101 Z1895 101),(R Z2694 u120 120),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1025,Z1905,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z186,Z3976,Z186,Z186⟩,(R Z1203 u20 20),Z2117,(R u122 Z3089 122)⟩,⟨⟨(R u76 Z498 76),Z4048,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1540,Z2369,Z3405⟩,⟨⟨(R Z721 u80 80),Z4118,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1754,Z2475,Z3666⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3897,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1068 85),(R u37 Z1960 37),(R Z2803 u120 120)⟩,⟨⟨(R Z298 u69 69),Z3995,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u28 Z1300 28),(R (R Z2194 u44 44) u59 59),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u76 Z543 76),Z4065,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1570,Z2387,Z3495⟩,⟨⟨(R Z775 u80 80),Z4136,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1791,(R Z2565 u58 58),Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3941,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1106 85),(R u101 Z1999 101),(R u56 Z2860 56)⟩,⟨⟨Z383,Z4014,Z383,Z383⟩,(R u28 Z1407 28),(R u76 Z2253 76),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z618,Z4082,Z618,Z618⟩,(R u28 Z1617 28),Z2411,Z3574⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4158,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1839 u44 44),Z2639,Z3775⟩⟩,⟨⟨⟨Z154,Z3959,Z154,Z154⟩,(R u85 Z1157 85),Z2046,(R u57 Z2927 57)⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R Z4031 u20 20),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1513,Z2276,Z3319⟩,⟨⟨Z671,Z4101,Z671,Z671⟩,(R u101 (R u65 Z1692 65) 101),Z2430,Z3635⟩,⟨Z932,Z1867,(R u56 Z2664 56),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1036 u92 92),(R u101 Z1932 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z258,(R Z3981 u20 20),Z258,Z258⟩,Z1219,(R (R Z2141 u44 44) u58 58),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z502,(R Z4052 u91 91),Z502,Z502⟩,Z1544,Z2373,Z3424⟩,⟨⟨Z731,Z4123,Z731,Z731⟩,Z1763,(R Z2486 u80 80),Z3707⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3902 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1076,(R u37 Z1971 37),(R u56 Z2813 56)⟩,⟨⟨Z309,Z3999,Z309,Z309⟩,Z1331,Z2203,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z556,Z4069,Z556,Z556⟩,Z1583,Z2391,Z3519⟩,⟨⟨Z786,Z4141,Z786,Z786⟩,Z1800,Z2594,Z3752⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3945 u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1110 85),Z2016,(R u56 Z2871 56)⟩,⟨⟨(R Z400 u80 80),(R (R Z4018 u20 20) u91 91),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u21 Z1456 21),Z2257,Z3296⟩,⟨⟨(R Z639 u5 5),Z4086,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1641,Z2415,Z3579⟩,⟨⟨Z903,Z4165,Z903,Z903⟩,(R Z1844 u44 44),(R (R Z2644 u113 113) u123 123),Z3782⟩⟩,⟨⟨⟨Z174,Z3964,Z174,Z174⟩,(R u85 Z1167 85),Z2055,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z476,Z4035,Z476,Z476⟩,Z1518,(R u101 Z2311 101),Z3327⟩,⟨⟨Z683,Z4105,Z683,Z683⟩,Z1724,Z2444,Z3645⟩,⟨Z955,(R u37 Z1873 37),Z2681,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1041 u92 92),(R u101 Z1936 101),(R u56 Z2765 56)⟩,⟨⟨Z284,(R Z3985 u91 91),Z284,Z284⟩,(R Z1231 u120 120),(R u122 Z2159 122),(R u57 Z3117 57)⟩,⟨⟨Z528,(R Z4056 u91 91),Z528,Z528⟩,Z1553,Z2378,Z3454⟩,⟨⟨Z749,Z4127,Z749,Z749⟩,Z1773,Z2541,Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3907,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1081 21),(R u101 Z1985 101),Z2824⟩,⟨⟨Z335,Z4003,Z335,Z335⟩,(R u28 Z1347 28),(R Z2218 u105 105),(R Z3237 u59 59)⟩,⟨⟨(R u76 Z600 76),Z4073,(R u76 Z600 76),(R u76 Z600 76)⟩,Z1595,Z2398,Z3530⟩,⟨⟨Z793,Z4146,Z793,Z793⟩,Z1811,Z2613,Z3760⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3949,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1129,(R u56 Z2023 56),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R Z405 u80 80),(R Z4022 u20 20),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u85 Z1487 85),(R u76 Z2262 76),Z3303⟩,⟨⟨Z648,Z4090,Z648,Z648⟩,(R Z1656 u80 80),Z2420,Z3598⟩,⟨Z922,Z1854,Z2649,Z3787⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3968,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1171 85),(R Z2061 u120 120),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R Z480 u12 12),Z4039,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1527,Z2358,Z3333⟩,⟨⟨Z702,Z4109,Z702,Z702⟩,Z1729,(R (R Z2459 u46 46) u64 64),Z3653⟩,⟨Z969,(R u101 Z1891 101),Z2688,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1062 85),(R u101 Z1940 101),Z2770⟩,⟨⟨Z290,Z3991,Z290,Z290⟩,(R u57 Z1251 57),Z2170,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z532,(R Z4060 u91 91),Z532,Z532⟩,Z1562,Z2382,Z3467⟩,⟨⟨(R Z771 u80 80),Z4132,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1783,Z2553,Z3719⟩⟩,⟨⟨⟨Z87,Z3915,Z87,Z87⟩,Z1102,(R u101 Z1995 101),Z2852⟩,⟨⟨(R Z349 u69 69),Z4008,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1367 u59 59),(R (R Z2222 u105 105) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z4078,(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,(R Z1605 u91 91),Z2402,Z3566⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4152,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1818,(R Z2619 u59 59),Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3953,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1140 21),(R u56 Z2030 56),(R u57 Z2923 57)⟩,⟨⟨Z429,(R Z4026 u20 20),Z429,Z429⟩,Z1506,(R u76 Z2267 76),(R Z3314 u120 120)⟩,⟨⟨(R Z666 u69 69),Z4097,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u37 (R u1 Z1666 1) 37),Z2426,Z3618⟩,⟨Z926,Z1863,Z2655,Z3825⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3972,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u56 Z1192 56),(R u57 Z2070 57),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z491,Z4043,Z491,Z491⟩,Z1533,Z2365,Z3341⟩,⟨⟨Z716,Z4114,Z716,Z716⟩,Z1749,Z2467,Z3660⟩,⟨Z1016,(R u101 Z1896 101),(R Z2695 u120 120),Z3862⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
