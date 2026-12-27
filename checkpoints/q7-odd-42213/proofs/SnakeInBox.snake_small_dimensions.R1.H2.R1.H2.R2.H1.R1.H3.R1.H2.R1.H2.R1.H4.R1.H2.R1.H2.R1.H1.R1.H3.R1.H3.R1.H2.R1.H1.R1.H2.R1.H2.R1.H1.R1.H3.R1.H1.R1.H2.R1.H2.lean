import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2514247 : Store4 := (node (node (node (node (node (lf 1106053) (lf 6510338127) (lf 1106053) (lf 1106053)) (node (lf 120407060603027) (lf 136905574121688) (lf 120407060603027) (lf 120407060603027)) (node (lf 1556646) (lf 14362591262) (lf 1556646) (lf 1556646)) (lf 16040730831)) (node (node (lf 13356032135) (lf 15906709701) (lf 13356032135) (lf 13356032135)) (node (lf 11611218085) (lf 3449251) (lf 11611218085) (lf 11611218085)) (node (lf 12684992669) (lf 138549740404776) (lf 12684992669) (lf 12684992669)) (lf 14430134419)) (node (node (lf 12013707411) (lf 136904835915945) (lf 12013707411) (lf 12013707411)) (node (lf 1433773) (lf 3514795) (lf 1433773) (lf 1433773)) (node (lf 1630403) (lf 14363033684) (lf 1630403) (lf 1630403)) (lf 119311441764553)) (node (node (lf 99516071190661) (lf 2007219) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879702697) (lf 14362542104) (lf 11879702697) (lf 11879702697)) (node (lf 1646665) (lf 2031846) (lf 1646665) (lf 1646665)) (lf 14832853147))) (node (node (node (lf 1597575) (lf 123710025162911) (lf 1597575) (lf 1597575)) (node (lf 846763051944411276) (lf 2072701) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16845873339) (lf 98967321215016) (lf 16845873339) (lf 16845873339)) (lf 13893165199)) (node (node (lf 84122371432581) (lf 1099008066618687652) (lf 84122371432581) (lf 84122371432581)) (node (lf 12148056197) (lf 3326265) (lf 12148056197) (lf 12148056197)) (node (lf 139100905906333) (lf 123157382692916) (lf 139100905906333) (lf 139100905906333)) (lf 186923151433748)) (node (node (lf 29139004497941) (lf 1941739) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 3416479) (lf 11879686309) (lf 11879686309)) (node (lf 14295834821) (lf 16644735060) (lf 14295834821) (lf 14295834821)) (lf 123709622509721)) (node (node (lf 117108525670533) (lf 1126034062429536434) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482931) (lf 10201464856) (lf 1482931) (lf 1482931)) (node (lf 8560262142083443769480) (lf 16913358972) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 53332555817045))) (node (node (node (lf 9463472261) (lf 1008928926708908190) (lf 9463472261) (lf 9463472261)) (node (lf 104464276209806) (lf 9445872513899808129212) (lf 104464276209806) (lf 104464276209806)) (node (lf 68723570810909) (lf 116559507521576) (lf 68723570810909) (lf 68723570810909)) (lf 53331750395977)) (node (node (lf 9887797121270329483268) (lf 1071984270166999238) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 15503532199) (lf 3424585) (lf 15503532199) (lf 15503532199)) (node (lf 1564831) (lf 138550545711156) (lf 1564831) (lf 1564831)) (lf 9002984002601856041108)) (node (node (lf 86321931657363) (lf 1941613) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218149) (lf 92368640737296) (lf 15906218149) (lf 15906218149)) (node (lf 1630279) (lf 1753200) (lf 1630279) (lf 1630279)) (lf 123709622493337)) (node (node (lf 1253401) (lf 16712114357) (lf 1253401) (lf 1253401)) (node (lf 4094074901) (lf 98966515908636) (lf 4094074901) (lf 4094074901)) (lf 1925325) (lf 68725987057693))) (node (node (node (lf 13221798021) (lf 1585320401457348640) (lf 13221798021) (lf 13221798021)) (node (lf 53328528793617) (lf 17249050849) (lf 53328528793617) (lf 53328528793617)) (node (lf 103916399665309) (lf 11275165736) (lf 103916399665309) (lf 103916399665309)) (lf 123709085556881)) (node (node (lf 927837191354310790) (lf 16712016103) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1384489) (lf 3424597) (lf 1384489) (lf 1384489)) (node (lf 17181425852) (lf 14362935368) (lf 17181425852) (lf 17181425852)) (lf 122060287959250)) (node (node (lf 117110136283283) (lf 131407344877774) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226791) (lf 92369177608216) (lf 12819226791) (lf 12819226791)) (node (lf 127008023109831) (lf 15033303136) (lf 127008023109831) (lf 127008023109831)) (lf 136904298930329)) (node (node (lf 14496768148) (lf 2007221) (lf 14496768148) (lf 14496768148)) (node (lf 1098977826827436180) (lf 10469900316) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1053962173398220994) (lf 139103053717661)))) (node (node (node (node (lf 1204357) (lf 6510338079) (lf 1204357) (lf 1204357)) (node (lf 981886983952621714) (lf 140754200363224) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12752142502) (lf 15436333086) (lf 12752142502) (lf 12752142502)) (lf 14027448463)) (node (node (lf 84122371432583) (lf 1099008067021586628) (lf 84122371432583) (lf 84122371432583)) (node (lf 11342749829) (lf 3178765) (lf 11342749829) (lf 11342749829)) (node (lf 16980091053) (lf 109963242962996) (lf 16980091053) (lf 16980091053)) (lf 8043744303020015894674)) (node (node (lf 14161191059) (lf 16712016073) (lf 14161191059) (lf 14161191059)) (node (lf 1532077) (lf 3449251) (lf 1532077) (lf 1532077)) (node (lf 1728707) (lf 15436775508) (lf 1728707) (lf 1728707)) (lf 136903762043093)) (node (node (lf 117108257235077) (lf 2056371) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702673) (lf 123155503644696) (lf 11879702673) (lf 11879702673)) (node (lf 12101532530700077023300) (lf 16913318012) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 16846151899))) (node (node (node (lf 1597587) (lf 122610245099679) (lf 1597587) (lf 1597587)) (node (lf 990895282651873420) (lf 208915598770268) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16845889723) (lf 11274838056) (lf 16845889723) (lf 16845889723)) (lf 16040845519)) (node (node (lf 92919001325701) (lf 128108608413863) (lf 92919001325701) (lf 92919001325701)) (node (lf 810742502202318980) (lf 3350935) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1564859) (lf 15436513332) (lf 1564859) (lf 1564859)) (lf 9003002018649834406084)) (node (node (lf 46731190542357) (lf 1958123) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906250925) (lf 3441021) (lf 15906250925) (lf 15906250925)) (node (lf 14295867589) (lf 15034138720) (lf 14295867589) (lf 14295867589)) (lf 136903762043081)) (node (node (lf 117110136283269) (lf 16980582645) (lf 117110136283269) (lf 117110136283269)) (node (lf 1532083) (lf 16644243480) (lf 1532083) (lf 1532083)) (node (lf 12175328519692063703106) (lf 2031728) (lf 12175328519692063703106) (lf 12175328519692063703106)) (lf 53332555767885))) (node (node (node (lf 10000343173) (lf 1843297) (lf 10000343173) (lf 10000343173)) (node (lf 122058542669966) (lf 9335178535360133824700) (lf 122058542669966) (lf 122058542669966)) (node (lf 12685107381) (lf 14362673192) (lf 12685107381) (lf 12685107381)) (lf 62128917192781)) (node (node (lf 95118293082253) (lf 1071984270166999206) (lf 95118293082253) (lf 95118293082253)) (node (lf 15503581351) (lf 3162443) (lf 15503581351) (lf 15503581351)) (node (lf 12819226783) (lf 1884355) (lf 12819226783) (lf 12819226783)) (lf 9003002017000365523092)) (node (node (lf 99516071190675) (lf 16980484269) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218125) (lf 16644177936) (lf 15906218125) (lf 15906218125)) (node (lf 127007486189767) (lf 2031830) (lf 127007486189767) (lf 127007486189767)) (lf 136903762026697)) (node (node (lf 2214797333) (lf 2072821) (lf 2214797333) (lf 2214797333)) (node (lf 1387141674136010772) (lf 116558702215196) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 1695939) (lf 68725718556701))) (node (node (node (lf 11208302727) (lf 1585320401457250336) (lf 11208302727) (lf 11208302727)) (node (lf 53328528777241) (lf 17249018081) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100906021021) (lf 15771959336) (lf 139100906021021) (lf 139100906021021)) (lf 14430150867)) (node (node (lf 792713258540826760) (lf 15638257865) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 792726454291169416) (lf 3408225) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 17181425840) (lf 15436677192) (lf 17181425840) (lf 17181425840)) (lf 118761685926086)) (node (node (lf 86321931657349) (lf 131407344681134) (lf 86321931657349) (lf 86321931657349)) (node (lf 11745419407) (lf 98966247473176) (lf 11745419407) (lf 11745419407)) (node (lf 127008023044231) (lf 16644833376) (lf 127008023044231) (lf 127008023044231)) (lf 136903761928345)) (node (node (lf 14496768136) (lf 1153058410180968664) (lf 14496768136) (lf 14496768136)) (node (lf 12752142502) (lf 16644276252) (lf 12752142502) (lf 12752142502)) (lf 14832771277) (lf 139103053652125)))) (node (node (node (node (lf 1597573) (lf 123710025195735) (lf 1597573) (lf 1597573)) (node (lf 1286173) (lf 16980598971) (lf 1286173) (lf 1286173)) (node (lf 3557105689) (lf 10604118046) (lf 3557105689) (lf 3557105689)) (lf 14966972615)) (node (node (lf 92919001325703) (lf 1099008067021586596) (lf 92919001325703) (lf 92919001325703)) (node (lf 12148121765) (lf 3522845) (lf 12148121765) (lf 12148121765)) (node (lf 16980091037) (lf 116560312827956) (lf 16980091037) (lf 16980091037)) (lf 1744981)) (node (node (lf 945853788618653843) (lf 16712016041) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 128655344124076) (lf 3187075) (lf 128655344124076) (lf 128655344124076)) (node (lf 1859779) (lf 15772319828) (lf 1859779) (lf 1859779)) (lf 119311441764505)) (node (node (lf 117110136316053) (lf 1859763) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686313) (lf 15436283928) (lf 11879686313) (lf 11879686313)) (node (lf 119310502125765) (lf 917611) (lf 119310502125765) (lf 119310502125765)) (lf 14967070875))) (node (node (node (lf 106662426886276) (lf 122609976598687) (lf 106662426886276) (lf 106662426886276)) (node (lf 990895282651824268) (lf 208915598639164) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 9224227824150620029082) (lf 13087604776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 14966972559)) (node (node (lf 110512261243017) (lf 127008828350631) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745435815) (lf 3547567) (lf 11745435815) (lf 11745435815)) (node (lf 12819325087) (lf 12080513076) (lf 12819325087) (lf 12819325087)) (lf 8117540287063797563540)) (node (node (lf 46732801155093) (lf 1925347) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992677) (lf 3506557) (lf 12684992677) (lf 12684992677)) (node (lf 14295801989) (lf 1884374) (lf 14295801989) (lf 14295801989)) (lf 119311441666201)) (node (node (lf 6641530511650192507012) (lf 2040053) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466515) (lf 138548666662936) (lf 1466515) (lf 1466515)) (node (lf 1695949) (lf 16912449648) (lf 1695949) (lf 1695949)) (lf 68725987057749))) (node (node (node (lf 13221568645) (lf 1585320401457348688) (lf 13221568645) (lf 13221568645)) (node (lf 53328528793629) (lf 9445872510601273245884) (lf 53328528793629) (lf 53328528793629)) (node (lf 12685107357) (lf 123156577386536) (lf 12685107357) (lf 12685107357)) (lf 62128917192777)) (node (node (lf 112711552868493) (lf 1044962122311188646) (lf 112711552868493) (lf 112711552868493)) (node (lf 15503515783) (lf 3342667) (lf 15503515783) (lf 15503515783)) (node (lf 17248542909) (lf 917571) (lf 17248542909) (lf 17248542909)) (lf 9003002018649834291348)) (node (node (lf 117108257235091) (lf 1135037413930401964) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702695) (lf 85772107743256) (lf 11879702695) (lf 11879702695)) (node (lf 127008023060679) (lf 16913186940) (lf 127008023060679) (lf 127008023060679)) (lf 136903762026649)) (node (node (lf 119307280490633) (lf 16980549845) (lf 119307280490633) (lf 119307280490633)) (node (lf 1098981675319574692) (lf 14362574876) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1794255) (lf 139103053766869))) (node (node (node (lf 13355786375) (lf 1585320401323032608) (lf 13355786375) (lf 13355786375)) (node (lf 53328528777233) (lf 141304157634784) (lf 53328528777233) (lf 53328528777233)) (node (lf 12685058221) (lf 11275206696) (lf 12685058221) (lf 12685058221)) (lf 14295916691)) (node (node (lf 936845489248256140) (lf 15638257833) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1044931881915957412) (lf 3440993) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 17181409456) (lf 13422690376) (lf 17181409456) (lf 17181409456)) (lf 122060287959238)) (node (node (lf 99516339658901) (lf 2056437) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452263) (lf 109961363914776) (lf 16040452263) (lf 16040452263)) (node (lf 7896134315035445444742) (lf 1925350) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8265118743802991411352)) (node (node (lf 118757524668552) (lf 140754200461544) (lf 118757524668552) (lf 118757524668552)) (node (lf 1556658) (lf 92369580261406) (lf 1556658) (lf 1556658)) (lf 14832738501) (lf 1826911)))) (node (node (node (node (lf 1204359) (lf 123710025162959) (lf 1204359) (lf 1204359)) (node (lf 85837127663781805736230924) (lf 1135045110511911098) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 171527303921688) (lf 16644292638) (lf 171527303921688) (lf 171527303921688)) (lf 16040714439)) (node (node (lf 110511187370119) (lf 1099005867595432100) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611185285) (lf 3424565) (lf 11611185285) (lf 11611185285)) (node (lf 103915996946589) (lf 14362771508) (lf 103915996946589) (lf 103915996946589)) (lf 186923151433796)) (node (node (lf 1220629) (lf 136904835670185) (lf 1220629) (lf 1220629)) (node (lf 3020201997) (lf 3391869) (lf 3020201997) (lf 3020201997)) (node (lf 1613893) (lf 14227996756) (lf 1613893) (lf 1613893)) (lf 136904298930391)) (node (node (lf 99516339626117) (lf 1728691) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879686289) (lf 15771828248) (lf 11879686289) (lf 11879686289)) (node (lf 8560262142083443769540) (lf 2031851) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1810525))) (node (node (node (lf 2483134469) (lf 1008928926708973774) (lf 2483134469) (lf 2483134469)) (node (lf 1302559) (lf 9445872513900345000124) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 109962437656616) (lf 1548349) (lf 1548349)) (lf 62128917192783)) (node (node (lf 7379454313395251101828) (lf 131407143297191) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11342766215) (lf 3408201) (lf 11342766215) (lf 11342766215)) (node (lf 1564847) (lf 16644472884) (lf 1564847) (lf 1564847)) (lf 9003002018649834406036)) (node (node (lf 46732801187861) (lf 2056427) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611185293) (lf 3539325) (lf 11611185293) (lf 11611185293)) (node (lf 7822338331541218279556) (lf 1925334) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 136903762043033)) (node (node (lf 7822230220957683957892) (lf 16712114389) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 92369446043676) (lf 1482805) (lf 1482805)) (node (lf 1794253) (lf 16913465468) (lf 1794253) (lf 1794253)) (lf 53332555767837))) (node (node (node (lf 13221666949) (lf 12986944728738600452128) (lf 13221666949) (lf 13221666949)) (node (lf 53328528793625) (lf 17249050873) (lf 53328528793625) (lf 53328528793625)) (node (lf 16980091067) (lf 15436415016) (lf 16980091067) (lf 16980091067)) (lf 53331750363153)) (node (node (lf 927837190414786694) (lf 62129453998121) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1035923583082487942) (lf 3391829) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12752224432) (lf 2031811) (lf 12752224432) (lf 12752224432)) (lf 119311441748167)) (node (node (lf 99516339626131) (lf 131407143362735) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 86871619387416) (lf 16040468655) (lf 16040468655)) (node (lf 127007083520135) (lf 15436873824) (lf 127007083520135) (lf 127007083520135)) (lf 136904298930377)) (node (node (lf 10268868744) (lf 2007253) (lf 10268868744) (lf 10268868744)) (node (lf 1098981675319574676) (lf 15436316700) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1925327) (lf 139103053717709))) (node (node (node (lf 13355835527) (lf 1892579) (lf 13355835527) (lf 13355835527)) (node (lf 53328528744465) (lf 3416479) (lf 53328528744465) (lf 53328528744465)) (node (lf 16980091061) (lf 16644374568) (lf 16980091061) (lf 16980091061)) (lf 14698602707)) (node (node (lf 936845489248239752) (lf 136904835915977) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 8560081976655523119240) (lf 3490145) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1614019) (lf 16644636744) (lf 1614019) (lf 1614019)) (lf 122060220809414)) (node (node (lf 117108525703317) (lf 2007251) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040583343) (lf 116558433779736) (lf 16040583343) (lf 16040583343)) (node (lf 8486430125394151096454) (lf 1884272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 14967087323)) (node (node (lf 102815008792731) (lf 140754200461528) (lf 102815008792731) (lf 102815008792731)) (node (lf 1458342) (lf 98966650126366) (lf 1458342) (lf 1458342)) (lf 14966989007) (lf 6510338139)))))
set_option maxRecDepth 65536 in
private def p2514247 : Prog := (q (q (q (q (q (q (q (q (w 0x2221b8c0e901f9 0xa42067c0cd019e 0xb1a12ec29504ba 0xa5615d82918592) (w 0x37408143738516 0xdd613282328207 0x6b60da825f0359 0x4b609681330189)) (q (w 0xada099c2470505 0x97e15d81b58592 0xae2141c0b10469 0x39406242b78586) (w 0x9c413583308593 0x9ac13a834886ef 0xde605780fe84eb 0x31202cc0590019))) (q (q (w 0x3a407b4285850a 0xdf619b800c86f7 0xdfe0e681db06a5 0xdfc19f81cf0671) (w 0xe06056810086ff 0x4f21c1c26701fd 0x54c19c4385824a 0x1ac02c415382b2)) (q (w 0x1ae0f8828c80b3 0x8921c3c26f0501 0x8ac140438984a2 0xe3613682808717) (w 0xe3e06c80d5026d 0x2440c281e5041d 0x74c14040918126 0xe2a1c8c26f041f)))) (q (q (q (w 0x51c111438b84de 0xac4145816304a2 0xe4e14f82a1058e 0x88c11380d104a9) (w 0xe2c0e182e0872b 0x3f408582868717 0x8521cbc0ed04d2 0xa54146437386e6)) (q (w 0xe521ccc21d052b 0x3a407c439b829a 0x46c09480c481f3 0x19c02b800c8237) (w 0x29c1c4405781ee 0x51c053822680cf 0xb1c14f82af02c6 0x3406280670516))) (q (q (w 0x5440a080ed01d6 0xe4c15e406785ce 0xb5c10182150576 0x54403380fd0262) (w 0xba40ca82ed03da 0x8417482370166 0xe2c16f822d0456 0x9b414b80b105b2)) (q (w 0x29e07580c480cf 0x19c16e815505c1 0x7bc02781a880cf 0x19c115827c8253) (w 0x9b413e406784da 0x97c10c42af8456 0xb9e0ca821c84bf 0x9ea14ac2950431))))) (q (q (q (q (w 0xc4213dc26f0386 0xe2619280b1020a 0x4f409d81210259 0x12e02582f08717) (w 0xa3215bc2b70595 0xa9e15382a10596 0x51c178c26d0445 0x944178439384a2)) (q (w 0x2cc05380fc873b 0x5bc0b88396873f 0x89400c800d029e 0x3a407a439785e2) (w 0x3ac08582688743 0x42e05980c5073e 0xa040db826d072d 0xa2c128814104da))) (q (q (w 0x69c15c82a10596 0xa24116822b0042 0x42a144c1a502aa 0xa0412480d1036e) (w 0x51c13682f1044e 0x7b4116822b0512 0xa8605283a08513 0x42e1b8810b026a)) (q (w 0x312089c1130189 0x9f208cc1270232 0x1340254127852e 0x4d612982928097) (w 0x49e135822b024d 0xa04085c1b70215 0x414198837704fa 0x8b411580b10642)))) (q (q (q (w 0x19c144812706d2 0x3a408c8056836f 0x4660db835480af 0xdc202bc0b300ad) (w 0x86410183010262 0x9b402b82f50136 0x2c41898105064e 0x7b401081410576)) (q (w 0x19c0db834f0232 0xa2c0b2839c80af 0x84c136828103ba 0x6dc0d2822d0456) (w 0xa7c163811903da 0xd4202bc12700ae 0x2a40064119832a 0xa02054c269033a))) (q (q (w 0x42405441278386 0x74c0ae8177018a 0xa0407b80cd0386 0x16405980e901f2) (w 0x8b411580210282 0x42c1a0405984e2 0x8ac1408345045a 0x15c02c82af04e2)) (q (w 0x19c02b838900b3 0x2a6019803c80af 0x3360ac811902a5 0x24207bc0e70079) (w 0x5340d640918262 0x674076826881f3 0x56402c83268213 0x2c40ac831280b3)))))) (q (q (q (q (q (w 0x1660338059020a 0x9bc0a0812702b9 0x84115805700b2 0x8ac02b826f041e) (w 0x9f414b835480af 0x73c1c6405984da 0x16602b822b00b2 0xa02033c1d5070d)) (q (w 0x25414a410b839e 0x62404841198222 0x73c0ed830102ba 0x8ac01081410502) (w 0x24613680570426 0x58a0a9c19b0371 0xb34158828b0726 0xafc15e82c10586))) (q (q (w 0xd440668237042a 0xd0419c831303da 0x19c14081db02ba 0x840a081510162) (w 0x9b402b822d0456 0x42c048820300b2 0x15e13680570456 0xa3202cc11d0225)) (q (w 0x9bc0934067856e 0x33606d80388123 0x9b40eb82430501 0x476082832a8227) (w 0x49e02c82a10189 0x4740a8c0e901fd 0x58e0e3827e823b 0x19e0f980670351)))) (q (q (q (w 0x4bc052c0a50189 0x54419741658256 0x8e410f823482ef 0x67614d81628313) (w 0x41408e818902ed 0x5de0ce8326823b 0xdc406c812b024d 0xa6c0b1834f033b)) (q (w 0x4141368177035b 0x6840dd41b7823a 0x6761b3819c83a7 0x6dc1978279065e) (w 0x9f208ec11d020a 0x48406241b78472 0x9b40db41d7822a 0x542115c29b041f))) (q (q (w 0x49a0d6c271035a 0x3a407d812b025e 0x3d409580a4824f 0x49c059805906e2) (w 0x2960d6836701d2 0x29207ac02101fd 0x4bc1b840a584f2 0x9e409380b7045b)) (q (w 0x29407480f506ce 0x96a052c1ad0172 0x29408e4127830e 0x476136827e814b) (w 0x5dc082826d065d 0x29608280a5065e 0x2da0bbc21f0465 0x3fc07e80f501b2))))) (q (q (q (q (w 0x35408040d98376 0xa6c0ec811c81ab 0x61e05282e5023b 0x4e03d801300f1) (w 0x4b20d6c2390719 0x76609c813d01ce 0x4320c3c22b030d 0x3d4006407f80fe)) (q (w 0x10e0dc81bd0086 0x8d207ac19d02a1 0x54113410d803a 0x676065822882a3) (w 0x3d613c818701e9 0x24a0abc15702d1 0x35409d40db81b6 0x3ac07e40d5825e))) (q (q (w 0x8ae00d800c830f 0x8de09181170189 0x3b40dd801d0019 0x4c115428984ce) (w 0x66407b422b80f6 0x3340aa802f006a 0x3140e980b702f2 0x8ac00d8205040e)) (q (w 0x10c098812b025e 0x4c14480fd01fe 0xd4c0e4807900f6 0x47405c8367066e) (w 0x2e613681628087 0xcbc066c10505d5 0x10c05282da81ef 0x2e417040a581ea)))) (q (q (q (w 0x3dc05281050536 0xa1a021c0f50086 0x92c12c40a5849e 0x3de0a0815e81eb) (w 0x68a0aec14102b9 0x4fc0a7415f8286 0x58e125825a829f 0xe820d1c24904a9)) (q (w 0x92c093420784e2 0x8ae13b839a824f 0x5aa08cc1f10231 0xad40b5424b8566) (w 0x93e15682a482d7 0xaa2125c2c50495 0x5cc00642558556 0x50e0a1800c82e7))) (q (q (w 0x3209fc13f0019 0x51400641418282 0x966186800c828b 0x5e2006c3330019) (w 0x140bc400b8016 0x260048178800b 0xdf20bcc39f0201 0xd9c00280090016)) (q (w 0x154031825884b7 0x4ee097813a850f 0x97414780cb0509 0x39c07180c4850b) (w 0x63c0c9816a81c7 0xd9c07182d2831f 0x7ac100816a8327 0x5ae0c7821d0436))))))) (q (q (q (q (q (q (w 0x8620c7c13101f9 0x6a20f4c1e903fe 0x8640f5c2bb036a 0x5ae0f4816a8437) (w 0x7a6106820b04b5 0x6ca106c1550461 0x6409f41b38336 0xa2e0cd81ba8513)) (q (w 0x6ba147c2030529 0x6ea14fc19b0386 0x540b342a582b6 0x6840a1416782d2) (w 0x5a60aa81d28287 0xa1a0e9c01b04b1 0x1e403d81bb003a 0x47418f42878336))) (q (q (w 0xc4c14d80b8823b 0x40407681d28173 0x4320e9c01301fa 0xa1c189410d8036) (w 0x9fe14b827e850f 0x462154c26701f9 0x74c03d41198406 0x37411780b683a7)) (q (w 0x9ac13f422f8042 0xa54078821a84ff 0x14412c42ab83da 0x1e400982d10046) (w 0xaac177809900f6 0x80c14383110232 0x9fc190813105fa 0xc7c0e9811d062a)))) (q (q (q (w 0x9fe121838c83a7 0x1e2143c3830375 0x1760e9830900ba 0x6e4155c18501ed) (w 0xabe0d081bb055b 0x962158c02300f5 0xac403c806100a6 0xc82029c09d05a2)) (q (w 0x186087811f051a 0x6a4030804706f5 0x5ac15d81b50522 0xc740f783190616) (w 0x954188827100a6 0x174177831f020e 0xc2408e831500e2 0x19403c405383a6))) (q (q (w 0x14e0e9830900a6 0xc4a02ec0cb0525 0x14e029831f039e 0xbf2030c0e7026d) (w 0x48409b40658406 0x32e0db8316813b 0x41e11880570465 0xa602d802900ed)) (q (w 0x47611c821f05e1 0x622081c0df0205 0x38c1c5411f816a 0x59407e4115822a) (w 0x43c18d80e9040e 0x3a618f8309052a 0xc4c0b2c1c30359 0xc5c0b2831082d7))))) (q (q (q (q (w 0x3c40d4831302cb 0x6d418f829501d2 0x32a074c2190576 0x3a4190826b052e) (w 0x9b406540e9863e 0xc840f681648197 0xc7c18980cb052e 0x5ac18b40cb81d2)) (q (w 0x3c60cd81aa81d3 0xa02074c0e9063d 0xc3c0b2c2430396 0xc4c0f58215032a) (w 0xc420b5c26d03da 0xc8418e816b01d2 0x32c039831f052e 0x762039c05305b2))) (q (q (w 0x26c1778073022a 0x25c17e809f05a2 0xc6c02982d90196 0x1ce071813680a7) (w 0x99c01081bf0625 0x860fe80fd0202 0x2da032c13100c9 0x99c0df805701b6)) (q (w 0x80c17e80fd0202 0x7f403280210626 0xc52010c31f00a6 0x8618f80210172) (w 0x14e136821f04d1 0x1960d58017035d 0x972018c2a30061 0x6140dd409f824a)))) (q (q (q (w 0x67c0dc40b98372 0x36e0e281528197 0x3fa074c14901e1 0x9c03d40f181da) (w 0x45605880fe804f 0x6e00d801d050d 0x1ea0a4c16f0421 0x76c13f401b8036)) (q (w 0x5ae0e6807a82a7 0x50a022c0810089 0x2060de81b902b6 0xb220a1c0d702c5) (w 0x25412f416f81c2 0x2aa0cfc1ef0252 0x9dc07441a98032 0x1ae088806a81d3))) (q (q (w 0xdc0ac818d037d 0x6f60978380806f 0x86a0e9c0b302ed 0x9f20ecc1ef012a) (w 0x87c10641db848a 0x3ee07580fa840f 0x53a03fc0eb00fd 0x9bc14f40198032)) (q (w 0x3a60e080e8841b 0xaba0b4c1cd02d1 0x74403e41c1800e 0xbac0e2835280fb) (w 0x70c0ea82e08433 0x73c16f41d58432 0x91401042198682 0x14402d837c84ab)))))) (q (q (q (q (q (w 0x81e11d820680b7 0xbca10cc1d50431 0x29a024c04d0092 0x29e08080fd015a) (w 0x5c411180190449 0x59200cc24d0492 0x24400c416584da 0x18c03e401984da)) (q (w 0xb6016816a80fb 0x88a00cc1650031 0x82048c2250352 0x15403c416b8086) (w 0x8e400c834e82e3 0x4c040401986ba 0x88e13381be8353 0x8d200cc01906cd))) (q (q (w 0x4bc0624249816a 0x93600c80fd0256 0x4b2062c0190189 0x64115412d8032) (w 0x5e600c81788457 0xe5208dc0190235 0x6402c42598032 0x75e00c81d680b3)) (q (w 0x1211bc019046d 0x6414240058032 0x38e00c80e284bb 0x2a004c0190011) (w 0x64039400b8032 0x5be00c816e80e7 0x5ba00cc019014d 0x29e09e81390256)))) (q (q (q (w 0x45c11b816f0275 0x13c16d40a7814e 0x272025c04b05aa 0x4ac062409d81ca) (w 0x61c0624117825e 0x4f609382328277 0xdd414180df024d 0x3fc13281010482)) (q (w 0x9b40ed41878162 0x8de012837c83b7 0x62120c14f04b1 0x9141c64019825a) (w 0x4c404e8018848b 0x2760cf82fa8033 0xe1412e812f0271 0x9760828020825f))) (q (q (w 0x74a12fc11702f1 0x4f411a40d781ae 0x1fe03f80c4827b 0x1fa0e9c12d02f1) (w 0x1fe1498253025a 0x20a096c12d0275 0x8240d4413b83ca 0x1fe139807e8353)) (q (w 0x1fa0d4c1c90351 0x99407e407f8236 0x27e0fc809e8237 0xe4201ec0e30079) (w 0x2c09f40e3847e 0x4fe0a6814b0012 0x24a0f2c02b046d 0x26c17241f9803e))))) (q (q (q (q (w 0x1840bc420985ee 0x3ee09580fa80c3 0x76a095c13f0355 0xa520edc16b0536) (w 0x29c0b542378222 0x3ac0b740a78532 0x8e4113416b81fe 0x5e406f817682df)) (q (w 0x4e20bcc0c10166 0xaac0dd413983ae 0x36e0e2819b01b6 0x58a113c23906f9) (w 0x8c611a823101ba 0x5cc0a08145044e 0x3240ce400d801a 0x3ce15380f28193))) (q (q (w 0x50601f81830075 0x3120a2c20b0195 0x4fa062c24d01d6 0x2040dd81df030a) (w 0x78404140818336 0x32e10280ca8107 0x4fe136821f02dd 0xc9a067c0cf0155)) (q (w 0x5da0b7c32302ca 0xcaa0bbc179024e 0xddc1988297036e 0x1b6000806c8307) (w 0x27e13d8221013d 0x4740da8147034d 0xdcc10a82510576 0xcac0ca818303da)))) (q (q (q (w 0x70c0d6832a828f 0xcb41938147064a 0xcaa0a3c1db0652 0x40413381bf00ae) (w 0xbfc0fe813101fa 0xca40a383270406 0xcbc0b7832f03b6 0x6e40f1826880af)) (q (w 0x2040d840418082 0x9dc0cd8041035e 0x8d2020c003043e 0x55410f823b01ba) (w 0x522040c0f502c6 0x28405d40dd82da 0x1b6003806c8143 0x2ee13b814d0365))) (q (q (w 0x6ba07ac1f1046d 0x56c12440fd83aa 0x2940ba8162828f 0x45c02c82a0814b) (w 0x1661b8822d04f2 0x6ea0a4c0b50201 0x3de1bc811501ee 0x8c2002c0050019)) (q (w 0x734013414d82ba 0x56e1398134804f 0x4a20b7c05900ad 0x874094c2bb036a) (w 0x54c19e418383da 0xa04121833c830b 0x72c1a8419d84e2 0x15c0ce833d034f)))))))) (q (q (q (q (q (q (q (w 0x44e089833c833b 0x4cc0d7c25d05d1 0x6140d74133834e 0x6418241a7833a) (w 0x86a0d7c2030033 0xe441a381ed009a 0x25c00c41b1848e 0xa5c1b681af0362)) (q (w 0xa04130818e8033 0x46418283510396 0x69c123801905f2 0xd64099829706da) (w 0x61419e82e90226 0x68406c4019833a 0x4c00680ed02d2 0x9e0e68027005a))) (q (q (w 0x11200cc01906d5 0x52c0d1402d81da 0x87c136813f044a 0xd52022c0ab0472) (w 0x3661768281039e 0x87c13680a50211 0x16402280c30182 0x2460d18090808b)) (q (w 0x14a084c22f02ed 0x51c14480ed0342 0x15a029c239043e 0x5ca089c05904ba) (w 0x5b408f822b008a 0x8e410f8163024e 0x572022c20f052e 0x95c06f81890292)))) (q (q (q (w 0x70c07180450166 0x80c1b94045835a 0xb5c0f6819504a2 0x86417482dd044a) (w 0x42c0b28053031e 0x29412c80d9035a 0x58c0b680910186 0x40c1368059030e)) (q (w 0xa5c11c821f020e 0x54c1704053841e 0x57c001824101b3 0x30c052826900a6) (w 0x58c0b681750122 0x61c02280590206 0x83c14b821f020e 0x532029c26d0472))) (q (q (w 0x344055816d0002 0x9b408e813f04b2 0x1da048c239043e 0x58a00ac017002a) (w 0x54120816d02f2 0x16406c81dd0122 0x61c02281ad0426 0x83c14b821f020e)) (q (w 0x88a00ac26d0472 0x5408482310316 0x41c0c3811300a6 0xd2a00ac239043e) (w 0xa6c0d682e3039e 0x16402b825d041e 0x22200ac187002a 0x70c0d540178106))))) (q (q (q (q (w 0x32022c26f0336 0x4c03c805380aa 0x55a02bc19b054a 0x240024059821a) (w 0x160fa81f70016 0xa32004c0690175 0x93c043400b859e 0x1ba005c1f30016)) (q (w 0x3bc025406981de 0x1be07780ce8097 0x4e2036c0ef00d9 0x5ec12d408381aa) (w 0x3e2052c1df0123 0xd401e406380c6 0x3dc12d802f0332 0x32c03d80b90072))) (q (q (w 0x30c06081a10392 0xd61be80ed049a 0x11c02d81d905f5 0xd41ad820300f2) (w 0x80c0cf403d811e 0xe404880a88157 0x63405440398182 0xe40ac81bf02fe)) (q (w 0xbc0168033011a 0xb61be81a100ea 0x484016805b00ed 0xd41ad80ab05f6) (w 0x3c405b803d011e 0xdf4076824d0182 0x1dc02d809c805b 0x93401680e7005e)))) (q (q (q (w 0x23c01a835b0406 0xb61be80ed02c2 0x3b4016811506c1 0x4a410b402d86fa) (w 0xb4c0f781970406 0x25403480770046 0x8e00381a5010a 0x2240a780d30451)) (q (w 0x6fc09d80dd00de 0x5840d28075003a 0x760e48007011e 0x79c0f6813506dd) (w 0xbe10180990436 0x6fc09d80a50115 0xec01f8141003e 0xbc16981930066))) (q (q (w 0x48400e8077008e 0x45c131826104ca 0x3ec1c1810101fe 0x7241ad8007011e) (w 0xd8200ec02d0036 0x8c17d801d016a 0xb400d81c906b6 0x3140b580a0803b)) (q (w 0x740de80af03ca 0x232003c02d000e 0x5e0618121002e 0x4941b781ed051d) (w 0x314080838f021e 0x4404c8017022e 0x16c014807705a6 0x60008003011e)))))) (q (q (q (q (q (w 0xd6c00080ab05f5 0xd4c00380130392 0xd4c00a834c8003 0x12402582de8007) (w 0x461228020800f 0xa00bc0250041 0x4c006401d82ca 0x5400e801b0382)) (q (w 0x36a00ec003039e 0x71402b401f8036 0x9607280208047 0x82014c0e10041) (w 0xac010402d847a 0xbe05680208057 0x82019c0b10041 0x2f401040358146))) (q (q (w 0x8605f80208073 0x75a01dc0330469 0x4c40808137005e 0xae015807c805f) (w 0x5c403d80170019 0xe201ec02b03a2 0x1440064039806a 0x4e03c80130036)) (q (w 0x3200bc01700f5 0x2040c0805902ce 0x554103823b043e 0x11e156828a807f) (w 0x11a01fc169007d 0x95413e40478336 0x26004800c8093 0x4dc131826100b9)))) (q (q (q (w 0x12e098825f031e 0x11e03680e9008d 0x14602f827701f9 0x83202bc26d0091) (w 0x11e00a81c3008e 0x8202cc1c70021 0x3406b803502a2 0xb410f8147027a)) (q (w 0x4a010c03304e6 0xa5c04f40358392 0x1160f38045008e 0xa5c13581050091) (w 0x494135812e808f 0xb7c0f782d5052e 0x11602281e7008e 0x114024810505c5))) (q (q (w 0xb92022c26b052e 0x12600a8047820a 0x20a02ec1c30022 0x7b41a1405f8262) (w 0xd5a034c01506c6 0x11402e8069002a 0x3c202ec0cd008b 0x1741b080210066)) (q (w 0x51c0044021808a 0xcc078802d043e 0x7b41a481e706c2 0x3341b781f105f6) (w 0x26022835b0042 0xe2010c1f9037d 0x8cc0ac800d0286 0xcc01d814701e2))))) (q (q (q (q (w 0x3341b0802d043e 0x10c0048059005b 0x6c00640098012 0x75407e806500aa) (w 0x79c1a482750336 0xce1b7800900e2 0x404131838f00fd 0xbec0928131031e)) (q (w 0x79c1b7803303de 0x41bf403986b6 0xcc01c83070012 0xcc0f782fb0026) (w 0x22019c00906b6 0x66c028403980f2 0x7b40f8834905f6 0x1c40f3835b0066))) (q (q (w 0xac02940338012 0x16a015c1c9002e 0xd240f982fb002e 0xdbc0e480390056) (w 0x10c0048033014e 0x26004801d0066 0xbc01280290259 0x92c0188086802f)) (q (w 0x8041278191032e 0x3d4167839903fe 0xda012c11100d6 0x4aa010c0930042) (w 0x66c05c8145000a 0x18c020800c8053 0x2e40dc80050422 0x1c40ea819b054a)))) (q (q (q (w 0x9d400d802901b6 0xb4038834903aa 0x3240be81e8800b 0x56c03081370042) (w 0x9cc12f80b30246 0x63c13181310236 0x4c4154810106c2 0xcfc0168001060e)) (q (w 0x75400f4005800a 0x36016802300e2 0x341a4804f00cd 0x141b782fb0222) (w 0x36013802c800b 0x6e01681cd007d 0xd22002c00d0009 0x6a41838001007a))) (q (q (w 0x10c016833f06c2 0x92002c00d000a 0x2c07980c7001e 0x3609280728017) (w 0x3401081fb03d1 0x3ac06081210096 0x63c0e982a9053a 0x141b0805f0262)) (q (w 0x7141a48001060e 0xb4009833f005a 0xd40164001800a 0xd8400d8001000a) (w 0x414b80568003 0xbdc0c18362800b 0x400a81950412 0x3600080150676))))))) (q (q (w 0xdb404d81110015 0xcd41b2801905f2 0xd0c003800d05d2 0x2400080150386) (w 0x1340f582e6800f 0x25c00b83028017 0xd0c17280150016 0x5419d80150386)) (q (w 0x54004800706be 0x541ab80050002 0x40248001038e 0x140088000800b) (w 0x740008015008e 0xc00081650002 0x2de 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2514247 : (runProg 5 (evenMask 217) (s2514247,get4 s2514247 0) p2514247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h59 h63 h64 h75 h80 h81 h91 h96 h114 h120 h123 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u60 := (R u63 (R u59 (R u57 Z3000 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3010 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2514247 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z2390 63),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z651,(R (R Z3102 u92 92) u123 123),Z651,Z651⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R Z3971 u43 43),(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123)⟩,(R u101 Z1987 101)⟩,⟨⟨(R u65 Z130 65),(R u114 Z2579 114),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u114 Z922 114),Z3333,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R u96 Z1540 96),Z4032,(R u96 Z1540 96),(R u96 Z1540 96)⟩,(R u121 Z2106 121)⟩,⟨⟨(R u65 Z440 65),Z2682,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u85 Z1060 85),Z3763,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z4114 u43 43),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2251⟩,⟨⟨Z499,(R u121 Z2934 121),Z499,Z499⟩,⟨(R u96 Z1213 96),(R Z3930 u43 43),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1818,(R (R Z4151 u51 51) u60 60),Z1818,Z1818⟩,(R u101 Z2311 101)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2415,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z718 u80 80),Z3158,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u85 Z1482 85),Z4017,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u101 Z1997 101)⟩,⟨⟨Z178,(R u114 Z2592 114),Z178,Z178⟩,⟨(R u114 Z929 114),Z3587,(R u114 Z929 114),(R u114 Z929 114)⟩,⟨Z1546,Z4041,Z1546,Z1546⟩,(R (R (R Z2140 u41 41) u44 44) u58 58)⟩,⟨⟨Z471,(R u101 (R u85 Z2736 85) 101),Z471,Z471⟩,⟨(R u85 Z1103 85),Z3875,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u114 Z1752 114),(R Z4121 u60 60),(R u114 Z1752 114),(R u114 Z1752 114)⟩,Z2256⟩,⟨⟨Z503,(R (R u121 Z2945 121) u123 123),Z503,Z503⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z3936 u120 120),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z1869,Z4159,Z1869,Z1869⟩,Z2330⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z2432 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z771 u75 75) u80 80),Z3208,(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,⟨Z1519,Z4023,Z1519,Z1519⟩,Z2022⟩,⟨⟨(R Z270 u5 5),(R Z2641 u123 123),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u91 Z971 91),Z3654,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u96 (R u91 Z1585 91) 96),Z4048,(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,Z2167⟩,⟨⟨Z486,Z2753,Z486,Z486⟩,⟨(R u85 Z1109 85),Z3900,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1765,(R (R Z4129 u43 43) u120 120),Z1765,Z1765⟩,Z2262⟩,⟨⟨Z565,(R u121 Z2976 121),Z565,Z565⟩,⟨(R u28 Z1300 28),Z3944,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R u101 Z1892 101),Z2345⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z2458 u44 44) u64 64),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z786,(R u96 Z3306 96),Z786,Z786⟩,⟨Z1532,Z4028,Z1532,Z1532⟩,Z2052⟩,⟨⟨(R Z352 u69 69),(R u114 Z2675 114),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z989,Z3710,Z989,Z989⟩,⟨(R u96 (R (R Z1655 u80 80) u92 92) 96),(R Z4104 u43 43),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u96 (R (R Z1655 u80 80) u92 92) 96)⟩,(R (R Z2219 u75 75) u123 123)⟩,⟨⟨Z495,(R (R Z2853 u120 120) u127 127),Z495,Z495⟩,⟨(R u85 Z1166 85),Z3922,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1808,(R Z4137 u120 120),Z1808,Z1808⟩,Z2268⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u92 92),(R u121 (R u114 Z2981 114) 121),(R (R (R Z614 u75 75) u80 80) u92 92),(R (R (R Z614 u75 75) u80 80) u92 92)⟩,⟨(R Z1338 u92 92),(R Z3957 u120 120),(R Z1338 u92 92),(R Z1338 u92 92)⟩,(R u101 (R Z1904 u69 69) 101),Z2374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z2392 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z670 u69 69),(R (R Z3103 u92 92) u123 123),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R Z3974 u51 51),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,(R u101 Z1988 101)⟩,⟨⟨Z172,(R u114 Z2588 114),Z172,Z172⟩,⟨(R u114 Z925 114),Z3372,(R u114 Z925 114),(R u114 Z925 114)⟩,⟨(R u96 Z1541 96),Z4038,(R u96 Z1541 96),(R u96 Z1541 96)⟩,Z2112⟩,⟨⟨(R u65 Z441 65),(R u114 Z2687 114),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1062 85),Z3861,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4117 u51 51),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2252⟩,⟨⟨Z500,(R u121 Z2941 121),Z500,Z500⟩,⟨(R u96 Z1216 96),Z3931,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z1839 u44 44),(R Z4152 u51 51),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u101 Z2316 101)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2421,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z721 u80 80),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u85 Z1488 85),Z4020,(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R u101 Z1998 101)⟩,⟨⟨Z181,Z2630,Z181,Z181⟩,⟨(R Z930 u81 81),Z3613,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z4043 u51 51),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,Z2164⟩,⟨⟨Z472,(R u101 (R u85 Z2742 85) 101),Z472,Z472⟩,⟨(R u85 Z1106 85),Z3876,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u114 Z1755 114),(R Z4124 u43 43),(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z2257⟩,⟨⟨Z505,(R u121 Z2973 121),Z505,Z505⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z3937 u60 60),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R (R Z4162 u60 60) u120 120),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,Z2340⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2435,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z775 u75 75) u80 80),Z3209,(R (R Z775 u75 75) u80 80),(R (R Z775 u75 75) u80 80)⟩,⟨(R u96 Z1527 96),(R Z4024 u43 43),(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2025⟩,⟨⟨Z287,(R Z2642 u123 123),Z287,Z287⟩,⟨(R u91 Z980 91),Z3661,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u96 Z1587 96),(R Z4090 u51 51),(R u96 Z1587 96),(R u96 Z1587 96)⟩,Z2168⟩,⟨⟨Z488,(R u114 Z2797 114),Z488,Z488⟩,⟨(R u85 Z1112 85),(R Z3915 u60 60),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1797,(R (R Z4130 u43 43) u60 60),Z1797,Z1797⟩,Z2263⟩,⟨⟨(R u28 Z577 28),(R u121 (R u114 Z2977 114) 121),(R u28 Z577 28),(R u28 Z577 28)⟩,⟨(R (R Z1313 u25 25) u58 58),Z3950,(R (R Z1313 u25 25) u58 58),(R (R Z1313 u25 25) u58 58)⟩,(R u101 Z1894 101),Z2348⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z2460 u44 44) u64 64),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z790,(R u96 Z3309 96),Z790,Z790⟩,⟨Z1536,Z4029,Z1536,Z1536⟩,(R u121 Z2093 121)⟩,⟨⟨(R Z400 u80 80),(R u114 Z2676 114),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1036 u92 92),Z3759,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u96 (R (R Z1657 u80 80) u92 92) 96),(R Z4107 u51 51),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u96 (R (R Z1657 u80 80) u92 92) 96)⟩,(R (R Z2220 u75 75) u123 123)⟩,⟨⟨Z496,(R (R Z2856 u120 120) u127 127),Z496,Z496⟩,⟨(R u85 Z1167 85),Z3923,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1811,(R Z4138 u60 60),Z1811,Z1811⟩,Z2269⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u92 92),(R Z3099 u123 123),(R (R (R Z616 u75 75) u80 80) u92 92),(R (R (R Z616 u75 75) u80 80) u92 92)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z3958 u60 60),(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,(R u101 Z1933 101),Z2375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2409,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z671,(R u121 Z3138 121),Z671,Z671⟩,⟨(R u28 Z1408 28),(R Z3977 u120 120),(R u28 Z1408 28),(R u28 Z1408 28)⟩,(R u101 Z1995 101)⟩,⟨⟨Z175,(R u114 Z2589 114),Z175,Z175⟩,⟨(R u114 Z927 114),Z3458,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R u96 Z1542 96),Z4039,(R u96 Z1542 96),(R u96 Z1542 96)⟩,Z2117⟩,⟨⟨(R Z455 u75 75),(R u114 Z2688 114),(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z3866,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4119,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2253⟩,⟨⟨Z501,(R u121 Z2943 121),Z501,Z501⟩,⟨(R u96 Z1219 96),(R Z3933 u51 51),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z1846,(R Z4154 u120 120),Z1846,Z1846⟩,(R u101 Z2317 101)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z2426,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R Z723 u80 80),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1496,Z4021,Z1496,Z1496⟩,(R u101 Z1999 101)⟩,⟨⟨Z187,Z2636,Z187,Z187⟩,⟨(R u91 Z967 91),Z3620,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u96 Z1582 96),(R Z4046 u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2165⟩,⟨⟨Z475,(R u101 (R u85 Z2745 85) 101),Z475,Z475⟩,⟨(R u85 Z1107 85),Z3878,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u114 Z1758 114),(R (R Z4126 u43 43) u51 51),(R u114 Z1758 114),(R u114 Z1758 114)⟩,Z2258⟩,⟨⟨Z506,(R u121 (R u114 Z2974 114) 121),Z506,Z506⟩,⟨(R u121 (R u91 Z1277 91) 121),Z3938,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u101 Z1889 101),(R Z4163 u120 120),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2341⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z2456 u44 44) u64 64),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z781,Z3210,Z781,Z781⟩,⟨(R u96 Z1529 96),Z4025,(R u96 Z1529 96),(R u96 Z1529 96)⟩,Z2028⟩,⟨⟨Z289,(R Z2644 u123 123),Z289,Z289⟩,⟨(R u91 Z982 91),Z3670,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u96 Z1636 96),(R Z4095 u120 120),(R u96 Z1636 96),(R u96 Z1636 96)⟩,Z2169⟩,⟨⟨Z489,(R Z2803 u120 120),Z489,Z489⟩,⟨(R u85 Z1156 85),Z3918,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1799,(R Z4131 u43 43),Z1799,Z1799⟩,Z2265⟩,⟨⟨Z606,(R u121 Z2978 121),Z606,Z606⟩,⟨(R Z1336 u92 92),(R Z3951 u43 43),(R Z1336 u92 92),(R Z1336 u92 92)⟩,(R u101 Z1895 101),Z2361⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z2461 u44 44) u64 64),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z792,(R (R Z3311 u120 120) u127 127),Z792,Z792⟩,⟨(R u96 Z1537 96),(R Z4030 u120 120),(R u96 Z1537 96),(R u96 Z1537 96)⟩,(R u121 Z2100 121)⟩,⟨⟨(R Z403 u80 80),(R u114 Z2677 114),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1037 u92 92),Z3760,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u96 (R (R Z1658 u80 80) u92 92) 96),(R Z4110 u120 120),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u96 (R (R Z1658 u80 80) u92 92) 96)⟩,(R (R Z2221 u75 75) u123 123)⟩,⟨⟨Z497,(R u121 Z2931 121),Z497,Z497⟩,⟨(R u85 Z1168 85),Z3928,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1813,(R Z4149 u51 51),Z1813,Z1813⟩,Z2271⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z3100 u92 92) u123 123),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z3963,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123)⟩,(R u101 Z1936 101),Z2382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2413,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z697,(R Z3155 u127 127),Z697,Z697⟩,⟨(R (R (R u28 Z1420 28) u32 32) u60 60),(R Z3978 u60 60),(R (R (R u28 Z1420 28) u32 32) u60 60),(R (R (R u28 Z1420 28) u32 32) u60 60)⟩,(R u101 Z1996 101)⟩,⟨⟨Z176,(R u114 Z2591 114),Z176,Z176⟩,⟨(R u114 Z928 114),Z3566,(R u114 Z928 114),(R u114 Z928 114)⟩,⟨Z1543,(R Z4040 u43 43),Z1543,Z1543⟩,(R (R (R Z2138 u41 41) u44 44) u58 58)⟩,⟨⟨Z459,Z2693,Z459,Z459⟩,⟨(R u21 Z1082 21),Z3874,(R u21 Z1082 21),(R u21 Z1082 21)⟩,⟨Z1712,(R Z4120 u120 120),Z1712,Z1712⟩,Z2255⟩,⟨⟨Z502,(R u121 Z2944 121),Z502,Z502⟩,⟨(R u96 Z1222 96),Z3935,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1865,(R Z4157 u60 60),Z1865,Z1865⟩,Z2329⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z2429 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z724,Z3207,Z724,Z724⟩,⟨Z1500,Z4022,Z1500,Z1500⟩,Z2019⟩,⟨⟨Z190,Z2639,Z190,Z190⟩,⟨(R u91 Z970 91),Z3653,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z4047 u60 60),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,Z2166⟩,⟨⟨Z478,(R u101 (R u85 Z2746 85) 101),Z478,Z478⟩,⟨(R u85 Z1108 85),Z3879,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1760,(R Z4128 u43 43),Z1760,Z1760⟩,Z2259⟩,⟨⟨Z510,(R u121 Z2975 121),Z510,Z510⟩,⟨Z1288,Z3943,Z1288,Z1288⟩,⟨(R u101 Z1891 101),(R Z4165 u60 60),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2342⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z2457 u44 44),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z784,(R u96 Z3303 96),Z784,Z784⟩,⟨(R u96 Z1530 96),(R Z4027 u51 51),(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2029⟩,⟨⟨(R Z349 u69 69),Z2666,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z985 u81 81),Z3708,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u96 (R (R Z1653 u80 80) u92 92) 96),(R Z4098 u60 60),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u96 (R (R Z1653 u80 80) u92 92) 96)⟩,Z2198⟩,⟨⟨Z491,Z2851,Z491,Z491⟩,⟨(R u85 Z1159 85),Z3919,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1801,(R Z4134 u51 51),Z1801,Z1801⟩,Z2266⟩,⟨⟨(R (R (R Z612 u75 75) u80 80) u92 92),(R u121 (R u114 Z2980 114) 121),(R (R (R Z612 u75 75) u80 80) u92 92),(R (R (R Z612 u75 75) u80 80) u92 92)⟩,⟨(R Z1337 u92 92),(R Z3954 u51 51),(R Z1337 u92 92),(R Z1337 u92 92)⟩,(R u101 Z1896 101),Z2372⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u121 (R u114 Z2516 114) 121),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z795,Z3331,Z795,Z795⟩,⟨(R u96 Z1539 96),(R Z4031 u60 60),(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R u121 Z2102 121)⟩,⟨⟨(R Z405 u80 80),Z2681,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1038,Z3762,Z1038,Z1038⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4111 u60 60),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R (R Z2222 u75 75) u123 123)⟩,⟨⟨Z498,(R u121 Z2933 121),Z498,Z498⟩,⟨(R u85 Z1170 85),Z3929,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1814,(R (R Z4150 u51 51) u120 120),Z1814,Z1814⟩,(R u101 Z2304 101)⟩,⟨⟨Z647,(R (R Z3101 u92 92) u123 123),Z647,Z647⟩,⟨(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z3964,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123)⟩,(R u101 Z1986 101),(R u63 Z2385 63)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2514247 ok2514247)
