import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2743073 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 11274616867) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1333091880732508168) (lf 5167947781) (lf 2056371)) (node (node (lf 112711552868493) (lf 1925187) (lf 112711552868493) (lf 112711552868493)) (lf 3288703017) (lf 14966989007) (lf 141304224555201)) (node (lf 100615985504407) (lf 106115288703145) (lf 68725987057755) (lf 3522881)) (node (lf 8191210140627843072142) (lf 35738356211759) (lf 61029808136231) (lf 3359103))) (node (node (node (lf 4630814725) (lf 100066832859176) (lf 4630814725) (lf 4630814725)) (lf 1433773) (lf 1035945575865442498) (lf 17114833147)) (node (node (lf 927837191354310790) (lf 15772418144) (lf 927837191354310790) (lf 927837191354310790)) (lf 864788446912544912) (lf 6510223437) (lf 3482023)) (node (lf 12416393367) (lf 12819341499) (lf 53332690034775) (lf 3359063)) (node (lf 123708011454609) (lf 106115691307167) (lf 128108608659625) (lf 136349106503696))) (node (node (node (lf 10134560903) (lf 117659824472116) (lf 10134560903) (lf 10134560903)) (lf 11879686285) (lf 1695939) (lf 141304224653501)) (node (node (lf 14161240211) (lf 16912449643) (lf 14161240211) (lf 14161240211)) (lf 101716973625493) (lf 1810581) (lf 3227943)) (node (lf 981886983818403986) (lf 35738221977629) (lf 140202699612319) (lf 3359079)) (node (lf 125906229469349) (lf 1441187619047702576) (lf 7315693645) (lf 1245291))) (node (node (node (lf 9740061023700435124228) (lf 138550679928886) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879702695) (lf 14832738501) (lf 141304358756543)) (node (lf 12147957909) (lf 105015642742935) (lf 16711950551) (lf 3473717)) (node (lf 8117414157133615890572) (lf 106115557138605) (lf 9445746397716005126304) (lf 3506545)) (node (lf 127005338443943) (lf 141300197728417) (lf 8523735087) (lf 139648446742556)))) (node (node (node (node (lf 1204359) (lf 548899) (lf 1204359) (lf 1204359)) (lf 128104984289447) (lf 13758931077) (lf 137454121795762)) (node (node (lf 1171471) (lf 16912449603) (lf 1171471) (lf 1171471)) (lf 4362477609) (lf 16040714439) (lf 1157564758855778496)) (node (lf 118209782161559) (lf 136901614280873) (lf 68725987057693) (lf 3375433)) (node (lf 106113677910173) (lf 69823350956063) (lf 1612349146650951718) (lf 3506559))) (node (node (node (lf 11074084997) (lf 117659019165736) (lf 11074084997) (lf 11074084997)) (lf 1925295) (lf 1477224662940811272) (lf 17114816699)) (node (node (lf 97316511015049) (lf 126459138850916) (lf 97316511015049) (lf 97316511015049)) (lf 12550840499) (lf 6510223377) (lf 3211529)) (node (lf 1269787) (lf 12819325083) (lf 53332690001951) (lf 3359067)) (node (lf 1351717) (lf 140200551866551) (lf 128108541542568) (lf 10604445726))) (node (node (node (lf 11208351879) (lf 15772057652) (lf 11208351879) (lf 11208351879)) (lf 15906218149) (lf 1925339) (lf 1153060609606910140)) (node (node (lf 29139004465157) (lf 138555109113976) (lf 29139004465157) (lf 29139004465157)) (lf 846776247694688404) (lf 52232641372183) (lf 3424553)) (node (lf 51131384569869) (lf 33538661785629) (lf 140202699514015) (lf 3539303)) (node (lf 125906229436549) (lf 175926223011888) (lf 7315497005) (lf 17046896766))) (node (node (node (lf 84122371432581) (lf 123158187999296) (lf 84122371432581) (lf 84122371432581)) (lf 12819226791) (lf 15906480269) (lf 1153061709118554302)) (node (lf 12147925125) (lf 855785096552431766) (lf 136354475983000) (lf 3424567)) (node (lf 122606352326807) (lf 139101174472877) (lf 59930162274341) (lf 3424633)) (node (lf 127005875364007) (lf 9445602264933595545776) (lf 131407143362735) (lf 100066161770526)))) (node (node (node (node (lf 1089541) (lf 15301640227) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 5839118407) (lf 1024101)) (node (node (lf 87420906365063) (lf 125358687682646) (lf 87420906365063) (lf 87420906365063)) (lf 97318524493969) (lf 16040714383) (lf 3195139)) (node (lf 100615985488007) (lf 136902151184537) (lf 16980386013) (lf 3490121)) (node (lf 106113677910161) (lf 69823216672815) (lf 127008828350631) (lf 86871082516496))) (node (node (node (lf 11074183301) (lf 11275165736) (lf 11074183301) (lf 11074183301)) (lf 3288703013) (lf 647245) (lf 8389501021)) (node (node (lf 7674638256168252850316) (lf 138553766936676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550824083) (lf 1761491) (lf 3211543)) (node (lf 10404369013426501148690) (lf 9224227824150620029082) (lf 69825364451415) (lf 3318163)) (node (lf 29140078338053) (lf 140200551833759) (lf 893035) (lf 12215058486))) (node (node (node (lf 13356032135) (lf 105565330604086) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488437388) (lf 7315529805) (lf 2089087)) (node (lf 99516339626131) (lf 1396149973036613654) (lf 1540282755446259734) (lf 3162411)) (node (lf 103914386186381) (lf 95509714830349899919622172) (lf 53332690051153) (lf 3285391)) (node (lf 1368103) (lf 106115691389105) (lf 130307497500845) (lf 98966515908636))) (node (node (node (lf 684626317392527492) (lf 136352327729216) (lf 684626317392527492) (lf 684626317392527492)) (lf 16040583343) (lf 6376005711) (lf 141304359002361)) (node (lf 47830836371463) (lf 101717107974297) (lf 14967087323) (lf 3391803)) (node (lf 105014032031887) (lf 139100905971869) (lf 128108474179749) (lf 3539321)) (node (lf 1035927981531660455) (lf 9445602263833815416992) (lf 7449747505) (lf 123155906297886)))) (node (node (node (node (lf 2483134469) (lf 16643981347) (lf 2483134469) (lf 2483134469)) (lf 8560118009301034123400) (lf 56630687883271) (lf 3080313)) (node (node (lf 96217938911367) (lf 138552827412566) (lf 96217938911367) (lf 96217938911367)) (lf 106114751766673) (lf 663631) (lf 3326211)) (node (lf 7895918115861830975622) (lf 9150449853405433495704) (lf 16980353181) (lf 3260747)) (node (lf 106113677893785) (lf 140200686117051) (lf 1044962122311188646) (lf 13087408144))) (node (node (node (lf 2617319431) (lf 139649252048936) (lf 2617319431) (lf 2617319431)) (lf 7315234853) (lf 1695949) (lf 141304224768221)) (node (node (lf 1543675923) (lf 138553901154406) (lf 1543675923) (lf 1543675923)) (lf 103915996995749) (lf 1728709) (lf 3522847)) (node (lf 102815008776339) (lf 68723839311931) (lf 140202833862871) (lf 3473761)) (node (lf 99517413531813) (lf 9371810785588751548574) (lf 1925347) (lf 14362542166))) (node (node (node (lf 2751537159) (lf 125356540198966) (lf 2751537159) (lf 2751537159)) (lf 4228243495) (lf 14027432133) (lf 1720444884026638398)) (node (lf 99516339658901) (lf 1396149973036613654) (lf 999917328870719638) (lf 3309867)) (node (lf 6936696433977169445004) (lf 139101174472891) (lf 193520556818512) (lf 3408241)) (node (lf 88859811084653856798556166) (lf 141300197744801) (lf 8523735143) (lf 126454307012636))) (node (node (node (lf 95117487743109) (lf 15033172035) (lf 95117487743109) (lf 95117487743109)) (lf 35737416622121) (lf 5302181903) (lf 141304358969537)) (node (lf 87421443301523) (lf 136902151184567) (lf 14967070875) (lf 3408193)) (node (lf 7010483411371519295630) (lf 1564735) (lf 1044961022799544484) (lf 3391869)) (node (lf 26940786663433) (lf 1630403) (lf 202317522141232) (lf 15771877406))))) (node (node (node (node (node (lf 1106053) (lf 12080021539) (lf 1106053) (lf 1106053)) (lf 1333091880732491784) (lf 6778560517) (lf 1859795)) (node (node (lf 112711552835717) (lf 1925315) (lf 112711552835717) (lf 112711552835717)) (lf 35737416605713) (lf 16040730831) (lf 141303956119745)) (node (lf 118208171548823) (lf 106115288703129) (lf 53332555816989) (lf 3547567)) (node (lf 8191210140077751713934) (lf 35738356211743) (lf 196819964190790) (lf 3383707))) (node (node (node (lf 78582687194285503361908741) (lf 105564391079976) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1532077) (lf 963883583311200390) (lf 16980599003)) (node (node (lf 10035389090457605750792) (lf 136354475212896) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 864788446912512144) (lf 794705) (lf 3514795)) (node (lf 12416458905) (lf 12685107379) (lf 69825498701915) (lf 3424599)) (node (lf 8265006124671624773784) (lf 140200686117039) (lf 136904835915945) (lf 138548129792016))) (node (node (node (lf 11208302727) (lf 123157382692916) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 1794255) (lf 141304224522429)) (node (node (lf 7748434236364146507923) (lf 16913358972) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846777897163571364) (lf 1613973) (lf 3309863)) (node (lf 981886983952621714) (lf 68723839311925) (lf 140202699579599) (lf 3424615)) (node (lf 125905424130181) (lf 175926223028284) (lf 7315693613) (lf 1925272))) (node (node (node (lf 84122371432583) (lf 139650191573046) (lf 84122371432583) (lf 84122371432583)) (lf 12819243183) (lf 15906480325) (lf 140204578824415)) (node (lf 99516339626117) (lf 855785096552530086) (lf 2040033) (lf 3506485)) (node (lf 1302559) (lf 106115557138589) (lf 15504023779) (lf 3539313)) (node (lf 100616656707719) (lf 141300197695665) (lf 110621361574202983892762670) (lf 10603487262)))) (node (node (node (node (lf 1597575) (lf 1597475) (lf 1597575) (lf 1597575)) (lf 128104984289445) (lf 15369543813) (lf 1024121)) (node (node (lf 25840603766799) (lf 16913031292) (lf 25840603766799) (lf 25840603766799)) (lf 3288670225) (lf 13893165199) (lf 1157563659344150720)) (node (lf 100615985488019) (lf 136901614280857) (lf 12839492372788972978204) (lf 3408201)) (node (lf 123705863954589) (lf 34638576148511) (lf 131407277777095) (lf 3539327))) (node (node (node (lf 13221568645) (lf 123156577386536) (lf 13221568645) (lf 13221568645)) (lf 1925307) (lf 180324605132808) (lf 16846119099)) (node (node (lf 6493974569610265067656) (lf 15301697636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12148170899) (lf 123159329751244) (lf 3293455)) (node (lf 32437673631771) (lf 16845889723) (lf 69825498701903) (lf 3277149)) (node (lf 29140078370853) (lf 140200551866527) (lf 136355080093864) (lf 1245219))) (node (node (node (lf 13355835527) (lf 136351522422836) (lf 13355835527) (lf 13355835527)) (lf 12684992653) (lf 1053962173398220994) (lf 1153060609606779068)) (node (node (lf 86321931657363) (lf 139654620758136) (lf 86321931657363) (lf 86321931657363)) (lf 846777897163456660) (lf 188022797295686) (lf 3457321)) (node (lf 10478020865789331144716) (lf 68723570810925) (lf 9371954918371161194702) (lf 3309933)) (node (lf 810742502202318980) (lf 106115691421881) (lf 110016824868412175078228012) (lf 86871887822876))) (node (node (node (lf 92918464454789) (lf 125357211287616) (lf 92918464454789) (lf 92918464454789)) (lf 11745419407) (lf 8707854109071898083468) (lf 1153061709118423230)) (node (lf 1237015) (lf 855784546461073558) (lf 1794139) (lf 3473719)) (node (lf 87421577519247) (lf 139101174472861) (lf 128108474425509) (lf 3449251)) (node (lf 127005338427527) (lf 9445602264933595545760) (lf 140203773255855) (lf 105563719991326)))) (node (node (node (node (lf 1409359877) (lf 15435874339) (lf 1409359877) (lf 1409359877)) (lf 8560118009301034123428) (lf 6912925767) (lf 1024053)) (node (node (lf 96216999387271) (lf 14362173526) (lf 96216999387271) (lf 96216999387271)) (lf 106114751783057) (lf 8781650092566125265038) (lf 3227907)) (node (lf 118208171532423) (lf 136901614182553) (lf 139103322218701) (lf 3162443)) (node (lf 123705863954577) (lf 69823216672799) (lf 131407143297191) (lf 9663963152))) (node (node (node (lf 13221798021) (lf 15771959336) (lf 13221798021) (lf 13221798021)) (lf 4094042157) (lf 630851) (lf 68726792364093)) (node (node (lf 7674638256168252850312) (lf 139653278580836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 837769598330101906) (lf 1794259) (lf 3293467)) (node (lf 87421711769747) (lf 1548349) (lf 69825364418639) (lf 3375457)) (node (lf 55528894275589) (lf 140200551768223) (lf 909419) (lf 12886147136))) (node (node (node (lf 7305658333200028598407) (lf 13087719478) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 6241755205) (lf 210015244632158)) (node (lf 10537312403) (lf 170428463505446) (lf 14967038151) (lf 3195179)) (node (lf 121508719730843) (lf 95509714816837451367415836) (lf 1585320401457348688) (lf 3309935)) (node (lf 30239724216359) (lf 106115691389089) (lf 1067481769849749676) (lf 13087506460))) (node (node (node (lf 756683911430455428) (lf 138551351017536) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040452239) (lf 7449747535) (lf 141304359002337)) (node (lf 47832447049751) (lf 136901614297269) (lf 14832853203) (lf 3277117)) (node (lf 122606218076303) (lf 139100905906333) (lf 130307497435301) (lf 3187075)) (node (lf 1035923583082487942) (lf 565315) (lf 202317522370640) (lf 125354929586206)))) (node (node (node (node (lf 4630618117) (lf 16912449571) (lf 4630618117) (lf 4630618117)) (lf 8560118009301034107016) (lf 127008023109831) (lf 17249018089)) (node (node (lf 113810124955783) (lf 139652339056726) (lf 113810124955783) (lf 113810124955783)) (lf 106114751733905) (lf 6510223439) (lf 3350935)) (node (lf 7896026205551422750854) (lf 1531963) (lf 139103053652125) (lf 3293515)) (node (lf 106113677893777) (lf 106115691372719) (lf 1071984270166769830) (lf 117657408552976))) (node (node (node (lf 2617368583) (lf 100067638165556) (lf 2617368583) (lf 2617368583)) (lf 7315365933) (lf 1679555) (lf 141304224768189)) (node (node (lf 10134659219) (lf 139653412798566) (lf 10134659219) (lf 10134659219)) (lf 103915996995733) (lf 1728661) (lf 3178789)) (node (lf 120407194820755) (lf 33539064504349) (lf 123710025097375) (lf 3490145)) (node (lf 95119098552453) (lf 9371810785588751483038) (lf 2056427) (lf 15033630816))) (node (node (node (lf 1140924421) (lf 126456051843126) (lf 1140924421) (lf 1140924421)) (lf 3154436111) (lf 14832771277) (lf 141304358985951)) (node (lf 10537345173) (lf 105015777091751) (lf 1843415) (lf 3326251)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 193520556802128) (lf 3441009)) (node (lf 88859811120685952352403462) (lf 106115557171377) (lf 7449927759) (lf 15771861020))) (node (node (node (lf 112709673787525) (lf 15033983072) (lf 112709673787525) (lf 112709673787525)) (lf 3288719401) (lf 7449862223) (lf 141304358772929)) (node (lf 100615582834835) (lf 101717107875993) (lf 16846119067) (lf 3440961)) (node (lf 8191075032088930599054) (lf 35738356244535) (lf 1062975421309026468) (lf 3416479)) (node (lf 1333091880732508196) (lf 1728707) (lf 202317387923504) (lf 136350046027806))))) (node (node (node (node (node (lf 1204357) (lf 12214255651) (lf 1204357) (lf 1204357)) (lf 97318121824421) (lf 11953940561512599404548) (lf 1859763)) (node (node (lf 918828891648401540) (lf 16643981379) (lf 918828891648401540) (lf 918828891648401540)) (lf 4362477613) (lf 14027448463) (lf 1157564759124410592)) (node (lf 100615582834823) (lf 136902151184565) (lf 68725987057741) (lf 3178821)) (node (lf 88521357631641) (lf 69823350956087) (lf 196819964190758) (lf 3441023))) (node (node (node (lf 9463472261) (lf 11274838056) (lf 9463472261) (lf 9463472261)) (lf 1925293) (lf 1035945575395639430) (lf 16980598971)) (node (node (lf 10035389090457605734408) (lf 138553498501216) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 864788446778294416) (lf 6510223377) (lf 3547567)) (node (lf 12416393353) (lf 12685107355) (lf 53332690001999) (lf 3473751)) (node (lf 303139) (lf 140200686117023) (lf 136904835899561) (lf 139647641436176))) (node (node (node (lf 13355786375) (lf 125356405981236) (lf 13355786375) (lf 13355786375)) (lf 12684992677) (lf 1925327) (lf 139104127525053)) (node (node (lf 1220629) (lf 17046683755) (lf 1220629) (lf 1220629)) (lf 846777897163571348) (lf 120960373522580) (lf 3326247)) (node (lf 1286173) (lf 35738221912093) (lf 122609976598687) (lf 3457383)) (node (lf 99517413499013) (lf 1441187619047702576) (lf 8389501005) (lf 16644243576))) (node (node (node (lf 92918464454791) (lf 13087801408) (lf 92918464454791) (lf 92918464454791)) (lf 11879702671) (lf 13758931085) (lf 140204578824383)) (node (lf 10537312389) (lf 855785096552530070) (lf 1843353) (lf 3522869)) (node (lf 10551960982613777399830) (lf 139101174472885) (lf 1053968771944571074) (lf 3252619)) (node (lf 127005875314855) (lf 141300197695649) (lf 140203773452495) (lf 92369580261406)))) (node (node (node (node (lf 1597587) (lf 14362001443) (lf 1597587) (lf 1597587)) (lf 128104447385737) (lf 1026932878448541828) (lf 991333)) (node (node (lf 43432789811215) (lf 17047249022) (lf 43432789811215) (lf 43432789811215)) (lf 4362477585) (lf 16040845519) (lf 3162371)) (node (lf 118208171532435) (lf 106115288604825) (lf 16980353243) (lf 3424585)) (node (lf 88521357598865) (lf 69823216705591) (lf 131407277777063) (lf 10201726992))) (node (node (node (lf 11074117765) (lf 125355600674856) (lf 11074117765) (lf 11074117765)) (lf 128655344124076) (lf 180325276237832) (lf 9372081034554964132026)) (node (node (lf 7674566190327676371080) (lf 15772450916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550856883) (lf 123159329751184) (lf 3457297)) (node (lf 50029859676187) (lf 12550824091) (lf 53332689936415) (lf 3211615)) (node (lf 29139809902597) (lf 105015642808479) (lf 136355080077480) (lf 11275534376))) (node (node (node (lf 11208417415) (lf 138550545711156) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 1679437) (lf 1139548160517701820)) (node (node (lf 99516071190675) (lf 139654889193596) (lf 99516071190675) (lf 99516071190675)) (lf 1499191) (lf 188022797295638) (lf 3506473)) (node (lf 10478164980977407000588) (lf 68723570810909) (lf 8265145767599913156766) (lf 3342701)) (node (lf 1026915284316102788) (lf 106115691421873) (lf 139104127590605) (lf 10469269532))) (node (node (node (lf 92919001325701) (lf 126456722931776) (lf 92919001325701) (lf 92919001325701)) (lf 16040452263) (lf 1695823) (lf 1153061708313116862)) (node (lf 47830836371475) (lf 106115288719541) (lf 6376104027) (lf 3506487)) (node (lf 105014032031895) (lf 103915996946589) (lf 130307766132933) (lf 3473785)) (node (lf 127005875298439) (lf 9445602264933595480224) (lf 1076488969238724782) (lf 13087522846)))) (node (node (node (node (lf 2483101701) (lf 876579) (lf 2483101701) (lf 2483101701)) (lf 8560081976655523119240) (lf 5839052807) (lf 827445)) (node (node (lf 96217938927759) (lf 15772336214) (lf 96217938927759) (lf 96217938927759)) (lf 106114751766697) (lf 1712209) (lf 3252619)) (node (lf 118209782210711) (lf 7084382990303170461848) (lf 16980353229) (lf 3195211)) (node (lf 123708011454623) (lf 106115691405495) (lf 1071984270166999238) (lf 92368640737296))) (node (node (node (lf 7231862348606289805445) (lf 136350717116456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315267629) (lf 876621) (lf 1711436585126035516)) (node (node (lf 7674638256168252833928) (lf 15772467302) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 1728659) (lf 3391773)) (node (lf 102815008792731) (lf 35738222026805) (lf 69825364418591) (lf 3408225)) (node (lf 88255274378863047984037892) (lf 7084410014100092207262) (lf 1941739) (lf 1245251))) (node (node (node (lf 1122313) (lf 117659958689846) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 7315497029) (lf 210015244632126)) (node (lf 12147925139) (lf 170428463505430) (lf 14430036119) (lf 3244331)) (node (lf 103914654638221) (lf 106115557187765) (lf 193520556818524) (lf 3342703)) (node (lf 30239321546759) (lf 141300197744825) (lf 1135037413930401964) (lf 117658213859356))) (node (node (node (lf 15944059559941) (lf 139650862661696) (lf 15944059559941) (lf 15944059559941)) (lf 8781505959783715618958) (lf 6375989319) (lf 141304359002305)) (node (lf 47832446984199) (lf 106115288719529) (lf 16846135515) (lf 3350935)) (node (lf 122608365592731) (lf 7084401006900703232156) (lf 1062977070778040516) (lf 3219847)) (node (lf 1035927981531652230) (lf 581699) (lf 202317522370608) (lf 126454441230366)))) (node (node (node (node (lf 2483200005) (lf 17046683683) (lf 2483200005) (lf 2483200005)) (lf 385069) (lf 127007486173319) (lf 17249018041)) (node (node (lf 113811198828687) (lf 125359358771296) (lf 113811198828687) (lf 113811198828687)) (lf 864788446912544936) (lf 6510223437) (lf 3391749)) (node (lf 10805780631) (lf 4228358203) (lf 9298167940976811278492) (lf 3342667)) (node (lf 106113677861009) (lf 106115691372703) (lf 1071983720075411622) (lf 125353990062096))) (node (node (node (lf 2617434119) (lf 105565196386356) (lf 2617434119) (lf 2617434119)) (lf 11879686309) (lf 1794253) (lf 139105067180253)) (node (node (lf 14161191059) (lf 16643981419) (lf 14161191059) (lf 14161191059)) (lf 103916265447589) (lf 14161584277) (lf 3227941)) (node (lf 981871590655615122) (lf 68723570860085) (lf 140202833862815) (lf 3514795)) (node (lf 125905692598437) (lf 9371810785588483047582) (lf 1941613) (lf 15302066276))) (node (node (node (lf 2751537157) (lf 15772074038) (lf 2751537157) (lf 2751537157)) (lf 7449468967) (lf 15906513101) (lf 141304358985919)) (node (lf 99516071190661) (lf 105015777091735) (lf 2040023) (lf 3375413)) (node (lf 8117414157133615939732) (lf 139100906021045) (lf 17248821457) (lf 3457393)) (node (lf 100617059377319) (lf 106115557105825) (lf 7449927727) (lf 136349911810076))) (node (node (node (lf 95118293082253) (lf 15301640259) (lf 95118293082253) (lf 95118293082253)) (lf 4362477615) (lf 100949364644900102929432590) (lf 141304224751841)) (node (lf 118207768879251) (lf 136901614297257) (lf 9224371956933029675162) (lf 3473729)) (node (lf 8191210140627843104918) (lf 35738356244511) (lf 1062977070777794724) (lf 3473789)) (node (lf 10920688686960707141640) (lf 1859779) (lf 2056419) (lf 138549069316126))))) (node (node (node (node (node (lf 1597573) (lf 12885426211) (lf 1597573) (lf 1597573)) (lf 92919941079177) (lf 15369609413) (lf 1728691)) (node (node (lf 918828892453707908) (lf 16644595832) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416572945) (lf 14966972615) (lf 1157564759124213952)) (node (lf 118207768879239) (lf 101716973658265) (lf 53332555702301) (lf 3227973)) (node (lf 88521357631633) (lf 69823350956079) (lf 196819494158374) (lf 3473791))) (node (node (node (lf 10000343173) (lf 13087604776) (lf 10000343173) (lf 10000343173)) (lf 1532079) (lf 180325276237892) (lf 17114816731)) (node (node (lf 97316511015053) (lf 139653010145376) (lf 97316511015053) (lf 97316511015053)) (lf 12282405043) (lf 663569) (lf 3383707)) (node (lf 6789122479188201341064) (lf 16845873339) (lf 69825498701911) (lf 3490135)) (node (lf 319523) (lf 105015911309471) (lf 136355080093924) (lf 10470227996))) (node (node (node (lf 10134610055) (lf 126455917625396) (lf 10134610055) (lf 10134610055)) (lf 11611185293) (lf 1794243) (lf 1153060609606910172)) (node (node (lf 29139004465171) (lf 17047576702) (lf 29139004465171) (lf 29139004465171)) (lf 828761849185206420) (lf 1761367) (lf 3375401)) (node (lf 51129237020685) (lf 68723839311901) (lf 140202699579551) (lf 3506535)) (node (lf 125906229502117) (lf 175926223028272) (lf 8389500973) (lf 16912679036))) (node (node (node (lf 92919001325703) (lf 117660629778496) (lf 92919001325703) (lf 92919001325703)) (lf 16040468655) (lf 15906611405) (lf 1153061709118554334)) (node (lf 12147990677) (lf 828762948696850582) (lf 2039961) (lf 3359031)) (node (lf 10551960982613777367054) (lf 106115557073053) (lf 1876069) (lf 3375481)) (node (lf 127004935774343) (lf 7121298999747529801888) (lf 140203773452463) (lf 98966650126366)))) (node (node (node (node (lf 106662426886276) (lf 15033172003) (lf 106662426886276) (lf 106662426886276)) (lf 128105521225897) (lf 1630279) (lf 991285)) (node (node (lf 9961593105864873598982) (lf 123159664394326) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 106114751783081) (lf 14966972559) (lf 3187075)) (node (lf 118209782145171) (lf 136902151184553) (lf 14832853149) (lf 3457353)) (node (lf 106113677910169) (lf 69823216705567) (lf 128108608413863) (lf 85771570872336))) (node (node (node (lf 13221601413) (lf 126455112319016) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 180325276221448) (lf 2072701)) (node (node (lf 7674638247921714299016) (lf 136354743648356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12282388627) (lf 123159329734800) (lf 3522833)) (node (lf 50029725442067) (lf 16845856923) (lf 69825498701855) (lf 3293535)) (node (lf 55528894308389) (lf 140200551833775) (lf 1925227) (lf 12080840756))) (node (node (node (lf 13355901063) (lf 139650057355316) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 6241787981) (lf 1153060608667254972)) (node (lf 10268876947) (lf 34638307581975) (lf 188022327394326) (lf 3522857)) (node (lf 10478164998020038557708) (lf 68723570745373) (lf 1843297) (lf 3211631)) (node (lf 1026919682631049348) (lf 141300197744829) (lf 139104127590573) (lf 92369446043676))) (node (node (node (lf 92919001391241) (lf 15772155968) (lf 92919001391241) (lf 92919001391241)) (lf 12819226767) (lf 5436465223) (lf 1148555359906676926)) (node (lf 47832446984211) (lf 101717107974313) (lf 1558297154291458074) (lf 3522871)) (node (lf 122606218076311) (lf 139100905971885) (lf 130307766132901) (lf 3506553)) (node (lf 819750800968704134) (lf 9445602264933327044768) (lf 1144045712696787118) (lf 117658348077086)))) (node (node (node (node (lf 4630585349) (lf 1925155) (lf 4630585349) (lf 4630585349)) (lf 8560118005452542083208) (lf 56630687948871) (lf 2039929)) (node (node (lf 113810124972175) (lf 136353804124246) (lf 113810124972175) (lf 113810124972175)) (lf 97318390276241) (lf 6510223439) (lf 3293443)) (node (lf 118209782145159) (lf 9150449853405433594024) (lf 14832738461) (lf 3244363)) (node (lf 88521223381137) (lf 106115691405471) (lf 1071984270166999206) (lf 98965710602256))) (node (node (node (lf 1105927) (lf 138549740404776) (lf 1105927) (lf 1105927)) (lf 4094009381) (lf 12175328519692063703106) (lf 141304224768237)) (node (node (lf 1204243) (lf 136354877866086) (lf 1204243) (lf 1204243)) (lf 1387141674136010772) (lf 14698569875) (lf 3522845)) (node (lf 120407194837147) (lf 35738222026781) (lf 105785658223678075989245982) (lf 3440993)) (node (lf 88255274414894044026257412) (lf 9371810785588751548590) (lf 1958123) (lf 1597592))) (node (node (node (lf 1140924423) (lf 123157516910646) (lf 1140924423) (lf 1140924423)) (lf 7449485359) (lf 7315628109) (lf 210015244501054)) (node (lf 86321931657349) (lf 170427993604118) (lf 122609976533143) (lf 3260715)) (node (lf 121508719763613) (lf 106115557187741) (lf 1585320401457348688) (lf 3375473)) (node (lf 56628540153895) (lf 141300197744817) (lf 1957999) (lf 125354795368476))) (node (node (node (lf 86321394720901) (lf 14362894422) (lf 86321394720901) (lf 86321394720901)) (lf 1450033) (lf 7449731143) (lf 141304358969569)) (node (lf 10256632915856606773254) (lf 106115288719513) (lf 14832853147) (lf 3375425)) (node (lf 122606218043535) (lf 9298023808194401632412) (lf 1062977070778040484) (lf 3375485)) (node (lf 1384489) (lf 1614019) (lf 1657385143260282928) (lf 10604077086)))) (node (node (node (node (lf 4630683653) (lf 98967321215016) (lf 4630683653) (lf 4630683653)) (lf 10994736881380318609442) (lf 127008023044231) (lf 140754200363192)) (node (node (lf 927837190414786694) (lf 126458870415456) (lf 927837190414786694) (lf 927837190414786694)) (lf 797232803100295312) (lf 663629) (lf 3449251)) (node (lf 10268893321) (lf 1414164371881811994) (lf 1826911) (lf 3359055)) (node (lf 123708011454617) (lf 140200686117047) (lf 136904835916005) (lf 15771762704))) (node (node (node (lf 9597689991) (lf 13087703092) (lf 9597689991) (lf 9597689991)) (lf 12685025453) (lf 1925325) (lf 139105067180221)) (node (node (lf 10403111059) (lf 16644923512) (lf 10403111059) (lf 10403111059)) (lf 103916265447573) (lf 1810629) (lf 3211559)) (node (lf 981886983952629915) (lf 35738221977645) (lf 122610245099679) (lf 3539297)) (node (lf 99517145063557) (lf 1581121) (lf 8389501029) (lf 15436284006))) (node (node (node (lf 2751602697) (lf 136351656640566) (lf 2751602697) (lf 2751602697)) (lf 7449600047) (lf 14027432077) (lf 141304358887615)) (node (lf 10268876933) (lf 101717107859607) (lf 1761433) (lf 3391797)) (node (lf 8117414157133615939724) (lf 139100906021021) (lf 17248821409) (lf 3482023)) (node (lf 96218610196615) (lf 141300197728433) (lf 8523735119) (lf 138548935098396))) (node (node (node (lf 112710479126669) (lf 15302418532) (lf 112710479126669) (lf 112710479126669)) (lf 35737416605737) (lf 14027448519) (lf 141304224751809)) (node (lf 87421443301511) (lf 136901614297241) (lf 1810525) (lf 3506497)) (node (lf 8191210140627843104910) (lf 69823350956091) (lf 1892455) (lf 3506557)) (node (lf 1333088032240467976) (lf 1613893) (lf 2056403) (lf 139648580960286))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x132a467c3830785 0x14643ee48d18826 0x234e19983410c9a 0xb9246ac76b0e6d) (w 0x6fc16548d7854e 0xe4c32b40e381c6 0xe641d1822c91b3 0x236e23280848733)) (q (w 0xd8c46ec3030589 0x23863c1872091bf 0x239626888e38e12 0x1c9435087450b0d) (w 0x104c0eb88e789a2 0x23ae3c186e691d3 0x1de2476c52f11b1 0x74c16947798ef6))) (q (q (w 0x6d410f88ef8722 0x1a3c34a86bb0daa 0x23c6000868d0d26 0x1952479c6050b2d) (w 0x6e42e948f58bb2 0x12f423182c90382 0xc940a148f78c0e 0x195a47cc15b02c2)) (q (w 0x23ee391869f0f0a 0x191a47ec0f305a9 0x1e0c3c048ff8c42 0x4cc06881589203) (w 0x3e407f800e9207 0x241e47d84cc920b 0x242615782ad0281 0x242e43883131045)))) (q (q (q (w 0x21a2486c67111fd 0x208a487c67f0cfa 0x8b2488c3070606 0x1ad2489c3970742) (w 0x245639a86b58ef6 0x245e31086750c95 0x21ca188c3111215 0x21d248cc6790ce2)) (q (w 0x246648c88cd0cfe 0x20d248dc7750e29 0xc464858311061a 0x192a485c3a502f1) (w 0xd9448b491d8c42 0x1ecc3e387c9123f 0x248e3c187329243 0x249e2ac89258f02))) (q (q (w 0x24a6183830b1069 0x19cc310836f0c95 0x24b61d2866a9257 0x2324465867510e1) (w 0xec417449199232 0x24c61d882e4925f 0x132c499c9230e41 0x24de0f28598926b)) (q (w 0x1bfc39dc73d0e75 0xf1449dc5591273 0x1ecc18787c4927b 0x242a49fc3110f5a) (w 0xc043d9490b831e 0x212a4a0c9110f5a 0x24a6494881f0626 0x8b24a1c6210c91))))) (q (q (q (q (w 0x25160dc81c1115a 0x1bda4a3c3850cad 0x19cc48e49498f06 0x3de35880f6923b) (w 0xb4c358c8eb0ded 0x6140bc494b878e 0x253e07087d0929b 0x5ea4a8c2950459)) (q (w 0x11a43264953830a 0x53448a855a92ab 0x13fc2de864c829b 0x255e3c18756922b) (w 0x38441d49598e82 0x2576070884a92b7 0x244441e830d103d 0x257e070884e9223))) (q (q (w 0x1c6a4b0c7330ab1 0x87c21b86d90e62 0x259615582c492c7 0x354007496781aa) (w 0x25ae23c84ca92d3 0xfba4b6c3650c95 0x1b6a4b7c18f074a 0xba236dc21f0d36)) (q (w 0xdc4325497183c6 0x25d6312822c92e7 0x253a4bbc379078d 0x24e41e3494f81b6) (w 0xbec41d49798ab2 0xbc4410497b903e 0x8b24bdc97b060e 0x1dec36f497d847a)))) (q (q (q (w 0x221e443800e8dbf 0xba24bfc1e50b35 0xea4116498183ba 0xf1c4a487808753) (w 0x260e338861e9293 0x1da24c2c3090c3d 0x261e37d87698ed6 0xb9a4c4c7830e81)) (q (w 0x188c27e498b8c0e 0x263e0e88052931b 0x247236cc6d9043d 0x255c3c049918a22) (w 0x1a9c39084cc8f03 0x15644c9c73312af 0x3f43f6800e932b 0x1fba07ec103020e))) (q (q (w 0x3f607e8877120a 0xf0a083c5271329 0x1b9c16b47ed8d62 0x3a44b449058d4e) (w 0xb4635882d092d3 0x1ec2358c6110f79 0x20ea4cbc7af05e6 0xc2e4cb82ff0616)) (q (w 0x252a4cbc6130f8d 0xe14169494b870a 0x266e37b83c29333 0x1fb61c287ed05a5) (w 0x1bea4cec5770f79 0x152a4cfc6c90ed6 0x5e424389a189f2 0x184c3d749a38302)))))) (q (q (q (q (q (w 0x149c33787c8934b 0x26a630a87bc934f 0xb4c2658379134d 0x132a4d3c6e70e42) (w 0xb4c37686a30e4e 0x1c8a4d5c3850a4e 0x132c3c287238ed6 0x1e9c1a083c8935b)) (q (w 0xf1a4d7c181030e 0x26bc3d489b18712 0x1a9c39084ca935f 0x6bc2de899c8e43) (w 0x1d740fd85fb0352 0x1bf434f86a10d92 0x1dac386469f8df6 0x10b44cec7370d43))) (q (q (w 0x17c4dac5591367 0x1a7c4d789b78f1a 0xb6c3d684a30512 0xc2c3d882df05fa) (w 0x1a7e0e889ab0a4e 0x1f1c0f783091349 0x19b431082db04d2 0x1a7e34f87c90cce)) (q (w 0x1ba24d7c6210ccd 0x195c16987850ed6 0x6040c889b68dd3 0x26e607987a8936f) (w 0x1b9c16b80eb136e 0x149c25189610d4e 0x1ec4134866d0f92 0x1ecc0fb82f903de)))) (q (q (q (w 0x185c30e869f127e 0x17c3c6469f83a2 0x103c3908960927f 0x128c4b049b78a4e) (w 0x26de25189b69377 0x15d42bc82490ba9 0x13744db87b8937b 0x26fe1b7822c936f)) (q (w 0xb2c30386430989 0x1dac3644643858e 0x26fe1ae89be9383 0xabc304865d05c9) (w 0x1b9e49186e68cbb 0xe0c29482d90ab2 0x270e20589bc9247 0x1ea429488e5084d))) (q (q (w 0x128c32e810b01d6 0xffc38484268cbb 0x269a472c7c3137a 0x1f0c0de822d0c52) (w 0x93416589a4934f 0x7844d385770baa 0x1a9c3e187c703a2 0x7ea353c4a311ca)) (q (w 0x15dc35181a90d9a 0x88421385d50e22 0x1a9c3d681ef0512 0x12e4007865d0f62) (w 0x26f44e183ff0986 0x1440e8840f07f2 0x1f0c2c885930b1e 0xa9c163465d8946))))) (q (q (q (q (w 0x1ecc32e86b08d47 0x1f2433886790f8e 0x121c34f861f136e 0x1ee421184390916) (w 0x14420783f909ba 0x16462c885930b1e 0xf1a32ec5270995 0xccc162469f870a)) (q (w 0xd7c1b9822c8d4f 0x5ec19483b686bf 0x1a6c34c48e58302 0x1a6e15580c28d33) (w 0xb141d382450459 0x269615388d7058e 0x154a4d3c2ad0c11 0x23b429787890e76))) (q (q (w 0x1c9e39e8726936f 0x3444b246ed8dda 0x25961bc865681a3 0x8b24e1c1af03f5) (w 0x128c2ac49c5855a 0x24d649a8554938f 0x19b24e4c4a30ab5 0x18a411649cb89a6)) (q (w 0x1bb637682d6939b 0x1b34388c73d0e21 0x1cf6100842d0d9b 0x15624e7c2890946) (w 0x1a4c00049d18952 0x9841f446938d2a 0x4d40be469584d2 0x7a44e282e493a7)))) (q (q (q (w 0x275615382c2938b 0x1b3a364c8d50d91 0x1a9437746cf8d4a 0x23560f0822c8ddf) (w 0x57a4ebc4a30859 0x1a9437249d9826a 0x276e17986a28dcb 0x109a4eec99d0ab5)) (q (w 0x1b5410f49df8946 0x1c5e38b84368dab 0x8b24f0c3550459 0x1d724f1c36d06b6) (w 0x279639c875d8ebe 0x27a62ad89e78bf6 0x13f24f5c6010591 0x189c2a084fd826e))) (q (q (w 0x17ec352876293db 0xc416246a58e02 0x27c612282c493df 0x582387c75f0e1d) (w 0xbcc4ea49f380ee 0x27de17988d693eb 0x24fcc5cf0aed 0x1b2a346c68f0d1a)) (q (w 0x1bb4267468f8ebe 0x1bb61cf86688d97 0xf9a4e6c5bb1399 0x188433449fb8322) (w 0x27fe1fc842293fb 0x102c2bc4a0189ba 0x128c28489b69407 0x28161d8866e936f))))))) (q (q (q (q (q (q (w 0x1562503c13302b9 0x195a504c4d11266 0x149c41c4a0b8a5e 0xabc3044a0d9052) (w 0x4cc0614a0f896a 0x19ba509c0d31423 0x139c2c84a158756 0x285e49c855a8b23)) (q (w 0x1a40564a19878e 0x287607581269437 0x2cc055845f0955 0x28863c186c6943f) (w 0x572491c0f31245 0xcb43044a23826e 0x24cc2a9432d865e 0x10dc48d872c865f))) (q (q (w 0x18a450a472d8a6e 0x24ce07584ce9237 0xf2250ac28d0789 0xd844f04a25850e) (w 0x289e122837693c3 0x9ec32987810be9 0x121c5004a298bc2 0x7bc134866d1403)) (q (w 0x184c4214a2b80a2 0x138c4524a2d89c6 0x28b63108a2d145f 0x199a168c2d1078d) (w 0x26140288a2d1402 0x163c2c985911456 0x19b424384229403 0xfe450082db1396)))) (q (q (q (w 0x163c30f859300a2 0x108e27188a685b7 0x187a16dc59105b6 0x118c2bb459385e6) (w 0x16f42fa49cb8af2 0x108e2c884229403 0x1eea515c5bd0aed 0x108c33b8a2d89ce)) (q (w 0x195a16dc59105b6 0x2782211c5350712 0x28c61f783eb0526 0x1924300823d0585) (w 0x2740bf4a338486 0x28de04a80b2946b 0x258a51cc5d90ca5 0x17e2095c12b025a))) (q (q (w 0x28ee329812d8f02 0xeea51ec76b0f09 0x166251fc2210446 0x290e2cf8a418ac6) (w 0x291600280030231 0x8b2523c07d02c1 0x27bc4fa4a498bce 0x8f416549ef854e)) (q (w 0x12cc0a04a4b87e2 0xd9446189e0949b 0xd5c1b3822c949f 0xaa40e682c286af) (w 0x14417343678446 0x12242f74a51809e 0x25a61fc896894a7 0x1d6a52ac5630b2d))))) (q (q (q (q (w 0x1d0c2fa876b8ed6 0x29663ab85f894af 0x16fc52bca570b09 0x14d446c4a5b8bb2) (w 0xfc41cd835694bb 0x3841634a5f87de 0x1d0e51e874294c3 0x1d023a2c75f0e89)) (q (w 0x22c09547419442 0x2886207859c8117 0xe7c334858d05c5 0x74407582e6947b) (w 0xb141908a2694c7 0x3841624a27858e 0x299e06c82ca94cb 0x1c32534c04f0b39))) (q (q (w 0x129c21785fb0ed6 0x9841f7470d80be 0xd844f089130ed7 0xfc414c891294d7) (w 0x25413a4a6d87d6 0x278453589130526 0xb8a535ca6d06c2 0xe541164a6f83d2)) (q (w 0x29ce09a833094e3 0xb8a53ac5110c9d 0xa41654a77873e 0x4d40ae4a79804e) (w 0x25f6131897c94f7 0x25f253ec0450b31 0xfc416282cb0552 0x2a062b1859c94ff)))) (q (q (q (w 0x10ba541c6050585 0x18141634a85894e 0x2a261338668950f 0x10ba34cc6990001) (w 0x1dac1714a8b80be 0x7b4173476b8736 0x2a3e14587a4951b 0x602548c4130b11)) (q (w 0x2440594a93812a 0xeee19083ba952b 0xdda1d4c3af0751 0x7241634a97844e) (w 0x2a6e13682e29533 0x2a7631083af0cd2 0xa9c46b826905cd 0xeee46b83bb153f))) (q (q (w 0x17d24f8c9f1058d 0x1c0c3804aa18bb2 0xf163c583c50e03 0x235a551c4a70bf5) (w 0x104c2c34aa58752 0x2aa611e829c954f 0xb1454f89a50775 0xa2c3c643bb854e)) (q (w 0x2aae1cf88d6934b 0x2ab61538a9d137d 0xb8a557c28b0f45 0x167c3de4ab1809a) (w 0x2ad6253878c9567 0x2ade1b483590459 0x19a255cc59d116d 0x1c0c35c4abb8c02)))))) (q (q (q (q (q (w 0x2af64c383c68d73 0x252255fc701078d 0x24c24a4c4230712 0x15ea560c2a70202) (w 0xeac3354ac38bfa 0x1922562c9cd045a 0xb1453f86010b6a 0x46a53fc36507d6)) (q (w 0x732563c2a70556 0x236a564c02d048e 0x16ec31648db805e 0x17b62db85ec8c5b) (w 0x1592210c3f90841 0xfdc206456587fa 0x10961fc8424881b 0x174a2f7c5b70bdd))) (q (q (w 0x16d42ea45d38b6a 0x2aae1768aaa8bab 0x294a560c2f11581 0x36446f4a538b6e) (w 0x172e2d885ca91bf 0x7620edc1a703b5 0xfcc20241d9834e 0x178e2d985e2880b)) (q (w 0x6da0dac1a50369 0xbcc4f741b7834a 0x28ce1b78a3293df 0x23da536c19114d9) (w 0x14cc4b548f78b6a 0x1c36145870c92d7 0x23c2535c19114d5 0x1a5c00048f1834a)))) (q (q (q (w 0x634880008d2f 0x87a011c69d0045 0x1b4c10f46918da2 0x87e36b821e8d3b) (w 0x10da18fc6f1063d 0x1c5421b46d18e26 0x1b5e38c84368da7 0x10da378c71b086d)) (q (w 0x1c7c23e44378e3a 0x13be39484ee88fb 0x13ba23ec78308f9 0x1dec01144ef8f06) (w 0xc7e3bd831e8047 0x1ada356c75f0d59 0x1c0c35746b78e06 0x1a463b986908d5f))) (q (q (w 0x2368c7730da1 0x1dd434e40018eea 0x1b4e3ba86d28d3b 0x1b0235ec7650d79) (w 0x1d9438346c18eca 0x87e3a8821e8e07 0x1aaa36bc7510dad 0x1cc435946ab8e62)) (q (w 0x1c1e398872e8d67 0x1bc234bc7310d2d 0x1bd436246f18e62 0x1bd6441800e8d8b) (w 0x3a220c441001d 0xfdc00743fb87f6 0x1c4e405800e87ef 0x3a1fcc3f9001d))))) (q (q (q (q (w 0x10ec00743fd87fa 0x111e223800e8877 0x3a38ac827001d 0x2194007471990fe) (w 0x1c76445800e8e37 0x3a38fc88d001d 0x214c007472990ee 0x1cc63db800e8e5f)) (q (w 0x3a3a8c87b001d 0x1e64007475f907e 0x3e3e9800e8ecb 0x112a006c00d0895) (w 0x2c2254007800e 0x112e4e282e88017 0x1c005800d110d 0x3ec4434773917e))) (q (q (w 0xe0c47e4775820a 0x1e2c37782d48ef7 0x1e0e079839314ba 0x174c3ccc24d0c95) (w 0xa8613182a08f6f 0x18a44f883770589 0xea417247d38c02 0x209e4c383c29017)) (q (w 0x20fe14685bf1545 0xed2429c413108d 0x18844d7866b04e2 0x21960df82c6876b) (w 0x78c1fd4877854e 0x1edc323487b9316 0x21fe30688b08f6f 0x183c42248838c16)))) (q (q (q (w 0x22c0b3488b8c1a 0x22e0b3808d02ca 0x29c2046c5bd11a5 0xfc41f582930532) (w 0xa4c1cd83ee82cb 0x192a446c165156e 0x175c32a498b8a32 0xf224e2c5fd0b3a)) (q (w 0x9bc0554a718666 0xc41614aa384c6 0xd9e1b382a91597 0xfac5198263045a) (w 0x582566ca7f07e2 0x10ba567c2cb1592 0x27742174ad18946 0x2b4e12485d293bb))) (q (q (w 0x90c4ba4ad588ce 0x19aa4bac64f0c96 0x175c2fa4ad78c42 0x2b3256dc5bd15b3) (w 0x9240e64acd86ca 0x180416182c50062 0xb1256ec64f0c96 0x8b21b3c2a906ce)) (q (w 0x161214cc2990526 0x195a56fc5d903ae 0x18043264ae18a46 0x156c48a85fa95c7) (w 0x29ce1548a72922b 0x17d2572c2890791 0x7ea573c5b10b66 0x1e82574c1a7034a)))))))) (q (q (q (q (q (q (q (w 0x172a575c8bf0532 0x1552576c6f10e96 0x1a3c3b64925924a 0x2bc6291855495df) (w 0x2bce43183a50fd1 0x2bcc1ce839f0ffd 0x2bd617689d495e7 0x1bca57bc6250c95)) (q (w 0x6021a9c353043e 0xe9456b4af98122 0x2bc62818af095f7 0x21a57ec23d0399) (w 0x18344594aff88ca 0x2c0e30688589603 0x1032582c60d10d5 0x161a583c4630066))) (q (q (w 0x18344484b0983ae 0x2c36233864a9617 0x192c233850d0ee5 0x160a587c6211286) (w 0x3438d4b118bb2 0xb5a589c0070016 0x2c38f4b1583aa 0x2b5a38fc8c7000e)) (q (w 0xbb41724b178cea 0xe3e1c786569633 0x2c6e2d885b30be5 0x2c0258ec67515f5) (w 0x240432b4b1f922e 0x1194017840c9643 0x11960738161098a 0x1952591c611115d)))) (q (q (q (w 0x250a12bc25504ae 0xa9c18c4b258cea 0xb12593c2cb0592 0x2b5a594c2a705da) (w 0x9b44df4b2b8762 0x11ec2c14b2d8b6e 0xd945944b2f88ea 0x23342a387fc9663)) (q (w 0xbb41b289d49667 0xb24300864a966b 0x2ce62d98652966f 0x131259dc37f0cad) (w 0x11cc3294b3d8962 0x2c6259fc52b0ab2 0xcc1fb4b19854e 0xce41be83c29683))) (q (q (w 0x3400587188673 0x1a2c3354b43800e 0x2d1e074871c968b 0x2bbe30c8aef0405) (w 0x2d2625880e70989 0x261e1e489870c31 0x195a589c86f1625 0x118401a4b4b8a56)) (q (w 0x2d36305887288c3 0x2d3e13c827f0db1 0x34003800b0e51 0x26742174b51912a) (w 0x2c8659086f6933b 0xe041e3899f0401 0x2d4e2fe866e933f 0x156a5aac7010785))))) (q (q (q (q (w 0x24044a349b39366 0xb525acc73316af 0x1cec2ad4b5b91d6 0x1d063a0820096bb) (w 0x2d7e1b180e71651 0x23225b0c5150ee5 0x175c3294b638c22 0x2496492865696cb)) (q (w 0xbcc4ea89ef0399 0x2da61b887da96cf 0x1bc25b5c38505a9 0xb4a291c52b0a46) (w 0x3438f4b6d8dde 0x1d042c3471f918e 0x19c44a1474183ae 0x2dc627f855496df))) (q (q (w 0x12aa5b9c4890cdd 0x9c44f04b7588fe 0x6445368a6b1462 0x29b630082c694d7) (w 0x3a4cec99d0aa5 0xb2a007c0e701d2 0x2d6c37b4b7786c6 0x17ec4f2855696f3)) (q (w 0x3e06a800e96f7 0x7ba5bec38516b5 0x2dfe2cc859504da 0xf1a2b2c5b90ac9) (w 0x2c841e34b818dee 0x2e0e32d86089643 0x17b2565cacb0589 0x2c345b74b8584e2)))) (q (q (q (w 0x2e2603f8160970f 0x2d9a5c5c3b30cd1 0xb125b3c2f3155a 0x2aa5c6c0e713c6) (w 0x9244fa4b8f8122 0x18845568b670c92 0x17ba5b3c2f30ce2 0x13041654b918906)) (q (w 0x2e56231840c9727 0x160a597cb2f0ab1 0x11be597847308de 0xb8a239c52d0ab1) (w 0x12c4304452d83ba 0x165416d8596965f 0x135c4ff42db8ca2 0x50a26bc04f090e))) (q (q (w 0x1cec3b74143817e 0x2e6607a81d8972f 0x21a5cdc5730989 0x9605880b3004a) (w 0xef25cec0eb05d1 0x2821dcc3b9044e 0x292a023c48f008e 0xef633d839906c2)) (q (w 0x132a525c68114fd 0x10c53e4b9f8a3e 0x264e4c9855494fb 0x27f25d0cb970ab1) (w 0x12a42fd4ba38cea 0xa3425489e8974b 0x17e44f2855a974f 0x2eae4f881cc9753)))))) (q (q (q (q (q (w 0x173c3264bad858e 0x2ec6121864c975f 0x16225d9c4b30989 0x183c40f495992b2) (w 0x16542c88596903f 0x2ed629485588b23 0x49a5dbc5630aed 0x15d25dcc0d700d2)) (q (w 0x2a6a5ddc59f0ac6 0x2ac44fb4a9b84e2 0x104c26849f7854e 0x179c55d8a769563) (w 0x7441744abb83d2 0xdac28c8916977b 0x2f0627f8924977f 0x2f0e2cf85630b21))) (q (q (w 0xfa25e2c59f0c3d 0x25ac23e4bc78486 0x11f647085df0822 0x27323c0c7810be5) (w 0xea4336866b1536 0x64414c83e692d7 0x2f2e33c866a9793 0x10b25e6c8e1099d)) (q (w 0x6844464bcf8e12 0x5a40b7815a911b 0x1404290899282df 0x2f4e0d382d297a3) (w 0x2d025eac5630c11 0x131416582c50556 0x2f5e07383631683 0x2f66293838511f5)))) (q (q (q (w 0x6025edc4e70f69 0x264a5eec66d04e6 0x277a5efc0f30a52 0x1dbc38883f307ea) (w 0x188433743f38c32 0xc1c0e082ca97c3 0x2f961b5864e97c7 0x2f9e0e083010595)) (q (w 0x19225f4c5190c99 0x2fae2e7862106d2 0x49a5f6c3050589 0x2b5a5f7c18d00de) (w 0x2de41e14bf18ce2 0x2fce14383c696f3 0xf1a5fac4630ba5 0x44c26c4bf78706))) (q (q (w 0x2fee2e881ca97f3 0x2e163338b850cd5 0x8625fec527128d 0xf9a5ffc067061a) (w 0x1d9c30c4c019226 0x1ed627287b49807 0x15e2602c24f0ba9 0x1a044b64c078ac6)) (q (w 0x302e1c283c09813 0x17e2606c5ff0c8d 0x1752607c28d094e 0xa242fc4c11849a) (w 0x30564c485869827 0x26aa60bc9270cb1 0xc1430f49ab83ae 0x1ed41f988789833))))) (q (q (q (q (w 0x261a1f9cbdb110a 0x14a42aa47b58682 0x2ede0e08bb690f3 0xf225edc1e5042d) (w 0xbaa60dc2890e02 0xe7c1744c1d92ee 0x144433988fe983f 0x308e0f282e69843)) (q (w 0x2cc2612c379157d 0x2f1c4a14c2781c2 0x70406682c6978f 0x30ae1d882ea9853) (w 0xb12616c1390661 0x7043514c2f85de 0x130c2bc4c3185de 0x29ce1d58a729867))) (q (q (w 0xb0a61ac2670bdd 0x254261bc1c10552 0xcc0e54951851e 0x2c00687309873) (w 0x1a6a61dc7c3000e 0x8b261ec4b501aa 0xeb41d389bf175e 0x31061948140987f)) (q (w 0x8b2621c3a913f9 0x191c1268c458642 0x31040bd4c478c96 0x31262e8857a9883) (w 0x1af407a8b150369 0x2c5636c86d50d2e 0x312e13984910bd9 0x49a626c5270999)))) (q (q (q (w 0x1ccc2a94c4f831a 0x1e4c037880098a3 0x108a629c28d0512 0x104c4734c559202) (w 0x315e0f282e291cf 0x3ec38980dd1531 0x26ca62cc2a7020a 0x305437b49b38946)) (q (w 0x13744064c5b8826 0x317627387aa901b 0x2062432c0e910c9 0x204262fcc5d0c16) (w 0x2cd40e08c618c1a 0x317440c8c5f1036 0x844032879298c7 0x261c0ef8277051a))) (q (q (w 0x35419989bf0e26 0x20440e08c310586 0xa9c40b88650c1a 0x317c40d8c5d1032) (w 0x318e631880705de 0x21da632c28b15d1 0x1c4a43bc2ef01ba 0x2192389c0cd01ba)) (q (w 0x3182633c2ef054e 0x7a452a4c5998b2 0x3186306881894ab 0x67440386a70785) (w 0x1a9c02f87928d4f 0x235c1bc80e1024e 0x7fc02a8701054e 0x206430c87710d9e))))))) (q (q (q (q (q (q (w 0x20040d281a718ba 0xbc462c82f118c6 0x194a0d2cc5d1032 0x161440946a78a4e) (w 0x6960d287aa98b3 0x2ba2631c0e114fd 0x1d142c24c698512 0x144432347458dd6)) (q (w 0x31b630382c698d7 0x144e28985d30c91 0x27e2637c4e50f55 0x1b3c6344c71838e) (w 0x200440386190ee2 0x20643d583070606 0x186440c4c7398ba 0xd941f44c7598ba))) (q (q (w 0x2ba46348277100e 0x2f4c1bc86cf18e6 0x201463a87710dde 0x31746304c77834a) (w 0x77c3898bee98c3 0x314c14682110f26 0xccc4df898704ee 0xb5c0758c73102e)) (q (w 0x318440881c1034e 0xe0c3f18c771002 0x31d43b886ef17a6 0x6944028c5d1032) (w 0x1c4c0708be28e27 0x31844088c771002 0xfa461b89508e27 0x2044389880706ca)))) (q (q (q (w 0xde463b880118c2 0x31d43b886ef17a6 0x31cc0d28805102e 0xccc32647138f56) (w 0x17ec4c384ff0b7a 0x314e14684a90ab6 0xc244038c691001 0x1d9c30c88190cfe)) (q (w 0x1c4c37588eb0d1e 0x1e4c13b89fa98c3 0x1eaa4fdcc6515d2 0x20045f38ae981c2) (w 0xde41c987e313f6 0x1dc437786cf17a6 0x207430688110c32 0xd9433f86751032))) (q (q (w 0x27ee38981a5100a 0x69c37485271019 0x31bc40781a5100a 0x201440e8689070a) (w 0x201c3898c6f034a 0x70457482ca901b 0x1dc43678c691002 0x206430686191022)) (q (w 0x201c389880d0ce2 0x179c62c480d93f6 0x1cb2408c1a70bae 0x156c26484ed0a0e) (w 0x161c23785f10ab2 0x9d40f088130b0a 0x1f8c1bc80951022 0x1e4c46783c305ae))))) (q (q (q (q (w 0x1bbc4c4873b1002 0x9dc144828d0e02 0x261c3b887670ede 0x194433888190c32) (w 0x11be40a8809034e 0x1f3423787ed1039 0x203419989bf06e2 0x205c0d389fb100e)) (q (w 0x31bc40781a5100a 0xc0c3d541a78e26 0x6944028385100e 0x200418387aa88df) (w 0x18643b886cf18d2 0x19d433888071032 0x31845e9846f103a 0x1c4c0d28805034e))) (q (q (w 0x175c28f866c834b 0x11be33c8c18834f 0x156a2c2c4a30bf1 0xc1c5f747138a12) (w 0x1eae252855a8f27 0x30da3e6c18f1801 0x206a3f1c30106aa 0x27fa0d2c1a518be)) (q (w 0x20062cb87ed8912 0x24ca402c60f1031 0xab41714807881e 0x11a412785d29013) (w 0x203e39d89c6901b 0x1972408c5ff0989 0x2f646264813881e 0x205e1488a36902b)))) (q (q (q (w 0x201240cc3890785 0x6960d2880318ba 0x7fa401c39f1745 0x1d0c51c480580aa) (w 0x11e0bb80468e87 0x27da40dc4691809 0x19d45f5481d85e6 0x27de1838c289267)) (q (w 0x2e1a3e9c6210fa5 0x16c457649fb8c42 0x2236340888c946f 0xa9223ec53308f9) (w 0x12b2151c2a30442 0x27da152c4af0872 0x19c44fd44ad8556 0x14ce1d78aba895f))) (q (q (w 0x2e6a23ec49908f9 0x192c3278b370bfe 0x39c1b8851913ef 0x17fc58384c493f7) (w 0xdc44b98b370c9e 0x5824b9c51901ce 0x2aee327880d901a 0xb4a574c2fd0c3d)) (q (w 0x104c2c14aed863a 0x1c863908766960f 0x1ff259bc8ad1685 0x1f1c43088cd1582) (w 0x78c10b4b43909a 0x104c2674b8780ce 0x60c0c2814097a7 0x3bc16b41838302)))))) (q (q (q (q (q (w 0x2fbe12e85e297d7 0x29820dbc6bb036d 0x239a35dc0e11756 0x184445648e781d6) (w 0x300644188c89757 0x30043088883115d 0x182c45f4c0586ca 0xb2a62cc8c31853)) (q (w 0xd262ec1bf180a 0x3174205857b1036 0xb2c543836509ce 0xc0c070806d037e) (w 0x317628e84c49037 0x317e21d844707ee 0x230a630c40d0989 0x226a632c8ad0c22))) (q (q (w 0x1ffa634c52f0a52 0x31a663487ef0a4e 0x3012637c6111289 0x30a45274c0589ce) (w 0x844147895118e7 0xb1c3038c5f009a 0x47c60284ad0382 0x139c40d830301c2)) (q (w 0x31d61b1835506ca 0x8440ef8c7313c1 0x317c033812707ba 0x12b40e082c70c0e) (w 0x139c40d830301c2 0x317e63a836306ca 0x3182639c42100a5 0x31862a6843d09e2)))) (q (q (q (w 0x3172602cc5f1809 0x179c2cd4c5d881a 0x1c64306888698bf 0x2f9c2738bff0e33) (w 0xc0c07082c50556 0x77c38c4bff851e 0xb141558be709ce 0x19ba38cc0e10606)) (q (w 0x147c6348c758bce 0x1fcc079899298ef 0x31e630688591122 0x225c63dc0f30999) (w 0x238463c87fb10be 0x31da63ec5550e66 0x8a463e8c690732 0x46c1388a6898ef))) (q (q (w 0x1a1208dc12707ce 0x10e43268c6118ea 0x13fc262840d08c6 0x1f3408d83d918ee) (w 0x1c645ff820d0b4e 0x137c40d8229051e 0x18045948be709ce 0xb1415586070c0a)) (q (w 0x38460282cb0372 0x183445f411b8606 0x46c11689450e33 0xb2c0dc82c50552) (w 0x139c0708c050606 0x254463788c28237 0xb2c1f88a7f051e 0x16d43248c5c94d3))))) (q (q (q (q (w 0x232253fc43f0892 0x25b444187dd0a12 0xe646348c7d09fe 0x63c53f895107d2) (w 0x2f9c40d8a690332 0xb1415486070c02 0x2ca418182cb0372 0x137c27380e1180a)) (q (w 0x1c64456411b8236 0x29a628487dc9037 0x133253fc60d1139 0x228a5ffc0f30a6a) (w 0x46c0708be714fe 0x182c4524be789ce 0x228c5f38365180b 0x226208dc4e70236))) (q (q (w 0x16dc5244be78c16 0x1d9262ec59d1493 0x1e7c0058007001a 0x318633889ae8ecb) (w 0x17cc2fc8235146d 0x31de4938a3898df 0x28d2617c2a7185d 0x92c6224a358766)) (q (w 0x254c0ad815d04de 0x4b432c4c4582fa 0x14c62988652825b 0x155263ec6030989) (w 0x4aa63fc559089e 0x694346412b834a 0x60d280008d1b 0x1a4a34cc1a50d31)))) (q (q (q (w 0x69434b4693834a 0x1b660d286d88d2f 0x1b6a045c1a50115 0x69436a46db834a) (w 0x1a460d286908dab 0x87a34ec1a50d39 0x6944b1421f834a 0x2d3e0d28b4e92c7)) (q (w 0x2c521a9c1a506a5 0x137c44b41a5834a 0x139c3dc4b158f8a 0x2c54641c4dd1903) (w 0x282e1c48a0a962b 0x1b6236bc6d70e55 0xa0c4b1472b8d2e 0x321647982e68507))) (q (q (w 0x1e2a643c4a50f45 0x282e1c48a0b16aa 0x19625aac4a30259 0x2c3a84c898a4e) (w 0x322e450800d000e 0xf0c1e4837b169d 0x125c2088426991b 0x324628887ba991f)) (q (w 0x324e278848d1875 0x2b5a64ac60d0f89 0x119c33a8ba31926 0x324e1b28b25123e) (w 0x325e3ad87690c31 0x24cc27f852918f1 0x247c26387c30732 0x324c1d287a9073e))))))))) (q (q (q (q (q (q (q (q (w 0x30ea63cc91f1922 0x32464d784f10a86 0x31e43e283051725 0x119c33a8c910f72) (w 0x324c1cc8249123e 0x31e61b28b250f86 0x2c941248b93123d 0x1f0c649839906ca)) (q (w 0x75c4d28a569727 0x120c24887bf0162 0xf4c2868c3b0bca 0x31e42eb8b931282) (w 0xe643d88243049e 0x119c2de8c93073e 0x1f0c1b2891f164a 0x23f43d443d3877e))) (q (q (w 0xde41cf83a50f62 0x864014821291fb 0x250630086468053 0x295e127824d02c1) (w 0xfb2060c0c11499 0x3da121c24d0486 0xbbc4ea40f78002 0x79c20f8598949b)) (q (w 0x149429087169727 0x3741788a9898f3 0x324e1d4866e9923 0x131264cc2ef10c9) (w 0x7445104c9b81d2 0x10fc2738c3a993b 0x192264fc449088a 0x22fa650c5b50b76)))) (q (q (q (w 0x1144ff4ca38c1e 0x12ee25d8608994b 0x3284653c60b1185 0x327c45f83d7079a) (w 0x165c0288594879b 0x32a62dc85b700a3 0x2fe2655ca510b39 0x183c4244bf9883e)) (q (w 0x32be27388be995b 0x32c607d81050de9 0x1922659c4e11141 0x183c461884906ca) (w 0x32d62da85bb0c16 0x185c2d54cb7917e 0x186c45f4cb98afe 0x7ec0d485771972))) (q (q (w 0x32e641985b90b6a 0x30ea65dc61b0b55 0x32ec2bb80331962 0x16d42248445087e) (w 0x2174174857f0b72 0xce0e8883303ae 0x16d40198cbb0ae9 0x9dc65c857f0b72)) (q (w 0xce1f188ad079a 0x322c46385d90b09 0x186445f86830cf2 0x1a3c367876d0ec6) (w 0x111421f82770066 0x1a0e65b80338892 0x225429384a31475 0x1764341827709ba))))) (q (q (q (q (w 0x32dc27188a0996f 0x16d463546838d06 0x19a44634c6b8b76 0x16dc2dd80330d06) (w 0x19e43344033879a 0x16dc1e687190d07 0xb8a65bc0330b76 0x18340194cb983e6)) (q (w 0x32f630a88489977 0x230a65fc033060a 0x32e2660c67f14b6 0x328265cc81d054e) (w 0x330e11488c3149e 0x21740eb8cc114b6 0xf3411482771972 0x231c01988330afe))) (q (q (w 0x32f40198719196e 0x32ec45f40338066 0x3282019c033197e 0x8a44618a4f0cea) (w 0x296e06d81268e33 0x16dc1e686831851 0x19d465a4cb78b76 0x1a0c45f8cb71186)) (q (w 0x32de1e685b70b76 0x322c2548c970bf1 0x1d9413b8cb50d02 0x10fc22484450536) (w 0xcc65b88c70bb2 0x111461d8caf1186 0x2cda64bc43f0892 0x104c2134cb58c22)))) (q (q (q (w 0x13741ff88951973 0x16e42da85a50aea 0x1d6c3508cb51977 0x111421f84a70bf2) (w 0x2cba65ac5d90892 0x2cbe15385b90b76 0x1d9413b8cb51851 0x10fc22484450536)) (q (w 0x32dc4638033192e 0x18446618cbc8067 0x10fc2cf8b370c36 0xcc45a8449088a) (w 0x164465989fe8c37 0x16dc30d85951952 0xcc45a85b9088a 0x1d961538cac8c37))) (q (q (w 0x1f6e4618be90fb5 0x10fc22284491875 0x10fc30c8cae887f 0x15dc61c8574966f) (w 0x325e30d8ca29873 0x14d4651c66f118d 0x49a657c4d10a3e 0x102c01a4cb381ae)) (q (w 0x102c2bd4cb580ee 0x32f607784cc996f 0x2c646588c910b59 0xa9c17181e50c36) (w 0x10fc64b88490606 0x186e01988b5079a 0x186c2ca840f195d 0x42408088950ff2)))))) (q (q (q (q (q (w 0x16dc2dd8b1901d6 0xcc45a83cd0b72 0x2cdc3b388e1087e 0x153230dcc971092) (w 0x231c334866f0cf6 0x16dc2dd816317fe 0x32be2638449088a 0x32fe06680dd0de9)) (q (w 0x330606c80cd0281 0x60404f80a9024e 0x1114115822902fa 0xc0c0c783cd0892) (w 0x10fc08184d3087e 0x2122054c44513fe 0x32ba054c0a9192e 0x186c3b3885d11c2))) (q (q (w 0x1fe41e68895166e 0x137c21f40a98152 0x1fe2054c0a909a7 0x23840938caf031e) (w 0x1d9c42e830301c2 0x325c59b861b1092 0x13c022843f079a 0x22d4054841f112a)) (q (w 0x17c3cf40a98066 0x10c0938201033a 0x8240f78833009a 0x16dc2ce859503a2) (w 0x22d413b85b90452 0xc0c30d80a90066 0x10fc64b884901c2 0xce59b87710d9e)))) (q (q (q (w 0x2982054cabd0c31 0x1aea1e6c2a705e2 0x19a221fc2a705e2 0x1834456461b86f2) (w 0x2cde112829c8d77 0x22fa64bc0330452 0x168440d4caf8152 0x15da40dcc970b46)) (q (w 0x8ac11488ad128a 0x1dc24a2c5b90b6a 0x25144244b6d96da 0x325c661c60f0c1a) (w 0x206c2c888bf198b 0x206e2dc88a10b6e 0x16ec1bc83851945 0xd043ed4ca38b6e))) (q (q (w 0xccc2da85bb0686 0x33142d086ba8fb7 0x13844ff46bb992e 0x22fc2d18ca90b2a) (w 0x16e422285b70d76 0x22d235dc81b192e 0x206e48086bb11ea 0x23d617d810105d1)) (q (w 0x22d45e6c4131799 0xe044b14ca98d76 0x231c2a3866e998b 0x3e40df86f4998f) (w 0xe1466387f88deb 0x16dc2dd83790706 0x261428c8374998f 0x8945b786710c8e))))) (q (q (q (q (w 0xcc2da822b0b76 0x212430889449993 0x21bc66488c30686 0x128c65d49458066) (w 0x1bec3508611115a 0x22d413b89450792 0x3324461886f0d76 0x138c45f49458066)) (q (w 0x45608a82e89977 0x22fa664c8e111a1 0x2662661ccc3193e 0x332e3b886ef03ae) (w 0xcc437827712ed 0x106407a84ce999b 0x894661829c8833 0xa72661c0330452))) (q (q (w 0x8a4019822503ee 0x1dc43808ccc999f 0x16ec3344ccd8c32 0x33366668cd18b6e) (w 0x17ec669c5bf1185 0x1ce4199875d16de 0x147c2518559127a 0x22b4334866706f2)) (q (w 0x20cc66688bf0b4a 0x16d42db85bb199e 0x330c019886f04ee 0x19c466988ac999b) (w 0x9dc6574ccf8b4a 0x3192657c03310de 0xa7465785a50ce2 0xcc1128cc3199a)))) (q (q (q (w 0x333c45f4c658452 0x1da43ae86190bf6 0x128c2ac87370e72 0x1da428f866e8ed3) (w 0xde413b85b70b76 0x894114829d18ca 0x1da66618ccd0066 0x31625bdc50916f5)) (q (w 0x1da445086770ce6 0x9dc5388ca08cef 0x1c04653803310de 0x32ec33b86190ee2) (w 0x2cda33bc7691142 0x2afc3b147698066 0x13844508abf8b0a 0x1764019886f04ee))) (q (q (w 0x1aec45a8677118e 0x1fe408a885c89c3 0x13841bc8389070a 0x19dc463803310de) (w 0x4566618c97041e 0x16fc461867d18d5 0x1d5c2c285f51142 0x22b413b8b071312)) (q (w 0x330c64b85d90b4a 0x1aec45a8677118e 0x138408a889489c3 0xe1413b80a8822b) (w 0x45445f8677118e 0x2122270c03310de 0x138442e860f165e 0x2a2270c115117e))))))) (q (q (q (q (q (q (w 0x22fc13b82e306f2 0x2a6019886f022a 0x8a4112820f0539 0x2a60198cc30152) (w 0x22fc30c881b0ecd 0x89633b88c7022a 0x231c054885d070a 0x2a6019886f0cee)) (q (w 0x1864665876510b9 0x22fc35d88b51066 0x231c019886f022a 0x2172054c0a90cee) (w 0xde41c28ca9173a 0x22fc30c8767044a 0x231c019886f022a 0x83c27088950cee))) (q (q (w 0x2172054ccc30152 0xf1c6638609054e 0x1dc43ed87011092 0x16ec2588619130e) (w 0xcc43782770b72 0x2a40e88c14822b 0x300c35d88b50826 0x1d5208ac115112a)) (q (w 0x12ec4ed420f8db6 0x8a42dd81f5054e 0x22fc10286bb0b72 0x32ea112c0a9022a) (w 0x2514463429d822a 0xcc43782771296 0x8940f1885d03a2 0x2a4104829d1142)))) (q (q (q (w 0x22fa112c115117e 0xf2208ac11509ba 0x22d413b87db18b6 0x21bc05481d10d76) (w 0x225411288490066 0xce1148769022a 0x1764353880f0f11 0x138c34340a98a4e)) (q (w 0x128c2938552822b 0x170c2e08962844b 0x104c4d68a38853b 0x16dc2dd86ec8977) (w 0x19de64f8c2889c3 0x12d4157810b1425 0x10bc229855a8d77 0xa241e046ed893a))) (q (q (w 0x19de33b88c28783 0x17ca3b2c5e10da9 0x1dba11ac5f9046a 0x13823b4c619101e) (w 0x2da432644e18cea 0x12842ad84ff0a0e 0x27223edc5b50b76 0x1a7435f481b89fe)) (q (w 0x11c423a8426915b 0x22b645681d8928b 0xdfe1c3837f0db1 0x1f0a1c3c9891805) (w 0xbc446b494b89ca 0x27a4edc7c30202 0x8a43c9812700ce 0x33043e18307088a))))) (q (q (q (q (w 0x1f0c22488e502fa 0x27e114822b076e 0x2282114c0e10f85 0x3264658422b9296) (w 0x1d9a450c2a70f86 0xde44ed494b96ae 0x1fe44a5885d1642 0x1dc438082891362)) (q (w 0x327c45f88c70c32 0x193427f82249297 0x252c437867706ca 0x1cec29385b50b76) (w 0x8ac46386190ede 0x19de4198c9f117e 0x1d9a4a5c9011471 0x308c45a86191992))) (q (q (w 0x22843e18307054e 0x8ac46385270cee 0x1e7a450cc9f117e 0x11dc63f8b210506) (w 0x27c12e865d031a 0x1fe45b6865915c2 0x2df45ff838501d6 0xefc59d88a110ba)) (q (w 0x152c3e188810b5e 0x131c22484450a9e 0x1d9c48088e10a4e 0x231c30c876f0e76) (w 0x19dc64f88bf0456 0x27c08d886e813f 0x8ac2a787c30cee 0x27e64f88bf195a)))) (q (q (q (w 0x19bc2a68ac11959 0x11142db85bb06f2 0x327c45f87c30892 0x8ac2a7809f098e) (w 0xa0e14483c684bb 0x111630c87710e02 0x9744198c9f117e 0x12d443d425d90de)) (q (w 0x16ec43b8cb10c12 0xa9c3e182fb0b72 0x327c45f8cad04ba 0x11260368cb284bb) (w 0x22fc12e84e1194d 0x328a12ec09f193e 0x193427f85550a3e 0x16d42dd89870666))) (q (q (w 0x217430c876f0e76 0x8ac64f88bf04ba 0x1c0414483c70512 0x327c45f86190ee2) (w 0x25dc668809e88ef 0x1c042a7868b0512 0x22fc43786190ee2 0x2da2270c22b193e)) (q (w 0x13fc4b1864d0a06 0x16ec2ac85550936 0x1f6c44085b50b5e 0x14844b145b98456) (w 0xdec2dc86778a4a 0x261c1e18255050a 0x1dc438088810b5e 0x18643b7873b0fb6)))))) (q (q (q (q (q (w 0x327c45f825d10ba 0x1bd416545af8456 0x2cc0488cbf0f26 0x193427f855b092a) (w 0x63403785af0666 0x314c419879f060e 0xcc2da85bb08ee 0x1dbc39d88490f86)) (q (w 0x1dec3fc876d0eba 0x217430c87710dde 0x8ac64f88bf04ba 0x16ec30d83c28067) (w 0x1dc4380809f0b6e 0x327c45f886f0c32 0xccc5f18baa84bb 0x1a2c114883304ba))) (q (q (w 0x1f0c01988c309c2 0x327c43788490a9e 0x182c38c40338456 0x22fc424809f0066) (w 0x3d43494033993e 0x22fc3078032813f 0x209c30c4033993e 0xcc26988948453)) (q (w 0x8ae11d85fa8067 0x17e212ec4a30aa5 0x2b72238c47b08e2 0x5e223bc3650d02) (w 0x87c379447b826a 0xd8c567421f86a2 0x307a1a8c30301b2 0x1a041f844d385ee)))) (q (q (q (w 0xa2457344e186ca 0x1f1c1e987c88b5f 0x6641a843d38f5e 0xbdc1cf82e486a3) (w 0x16de4d285fa8b6b 0xb922dcc96507d5 0xe6c11645bb92ca 0x186e01982e5072a)) (q (w 0x76009801d0405 0x1bce3e382f110c1 0x15ea37ac1ab11e1 0x6bc37a47198b9e) (w 0x1e4e04880528deb 0x1e7e3d78b310f61 0x310a3e1c31d0cad 0xcc1d447db8066))) (q (q (w 0xa0413d86d48753 0x210c48f88a48ff3 0xc0c1654827914e 0x21261cf8b169067) (w 0x21a242ec681114d 0x21d2437c6750ce6 0x1faa42ec86f10ba 0x188433a8851140a)) (q (w 0x214459587ea90df 0x21ee07784ce90ef 0x10aa440c39f0cd5 0x1622215c41500b2) (w 0x41438e458983ae 0x2a644f88aa501f6 0x218446686f3054e 0xcc42687c71162))))) (q (q (q (q (w 0x67c1de83ea912b 0xe621dec0330606 0xcc11643998066 0x22860198912845b) (w 0xd7a225c0330895 0xcc4f1435f8066 0x22fe01989bc916b 0xd5a461c03313c1)) (q (w 0xcc52f43578066 0x23c6019897c918f 0x26fa489c033156d 0xcc56249658066) (w 0xeee01983ba92fb 0x2a924dec0331559 0xcc51849bf8066 0x202e019880a93b7))) (q (q (w 0x2b32003c033000d 0xcc0b249e18066 0x25d6019897482cb 0x2a14cc0330531) (w 0xcc006400b8066 0x278e0198b8c801b 0x2d9a509c03314d5 0xcc4b54a318066)) (q (w 0x28e60198bc892d7 0x30fa446c0331119 0xcc6234a5f8066 0x2546019895094d7) (w 0x1f32552c0331889 0xcc64947cd8066 0xce01988d4955b 0x1f9c41e8b1d109d)))) (q (q (q (w 0xfcc05c80f691ab 0x178c13d85fa81ef 0x3e438e4ab78be6 0x2b365de81fe958b) (w 0xba2567c0070ebd 0xbc41624ae78222 0x17ea58ec857054e 0xe0436c4b218512)) (q (w 0x2cde54d8aac965f 0x174a413c82710d1 0x584326846914ae 0x2d9e006871c9677) (w 0x2da61b886211675 0x2b3a5bec0d9030a 0xe62567c00d0016 0x2e361f583f1052a))) (q (q (w 0x25bc5c6835912a1 0xc3433a87e7031e 0x1c0068714861b 0x1f8c31285128e2b) (w 0xa3c519895112ea 0x8b2270c36509c2 0x31040c045138766 0x301a3f1c0ff0136)) (q (w 0x2c5b34a338b42 0xcfc36c4b67800e 0xecc56b4335866a 0x2e766258180971b) (w 0x19b25d5c3b317b9 0x188459b4bbd8766 0x1f403f85d2966f 0x31d25e4c1610c9a)))))))) (q (q (q (q (q (q (q (w 0x2eac4be4bdd8766 0x6140c6878e980f 0x1f2c0cb8790982b 0x7045194c15982a) (w 0x14b61d4852c983f 0x5ac1af82910155 0x30a603b815b02c2 0x25c261fc0950155)) (q (w 0x4d41164971820a 0xd7c0b0815d00fa 0x17b422181829883 0x70452641839896) (w 0xeb41d3822c949b 0x18040e08bc8874f 0x2f261b882c50596 0x1532621c3d30f65))) (q (q (w 0x311656b89fd091a 0x311e0ef809900a5 0x193a62cca570c99 0x30c444e4c5b848a) (w 0x4cc5524c659086 0x31ae4b2864a954b 0x31d62a085491915 0x308a649c067188d)) (q (w 0xe041694c97855e 0x1c5264cc5e317de 0xe5411647158016 0xd7c53d822c993f) (w 0x96612c81d894f7 0x1e7e3d9879f0f8d 0x6e4042860112a9 0xb2c0b082c51792)))) (q (q (q (w 0x1a0427040e381c6 0x215c59888a489c3 0x2b9e0f18ae692ab 0x327a552c0f91549) (w 0x19c1084bc98736 0x1b140ec4c9f83be 0x1b16632885683b3 0x3162632c5e10be9)) (q (w 0x9241164c5986be 0x113e22784269943 0x20062d188010b31 0x29aa651ca530b2d) (w 0x27942fc4ca7875e 0x2b0429487fa9953 0x32be3ba89be995b 0xa9c4f8861b0775))) (q (q (w 0xb144b28a268c37 0x32c66528218944f 0x23cc49b827114a5 0xb9c30282e90b46) (w 0x32ee2d1861e9967 0x221a65fc1bd13f1 0x29ca660c0f901fe 0x1dca539c22d139a)) (q (w 0x15040a04cc38a82 0x11f42088bce998f 0x299e1b88a66979f 0x8b2665c2630301) (w 0x259461b8a8313f2 0x30de10b821b04c2 0x2e361658b8d12c9 0xb6a666c19b07cd))))) (q (q (q (q (w 0x1c72667c5a30bce 0x1752668c06d00ce 0xb2a231c57708c6 0xed2669c0d9116a) (w 0xb2c1ae8365171a 0x33563808762971b 0x335e25785d316dd 0x336632a85d70b2d)) (q (w 0x8b261bc1c1186d 0xb1416582a90372 0x2f2a66ec8b519b7 0x9f41e34bcb874a) (w 0x33862f5866e99bf 0x3192661c5491985 0x2b642cb4c6584fa 0x2b1607f8ac495b3))) (q (q (w 0x2c42671c5d70b35 0x17944ff4ce58826 0x604625866e99cf 0x20060f288009897) (w 0x23ca674c91b0459 0x79461182e90cbe 0x156c49c83c899d7 0x33be52883f899db)) (q (w 0x3312678c5a319d5 0x6142244cc586f6 0x128c19788d08893 0x25441eb8808865f) (w 0x274e1d589d287af 0xb9a1d6c3ad05d5 0x4dc0ad4cf381f6 0x338e2078ce299eb)))) (q (q (q (w 0x8b267bc28d078d 0x33da67cc2970522 0x228a67bc4a91276 0x21c448c86810a4e) (w 0x27fc2ce4cfb8c5e 0x33fe1468ba499fb 0x27f2597c37b165d 0x26ba680c5e70766)) (q (w 0x173c4a14d038bca 0x341e00a82b69a0b 0x87a424c8491195 0x3fc38d4237846e) (w 0x1b9c2a9471b81f2 0x34261af864a8dcf 0x27962f989e50ab1 0x1bd22c8cb650b21))) (q (q (w 0x1b2410146f5835a 0x342e02589fe8d93 0xe62686c05f1509 0x17c4eb4d0f9266) (w 0x19a42468ad69a23 0x1fb45bf4d138c42 0x34563ae85848fdb 0x5941f783590531)) (q (w 0x25f268bc39d0322 0x2b5c1d989651a0a 0x9b613685ec92fb 0x892682c0990459) (w 0x17844b149e793ce 0x25464a882189a33 0x311268dc5e71745 0x343c48b8ad709e2)))))) (q (q (q (q (q (w 0x34762f38596988b 0x346a651cca30b31 0x346e48983690732 0xb5a68fc5d30c99) (w 0xcc68e47458e8a 0x260c3e44d1d845a 0xeac2894d21862a 0x144e20989aa8757)) (q (w 0x16424d5c3a70301 0x2f0c3df45918bfa 0x30e2691c5d70bb2 0x2e0261cc6470bfa) (w 0xcd40e9899911d6 0x2e061c282890d2e 0x191e323845d0f6d 0x27e21d6c1e90759))) (q (q (w 0x296262dc5cf18b6 0x296624c847d0bbe 0x24e64d889391769 0x74366c6cd15a1) (w 0x2e7450240138026 0xf2200ec3b10202 0x35c4f949b19276 0x2e763ae8b2093e7)) (q (w 0x27404c827319f9 0x2bfe0178afe99fb 0x25c2648c2a71921 0xbec5c3497185f6) (w 0x28d62a48a34970f 0x1382539c8b514e5 0xbf467844e18602 0x349629789d099e3)))) (q (q (q (w 0x1f8a1dec67b0779 0x88459b467b8012 0xf5e1f183d68fc7 0x33f214ec5b10539) (w 0x18042dd4b3784d6 0x38e1b880e28b77 0x3425e7c499179d 0xc5ca4cfd86e2)) (q (w 0x181c26285731682 0x146416286010c9a 0x2e561b880e70596 0x19ea4b9c9fb12e5) (w 0x32c552467b8886 0x27ee0c38c288197 0x1ec2552cc250e7d 0xbaa614c31305fa))) (q (q (w 0x2c344a14d278c02 0x250c1b38ca0961b 0xbc454e89bd0586 0x83e10785e2953b) (w 0x2a725e6cbcd116d 0xd741b34a9d854e 0x1b36366820286cf 0x2ef65398cc31779)) (q (w 0x32862a483b319c1 0xa9c64889f1195d 0x179416d4caf85e2 0x239216dc5630b3e) (w 0x1d7437548e59996 0x332e4b28cda8dd7 0x40417d860505c9 0x259457b822c99c3))))) (q (q (q (q (w 0x34a62fe864a95ef 0x212c695c615115d 0x34be4d487ae9a5b 0x2842698c6151095) (w 0xe40ed4a11896a 0x143428a87148073 0x149c5f887c88e2b 0xf1c2ac83790a3e)) (q (w 0x1d84699c7010e76 0x128c2eb85f90ec6 0x138c3dd8bc30512 0x34be69787c50f5a) (w 0x344a654cca90ab1 0x14a446a4d35873e 0x1b0a46ac51f0a4e 0x11e40ed808f0d56))) (q (q (w 0x34440fe803b04b6 0x1e3449f89a50146 0x1ec425187a91a2e 0x23e28c8be48077) (w 0x26a20fecd1b122d 0xbe433f861f0b3e 0x34bc3d787b10f66 0x1aae26384e888f3)) (q (w 0x24fe1f6829312e9 0x23fa23cc4790f89 0x213a3ccc6210f32 0x114c20249758c1e) (w 0x345e1fa865c97cb 0x8b24c5c98b0f4d 0x145461d4d1b83d2 0x34de69a8d2f8a1a)))) (q (q (q (w 0x11e469cc60f0f5d 0x34ee04b818088f3 0x25c0c084810165 0x1734203857a9a7b) (w 0x350630788429a7f 0x32ca6a1c5a315d1 0x32ce0f282fd19e2 0x168c400804f126d)) (q (w 0x33c629389929003 0x8b25b0c50d16c1 0x3ac083426384c6 0x350a6a3c4a31a8b) (w 0x127c2f9467d8cfa 0x352e25181069a93 0x3536187867f1975 0x27ea1bfc28506fd))) (q (q (w 0x70c50149fb80d6 0xfe449b4d4f8ac6 0x6ec5ed43fd87fa 0x42c1fe82dd074e) (w 0xd1436c42dd8222 0xdfc1e44d51866e 0x17046a4437f8786 0x1b626a4c531086e)) (q (w 0x31326a9c33b0692 0x11642064d5591c2 0x356608883ac9aaf 0x19642eb8a210995) (w 0x1eec6a387c89ab7 0x350c33e89831966 0x34e43e285a31852 0x1d7a23cc4790f62))))))) (q (q (q (q (q (q (w 0x34c503467d81a6 0xadc11883c881a7 0xc3c65d4231867e 0x281e2518b208ebf) (w 0x23f40fe8d131a5d 0x30a630787c491fb 0xd044c54d398f5e 0x204c521498b8666)) (q (w 0x1e1439186150f7a 0x1e2c377899903a2 0x138c3dd87b317fa 0x1c8e23c87af1a72) (w 0x1e165b58b991331 0x18543de8b651785 0x34e427187bb0a4e 0x316c61c48138f5e))) (q (q (w 0x8942f984ff0b7a 0x167c5e185d70946 0x1cec30a87bd0ac6 0x204c3c387890eba) (w 0x1ebc3918d4d0cfe 0x1c8e69c84e30f76 0xecc2f28d2f14d5 0x14a45f88c610f52)) (q (w 0x204e33886210a3e 0x12e4325832317a9 0x27e45198d1d097e 0x6a430a87bd0ac6) (w 0x1884338898b056e 0x14646844a338b46 0x1b8e40786e29487 0x28cc30a8ab31a41)))) (q (q (q (w 0x1ebc16687b30dc6 0x1eec39187c91026 0x11e669c847909c6 0x145461d82db1351) (w 0x1f2423c81fd0a1a 0x11e63d78d390e46 0x27fa371c5fd19b1 0x16642cb84890016)) (q (w 0x188c2628033080e 0x16842b185ff0c4a 0x203e30788a28e47 0x101c005800d07ed) (w 0xfd42654a338816 0x188c25984fc87eb 0x6ac0d244cb8a32 0x32cc57441a5835e))) (q (q (w 0x2f6426644fd8b46 0x2d966aa87329567 0x290a0d2c3f30349 0x28025b5c6211a02) (w 0xecc13a4a0184be 0x179c0f08291012a 0x233a5ccc1871882 0x31825ecc3330dee)) (q (w 0x153261cc5e50a92 0x290a2a6c439087a 0x18843388bc30bce 0x32ce2eb8a0498b7) (w 0x336630c8b971391 0xae017802b0159 0x116422e8c0d0989 0x1b543608784981b))))) (q (q (q (q (w 0x17e42e487648d83 0x1c5c3fc849f0bf6 0x1a4c07884cc893f 0x1e160c38c408b93) (w 0x1eec2518d4509f9 0xf44e74c4189c6 0x342620a805909a2 0x4a07bc0f70999)) (q (w 0x342407b4013803e 0x128c49c852711c2 0x26a200fc2890026 0x7c3ab8c131a46) (w 0x66c2db401f8946 0xdac04785b90b7a 0x1afc2f081da811f 0x1fe40008ca91386))) (q (q (w 0x31c6aa85c901e2 0xe3c04787a70192 0x2404350875d0076 0x6bc36786af11c2) (w 0x1cfc39987370e72 0x187c2cf85590f7a 0x7c3d9867f05f2 0xfcc2bf8c410f5a)) (q (w 0x1eec25185270f82 0x1f243d782cd09c6 0x197200fc4791a72 0x266432c81d119c6) (w 0x149c47588e11202 0x35343d98961070a 0x128c3e485270b46 0xee3d884e30f76)))) (q (q (q (w 0x3d405c8b811279 0xa241c288150026 0x4e251852707e6 0x192c55d859f0b21) (w 0x19fc28c818906d6 0x19641c6849e811f 0x18543de8d230a62 0x1a4c2ac87390eba)) (q (w 0x128c29387c107e6 0x75448240b98192 0x23c3d380b901ea 0x11f465e8bff0f52) (w 0x1ecc29388e11202 0x31427187bb0026 0xec3d689610f82 0x1eec25187c90a4e))) (q (q (w 0x11e400f87b109c6 0x1ed2009cd390f5e 0x34dc0fe401f8512 0x141c4b1403b8cea) (w 0x2e633a88fc811f 0x3de25182891361 0xec3d687b31316 0xee33886211a86)) (q (w 0x1edc0d7c54d0769 0x2dac5218c5b044e 0x75633886210a32 0x1a4c0edc0f50999) (w 0xdec1c082850daa 0x1c0447083c30792 0x31c2ac873f0e66 0x262c0ea87a70192)))))) (q (q (q (q (q (w 0x1f041f984c7077e 0x204c01d87b10c42 0x138c3dd84a30f5e 0x34e4009867108f2) (w 0x2e427f86e68077 0x128c01d87b303fa 0x4c27187bb1026 0x139440740139a72)) (q (w 0xa343ca403b8026 0x3ec64b40b98512 0x124402941d585f6 0x16b420e8a3280a7) (w 0xbe631186e3138a 0x14e20e80530b39 0xec42184e50025 0xa8651f82a08077))) (q (q (w 0x241a1dac0910159 0x8b223cc39301e6 0x2f2422543ad875a 0x4c273803a8897) (w 0x180431283ac8077 0xeb6327864b0b9e 0x330c5b085cd11fd 0x640da449f8a92)) (q (w 0x10b46648708836b 0x1536209805f094a 0xb8a2c8ccc90e65 0x26840c045b78c0e) (w 0x16e604a8d3d02f2 0x1fca09ec13d0661 0xc0c4f043318c1a 0x23ac3bd46e3831e)))) (q (q (q (w 0x63c1818c628dcf 0x1fce25986088f6b 0x29aa3fcc73b04b9 0x239a407c6210766) (w 0x239e17182e503a2 0x104c365c1d70d95 0x241627387ac91fb 0x192249cc37905a9)) (q (w 0x262e165860115a6 0x2b7428a84c117da 0x2a9a4ccc365060a 0x38446e49a183ae) (w 0x270e306882c91bb 0x26242688a63154d 0x322a268c41311c2 0x1efa4f0c50d0a2a))) (q (q (w 0x10942494a43960e 0x27843078826884b 0x229c6878d130c5e 0x183c621449390d2) (w 0x13941df86510c5e 0x5fc05f8140904f 0x10742ce40bf8302 0x25d2531c5e903d6)) (q (w 0x18041614aa786ca 0xd94180896d0382 0x2dae27387b29577 0x32325a7c6f1169d) (w 0x141c2ad4b819aa2 0xf1a24ec49d1883 0x2e065c0838104f2 0x316e373873310f1))))) (q (q (q (q (w 0x92631c365103d 0x1cca646c0b10496 0xecc3f54c978dce 0x338e28f85290cda) (w 0x348644583651609 0x244c1cc85eb0cd9 0x338c2aa4d2386d2 0xe941984d2f8bd6)) (q (w 0x2dc428f8529162e 0x2c7c30c876f0e76 0x31a43718c428663 0x2dc415a84c70662) (w 0x18bc30c876f0e76 0xcc65828b1f1116 0x180444588dd09d1 0x348430b84c70c96))) (q (q (w 0x90e12185d28dc7 0x13fc30c87f90edd 0x348419885270dc6 0x5a46154331960a) (w 0x2cac04a8b2d0162 0x20843f282a70fb6 0x258c2348b2f06fa 0x23fc28187b70de2)) (q (w 0xa1405c849b0c42 0x20c441c87cf12ca 0x25cc12a8277104a 0x31fc144849506de) (w 0x1dbc39d85550ab2 0x1dc438083c90786 0xcc4199888b0c32 0x20842268cc48173)))) (q (q (q (w 0xa143108b2b0f6e 0x209441888390fca 0x149429085290512 0xf241e180b90a3e) (w 0xcc430c87710e02 0xdec41040b98666 0xa142508b2b12c6 0x209441888390fca)) (q (w 0x1484144825584aa 0x15542ad851f0a4a 0x1dc438083c90786 0x1dbc39d88790666) (w 0xcc405c84ff0c32 0x17c429886f08173 0x31fc59f83c906fe 0x1cec3b887010ab2))) (q (q (w 0x2ce44708d170ede 0x18643b389010a4e 0x2e619883330172 0xdf632586211601) (w 0x1dbc39d855509fe 0x97c2fa44698c32 0x21f42e9ca3712c6 0x16bc31783450c1a)) (q (w 0xa2430c876d0eba 0x12842908525063a 0x250c56d866c8be3 0x14642ad85f10fc2) (w 0x11a428f837d09fe 0xa244c383c706f2 0x1dbc39d87710e02 0x270c30c876d0eba)))))))))) (q (q (q (q (q (w 0x11a6293876886fb 0x2e619880b906fa 0x21d2198cc631045 0x644646437d954e) (w 0x13243a245f18532 0x183c46a46e38b12 0x175c0eb86e28e8b 0x8b46808ce310da)) (q (w 0xd941ae88770fd6 0x1d9c4c487990e8a 0xdf4294851f0c32 0x2b3a198c3310ed2) (w 0x25921bec3651a46 0xdf441e8b131a5e 0x1cec2aa851f0c1e 0x17c21bec6190ede))) (q (q (w 0x1c7c3d28359012e 0x12a41be887518d2 0x1cec2aa855b092a 0x145426386190ede) (w 0xcc427f85190a1a 0x2bec2638c448663 0x1dbc39d85550a3e 0x188432584ff0c32)) (q (w 0x1faa1bec0b90662 0x155428f852912fa 0x20f430c876f0e76 0x188432584ff06fa) (w 0xcc605c83310c1e 0x1e921bec5290ed1 0x1f222f8ca8f174a 0x213c1be87ff0f6a)))) (q (q (q (w 0x11a419888750c1e 0x1b8e13485968663 0x1dbc4b1873b1881 0x1864142825506f6) (w 0x1f3c12989870452 0x208440f897312ca 0x148429487e51656 0x20e43b4851f0a4a)) (q (w 0xccc19888251062 0x1c7e144898684ab 0xcc438f846904a9 0x206c32542558666) (w 0x1dbc39d88390c42 0x69c2aa47458c32 0x192c2de84ff0bea 0x174a3d2c6211286))) (q (q (w 0x156c29285210942 0x257c4fb84ff0aaa 0x18bc00f8345109e 0x1e9418e85af0ace) (w 0x7e1f9828906f2 0x193c2d7c5bd140d 0x1e9400f87e10a32 0x1c7c3e4828906f2)) (q (w 0x1c041e383790f4a 0x1db43ae82890ee2 0x1d1430c876f0e76 0x11a412a83310172) (w 0x2e607084c4803f 0x261a12ac01f14fd 0x11a614483318666 0x1d1600f83651a81))))) (q (q (q (q (w 0x20ac3a2846910d1 0x25dc3344745803e 0x1d742fa85d70f4b 0x18843b8876d0e02) (w 0x95424986190512 0x229c4a185bd1056 0x237212ac01f0e8a 0x124e07083031316)) (q (w 0x1ed44aa87830fe1 0x210c3dd862f01c2 0x7c12a860f10d2 0xbc4080861a8f6b) (w 0x38458e47f981c2 0x2af240dc7bb0fff 0x210c40d8619070a 0xa2412a87450c1e))) (q (q (w 0x7e00f882b0f6a 0x203456489eb17d1 0x2e5407383e502c2 0xf0c1428b2e84ab) (w 0x9f448a43e58792 0x1bc41f283331aa2 0x127429285210e8b 0x20c441284a30ed2)) (q (w 0x3544500864c8f6b 0x207e4c383c70666 0xccc37884a11229 0x2da240fc987103e) (w 0x1722412c51901ce 0x142a2e4c4cd01da 0x185c355450b8dae 0x18c09346d78a9e)))) (q (q (q (w 0x21ac33a88b29063 0x7c3b485270c1a 0x100c56848778a9e 0x146459d487980ba) (w 0xdac28c825491ab 0xd1413f83c884ab 0x13fc281881e84ff 0x1dbc39d87710e02)) (q (w 0x207e30c876d0eba 0x207c2aa85210ba5 0xd1419b89150936 0x18bc38f83c70666) (w 0x1a24310887d1156 0x153c00f8617077e 0x270c43b860d0512 0x1dbc39d87710e02))) (q (w 0x126e30c876d0eba 0x1ef406d819711a9 0x314c3ce871f0666 0x1dbc39d876d0eba) (w 0x126c3eb86210c32 0x185c1df86891386 0x183443b854f003e 0x937))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,99515802632220),(9,1139537711398584407),(14,631424986385772028161695146137),(15,9445872499601592754263),(17,126033025614159698469126149),(18,515044718053547161499015979150),(20,8560118009301034123397),(21,7674732831760427630725),(25,1040433780048076967),(28,10847144912193109417993),(29,1139537711398125655),(35,122607224676495),(40,1071984270166999175),(41,69823804943402543954854023),(69,389300641935232441916208542080267184160785),(70,626473226892253885865344344117),(71,17614238568165740544017971682778382365),(79,119989097627488584571437060),(84,69825901371479),(92,990907379897245849),(95,549711270910478344857154977934),(96,116010960257179),(101,67103500276667713489936531),(104,846777897163399315),(105,8117414157133750182035),(113,626464157587698287280706003092),(123,436900845264011305),(126,689133764974657566),(131,572010484829126678),(138,1157564759124418752),(141,1008912431551160473),(149,2150128559605231334346751075393563),(150,4685968442363652587568),(158,5071142200200959281524266887250066),(161,981886983952621719),(166,29319845686868234897358860),(178,77378373745326616365760657),(183,67405731727066671241920652),(193,39715351877986009869311789911239737490),(210,421967749017621098016838501415330152333316),(211,1153061705090981983),(215,42540468506031606729310577847688413342),(218,10773348923201055662093),(219,14315123789751604518916),(234,1040432130579177619),(236,15089896044747857125382),(237,1540282755446136839),(254,1148557008704340161),(263,311994441502579288907440308268),(271,307041168638452088749129302044),(274,1585336894333091927),(276,66524816064572),(277,1657368647431487533),(278,12483674284),(280,11807303351597028188180),(282,202317522141229),(283,307041168638452088749129244700),(289,77379997238960083688734880),(298,77682818989668051568623773),(299,210015244132399),(300,10847144917140509089798),(302,193520556818524),(305,105015844151468),(310,131407076245671),(319,1441187617906696221),(321,175926223028265),(332,106115355779217),(334,32946955232168386186657838),(336,9371810785588147372176),(337,105564995911824),(338,15034097808),(360,2398355982998929981462),(365,1148554809681158351),(366,574474000741979680196294533256),(380,519993498582059568735306664687015558111294),(389,136901613240372),(390,631425891714888518797667762206),(392,833250051756654632),(399,1878035133500973082),(406,124258908332187),(407,463924094242095191),(408,103911969529904),(410,14905446628856040955950),(412,1441220604597854239),(424,68916889154720540321357977),(425,307041168527758110209454997532),(427,106115557081245),(431,139100905914525),(435,9335079424828760301736),(446,66526963752991),(447,14906410433264178700348),(451,2941049),(455,1720444882952609823),(460,140200686117036),(467,105015642783903),(468,140200551833772),(469,140200551743647),(470,5192923326018621713375473496744086),(474,62870046294216368882516103),(476,1144019871287656606),(477,76773873924016205959708820),(478,77077322904563873509220500),(480,1441187619047702569),(482,1724914395572043824),(486,100617461989529),(489,869278299422949428),(491,9482495749231985631398),(498,14906410421716555104311),(505,67),(506,188022797295683),(507,108311694327940),(508,109411205955716),(509,116008275722372),(510,70126220757662196286144644),(514,1459221259950268420),(518,125358017388676),(524,1540287703248461831),(528,126458200178887),(529,1720444882482896927),(530,589328980125787105439928926342),(533,1477228511097069575),(539,15053020595190753755202),(541,112709740839044),(543,8412539555860442194052),(544,113809252466820),(546,66524816064553),(547,120406322233476),(548,55616823417928518548504709),(549,8523265057949247438998),(551,1477231810236170308),(560,66800715437450194964250757),(561,76170886956420411942076580),(562,68916889231285583149793437),(564,103911969529897),(567,1148554809747972277),(568,202316515500080),(569,1585320400517718047),(571,626466576952146184164456439976),(572,572008835561480223),(573,57430876234641815261855886),(574,227057674674255),(585,633901773084839464094680916121),(589,76472970562594171217698892),(590,193520556679197),(591,633902378470284653271908081784),(598,1031423831812808851),(599,1148557009912176828),(605,69825901346903),(613,1139532766213562525),(616,124828380101286182660063319),(617,9408708772936409096342),(619,14966907031),(624,9335065917328211648672),(631,1860038329325281306),(638,1121523313090568342),(645,307041169708493860410606764060),(649,38387195238940657437827113),(657,122408425186410819356295234),(662,77075810226508335091646633),(664,1720444884026613847),(665,77380661335251488196714671),(678,3800466180030907883537),(690,15436906723),(706,202317522280496),(708,13208364209364596613161),(712,194070715285591),(713,1153058409375260853),(727,1657454961510326313),(730,9408708772937214402710),(731,950363987329343654),(732,345764107516461582118808967110381446242440),(733,115461676867485035196833886),(740,119998505593084561080967172),(741,13429788191944442740780),(746,138554371571884),(753,13503584176538181550126),(758,131407076245678),(759,139654017433774),(760,111230546999122951347642409),(781,9371774752393350267028),(790,1144052860663316666),(801,77682818845547915690410132),(803,9445872513899271258321),(814,1540300898059345990),(827,2150175607069896720337866884235308),(829,67103020661321796974485639),(830,6641535013599545688116),(833,9408965514403885097150),(838,1751936540138848260),(839,3481897),(840,1751958533056086060),(841,1787965337157812228),(842,9445602263833815408807),(843,1823994134176776196),(844,1842008532686258180),(845,7748447747163028619411),(846,1769972931565568044),(847,1441221704109449264),(848,3449161),(849,828762948898160788),(850,176478864670768),(851,1720444884026662999),(853,136354475475031),(854,3481873),(855,3547409),(856,15302066301),(857,3318043),(858,3416349),(859,3547421),(860,3547423),(861,100615985537171),(862,3252517),(864,421971238626584764285693058253747426525224),(866,67706081564503874487107636),(868,1589797059492610056),(869,3800421130838347161622),(870,3578974621465345032200),(871,3547433),(872,14352044320389790793794),(873,14499618272979467206722),(874,1783483730447679532),(875,83571004678231),(876,1819512527466643500),(877,1842030525603495980),(879,3416373),(881,8781695141208057700527),(882,3547445),(883,1860034479222349855),(884,572008833883758630),(885,3023159),(886,1585447395251560456),(887,3547447),(888,14942340130748496445506),(889,1135008823070654518),(890,421971238626495623837783361260723659489286),(896,3547457),(897,3252549),(899,3318111),(902,59378191638545),(903,3481929),(904,3514697),(905,1585335794821365789),(906,1139532215585407016),(907,14610298737421724516418),(908,9335083949869669654692),(909,7084265880767993774144),(910,1134987379439861884),(911,66524816048169),(912,207264250781766),(913,5132071145447509560596825059434644),(915,3514711),(916,963850593599782998),(917,262463237744553761983627837444),(918,2555846082063747991168796903096350),(919,819735405523927094),(920,83572682702980),(925,3514721),(926,2951794330158475034632),(928,3800344561397874892808),(929,197370860855390),(930,2256096863058528855336670812260846041733277995114298794013),(936,1008886589873487968),(942,3481969),(943,1153058409308233897),(946,14610393324560650289196),(948,8120967262),(949,77378373727311667765043360),(953,1117012568181407864),(954,9150409303414520447096),(956,3416445),(957,1396163717603188767),(960,210563859578960),(961,69824827285535),(962,76472675441731484377055377),(969,59847953106111429574983815),(972,1153061709319733421),(975,5608476799326570856500),(978,96723511450691433172312112),(981,193520556802065),(986,33618463025369180073543977976193173275572693172253),(987,9445872513899271258316),(993,1720444882952626235),(998,58337607600936672474423449),(1001,77078282130749907755303060),(1005,9445881522748464226476),(1009,77078356052834191549022383),(1014,591805464999363113123472277638),(1017,137454121869490),(1020,1144014922814054553),(1023,8264988121267895533622),(1024,75264155684703895750516887),(1025,1148557009173881015),(1026,1333140808999944228),(1027,188029844250711),(1028,855786745887121574),(1029,9408668240540568223894),(1030,71637267518359673010102420),(1031,9445881522747256332447),(1032,138003474841748),(1033,631425893781153529284526858327),(1034,4685909891719199383574),(1035,62870599741582824055120008),(1036,1441221704109490207),(1037,1008909682771492918),(1038,1121500773102297223),(1042,9408979013654069641373),(1043,1148557008301465721),(1048,55616491349509745386070151),(1049,7121289988698641997972),(1055,1657393389127606289),(1060,76473708675591087668052088),(1065,1035926876180766772),(1070,1157564200911634496),(1074,828761849185247365),(1079,636378258548810373966470758430),(1083,76472970562594171217698880),(1084,1477236209624621061),(1085,1540278906014588947),(1087,138553766936697),(1088,9445881521098123124919),(1089,16913301625),(1091,1116972980930379896),(1093,15302295673),(1094,9335065917328413089937),(1098,76167787439489185514700852),(1104,106115691282591),(1110,262474118076930293647676858374),(1114,103915996954781),(1119,9298203974172413624516),(1121,106115557138606),(1123,77378373727311667630702749),(1127,1441187618913443871),(1128,188023401332823),(1129,626473226892776309469433274421),(1130,76473782489586229948162196),(1131,855785096552554646),(1132,1720444882952577055),(1133,108313439240333),(1134,869298094323679385),(1135,869294245831483545),(1136,3383639),(1137,2810185),(1138,5152281742740121750094793346826382),(1139,57430765657770606170194007),(1140,3800452665381587591190),(1141,3383607),(1142,1720444883153903647),(1143,1396185707164590121),(1144,105015844151461),(1145,1071984270166614182),(1146,7010586999661312336025),(1147,8744707058774215925929),(1148,544759509646406076895413289100),(1149,188574767759422),(1150,463918594066292758),(1152,3383679),(1153,56826191963905616159858828),(1154,16711483432),(1155,572008835561537558),(1156,981885336094474395),(1157,77076142159802075190575246),(1158,1148557009912430812),(1159,1157564209166024768),(1160,833250047998459944),(1161,139101174472878),(1162,911230263721344474257608540208),(1163,1148557007965921468),(1164,1157494381789249600),(1165,1148548761762881695),(1166,1148557008301686972),(1167,1148557007965921461),(1168,8117382627536097214528),(1169,29319661219447290957447199),(1170,572010485298987070),(1171,210562987049040),(1172,833250051756556328),(1173,9408979012007419617453),(1174,9445881521098123124895),(1175,9408668240539762811030),(1176,9408668240540568117398),(1177,1148557008569901229),(1178,436900847076171846),(1179,8560329705973257527465),(1180,170437120548886),(1181,176478126587984),(1182,29319919473864323361112112),(1183,633901772789642017670159401105),(1184,1153060608667254963),(1186,180326282944580),(1187,1720444882952658999),(1188,572004985794330655),(1189,227057674805342),(1190,57429843203460139597349006),(1191,84122639171612),(1192,70124818818631641123307656),(1193,67101249760377172994998414),(1195,227055460081686),(1196,1661888742552027174),(1197,819739254820618292),(1198,1116976830227611700),(1199,1143998427991883828),(1200,226505905651792),(1201,262470492037476332793191841836),(1202,139100905971886),(1203,103366442524819),(1204,109413554888838),(1205,77380661294714143680905388),(1206,9445872513898734166197),(1207,77380661164109754017243289),(1208,855784545856987271),(1209,140754468380829),(1210,139650057355385),(1211,175934678769712),(1212,3579091732649453535280),(1213,833250047327371304),(1215,8781695141206178586793),(1216,7010591510958125162646),(1217,1148557009912398008),(1218,1153058409375244457),(1219,66524816048176),(1220,3383655),(1222,9335052421375286984858),(1223,7305586271207541497895),(1224,140204712927420),(1225,436900847076171798),(1226,436900846740570134),(1227,16912678965),(1228,77380587629359228708626600),(1229,226503757905980),(1230,3579091739247529984008),(1231,19647073926784455528464392),(1232,1612345297286389801),(1233,5152286701149998147341654684778638),(1234,83572547788841),(1235,1126024165750956215),(1236,15302066229),(1237,67102135271650004401569934),(1238,210562785665094),(1239,1153061709319880926),(1240,3579091732649453518896),(1241,53332488536072),(1242,436900846270726152),(1243,4686035998005652611101),(1244,711652309847171095),(1245,27649646686),(1246,77380661434328480975610037),(1247,9408668240540769550486),(1248,3449129),(1249,125355600846888),(1250,115461677079162465094197310),(1251,23623114846),(1252,23623114844),(1253,1044961022799618212),(1254,140204578291884),(1255,3578983638010448625672),(1256,193520556818449),(1257,77077212197062438848536726),(1258,846777897297813668),(1259,180326417088520),(1260,66497856896837421320347788),(1261,77378373754333815486283921),(1262,436899746759081992),(1263,180326417088580),(1264,1139533865859792992),(1265,828761849185288349),(1266,495455339148984400),(1267,38387379706384144789012528),(1268,486442092244631600),(1270,9408830389920510238877),(1271,1121499673590669445),(1272,828761849185280148),(1273,66497856775238581711151237),(1274,1121499673590669476),(1275,77380587539282837779161236),(1276,9335097462319832473764),(1277,5131994374424140835061297017135237),(1278,1153061709319880894),(1279,117661570228358),(1281,1044961022799282309),(1282,9408965508355497320607),(1284,3579091736498750930966),(1285,572010483352567839),(1286,9371909852130196578344),(1287,137454121574547),(1288,6567757048903082606739),(1289,9445602261634590695569),(1290,1441187619047702545),(1291,176478126571600),(1292,3579082725450198794288),(1293,62870046267194771252543621),(1294,6789122479188067024919),(1295,67707446749699107198189704),(1296,1071983720075149383),(1297,66499000599473590939918484),(1298,1441187618913329169),(1299,475426708082689692630238068884),(1300,572016532612571177),(1301,1044961022799282285),(1302,16711942240),(1303,138555176222816),(1304,77078356174455570743861416),(1305,125908712800453),(1306,9408771818932743168154),(1307,307042076661112988414421516332),(1308,58337681405932864185557137),(1309,572017632124469296),(1310,5192928283521324121560996096958642),(1311,1144019871287582878),(1312,1044962122512515238),(1313,1612415120637280343),(1314,963857191877664901),(1315,66497856833787026402869393),(1316,1148549312122667180),(1317,76472859994754359898669204),(1318,1031427681043259561),(1319,869298644079460476),(1320,896317493198864519),(1321,139654017376430),(1322,8781695141208258961583),(1323,8744747577974843482260),(1324,69824827482160),(1325,6789122481387425939592),(1326,1720444882482815007),(1327,626473226191728016115015000223),(1328,828761849185206425),(1329,1040455772629491847),(1330,846777897163571353),(1331,9334881263145278742681),(1332,9150287690829337993309),(1333,9445872513898734149806),(1334,1130504673687797908),(1335,8523251547150365376687),(1336,175934544551984),(1337,9408654724793481027741),(1338,1153060608667295932),(1339,9408708773487305965734),(1340,846777897163235461),(1341,626464157218722868461999202452),(1342,1044962122310688903),(1343,125359358943328),(1344,1071983720276738214),(1345,1022420481855627428),(1346,180324470497288),(1347,1022418282630906004),(1348,9445881521095975510191),(1349,1477224662806372369),(1350,8523224525002509566087),(1352,1612349146651090982),(1353,67102393539577835217404049),(1354,62870636594538024132477063),(1355,9298023808193663434908),(1356,8449437547608159715461),(1357,1076461478293684399),(1358,633902378470194555987774734489),(1359,828762948898250902),(1360,1657394489109307440),(1361,7047444454062500708488),(1362,194076620628016),(1364,864788446912512165),(1365,1148524020133961878),(1366,9408965508355497320620),(1367,1134986279256465449),(1368,1540287703718486038),(1369,38386973864500974041096214),(1370,10201727057),(1371,911234490275600572310266429481),(1372,74962182484208473156288614),(1373,77380587539282838114705577),(1375,495449289687285808),(1376,1148518522441425049),(1377,1130533264211607716),(1378,9297875169613139968124),(1379,7896021713497137275014),(1381,846777897163571333),(1382,732917934022602877949127720968),(1384,180326417072136),(1385,130307430383781),(1386,130307430523045),(1387,1153061709319749822),(1388,111229735734251855182397488),(1390,633901773084911518939671339176),(1391,1612358492499664937),(1392,1720444883154198590),(1393,1139540462862303411),(1394,175926223011881),(1395,7010591510957722427527),(1396,1153058409375260841),(1397,9150454357554480742416),(1398,1396149423549374502),(1399,544961945942654984),(1400,1585336894333083677),(1401,869299739899117598),(1402,869298094457921700),(1403,9445872497403442348204),(1404,67102393472023290447011975),(1406,1026918033095172228),(1407,108313439338637),(1408,139653278580857),(1409,125356540370998),(1410,125357211459648),(1411,196819964190807),(1412,1612345296145539113),(1413,125358687854678),(1414,9445881522749269713084),(1415,77380661434360918045065336),(1416,196821105041478),(1418,983126),(1420,869299193969549462),(1421,24696938576),(1424,1657384041869484073),(1425,136354743689336),(1426,1148557009039663292),(1427,614076294861681134167680811156),(1428,869298094457921684),(1429,9445881522747390484639),(1430,1139542110049312935),(1431,14905446628856175190060),(1432,1139516820879220884),(1433,9298163434072474353694),(1434,1139516820879220900),(1435,8523413693229088104591),(1438,120960709066900),(1440,66498668558093459783843974),(1441,9297726534876007923742),(1442,631425591586668714559125586110),(1443,9297974246605583335548),(1444,990910128676315293),(1445,1720444883154100286),(1446,138551350992960),(1447,2150158270771006118245676664365097),(1448,981902380337037398),(1449,1148548762098712766),(1450,4685968444013859553328),(1451,1860056471401144375),(1452,1589840493758914615),(1453,227053312335894),(1454,235851754471504),(1455,106115154485405),(1456,1139547059999326328),(1457,138555109081189),(1458,1589840493960421398),(1459,1135026966690889852),(1461,16711680064),(1462,207262103035942),(1463,1148557009912430780),(1465,9408965499558397796542),(1466,123159329734855),(1467,7121271974300132548756),(1468,292768064666525718),(1469,37782916796577929243263005),(1470,631425893006340754539904475289),(1471,70126220951332925597876358),(1472,122113314174702019078856733),(1473,9482774996051469942962),(1474,9445881521098660233422),(1475,8560113501852780404871),(1476,66498484090639526938181777),(1477,9445881521099196719263),(1478,5192928284427612446227116366004372),(1479,53198639737299335484866695),(1480,139654017458350),(1481,8560329705974398263431),(1482,139100570427549),(1483,3088737),(1484,5172640916414637771858673814110353),(1485,8744788136213368578196),(1486,1914089220629602345),(1487,188031454339142),(1488,207264452165712),(1489,1148557009173881022),(1491,486442092244508689),(1492,495449291499372592),(1493,77380661294709194334920854),(1494,68915560935102388437680260),(1495,9335178527112722612397),(1496,9335178522162772713645),(1497,120960977502356),(1498,1585320400987488287),(1499,8707908164913420738729),(1500,55616491367525793297211525),(1501,1121526065091354820),(1502,42540468493656437207782447438632296568),(1503,140204712665245),(1504,995365343147573310),(1505,1121527164602982497),(1506,1153058409308528824),(1507,633902378470036933849577357485),(1508,106115691372716),(1509,9408965514402811355295),(1510,15238127624043568488470),(1511,69824827482120),(1512,563003285842878486),(1513,188023401275414),(1514,1126026915805282482),(1515,66498668580611457920770182),(1516,1855586954687995935),(1517,70126220762173494038659208),(1518,9408965504507206557855),(1519,436899747228737567),(1520,1148557009174118590),(1521,8449455562006065258644),(1522,1459221261091119108),(1523,138552827387990),(1524,1139548160517439645),(1525,1396163716931960851),(1526,9187347846801680384148),(1527,13503584176538181550119),(1528,1148557009912316094),(1529,1441187619047546897),(1530,130307430326444),(1531,1441187618577842207),(1532,8523395679382683246727),(1533,71637304344289428509073540),(1534,14093884482798926438455),(1535,1540300897387995167),(1536,138555109965948),(1537,3375225),(1538,138553498476640),(1539,77380661294707545067479190),(1540,9335178524913699397813),(1541,11806488200064943972400),(1542,9445872497405321650324),(1543,202317522018321),(1544,138554371571901),(1545,1657385141381111849),(1546,725163654659670032),(1547,4685968444013859700798),(1548,1153058409375342773),(1549,238048629981225),(1550,96720817879233314876301360),(1551,1040457421158785193),(1552,140204713017569),(1553,8523224525002509721750),(1554,238057085739056),(1555,1139516820879220889),(1556,16644243509),(1558,75564874335441879278280851),(1559,846777347407683732),(1560,1031424932129874068),(1561,1044961022799282325),(1562,139654017433777),(1563,76473118411300978417803400),(1564,9408979025202297561247),(1565,119860593524888),(1566,99516138307731),(1567,53199193144132843315757192),(1569,684616420914888756),(1571,59848285192545700758487175),(1572,8449626711987856973988),(1573,631424986385772032009985843350),(1574,1540300898059345942),(1575,55616454456021597966966920),(1576,1855536379099578448),(1577,911230263721344437423968886801),(1578,1860056470931382303),(1579,8523251547150365376681),(1580,626473225859479447308235677844),(1581,3579082729298489434143),(1582,77077544414117043620905126),(1583,9408884439712303276198),(1584,1148557009912447198),(1586,1657394489108996143),(1587,100617462030469),(1588,1144031963700273247),(1589,9445872513898734067886),(1590,950360688592978068),(1591,7464233776522707283905759834374210),(1592,9335097462319832539309),(1593,569517103203430547493825347719),(1594,9408848406517640323168),(1595,572013784035213392),(1596,119687567288493311217205314),(1597,1540282755446136863),(1598,124809335308436),(1599,193520556818509),(1600,16711860310),(1601,2039894),(1602,71939646596753318401589398),(1603,1134986279256858705),(1604,14093884489946423287870),(1605,1008926177124515936),(1607,1477234009930588228),(1608,1031424932129742981),(1609,59848285192545700959928455),(1610,16644243557),(1611,1589818501580120095),(1612,906265805156997957200971833399),(1613,990907379897245829),(1614,1071983720074371111),(1615,55617081744409742328144007),(1616,1148555357825917087),(1617,9371990951566763212966),(1618,117661570228361),(1619,77380661434362018496241847),(1620,495449291633590320),(1621,589329282504680839952236593287),(1622,5172628522505696164563586839732311),(1623,631424381885793091214239760504),(1624,574468863360720706075104714918),(1625,9408965499556786856047),(1626,69217054412140212074381445),(1627,1062975421308764293),(1628,1477237308465479748),(1629,1153058409308160169),(1630,1540282755446136851),(1631,9335097462319832473769),(1632,9150301217023463555192),(1633,9408956492908697215096),(1635,77077249086046436683112594),(1636,227056064118871),(1637,9334881263145949929620),(1638,58337681405931764137042065),(1639,9408961000907847622825),(1640,9297920205609078169724),(1641,6789217066326187810969),(1642,3023169),(1643,9408979025202096079020),(1644,8120967260),(1645,6936804533563708219540),(1646,6789217066326523355284),(1647,175926223028271),(1648,8375677594009993470105),(1650,196821105041495),(1651,9408915964910768808070),(1652,9408911456360654536863),(1653,636378257774015576790543966358),(1654,3579082725450198777904),(1655,7342632904285098229892),(1656,572010485164728342),(1657,6789226075724599992467),(1658,66499000473372251483439244),(1659,436900845264027665),(1660,102266461036689),(1661,77682819079699906169593920),(1662,1139511872942481555),(1663,1657384043010334737),(1664,9445881522747994398879),(1665,9445881522747994783951),(1666,837764099362381959),(1667,11363464594521126412293),(1668,103366736668787292181438471),(1669,117661570228367),(1670,180324470693905),(1671,1148557008569901247),(1672,1477234008789426193),(1673,1153061709319626942),(1674,233653603672112),(1676,2576140874392338483305826174320684),(1677,1040433780786299047),(1678,77077581330138582339649705),(1679,76473782489603825087250604),(1682,1585336894332592145),(1683,1130507972356915350),(1684,1153060608063275196),(1685,136354743648309),(1686,136354744139896),(1688,136351522422885),(1689,71953167052051459306450955679241347120),(1690,9445881522746383933623),(1693,67103020796430335752716433),(1694,512564606734553706001419346056),(1695,1139536614974398628),(1696,123157382897760),(1700,67798376576661560823769888034120122434),(1701,69825498636310),(1702,1139547610426122409),(1703,1044962122512277637),(1704,14905446628856040898589),(1705,14905446626656480772125),(1706,1860056471602651158),(1707,125358352932996),(1708,8523220018653901873287),(1709,7748727289405614060789395989651518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743073,get4 s2743073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128459084570ab5 0x1db439d875d0936 0x270c43b86190ede 0x19d450687688937) (w 0x153c00f8823098e 0x109c02e84048ba7 0x28da3cec4a313ae 0x104c55b85e3043a)) (q (w 0x1b4c382874f0f3a 0x128c63785b30da2 0x1d743b7871107e6 0x148410ec6190eda) (w 0x18bc3b485270a4a 0x1b462e9849b0ace 0x2bcc1b582f71471 0x1f8463485f110c6))) (q (q (w 0x2fac43788750f92 0x1d3c34e80010636 0x1740fc8413156e 0x131c37684270856) (w 0x147c21984350862 0x9ec229849d0a52 0x17cc2eb85fb0502 0x149c250855b08ae)) (q (w 0x1cec3ae86d118fe 0x1dbc3b686ef0e22 0x153c00f86190ee2 0x158c2d541f98ba6) (w 0x16f40d4857b0afa 0x2a2c2fd820307fe 0x211a140c28b00be 0x1ed4410442b8c1e)))) (q (q (q (w 0x128c63785d7140a 0x7e42b3862f0fca 0x1dbc39d87710e02 0xfcc30c876d0eba) (w 0x18bc10e849b0c42 0x1cec24e849b0ace 0x149c28f86190ede 0x1a243b485210a4a)) (q (w 0xefc2a7801f0c2e 0x155210ec37d03f2 0x20ba218c5210a06 0x104c06d878517ba) (w 0x109c3e787950fca 0x188422b84531642 0x16cc637443389fe 0x128c2ad84330a16))) (q (q (w 0x148429483f30c5e 0x314c3b4851f0a4a 0x7c30b86890c42 0xefc24d85670a9e) (w 0x1dbc39d871103f2 0x87430c876d0eba 0x46c44541f98dae 0x332a10ec1f90a9e)) (q (w 0x8745824433860e 0x35441c08cde843b 0x126e378843587ca 0x30da071c30701c5) (w 0x1f6403783070b42 0x1f5a2e9c78f0fa2 0x3bc04f45f1972a 0x46c186884e813f))))) (q (q (q (q (w 0x1f9c0708432861b 0x1bc46a883e48867 0x94c3e5869d893a 0x1fdc2198307172a) (w 0x1d12368c3f30fce 0x17c23a2c4a3093a 0x22ac4228745060e 0xfcc0fc86210c1a)) (q (w 0x1c043b485210a4a 0x1d743b7873b0ee2 0x183c10e86190eda 0x1f84129869c8be3) (w 0x257c1838b951996 0x183c2f888c5109e 0x1dc43b787010e76 0xfcc0fc821d0c32))) (q (q (w 0x1da429085250a4e 0x17c65cb8618843b 0xfdc210871b1925 0x190c5ee8ca10816) (w 0x12b43108b8d1996 0x21d43f581c101c2 0x10860fb8911107a 0x38c3cb8b9910a5)) (q (w 0x114c21384130ba6 0x1d144a7850b182a 0x13fc31083f30c5e 0x1c446298b1b0ab6) (w 0x1cec368876d0eba 0x18643b887010ede 0x183c2a7830d0842 0x147c29382cd043a)))) (q (q (q (w 0x14942908529098e 0x38e31081f90ed2 0xb1c3f086010e89 0x257c0e0830714ce) (w 0x128c07188c5109e 0x1db4380873b0eba 0x108430c87710ede 0xb3410e860f061a)) (q (w 0xfcc0fc854f098e 0x148429285270a3e 0x1f8a071c7690a52 0x1fa43f38433054e) (w 0x2c0a10ec1f712f6 0x183c10e888b1582 0x1da428f852901c6 0x1da42938b0103f2))) (q (q (w 0x7e4307821c861b 0x38c3b485290a3e 0x99c64f872e843b 0xecc321866f0816) (w 0x7042568ccb171a 0x25ec310883b12b6 0xab40c1442183ee 0xb944c081e5141e)) (q (w 0x40450288f519c2 0x183c4bd84210762 0x7e40fb8621043a 0xc3407187690a3e) (w 0x213c4af8c30843b 0xc3410e88630c1e 0x1da429381f901c6 0x1aa443d800081c7)))))) (q (q (q (q (q (w 0x109c216801700c2 0x5e1f984130832 0x186378833507c9 0x1b5a0fcc49d0935) (w 0x18343de40e381c6 0xdbc2968964843b 0x241a186c2a705de 0x2b9a19ac0eb06f2)) (q (w 0x70459a4419874e 0x10ce00987be8843 0x1822296c6e70ecd 0x34741ae82a911ee) (w 0xe5440445d38c42 0x139410e439592a2 0x1ec44d087be8c87 0xe14114469d8f5a))) (q (q (w 0x1b460718a7e8d53 0x2c1a36bc0e31a81 0xe1c2c4471b9312 0x176436b83651036) (w 0x20ac00f885d10d2 0x1ffa1c3c0e30826 0x38c3dd89a114e2 0x26243b887010512)) (q (w 0xe1c36b86190ece 0xe1e071889f1056 0x1d9c2c4c5d90e35 0x209c4ba871b8c32) (w 0x1cbc27287b28e5f 0x21b2215c3870856 0x1c6e340885d0e36 0x26941bc81a107d9)))) (q (q (q (w 0x1764550865504ee 0x16f431787ad1242 0x1d9c480836514ea 0x139430c876d0eba) (w 0x1efc1c3842b0a22 0x1f6a0d0c38709ca 0x21442eb872f9256 0x33944d08b0710ea)) (q (w 0x64e0c985608e8b 0x18643b389890e89 0x14440d0882310da 0x38c38d842b070e) (w 0x1cbc3e441a1870e 0x1a745218ce50bae 0x139430c87671312 0x10ae1c385111116))) (q (q (w 0x24722b0c4e50f59 0x144427287c914e2 0x1c6e14487710e02 0x114451b823b0791) (w 0x11f45508c130a62 0x1584144871b0bb2 0x1c042b3862f07e6 0x1d743b389010ee2)) (q (w 0xe1c21586190eda 0x13943e441a18342 0x33941c381a10ce6 0x68630c87671312) (w 0x68411dc4e50f7d 0x12cc4f641a1870e 0x10ae4af87c8870f 0x1b42228c11105d5))))) (q (q (q (q (w 0x3a439845318c86 0x1d441338c9e8c87 0x13142a0840b0cde 0xecc65089e11916) (w 0x1b4467288a68da3 0x1c044c488cf0fe2 0x181c30c87710ece 0xb1c66583330c02)) (q (w 0xb2c69f88690d8a 0x46c0708307150e 0x1eec42184ad0382 0x684298860f0ace) (w 0x1b4627286c581c6 0x2ad2397c6811575 0x175c2f984950326 0x1ea41d9853d0cda))) (q (q (w 0x1db4380875d119e 0x2bdc19986190ee2 0x19cc48e892b0b7a 0x1ebc28887c91842) (w 0x18643b385890327 0x14d420c87a88a7b 0xc3439887c90976 0x293417780d506de)) (q (w 0x14f43d88c3118ce 0x1b443d7872f0f66 0x68430786c50a22 0x8ec44f41a18a62) (w 0x5fa0d0c0e30342 0x2dfc45084870916 0x30ea11dc003038a 0xa24101430d94c6)))) (q (q (q (w 0x14f638d87ac8833 0x7b422845898c32 0x684071803a88a3 0x181c5cd864c8077) (w 0x237416586738c02 0xb22362c3650606 0x13a22b9c64d0ae6 0x298c3a846c58d8a)) (q (w 0xaa40e381c9045a 0xc0c46e82cb0556 0x1b144f087bb0ac6 0x14c40d08617098e) (w 0x38c36b886906ca 0x1b1407087ba8d8b 0xcc4362c0e30dae 0x31d45ee8ce88663))) (q (q (w 0x17342e785f50bae 0x1fc4198864d0b7a 0x1a2414486210ef6 0x7c29881a10c2e) (w 0x1d743b886ef077e 0x20ac36286190eda 0x4141fd433181c6 0x25943048a0f153e)) (q (w 0x324415382f10c76 0x17d62b188570ffe 0x14c400f86d70662 0x19ba198c0e30342) (w 0x1dec3f88c7512ee 0x18e434482890bca 0x17d4198851513c2 0x7c0d085310c2e))))))) (q (q (q (q (q (q (w 0x1bbc38083bf0dae 0x20ac36286190ee2 0x185c26384e901c6 0x30dc0338750803f) (w 0x1b5c3dd8307095a 0x38c00f85a11a9e 0x1eca00fc1a10a62 0x139428889f706ca)) (q (w 0x38e298801f0076 0xcc659386730589 0x139407186810f65 0xc3439840e3803e) (w 0x188c2e685cf045a 0xd94604864f0c4a 0x35407487b30d02 0x1394288856301c6))) (q (q (w 0x684298801f0076 0xbe431b857a81c7 0x7a17cc37914be 0xa24605430d8ac2) (w 0x1dc4380830d0326 0xec27282b50c32 0xcc4199801f01c6 0x144430b82cd0632)) (q (w 0x38c1df803b09ca 0x1dc20c9c531003e 0x186427287ad1836 0xc3619980e3003e) (w 0x1ea2198c1c9196d 0x2dc3988c551ab2 0x94c01c86bf0002 0x2b62000c7b10afe)))) (q (q (q (w 0x189432685bd0ade 0x1640e88001045a 0xa9c10181fb00ba 0x158c29e87b10512) (w 0x1d9c0d485110342 0x1db43ae87710d9e 0x7243d683f30c32 0x601d8531038e)) (q (w 0x185c0c9830d164e 0x38c1df803b09ca 0xa0c3d64039803e 0x18641c287710e02) (w 0x7c07184e50b12 0x7a454d8caa8327 0xafc4b287b10e62 0x68429885630576))) (q (q (w 0xa0e01d80e901aa 0x4441d682f905d5 0x7b414489490f52 0x1ec40008731054e) (w 0x3542b186170f5a 0x1d9c480858901d2 0xe40c982830c32 0x38c0d0803b09ca)) (q (w 0x600f85310a22 0x29f447982670429 0x1f22019c033045a 0xe63d883330d52) (w 0xaac154803307ed 0x1c8c01c85728067 0x139428884c71862 0x7c2bb85d301c6))))) (q (q (q (q (w 0xec0e08c1f0066 0x42d08d4f197e 0xe60d085310ac6 0xcc2bb863f0c11) (w 0x168465f81c1183e 0xcdc36041118ac6 0x1d746328229068a 0xe143b8876d0dde)) (q (w 0x1f0421587a70c32 0x1ec42bf82b503ee 0x39c25e8111149a 0x32fc6a785d30072) (w 0x7042bb85bd183e 0xec27285a10ac6 0x684298801f0002 0x139c696400181c6))) (q (q (w 0x33ec25d401f8002 0xe63178919116e 0x19fc29384bb10d9 0x18bc48c8039121e) (w 0x1ebc00f89a88073 0x4695401f803e 0x38e05487c88077 0x1f12088c7c50ce2)) (q (w 0x686272819389c6 0x266a141c9051069 0xccc47384d106f2 0x124c28a8adc8577) (w 0x1a5a17cc3650606 0x1c043778b8117d6 0x1d043a4805d00b2 0x2a7442f81d71342)))) (q (q (q (w 0x21c414480a91196 0x22f4442841305f2 0x25cc00087dd106a 0x16600088a30f8a) (w 0xa243a48d330e8d 0x1eec3d9869d0946 0x266427380010506 0x1642d4801f0b26)) (q (w 0xaec1624059803e 0xaee15380e105e2 0x7ec21385691641 0x262436787110eae) (w 0x75c4d087490e8e 0xaea186c2890826 0x217a15dc001195a 0xaec3e2430d861a))) (q (q (w 0x20d434484a3061a 0xefc00f88a3115e 0x7e00080590072 0x7c27381110f75) (w 0x1efa00fc00100b2 0x445b803989ce 0x13943e2401f803e 0x138c00f800100b3)) (q (w 0x140c277401f803e 0x2c84349829d025e 0x1d7436a8d0910f2 0xd1419b88e10d42) (w 0x1ccc39b87390bc2 0x128c2ac8ca901ee 0x4461448a590a4e 0x4443ee89731a61)))))) (q (q (q (q (q (w 0x445788bd110a 0x175c38087a4825f 0x14a45da8ca90e7e 0x175c28f8ca88577) (w 0xc36310866915ae 0x203c1e384ff142d 0xaec3fd830d06f2 0x232a15dc0010c42)) (q (w 0x128c14482bb025e 0xbe43e2412f8002 0x4bc43886151096 0x441a88af1146) (w 0x2d8423685e2825f 0x97c36d864d0eaa 0xccc1a283370b7a 0xf1c1e48b211826))) (q (q (w 0x1cfc39c87010eba 0x232c3108289117a 0x217c56087c484bf 0x24543b1870103f2) (w 0x14843fd8bdd12ca 0x15645da851f0a4a 0x22f4442857f04be 0x232c31082890946)) (q (w 0x614274425f8002 0x1d8439d8bb50ff6 0xdc45f485bd1642 0x228c25184c7104a) (w 0x1f7215dc6210002 0x246446582bb04be 0x441a88a30c5e 0x21e434c8d4884bf)))) (q (q (q (w 0x1a843ae85d7197a 0x1ce42ca88e11202 0x11b420e87330e6e 0x193427f8b61044a) (w 0x221c0e680370492 0x20d445788bd110a 0x8ea0e6c5270002 0x2d843fd8141031e)) (q (w 0xc5a084790a1a 0x181430382ab039a 0x217c1b382cb0c02 0x309c181895d11ba) (w 0xd9429382b50002 0x194434482550f8a 0x73600088a304be 0x212a11dcc971769))) (q (q (w 0x7c2d681cd0076 0x1fea01dc12f0002 0xe141c4885f0ff2 0x15a4101412f9196) (w 0x128c1448ad11642 0x7363ae870f0d1e 0x204c2ac8aa50619 0x9563e484a30512)) (q (w 0x30e439986e70fc9 0x97e27f87151392 0xd740d78d0115ed 0x97c3cc87b70c96) (w 0x20e451886211042 0x4c1df84c704aa 0x6be3dd801f0076 0x6bc12ac4e70075))))) (q (q (q (q (w 0x25cc2738012835f 0xaee5ac855884bf 0x1ef43e081110f4d 0x139c14183f30223) (w 0xec12f81af0002 0x6be01d8a2d003e 0x2e5212fc2550f75 0x4443e442f98c3a)) (q (w 0x4c17c83f30f5a 0x97c2738671003e 0x1eca088c03b035e 0x44401d867f04aa) (w 0x4c4cc87b2835f 0x7c01d81af0222 0x138c00fc03b09ce 0x44600087c48077))) (q (q (w 0x7e00f84e50076 0x32403a805b0045 0x195a011c1b30806 0x128c58d403b871a) (w 0x6ce0748a98835f 0x2dbc257856f15a5 0x9562c989bd13ea 0x219a12fccd50bed)) (q (w 0x183c42042f98002 0x183c2718896861b 0x40d043679082 0xa7c34a82e28343) (w 0x1a040e38bc907d2 0x223459a82a706ca 0x144423b43ad85da 0x225a1d6c2ed075a)))) (q (q (q (w 0x136c1b3442b89b6 0xc321b3c1a1075a 0x68421584db0842 0x225a186c4e306ce) (w 0x68444884e30c1a 0x8620d0c4db061a 0x1672186c02900e2 0x2921b3c5631a36)) (q (w 0x143c1c341498292 0x2dd42418594870f 0x1a221d6c4590956 0x1086327864d0c42) (w 0xd6631283591859 0x10ae1118227053d 0x11de0e48a871405 0x10da23cc32506ed))) (q (q (w 0x136c39444938a02 0x182c38e44d18002 0x13be253828089d3 0x14c636d874d0b95) (w 0x28f229ec59f0af1 0x8fc11689cd0646 0xe7c29983ef07d6 0x15864ac85848647)) (q (w 0xfa22b4c0bb0231 0x168c5ed4573847a 0x1b41fe458985fa 0xbec0f28217170e) (w 0x4420459383aa 0x104c2518a088ba7 0x113e229844e8beb 0x146c32685cd1019)))))))) (q (q (q (q (q (q (q (w 0x19b45f0868a8a37 0x18e61c686548c6f 0x2fb231dc4df0e61 0xfc231fc2a71186) (w 0x1312325c3eb11e2 0x3e27f8509001e 0x13a6443800109d1 0x2d4427484e70e61)) (q (w 0x111c220843b0c76 0x182427d800c8883 0x2c9a223c5630836 0x72419882ed1822) (w 0x158c61882a71532 0x30f425a832c89d3 0x19ce31387f28cab 0xc8411083a306ed))) (q (q (w 0x1a7630587c68d2b 0x13453b46a98002 0x13615382ed1556 0x1afe07d81050e51) (w 0x1b0603480630e51 0x232c362c4e70f91 0x1b5e29286f08da3 0x121605a84850155)) (q (w 0x7ea38ac29306ad 0xa2455f41fb8512 0x1c8e29485f48e37 0x1cbe29284971411) (w 0x3362398c60b1199 0x137c3e4474189fe 0xd3c2e386348e8b 0x226c0008730869f)))) (q (q (q (w 0x32a2e3c6d10e8a 0x1a141f540cb830a 0x14f2368c30306c6 0x14fc519453d8ac6) (w 0x16e413087928e63 0x30423a2c0911346 0x110c28e474986ca 0x139c3d7451d8872)) (q (w 0x1d465ab86f68e9b 0x195a3b0c60b1099 0x5920ffc1ff059e 0x1d820b2c8c70e2a) (w 0x4d40ac45d38ba6 0x1d861e286568e2b 0x1da23c7c145129d 0x17c42ad47958a3e))) (q (q (w 0x1e5e25485568be3 0x23c23ccc52f0ab1 0x6144a98181026a 0x1e9603183b48f3b) (w 0xb9a1c9c393182d 0x19f23dac2af021e 0x143c67a467d81ca 0x1f2e11983c68f6f)) (q (w 0x27623d7c4df0f5d 0xd5e149829906ae 0x2cf23e7c6271709 0xa9423547d18816) (w 0x29ac13889ae88d7 0x11ca3ecc6210cd6 0xca41314473892e 0x2cc0cb80868fb7))))) (q (q (q (q (w 0x9c42f747e1815e 0x20dc18987c68fc7 0xc8411f82628fcb 0xa641cb847a84c7) (w 0x1aa43e2447b830e 0x138c26d86a98f72 0x159c21f47e789ca 0xe241c1889510c2)) (q (w 0x225221fc0e1056a 0x2404306877b0846 0x2dca211c6f711d6 0x1a6a3bdc9ff090e) (w 0xb7e15382c505be 0x29543f4c27105d5 0x43c4ff47eb83d2 0x165c17584890fe7))) (q (q (w 0x182419580090b32 0x1fde2b182a7096a 0xc9c3fb80d505bd 0x158c25a8609065a) (w 0x35416442df854e 0x8b40e38577049a 0xb7c153856303d2 0x182433287e28fef)) (q (w 0xa9c05d80bd05d6 0x1fdc2cb85990912 0x93416440bd8ac6 0x1faa3ffc1c70aee) (w 0x2f43ff822d0fe6 0x1fdc2cc85970912 0xa9c2b1800905be 0x15e450183f6817b)))) (q (q (q (w 0x7b41fc81c905bf 0x2f42b185970b2a 0xb7c0e4844087ef 0x1ffc25e857885bf) (w 0x19941d48609038e 0x13c3f582eb14a6 0x158c16f81ed0b32 0x2f61fb80bd054e)) (q (w 0x17442e683a90c59 0x46216fc43d0656 0xb8c52882e7073a 0x33ba195c2a705da) (w 0xa9c64882f119e6 0x13c08583f887ef 0x7240e383a705d6 0xe6c4614489854e))) (q (q (w 0xbb4195896705c6 0x182c41b432b854e 0xa2441a84bd8002 0x199605e85a10b3e) (w 0x18643b388e1100d 0x18643b88701183a 0x199405e858f054e 0x163c1fb859f0f8a)) (q (w 0x163c1fb87b9017a 0xbe45a64665817a 0x167c195866510e2 0xcae05e858f07ee) (w 0xcc427a8467000d 0x122409f43f78fa2 0xb7c262857b0a2e 0xbac22384fb080e)))))) (q (q (q (q (q (w 0xfe40878c3d0caa 0x12c44b4860907ee 0x163c195841f0836 0xb7e05e82a70ac6) (w 0x145c3168547027d 0x12c420384c50a2a 0x1464210432b89f6 0x4fc1b985cf1662)) (q (w 0x150c2a283670c5a 0x136c195800d091a 0x30f432a84d909f6 0xb7c05e859f021e) (w 0x158c15384b10c12 0x18f42338c108657 0x1f440e483310592 0x123433187e287ef))) (q (q (w 0x7b426c859d05d6 0x3a41fb441f822e 0x18ec06a832a87ef 0x12c4304841f07ee) (w 0xcae16f82a70ac6 0xfde0e3836f0591 0x8b41b381e90fd1 0x1a2a0f4c2df054e)) (q (w 0x17942a4866d0fce 0x15ec09f8a330762 0xbb4316824d06da 0x71c4f883f70592) (w 0x30f432a84fb03d2 0x35405e859f054e 0xd9a09fc563141e 0x7a6193822d1536)))) (q (q (q (w 0xcac09f80fb0d51 0x1aa209fc0bd0b3e 0x18a462e42ed8b3e 0xcac17680bc864f) (w 0xb121fbc2f105db 0x18241fb89f103d2 0x7a616f82a70ac6 0x1aa21fbc5150c99)) (q (w 0xd9c1168a9b05e2 0xb7c05e859f054e 0x71c624432b8656 0xbac08282ec86cf) (w 0x7b42ce85ef0752 0x89c21c82df054e 0x158c20383670656 0xfec64882ec85d7))) (q (q (w 0x7a609f81e905d6 0xb8c22882bf0279 0x89c2f786290752 0x1f1209ec1ed054e) (w 0x2a6c1608d3f0d3a 0x7b42ce813d045a 0x3a407080e70876 0x2f42cf82a703d2)) (q (w 0x10f421c813f05be 0x4f62b1840706ce 0x2f2446181c715e9 0x1794339800a83d3) (w 0xbc40828a8c83db 0xcaa15fc2a705da 0x13a416485cf06ba 0x3a464881c90662))))) (q (q (q (q (w 0x158c09e82bf0882 0x4fc05e859f054e 0x27c440583ba817b 0x71c38c413d854e) (w 0xafe30988c8827f 0x14f2160ca330ae9 0x158c51982c117f6 0xab447842df8b3e)) (q (w 0xbb606a864285d7 0x221a195cac10ff1 0x2fa1aec0cf01be 0x2fe215829f04ca) (w 0xa7e21c843d0a95 0xeee0c7830307cd 0x107e2fe86291a39 0x110221dc0ff1061))) (q (q (w 0xb2c0e482c50556 0xb5412c82d6888f 0x1146201842684b3 0x353a244c6751a69) (w 0x42435f44e98b42 0x13ee073867c89eb 0x27ca176c0e105d9 0x116c6064543832e)) (q (w 0x11de07484768a8f 0x7a21acc39706b1 0x19c412a41e98736 0xe5e2d8853084ab) (w 0xc9a072c0e51969 0x188428d43278bfa 0x14c6208872e8a37 0x17221abc19b06ad)))) (q (q (q (w 0x7dc27743f587ea 0x2b413280a089df 0xbd462b40a1816a 0x9842cb42659792) (w 0x110217ac5fd139a 0x88454b454b800e 0xe4e29783928b1f 0x20ca2d8c31d05a9)) (q (w 0x15cc16145c981ba 0x179c30083271186 0xc9e336866b0b16 0x15e22b9c61110b1) (w 0xd7c5f4458b98fa 0x236c14983e68c5b 0x71c2628399045a 0x20cc30382a902c2))) (q (q (w 0x237c0cc811b06a2 0xd4607383630606 0x18ee29085250a15 0xd231ec60f1099) (w 0x183c46446438812 0x49c183884d0626 0x36c0be813319a2 0x1dac0f98a768cab)) (q (w 0x220a331c1050646 0x2aa332c84d0392 0x31740bb823f0496 0xde445c877b168a) (w 0xb5c16a88fd03a2 0x233453086010552 0x3ac0818899189a 0x28943d1818d024e))))))) (q (q (q (q (q (q (w 0x199454382cb0666 0xefc2a788370c2e 0x23843b886ef0e02 0x37415a80030ece) (w 0x1e8c1998a2482ef 0x20dc0bb806914f2 0x1a6a0bbc7710e02 0x1c7409a84b701f2)) (q (w 0x25c048822d16ce 0x1fc03e80d9012a 0x25341bc83c081b3 0xccc3b8870102a2) (w 0x103c3904151812a 0x2ccc38e88990f26 0x60460581330a3e 0x2a8c13b826102f2))) (q (q (w 0x22d404a81510156 0x2b143b887010666 0xd20a8c7fd031a 0x11640b08151057a) (w 0x92e3fe818d08b6 0x98c16486010ccd 0x1a2c47281810f3a 0x6345b384810906)) (q (w 0x564131894c88b3 0xc5c1258459026e 0xefc41b8617024e 0x2b4055854f059a) (w 0x36c30c87fd031a 0x2d9c0e284608497 0x1c7409a8137045a 0x22d4481815902c2)))) (q (q (q (w 0x5c40b98654838b 0x63428b815a82e7 0x1edc5b3415b8ffa 0x71418b817302b6) (w 0x25c04a818d024e 0xefc30b87fd0122 0x22d431e415b859a 0x1a438e813302b2)) (q (w 0x24404a818d02b6 0x8f453941598ffa 0x5ce4ff8b7e82b7 0x126a0e2c5d716a9) (w 0x14843b885070e02 0x1da430c85f10a4a 0x30c444144598946 0x46c439845910c2))) (q (q (w 0x222446084e5114a 0x116627387df1192 0x11e2230c4e50235 0xaac34d896713e2) (w 0xdf43fe4479896a 0x1394452818f06fb 0x18f65d08618896f 0x186405186af0ee1)) (q (w 0xe940c08aaf0112 0x14a429387fd119a 0x321c3d1863d0a3e 0x2292044c055106e) (w 0x13fc05c40a38946 0x1cec217855307fe 0x18f630c876f0e22 0x14a43fe88a11525))))) (q (q (q (q (w 0x293c051863d0a3e 0x12d4155896713e2 0x22403480630e3a 0x229425b812700aa) (w 0x2322044c45909ca 0x22604480a389ce 0x1a1225bcc870be1 0x167451c8a4f0bce)) (q (w 0xb5c16a81d106f2 0x284c30c87710dde 0x13fc28e89ff096e 0xc4528617098e) (w 0x23f445c82a90c0a 0xb561538861106e 0xb54262840b10fd 0x3ac2638607158e))) (q (q (w 0x6cc44142d58006 0x1394044845905aa 0xb54562837c85ab 0x28c04484e5114a) (w 0x28940a485f08113 0x321c38086af050e 0x186403187710f46 0x116423c88370e3a)) (q (w 0x28e43980550fbe 0x15642f886ed0c75 0x1c4444488c1190e 0x52630c876f0e76) (w 0x4cc3fe843f0451 0x12d4068869b0666 0x1540a480630e3a 0x28e051814510e6)))) (q (q (q (w 0x28c66884ad1105 0x34629686188147 0x8a216ac4e51149 0x141c36b42d78706) (w 0x1cec2f8855909da 0x258a1bec6190ede 0xdf413c84970862 0x2e0424e83c7066e)) (q (w 0x1dc438083c304fe 0x9e630c876f0e76 0x19b20acc1590495 0x153c2c285d70d16) (w 0x21cc1c288cd06f2 0x1db43ae88730512 0x92e46488370c32 0x1f84134847f0f25))) (q (q (w 0x1f6c1168b670e3a 0x60419481370266 0x1dc03e80d902f6 0x1e8c3ef815900fe) (w 0x23041258bf304f2 0x49409080e11112 0x21cc06887fd0246 0x1c0426f88990de6)) (q (w 0xb5418186190ee2 0x139c4648307106e 0x7442438792826f 0x1c742878b6d16ce) (w 0x5ee0ba8c3d02ba 0x1c7411685490e89 0x13e4099813516ce 0x3640a8817b129a)))))) (q (q (q (q (q (w 0x56403f807700fa 0x2fcc13c87a30fbe 0x153c07088891182 0x1ff409181250242) (w 0x2264379887301a2 0x18643b8870109be 0xc1c41b82d50606 0x36609b84e71192)) (q (w 0x258a0a8c07f02b1 0x9fc2aa84970a06 0x5220accb8106fa 0x1f7c0a887a300be) (w 0x15045b3844d02b2 0xe041bd88cd0a92 0x4dc28f80d9070a 0x1dbc3fe87010e76))) (q (q (w 0x20dc30c80d10ee2 0xc1c090812510e6 0x222446086f30606 0x139c46482d501c2) (w 0x49a06cc4df1132 0x61456281378146 0x34430c87fd02ee 0x36426f889901c2)) (q (w 0x139c46482d5077e 0x38422481368293 0x226427388c905aa 0x4de0c280d909be) (w 0x219420486070171 0x5743738bd882a3 0x47456281430ffa 0x1ccc4e887a282f7)))) (q (q (q (w 0x49c3738529032e 0x5ec09b80a30ffa 0x52466e822702a2 0x137c44c80e10a2e) (w 0x232416a83bf01b2 0x19da0a8c43d09ce 0x1c0439d815904fe 0x1dc43b7838106f6)) (q (w 0x116441b861904f2 0x230422681510fbe 0x137c44c80e11112 0x54627388c905aa) (w 0x49c1be818d190d 0x2b1438080a31702 0x18643fe877102ee 0x1f7c22c883701a2))) (q (q (w 0x226407088891182 0xb541df80d909be 0x2d9a051c4e71192 0x233430083871942) (w 0x3ac5628c4d10ca 0x238437387fd026e 0xefc26f889905aa 0x3840a48cdd02a2)) (q (w 0x232460180d90146 0x56c1dd40a389ce 0x14a43fe83a51942 0x143c5b384a30aa6) (w 0x18041a884ff0a2e 0x1cec1b1883311be 0x226404486190ede 0x21cc06c80e109be))))) (q (q (q (q (w 0x232416a854f0146 0x288445c40d189ce 0x33240e885d70cba 0x149c1bc82d31912) (w 0x240406888cd0da2 0x1dc43b386ef11c2 0x237c0cc86050c32 0x38405188730112)) (q (w 0x139c46482d50a9e 0x28e06c84df1132 0xcac3fe84231031 0x137c44c80e1056a) (w 0x21841538a650666 0x232443980d90146 0x2252068c8cd09ce 0x237c06886510c1a))) (q (q (w 0xa9c27388c9056a 0x4de07080a310c2 0x3ac3b3852912ad 0x194440586191686) (w 0x27c409b808901a2 0x3640518861054e 0x139c26f88c91132 0x22615a80e105aa)) (q (w 0xb9a051c18d0875 0x14645a440d1854e 0xfbc104866281b3 0x19e41cf861f023a) (w 0x2f1a09bc5b514ee 0x7941ca414986d2 0x156c60d873e82a3 0x33b20acc3470a12)))) (q (q (q (w 0xf0a0adc3470a12 0x200427e4177870a 0x125c20889b482f7 0x92e29089348413) (w 0x9e63a685d31095 0xb4e2ff8b9f0cdd 0xb5611689cd134d 0x9e2195c4970ab1)) (q (w 0xe0434842798f5e 0xd4602181f4868f 0x19ea1bec4430f9d 0x2ac22f84ab0902) (w 0xe5604880630166 0x2a8c059845f010d 0x235a1ddc2210526 0x9e2211cc9109ea))) (q (q (w 0xd9413c44319186 0x11263098278887f 0x2d1a22cc0011105 0xe3418f445f81aa) (w 0x2a0c61982ca863f 0x125e30988b088f3 0x1ef225bc50f1445 0x1f4c13c44f589ce)) (q (w 0x247c56a82ca89fb 0x5e21b2c365164a 0x1102296c17d091e 0xba22a0c117021e) (w 0x9e22dac0430082 0x2243e345d396be 0x18f6000888e8c77 0x14f232ac0011121))))))))) (q (q (q (q (q (q (q (q (w 0x72c2cf856308c6 0x118e27387b08397 0x112212fc25f0791 0x2f4224453d930a) (w 0x198e16f8c3a8893 0x1124332c4e70f8d 0x19ae24184aa8893 0x1124339c0130f71)) (q (w 0x118c27384dd017a 0x223c00986868893 0x18ac2798bd48cef 0x18ae3098a2e89e7) (w 0x181449b84d502f5 0x33ac32f82e302f7 0x168c57481e505fa 0xb8c0bd82e88cbf))) (q (q (w 0x5ee2d181e505fa 0x19dc0098abf10cd 0x8f468f46778d0e 0x19dc66582c30982) (w 0x98c27182770d0e 0x2ba40f282fd07ae 0x1f8c21c85d706f2 0x294c49b86050bfa)) (q (w 0x112432f817b04e2 0x2c233bc4dd0b46 0x2c651f824707b2 0x8b40e7832119b5) (w 0xff408580bb0162 0x84c10c804100e2 0x2ba40f286770052 0x308c3f184911722)))) (q (q (q (w 0x9c452989370c0a 0x168c224865f02f6 0xb450d432185fa 0x54410c83fd0542) (w 0x40408e811f020a 0x308c190859303aa 0x2e4424889370c0a 0x197c13887e314a6)) (q (w 0x5ec2d181e505fa 0xb405682a084e3 0x47c67781510432 0x164c0ea8101023a) (w 0x19cc343411d83ca 0x2ba41eb811f89c6 0x2ec61781e50b46 0x4660bd82630232))) (q (q (w 0x33bc01389f1023d 0x46408582dd074e 0x47457481e507ae 0x13544ff847f0916) (w 0x168c17e817b009e 0x9467e8114804f 0x33f4343411585fa 0x73c08a855f0346)) (q (w 0xfe408580b104ca 0x9c0148213061a 0x2ba40f282fd023a 0x122c23f843902f6) (w 0x13c2d184d513fe 0x84c14b8070804f 0x79417e85a30b12 0x1544d9862a8053))))) (q (q (q (q (w 0x13fc014823d0432 0xfe420681d5098a 0x103c2d181e505fa 0x164a014c9ff0872) (w 0x9e2038ca450376 0xfe405d89f10052 0x2ab44c183b100e2 0x13542fe8603004e)) (q (w 0x321447984d7009e 0x5ec138897f0b2e 0x168c22482fd03ca 0xa60f08c5e804f) (w 0x1d7a038c4490ae5 0x1a1c29e40b18cf2 0x139c01387b08177 0x4565148962804f))) (q (q (w 0x218426e801f10a9 0x1c6013844900e2 0x15a208cc7810d4d 0x163431f866d02d2) (w 0xe7c2998a770646 0x2aac33c846f009a 0x29ba026c2a705e6 0xe6c537411d875e)) (q (w 0x184c00987c6823f 0x9e417f87b902a3 0x5a626e807105e6 0x5220bdc611106d) (w 0x47c4614149873e 0x3da0e7c2a713de 0x6243d341d58a52 0x156c29485090f52)))) (q (q (q (w 0x7c24b41898ab2 0x9c22486151122 0x7c0bd426589ba 0x2a320bdc829105a) (w 0x1104293881d066a 0x73c5d680d50b8e 0x2e743d941cf854e 0x149c2ac81cf0e72)) (q (w 0x18ec3e484a30b7e 0x5ec273801f0f7a 0x1320e7c2791906 0x56a026c2a7026e) (w 0x1f5c09bc2890946 0x4744f1861110d6 0x18ec0bd804d054e 0x99413c81cf1462))) (q (q (w 0x9c224816909ba 0x184444e404d80e2 0x1c400f88a480e3 0x112401384dd111e) (w 0x2dda013c04d09c6 0x13613c80e7060a 0x39c66e8a87199d 0x32841488cb080e3)) (q (w 0x337420f81e10052 0x168c03880e70372 0xa344d840298612 0x5ee38987a682d3) (w 0x1ac20e7cc1f0d61 0x16f45db42659786 0x142430886350f7a 0x337466d87a70666)))))) (q (q (q (q (q (w 0x9942f381cf0986 0x1e320e7c3090b46 0x70401487bd107e 0x5ec5da80710f52) (w 0x1df43bf875d0e76 0x184c13c8309039e 0x2c43d984c70946 0x18bc2a780ba8053)) (q (w 0x70423c40718b46 0x3534308863a8163 0x1ee401480708177 0xa627187bb09ba) (w 0x19c42e385270575 0x9c25180290c76 0x1eec65d84dd0f72 0xa605d87b309c6))) (q (q (w 0x101c2bb86411821 0x158c60f81c10162 0x32ec2d180290f7a 0xa40a882788053) (w 0x320a014c4dd0f72 0x184c3f240718026 0xc2413c831300e2 0x139c014407183ee)) (q (w 0x138c516402980e2 0x2ee35887c680e3 0x6243d4866b1529 0x2eec39d8783080e) (w 0x16f43c48277134a 0x149c08c86a71476 0x29f42eb87b30a9e 0xb342638bc30fda)))) (q (q (q (w 0x128c2cf8563004e 0x1c401484e70f5a 0x7b421e82de82a3 0x11bc0e582230566) (w 0x18bc0a885c705b6 0xc00484e70f66 0xa40388bc30fda 0xb342cf8563098e)) (q (w 0x30640094009804e 0x243e340138cfe 0x139c3d9859f0026 0x4e2948c7a8013) (w 0x1ef400f86110f8d 0x320c27380290012 0x1e9c1c386628013 0x754001815b0f52))) (q (q (w 0x1a1c2f281730946 0xad41a18315178a 0xb3431783bf0a9e 0x2414487b9004e) (w 0x167c2b180290f5a 0x30ea0a8c0711786 0x71c2bb85d1070e 0x171c2f285e714e6)) (q (w 0x1e9c3d4890117fa 0x16140ad823b0eae 0xa243dc80270946 0x158c01487ad0012) (w 0x1c45e185d70b3e 0x139c358815104f2 0x5ee0c687a482a3 0x9e20c4cc3d04f1))))) (q (q (q (q (w 0x128c11d40e181c2 0x5442638c828397 0xaa42798c3a82a3 0x2594635822d095e) (w 0x260c2f3831518e2 0x2f0c16d86210ce2 0x1ef43e385630b3e 0xa401382cd09ce)) (q (w 0x54400483bf00e2 0x171c1c2871a839f 0x1c45e185d70f5a 0x1ef40048029004e) (w 0x3172004c4e7039e 0x19c43ec402783d6 0x1f1c00f8b1480e3 0x544014861709ce))) (q (q (w 0x5fa004c0090ace 0xfea014c0950766 0xd6c0134151800e 0x21a013c8b506da) (w 0x21e05980ad0482 0x36006800b0a95 0x25ca0e7c5df182d 0x75613c8b950c3a)) (q (w 0x542073c0e704f1 0x140c4c9400b8016 0x145400641518a42 0x115420241ed8a1a) (w 0x1c3c3ae8d0d0bf6 0x9e2111c28b094e 0x75c0fd423b8612 0x9061bd834683f7)))) (q (q (q (w 0x9960c381011771 0x9e2138c36304f1 0xd8416142a1860a 0x3c13c42b3838e) (w 0xb6e5658278801f 0xcaa16ec5491a75 0xaac13c42df8a4a 0xbf6664899a8557)) (q (w 0x5fe0bf82630155 0x95e2f082570bf1 0x9e217fc0011181 0xdb413c43038606) (w 0x6e60dc8278860b 0x9e2184c8df04f1 0xb1c13c42c38586 0xb161628278858f))) (q (q (w 0x9e2179c2f304f1 0xd8413c430d86aa 0xb2616482788627 0x9e2165c2cb04f1) (w 0x35413c40cd819a 0x37606e827881ab 0x9e2074c0e904f1 0xc1c13c43018602)) (q (w 0x6fe0df8278860f 0x9e2177c2ef04f1 0xa9c13c42f185e2 0xc5615a8374854f) (w 0x9e215cc2b904f1 0x70413c42a98552 0x71e0e382788383 0xc5a0e4c1c904f1))))))) (q (q (q (q (q (q (w 0xaf413c4317856a 0xc861b88278857b 0x9e2191c36f04f1 0x22d413c433593aa) (w 0xd1e56082788687 0x9e21aac9f104f1 0x26fc13c435b92ca 0xd8e54c827886c3)) (q (w 0x9e21b6c9db04f1 0x2a1c13c436f9506 0xdd658c827886e3 0x9e21ebcb3104f1) (w 0x2ca413c43d988ca 0xff648f827887f3 0x9e2206cb2d04f1 0x284c13c441f93c6))) (q (q (w 0x115640e82788893 0x9e2232cbed04f1 0x25b413c449797c6 0x12be5eb8278894f) (w 0x9e2261ca6104f1 0x1a8c13c44d59862 0x12b6256827889e7 0x9e208dc11b04f1)) (q (w 0x11bc13c453392e6 0x14f664d827888df 0x9e22a5cc9104f1 0x186c13c43bd877a) (w 0x15a660f82788abf 0x9e22b9ca2704f1 0x138413c4589949a 0x1636525827889c3)))) (q (q (q (w 0x9e22c9cb7d04f1 0x2e5413c459f99a6 0x174665782788b47 0x9e22fecbbd04f1) (w 0x2bdc13c461b91ba 0xad615a84328c3b 0x9e2198c33104f1 0x4bc13c40338066)) (q (w 0x10ce23b8278825f 0x9e212ac25504f1 0x20cc13c447798d6 0x18fe53282788c57) (w 0x9e205cc0b904f1 0x259c13c465f8e92 0x2f605e82788cc7 0x9e20f4c1e904f1))) (q (q (w 0xd9c13c413d827a 0xbb6176827886cf 0x9e2223c44704f1 0x4fc13c41b38366) (w 0x3460688278827f 0x9e2193c32704f1 0x29b413c40898112 0x36606c82788cd7)) (q (w 0x9e2339cc6d04f1 0x108c13c45c98b92 0xf361e682788847 0x9e231dc63b04f1) (w 0x11e413c446188c2 0x117e22f827888f3 0x9e2058c0b104f1 0x9c13c436586ca))))) (q (q (q (q (w 0x9e61598278804f 0x7042b189f90065 0x2f5427485690b42 0x80464e842c8067) (w 0x143c28b800c8403 0x18a415486088567 0x9ac02481f489d3 0x2ff20fac2150166)) (q (w 0x232c0978333078a 0x1fec3ee8387096e 0x21c414481cb02b6 0x128c58a81230606) (w 0x1c244c48b088247 0x22dc4948cb90826 0x15f42b1837107fe 0x217c30888af0aee))) (q (q (w 0x217a10ac613079a 0x228c49482f10246 0x18c44ee412389ca 0xf16251805f0e1a) (w 0x1e8405180130ff5 0x217c38488e1078a 0x184c30888af017a 0x3cc29489948027)) (q (w 0x34343d080a30ff6 0x15ec44383ff0026 0xb2c1558c110662 0x128c58a862f058e) (w 0x1dcc09184e51146 0x184c05e885f0ac6 0x184445785a1106a 0x29403a82228027)))) (q (q (q (w 0x1ce438b86af0e06 0x156c2e284110e7e 0xa2c02f89e91366 0x62444380a30f42) (w 0x1f745ef87fb1982 0x2ecc27f82b309ee 0x20d400981c90ae2 0x22f405e85a110be)) (q (w 0x2c5430888af110a 0x13ac27288a30946 0x4e30987730246 0xffc46888e31971) (w 0x30441be857b0a3e 0x125c46583710d16 0x16ac05481c10236 0x18bc0918013116e))) (q (q (w 0x2c5430888af0c26 0x1dcc27288a30946 0x2c460882148027 0x22bc309862f0382) (w 0x228c2518b150c22 0x6343fd407589ca 0x1e8429480eb024e 0x34444688bd300aa)) (q (w 0x1d1c3888727085a 0x2c620984a31612 0x70403a83711395 0x1d630888af0c26) (w 0x217a091c3710af1 0x2a405888cb0ba2 0x2c630888af0c26 0x1de41a18a690c69)))))) (q (q (q (q (q (w 0x17cc46587590bce 0xccc02885d70232 0x181c25a863f07f6 0x15d42de8467098a) (w 0x28720c4c4070866 0x238401284cf00e6 0x18dc38483e1095e 0x9ac24384270cda)) (q (w 0x165c519840f04d2 0x189c17a859500a2 0xae41168bd50bce 0x10cc6088215038e) (w 0x62445f83ad07fe 0x184c274862f0946 0x20d405888b70ac6 0x9630888af1146))) (q (q (w 0xb2c02881c71491 0x12e42748025088e 0x18bc0c488bf097e 0x22bc2b184a30c26) (w 0x20d405888b70c22 0x9658a84e51146 0x10c43ee815910e1 0x1074531802700a3)) (q (w 0xb1c16582ab110e 0x5662b1840b0ae2 0x10c434585730cd1 0x10745318027139a) (w 0x316c3fd40278bca 0xc240a98871146a 0x3c28e822d02ae 0x221c25a84c509d2)))) (q (q (q (w 0x15ec0e382b9004e 0x228c3178c110662 0x9e05e885f0ac6 0x298c0e382a90459) (w 0x9c22382cb058a 0x128c309801302b2 0x22dc30888af0ac6 0x2c5427288a30162)) (q (w 0x242c15182748027 0x12c3fd80a30756 0x50462e8bdf009e 0x13fc15985e703d6) (w 0x181c15484c5045a 0x158c22382c50cc6 0x184445780bd10be 0x119c2bd40278c26))) (q (q (w 0x101c30382b9098a 0x147c1f0832682a7 0xacc49a83770d2a 0x9d20abc22709fe) (w 0x89c1bb869507ba 0x5540cb846a82b3 0x12c093815702b2 0x31742078ca5009e)) (q (w 0x10e411385e703d6 0x1461a180508097 0x63c4b7865b0301 0xddc5ef87fb1982) (w 0x13145ea800f0566 0x12d4130826904d6 0x12c4ff88870b3a 0x1440d982270bce))))) (q (q (q (q (w 0x9c0a982c70ade 0x10e421e840706ce 0x18bc2d088350026 0x228c2518b1509be) (w 0x2f442f856309ca 0x3e3098611115e 0x3e00780750049 0x4e45188e11375)) (q (w 0x9e278845b0ee5 0x22da025c5e50c6d 0x2d6c1bc804b17a6 0x2d842a488e1077e) (w 0x232c251855b0e66 0x14645184ff19e2 0x1f1203ac60b08bd 0x19d40a44155843a))) (q (q (w 0x185c2a786888293 0x226429985a307aa 0x23542ff83d882af 0x56619080e70a32) (w 0x236c268806503e9 0x13142ae802f0ada 0x18043038be90066 0xc640ac81c10592)) (q (w 0xedc47284e50442 0x5b4194817102ea 0x62c0b080d302ba 0xf541dc8157111e) (w 0x168c07385330642 0x226428c8617059a 0x55e1a08b788067 0x22640acc60b1629)))) (q (q (q (w 0x6741f3416d887e 0x14242f841718526 0x66444b88990faa 0xfa41f386790cea) (w 0x2e8c5f3889682eb 0x12a40ba82670d06 0xe6411681710f36 0x71c30082a9111e)) (q (w 0x5b416582c5077a 0x2bba0bac30301c2 0x6a4145818980be 0x219c18180e10596) (w 0xeec30580328317 0x674360809302e2 0x8b458a818b0f36 0x71c154872910aa))) (q (q (w 0xb1433183f90392 0x20a418180e10596 0x5b4433817508c2 0x139c44b403390ce) (w 0x10f425580a08127 0x99403b88f90886 0x65c002800301ae 0x2866418896800b)) (q (w 0x284206bc5d91825 0xde4211416d8556 0x24c16b822910aa 0x1e6c143818882eb) (w 0x6a40e487290146 0xcc07082cb0cc6 0x15420c41898126 0x28943cd818d024e)))))))) (q (q (q (q (q (q (w 0x18643b887010d9e 0x3840d481c901fa 0x62419980930066 0x261c04940fd8fde) (w 0x28c3cd82870317 0x2f9a0fac7ef0e52 0x102c198853d0c8a 0x19cc16382ab03ea)) (q (w 0x62419980fd06e2 0x1fbc01980e10126 0x93432285d481fb 0x19cc20583310a7a) (w 0x7041b882c702a6 0x9dc64f835a8313 0x1ca4305818b1132 0x125c25683330312))) (q (q (w 0x24c07e88290382 0xb5a07ec03301c2 0x135424b88550666 0x3f4049803301c2) (w 0x3f40ba80328313 0xe0c22241758666 0x5d416282a710aa 0xcc07e81891052)) (q (w 0xb12019c09301c2 0x2c2c44b40fd8556 0x23e281808e82eb 0x2e25a84b30015) (w 0x1fea0c4c63d1809 0xdd20c5c8cb0f06 0x19d449641f58a82 0xada10ac6210ff6)))) (q (q (q (w 0x1ad436f814b0032 0x18843308ca68297 0x88e1798254843b 0x2e2212ac1c70591) (w 0x137c3d642658a2e 0x55a134c4bd1052 0xa0a13ac38301e6 0x12642f9426984d2)) (q (w 0x1d9c48082568507 0x8a212bc76d0eba 0x2ac444b42938f96 0x426d87b88547) (w 0xb2627284e30f8a 0x64e272860f0325 0x67c18180e10b19 0x7c0ba419f8326))) (q (q (w 0x138453a85cf02eb 0x10fc0ca84e309b6 0x5d217ac6810326 0x2fc29d800d0b9a) (w 0xbd445083ed127e 0x29d429984db09c6 0x14442538623087e 0x64c0ca84e10d02)) (q (w 0x44608887b8817f 0x62a0bac19f0f71 0x26440ba800109c6 0x136c05f8193087e) (w 0x138c2728110817f 0x5d627288a28223 0x1bdc48089470a4e 0xd0446583850786))))) (q (q (q (q (w 0x64e4ae80db0fba 0x540a785510851 0x31e404f80210032 0x1cec46882b7093a) (w 0x238435a86df0d42 0x1bdc37c86fb0dfe 0x104c1a08b790786 0x258c0d8809e802b)) (q (w 0x133c468852118f2 0x1cec15b849d05be 0x1be437f88e10dbe 0xe0420983410dee) (w 0x161a00cc01506f6 0x238420984cf059e 0x221445e80151312 0x258c281824a832b))) (q (q (w 0x1ccc118849d05be 0xdec00c81950dba 0x221420980150702 0x14842ac4015917a) (w 0x1bdc39982df03f2 0x6341ca40198946 0x9dc14687a1032b 0x97c11c85ca833f)) (q (w 0x1bc43a587531932 0x127416f855b0a06 0x1bfc36f873b056e 0x23ac0cf83c90df2) (w 0x159c00a84a30032 0x31445e88850c5e 0x37c06788870682 0x1f744ae82750ff6)))) (q (q (q (w 0x444451865101b6 0x257469584c70326 0x25c41448268802b 0x64e1e183c906f2) (w 0x21c040829f1355 0x18c0c6809102f6 0x27442ac87a1092a 0x232c50585270ff6)) (q (w 0x1dd43ee8341098e 0x175c2c240879146 0x1fec28f819f140a 0x18842518bb50ab2) (w 0x1bfc3ae873b010e 0x221c06d895d0dfa 0x37c00a885f019e 0x33c44381931146))) (q (q (w 0x257406d87dd0682 0x139406f801510be 0x2c23f8c46802b 0x330426284b507f6) (w 0x2ac03b807f1aae 0x7c0378291102e 0x21e28c8785012a 0x232c2ff8bdd116d)) (q (w 0x9a440a84c511fa 0x21c4fd816f0816 0x5428c878500ee 0x40442f8cc101d6) (w 0x21e0c684e51146 0x110c21e84ab0055 0x89c0608141098a 0x5be40a88ca8057)))))) (q (q (q (q (w 0x40442f80eb0052 0x98455c4029831a 0x31f405585f504ce 0x232c661840900f6) (w 0xa428f84d71566 0x3e407580150056 0x3304034810110be 0x21c0c684e51146)) (q (w 0x217c0758051012a 0x142014c4e50202 0x2c262402b89ca 0x14603c807b15fe) (w 0xde42a4804b1799 0x20540ab88cb0032 0x14426281210ce6 0x221403c8aff005a))) (q (q (w 0x330407583bf117a 0x1f74451810110be 0x33e448d816e8033 0x1a22025c3bf1552) (w 0x7c3238cf91236 0x17fc02580350816 0x5fa028c8a3077e 0x18945fa864d064a)) (q (w 0x102c00f8cf9052e 0x12042418051098a 0x63404b8a1b0156 0x11c4c6405180d2) (w 0x1c2558a1b02d6 0x1e0c684c50812 0x82c10285990bd9 0x11e1df8aa90096)))) (q (q (w 0x2cbc37e82851a29 0x246c0ab85d70936 0x1a241ad8245062a 0x2d422e854707ee) (w 0x102401a83bf008e 0x22f4442844d0de2 0x228c29887dd02a2 0x11c28f8994808f)) (q (w 0x1c2ff86030016 0x128c00c805113fe 0x228c04380290056 0x540c6806909ca) (w 0x131c07f8cc101d6 0x3c10110be 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979533911),(2,4543804500452599660038323503693957),(3,5132063696043804879366335738077249),(4,2040039),(5,14161658060),(6,14631420108),(7,631424381959584555715206815864),(9,1544871026663293022),(11,846850122588829643959232167952),(14,631424986385772028161695146137),(15,139103523110999),(17,15385039450175134900229),(18,5172628537315148202879376262406264),(19,9150589484786903531640),(25,8449572657244570042420),(28,16711991398),(29,1720444882952609847),(38,1121502421094473780),(41,69823804943402543954854023),(44,16644841592),(48,53171269989667405922270528087676854318),(56,1148557009912316124),(58,1134989028707213364),(68,138548733771828),(69,389300641935232441916208542080267184160785),(70,626473226892253885865344344117),(71,2150175606465101724096830399414301),(73,117658012811350),(79,14647106643980540108804),(80,14362280022),(81,6789117975588439728263),(84,69825901371479),(88,41209800211553850856254637575554916393),(92,990907379897016372),(93,16913301656),(94,127008962437172),(95,139103321989175),(96,116010960257179),(101,8191345248066774179987),(102,84122639949876),(104,828762947891413044),(105,8117414157133750182035),(106,10000425012),(107,13577375652033124114473),(108,1139528916379344948),(110,84122639835188),(112,10268876852),(113,1143997875148824663),(114,8449347462419258081413),(115,10537312308),(116,10000310324),(123,436900845264011305),(126,846777894948724788),(131,572010484829126678),(136,16980386006),(138,172881389123948013721850194115256285233193),(140,4685968450061375037520),(141,1008912430745722932),(142,9408879910273146044591),(143,8523265057949247488175),(145,70126147029240944149037108),(149,2150128559605231334346751075393563),(150,4685968442363652587568),(151,76775939819706230579388468),(155,563003284097671197),(158,7084378487251285475380),(159,9335083949869669654580),(161,981886983952621719),(164,9408978994412817670317),(165,126032730542820661523546117),(166,29319845686868234897358860),(168,436899197472710678),(169,69219342024600676442734644),(170,16644866200),(172,1024086),(173,4612122911576070422557),(178,77378373727311666556936337),(180,3579091732649453518865),(182,5866771763054439981108),(184,58337681405931764069900433),(185,574474002033391397286920388742),(186,136349710483552),(187,1441221704109490231),(193,39715351877986009869311789911239737490),(196,123159664599136),(197,9372062969021512474679),(202,67706339868491292473434247),(208,139103321989303),(210,421967749017621098016838501415330152333316),(211,1153061705090981983),(215,24696938593),(217,1031425481684066356),(218,10773348923201055662093),(219,14315123789751604518916),(220,95119098552372),(223,92919806599220),(224,125905424130100),(226,8818115677718464413744),(227,125905692565556),(228,125905155432500),(229,436896996973273119),(230,15680187379546159652872),(231,4685909895568496910398),(234,139104932306996),(236,15089896044747857125382),(237,1540282755446136839),(244,1031430430359216180),(246,16980353230),(250,7932969250889076342836),(252,58492522448082075042694697135748079645),(253,10920936398135492943908),(254,1148557008704340161),(255,7748613367485058055441445875277832),(256,6653363282440614524867427883622408),(260,436900846740561928),(263,311994441502579288907440308268),(266,77078356169948673252196382),(270,9408979010907908071607),(271,307041168638452088749129302044),(273,1148557009911996468),(274,1585336894333091927),(276,66524816064572),(277,1657368647431487533),(278,12483674284),(282,202317522141229),(283,307041168638452088749129244700),(285,136901614182452),(288,14352044306644888641580),(289,77379997238960083688734880),(298,8449455560357066211380),(299,207266465316911),(300,93702598165046503502168070),(302,193520556818524),(305,12819341489),(306,7564011834922329342097),(308,1376296),(310,131407076245671),(312,106115556941876),(314,3210026233041367851037),(316,8449478081654073696308),(319,1441187617906696221),(320,7464738912279247193432720178225169),(321,202317522370639),(329,1441218405574623277),(332,106115355779217),(334,32946955232168386186657838),(336,136902151184436),(337,103372308125947652242915350),(338,15034097808),(339,12282388532),(340,12550823988),(341,12013690932),(345,14832746653),(346,1139494275454263349),(348,103915862663220),(349,4685909895568496795703),(350,103916265316404),(351,138555109081141),(352,8707908163813708087502),(353,846777896962129972),(354,846777896961998900),(355,828760198978109492),(356,2072801),(357,846777896022474804),(360,2398355982998929981462),(361,103372566488501108851007558),(362,9408857406568660320428),(363,544971293066715167),(365,846777896961876020),(366,77076658808251026444042385),(367,193520556761167),(373,860288146155643045),(374,10000318516),(375,101717107875892),(376,101717107744820),(377,136901614297140),(380,1139528366354800704),(382,3800452665382258851900),(383,68177841971287),(384,106115288604724),(385,106115288473652),(386,103915459944500),(387,101716168220724),(388,869292595154722868),(389,136901613240372),(390,106115557187636),(392,833250051756654632),(393,106115557072948),(395,9150449853405433495605),(399,15385156547615750807578),(400,139100905775156),(401,139100905906228),(405,193520556818511),(406,124258908332187),(407,463924094242095191),(408,1062975421308510260),(410,846777897297674292),(412,1441220604597854239),(417,103915527053364),(419,1148518520964980788),(423,1711436584051908637),(424,1035927981531652233),(425,307041168527758110209454997532),(426,828760199582089268),(427,66498041319241612252029068),(428,9334921798841399500947),(429,139100905914420),(430,1116976830227726456),(431,139100905914525),(432,9408668240540165390388),(433,8449437545956878884916),(434,77078356079860737182433332),(438,77378373754333814076874804),(439,1022420481855488052),(440,1022418281489924148),(447,14906410433264178700348),(451,140202430685341),(455,1720444882952609823),(457,4685968444012919971871),(458,554650336239587668538478960775),(459,37480722248663321169739820),(460,140200686117036),(467,105015642783903),(468,140200551833772),(469,140200551743647),(474,62870046294216368882516103),(478,77077322904563871630131252),(480,1441187619047702569),(489,869278299422949428),(491,1139516820878950452),(498,14906410421716555104311),(505,67),(506,14648255077280829923332),(508,869298094457651252),(510,1148557007965921332),(514,1459221259950268420),(518,1139542110049198132),(527,828760199649271860),(528,76473708738658527365038268),(530,589328980125787105439928926342),(533,102816216842384),(536,106115557081140),(538,14906410421716555063325),(539,15053020595190753755202),(541,55616491376532992417734791),(543,139101174472756),(544,9798992004),(547,8449455563653923258420),(548,9445602261633114185780),(549,8523265057949247438998),(551,180326148710470),(552,1477236208484007941),(554,1121500773101920308),(556,15301812311),(560,106114214731828),(561,16711598134),(562,9187347846801478811700),(564,103911969529897),(567,1148554809747972148),(568,202316515500080),(569,193520556695583),(571,9445872513898734010420),(572,8560320677882342178868),(573,58337201659966613343051918),(574,227057674674255),(578,7637744768020833730696),(580,1148557007093506231),(585,1010196854899879905402200621122),(589,6490633543660572011995914073202717),(590,193520556679197),(591,633902378470284653271908081784),(603,8080520668986331078804),(605,69825901346903),(609,828760198978150452),(613,1139532766213562525),(617,9408708772936409096342),(619,14966907031),(628,1148542163887808564),(631,111233277801860082050605073),(633,828762947757178932),(634,16711975012),(637,86321663098932),(638,77078282130749906077515828),(645,307041169708493860410606764060),(649,38387195238940657437827113),(653,77078355976275195363303572),(657,122408425186410819356295234),(662,7637807818416556556438),(664,53332153065494),(665,140754468184116),(672,118209782145156),(673,8117414155484079988869),(677,1031424930250530868),(678,3800466180030907883537),(687,9371774752391269875764),(688,4058747620308732477478),(690,15436906723),(706,202317522280496),(708,1031427681043161140),(709,8560320695475333529748),(711,1135012671898640540),(712,194070715285591),(713,631425893006340742445142319156),(719,6789185535630768283700),(721,139100570230836),(727,1657454961510326313),(728,1396149423549374486),(730,855785096552194183),(731,950363987329343654),(732,345764107516461582118808967110381446242440),(733,115461676867485035196833886),(739,2080894),(740,7121289979352054800436),(744,631424381885793075820741197876),(745,106115154288692),(753,13503584176538181550126),(759,139654017433774),(760,66526963794000),(762,463924094242054166),(766,42540468493656437207741907895025860660),(781,869298094122147892),(782,9445872497402972569652),(789,7121289979352054923316),(790,1139548160517324957),(795,77078171657473041341350078),(796,1720444884026351671),(797,16912449588),(799,846777896962039860),(801,7563903741933061734533),(805,77378373745327715944538272),(810,1139536064412590180),(814,1540300898059345990),(815,1067465274826399796),(817,103366442246196),(818,16913473660),(821,1130504672546816052),(825,950360687451996212),(838,1751936540138848260),(839,3481897),(841,1787965337157812228),(843,1823994134176776196),(844,1842008532686258180),(846,16912679033),(847,1441221704109449264),(848,3449161),(850,176478864670768),(853,136354475475031),(854,3481873),(856,15302066301),(857,3318043),(859,3547421),(860,3547423),(861,100615985537171),(862,3252517),(866,17047691390),(868,1589797059492610056),(869,3800421130838347161622),(870,3578974621465345032200),(871,3547433),(873,14499618272979467206722),(874,1783483730447679532),(876,1819512527466643500),(877,1842030525603495980),(879,3416373),(881,8781695141208057700527),(882,3547445),(883,1860034479222349855),(884,572008833883758630),(885,3023159),(887,3547447),(888,14942340130748496445506),(890,421971238626495623837783361260723659489286),(896,3547457),(897,3252549),(899,3318111),(902,59378191638545),(903,3481929),(904,3514697),(906,56826413324834500674486412),(907,14610298737421724516418),(911,66524816048169),(913,463924093771833366),(917,262463237744553761983627837444),(918,2555846082063747991168796903096350),(920,8449613206687204286623),(925,3514721),(926,2951794330158475034632),(928,14832050273),(929,197370860855390),(936,1445725305683058743),(942,3481969),(944,4685896368825488080944),(946,14610393324560650289196),(948,8120967262),(953,1117012568181407864),(954,9150409303414520447096),(956,3416445),(961,69824827285535),(962,76472675441731484377055377),(967,86321931657268),(969,59847953106111429574983815),(970,14966268001),(971,1585320401457348625),(972,1585336894332993567),(975,5608476799326570856500),(981,193520556802065),(986,968375087236694163),(993,1720444882952626235),(998,58337607600936672474423449),(1004,1153061709319749852),(1025,1148557009173881015),(1026,1333140808999944228),(1029,9408668240540568223894),(1031,9445881522747256332447),(1032,138003474841748),(1034,4685909891719199383574),(1060,76473708675591087668052088),(1084,1477236209624621061),(1088,9445881521098123124919),(1091,1116972980930379896),(1104,106115691282591),(1110,262474118076930293647676858374),(1128,188023401332823),(1129,626473226892776309469433274421),(1130,76473782489586229948162196),(1132,1720444882952577055),(1133,108313439240333),(1136,3383639),(1140,3800452665381587591190),(1141,3383607),(1142,1720444883153903647),(1143,1396185707164590121),(1144,105015844151461),(1145,1071984270166614182),(1149,188574767759422),(1150,463918594066292758),(1152,3383679),(1156,981885336094474395),(1157,77076142159802075190575246),(1158,1148557009912430812),(1161,139101174472878),(1162,911230263721344474257608540208),(1163,1148557007965921468),(1164,1157494381789249600),(1169,29319661219447290957447199),(1170,572010485298987070),(1171,210562987049040),(1175,9408668240539762811030),(1176,9408668240540568117398),(1177,1148557008569901229),(1180,170437120548886),(1181,176478126587984),(1182,29319919473864323361112112),(1183,633901772789642017670159401105),(1184,1153060608667254963),(1186,180326282944580),(1189,227057674805342),(1190,57429843203460139597349006),(1195,227055460081686),(1198,1116976830227611700),(1200,226505905651792),(1201,262470492037476332793191841836),(1205,77380661294714143680905388),(1207,77380661164109754017243289),(1211,175934678769712),(1212,3579091732649453535280),(1217,1148557009912398008),(1220,3383655),(1223,7305586271207541497895),(1227,16912678965),(1230,3579091739247529984008),(1231,19647073926784455528464392),(1232,1612345297286389801),(1233,5152286701149998147341654684778638),(1238,210562785665094),(1241,53332488536072),(1242,436900846270726152),(1243,4686035998005652611101),(1244,711652309847171095),(1245,27649646686),(1248,3449129),(1250,115461677079162465094197310),(1251,23623114846),(1252,23623114844),(1255,3578983638010448625672),(1256,193520556818449),(1257,77077212197062438848536726),(1263,180326417088580),(1266,495455339148984400),(1267,38387379706384144789012528),(1268,486442092244631600),(1276,9335097462319832473764),(1278,1153061709319880894),(1281,1044961022799282309),(1282,9408965508355497320607),(1284,3579091736498750930966),(1287,137454121574547),(1290,1441187619047702545),(1292,3579082725450198794288),(1295,67707446749699107198189704),(1298,1441187618913329169),(1301,1044961022799282285),(1303,138555176222816),(1305,125908712800453),(1307,307042076661112988414421516332),(1312,1044962122512515238),(1314,963857191877664901),(1315,66497856833787026402869393),(1323,8744747577974843482260),(1325,6789122481387425939592),(1326,1720444882482815007),(1329,1040455772629491847),(1341,626464157218722868461999202452),(1344,1071983720276738214),(1346,180324470497288),(1348,9445881521095975510191),(1352,1612349146651090982),(1375,495449289687285808),(1377,1130533264211607716),(1382,732917934022602877949127720968),(1384,180326417072136),(1387,1153061709319749822),(1391,1612358492499664937),(1392,1720444883154198590),(1393,1139540462862303411),(1394,175926223011881),(1397,9150454357554480742416),(1398,1396149423549374502),(1400,1585336894333083677),(1404,67102393472023290447011975),(1406,1026918033095172228),(1408,139653278580857),(1411,196819964190807),(1413,125358687854678),(1414,9445881522749269713084),(1415,77380661434360918045065336),(1416,196821105041478),(1418,983126),(1424,1657384041869484073),(1425,136354743689336),(1426,1148557009039663292),(1429,9445881522747390484639),(1431,14905446628856175190060),(1435,8523413693229088104591),(1438,120960709066900),(1445,1720444883154100286),(1446,138551350992960),(1447,2150158270771006118245676664365097),(1449,1148548762098712766),(1454,235851754471504),(1456,1139547059999326328),(1457,138555109081189),(1458,1589840493960421398),(1461,16711680064),(1466,123159329734855),(1468,292768064666525718),(1469,37782916796577929243263005),(1472,122113314174702019078856733),(1473,9482774996051469942962),(1474,9445881521098660233422),(1476,66498484090639526938181777),(1477,9445881521099196719263),(1479,53198639737299335484866695),(1481,8560329705974398263431),(1491,486442092244508689),(1492,495449291499372592),(1493,77380661294709194334920854),(1495,9335178527112722612397),(1496,9335178522162772713645),(1498,1585320400987488287),(1500,55616491367525793297211525),(1503,140204712665245),(1504,995365343147573310),(1508,106115691372716),(1509,9408965514402811355295),(1511,69824827482120),(1512,563003285842878486),(1518,9408965504507206557855),(1519,436899747228737567),(1522,1459221261091119108),(1524,1139548160517439645),(1527,13503584176538181550119),(1528,1148557009912316094),(1529,1441187619047546897),(1531,1441187618577842207),(1532,8523395679382683246727),(1534,14093884482798926438455),(1535,1540300897387995167),(1536,138555109965948),(1538,138553498476640),(1539,77380661294707545067479190),(1543,202317522018321),(1544,138554371571901),(1546,725163654659670032),(1547,4685968444013859700798),(1554,238057085739056),(1556,16644243509),(1562,139654017433777),(1567,53199193144132843315757192),(1569,684616420914888756),(1573,631424986385772032009985843350),(1575,55616454456021597966966920),(1576,1855536379099578448),(1577,911230263721344437423968886801),(1580,626473225859479447308235677844),(1582,77077544414117043620905126),(1584,1148557009912447198),(1588,1144031963700273247),(1593,569517103203430547493825347719),(1595,572013784035213392),(1596,119687567288493311217205314),(1599,193520556818509),(1600,16711860310),(1601,2039894),(1607,1477234009930588228),(1610,16644243557),(1612,906265805156997957200971833399),(1616,1148555357825917087),(1617,9371990951566763212966),(1620,495449291633590320),(1625,9408965499556786856047),(1628,1477237308465479748),(1630,1540282755446136851),(1632,9150301217023463555192),(1633,9408956492908697215096),(1635,77077249086046436683112594),(1636,227056064118871),(1638,58337681405931764137042065),(1643,9408979025202096079020),(1651,9408915964910768808070),(1659,436900845264027665),(1663,1657384043010334737),(1665,9445881522747994783951),(1666,837764099362381959),(1667,11363464594521126412293),(1669,117661570228367),(1671,1148557008569901247),(1673,1153061709319626942),(1676,2576140874392338483305826174320684),(1682,1585336894332592145),(1683,1130507972356915350),(1684,1153060608063275196),(1685,136354743648309),(1693,67103020796430335752716433),(1694,512564606734553706001419346056),(1695,1139536614974398628),(1701,69825498636310),(1704,14905446628856040898589),(1705,14905446626656480772125),(1706,1860056471602651158),(1707,125358352932996),(1709,7748727289405614060789395989651518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743073 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7a00ac7431621 0x2e4c134401980de 0x40c00388968053 0x193c33f8c28800f) (w 0x1eec2978bc11226 0x1f241cd83790342 0x7a41ce87a9073e 0x320a015cbc90b9e)) (q (w 0x1eec00487bf0152 0x1f243de8c950342 0x1f12015c39f0056 0xac05d40478c16) (w 0x12c4cb81e88097 0x1624134402b8056 0x165c67385988097 0x24342de89e480a3))) (q (q (w 0x1a60f685d70a3e 0x34ea03dc66917e2 0xcc5854087831a 0x2ae26f80930606) (w 0xb1207cc21b04d1 0x7a40fa4103887e 0x55e30282c48243 0x18aa0b5c1c104d1)) (q (w 0xb1a0b7c78f04e2 0x17220bdc0cd0556 0xaa4478417f8392 0x5bc18483f107d6) (w 0x3f20c9c3030332 0x330457c40cd819a 0x298c15940fd910e 0xffc66484c5116e)))) (q (q (q (w 0x67e2a9899d0e66 0x13fc0b088db0171 0x19bc28f805f033e 0x2bac13386850952) (w 0x2ac45183e702e2 0x67e0cc878f045a 0x67c1d183a10315 0xaa40e3822d0317)) (q (w 0x64c0ab86010c0e 0x168c138830902de 0x2ac4ae885f0606 0x1eac02f86c882df) (w 0xe640b887a10516 0x1424317854f0d0a 0x67e0f5859c82e3 0x221c317818b0325))) (q (q (w 0x55c116817f019a 0x180405583f910be 0x62e18182c50c0e 0x153c3d0868506d9) (w 0x10fc4508303031e 0x184414088ae8363 0x1ce436786a10eba 0x1e5c254873f0e6e)) (q (w 0x149c2a7811b04d2 0x1f7428488cb0156 0x6c421f88c904e2 0x198c44341b18626) (w 0x111c00f41c18876 0x1a144ae811b0876 0xc0c0c7854f0892 0x16720f4c1b10156))))) (q (q (q (q (w 0x103c3e6822d04c2 0x26d445b81c70bae 0x17c054801f1952 0xaa425482690516) (w 0x55c31581030236 0x232c293854f0606 0x7a60f487a10156 0x186c15486850c95)) (q (w 0x7ae181862b031e 0x7a645181e90a9e 0x7a4055800103d5 0x242c663818083d3) (w 0x111c01f818b019a 0x70457e81270856 0x8f408d82691982 0xfac33a808907ce))) (q (q (w 0x63c0f48303074a 0x5fc591403f8c56 0xfac33a8089007e 0x7a40c78303074a) (w 0x33630082c4807f 0xe641168a8907d1 0x71c0dc85a882ff 0x24237867902fe)) (q (w 0x2dea0c5c2a90606 0x12a414580890b7e 0x1f743d08365115e 0x5fc0cc819d038e) (w 0x1fec29482a90c96 0x9a445180ab007e 0xc0c066818b0236 0x1f7201fc62b077a)))) (q (q (q (w 0x111c116816f02e2 0xfc48c8b23038e 0x62c451811b04d2 0x3341df82a9054e) (w 0xef432881a90606 0xfe181863f0c56 0x19d40b7c60b0111 0xaa418180cd02fe)) (q (w 0x5ba0b8c03f0c36 0xc0c0b881c706ca 0x2aa01fc03f0c56 0x67c11641718002) (w 0x71c22385d7081e 0x7c45b83931412 0x149c0ab80a90946 0x228c3fd885f01e6))) (q (q (w 0x40c154811b09ce 0xfc2e381710606 0x22405583d70c56 0x1fec46c885e803f) (w 0x216c52e87f48207 0x1f72081c1030012 0x1cec112850909ce 0x149c05481030f12)) (q (w 0x12ec44f41038156 0x228c3f880090a6a 0xfc2e380ab0206 0xa9c31f4103803e) (w 0x7c30583030206 0xfc2738684803f 0x7c2d1801f0326 0x7a200fc4e50606)))))) (q (q (q (q (q (w 0xfc00f84e509ce 0x1fec4db87dc803f 0x10fc0b7403f90be 0x14c42f14103803e) (w 0x1b6c3aa8ba90546 0xd3c2e2808b0716 0x1ae43bc88e10c6a 0x1e5c39f87350e66)) (q (w 0x14a407984a90516 0x1f743fd87a10a12 0x40c45188bd10be 0x67408d84e704d2) (w 0xc0c1f9896f07de 0x9c419980ab098e 0x1944272843f0112 0x10c412983130732))) (q (q (w 0x14245ef408b803e 0x228c42f87dd0ff6 0x2ac21f808904e2 0x10fc04484e70c16) (w 0x22da08dc01f09ca 0x1e5c3998cc9001e 0x228c3ee87a10a12 0x9c405584e70206)) (q (w 0xa64272843f0112 0x19b428f8303061a 0xe64218808b04ce 0x228a007c01f0626) (w 0x139c305808b8362 0x139400f843f0112 0xfc4654157801e 0x22413881031146)))) (q (q (q (w 0x3c272801f087e 0x92007c4e702ae 0x15ac012403f8b5a 0x11841818371007e) (w 0x46c045843f0112 0x96081801f09ca 0x5e40c080c11705 0x2c445b403f966e)) (q (w 0x131c1b18cc1007e 0xfe13482b91646 0x26842d68173116d 0x1cec3d587a1072a) (w 0x18d43bb877f1312 0xccc26388af0b7e 0x1f74284885f04d2 0x9401f866b1942))) (q (q (w 0xf7c1e783e108c2 0xc3421f8089001e 0x10c418180ab04e2 0x7c27281030116) (w 0x2f742d540b18236 0x54c32f8cc30aee 0xfc33584c30162 0x9c418180ab004a)) (q (w 0xf3c21f8089061a 0x22c218846107c2 0x3c00f84e50236 0x228a007c4e70206) (w 0x139400784e70206 0x31a4009865c801f 0x22bc2e885c70116 0x10fc04484c70c22))))) (q (q (q (q (w 0x47c27388b70826 0xa9c181801f0862 0x228c0558103001e 0x3e272810309ce) (w 0x3a009c06704d1 0x75c39e400f81c2 0x962938b14803f 0xd8201fc21704d1)) (q (w 0x18ea033c10905e2 0xe9c566408b8c16 0xa9c27983550352 0x2c6178855e8157) (w 0x2152060c6211619 0x2b0c32641038002 0x47e00783d28237 0x9a0a9c2b106b1))) (q (q (w 0x65c5dc40278902 0x5be0048b8482af 0x83a0b2c19b02c9 0x2409741718b66) (w 0x5ce2928208825f 0x52a0c5c0090c6d 0x12a40b4414b8192 0x64e0d681a482d3)) (q (w 0x9a20cec29504d1 0x6ec134419f852e 0x6c60dc8268834b 0x9a20dcc28f04d1) (w 0x169413441bb8536 0x7a62d082688383 0x9a20f5c30f04d1 0xa4413441f58602)))) (q (q (q (w 0x1be0378268840b 0x9a2036c06d04d1 0x194134406b80d6 0x6fe0df826880cb) (w 0x9a2104c2fb04d1 0x774134420b85de 0x77e0ef826883bb 0x9a20f0c1e104d1)) (q (w 0x79413441e783ce 0x6f60de826883cb 0x9a20e1c1c304d1 0x81c134420d841a) (w 0x78e0f18268840f 0x9a2107c30704d1 0x84c13442178476 0x84610882688427))) (q (q (w 0x7c210cc21904d1 0x7dc0f741f183ee 0x7ce0fb81f283df 0x16aa10dc1f70b59) (w 0x7dc2d4423183ee 0x1ce0fb80728473 0x18fa0fbc1f7062d 0x2d211dc2a705e2)) (q (w 0x8f603c819f00d6 0x92e1d985e70315 0x108201cc0090071 0x97e1df88a30b5e) (w 0x1f1a134c5db0505 0x18146ad42818002 0x3ac17482e706f2 0x240447081e512ae))))))) (q (q (q (q (q (q (w 0x6860d087b08507 0x3ee08280fb0881 0x7a42b181c31405 0x70e00d814e820b) (w 0x37606e81bf0595 0xba417382eb0431 0xba40ee822c8433 0xa3e40583a9055a)) (q (w 0x24bc15781e30881 0x341422042919262 0x5f40c08133026a 0xa560b584f2826b) (w 0x139c45184c70311 0x8340bd84408313 0x2e3a0bdc01300da 0x86401f420d80ca))) (q (q (w 0x173c0de85768433 0x4c0368440837b 0xa6e0d88334852f 0x34214fc1bf058d) (w 0x45e10581e3022e 0xa6e10583230535 0x8aa151c189111d 0x11d42c1422b8466)) (q (w 0x17cc11a845712c6 0xdec1c0866f0bae 0x13b428f83f306f2 0xac610780328467) (w 0x2a120d0c1a10f8d 0x7741ad405b80b6 0xea42a082e305b6 0xa9c105829b1016)))) (q (q (q (w 0xb8413182108573 0xb6e0dd8ccc858b 0x1214128845d0955 0x1eea128c07d016a) (w 0x13c10c42e18546 0x7a45208051008a 0x1e12027c1e50ac6 0x134a028c4fb0a32)) (q (w 0x7ca10cc80304da 0x65c5c441f384d6 0x1804182825484d7 0x1240f942558cce) (w 0x4040c0801d1a4e 0x214400787b08093 0x6de12081b683e7 0x906435800f0f79))) (q (q (w 0x1ec2136c0eb1271 0x160457642eb89be 0x7e42858353089e 0x10842de82690be6) (w 0xa4c1e3833304fa 0x13fc27682330452 0x18bc30b87690be2 0x1dc437787010c42)) (q (w 0x1cec38887671312 0x18643b6875d0ede 0xfcc3df82298946 0x185c34582eb0c1e) (w 0x18643b6875d035e 0x1ecc26f87bb09be 0x183c114423389be 0x1db43ae81af07e6))))) (q (q (q (q (w 0x137c3d887bf0c32 0x1940358440835f 0x137c0d7869c80cb 0x6be26f87ba80d7) (w 0x1f645a6406b80d6 0x1da44e4851f09fe 0x1dbc39d88690466 0xae2035c06b0c32)) (q (w 0x8ce03582298c1e 0x45c4b5807506a9 0x1a2c30782a70416 0x1e5403586170466) (w 0x1ac1148c0480eb 0x82c14f406b80ea 0x1aa03ac541054e 0x182c08f406b89b6))) (q (q (w 0x1944035860f023f 0x66e0cd8a1e80d7 0x2bb43aa803d03b1 0x17cc0b885e30b62) (w 0x8ac13e84210b7a 0xb5c5fb84730666 0x128c3d986170f52 0x1dc437787010f76)) (q (w 0x1db43ae876f0e76 0x2514396403d8c32 0x17c424e83ff09da 0xbb43d38b3d0ed2) (w 0x58c1258bf900a2 0x1d74629878d007a 0x1dbc3b687110e76 0x1ec43d984a30c32)))) (q (q (q (w 0x137c0f687bb0f82 0x12c432884c70c42 0xfcc307806b0afe 0x136201ec60f0116) (w 0x106c377818b04da 0x186401e87710bca 0x1ac25884df0f62 0xf63078651023e)) (q (w 0x34422080e900e9 0x79410581170f6a 0x14426d803c80a3 0x245201ec06b0c1e) (w 0x310c251828908d2 0x194431d862109be 0x1d743b7873b0c1e 0x182c01e86190eda))) (q (q (w 0x9aa01ec4db035e 0x37c220405181b6 0x137c3b487ba80d7 0xf601e85390a3e) (w 0x2ec203ac4a301ad 0x1612045c3e70c02 0x73a068c5e104f6 0x35e60b8d190a56)) (q (w 0x1dc03e83ab0269 0x4d62f2818a823f 0x187a0d7c75102ed 0x151439841cf8382) (w 0x1ce43ae825e83b3 0x153c07b85590666 0x2ebc11642298946 0x188412589d306be)))))) (q (q (q (q (q (w 0x97e13081f08467 0x194220803104a1 0x1e140af820d0266 0x67c1b98221030e) (w 0x81461f403180fa 0x86010840480cb 0x8020afc25b1159 0x1362100c68f0e1e)) (q (w 0xacc1ab410d821a 0x29e23d80a7012e 0x342106c4c71629 0x221a12dc8ef0dd6) (w 0x8b20abc0a302ae 0x986032835f0e2a 0xd7c0cf81a504a1 0x1de03b806504c2))) (q (q (w 0x1b3c350875d09dd 0x1ce42eb820084a3 0x128c02f87ab1752 0x19e40e742018512) (w 0x25dc4fe41cf83d6 0x2ea439f85d70e02 0xd040bb41eb8ab6 0x84c1a880f882ef)) (q (w 0x1404282811484d3 0x105c00a41158a4e 0x8421740158a4e 0x1d6c36786a10406) (w 0x1562135c5f90ec6 0x1a941e4426d8b22 0xa4e26b8c5c84fb 0x83444b81071195)))) (q (q (q (w 0x244c1f541078946 0x25bc0c783a50372 0x14a410a429f8cea 0x85610688970a3e) (w 0x344c30a8d0f115d 0x17d445b81fd16c2 0x21c40838675042a 0x41e10688971192)) (q (w 0x79c11681530881 0x158c2cd89f903c2 0x49a0a9c1e9020a 0x54c2cd8cc1040e) (w 0x54e0c781e9020a 0x9628f80251091 0x14a4465829f0ff5 0x1dd409341fd8a4e))) (q (q (w 0x33c0f38440840f 0x4140f481530b36 0x268c2458d0a82a7 0x41e309810683cf) (w 0x217a10ac3cb148d 0x22dc02484130d96 0x1263e2820d112e 0xa3a15cc10114b5)) (q (w 0x1fec079885f0292 0xb5e46480eb053e 0xfac1f781b91225 0x5e427c82c085d7) (w 0x190413985e90302 0x602139c5631226 0xf9c61a8491091a 0x79c0a982eb04e6))))) (q (q (q (q (w 0x158c0f481bd1142 0x170c36c4153831e 0x1d742f086970bf6 0x1cd439c8ca90046) (w 0x1e8411689d10636 0x9dc0dd81b9033a 0x67625188bd110a 0x1bc0ca835d024d)) (q (w 0x1fec0a98d2a8373 0x232c05488b701e6 0x3ac464889705ae 0x6f610687c50a9e) (w 0x2582139c297024d 0x6f442f82c18506 0x7f425180a9116e 0x1f1416b88cb1192))) (q (q (w 0x41c438820d112e 0x6f630987c50622 0x1cdc39c8251115d 0x149c4e886150e7e) (w 0x86a128c20d112e 0x7bc2f7859b1502 0x79c0ca85b91a7a 0x13fc4f342eb831e)) (q (w 0x1894324893f0b7a 0x9dc14c83db07c6 0x63c17b854f05d6 0x2a445b84a31192) (w 0x328a14cc8971196 0x193c69485cf0436 0x192423f89c48437 0x1ccc12780b31202)))) (q (q (q (w 0x2d841128485012e 0x6540f7821b09fe 0xf5445083cb07a2 0x1e8414c83790742) (w 0x6f4075854f04a2 0x217c07987fb031e 0x1f14438810705ee 0x232c05488b71192)) (q (w 0x1c320f7c20d112e 0x46c38285bd17ca 0x44016840b0d1a 0x17342e780848237) (w 0x115c18f8396810b 0x2b44386822f0e16 0x2fa440883ff11b6 0x1854457811b010a))) (q (q (w 0x3bc44287a100be 0x5840de825b01ea 0x63c06d815d0252 0x225c08380f30ff6) (w 0x1464438836b0f8a 0x1e1210dc8c9041a 0x1bd4101424f8b72 0x1cd437786cf063e)) (q (w 0x17c14582250e7e 0x22f444287a10436 0x4a40de80f501de 0x1fec0c780db02ba) (w 0x41c17b885f01e6 0x21c41b587c5112e 0x4a6464820d0a32 0x29c3c283a10b71)))))))) (q (q (q (q (q (q (q (w 0x7bc28c80db0252 0x1fec0c780eb0a9e 0x41c17b885f01e6 0x23243e28871112e) (w 0x1f1409288cb041a 0x24cc24f8c068253 0x80e69581ef8cea 0x1fec0c780eb0252)) (q (w 0x41c17b885f01e6 0x225c46487c510e2 0x2282094c613041a 0x1a3c0ff4215842a) (w 0xadc36e86e11202 0x27c02e81ad0192 0x149c28385030e2e 0x10444d68652835b))) (q (q (w 0x34c0ab42518bbe 0x3ac1b580db0436 0x1fec0c788c90252 0x83444b810701e6) (w 0x86e27f87c510e2 0x1f7429382510359 0x41c45e88850436 0x6b60de820d112e)) (q (w 0x195c09382cf1009 0xec0c982b7018a 0x1bbc36786e51202 0x6b412e873f0e66) (w 0x3ac45e852704b6 0x63c07781bd0252 0x225c08380f30ff6 0x3163e28871041a)))) (q (q (q (w 0x63c06282031195 0x1f1444b80f30ff6 0x232408380eb10e2 0x249c2dd40c5841a) (w 0x6b61b48025175e 0x63c1ce808b05c9 0x1caa045c44b06d2 0x1d741c7887901a2)) (q (w 0x1cdc39c89010d42 0x3b407889c70e66 0x6b4457808b0ff6 0x9425188bd110a) (w 0x22dc225822f0f8a 0x83444b88cb0152 0x2424296408b81d6 0x6b60c7839d05ca))) (q (q (w 0x17406481c31339 0x3c41c786d90d2e 0x3440d687fb01da 0x1ce435b89010eba) (w 0x9743ee873f0e66 0x13fc5b0850d0a32 0x22dc225822f0116 0x22f444288cb0152)) (q (w 0x94251889701d6 0x862012c7c5041a 0x940a484890896 0x1f1446480c510be) (w 0x6f408380eb10e2 0x1bc2012c6130252 0x354c28385030a62 0xe34115821e818b))))) (q (q (q (q (w 0x133439288fb0eba 0x22f444280c501db 0x96c2518527004a 0x21c417b885f0622) (w 0x232c10688970f8a 0x83444b8b65044a 0x18cc08a40c59196 0x31630980c481e3)) (q (w 0x1564378847d0e65 0x149c6a985070a06 0x46c3d041078946 0x22bc27f88850a86) (w 0x1b341ff8810822b 0x21402f828b17d2 0x185408a411b8f42 0xccc3e280db02c2))) (q (q (w 0x263a08ac4ff004a 0x4940f386e90136 0x20441ea831d1466 0x46c5f4864f046e) (w 0x149c30a88af010a 0x36c0b084b701d6 0x3d446481150882 0x1f7406980c501de)) (q (w 0x221445e825b020e 0x1e0c3fd84ff031e 0x94199854f0622 0x1f1443882f710be) (w 0x26e465820d112e 0x29c10a8063049d 0x34c08a84410136 0x13fc08387dd01b6)))) (q (q (q (w 0x9419988bd110a 0x153c3c187fb031e 0x3ac18888cb04b6 0x217c06280f501de) (w 0x225c3e2887105ee 0x7fa031c8c9041a 0x1b640c9869700ba 0x24043ae803b0456)) (q (w 0x1ccc39c86ef0d9e 0x128c29382250e7e 0x26e07a80ef04b6 0x18cc07885df0231) (w 0x26c031833d0696 0x22f444284a3018a 0x83444b88cb004a 0x21c417b885f0622))) (q (q (w 0xe4406b40638f8a 0xd2408385070a06 0x29e25185270676 0x414017881111a9) (w 0x3304139402f82c2 0x3163e280db01a6 0x50c13784430335 0x1f40938329045a)) (q (w 0x66403781bb05b6 0x1e843998d2480fb 0x1fec03e80f312ae 0x5840ae802f018a) (w 0x29c3ee819901b6 0x1f1445e888509fe 0x153c012833310e2 0x2a445b80630a4e)))))) (q (q (q (q (q (w 0x1f6465820d112e 0x35e1068d55112d 0x8c32c809f0ec9 0x6e41f387a106f2) (w 0x22f444287dd033a 0xec0ed8cbd0666 0x8ac457818f0a4e 0x1cd406b80eb02a6)) (q (w 0x23844808bff0ff6 0x2a445b80630e66 0x128c3e2854f10e2 0x89439c875d004a) (w 0x83444b88cb00fa 0x36c01780c48047 0x1fec0c780230a32 0x89439988e117fe))) (q (q (w 0xccc43887c500fa 0x2a445b8063004a 0xafc465820d112e 0x2a416088b68047) (w 0x225c46585270946 0x18c106802310be 0x128c29380ec8047 0x221445e80a704b6)) (q (w 0x83444b80250046 0x7142ce402f9196 0x158c08d8237063a 0x10c1458615115e) (w 0x4543d08073008a 0x3bc07a8157024e 0x34c0b0802f01d6 0x13fc05387dd01b6)))) (q (q (q (w 0x9419988bd110a 0x1fec0c780630a4e 0x96c3e288710f06 0x225c05488b70046) (w 0xbe46488cb041a 0xbc112809b16c9 0x225c01288bd110a 0x184c01188cb041a)) (q (w 0x13fc0458d4a805f 0x217c011806310e2 0x225c46488cb005e 0x4ac0a6403b841a) (w 0x3244ce84010036 0x6b43fd83f500ba 0x3ac0458b610a1a 0x1b5410f814512ae))) (q (q (w 0x1d743e180d10456 0x1ce4470890108fa 0x232401d82250e66 0x21c43e288bd110a) (w 0x128c0318527004a 0x232c10688970046 0x249200dc02f10be 0x17c1bc8bcf01e2)) (q (w 0x5940cc87a107d6 0xcf41a586850fba 0x221400d862f069a 0xccc43887c5117a) (w 0x232c293854f004a 0x8c031820d112e 0x12200dc02f10be 0x90c68181ef01d6))))) (q (q (q (q (w 0x1f140c783a51986 0x279413d81708047 0x14a407988e913d2 0xc44011c0230ff6) (w 0x245c27f80c10f8a 0x11b444b8b250b7a 0x2efc3ee83490676 0x2464587848910be)) (q (w 0x83401283330ca2 0x128c00d88711192 0xb640af8166805f 0x1bbc35c8d1306f2) (w 0x17d42ab84150e7e 0xb5c0fe87fb1412 0x122442f88bd053e 0xbc01184a31192))) (q (q (w 0x13fc06087c50946 0x225c59285bd122e 0x1f741a4833b08da 0x2c3c244885f177e) (w 0x9419986511232 0x6c43888c9041a 0x32c2a180fc8037 0x9615980508047)) (q (w 0x5da00dc6130035 0x32c220402f9276 0x287c23f84810f26 0x1dc10281e10166) (w 0x1e1404a818d00de 0x25042b686e28077 0x64262894d0c0a 0x175c25a81330186)))) (q (q (q (w 0x7dc0968157024e 0x1e1404a803b0512 0xbc3ee851901b6 0x1fec07587a1031a) (w 0x72c40a8cf7116e 0x149c3e280a90946 0x23244658385059a 0xefc344820d112e)) (q (w 0xbe309854f0036 0x3dc01dc2090505 0x149c1a085590e66 0x1bc15c40438946) (w 0x2ed43d08c150ff6 0x82401d873313a2 0x2a445b84a30a4e 0x8a201dc7dd112e))) (q (q (w 0x225c46585270a32 0x1f7401d86131192 0x1f1405488b70086 0xbc42f88cb0036) (w 0xbf2017c20d112e 0x33c035403b8a4e 0x61435d82728087 0x11606d82090202)) (q (w 0x7a42b18a2b0bed 0x8465c88b71932 0x1b4c45787030e9e 0x127430a81a918f2) (w 0x1a843ae873b056e 0x1bf437f88eb0dbe 0xf2437b86f90df6 0x194445e8885051a))))))) (q (q (q (q (q (q (w 0x6c42f8341005e 0x83444b85250a42 0x15c3494021894a 0x12740a38c79014a) (w 0x1bfc356873b0f56 0xf2406380c90dfa 0x22f4442828d0042 0x6c1a0820d112e)) (q (w 0x67c1d54021894a 0x63404881950302 0x22dc0828d2a8093 0x15e0c68c4a80a3) (w 0x121401a84090955 0x67c11e8079034a 0x18c1d5805680c7 0x1bc0c680510afe))) (q (q (w 0x1c02480430c42 0x51428f80210f42 0x1f1400d854f005e 0x67c04080b480a3) (w 0x8b43b98a331aae 0x25409c813b098a 0x21c0c0817d16c2 0x15e25a806f031a)) (q (w 0xffc0648d070851 0x13fc63c84c50d26 0x1a8439d855b093a 0x1be437d86ff0dbe) (w 0x2de41e180f50992 0x2dc25a805706f2 0x1240218051110e 0xbc45e88850946)))) (q (q (q (w 0x147c1a081450a9e 0x843d087c5000e 0x83444b801b10be 0x140c0a74021857e) (w 0x1af415b81b50262 0x1b5406486150296 0xe041bd82850d2e 0xf2465e81db0d66)) (q (w 0x1adc47083e50786 0x1cd439987010dca 0xd0425185590e7e 0x58c45e88850042) (w 0x83444b801b10be 0x6ac0fd8c988043 0x12743698a370e9e 0x27043ae873b0b0a))) (q (q (w 0x1bfc0ad827d11d6 0xa2437b86fb0dfa 0xd042518ae50c2a 0x22f444285210a4a) (w 0x225c42f802f0ca2 0x3dc00d8021041a 0x8600d83410042 0xab430081831409)) (q (w 0x7941d882e5055e 0x404104892f03ba 0x20c06f86428087 0x1b40d280431986) (w 0x4041048291051e 0x16143108cb28087 0x1bf40ad875d1192 0x10c2518ae50512))))) (q (q (q (q (w 0x1f1401783410042 0x147c07b40498036 0x1f1401080430092 0x8600d8341005e) (w 0x28542eb83790c6d 0xb52024c3bf181e 0x8443028775034a 0x179c17182e90b6e)) (q (w 0x32a445b827703ca 0x188433785d711a2 0x14a415f84a30412 0x1e84037873311c2) (w 0x1c0439c875d0092 0x217c2518bb50e7e 0xd0401087fb04ea 0x6c017820d112e))) (q (q (w 0x169a028c7c50a9e 0x3e401a81e50816 0x37c0d280790422 0xd60cf806f0412) (w 0x238444b852911a1 0x14c5b08ae280af 0xabc1248245110e 0x1dd417382110c0a)) (q (w 0x1441d4819f006a 0xd0402487a100de 0x1ce43ae873f0e02 0x22bc30888c903ca) (w 0x1ccc02b88b7009e 0x217c10484a3176a 0x1f1401087fb04ea 0x83444b801b005e)))) (q (q (q (w 0x9dc65440358a9e 0x6942ce82110bae 0x1dd426b8c5d052e 0xba430282ad055e) (w 0x22dc0f2852905c6 0xbc3e2820900ae 0x217c2518bb50e66 0x6c01087fb04ea)) (q (w 0x14601a820d112e 0x1bc05782470421 0x9c13b87a1091e 0x87449e8a1516c2) (w 0xd402883790752 0x13c45786111192 0x1c0402b88b703ca 0x128c5da873f0e66))) (q (q (w 0x8242948341005e 0x843fd827510be 0x1f1410688970036 0x843fd852901ee) (w 0x83444b801b0682 0x1dcc00382dc8043 0x1bc4146844d0f42 0x22f444283e50792)) (q (w 0x4d445b4027830a 0x113422987731972 0x1a8439d855b0a16 0x22f444286fb0dfe) (w 0x148428f84a30a9e 0x17ac21240358a4a 0x29ec0018105013a 0x295c0428773054a)))))) (q (q (q (q (q (w 0x58446a851b0046 0xd4013833311a6 0x14840c2854f077e 0x132c28c862f0a4a) (w 0x6c0e587fb0a3e 0x36c0178621112e 0x1f1401087dd041a 0xeac1d98c588007)) (q (w 0x146431080db0006 0x72c3fd8185005e 0x1f7410688970036 0x217c15f87c50042) (w 0x36c08f82608007 0x61428c80070062 0x44042402380de 0x2cbc0b088d50d2e))) (q (q (w 0x33dc199833f11a6 0x22f444287a102d2 0x6c0e587fb030a 0x146444b81db197a) (w 0x83406d802f0c42 0x463e280210fba 0xc4661807f04c1 0x36c008806f0046)) (q (w 0x614017854f0a32 0x6c42f81cb0ff6 0x843ee820d112e 0x238415f80030f8a) (w 0xc25185590e66 0x1240468cfe8007 0xbc310801b0a9e 0x1bc00282068023)))) (q (q (q (w 0xa4a002c209032e 0xba411082270c0a 0x16f410e862d05c6 0x143d08cff0022) (w 0x1d7402b88b703ca 0x1cfc39987390e02 0x36c02287fb176a 0x225c00d85190c42)) (q (w 0x128c01087dd0a9e 0xbc00187c50412 0x13c5914005841a 0x2ed43998057116e) (w 0x1446480430ff6 0xbc3e280030412 0xe251820d112e 0x1844f484530e19))) (q (q (w 0x2fcc46983810b7a 0x128c45e8885144a 0x148401786210512 0x1f7428c82290a4a) (w 0x225c00d80030042 0x13bc4574005841a 0x1a844e0875d039a 0x17c00286fb0dfa)) (q (w 0x55a002c0030036 0x32c00287a1000e 0x36c28c82290a3e 0x7dc3e280210fba) (w 0x217c0e587fb077e 0x83444b801b0006 0x8cc1af88d4800b 0x614080801d0496))))) (q (q (q (q (w 0x153c28f85290ff6 0x8a406d86210a32 0xefc3e28519000a 0x1f741068897005e) (w 0xafc00d80030042 0xc02c88a28007 0x16209801e8007 0x320417080e30071)) (q (w 0xe2008c003041a 0x2a43df401b8152 0x139c008401d8012 0x139c00140118006) (w 0x14a45e587a8803f 0xad413686210a3e 0x1a8400b40218946 0x1cdc144828d11c2))) (q (q (w 0x156c5d487b30e66 0x318403885d709fe 0x147c13640178946 0x8425182b5002e) (w 0x8340018c810f62 0x12240348802802f 0x8631086711102 0xc10682b51901)) (q (w 0x15405987908047 0x2ea44d98277051a 0x124427f81a30906 0x1c4595816f0bae) (w 0x19c428f852918c2 0x1ecc13684a30c42 0x128c01080230826 0x5c10680031902)))) (q (q (q (w 0x834170801f0022 0xc27389968023 0x4600184e30022 0x147c28c80710d89) (w 0x5c251826c802f 0x4464080390152 0x199410682e10006 0x184c00184e30006)) (q (w 0x4627387a88007 0xb8a00bc4e305c1 0x2fe4220401f83ba 0x68405f87c68043) (w 0x215401e88628047 0x223c01e88a6804f 0xc60818860805f 0x2bc4291832b0de1))) (q (q (w 0x69c6644035893a 0x2242021c9891522 0x224a022c8b3007a 0x1414249404985fe) (w 0xe3078002809f 0x14625b82650019 0x2fa2029c1090161 0x14da02bc0030642)) (q (w 0x17c438384ed08e2 0x15c3ea8b810ed2 0x16f434f889b0c42 0x1c043ae8bf71642) (w 0x128c30c87710eda 0x15e17c80010512 0x15c02cc4e50545 0xac401982f10062))))))))) (q (q (q (q (q (q (q (w 0x22400780010092 0x23ca019c00309be 0x22dc2eb81e903c2 0x149c0548385182e) (w 0x5ec10840618946 0x190420682670aee 0xeac6618ad70cde 0xd6c191820f02d6)) (q (w 0x317445b40638006 0x28242fa81d1081e 0x1fec07985291246 0x128c03088cb00c6) (w 0xc1ad83230552 0x34fc273885f02ea 0xb1c16583710cd6 0x3840b5820f09e6))) (q (q (w 0x15405540618006 0x63466481270d8e 0xbc401d83890ff6 0x15343d0854b0eea) (w 0xc29380bd116e 0x22dc09789788077 0x18414484a30152 0x139c00185270ca2)) (q (w 0x1c661811e80c7 0x1464190826502c2 0x1e001818d01c2 0x27a41a28337011d) (w 0xcc4660406984fa 0xeac04a8b530302 0x147c210832306b6 0x634007854f0452)))) (q (q (q (w 0x6dc0fd406b8006 0x1c0436783c704fe 0x1ac27f855b0e7e 0x1c3ee80690b7a) (w 0x175c2ed85dd0f42 0x142b0805d00be 0xfcc2b3841303ae 0x1fec2518289117a)) (q (w 0x174442f80610396 0xc07080631196 0x13a42f2800a800f 0x17341d5822d0316) (w 0x92c1ad8421175e 0x18842a782290a3e 0x62a005c0030ac6 0x330c2f2873f184a))) (q (q (w 0x13fc28a81ed0ab6 0x1fec00388b70016 0x128c2e8885f0396 0x3c07088cb0512) (w 0x24c031854f00c2 0x1e02c84e70006 0xcc00384e710e1 0xc007808909be)) (q (w 0x1e9a005c7c7000f 0x2d2c570853303f2 0xfcc30b87bb0d12 0x1f243d983850f82) (w 0xc00087b9007a 0x1c0400087b909b6 0x1cec3b389010ee2 0x1b62019c6190ede))))) (q (q (q (q (w 0x95c31c8235006a 0x1cec3b389010bb2 0x128c3b6875d0ede 0x1efc0f48028806b) (w 0xdbc17687a7006a 0x7d43dd82cb0b46 0x18640198023087e 0x1f243e083f302d6)) (q (w 0x2c00087b9007a 0xa52011c003000e 0x1ec4105811705da 0x400387b90046) (w 0xdfa011c0030016 0x76401040299aa2 0x482010c4b10816 0x2b7c3df403581d2))) (q (q (w 0x1d9c4c4803d0f92 0x76408640618c32 0x103c47687a90042 0x8625883ff13be) (w 0x5e429f832d0281 0x2284048811317f2 0xbb43cc87a90322 0x4fc3a08b3d01aa)) (q (w 0x1842b1802101b2 0xcc27784a30f1a 0xf43e484b10c2e 0x1d9c48087710d9e) (w 0x1d743b7873b0e22 0x8600186190eda 0x1d43d980350f3d 0x843d880bd0f7e)))) (q (q (q (w 0x2c30c876d0eba 0x1c01e87c90046 0x136c3dd40218006 0x1c3dc80070042) (w 0x2c54010c00b0002 0x1c3e24023898e 0x38c17040218042 0x85c0e084e31306)) (q (w 0xce00180090f7e 0xb84003801d1901 0xd6011802109c6 0x175c27f880f0cd1) (w 0x72c2b087a903d6 0x75c14484130946 0x19c431082230f62 0xb8401a87c91886))) (q (q (w 0x2400387bf0066 0x8427180231902 0x1ee2003c0030016 0x11a005c0030562) (w 0x2e003800b09be 0x21c2010c527035d 0xccc01080238c16 0x1c070820f0596)) (q (w 0x1c023800302d6 0x139402340218016 0x131c003802105c2 0x3c023400b8016) (w 0xc003800b0043 0xce30580068017 0x5b201ac159000d 0x72407240618006)))))) (q (q (q (q (q (w 0x18cc59040638006 0x1cec25182250782 0x1e1c3c487010eba 0x1c1c28bfd0f16) (w 0x622011c0070046 0x2c01a802309ca 0x1c0108007008e 0xacc05c400b8006)) (q (w 0xe1c2cf8ca11466 0xc070866b0ce6 0x33040c681b88043 0x93414683310f42) (w 0x1f741bb815b047e 0x72c25187fb0042 0xaa401988711196 0xdc416582b10546))) (q (q (w 0x137c272820f0986 0x2c003862f02d6 0x86001800f01c2 0xd0c40885e71715) (w 0xe1c0288a330566 0x2d3c1e340238006 0x1ccc63f833905be 0x1b9c2948bd10dee)) (q (w 0x3cc26383f30546 0x3c43884e50706 0x1460018007117a 0x129402f82870009) (w 0x1be5ba879280d7 0xd0c0f883b504ca 0x1c60018bab023e 0x101c28b82bd0b15)))) (q (q (q (w 0x1c46618549004a 0x330403081270882 0x8c43d0805500c6 0xb342bf806b000a) (w 0x614317868b01c2 0xa8c251815b0fba 0x21c41448007098e 0x178a002c003001e)) (q (w 0x1d4c1358bef133e 0x140438b86f10e06 0x17c10081730a0a 0x96251828907e6) (w 0x15242f282550bf9 0x943d080230872 0x61400288b70ac6 0xa24251815b0fba))) (q (q (w 0x18bc2b382a30d16 0x21c445e80e1000e 0x1fec26388cb001e 0x2c54272800300a2) (w 0x11c00580210066 0x3cc3914005800e 0xaac06a82c68017 0x38402940218006)) (q (w 0x98c2da40238006 0x78c1058213007e 0xec14a40258006 0x8ec19988cb05e2) (w 0x3842e88023112e 0x1442f800f10e2 0x8c02c80030066 0x1442f80e10ba2))))) (q (q (q (q (w 0x1600180330f8a 0xdc42038c110aed 0xc003862f0246 0x56c13b82688047) (w 0xaa40bf40338b1e 0x9c40e38465019a 0x19e415080e7009a 0x1e9a01dc003000a)) (q (w 0x8c25180e70066 0x24003862f05c2 0x11e42738035098e 0x138c10b81c102d6) (w 0x8e0018005077e 0x131c3df851305c1 0x1400484e709c6 0x1ba019c023006a))) (q (q (w 0x47c24280ad04be 0x25c0c385490012 0x11e09b87a6807f 0x31e4226803f0019) (w 0x184220804f065e 0x27c34c80e7070e 0x1742ed87a700c6 0x273c2b0815b00aa)) (q (w 0x3bc4dc82890946 0x23f43c680eb01ea 0xb8420981d700d6 0x138c3e087bf0f92) (w 0x131c1f9800709ce 0x8c0028009006a 0x1423180030066 0x73c05486c4801b)))) (q (q (q (w 0x1401c84e70f66 0x1e3439987aa8047 0x1e9c22480430a12 0xa8401d8679074a) (w 0x3cc00884e70f66 0x75c05486c511fa 0xd400380390046 0x46001800d000a)) (q (w 0xd426380170009 0xc00681f30022 0x840128440801b 0xa9c0d9816b0096) (w 0x704001800505e6 0x11542204011800a 0xa9c1d889310216 0x1ea2011c00305e6))) (q (q (w 0x4f401180eb0e46 0x11c00e80e70f92 0xa9c0d980090f7e 0x139c17980350022) (w 0x1c00683bf000a 0x147c62840118006 0x25ac28481d10086 0x1b143d382e30cf2)) (q (w 0x128c2e9802b04f2 0x1c01c87b30152 0x1427382f3054e 0x3401a80110006) (w 0x1600284dd002e 0xb1a003c0030585 0xc165400d8006 0x5e00180d48023))))))) (q (q (q (q (q (q (w 0xa9a00ec00301d1 0xc15440238006 0xae001895c804b 0xc2a019c0030669) (w 0xc1a340358006 0xee00183548073 0x13f201fc00306b5 0xc1fe40438006)) (q (w 0x12e001841e808f 0x11ba026c0030a65 0xc621404f8006 0x14e001859280a3) (w 0x4ba02cc0030c39 0xc111405d8006 0x186001847680bf 0x18fa031c00303a9))) (q (q (w 0xc331406b8006 0x1c6001813c80df 0x18ea039c00305d9 0xc1b240758006) (w 0x1e600185a280ef 0xbc203ec00301c1 0xc10b407f8006 0x3e001800e8103)) (q (w 0x7d2041c003041d 0xc0df40858006 0x19e0018066810f 0x6c2044c0030415) (w 0xc11d408b8006 0x23e00180dc811b 0x45a048c0030535 0xc12040938006)))) (q (q (q (w 0x25651788c88007 0x1eec0c4802f1145 0x25e58580a0805f 0x25c00284df02a9) (w 0x182c591409b800a 0x3204fc005013b 0x1c200ec01d010e 0x742208017021e)) (q (w 0x5e01180890126 0x15602a8c4f0f41 0x1cc22080870021 0x320c04d406f80de) (w 0x1427386b0810f 0x2960028c008127 0x29e438800110e5 0x217a055c2810f89))) (q (q (w 0x3c35540318062 0x2be0458010815b 0x29c29384a30575 0x195445840b1810e) (w 0xa2059c005115e 0x1bc427f805904a6 0x1bdc3998af10aaa 0x31dc4a580150942)) (q (w 0x26ea00ac0910a4e 0x1f7400a88b70506 0x40268885117a 0x1a242938089014a) (w 0x2c401880a70ca2 0x1d8200ac087098e 0xccc05488b700ba 0x2ac03a808d0002))))) (q (q (q (q (w 0x5414485270ca2 0x131c0588031014e 0x182c4574015810e 0x5604f80148053) (w 0x1400480a91151 0x5400d8086809b 0x136308804c802b 0x5400780ab010d)) (q (w 0x5200dc0870036 0x6c0268087015a 0x131c1704015810e 0x136c00ac015010e) (w 0x13600288910037 0x13426384e30165 0x52026c60b002a 0x1402688af09c6))) (q (q (w 0x13202cc60d009b 0x3c3e2404d8c22 0x6c04b405d90e2 0x1834059401b800a) (w 0x20404187c48123 0x131c0888014812f 0x13404a401b8036 0x16400a854f0036)) (q (w 0x22bc22c8044802b 0x1f2200dc015000a 0xba026c7b9007a 0x26c00087fb0016) (w 0x2ac01884e5002a 0x2e03a809b098e 0x31ca026c0150099 0x8b404c81df1942)))) (q (q (q (w 0x3fc00980250116 0x20c037806b0022 0x3e40168cc08023 0x63400c81b900ca) (w 0x139413b828d0f42 0x14000808300f2 0x13fc16984c48027 0x32e42ad85d707fe)) (q (w 0x2624350873b160e 0x1bdc37d86ff11c2 0x4c1e484130946 0x44199803f0766) (w 0x1e4021802f0b4e 0x20c01584e51196 0x26c26380ab0002 0x1d42bf83bf0016))) (q (q (w 0x6c3088015000a 0x11040218a0e8017 0xefc00b80908023 0xebc00f40138016) (w 0x4200cc0890046 0x182c009401180e6 0x22c16280328027 0xb9c17180410752)) (q (w 0x74025801103c6 0x4600c80890046 0x159400580131196 0x1400a83bf0afe) (w 0x1400a8b008017 0x5430680448027 0x660028459000a 0x25c457807916c5)))))) (q (q (q (q (q (w 0x323a00dc0050032 0xb7c20187370d42 0x3d421a849b0d2e 0x76281850701de) (w 0x10dc26484510d31 0x1a8439d82df0ab2 0x140c00e86fb0dfe 0x3bc07a84a30a0e)) (q (w 0x2b4402d8054803b 0x1a8421a86970806 0x156c39f87370e02 0x3ac07a80ef003a) (w 0x22bc0e587fb0946 0x96200fc005117a 0x2f7401f806f006e 0x23ac39d85590a3e))) (q (q (w 0x1bc437b86ff0d86 0x28c03740258936 0x2e9c5ee87a1007e 0x113428385c11986) (w 0x2c45b88cb115e 0x543e2807d012e 0x544012402b800a 0x2c45b801f0a62)) (q (w 0x72c3fd802b0946 0x23241f988bd10be 0xefc02188af0c22 0x25c46587c500fa) (w 0x64043801b0fba 0x2d8a00dc015000a 0x228c04384c70222 0x1400c88af0036)))) (q (q (q (w 0x159400888ba8037 0x1ca00fc005002a 0x1c00682c50082 0xb8c00983a90116) (w 0xefc00f81e505ce 0x6c04480230016 0x1b4162808e801b 0xb12009c08901f6)) (q (w 0x8400384410082 0x5c52280890046 0xea41d8808b0026 0x22dc0f282e705c6) (w 0x8c044800d1196 0x541df800b0036 0x1f24005c4e7000f 0x2bc66b400d802a))) (q (q (w 0x1ea009c0050102 0x19c431083b31942 0x1842608012802f 0x72c3d48017007e) (w 0x19c43dd8b150946 0x1c30b84e30c42 0x3400587b10176 0x542e3400b800a)) (q (w 0x15941df8011001b 0x1400580070012 0x5458088ca800f 0x1304023400b800a) (w 0x1443888c900ee 0x214457800b0c22 0x64002800710e2 0x4e0038b6b0023))))) (q (q (q (q (w 0x4600284f50021 0x3c003861100a1 0x1e00880150026 0x1a2007c60d00b9) (w 0x12402b4011853a 0xefc58a8007007a 0x9c42f401380ea 0x14a009c0150026)) (q (w 0x2d7200bc0050a32 0x268447e8747003a 0x1a5a00cc0070946 0x1cdc59786a110f2) (w 0x3bc07a855b1432 0x1c2518289003a 0xb440e981708037 0x540038289157e))) (q (q (w 0x741c08010803b 0xd1400d853102a2 0x642518289066e 0xfc48a4011800e) (w 0x1bfc125875d0e76 0x3dc572851f0dfa 0xefc00c88b70022 0x22f431084a30512)) (q (w 0x1f7400381cb0ff6 0x2cc0e587fb002e 0x131c00080ab0062 0xfcc017800b0026) (w 0x1b12005c01500ea 0x643d34011802a 0xd43de87c10f7e 0x260c27382e10142)))) (q (q (q (w 0x18c11c801109ba 0x1d400580090c2e 0x2e003800507e6 0x13438f83330119) (w 0xec0334011800e 0x1f1444b807d00fe 0x22da008c0230022 0xfc075811d0e46)) (q (w 0xe404680710ff6 0x4055807d00fe 0x3402f802f0022 0x2c01183bf00ea) (w 0x1404e8001802a 0x1d2000c0010126 0x4014800b8592 0x40058611000a))) (q (w 0x2c27180008017 0x400780028003 0x8e40274003800a 0x1ecc27380028017) (w 0x2400540018002 0x1c00280030002 0x1a 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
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
  intro h12 h16 h28 h36 h44 h52 h56 h58 h59 h64 h81 h106 h108 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743073 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3981,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1014 u28 28) u52 52),(R u36 Z1725 36),(R u121 Z2941 121)⟩,⟨⟨Z289,Z4092,Z289,Z289⟩,(R u56 Z1195 56),(R u101 Z1986 101),Z3306⟩,⟨Z544,Z1431,Z2332,Z3619⟩,⟨Z775,Z1558,Z2613,Z3880⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4018,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1060 85),(R Z1812 u100 100),(R u121 Z3132 121)⟩,⟨⟨(R Z352 u69 69),Z4136,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1232 u120 120),(R u56 Z2025 56),Z3335⟩,⟨(R u108 Z601 108),(R u85 Z1475 85),Z2383,Z3716⟩,⟨Z823,Z1587,Z2677,Z3915⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4040,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1105 85),(R u101 Z1894 101),Z3199⟩,⟨⟨(R u65 Z450 65),Z4158,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1328,(R u108 (R u106 Z2156 106) 108),Z3501⟩,⟨(R Z669 u69 69),Z1512,Z2424,Z3784⟩,⟨Z924,(R (R Z1628 u28 28) u64 64),(R u56 Z2765 56),(R Z3934 u12 12)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4063,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1156 85),(R u101 Z1936 101),Z3247⟩,⟨(R u106 Z501 106),Z1384,(R u108 Z2255 108),Z3568⟩,⟨Z723,Z1537,Z2485,Z3831⟩,⟨Z969,Z1648,(R u56 Z2815 56),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3989,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1022,(R u106 Z1756 106),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z300,Z4099,Z300,Z300⟩,(R u56 Z1200 56),(R u101 Z1996 101),(R Z3315 u120 120)⟩,⟨Z548,Z1435,Z2345,Z3652⟩,⟨Z806,Z1563,(R (R Z2619 u52 52) u59 59),Z3885⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4024,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1068 85),(R (R u36 Z1840 36) u44 44),(R u121 Z3144 121)⟩,⟨⟨Z385,Z4141,Z385,Z385⟩,(R u121 Z1268 121),(R u56 Z2031 56),Z3352⟩,⟨Z618,(R u85 Z1487 85),Z2389,Z3733⟩,⟨Z883,Z1592,(R (R Z2696 u100 100) u120 120),(R Z3919 u12 12)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4045,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1109 85),(R u101 Z1901 101),(R Z3206 u122 122)⟩,⟨⟨Z476,Z4165,Z476,Z476⟩,(R Z1339 u122 122),Z2188,Z3510⟩,⟨Z691,Z1517,Z2428,Z3792⟩,⟨Z929,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u56 Z2769 56),(R Z3939 u12 12)⟩⟩,⟨⟨⟨Z178,Z4070,Z178,Z178⟩,(R u85 Z1166 85),(R u101 Z1941 101),(R Z3259 u123 123)⟩,⟨(R u106 Z505 106),(R Z1392 u123 123),(R u108 (R Z2274 u100 100) 108),Z3575⟩,⟨Z757,Z1541,Z2560,Z3860⟩,⟨Z980,Z1654,Z2851,Z3965⟩⟩⟩,⟨⟨⟨⟨Z35,Z4001,Z35,Z35⟩,Z1036,(R u36 Z1770 36),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z331,Z4125,Z331,Z331⟩,Z1214,(R u101 Z2000 101),Z3319⟩,⟨Z555,Z1439,(R u106 Z2367 106),Z3658⟩,⟨Z811,Z1571,Z2636,Z3897⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4028,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1077 21),(R u37 Z1873 37),(R u58 Z3175 58)⟩,⟨⟨Z403,Z4146,Z403,Z403⟩,(R u121 Z1280 121),(R u121 (R u106 Z2093 106) 121),Z3424⟩,⟨(R Z644 u5 5),Z1496,Z2394,Z3756⟩,⟨Z900,Z1598,(R u37 (R u21 Z2710 21) 37),(R Z3924 u12 12)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4050,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1128,(R u37 Z1908 37),Z3211⟩,⟨Z491,(R (R Z1362 u25 25) u28 28),(R (R Z2195 u44 44) u59 59),Z3517⟩,⟨Z705,Z1524,Z2437,Z3823⟩,⟨Z936,Z1637,Z2798,Z3944⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4076,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1170 85),(R u37 Z1960 37),Z3291⟩,⟨Z530,Z1423,(R u101 Z2304 101),Z3591⟩,⟨Z764,Z1545,Z2583,Z3864⟩,⟨(R Z984 u81 81),Z1658,(R u56 Z2869 56),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4011,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1040,Z1785,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z343,Z4131,Z343,Z343⟩,Z1222,(R u56 (R u36 Z2017 36) 56),Z3327⟩,⟨Z560,Z1445,(R u106 Z2374 106),Z3666⟩,⟨Z815,Z1583,(R Z2644 u123 123),Z3905⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4033,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1083 21),(R u101 Z1889 101),Z3187⟩,⟨⟨(R u1 Z408 1),Z4152,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1319,(R u108 (R u106 Z2145 106) 108),Z3467⟩,⟨Z656,Z1504,Z2414,Z3761⟩,⟨Z920,Z1602,(R u101 (R u85 Z2745 85) 101),(R Z3930 u12 12)⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4057,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1140 21),(R u101 Z1932 101),(R (R Z3236 u59 59) u64 64)⟩,⟨Z497,(R (R Z1367 u25 25) u59 59),(R Z2222 u123 123),Z3524⟩,⟨Z718,Z1530,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3827⟩,⟨Z959,Z1642,(R u56 Z2811 56),Z3954⟩⟩,⟨⟨⟨Z285,Z4085,Z285,Z285⟩,Z1187,(R u37 Z1971 37),Z3297⟩,⟨Z539,Z1427,(R u101 Z2317 101),Z3615⟩,⟨Z771,Z1553,(R Z2591 u122 122),Z3874⟩,⟨Z995,(R u101 (R u65 Z1698 65) 101),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3983,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1015 u28 28) u52 52),(R u36 Z1728 36),(R u121 Z2942 121)⟩,⟨⟨Z292,Z4094,Z292,Z292⟩,Z1196,(R u101 Z1987 101),Z3309⟩,⟨Z545,Z1432,Z2333,Z3620⟩,⟨Z776,Z1559,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3881⟩⟩,⟨⟨⟨Z61,Z4019,Z61,Z61⟩,(R u85 Z1062 85),(R Z1813 u100 100),(R u121 Z3137 121)⟩,⟨⟨(R Z378 u16 16),Z4138,(R Z378 u16 16),(R Z378 u16 16)⟩,(R Z1233 u120 120),(R u56 (R u36 Z2028 36) 56),Z3337⟩,⟨(R u108 Z610 108),(R u85 Z1478 85),Z2385,Z3719⟩,⟨Z826,Z1588,Z2682,Z3916⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4041,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1106 85),(R u101 Z1895 101),Z3200⟩,⟨⟨Z455,Z4159,Z455,Z455⟩,(R Z1336 u122 122),(R u108 (R u106 Z2158 106) 108),Z3505⟩,⟨(R Z670 u69 69),Z1513,Z2425,Z3787⟩,⟨Z925,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u56 Z2766 56),(R Z3935 u12 12)⟩⟩,⟨⟨⟨Z172,Z4064,Z172,Z172⟩,(R u85 Z1157 85),(R u101 Z1937 101),Z3251⟩,⟨Z502,(R Z1389 u123 123),(R u108 (R u106 Z2261 106) 108),Z3569⟩,⟨Z724,Z1538,(R u121 Z2516 121),Z3832⟩,⟨Z970,Z1650,Z2832,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3990,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1028,(R u106 Z1758 106),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z308,Z4100,Z308,Z308⟩,(R u56 Z1201 56),(R u101 Z1997 101),(R Z3316 u120 120)⟩,⟨Z550,Z1436,(R Z2354 u42 42),Z3653⟩,⟨Z807,Z1565,Z2626,Z3886⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4025,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1073 85),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z3150 121)⟩,⟨⟨Z400,Z4142,Z400,Z400⟩,(R u121 Z1271 121),(R (R Z2058 u100 100) u120 120),Z3388⟩,⟨Z621,(R u85 Z1488 85),Z2390,Z3746⟩,⟨Z894,Z1595,(R (R Z2698 u100 100) u120 120),(R Z3920 u12 12)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4047,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1110 85),(R u101 (R Z1904 u69 69) 101),(R Z3207 u122 122)⟩,⟨⟨Z486,Z4166,Z486,Z486⟩,(R Z1340 u122 122),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3512⟩,⟨(R Z692 u16 16),Z1518,Z2429,Z3816⟩,⟨(R Z930 u81 81),Z1633,Z2778,Z3940⟩⟩,⟨⟨⟨Z179,Z4071,Z179,Z179⟩,(R u85 Z1167 85),Z1957,(R Z3260 u123 123)⟩,⟨Z512,(R Z1393 u123 123),Z2276,Z3577⟩,⟨Z761,Z1542,Z2571,Z3861⟩,⟨Z981,Z1655,Z2852,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4003,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1037,(R u36 Z1773 36),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z332,Z4127,Z332,Z332⟩,Z1216,Z2009,Z3321⟩,⟨Z556,Z1440,Z2369,Z3661⟩,⟨Z812,Z1572,Z2639,Z3898⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4029,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1078 21),(R u37 Z1874 37),Z3178⟩,⟨⟨Z404,Z4147,Z404,Z404⟩,(R Z1282 u81 81),(R u121 (R u106 Z2096 106) 121),Z3447⟩,⟨Z645,Z1500,Z2399,Z3758⟩,⟨Z903,Z1599,(R u37 (R u21 Z2716 21) 37),(R Z3925 u12 12)⟩⟩,⟨⟨⟨Z139,Z4052,Z139,Z139⟩,Z1129,(R u37 Z1910 37),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u106 Z492 106),(R (R (R Z1363 u25 25) u28 28) u59 59),(R u108 Z2201 108),Z3519⟩,⟨Z707,Z1525,(R (R Z2456 u44 44) u64 64),Z3824⟩,⟨Z941,Z1638,(R Z2802 u120 120),Z3948⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4077,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1171 85),(R u37 Z1961 37),Z3293⟩,⟨Z531,Z1424,(R u101 Z2307 101),Z3602⟩,⟨Z765,Z1546,Z2586,Z3866⟩,⟨(R Z985 u81 81),(R u37 (R u1 Z1666 1) 37),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4013,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1041,Z1808,(R u108 Z3095 108)⟩,⟨⟨Z344,Z4132,Z344,Z344⟩,Z1225,(R u56 Z2019 56),Z3328⟩,⟨Z564,Z1447,Z2375,Z3668⟩,⟨Z817,Z1584,(R Z2645 u123 123),Z3908⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4034,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1085 21),(R u101 Z1890 101),Z3188⟩,⟨⟨(R u65 Z434 65),Z4153,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1320,(R u108 (R u106 Z2147 106) 108),Z3488⟩,⟨Z657,Z1506,Z2417,Z3762⟩,⟨Z921,Z1603,(R u101 (R u85 Z2746 85) 101),(R Z3931 u12 12)⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4058,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1141 21),(R u101 Z1933 101),Z3240⟩,⟨(R u106 Z498 106),Z1372,(R u108 (R u106 Z2250 106) 108),Z3525⟩,⟨Z719,Z1532,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3828⟩,⟨Z962,Z1643,(R u56 Z2812 56),Z3956⟩⟩,⟨⟨⟨Z286,Z4086,Z286,Z286⟩,(R u56 Z1189 56),(R u37 Z1972 37),Z3300⟩,⟨Z541,Z1428,(R u101 Z2322 101),Z3616⟩,⟨Z772,Z1554,(R Z2592 u122 122),Z3875⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 (R u65 Z1703 65) 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3985,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1016,(R Z1737 u42 42),(R u121 Z2943 121)⟩,⟨⟨(R Z296 u69 69),Z4097,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u56 Z1197 56),(R u101 Z1988 101),(R Z3311 u120 120)⟩,⟨Z546,Z1433,Z2343,Z3632⟩,⟨Z804,Z1560,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3883⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4020,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1064 85),(R Z1815 u100 100),(R u121 Z3138 121)⟩,⟨⟨(R Z379 u16 16),Z4139,(R Z379 u16 16),(R Z379 u16 16)⟩,(R Z1234 u120 120),(R u36 Z2029 36),Z3339⟩,⟨(R u108 Z611 108),(R u85 Z1481 85),Z2387,Z3721⟩,⟨(R u21 (R u1 Z836 1) 21),Z1589,Z2688,Z3917⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4042,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1107 85),(R u101 Z1896 101),Z3204⟩,⟨⟨Z459,Z4160,Z459,Z459⟩,(R Z1337 u122 122),(R (R u106 Z2168 106) u122 122),Z3506⟩,⟨Z671,Z1514,Z2426,Z3789⟩,⟨Z926,(R (R Z1630 u16 16) u64 64),(R u56 Z2767 56),(R Z3937 u12 12)⟩⟩,⟨⟨⟨Z173,Z4066,Z173,Z173⟩,(R u85 Z1158 85),(R u101 Z1938 101),Z3252⟩,⟨(R u106 Z503 106),(R Z1390 u123 123),(R u108 (R u106 Z2262 106) 108),Z3570⟩,⟨(R Z747 u16 16),Z1539,(R Z2537 u81 81),Z3854⟩,⟨Z971,Z1651,Z2849,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3997,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1031,(R Z1761 u100 100),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z309,Z4102,Z309,Z309⟩,(R u56 Z1202 56),(R u101 Z1998 101),Z3317⟩,⟨Z551,Z1437,(R u106 Z2361 106),Z3654⟩,⟨Z808,Z1566,Z2627,(R Z3895 u12 12)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4026,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3155⟩,⟨⟨Z401,Z4143,Z401,Z401⟩,(R u121 Z1274 121),(R (R Z2062 u100 100) u120 120),Z3395⟩,⟨Z622,(R u85 Z1490 85),Z2391,Z3752⟩,⟨Z897,Z1596,(R (R Z2699 u100 100) u120 120),(R Z3922 u12 12)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4048,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1111 85),Z1905,(R Z3209 u122 122)⟩,⟨⟨Z488,Z4167,Z488,Z488⟩,Z1341,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3514⟩,⟨(R Z693 u16 16),Z1519,Z2430,Z3817⟩,⟨(R Z932 u81 81),Z1634,Z2796,Z3941⟩⟩,⟨⟨⟨Z181,Z4072,Z181,Z181⟩,(R u85 Z1168 85),Z1958,(R Z3262 u123 123)⟩,⟨Z525,Z1421,(R u37 Z2278 37),Z3578⟩,⟨Z762,Z1543,Z2579,Z3862⟩,⟨Z982,Z1656,(R Z2855 u120 120),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4005,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1038,(R u36 Z1774 36),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z334,Z4128,Z334,Z334⟩,Z1219,Z2011,Z3322⟩,⟨Z557,Z1441,(R u106 Z2372 106),Z3663⟩,⟨Z813,Z1580,(R Z2641 u123 123),Z3900⟩⟩,⟨⟨⟨Z87,Z4031,Z87,Z87⟩,(R u21 Z1080 21),(R u37 Z1876 37),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z405,Z4149,Z405,Z405⟩,Z1288,(R u121 (R u106 Z2100 106) 121),Z3452⟩,⟨Z647,Z1501,Z2401,Z3759⟩,⟨Z906,Z1600,(R u101 (R u85 Z2736 85) 101),(R Z3926 u12 12)⟩⟩,⟨⟨⟨Z141,Z4055,Z141,Z141⟩,(R u21 Z1131 21),(R u37 Z1911 37),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u106 Z495 106),(R (R (R Z1364 u25 25) u28 28) u59 59),(R u108 Z2205 108),Z3521⟩,⟨Z711,Z1527,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3825⟩,⟨Z944,Z1639,(R Z2803 u120 120),Z3951⟩⟩,⟨⟨⟨Z258,Z4078,Z258,Z258⟩,Z1180,(R u37 Z1969 37),Z3294⟩,⟨Z532,Z1425,(R u101 Z2310 101),Z3613⟩,⟨Z766,Z1547,(R Z2588 u122 122),Z3868⟩,⟨(R Z988 u81 81),(R u37 (R u1 Z1672 1) 37),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4015,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1044 21),Z1810,(R u108 Z3097 108)⟩,⟨⟨Z346,Z4133,Z346,Z346⟩,(R Z1230 u120 120),(R u36 Z2022 36),Z3330⟩,⟨(R u108 Z598 108),(R u21 Z1449 21),Z2379,Z3670⟩,⟨Z820,Z1585,(R Z2646 u123 123),Z3910⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4035,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1103 85),(R u101 Z1891 101),Z3192⟩,⟨⟨(R u65 Z441 65),Z4156,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1325,(R u106 Z2152 106),Z3491⟩,⟨(R Z666 u69 69),Z1507,Z2418,Z3763⟩,⟨Z922,Z1604,Z2753,(R Z3932 u12 12)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4060,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1142 21),(R u101 Z1934 101),Z3241⟩,⟨Z499,Z1373,(R u108 (R u106 Z2252 106) 108),Z3563⟩,⟨Z720,Z1533,(R u108 Z2478 108),Z3829⟩,⟨Z967,Z1646,(R u56 Z2813 56),Z3958⟩⟩,⟨⟨⟨Z287,Z4087,Z287,Z287⟩,(R u56 Z1191 56),Z1983,Z3302⟩,⟨Z542,Z1429,Z2325,Z3617⟩,⟨Z773,Z1556,(R Z2593 u122 122),Z3877⟩,⟨(R Z1012 u52 52),(R u101 (R u65 Z1704 65) 101),(R u121 Z2939 121),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3987,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1018,(R u106 Z1755 106),(R u121 Z2944 121)⟩,⟨⟨(R Z298 u69 69),Z4098,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1199,(R u101 Z1995 101),(R Z3314 u120 120)⟩,⟨Z547,Z1434,Z2344,Z3635⟩,⟨Z805,Z1562,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3884⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4021,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1066 85),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z3143 121)⟩,⟨⟨Z382,Z4140,Z382,Z382⟩,(R u121 Z1265 121),(R u56 (R u36 Z2030 36) 56),Z3341⟩,⟨Z612,(R u85 Z1482 85),Z2388,Z3722⟩,⟨(R u21 (R u1 Z842 1) 21),Z1591,(R (R Z2694 u100 100) u120 120),(R Z3918 u12 12)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4043,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1108 85),(R u101 Z1898 101),(R Z3205 u122 122)⟩,⟨⟨Z465,Z4161,Z465,Z465⟩,(R Z1338 u122 122),Z2170,Z3508⟩,⟨Z689,Z1516,Z2427,Z3791⟩,⟨Z927,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u56 Z2768 56),(R Z3938 u12 12)⟩⟩,⟨⟨⟨Z175,Z4069,Z175,Z175⟩,(R u85 Z1159 85),(R u101 Z1939 101),(R Z3258 u123 123)⟩,⟨(R u106 Z504 106),(R Z1391 u123 123),(R u108 (R u106 Z2265 106) 108),Z3572⟩,⟨(R Z749 u16 16),Z1540,Z2541,Z3858⟩,⟨Z972,Z1653,Z2850,Z3964⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3999,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1033,Z1765,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R Z326 u5 5),Z4124,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1213,(R u101 Z1999 101),Z3318⟩,⟨Z554,Z1438,(R u106 Z2362 106),Z3656⟩,⟨Z809,Z1569,Z2630,Z3896⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4027,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3158⟩,⟨⟨Z402,Z4145,Z402,Z402⟩,(R u121 Z1277 121),(R (R Z2063 u100 100) u120 120),Z3399⟩,⟨Z625,(R u85 Z1493 85),Z2392,Z3755⟩,⟨Z898,Z1597,Z2700,(R Z3923 u12 12)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4049,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1112 85),(R u37 Z1907 37),(R Z3210 u122 122)⟩,⟨(R u106 Z489 106),Z1358,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3515⟩,⟨(R Z697 u16 16),Z1520,Z2435,Z3820⟩,⟨(R Z934 u81 81),Z1636,Z2797,Z3943⟩⟩,⟨⟨⟨Z184,Z4074,Z184,Z184⟩,(R u85 Z1169 85),(R u37 Z1959 37),(R Z3263 u123 123)⟩,⟨Z528,Z1422,(R (R Z2299 u41 41) u61 61),Z3579⟩,⟨Z763,Z1544,Z2580,Z3863⟩,⟨(R Z983 u81 81),Z1657,(R Z2856 u120 120),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4006,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1039,Z1782,Z3052⟩,⟨⟨Z335,Z4130,Z335,Z335⟩,Z1220,(R u36 Z2016 36),Z3325⟩,⟨Z558,Z1442,(R u106 Z2373 106),Z3665⟩,⟨Z814,Z1582,(R Z2642 u123 123),Z3901⟩⟩,⟨⟨⟨Z88,Z4032,Z88,Z88⟩,(R u21 Z1081 21),(R u37 (R Z1888 u5 5) 37),Z3186⟩,⟨⟨Z406,Z4151,Z406,Z406⟩,(R (R Z1309 u25 25) u28 28),(R u121 Z2109 121),Z3458⟩,⟨Z648,Z1503,Z2408,Z3760⟩,⟨Z908,Z1601,(R u101 (R u85 Z2742 85) 101),(R Z3927 u12 12)⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4056,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1133 21),(R u37 Z1913 37),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z496,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2214,Z3522⟩,⟨Z713,Z1529,(R (R Z2459 u16 16) u64 64),Z3826⟩,⟨Z945,Z1641,Z2806,Z3953⟩⟩,⟨⟨⟨Z284,Z4084,Z284,Z284⟩,Z1182,(R u37 Z1970 37),Z3296⟩,⟨(R Z533 u12 12),Z1426,(R u101 Z2311 101),Z3614⟩,⟨Z768,Z1550,(R Z2589 u122 122),Z3873⟩,⟨Z989,(R u101 (R u65 Z1692 65) 101),(R (R u56 Z2883 56) u64 64),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4017,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1811,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z349 u69 69),Z4134,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1231 u120 120),(R u56 (R u36 Z2023 36) 56),Z3333⟩,⟨(R u108 Z600 108),(R (R Z1470 u25 25) u61 61),Z2382,Z3680⟩,⟨Z822,Z1586,Z2675,Z3913⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4037,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1104 85),(R u101 Z1892 101),Z3193⟩,⟨⟨(R u65 Z443 65),Z4157,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1326,(R u108 (R u106 Z2154 106) 108),Z3500⟩,⟨(R Z668 u69 69),Z1511,Z2421,Z3764⟩,⟨Z923,Z1606,(R u56 Z2764 56),(R Z3933 u12 12)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4062,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1144 21),(R u101 Z1935 101),Z3246⟩,⟨(R u106 Z500 106),Z1375,(R u108 (R u106 Z2253 106) 108),Z3564⟩,⟨Z721,Z1536,(R u108 Z2480 108),Z3830⟩,⟨Z968,Z1647,(R u56 Z2814 56),Z3959⟩⟩,⟨⟨⟨Z288,Z4088,Z288,Z288⟩,Z1193,(R u101 Z1985 101),Z3303⟩,⟨Z543,Z1430,Z2329,Z3618⟩,⟨Z774,Z1557,Z2594,Z3878⟩,⟨(R (R Z1013 u28 28) u52 52),Z1712,(R u121 Z2940 121),Z3980⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
