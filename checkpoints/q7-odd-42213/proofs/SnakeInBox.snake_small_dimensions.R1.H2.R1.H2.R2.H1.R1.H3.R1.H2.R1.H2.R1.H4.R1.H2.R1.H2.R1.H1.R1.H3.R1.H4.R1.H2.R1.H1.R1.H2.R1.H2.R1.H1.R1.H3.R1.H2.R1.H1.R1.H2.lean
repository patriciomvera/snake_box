import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2668260 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12819226783) (lf 1153060609606910172) (lf 9518817198302440767492)) (node (lf 46732801155093) (lf 16040714383) (lf 3375473) (lf 46732801155093)) (node (lf 303139) (lf 68725718556701) (lf 10604077086) (lf 303139)) (node (lf 16174686383) (lf 16175145129) (lf 14227955796) (lf 16174686383))) (node (node (lf 13221666949) (lf 55530505183301) (lf 3252619) (lf 13221666949)) (node (lf 117110136348821) (lf 14295916691) (lf 3408255) (lf 117110136348821)) (node (lf 11745435815) (lf 123710025195735) (lf 98967321215016) (lf 11745435815)) (node (lf 4094074901) (lf 68726792429613) (lf 16644833376) (lf 4094074901))) (node (node (lf 84122371432583) (lf 12101532526851584983048) (lf 3473717) (lf 84122371432583)) (node (lf 118757524668552) (lf 122610110881991) (lf 10201137176) (lf 118757524668552)) (node (lf 1044931881915941000) (lf 1153045214430691536) (lf 116560312827956) (lf 1044931881915941000)) (node (lf 12685107355) (lf 1080995317913600174) (lf 12685107355) (lf 12685107355))) (node (node (lf 112711552966797) (lf 14027432133) (lf 3342667) (lf 112711552966797)) (node (lf 990895282651873420) (lf 14832853147) (lf 116558702215196) (lf 990895282651873420)) (node (lf 15906218125) (lf 15637995687) (lf 1925315) (lf 15906218125)) (node (lf 12685058205) (lf 137454121795762) (lf 12685058205) (lf 12685058205)))) (node (node (node (lf 1204359) (lf 12752224432) (lf 1153060608667254972) (lf 1204359)) (node (lf 117108257235091) (lf 62128917192783) (lf 3252619) (lf 117108257235091)) (node (lf 95119098552453) (lf 123709890928845) (lf 138549069316126) (lf 95119098552453)) (node (lf 11879686289) (lf 136904835899561) (lf 138552693194836) (lf 11879686289))) (node (node (lf 9597689991) (lf 55531042021381) (lf 3244303) (lf 9597689991)) (node (lf 7822230218758660702340) (lf 8043744303020015894674) (lf 9664266256) (lf 7822230218758660702340)) (node (lf 11342766215) (lf 122609976598687) (lf 116559507521576) (lf 11342766215)) (node (lf 103366241173652) (lf 139104396091565) (lf 131956697071716) (lf 103366241173652))) (node (node (lf 92918464454789) (lf 1695949) (lf 3326265) (lf 92918464454789)) (node (lf 50029859676187) (lf 122060220809414) (lf 125354526933016) (lf 50029859676187)) (node (lf 1925293) (lf 59930162274341) (lf 12080472116) (lf 1925293)) (node (lf 1548349) (lf 13577312604388730732592) (lf 1548349) (lf 1548349))) (node (node (lf 113810124972175) (lf 15906480325) (lf 3490133) (lf 113810124972175)) (node (lf 86441664369572614550798350) (lf 1810525) (lf 10469859356) (lf 86441664369572614550798350)) (node (lf 11879702695) (lf 130857454813350) (lf 14227767368) (lf 11879702695)) (node (lf 16980091037) (lf 16712007896) (lf 16980091037) (lf 16980091037)))) (node (node (node (lf 1089541) (lf 17181409456) (lf 17249050873) (lf 1089541)) (node (lf 86321931657349) (lf 62127843385361) (lf 3391869) (lf 86321931657349)) (node (lf 125905424130181) (lf 139103053717661) (lf 14227767331) (lf 125905424130181)) (node (lf 16174686353) (lf 909419) (lf 1925334) (lf 16174686353))) (node (node (lf 13355835527) (lf 954875284410613892) (lf 3522847) (lf 13355835527)) (node (lf 1253401) (lf 186922681532436) (lf 16644177936) (lf 1253401)) (node (lf 3288670245) (lf 1585320401457348688) (lf 11275165736) (lf 3288670245)) (node (lf 12752142502) (lf 1957999) (lf 2031723) (lf 12752142502))) (node (node (lf 24740957921293) (lf 1695939) (lf 3547567) (lf 24740957921293)) (node (lf 120407060603027) (lf 136904298930391) (lf 16644243480) (lf 120407060603027)) (node (lf 1417261) (lf 13134568226422339960868) (lf 138550545711156) (lf 1417261)) (node (lf 11658617006051033448476) (lf 9445818464107210014896) (lf 11658617006051033448476) (lf 11658617006051033448476))) (node (node (lf 936845489248256140) (lf 14966989007) (lf 3440993) (lf 936845489248256140)) (node (lf 18144022470681) (lf 68725718605909) (lf 138548935098396) (lf 18144022470681)) (node (lf 11745419407) (lf 62129454227529) (lf 876616) (lf 11745419407)) (node (lf 139100905906333) (lf 1135045110511911098) (lf 139100905906333) (lf 139100905906333)))) (node (node (node (lf 13221568645) (lf 1728707) (lf 17249018081) (lf 13221568645)) (node (lf 117108257235077) (lf 132506252353741) (lf 3506557) (lf 117108257235077)) (node (lf 125906229436549) (lf 1826911) (lf 1925155) (lf 125906229436549)) (node (lf 1532083) (lf 2056427) (lf 125359358771296) (lf 1532083))) (node (node (lf 22541666230281) (lf 14430101703) (lf 3162411) (lf 22541666230281)) (node (lf 10330320810210796666888) (lf 972894631594852500) (lf 10200834072) (lf 10330320810210796666888)) (node (lf 792726454291169416) (lf 1585320401323032608) (lf 138549740404776) (lf 792726454291169416)) (node (lf 3557105689) (lf 16175194319) (lf 16644964464) (lf 3557105689))) (node (node (lf 112710479126669) (lf 1925339) (lf 3490121) (lf 112710479126669)) (node (lf 85837127663781805736230924) (lf 136903762026649) (lf 92369446043676) (lf 85837127663781805736230924)) (node (lf 12684992677) (lf 1062977070778040484) (lf 15033983072) (lf 12684992677)) (node (lf 103916399665309) (lf 2056419) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 945853788618653843) (lf 16040714439) (lf 3391845) (lf 945853788618653843)) (node (lf 53328528793617) (lf 68725987057741) (lf 10603790366) (lf 53328528793617)) (node (lf 62125695639569) (lf 16175145189) (lf 16912449608) (lf 62125695639569)) (node (lf 1564859) (lf 208915598639164) (lf 1564859) (lf 1564859))))) (node (node (node (node (lf 1106053) (lf 12819226783) (lf 1153060609606910140) (lf 1106053)) (node (lf 46732801187861) (lf 8781650092566125265038) (lf 3408241) (lf 46732801187861)) (node (lf 1351717) (lf 123709890978005) (lf 15771877406) (lf 1351717)) (node (lf 132503030849681) (lf 16712016041) (lf 15772319828) (lf 132503030849681))) (node (node (lf 13221798021) (lf 55531042054213) (lf 3416479) (lf 13221798021)) (node (lf 117110136283269) (lf 14698602707) (lf 83572547584016) (lf 117110136283269)) (node (lf 11745435815) (lf 123710025162959) (lf 11274838056) (lf 11745435815)) (node (lf 33538661720085) (lf 139104396091621) (lf 138553498501216) (lf 33538661720085))) (node (node (lf 92918464454791) (lf 12101532530700077023240) (lf 3522869) (lf 92918464454791)) (node (lf 14496768136) (lf 122060287959250) (lf 116558433779736) (lf 14496768136)) (node (lf 10994736881380318609442) (lf 1876195) (lf 14362771508) (lf 10994736881380318609442)) (node (lf 16845889723) (lf 1974385) (lf 16845889723) (lf 16845889723))) (node (node (lf 9961593105863934074886) (lf 14832771277) (lf 3391829) (lf 9961593105863934074886)) (node (lf 990895282651824268) (lf 16846151899) (lf 14362574876) (lf 990895282651824268)) (node (lf 8707709976289488437388) (lf 15235342503) (lf 2031683) (lf 8707709976289488437388)) (node (lf 16980091061) (lf 141303956185305) (lf 16980091061) (lf 16980091061)))) (node (node (node (lf 1597575) (lf 140750240579760) (lf 210014103650366) (lf 1597575)) (node (lf 99516339626131) (lf 62128917192781) (lf 3449251) (lf 99516339626131)) (node (lf 125905692598437) (lf 123709890863261) (lf 11274616867) (lf 125905692598437)) (node (lf 16174686381) (lf 136905372803241) (lf 15034138720) (lf 16174686381))) (node (node (lf 11208302727) (lf 125908377247941) (lf 3408153) (lf 11208302727)) (node (lf 7822230220957683957892) (lf 1744981) (lf 116557896908816) (lf 7822230220957683957892)) (node (lf 1433767) (lf 1008928926708973774) (lf 14362673192) (lf 1433767)) (node (lf 99517749035156) (lf 139104127590573) (lf 16644866148) (lf 99517749035156))) (node (node (lf 92919001325701) (lf 1679555) (lf 3178813) (lf 92919001325701)) (node (lf 87421711769747) (lf 123709622509781) (lf 10201423896) (lf 87421711769747)) (node (lf 1925295) (lf 1603340847951945796) (lf 15772057652) (lf 1925295)) (node (lf 68723570860085) (lf 132507192074417) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 927837190414786694) (lf 15906480269) (lf 3318163) (lf 927837190414786694)) (node (lf 104464276209806) (lf 53332555817045) (lf 15771861020) (lf 104464276209806)) (node (lf 12819243183) (lf 127558517047462) (lf 1753160) (lf 12819243183)) (node (lf 103915996946589) (lf 140754200363224) (lf 103915996946589) (lf 103915996946589)))) (node (node (node (lf 9463472261) (lf 581699) (lf 17249050865) (lf 9463472261)) (node (lf 99516339658901) (lf 62128917192721) (lf 3416479) (lf 99516339658901)) (node (lf 99517413499013) (lf 139103053652125) (lf 1753123) (lf 99517413499013)) (node (lf 1482931) (lf 1941739) (lf 16107880560) (lf 1482931))) (node (node (lf 13356032135) (lf 1026932878448541828) (lf 3457321) (lf 13356032135)) (node (lf 1677910037) (lf 1531274456545656852) (lf 138548129792016) (lf 1677910037)) (node (lf 3288670217) (lf 12986944728738600452128) (lf 15771959336) (lf 3288670217)) (node (lf 1556658) (lf 7584211023) (lf 2031851) (lf 1556658))) (node (node (lf 42333143965709) (lf 1794255) (lf 3227975) (lf 42333143965709)) (node (lf 981886983952621714) (lf 123709622509721) (lf 138548666662936) (lf 981886983952621714)) (node (lf 3288703013) (lf 130307497681093) (lf 14227767363) (lf 3288703013)) (node (lf 12685107381) (lf 8892402629997261095088) (lf 12685107381) (lf 12685107381))) (node (node (lf 936845489248239752) (lf 16040730831) (lf 3490145) (lf 936845489248239752)) (node (lf 18144022470673) (lf 53332555767885) (lf 10603487262) (lf 18144022470673)) (node (lf 16040452263) (lf 62129454227497) (lf 1925192) (lf 16040452263)) (node (lf 1564735) (lf 2072701) (lf 1564735) (lf 1564735)))) (node (node (node (lf 11074117765) (lf 1859779) (lf 17248952545) (lf 11074117765)) (node (lf 117110136316053) (lf 123709085556881) (lf 3539325) (lf 117110136316053)) (node (lf 810742502202318980) (lf 6510338139) (lf 16107044899) (lf 810742502202318980)) (node (lf 1466515) (lf 1941613) (lf 15033262176) (lf 1466515))) (node (node (lf 40133852274697) (lf 14430036103) (lf 3309867) (lf 40133852274697)) (node (lf 119307280490633) (lf 990909030104334484) (lf 92369177608216) (lf 119307280490633)) (node (lf 1044931881915957412) (lf 141302345441489) (lf 12080144436) (lf 1044931881915957412)) (node (lf 20938391592) (lf 16175194287) (lf 138554572243056) (lf 20938391592))) (node (node (lf 112711552868493) (lf 1053962173398220994) (lf 3195211) (lf 112711552868493)) (node (lf 846763051944411276) (lf 136904298930329) (lf 98966515908636) (lf 846763051944411276)) (node (lf 11611185293) (lf 1044961022799544484) (lf 15301640259) (lf 11611185293)) (node (lf 139100906021045) (lf 2056371) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 1220629) (lf 13893165199) (lf 3424613) (lf 1220629)) (node (lf 53328528777241) (lf 53332555702301) (lf 116558836432926) (lf 53328528777241)) (node (lf 11215841098488869093392) (lf 16712016101) (lf 14363033684) (lf 11215841098488869093392)) (node (lf 12819325087) (lf 1711436585126035516) (lf 12819325087) (lf 12819325087))))) (node (node (node (node (lf 1204357) (lf 17248542909) (lf 1153060609606779068) (lf 1204357)) (node (lf 86321931657363) (lf 1712209) (lf 3457393) (lf 86321931657363)) (node (lf 55528894308389) (lf 139103053766869) (lf 131951999451166) (lf 55528894308389)) (node (lf 11879686313) (lf 136905372803301) (lf 131955623329876) (lf 11879686313))) (node (node (lf 4764803079) (lf 46734143692805) (lf 3449251) (lf 4764803079)) (node (lf 6641530511650192507012) (lf 14430134419) (lf 92368640737296) (lf 6641530511650192507012)) (node (lf 11342766215) (lf 123710025162911) (lf 13087604776) (lf 11342766215)) (node (lf 1387141674136010772) (lf 132507057823949) (lf 15301697636) (lf 1387141674136010772))) (node (node (lf 92919001325703) (lf 12101532530700077006856) (lf 3211577) (lf 92919001325703)) (node (lf 118757524668552) (lf 118761685926086) (lf 14362542104) (lf 118757524668552)) (node (lf 1433773) (lf 1876069) (lf 123157382692916) (lf 1433773)) (node (lf 12550824091) (lf 13577312605488510992464) (lf 12550824091) (lf 12550824091))) (node (node (lf 113809185431687) (lf 15906513101) (lf 3424597) (lf 113809185431687)) (node (lf 1302559) (lf 14967070875) (lf 123155772080156) (lf 1302559)) (node (lf 7449485359) (lf 16040648871) (lf 2031811) (lf 7449485359)) (node (lf 12684992669) (lf 17181909224) (lf 12684992669) (lf 12684992669)))) (node (node (node (lf 1597587) (lf 17181425852) (lf 141304224751857) (lf 1597587)) (node (lf 117108525670547) (lf 62128917192777) (lf 3187075) (lf 117108525670547)) (node (lf 99517145063557) (lf 139103053717709) (lf 12080021539) (lf 99517145063557)) (node (lf 11879653521) (lf 1117024664621449384) (lf 15302574180) (lf 11879653521))) (node (node (lf 13355786375) (lf 117111747289221) (lf 3522841) (lf 13355786375)) (node (lf 17044108140563) (lf 186923151433796) (lf 14362476560) (lf 17044108140563)) (node (lf 1368199) (lf 1008928926708908190) (lf 123156577386536) (lf 1368199)) (node (lf 103366241058964) (lf 8855504637150434525356) (lf 138553766936676) (lf 103366241058964))) (node (node (lf 756683911430455428) (lf 1794253) (lf 3326269) (lf 756683911430455428)) (node (lf 102815008792731) (lf 136903762043093) (lf 15771828248) (lf 102815008792731)) (node (lf 1925307) (lf 1603340847951945764) (lf 131953475846196) (lf 1925307)) (node (lf 68723570810925) (lf 141303419347121) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 927837191354310790) (lf 5436465223) (lf 3375457) (lf 927837191354310790)) (node (lf 122058542669978) (lf 68725987057755) (lf 131951865233436) (lf 122058542669978)) (node (lf 16040468655) (lf 130857051930790) (lf 15033172040) (lf 16040468655)) (node (lf 139100905971885) (lf 16980599003) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 10000343173) (lf 1614019) (lf 17249050849) (lf 10000343173)) (node (lf 117108525703317) (lf 132506252353743) (lf 3441021) (lf 117108525703317)) (node (lf 125906229502117) (lf 9298167940976811344076) (lf 15033172003) (lf 125906229502117)) (node (lf 12550840499) (lf 1958123) (lf 2031830) (lf 12550840499))) (node (node (lf 891803995215036551) (lf 1630279) (lf 3506473) (lf 891803995215036551)) (node (lf 2214797333) (lf 990910679573217476) (lf 85772107743256) (lf 2214797333)) (node (lf 7046832169) (lf 1585320401457348640) (lf 131952670539816) (lf 7046832169)) (node (lf 1458342) (lf 7584210991) (lf 16912449643) (lf 1458342))) (node (node (lf 86321394720901) (lf 1925327) (lf 3408201) (lf 86321394720901)) (node (lf 1286173) (lf 136903762043033) (lf 86871887822876) (lf 1286173)) (node (lf 11879686309) (lf 130307497435301) (lf 14228676692) (lf 11879686309)) (node (lf 12685107357) (lf 9445818464107209818288) (lf 12685107357) (lf 12685107357))) (node (node (lf 12013707411) (lf 14027448463) (lf 3514795) (lf 12013707411)) (node (lf 53328528793629) (lf 68725987057749) (lf 92369580261406) (lf 53328528793629)) (node (lf 16040583343) (lf 57731139051561) (lf 16107044936) (lf 16040583343)) (node (lf 4228341791) (lf 208915598770268) (lf 4228341791) (lf 4228341791)))) (node (node (node (lf 13221601413) (lf 1613893) (lf 1157563659344281824) (lf 13221601413)) (node (lf 99516339626117) (lf 132505178579089) (lf 3359103) (lf 99516339626117)) (node (lf 1026915284316102788) (lf 6510338127) (lf 2031651) (lf 1026915284316102788)) (node (lf 1482805) (lf 68727060930661) (lf 15772418144) (lf 1482805))) (node (node (lf 40134926016521) (lf 963883583311200390) (lf 3211569) (lf 40134926016521)) (node (lf 10268868744) (lf 990910679573102740) (lf 98966247473176) (lf 10268868744)) (node (lf 8560081976655523119240) (lf 1153045214564942040) (lf 13087703092) (lf 8560081976655523119240)) (node (lf 171527303921688) (lf 132507191861423) (lf 16913465468) (lf 171527303921688))) (node (node (lf 95118293049477) (lf 1679437) (lf 3244363) (lf 95118293049477)) (node (lf 990878240020267148) (lf 1008925627905638552) (lf 13087506460) (lf 990878240020267148)) (node (lf 15906218149) (lf 1062975421309026468) (lf 15302418532) (lf 15906218149)) (node (lf 139100906021021) (lf 1859763) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 29139004497941) (lf 16040845519) (lf 3457381) (lf 29139004497941)) (node (lf 53328528777233) (lf 68725987057693) (lf 14362591262) (lf 53328528777233)) (node (lf 11879702697) (lf 15638241449) (lf 123159530176596) (lf 11879702697)) (node (lf 1564847) (lf 1711436585126035516) (lf 1564847) (lf 1564847))))) (node (node (node (node (lf 1597573) (lf 17248526513) (lf 1139548160517701820) (lf 1597573)) (node (lf 99516071190675) (lf 62127843434569) (lf 3482023) (lf 99516071190675)) (node (lf 99517413531813) (lf 121510733455517) (lf 16644292638) (lf 99517413531813)) (node (lf 132503030833321) (lf 132506789388457) (lf 16644735060) (lf 132503030833321))) (node (node (lf 1543626759) (lf 55530236715013) (lf 3547567) (lf 1543626759)) (node (lf 7822122132367603810436) (lf 14698569875) (lf 98965710602256) (lf 7822122132367603810436)) (node (lf 1384615) (lf 122610245099679) (lf 11274879016) (lf 1384615)) (node (lf 103366241173668) (lf 132507057823917) (lf 15772450916) (lf 103366241173668))) (node (node (lf 84122371432581) (lf 12175328519692063703106) (lf 3309881) (lf 84122371432581)) (node (lf 32437673631771) (lf 122060287959238) (lf 123155503644696) (lf 32437673631771)) (node (lf 1532077) (lf 59930430971973) (lf 125356405981236) (lf 1532077)) (node (lf 16845856923) (lf 13577312605488242360368) (lf 16845856923) (lf 16845856923))) (node (node (lf 96217938927759) (lf 14832738501) (lf 3473749) (lf 96217938927759)) (node (lf 86441664369572614550798358) (lf 16846119067) (lf 125354795368476) (lf 86441664369572614550798358)) (node (lf 7449468967) (lf 130857454813382) (lf 16913031292) (lf 7449468967)) (node (lf 16980091053) (lf 17181909208) (lf 16980091053) (lf 16980091053)))) (node (node (node (lf 106662426886276) (lf 17181425840) (lf 141304224751841) (lf 106662426886276)) (node (lf 117110136283283) (lf 53331750363153) (lf 3219847) (lf 117110136283283)) (node (lf 125906229469349) (lf 121510330736797) (lf 589859) (lf 125906229469349)) (node (lf 16174686377) (lf 893035) (lf 1753195) (lf 16174686377))) (node (node (lf 11208351879) (lf 125908377182341) (lf 3522845) (lf 11208351879)) (node (lf 17044108140551) (lf 186923151433748) (lf 15771762704) (lf 17044108140551)) (node (lf 1384489) (lf 1843297) (lf 125355600674856) (lf 1384489)) (node (lf 12819259559) (lf 9298240007368015970476) (lf 16108052592) (lf 12819259559))) (node (node (lf 1155085) (lf 1925325) (lf 3350935) (lf 1155085)) (node (lf 120407194837147) (lf 119311441764505) (lf 131951596797976) (lf 120407194837147)) (node (lf 128655344124076) (lf 1603338648727093284) (lf 16644472884) (lf 128655344124076)) (node (lf 68723570810909) (lf 141303419314385) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 792713258540826760) (lf 7449731143) (lf 3408225) (lf 792713258540826760)) (node (lf 122058542669966) (lf 53332555816989) (lf 16644276252) (lf 122058542669966)) (node (lf 12819226791) (lf 1908841) (lf 15301640264) (lf 12819226791)) (node (lf 139100905971869) (lf 16980598971) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 11074084997) (lf 1630403) (lf 17249018097) (lf 11074084997)) (node (lf 99516071190661) (lf 132505178595473) (lf 3473789) (lf 99516071190661)) (node (lf 125905692565637) (lf 8265136760400524181660) (lf 15301640227) (lf 125905692565637)) (node (lf 12148170899) (lf 1925347) (lf 16913186940) (lf 12148170899))) (node (node (lf 1122313) (lf 1468216364241534982) (lf 3522857) (lf 1122313)) (node (lf 1677893641) (lf 990910679573217428) (lf 86871619387416) (lf 1677893641)) (node (lf 89464347790445215167578120) (lf 1585320401457250336) (lf 16644374568) (lf 89464347790445215167578120)) (node (lf 1556646) (lf 7449731119) (lf 16913358972) (lf 1556646))) (node (node (lf 95118293082253) (lf 1794243) (lf 3424585) (lf 95118293082253)) (node (lf 85837127663781805736280084) (lf 123709622493337) (lf 10469269532) (lf 85837127663781805736280084)) (node (lf 15906250925) (lf 1062977070778040516) (lf 1753283) (lf 15906250925)) (node (lf 16980091067) (lf 9445818463007429755056) (lf 16980091067) (lf 16980091067))) (node (node (lf 14161191059) (lf 14966972615) (lf 3539297) (lf 14161191059)) (node (lf 53328528793625) (lf 53332555767837) (lf 98966650126366) (lf 53328528793625)) (node (lf 1450033) (lf 62129453998121) (lf 2031688) (lf 1450033)) (node (lf 4228243487) (lf 208915598770236) (lf 4228243487) (lf 4228243487)))) (node (node (node (lf 11074183301) (lf 46734412161093) (lf 3227907) (lf 11074183301)) (node (lf 117108525670533) (lf 14430150867) (lf 3383707) (lf 117108525670533)) (node (lf 1368103) (lf 6510338079) (lf 16912449571) (lf 1368103)) (node (lf 4094074917) (lf 68726792429645) (lf 131956428636256) (lf 4094074917))) (node (node (lf 40134926082057) (lf 12101532530700077023300) (lf 3424565) (lf 40134926082057)) (node (lf 14496768148) (lf 119311441748167) (lf 13087473688) (lf 14496768148)) (node (lf 1044931881915957384) (lf 1153045214564909264) (lf 12080185396) (lf 1044931881915957384)) (node (lf 4094124059) (lf 16040714415) (lf 4094124059) (lf 4094124059))) (node (node (lf 112710479093893) (lf 7315497029) (lf 3293515) (lf 112710479093893)) (node (lf 990895282651873428) (lf 14967087323) (lf 10469572636) (lf 990895282651873428)) (node (lf 15906349229) (lf 16040927399) (lf 1597547) (lf 15906349229)) (node (lf 12685058221) (lf 1728691) (lf 12685058221) (lf 12685058221))) (node (node (lf 46731190542357) (lf 14966972559) (lf 3506533) (lf 46731190542357)) (node (lf 53328528744465) (lf 68725718556749) (lf 125354929586206) (lf 53328528744465)) (node (lf 11879702673) (lf 16712081641) (lf 125358553464916) (lf 11879702673)) (node (lf 1564831) (lf 1711436585126035516) (lf 1564831) (lf 1564831))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27408981eb0359 0x17060c981b28b7f 0x43604e810d0359 0x170e0ac815b01b5) (w 0x11ec212849507e9 0x88c1b8835108f7 0x124c23c45c5873a 0x171e0f081a888f3)) (q (w 0x11bc2e4c4930921 0xcd42e6c3f50b97 0xe7e1cf82f90b9f 0x34a2e8c3dd06d1) (w 0x37606e80e30382 0x7060438097001d 0x120a2e9c49f0939 0x8040a745d58b92))) (q (q (w 0x127c23641fb83f6 0x10fa2ebc337093a 0x124c23145d98916 0x11ca2eec46f0bb7) (w 0x122c23245df88ea 0x108c23783388bc3 0x6140a745e388c6 0x120624f84808bcb)) (q (w 0x91c21d846b08bd 0x4940da443b8286 0x65e0cb81a8893f 0x23c00745e7811e) (w 0x108c23182b08bd3 0xada2f5c33708de 0xfbc0a745ed853e 0x17c60c981a88bdf)))) (q (q (q (w 0x15aa2f9c565001d 0x6a22fac57705aa 0x4840db41ef83de 0x178e2f182b28bef) (w 0x6d22fcc47508d1 0x120424e45fb87be 0x7be0c981ee8903 0x15aa24ec31f0bd5)) (q (w 0x176424a45eb8472 0x17a605185e88bb3 0xfa22fec2fd07f1 0x5a410445ff86c2) (w 0xd64264460182de 0xeba301c39b073a 0xb94195460584d2 0x3ae07780eb04ee))) (q (q (w 0x11c4195c48b08ad 0x182619b82430c0f 0x1322305c03d0945 0xe6c1ce821d06ae) (w 0x124422b83f5047e 0xeba306c423084a 0x183e1ab835b02ba 0xebc0ab815d0281)) (q (w 0x184e1f883e08c23 0x18562ff82cd0989 0x7b60ed81ed029d 0xf840d981c307e1) (w 0x173419846178336 0x18662e583f88b9b 0x6aa30dc22f0c1d 0xb741f4461d8326))))) (q (q (q (q (w 0x1886095814e8c3f 0x7760ee81f1029d 0xd6c0ab83cd0c09 0x50608783590282) (w 0x7c621184630559 0x6a404e808b001d 0xe7408b84c8879b 0x45c1ad46038c06)) (q (w 0x8fc10e82230992 0xfd4248842308aa 0x664007814f0c06 0x133411a82170336) (w 0x11bc3068470822f 0x7fc25b831f0662 0xbd411a81170366 0x4ac267828d09a6))) (q (q (w 0xcc20b84cf06ee 0x1854261836306c2 0x45e20881270976 0x434007808b032d) (w 0x65e04581ee821b 0x7ba301c199029d 0x45c2604605813a 0xbdc04182ae822f)) (q (w 0x18561b083e48c1b 0x172c19c4117822e 0x832311c3f50b97 0x177419a462583f2) (w 0x18a614683388c4f 0x116230cc6190669 0x10b221ac43508ea 0x7940fd442d884e)))) (q (q (q (w 0xcda22cc211041e 0x49c294462b8526 0xab2316c5410372 0x178424a462f8446) (w 0x8741fa82b30c63 0x18ce1ac835b0736 0x10fc212849507f1 0x108420f8000887f)) (q (w 0xe741ab858c8003 0x5a4105441f8736 0x334076442182de 0x107e20f85928c6b) (w 0x18de2b7839d0ae9 0x151a31cc31f09f9 0x6ca31dc53f0446 0x14ba31ec12b0c06))) (q (q (w 0x18fe09385270446 0x8c4126824f0c2d 0xd5c1ac8023001e 0x19060c981a68c2f) (w 0x18f40cc81c307c1 0x10da0e1c12b029e 0x105c2a64437884e 0x185a321c547073a)) (q (w 0x185e10b83e9057e 0x14bc20b839d0a69 0x185c32181b90c8b 0x109424a83f50736) (w 0xd8401982ad08ca 0x49c15583f306c6 0xa341bb82428c8f 0x18ec0dc863e8c93)))))) (q (q (q (q (q (w 0x57415f81c28c7f 0xd5c1ad83e90726 0xd84323821d0c7e 0x110a31fc2f506c6) (w 0x8942b74427884e 0x18fc08b42258452 0x45432042298c2a 0x17040e182050887)) (q (w 0x6413482308c7f 0x43c0a0835906b6 0x5060198616821f 0x46400782a50385) (w 0x187208cc35b022a 0x8741aa82b300f6 0x125421284650232 0x85c1c9839b07ea))) (q (q (w 0xbd41b183610066 0xd8c1b081410452 0xce208cc3f30556 0xa3411f41418c0e) (w 0xd561ba85a88387 0x185e01f86490482 0x185c32482230b51 0xfd43228637007e)) (q (w 0x108c2128455092a 0x109617a846308ca 0x91a232c1ff0b81 0x1094157445d88ba) (w 0x74c0a7442585ea 0x105c09384248c2f 0x46430a8117046a 0xfd42e48454884b)))) (q (q (q (w 0xa341ce8223047e 0x139c27684df06e2 0x7842f8463785ea 0x53a31bc2350c6e) (w 0x18da0ecc1eb03b2 0x46430a8229082e 0x45c212807f00f6 0x7ae24384848233)) (q (w 0x6a2114c01f0351 0x10441f2442582b2 0x10aa31bc361090b 0x105c1f246478bb6) (w 0x19361b085bb0c97 0x88c07b807b0939 0x8142d685090352 0xafc0d9863f03fe))) (q (q (w 0x15440c983e507d2 0xd8409385390372 0x193414685b706c6 0x45c08c86370af2) (w 0x64c0ec83cc8233 0x107e10e841e879b 0x187a1e6c12b0799 0x4641558361065e)) (q (w 0x127614685928233 0x185a30fc2cd07d1 0x564166823d04aa 0x64c30e83e90352) (w 0xcc10b85e90256 0x764086464d86c2 0xbf4311410d8246 0x15fc270839d01f6))))) (q (q (q (q (w 0x16242c1810f021a 0xfd2086c569051a 0xbf41ce84230922 0x1924270857f08aa) (w 0x14a401f83cd0c7e 0x15ec15f8569021a 0xd8c0198235042e 0xd841f48583022e)) (q (w 0x162430a84170b0a 0x43608c864d0c6e 0x43e08b81190c5a 0x17aa08cc05700e1) (w 0x1c2091c239093a 0x7fc07542bf8312 0xf3611782bc81d7 0xa86150819b07c1))) (q (q (w 0x43611c810d0a85 0x6e409382390a55 0x8f2086c117021a 0x43c08682170c3e) (w 0x185a086c03306c2 0x4ac30e81a902b2 0xf942088596821f 0x108e16a83e8822f)) (q (w 0x45e1b0810d022e 0x2fa248c2d907d1 0x3d430c449d80f6 0xe741fa45eb839e) (w 0x8f413d80ea8c47 0x85c1f482d509fa 0x43419783610066 0x9ee14f82c281d7)))) (q (q (q (w 0x13f62c1859105b2 0xf82316c4230af5 0x8fa0e2c1c7038a 0x126422b83f5083e) (w 0x11cc23884750916 0x164c09183770662 0x15ac29582f5082e 0x49c248823d0af6)) (q (w 0xd840198217046a 0xc7c08b810d06c6 0x4341b0842301d6 0x4360ef861681d7) (w 0x45e0ef81d30c41 0xfa2075c0eb0c29 0x10d4120412385b6 0x74e14f82b8838f))) (q (q (w 0x1b21b1c63107f1 0x55408e441f82e2 0x69c108809d086b 0xf9a22bc1e10352) (w 0xa44121447385a2 0xc041b182ae8487 0x122e18082ae86c7 0x31e06380c90875)) (q (w 0x2e2064c481078d 0x64c0da43c78c8e 0xdaa30ac54f0903 0xac230bc37b0686) (w 0xf1e078807f078e 0x150a310c41908e5 0x6e420c84730902 0x150a30ac1b90c2a))))))) (q (q (q (q (q (q (w 0x55410846378c42 0x7e4086814f0c82 0x11cc2c885c102de 0x8a4320463f8832) (w 0x18da323c1930453 0x192630a81b90c7e 0x43e0c985b3021d 0x16cc00f81170c81)) (q (w 0xb1208bc54f021e 0xc2c070464d854a 0xc8c05380d304b6 0xb14163829f0546) (w 0x88c158464f8c9a 0x193c16585870ca3 0x4dc219848708ce 0x56c08185ab06ea))) (q (q (w 0x4340a78641022a 0x17040b781ff03f2 0x1ec2b285b3023e 0x45c2bb803f0aee) (w 0x43e2a780b1021e 0x45e1ea835f07ad 0x62c0a781f90365 0x16e420d8421022e)) (q (w 0x45e2d9839b073a 0x6e4324810f0b29 0xe4254410f8c2a 0x16dc0864039807e) (w 0x7940a7435f83c6 0x4740d343d583aa 0x1202210c147032a 0x71c09b44338c7e)))) (q (q (q (w 0x4542d583750446 0x40c2f4814f0b0e 0x17040d381a903f2 0x47c019812b021a) (w 0x64c10b82350902 0x71e01f84330b66 0x13bc045809d0be5 0x185603d82b30602)) (q (w 0xf0231fc0330369 0x71c2bb464984f2 0x153a087c10f0866 0x43e0dc810f0c6e) (w 0xfa20e3c34306d1 0x73c0d2443385a2 0x7f41ea464f8106 0x1892329c20f0422))) (q (q (w 0x62c0c0814f07aa 0xc8c19f46258ca6 0xe741fb4295852a 0x53c0c48652867f) (w 0x193e220864e8cab 0x195e16283610369 0x196616d841907cd 0x2fa23ec48708f9)) (q (w 0xfa2243c0c3002a 0x6240fd465b86f6 0x131232ec20d0422 0x53a32fc41908e6) (w 0x8440fc81fd0316 0x4ac0d84661841a 0x43c32c865e8cc7 0x7f40c986628ccb))))) (q (q (q (q (w 0x198a334c10d0ccf 0x7e40a7466383fa 0x834336c1150cd7 0x115e320819308ae) (w 0x3a337c2cb04f5 0xb0c16380770c7e 0x199408784d080ef 0x199609681c0821f)) (q (w 0x86410d82570c25 0xe4c20185b68437 0x8440aa814f0732 0x30a309c35f0c82) (w 0x704154802b05a6 0x9641cb856107c2 0x5540a786718732 0x190410880870136))) (q (q (w 0x1642339c1930be2 0xac0e0467585a6 0x158433a80bf0186 0x19c20e0c673021a) (w 0x1992338c09b010e 0x8142f886710436 0x64c0fc81c1082a 0x5be24085c102de)) (q (w 0x7e41f984150c25 0x17541e441c183fa 0x641ad420587ea 0x175614882448437) (w 0x35c06c8051018d 0x55c1ae405181e6 0x184e01e824481af 0x832332c1810219)))) (q (q (q (w 0x16f420a81e30382 0x19c609681b48383 0x84410781fd0219 0x19d60bc84ac8ce7) (w 0x6c233bc06701dd 0x10940d5467982e6 0x6dc0b880ee884b 0x5a40db41718406)) (q (w 0x80e0bb820882d3 0x12ae25581790b09 0x106c25881790b71 0xac017806e8cf7) (w 0x19a62d986688cfb 0x9141a88285022d 0x124c23a845508fe 0x64c30a846308d2))) (q (q (w 0x19f433d41178446 0x45c00480a708ae 0x56c08a85ab0382 0x5dc0d481a7003e) (w 0x6d42d981f9029e 0x80c0fe85770326 0x17a2053c2ab025e 0xa7c0d482c50c7e)) (q (w 0x165405385870596 0x29e33485650326 0x199c10885910219 0x5dc053841908e6) (w 0x43c09a81310266 0x5a410740a782de 0x18f40db410f83fa 0x79c0eb814e822f)))))) (q (q (q (q (q (w 0xb14016800e8267 0x100a09ac3df0336 0xa6c15f416982ae 0x96c20f804d00b6) (w 0xac1908323029e 0x1dc0ff81f903fa 0x121c09a81b3036a 0x1de16980bf0186)) (q (w 0xd9a09ac0830915 0xec41b6416f8686 0x80e0ff81b68383 0x16cc2b280770b29) (w 0x11442184077825e 0x1de32c8076857f 0x153c218c1b909a1 0x29c03b863708af))) (q (q (w 0x118c0dc865e88c7 0x1de053807708ae 0x29e33986650cc1 0x115e2bc82230b59) (w 0x6e00d815b0239 0xfc2017c02f083d 0x85c11e43f18732 0xaa610c82a8847b)) (q (w 0x8ca118c2150461 0xe541e04233842a 0xeb61c983ac8783 0x19221d7c393075d) (w 0x24c2e3441f872a 0x84e109823688c7 0x17aa11bc3930c21 0x10e40a1446985fa)))) (q (q (q (w 0x10e622d82468287 0x91a22dc45f048d 0x1144217424788c2 0x50e2468142885f) (w 0x114a21cc48f0871 0x11ac22d44518912 0x1136227844c88a7 0x3a224c44f0891)) (q (w 0x944007444f8ac2 0x86610c800e84a3 0x3a10ac215001d 0x85c007445b8abe) (w 0x92e125800e842f 0x3a12bc257001d 0x1574007445f8a4a 0x11ae2aa800e88c3))) (q (q (w 0x3a239c567001d 0x12fc00744758aae 0x12362ac800e8913 0x3a247c53d001d) (w 0x3412d400f89ba 0x1e003825a801b 0xd42005c00b04b5 0x342f9425b820a)) (q (w 0x124e2d980070016 0x117a25fc12706d5 0x19aa26ec0890132 0x844106817f0312) (w 0x14f60fe820e8a4b 0x10840ca801f034d 0x6b400d80e28843 0x155603f82b28037))))) (q (q (q (q (w 0x155e17b807f0bc5 0x17ba0a0c1410489 0x1566204840502ae 0x6a22aec2cd07cd) (w 0x53a0cac1950842 0x91a210c18902fe 0x12c2144c2890516 0x1082145c5b30842)) (q (w 0xc74123455f832a 0xa2419c833705e6 0xbce0ff81b28513 0xab22b0c4650a0d) (w 0xc6c19a456585d6 0x176c15742eb85d6 0x171e19a856788de 0xada144c2eb0511))) (q (q (w 0xc9c24942eb8142 0x15c03745e98652 0x4041a685168bd7 0x184608186408bdf) (w 0x18561c783f70b69 0x18de2c4833f0afd 0x17c2225c44b03a1 0xa7c15d463d83c6)) (q (w 0x18fe1c7834c8577 0xbaa324c0230429 0xc7c19a42eb853e 0x3400584608cbf) (w 0xe3c1a54665800e 0x19a60ca814e8697 0xa5c1dc82390505 0xda2034c32900d2)))) (q (q (q (w 0x11d2141c3bb0256 0x164400680070016 0xca60fe820a852f 0xcdc1ddc6070489) (w 0x19a60f686688c0f 0x17c2335c5d30815 0x8ca339c1e10142 0x19ee15b82b904ce)) (q (w 0x19f632086470239 0x8ca33fc31f0c31 0xadc15c8267000e 0xc7418d845c8d03) (w 0xbdc03f85c68d07 0x19ae335846c8d0b 0x1a1e14f82cd056d 0x18721aac37706a9))) (q (q (w 0x88c303461d8146 0x1a2e17a83348d13 0x6060c58181029d 0xcc2346c23b0589) (w 0xbd40f843bb8776 0x284051800e8d1f 0x28e06780da8143 0xaca050c08f0141)) (q (w 0xa9410c46918bba 0x1a5602c80e28d27 0x19e0c1806700e1 0x17120c1c2730781) (w 0xbac26c427385ea 0x9a411942eb8a52 0x1a5e16a83e68b8b 0xf9a0f7c09303dd)))))))) (q (q (q (q (q (q (q (w 0xac22f440f881e 0x1a6e1d184008d33 0x30c162802d09b9 0x14f226ec29f017e) (w 0x19840eb81330302 0x198604980be8303 0x83234ec6590a6d 0x1884295469f83fe)) (q (w 0x6dc0cd86988d43 0x69234cc4870366 0x70420546a3884e 0x70619b846d0ba6) (w 0x13d226ec4dd0a55 0x4b40db46a5863e 0x1aa620883e68d4f 0x11a2355c3df0365))) (q (q (w 0x1a640614469863e 0x60620981808d33 0x171a356c0470189 0x1abe17a86190342) (w 0x1294020808508bd 0x3e406180bf090e 0x14a423486af09b2 0x7fc27a831f09ba)) (q (w 0x1a7429686a90a72 0xfa2234c5370d32 0x17ec16244dd86fe 0x1abe17a867e8d33) (w 0x198623486610a41 0x117a358c0410185 0x1ac405f8097010e 0x178e11185e288bf)))) (q (q (q (w 0x117e07e845f0949 0x14e2359c087017d 0x1ad60e481e307f2 0xabc35a807b0be1) (w 0xa2423785db0b92 0xa2617b85310a46 0x117c14484dd0a69 0x14dc0de84490a52)) (q (w 0x14b4058866109b2 0x6f623485210d3a 0x14840de809b017d 0x172c1ff41bd88d2) (w 0x6ac212811c8513 0x6ae1d58406823b 0x101a1ffc1990365 0xb54295415782ae))) (q (q (w 0x14a20dec1bd0a6e 0x7941044449855e 0x11a61bf83e488bf 0x13761b380eb06d1) (w 0xd62206c40d08d1 0xe141f245cb8686 0x24402380bc870b 0xdec1a183568cc3)) (q (w 0xba417e82ea8d3b 0x19e60ba867885d7 0x185a35ac29f0589 0xa3429346b7825a) (w 0x155611185548d73 0x7560ea842108b1 0x11661bd834309b9 0x53c2ae81150c89))))) (q (q (q (q (w 0x122c0fe81f90a52 0x19042f8807b0366 0x176c299852b0326 0x7242e7833508de) (w 0x122e29b85210c32 0x17c4339807b0891 0x176c290848b09b2 0x18640e4833508de)) (q (w 0x122e166865a8893 0x1574166865b0c89 0x684157852b0a52 0x14dc30c85cf0892) (w 0x68619a846f0bb6 0x1044224c37b07c9 0xacc05b83ba8c33 0x157429546bb8446))) (q (q (w 0xa3435d85290d7b 0xdbc1bf85270a6a 0x104430c852f07ca 0x11bc2ed81a10a72) (w 0x14dc0de84bb066a 0x1aee208855c8343 0xbac1a8819f0a41 0x104429c839d067e)) (q (w 0x14dc155855d059a 0xbac158852885d7 0x176c23c85c90a56 0xcdc303846f016e) (w 0x6840de84bb051a 0x1afc1bf85348d7f 0x14da35fc53706de 0x1afc11185290d7a)))) (q (q (q (w 0xad414f852a8d7b 0x88c29486bd07c6 0xba429b86bf043a 0x121429c46bd8342) (w 0x14ac30f852905ea 0x1af60d085370d7a 0x14e417a848b0a51 0x68429584490822)) (q (w 0x149c29b86bd0a5e 0x5ec0a9834c8343 0x54e23e81eb0792 0x7ec290855f0411) (w 0x7242998151039a 0x10ec0e581ba82f7 0x54c24b833f02f6 0xed421c843d088a))) (q (q (w 0x14bc252850b0766 0xad20a9c5230a62 0xb3414f82eb043a 0x120c29584790b92) (w 0xbd42948153078a 0x173417482ed05f2 0x1914293828d06e2 0x3dc27a80ff0a5e)) (q (w 0x14d40de84bb0342 0x14dc2088539082e 0xdec30f852a82a7 0xcc20a9c53702a6) (w 0x5ee17a85670d72 0x14d40bd81530a51 0x14dc20884170a72 0x6f425d81a1016a)))))) (q (q (q (q (q (w 0x54c0ea865c82a7 0x3fc25280fb09b2 0x12ec0d080f709ea 0x8220a9c533037a) (w 0x7fc352417b8842 0xf7c07582c88343 0x14ac0dec1b3036e 0x14dc0a983190342)) (q (w 0x68601d85d482a7 0x14dc0a986a10a59 0x72e0e4861082a7 0x6d20e6c31f0d15) (w 0xd0c1f041d5824e 0xad401082b685d7 0xbe607c862a85db 0x102202fc05f01b9))) (q (q (w 0x7a420240dd83d2 0x10e618884068793 0x10ee16182770589 0x1aa221ec2cd0585) (w 0xa7c21e444585b2 0x122e07b8334887b 0x1a1a252c5d70815 0x16403944bb812a)) (q (w 0xb3c2f644d9853a 0xa8c16144f58136 0x149e0cd81b48a47 0xcb2295c2d907cd) (w 0xd84162452f85be 0x157e0d983df07d2 0x7522b3c0eb0589 0x8406045d58326)))) (q (q (q (w 0xb434c45d78032 0x93419645ed8056 0x18ae2f680c28c23 0xa9c068c0d100f1) (w 0x21c04b846a854f 0xb0c11d86928c8b 0x244235465d858e 0x5f42f24693810a)) (q (w 0x183407a86268bcb 0xbd42e7462785ee 0x1a86011811a8d33 0x1222352c343097d) (w 0x1334003800b001a 0x17f60e785fc8d73 0x1af614780f9066d 0x1ac11c827f0591))) (q (q (w 0x1a961be86a480d7 0x84235fc2d50a25 0x49c33481550822 0x199c0f681a7036a) (w 0x69c33681930a32 0x64c28c866703da 0x146408646698b82 0x4b4050466d8cce)) (q (w 0x1a2c1fa851105fa 0x11fc23e85df092e 0xdcc07b831f0bde 0x106428d8515073a) (w 0x6d4093850b082e 0x145c0ff84f30352 0x17040fc814f022a 0x19b40d385190cce))))) (q (q (q (q (w 0x286334851f0326 0x157428a82f50a21 0x125c1fa85130c42 0x53c08a85ef08fa) (w 0x146433385c103f2 0x147c0c9866d034e 0x2841f2836f0cd2 0xe741bf851a89e7)) (q (w 0x53c08a851709e6 0x64c0d3866703f2 0x2841f286690a3e 0x28628c866d0b82) (w 0x48c1c180770a15 0xfa20d3c0a10972 0x13ce05084b90d7e 0x125c26b82fd07e9))) (q (q (w 0xe742f7847d08c6 0xdfc1bd851b0a2e 0x69c28a84f306de 0x19a428f80a10972) (w 0x11ec2f740a18326 0xd3a0d3c517073a 0x7f42fb434f8446 0x71e09581c688c7)) (q (w 0x171a050c0a10a39 0x13ce17b847b81ea 0xbdc23dc31f08f5 0x17de04b81ac8a33) (w 0x17ba334c2d3017d 0x135a2f7c517073a 0x1ec04a81a5039e 0x135e050850d0202)))) (q (q (q (w 0x2fa336c0450179 0xdfc32546bf85b2 0xe0c0dc850a8c97 0x1432360c0a10a1a) (w 0x6c2361c0a10372 0x49c0db46c58332 0xe0c20c83e48d8f 0x9ac0b083ac8d93)) (q (w 0xeb636084b884d7 0x12e2360c38307c9 0xe2c1f246cb8846 0x6e425c438b882e) (w 0x105c28983eb05aa 0x284286838b0a16 0x187c28940a186fe 0xfae361850b0706))) (q (q (w 0x17ba286c6bb0a25 0x146c220847d06f6 0x2fa220c36f0142 0x143428f844109ae) (w 0xfac25c8513059a 0xfae1f584b90922 0x145417a837b034d 0x146c20884190a3e)) (q (w 0xfac288836f0142 0x69c34b8512834f 0x7f40db41a7875a 0x49c25f84dd083e) (w 0x147c13985170686 0xb4420885150a1e 0x144c08083e907ca 0x142c0d380a10a36))))))) (q (q (q (q (q (q (w 0x1b2c1f585110d86 0xf02050c1a70a26 0x28428e410183fa 0x69e04d86448143) (w 0x1a121d6c0fb0aad 0x182c26043eb81f6 0x9ac07140398072 0xa22248c4090883)) (q (w 0x1992144c28d073a 0x25c35644b98b4e 0x142e16b80c489af 0x12a2286c2fd0cfd) (w 0xa3414985730842 0x143e01682c68953 0x31a064c0c90815 0x28402840c78142))) (q (q (w 0x6050800080a3 0x1652050c0a10285 0x13120a1c4d1059e 0x50e0a182cd05b2) (w 0x130a288c12702a5 0x17ca289c57b05aa 0x6d228ac0850122 0x9c07445178ba2)) (q (w 0xe0c1f4402781ce 0x144e0a185128a37 0x12ce2bc828f0965 0x1232207c2d1081d) (w 0x167400680070016 0x10241f683168a3b 0x484301451f8806 0x9ca2abc1b70366)))) (q (q (q (w 0x6442d74579820a 0xb411e45ef895e 0xda401983668c07 0xb22019c397072a) (w 0xe64201460b8476 0x16dc1af84038726 0x264285414b8296 0xe6414f83e086bf)) (q (w 0x81c1f3450b872e 0x5240dc854b0cfa 0x81e1c1853306f6 0xe7427582fd0409) (w 0x12a40a5867d03c2 0x1dc0dc851d0a96 0xdbc0a6814902ee 0xdec25c837f0b5e))) (q (q (w 0x14cc12a824f04b2 0x81e10383e30706 0x137411e84330b39 0xe5410383670066) (w 0x17ba019c39704aa 0x15cc0a684a9051e 0x1ae401985b2829b 0xce12c8255049e)) (q (w 0x48e09184dd0a39 0xaf406280190465 0x160c27582d9012a 0x173417482f505fa) (w 0x93c12c84b9073a 0xbd427e40c584aa 0x53406282050632 0x16dc03b839d0a3a))))) (q (q (q (q (w 0x16bc25c85330d52 0xdec1c182d506de 0xe540bb812306fe 0x96414b8033072e) (w 0xce2d9824f04aa 0x3161ac86a106ad 0x2fa091c07702a5 0x224060414d8112)) (q (w 0x5de2fd82c28183 0xe5420c84dd0b39 0xc5a103c3e5072e 0x964127852b05b6) (w 0xb6e34b8590849f 0x1acc26b86b1089d 0xbd427a8582862f 0x12bc0bc820505d2))) (q (q (w 0x7842754317862e 0x15cc2bc85ae872b 0x81c1c1837f0a66 0x3ec1ca8210872f) (w 0x6e426640338066 0x7a4354854b049e 0x16dc0a584030802 0xe0c29983930732)) (q (w 0xbf4275414b840e 0x19f40e481e10512 0x13340dc854b0066 0x14cc0a4814b05b6) (w 0x16bc2b9837b0b4e 0xe0c091859d06fe 0x3ac0db4033840e 0x9ec19682c503fe)))) (q (q (q (w 0x152c1cb8583053e 0x96412a8591062e 0x1674146853306de 0xf8c2b983830246) (w 0xcc20885b7073a 0xdfc2d7837b0b4e 0xbd4144414b840e 0x140c0e4858301ee)) (q (w 0x64c232867d0a16 0x13340dc854b0b22 0xcc20885b70296 0x169c2b985af0b3a) (w 0xdec1bf85330246 0xce10381490706 0x18ba0a4c095017d 0x19720a5c3f50c62))) (q (q (w 0xfc1224207890e 0xce01985b2849f 0x1b1a00ec01d01c5 0xb3c13d425583fe) (w 0x274045846084b3 0x24c0f0801a84f7 0xb6e096836a8513 0x6cc0fc81fd029d)) (q (w 0x9bc1e243178066 0xbc422e426d84da 0xde41ab426f85fe 0xcc0a742f18686) (w 0x7ee01981fa829f 0x45a17fc0330c35 0xcc0ee41178066 0x76601981d883bb)))))) (q (q (q (q (q (w 0x4321c9c0330c1d 0xcc1ea410d8066 0xe5e0198652872b 0x29a1ccc0330ca9) (w 0xcc09940a78066 0x7b601981ec8267 0x1492003c033000d 0xcc2ac43d58066)) (q (w 0x100e01984208803 0x32005c0330015 0xcc340400d8066 0x60601981808843) (w 0x5ea219c0330c49 0xcc2f2417b8066 0xce0198556889f 0x29a230c10d0359))) (q (q (w 0x28422540a78836 0x42c1d383588143 0x7e422743a7870e 0x14f2225c211041a) (w 0x112c0eb8133089e 0x151c04084c88953 0x12e61ce8350895f 0x24604280910919)) (q (w 0x3a22fc18508bd 0x3e003800d0016 0x12fa246c1f9029d 0x1232266c1d507ba) (w 0x106c21941fd83fa 0x7ec31a814e8867 0xe5c0be8394891b 0x107c1b4444b8896)))) (q (q (q (w 0x13bc03f84d086d3 0x64c212831680ff 0x13ae20886c089af 0x53c0c38603027d) (w 0x12fc0ba841f04f2 0xf740db83830ba2 0x61e09381b50332 0x15da13cc0450be5)) (q (w 0xeac0a744bf8c52 0x24c0ec81ac89eb 0x13f62ee862e83b3 0xe4a281c1e909b5) (w 0x7ec019450b8462 0xce2019c1ff08be 0xd0207fc0ff0526 0xec2bb42938532))) (q (q (w 0xd060fe820a8077 0xcc20b5c16b0801 0xa3c309440189fa 0x6e60dc815288bf) (w 0xf5410781d70805 0xefc0a741d783fe 0x14ae09781b88a4b 0x45a299c62709dd)) (q (w 0x152e0f3853d83fa 0x16822abc2f709dd 0xdc42dc45598246 0x113c09f45738b56) (w 0x164623783308b07 0x14606c805300a1 0xdaa029c16d038d 0x7f40d8416d86d2))))) (q (q (q (q (w 0xda61d4814e838f 0x45a2cec3790b95 0xfbc27a45a783f6 0x7760ee84050812) (w 0x1a4a172c2e501a5 0xb3c0604095812a 0xbe618f82f88183 0x81e1698325040d)) (q (w 0x101420483ef06d1 0x1016206854c86d3 0x10360fd86770919 0x652067c0cf01d9) (w 0x32c06d40ed83b6 0x6561ee81b28197 0x76e29083750a8d 0x128c0f480fd0969))) (q (q (w 0x3f60ff81d7041a 0x12d425181e907a9 0x3f425b80f501f2 0x37618880dc81fb) (w 0x38a0ebc40300e1 0x842201c055013e 0x124a0b5c20d02d6 0x852246c305061a)) (q (w 0x8bc115800b001a 0x15d41b9856e842b 0x12c13c435586aa 0xee01d84b084f3) (w 0xda21e4c3110791 0x10a403143698266 0x10a601880ee80c7 0x7b2251c1e30a05)))) (q (q (q (w 0x6640bd44f58cce 0x10405e45038366 0xc4422084388b5f 0x79c0ff85028873) (w 0x7de0fb840a8883 0x986132826106ad 0x322132c1f90d89 0x88c34740c98762)) (q (w 0x160425d84e88b67 0x12ee17482f505fa 0x30c04285ed08b5 0x73c27480bf090e) (w 0x1aac161445b85a6 0x7cc18c840a8b6f 0x1aa20bbc1b702ee 0xb542af45cb85aa))) (q (q (w 0xd2c11185808abf 0x195c2d28571053e 0x128423c836f0cb6 0xb541f483910816) (w 0x6be2af81af03e6 0x6bc18c85ff058d 0x12ec2cd41af85aa 0x172430a83f508b6)) (q (w 0x64c2a481770942 0x172c2da81af036a 0x16c41c8838f05aa 0x5be1dc816e82ef) (w 0x6be2c786210b61 0x78c274850d0b69 0x18fa0f1c1c903c2 0x1694250837508f2))))))))) (q (q (q (q (q (q (q (q (w 0xc5c0f981150816 0x78c32081030b82 0x119428080f7063e 0xe442b885d50a62) (w 0x4562cd84cb0326 0x16d20f1c1b90a91 0x187c2c08699090a 0x140407b831f0706)) (q (w 0x16c41c781e304aa 0x95629782ec83c7 0x6bc2cd811503c5 0x4562c781770996) (w 0x10220bbc63b0561 0x48a0d7c3a903ce 0x102a0f1c4150952 0x113a158c31d0766))) (q (q (w 0x1e2163c1b50332 0x69a03cc2a50336 0x69e0c984d70ce2 0x126a1a5c0b10a25) (w 0x16240e785fd0d46 0x48c2be438f8d52 0x196c2bf8105071e 0x14a404a84e10696)) (q (w 0x15040da81d5025a 0x18da1c7c07b034e 0xfcc0e781a50bb2 0xe4435485888723) (w 0x14a41bf81050b0a 0x196c28d83e90afe 0xd6a0d3c1a70a82 0x144c0d3439186f6)))) (q (q (q (w 0xdb20d3c07b0162 0x10401684ab0192 0x144c06140c98b0a 0x2c4146831f0192) (w 0xe0c294836f03e6 0x13ec1bf85850ad2 0x32609681b703fe 0xf7406486590af9)) (q (w 0x69c2708095071e 0x5d420b841e8193 0x3241f2851706d6 0x4b40db838f07ba) (w 0x2560d384e1012a 0x2fa064c34b07cd 0x25604a80c907c6 0x4ac08b81750a2d))) (q (q (w 0x25431640c9828a 0x45e1478608812b 0x8da0d3c3950419 0x76c127420d8032) (w 0x150431d853f0a42 0xbd42d9859083b7 0x1a441984237851a 0xc84181833c849f)) (q (w 0x86410b82c48607 0xd9c0b983c0867b 0xb3415c417386d6 0x64c08681a88697) (w 0x3c01981b88353 0x11ac232848f07d6 0xb3418c832d0912 0xcbc16282c905aa))))) (q (q (q (q (w 0x95c1288219042e 0x188428e400f8496 0x92c12b8251001e 0xce16582b4801f) (w 0xfda10bc00f0be5 0x172432883510346 0x68e11185db08f2 0xe3206bc15501ad)) (q (w 0x5561b68367024e 0x9441258217052d 0x10423a421784ae 0x10fc0d24047808e) (w 0x5be11c816e8433 0x92e039827500dd 0xe5212bc4170709 0xc9c291417f82fe))) (q (q (w 0xa5e14f834a84eb 0xa7c011801f0695 0xc5c0cc814e8047 0xb7c13b8214864f) (w 0x9de14f865d058a 0xc1e1878307000d 0x34a149c3090525 0xc8429142e185c2)) (q (w 0xd461a183908697 0x17a1b3c5c30235 0x195a02fc24d0616 0x31c073424d8336) (w 0x32420f85168617 0xe0c09384cd06d7 0xe16275855086ff 0xe361e184050aa1)))) (q (q (q (w 0xa340a086190c75 0xbdc1c6854d06ee 0x148429f803f0aa2 0x50626d80fb070a) (w 0x15440a086bb0a81 0x172c25e41418a86 0x5062a185510282 0x5dc174807b0921)) (q (w 0x3720bbc5db03e2 0xc4415a82ed0b8a 0xe3e20882cd053e 0x76c31d817708a9) (w 0x354251838f0a82 0x104434b84bd0282 0xa341c285430aa2 0x112429f838d0a9a))) (q (q (w 0x15420a0c5510822 0x150c0a08545081e 0x5de36481228283 0xfe424a85e10559) (w 0x52a0edc2110392 0x84617a814b873a 0xd641ad82690419 0x111c0dd420d8222)) (q (w 0xd5c118825d08a6 0xe2409785490a76 0x5dc2a2831b063a 0x57420641bb8a9e) (w 0x2d425384db0c66 0x177c19c80ff01f6 0x6ec1cd83f50932 0xe241f482d5097a)))))) (q (q (q (q (q (w 0x150417a82110a8e 0xc642a1831f09ee 0x15141c5854d051a 0x8342a7814102ee) (w 0x8442a383890686 0x15340a083f30a82 0x153c0bb85450716 0x2d4166851a816b)) (q (w 0xab205ac54f0a86 0x11bc34e85db043a 0x173419885470736 0xa340a082f5046e) (w 0x150430f854281ff 0x153405a838301fe 0x153c0bb85450716 0x9cc0988204816b))) (q (q (w 0xe74146837705ea 0x7f40c581da8263 0xf2c10741bb85ea 0x4c431d854d0376) (w 0xb342a141bb868a 0x5dc2a281bb0a82 0x11242a341bb8282 0x14841f283e70376)) (q (w 0x4c4234854c8377 0x15742a084590a8e 0x14840bb85450282 0x1ad20ddc5430376) (w 0x23400781db8476 0xbf434382ed09b6 0x196c32185cd05d2 0x3fc2a082cd053e)))) (q (q (q (w 0x153414681410a86 0x5dc2a281bb082e 0xc640ff81bc801f 0x3c2a1831f09ee) (w 0x153c05a81770a8a 0x7fc2db400f8a7e 0xe5c0bf83d4816b 0xf8417383f081ff)) (q (w 0xb8c1f04141838a 0xae203ac0750586 0xa7c03a82b704ee 0xe9417840758686) (w 0x1403a4177842a 0xc7c07b833680eb 0x6ee1ef82c882ff 0x5ba0dec2490c21))) (q (q (w 0x94109416f86f2 0xda2012c23f048a 0xc6430441c58826 0x83616282c3046a) (w 0x122a107c1bd0465 0x8d43264213863e 0x8bc15d42378482 0x9760a182b68483)) (q (w 0x2139c5db0ca1 0xb6a000c0ad015e 0x9f408040ad8476 0xfc412983c0815f) (w 0x7f408684428203 0x85a13bc5c10cce 0x19ba04ec08b013a 0x1402f42ad864a))))) (q (q (q (q (w 0xade11181f080bf 0xa9a028c0f300a1 0x1c10b40f38336 0xae602b80e0854f) (w 0xf740cc83a7029d 0x91e2268246858b 0x146a0c3c1870a71 0x1dc29c818705a2)) (q (w 0xb4611e8172830f 0xb6e04b808708e5 0x115a171c09b09ad 0xbdc18c824f0cb6) (w 0x104278850f0966 0x30c03d809305b6 0xb540c385a3017e 0xb8c2c485970b7a))) (q (q (w 0x2c409182dc8127 0x1652127c12f0556 0xb6e2cb824f0d52 0xf9c20b81310b25) (w 0x93c09185950b16 0xaf2098c2db025e 0x94c18a422d845a 0x434007424f8492)) (q (w 0xb6e1658302857b 0x85a100c2010729 0xc2411642e38d1a 0x474043821685cf) (w 0xc0e0dc84ce85e3 0x85a157c2f5055d 0x822184c09f011a 0x62e29e81ff0316)))) (q (q (q (w 0x34218ac673001d 0x24c26940d18336 0x44e08985f68127 0xc6e17a82fd09c1) (w 0xeba198c4170781 0xd0c1a883590456 0x462115c11b06f6 0x5140c183c10502)) (q (w 0xfa416a85968307 0xa0c16281d48503 0x130a162c34306f6 0xa042694095812a) (w 0xd0c08082a08503 0x9dc1158147028a 0x3161d780c48457 0xdec093836b0d49))) (q (q (w 0xa861b2836a824f 0x19240cd82a505d5 0xbae1bd8343015a 0x9dc19cc1b9001d) (w 0xbfc1158250868b 0xcc420f82490d6e 0x1124208837b0686 0x185c353823c8457)) (q (w 0x8ac09583bf02ea 0x17320bac65b059a 0xbd4146839b063e 0x133c2608359096e) (w 0x108c17582f30a26 0x4041c982810cb6 0xcc412480c5028e 0x137433c8277024e))))))) (q (q (q (q (q (q (w 0x1124208837b0686 0xaa4002850a8457 0x51c08083e10456 0xcc41248253018a) (w 0x49c0ba82770cf2 0x1124208834309ba 0xc16840c586f6 0xe4c0ae811b0492)) (q (w 0xdec1a1869d06a2 0x8400c80bc8203 0x92406483c08033 0xb7408080190a16) (w 0x5d432d832f04ee 0x10441a184dd024e 0x6ea00cc37b0892 0x64150817304fa))) (q (q (w 0x95c0938345018a 0x661bd834309ba 0x196c26382d50b15 0x3c0dc84490832) (w 0x61c2d1402184ee 0x6600c8020818b 0x6600c82c5024d 0xfd2010c66b0669)) (q (w 0xdfc09140c98c62 0x19ec044833c8203 0x26414b411b853e 0x64346811b0bae) (w 0x85a08dc29f05b2 0x25c04381278ce2 0x11f432741738326 0x15520bac10504b6)))) (q (q (q (w 0x3261ce83010192 0x19c4178809709ad 0x161204bc4cf0326 0x85c276808f07d6) (w 0x4343238671013a 0xbcc282831f0352 0x64c2cf86630326 0x9341714097812e)) (q (w 0x3c08d8302830f 0x641bf8101012e 0x8dc10b41a98b26 0x30c3158455006e) (w 0x16ec17a82b7090e 0x88c26782d50b96 0xdd40d485850a56 0x3c2cf85930aea))) (q (q (w 0x642d48101012e 0x159a04bc37f0a6a 0x54a0d4c1b707be 0x3ac29341bb86fe) (w 0x4b42fd40eb8c9a 0x121c115c2e3042e 0x1aa426940eb81d6 0x61a11bc4c90422)) (q (w 0x187c21e843b04aa 0x8dc04a423d853e 0x6407584c1047a 0x8de07280970202) (w 0xe6425a82f70801 0x51c18f86070072 0x104429e80fd028a 0x6ec1aa84c10446))))) (q (q (q (q (w 0xa3400c84c90a26 0x25c11b82d50982 0xe410884d28073 0xb5428984c90982) (w 0xe604b8019046e 0x3f626482110981 0x6a2075c2d501d5 0x12dc0d4c2f303fe)) (q (w 0x82a11bc0eb0072 0x7fc09983db02d2 0x3f4269841105e6 0x169c0a282370a26) (w 0x6401c80eb096e 0x119419c4039812e 0x40bc806281d7 0x9e09b80e9004e))) (q (q (w 0x10dc15f80c70172 0xecc1138221085a 0x12943038477076a 0xc7c0bf810309c2) (w 0x47c320807b013a 0x77c212867103e6 0xce40c985c10902 0xa342a9853d02a2)) (q (w 0x3dc1668569007e 0xb341aa857f09f6 0x64c19c406381d6 0xa3401f868881d3) (w 0x3c212809d09be 0xd5418f83eb0372 0x14f4074867101ee 0x6ec01c806301d3)))) (q (q (q (w 0x641bf8097022a 0x1094338809c81fb 0xeb400784d50326 0x13e4146852b0446) (w 0x18c075853d01fa 0x25c08a81bb0072 0x9a07ec01906fe 0x2e427383b5018e)) (q (w 0x9ec25282b10206 0x7cc08f864100f6 0x12040ef84250ce2 0x156c0a881930b82) (w 0x10b407b803f063e 0x174c23b82bf086e 0x15bc146817f08da 0x89410f8339004f))) (q (q (w 0xa3401f80f70c0e 0x3f42b784ff063e 0x25c1bf80eb00c6 0x641aa8039022a) (w 0xaba031c53d0376 0x89401385db095e 0x1a2c303825f08de 0xa3401f80f70d32)) (q (w 0x15bc27f85ad063e 0x9e35481a90162 0x3a427c82110a11 0x6a429e8355004e) (w 0x17407040278d52 0xc6c11580d303ca 0x173415282a305d2 0x3dc18f839d041a)))))) (q (q (q (q (q (w 0x13ec2c4828d007e 0x8f4013857f0ad2 0x51c03181a90d52 0x25c080837f0a7a) (w 0x641aa8039022a 0x8c30e40278376 0x191c331810c8047 0xdfc0dc40398326)) (q (w 0xbf433a820480c7 0x138c044839d008e 0x52435f85970186 0x11e26284450286) (w 0x12b431c803d0775 0x5ac1ea869f05d2 0x88c2cb841103ce 0x14f402380950af2))) (q (q (w 0x18c2b58355051a 0x163404b8019004e 0xdfc0a980270032 0x4740478126807b) (w 0x15aa023c1930072 0x4740b984c50262 0x16342bd81930072 0xf40078153008e)) (q (w 0x9e1bf8019004e 0xf60c9867105e1 0xa7c30f8023030d 0x13d43234023859a) (w 0xd840de82c8808f 0x104423283e50a3e 0x274320815d054a 0x19c40f6814f042e)))) (q (q (q (w 0x11c08e81b50cce 0x162c011819301da 0x12e40e583fc808f 0x119c2fc847d0932) (w 0x27427283010aaa 0x47401e8671098e 0x88c0c9852d06e6 0x31401c8599073a)) (q (w 0x15b4011857d008e 0x24405f40238b16 0x162c27282d50c56 0xe741b9822302ea) (w 0x3c2b685990a5a 0x6e426340398046 0x8c0078039007b 0x14ac2e584c68073))) (q (q (w 0x14b401c85a30b16 0x162a01cc023001e 0x25c01c857d0236 0x9c080801906fe) (w 0x11e17080da8073 0x8c00780390079 0x64013809706fe 0x3a00cc64b0202)) (q (w 0xc1c11640238baa 0xe740d14007800e 0xb94070402786e2 0x117c15b84548073) (w 0x18e0448216807b 0xa7c3468487017e 0x3400582a6811f 0xa1c136823e8017))))) (q (q (q (q (w 0x1292006c48308aa 0x1a0c22e80918766 0x25e03d8272812b 0x276182830d0015) (w 0xad2062c1e1001d 0x8a400740c7842a 0x3a620981ae81a7 0x3a075c107001d)) (q (w 0x77c00740ed8b7e 0x26e04d800e81fb 0x292080c1ad001d 0x67405440a5833a) (w 0x2ae0ce80aa8153 0x3a045c08b001d 0x64c0074087810e 0x436302800e820f))) (q (q (w 0x3a08ac667001d 0x18f4007411b8ac2 0x47e2f8800e823b 0x3a093c465001d) (w 0x7bc007401b8036 0x526144800e8263 0x3a0b4c461001d 0x76400740a7814e)) (q (w 0x5ce0cb800e82d7 0xd9a0bac5e7001d 0x9dc0074179833a 0x64e240800e830f) (w 0x3a049c093001d 0x642c3400f8226 0x43e08781a68227 0x31a0cbc0190b29)))) (q (q (q (w 0x124a0cec2cb053e 0x69e16f81a384c6 0x53a0d4c0990799 0x52427741ad87fe) (w 0xf1a0d7c2e90602 0x6a0dcc03f0446 0x3140f882e9012e 0x88c21581b909de)) (q (w 0x156200dc5ab025e 0x31408f409785ea 0x3dc05c807b00fe 0xfc05880770b42) (w 0x7f4104401b8036 0x8e0118536807f 0xaca00dc1870036 0x4bc23f85f9012e))) (q (q (w 0xdd4111807f869e 0x16f408081030166 0x3f42f981730116 0x3b40c385ab0046) (w 0x19c4083801b062e 0x7342d0401b820e 0xc040f8846f0246 0xc7c1f5408b81e2)) (q (w 0x22c2de81e30b42 0x8c097801b09de 0x6e0c385ab0446 0x16f40f185190b41) (w 0x22e180847a8047 0x16e404580a70b41 0xacc2fc84990c46 0x8e2d580230602)))))))) (q (q (q (q (q (q (q (w 0x5ac049810300fd 0x88c01184ef0262 0x16ac1ba84d1022a 0xa1403681188047) (w 0x1341698245049e 0x2f405f80370056 0xc5c0c981150292 0x197a015c11d020e)) (q (w 0x19a42d0403781ea 0x11bc01584ef006e 0x10d40d781f108aa 0x1ec08e81690126) (w 0xaac09783750046 0x61c2d5822301ca 0x45415e8317001e 0x41c00d84d10b2a))) (q (q (w 0x17cc04381688047 0x8c29b849f01d6 0x45418b82bd001e 0x3e083801b09a2) (w 0x13414d805b03ad 0x10ec03681d50926 0xa94169834b0186 0x66c18b8147028a)) (q (w 0x13cc277401b8be6 0xc7c05f807b0a2a 0x8e072801b0b42 0x462015c31f0c4d) (w 0x16e0a2806d0346 0xb24138827f0231 0x15c071805b0472 0xa9405d804d01a2)))) (q (q (q (w 0x145405e405b8be6 0xac27781e500b6 0x8c072801b0b42 0x8e2f9819b062e) (w 0x13405e85150a65 0xc7c18b80230312 0x66c072801b0b42 0x17cc0cd81d50be6)) (q (w 0x11bc2ed860c8037 0xbdc147831f0666 0x2ac05e80410962 0x2415580d501ea) (w 0xccc27e85aa8047 0x8c4174816106ba 0x6f40bc80df01b6 0xb2414780f905ca))) (q (q (w 0x2ec020802d0962 0xc7c00480e50556 0x16aa020c2d30b42 0x16f420386510756) (w 0x11bc17482f50bb6 0xc7c07c86bd0b8e 0xb940d380e0809b 0x1cc12580310592)) (q (w 0x12c4145805700de 0x10405e807b009a 0x7f41ed83dd03ca 0x9942fd81b7036a) (w 0xb4c2d0800901ca 0x17aa020c01b0c56 0x16e0a384b10516 0x8c277812d0081))))) (q (q (q (q (w 0x6c31582d30b42 0xf3c0c181548083 0x12c402d80730062 0x4e4026810b02b6) (w 0xe54163858300f6 0xf6c1ee8199064e 0x49413c866d0896 0x13bc020849f08c6)) (q (w 0x18ac16985a10046 0x38a00dc01b0012 0x8e0a381e5008e 0x7240f486af0b79) (w 0x7f419381b70c02 0x12c400980f90046 0x39428a8661017a 0x13ba002c003000a))) (q (q (w 0xb4c2d080050056 0x162ca801b090e 0x100a009c30f0d29 0x124a00dc31103d2) (w 0x9ac070402b8642 0x642ab81128083 0x26c16780be808f 0x16e0968192809b)) (q (w 0xf2007c00f0a0d 0x3a01ec3750446 0x1342c38577024e 0x54a007c019032e) (w 0x3041714045808a 0x4e0098232809b 0x1a036c6630389 0x9240bb4007813e)))) (q (q (q (w 0x21e08381c680ff 0x55201bc2fd006d 0xb3c047408b8032 0x24e0c28152811f) (w 0x54a04bc10902a5 0x6340a9409b82fa 0x2ae0c78152814f 0x54a05cc38702a5)) (q (w 0xe040a940bd86fa 0x12e02581528183 0x54a024c04902a5 0x4840a940438086) (w 0x3460948152818b 0x54a06dc10b02a5 0x4ec0a940df8222 0x39609c815281c3))) (q (q (w 0x54a075c13f02a5 0x2ac07540ed827a 0x824062839481eb 0x85a07cc1ff036e) (w 0xd2080c0170a4e 0x2e41e9403580ca 0xae191802a80cb 0x90a019c29f0065)) (q (w 0x4262bb84b10076 0xa6039802900e1 0x7f2038c04b06bd 0x11410b410b80ae) (w 0x1c416b814d0186 0x18ac04282168223 0x132042c0bf090e 0x3440db404d808a)))))) (q (q (q (q (q (w 0x45611781d28227 0x136001829f0099 0x53a08cc5110325 0x304075411f8136) (w 0x144428b40eb8a22 0xaf406280868243 0x40c072408781fa 0x48e049814e81fb)) (q (w 0xa5416d82930015 0x12c10b41258596 0x3440c9404b808a 0x47e049811e824f) (w 0x85a094c0a70411 0xaea021c0430092 0x70c10b821d011a 0xa7c16482350476))) (q (q (w 0x4be04f8240825b 0x44a098c5110405 0x149c025413983fe 0x24c04d83268277) (w 0x8240628132827b 0x3aa099c1ff036e 0x4ee05585110276 0xbcc10483db02ad)) (q (w 0x24209fc1ff0a7a 0xf6c2034091863a 0xef4130800a828f 0x2e1eb83d107b2) (w 0x52614f808905c5 0x124a0a6c1fb0359 0x3b203fc16f00fe 0x85c02980df0436)))) (q (q (q (w 0x2f41a180ad02da 0xb4c04240538a22 0x1a6c1d1800a81bf 0x3b60ff810e8017) (w 0xca2087c0190861 0x19c4184414f8136 0x1b40ee826b01c6 0x3741e483db029e)) (q (w 0x149a036c1e905d2 0x38e02980dd8a22 0x53e1848241042d 0x53a029c00900a5) (w 0x104c174805301ba 0xf6c21c405380da 0x7a409c82f30612 0x85c00e82ba8273))) (q (q (w 0xe4096401d8612 0x7f40fc814702c2 0xc0688113036a 0x15dc2dc81e90012) (w 0xec00d80128007 0xc2415d821d0c0e 0x3dc238832b0006 0xa342b9817f063e)) (q (w 0x14c09c85770a0e 0x7a403684130b72 0x2a004c5a105d2 0x2ac34d80b907da) (w 0xba40718413038a 0xed4000830a8017 0x244252809502a2 0x440db81f303fa))))) (q (q (q (q (w 0x11dc15f831f01f6 0x17140a3400182fe 0x405281b50576 0x141c288854b0a4e) (w 0x16e42bb828d0262 0xbec2b185b105d2 0x2427785a105de 0x64268810f0016)) (q (w 0x7f406281b68003 0x43c00080e9038a 0x104203400185d2 0x48a004c3ef019a) (w 0x141c07c800902e2 0x2e0f48319063e 0xa3419b827308dd 0x47a008c5ab0b72))) (q (q (w 0x260f480f90012 0x4604080110aed 0x2c004850701ee 0x13bc26882e901c6) (w 0x1684000858705ee 0x2600c84310032 0x3a40f480ab0681 0xba400484130862)) (q (w 0x42c382f709de 0x53a000c0190b42 0x2605e8343015a 0x15dc0cf85730699) (w 0x242d5839d067e 0x11e42e485110a4e 0x141c25882f908de 0x161c17480ed01fe)))) (q (q (q (w 0x16e417e84ef05ea 0x420e84310b7a 0x141a004c0190b42 0xbf4277831f01f2) (w 0x34401680f48017 0x4c06e82168027 0x7f200dc12f0172 0x34408980e101b6)) (q (w 0x9f413880648073 0xaec0a0849306a6 0x2340cd807901e6 0xb240de8039042e) (w 0xa7c05c812f0036 0x45a00dc0ab01f2 0xe62bb84b10076 0x1444075801701c1))) (q (q (w 0xe200bc0ab0182 0x7f41b7815b00de 0xc4016801301ca 0xb240688113046a) (w 0x3dc14f8017042e 0x4e05580f90a0e 0x702016c1e50571 0xb0401684b1051e)) (q (w 0x7e41ee82e5056a 0x44c0da81f303fa 0x5c10b823301a2 0x141c07b829f0aee) (w 0x6f400980ab01f2 0x2ac2d080f90026 0x2c2c3801b01ba 0xbf427782e90156))))))) (q (q (q (q (q (q (w 0x2e2d085bd05ea 0x2a009c4290591 0x134400080090862 0x19bc2c340018032) (w 0x78c2de84ef0602 0xc8c0ce40098002 0x42c014400b8642 0x9200bc0a70226)) (q (w 0x1540248073050a 0x5e00b82168037 0x161c174800b0011 0x78c2de84ef0602) (w 0x24c072400b8002 0x6dc17381fd002a 0x6940ed82170206 0x2401585110a4e))) (q (q (w 0x16ac19f849b084e 0x73c2c382cb0016 0x16e4277830100fa 0x134400081e30b7a) (w 0x149c19d80168017 0x3fc00d85110cba 0x9bc2588451014e 0x9c22a800d0342)) (q (w 0x158c2d885730446 0x16ac1ce866f0b0e 0x15dc2dc81e30b7a 0x684258400d81c6) (w 0x88c01380a708aa 0x7c00a858701ca 0x78c2de805f013e 0x1840548022802b)))) (q (q (q (w 0x54115853d0596 0x16e42b985110a4e 0x38c2bb85ab09a2 0x2c00683250056) (w 0x2e218800109a2 0x2c00084330011 0xf5c13480328013 0x13bc18085870182)) (q (w 0x106c0f185bd05d2 0x2401582990156 0x2c21980010016 0x600c84310002) (w 0x974176804d00c5 0x2c42c3829f0286 0x2e00285068013 0x974006c2ed0291))) (q (q (w 0xba42c3829f0286 0x4fa00ac0010162 0xbdc27781e905d2 0x42de85f50016) (w 0x13ba00bc5a1002a 0x168400082f7010a 0x200ac015002e 0x50c0424017817e)) (q (w 0xbd417e858709de 0x405885a1002a 0x1340388062802b 0x114061401b85a6) (w 0x161c18084ef0a2a 0x16f416980170036 0x1dc000801503c6 0x22a000c019002a))))) (q (q (q (q (w 0x6d40db83dd015e 0x16e408482350592 0x6d200ac5770ae6 0x72401f815d028e) (w 0x10c0728103034a 0x161c14f8015014e 0x109c2ed832b0aaa 0x18a423b846f08e2)) (q (w 0x407185ab0aee 0x1f42d080fb0b72 0x144429384d109de 0x12642ef84be802f) (w 0x16e407d80010bfa 0x168400b801b8b7a 0xdb200bc4d109de 0x6c41ee81990a4a))) (q (q (w 0xd410b401f83fa 0x10c072801f012e 0x11c41958015014e 0x38c29385770c52) (w 0xa7c04e82390a22 0x5607d85b90002 0x16ac2bb828d0bc5 0x400a858701c6)) (q (w 0x1f42d080fb0b72 0x6c00b84d109de 0x562d084d109de 0x149c2b980030039) (w 0x11c4195851101c6 0x15dc09885070426 0x7a42d080010622 0x24c04d814c8007)))) (q (q (q (w 0x38c008401781f2 0x5c28380f7063e 0x168426880030b0e 0xe742e74003802a) (w 0x16e4071831f0b56 0x5c28380f70002 0x134400a80030b7a 0x460c080038b42)) (q (w 0x144407081030349 0x73c2fe849b084e 0x1f406080110b7a 0x2ac2d084d109de) (w 0x25c0b140158006 0x66c193821700ba 0x44c0db81b3018a 0xec406081208037))) (q (q (w 0x6c0f984a5003b 0x19fc2e681c90736 0x141c07b80ab063e 0x15dc258828f002e) (w 0x7cc00e80208037 0x5c283831f0252 0x3dc33f81c90036 0x16f400080170a0e)) (q (w 0x134400180150022 0x142001c4310b42 0xa441e283b50766 0x5606e80428023) (w 0x92c0d2802f01f9 0x12c4053801500de 0x15dc2b185b10022 0x364027849703d6)))))) (q (q (w 0x109c156850701e2 0x126c21784d100fa 0x73c2dc839d07f6 0x400181e30b7a) (w 0x15dc07185ab0ae6 0x38c2d5401189de 0x13bc2dc80c9002b 0x161c00181e30b7a)) (q (w 0x462bb84d10022 0x1444003852705c5 0xa7c33783230642 0x1e00880030596) (w 0x46000814b0029 0x16e400181e30b7a 0x1e00385870aee 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14429167669),(1,1117015867319844917),(2,9150274158037068849183),(3,9150666042678207488040),(4,9150575970685727440936),(5,9150296713419406516277),(6,66498890040635479102267541),(7,1253428),(8,5030631857908846246929107463348264),(9,8191322758108398477447),(12,249),(27,1585335794820964381),(30,30528956027997586175893521),(35,116558702321757),(37,84122438541352),(45,1105972),(51,8892267488468435869836),(52,1085485721589112977),(53,7933045803284031463558),(58,8449595192839054729363),(59,1843241),(63,9150670553978846765269),(66,118761685491865),(67,12684001320),(71,14430150809),(78,139103053717710),(80,32038784983802034472189980),(81,8080520668436440973452),(85,16174686248),(86,127558517186695),(90,122060287959199),(96,16175145000),(99,69219120722233432773116110),(101,6936691930377139413132),(103,999919526551478429),(105,103366039478324),(107,1031448572636569773),(111,123709487816857),(112,1044931881714614312),(116,139104395952301),(118,17181171869),(122,1085495064686297128),(128,91270539190406),(131,1466420),(134,139098758094900),(136,123709353566248),(138,8449581681490282053765),(140,426024),(141,16643424286),(142,16979755060),(146,1153054010859249877),(147,9060122664),(153,139100033376296),(154,1531292598487392285),(157,16174489640),(158,1450024),(159,139102986403999),(161,14564368408),(185,139098758209588),(186,117110606028852),(189,104466222629009),(192,2072817),(195,1876020),(197,16174776479),(202,1859774),(212,8449599696438547390597),(213,9335178527112722612397),(241,2072801),(251,1720435537103675423),(253,12819202207),(256,105016045330589),(259,123709487833241),(263,8412724226536854765700),(267,9798992004),(268,4612100382582011887636),(291,11695713173775615361090),(300,122060220833945),(314,120411020517535),(321,132506722255023),(351,3547423),(374,990910679573217413),(377,1458335),(394,14295474228),(433,562996686692261908),(458,12685000861),(463,4612140935322375135264),(512,30528956037008634526957641),(528,68916815471344631917691028),(531,3547445),(536,136349642825769),(537,16175079581),(539,3547433),(541,118761685926095),(544,139099832049809),(582,1139547059999383758),(585,136354073264332),(590,14496768021),(620,8892253978219175354504),(641,12752224401),(648,1368104),(650,1116979029519540358),(670,172),(677,2072765),(682,102762421323924269040902169),(690,1531277205727518788),(718,132506990715044),(723,1409183),(727,84122572824711),(739,3579091739247865233428),(745,3383679),(749,3416405),(752,3449173),(756,1117015317564457119),(761,136349240836228),(766,1711436584387518493),(773,122060220809351),(816,86321931624581),(824,1458311),(831,4612122918172804513823),(837,12987070831177568526368),(838,118761685926023),(844,4612172460519766794272),(853,1728702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2668260,get4 s2668260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2668260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x4e077801300d5 0x2d2003c431000d 0x106c0924015864a 0x161a00bc003000e) (w 0x12542f08017026a 0x13bc0e7800107f2 0x78c2de80070866 0xa7c21d40038006)) (q (w 0x2404e80b10286 0x4ca003c0030b0e 0xc0028507027a 0x31a003c577000e) (w 0xa7c21d8275013a 0x5e03a82168013 0xb0c04e832d0352 0x50c14f868d0876))) (q (q (w 0x161c0a180090162 0x1082004c0030162 0x10ec13a809d001a 0x360588143053e) (w 0x34176820f0569 0x2412c843b013a 0x2c42c3829f0286 0x99c2f440098006)) (q (w 0x140c104801301ae 0x14f409581e70356 0xbcc1ed81ff032a 0x141c0ff86ab036e) (w 0x362bb8003000a 0xc7c29e84410a0d 0x16ac01e84010962 0xa340008009001a)))) (q (q (q (w 0x1c2bb85b90b42 0x2fc044804a800f 0xc05881430186 0x16f400885b88013) (w 0x1c2bb80090b0e 0x3604780028013 0x342c3808306c5 0x462de84ef039e)) (q (w 0x4200dc0990229 0x4442c34007800e 0x15dc1038507000a 0x1e00380770006) (w 0x1a3403f801b002d 0x4614f80b10286 0x69200bc48d01d1 0x17f424d8427093a))) (q (q (w 0xc05881430b42 0x41400b85bd039e 0x50c008843b0b56 0x4ec27780b1053e) (w 0x46001853d000e 0x16742d581050431 0x16f40e4815f02b2 0x1428381810316)) (q (w 0x14f400885870106 0x13bc00180010276 0x2a008c577000e 0x161c00182d3002a) (w 0x1c008841b024a 0x4ec00140078aee 0x460f4817a8017 0x562f480cf0925))))) (q (q (q (q (w 0x5e2d786610be5 0x17a2004c00b0011 0x4fc00880130626 0x10740cc814503ca) (w 0x7fc17985a70d56 0x14283800701da 0x15dc00182cf0b0e 0x2e0038003010a)) (q (w 0x182c02b85150145 0x54151820103f6 0x32a008c5e90926 0x2ec0338017072a) (w 0x4426c829d00b2 0xe52008c0690322 0xd0c1bc818b0506 0x44258803d0b56))) (q (q (w 0xc00082cf0b0e 0x1c00485a10aee 0xc00380850016 0x161c00280028003) (w 0x15dc0008507001a 0x406f80068003 0x642ca80190006 0x2b41ee86708003)) (q (w 0x2ac07a80e10202 0x7da001c5110182 0x40c34005863e 0x2600081d0800f) (w 0x432005c001020d 0x408d400d8002 0x4e000811c8023 0x28200ac00101a5)))) (q (q (q (w 0x40b940178002 0x7600081748037 0x3a00fc0010629 0x402d400f8002) (w 0x8e00081268043 0x462012c001010d 0x5410b40018002 0x3410b4015803a)) (q (w 0x9400a400d8036 0x16e200dc00b0046 0x161c34c839d0006 0x4400d80f7063e) (w 0x16f42d5800f09a2 0x91a001c0070b42 0x5c0048005076e 0x171c05980e68013))) (q (q (w 0xc7c07b81f5037e 0xd2405b81368037 0x171c0b28167068e 0x5c00480050aca) (w 0xafc2ed85d30036 0x11dc237846d086e 0x1a64345867f0742 0x35400f858705ea)) (q (w 0xc7c1cf85b10ac6 0x16ac00784d101ee 0x15542bb4005800e 0x176c01080150b0e) (w 0xdc33f846f0392 0x3dc00284ef05fa 0x16f400180110016 0x13442ca85a10b56)))))) (q (q (w 0x32001c007001e 0x171a002c00b0ce2 0x19c400a8587008e 0x3dc18f807b000a) (w 0x152c008800b0026 0x3c2d084d10006 0x1dc00040038032 0x6)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h58 h59 h63 h64 h75 h80 h81 h91 h96 h100 h115 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u60 := (R u63 (R u59 (R u57 Z3000 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2668260 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z1587 96),(R Z3205 u122 122),(R (R u1 Z18 1) u5 5)⟩,⟨Z475,(R u101 Z2000 101),Z3826,Z475⟩,⟨(R u21 (R u1 Z836 1) 21),Z2348,Z3975,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u96 Z1217 96),(R u115 Z2680 115),Z4118,(R u96 Z1217 96)⟩⟩,⟨⟨(R u65 Z70 65),Z1724,Z3322,(R u65 Z70 65)⟩,⟨Z504,(R u121 Z2100 121),Z3882,Z504⟩,⟨(R u91 Z967 91),Z2409,Z4017,(R u91 Z967 91)⟩,⟨(R u28 Z1300 28),Z2771,(R Z4138 u60 60),(R u28 Z1300 28)⟩⟩,⟨⟨Z172,(R Z1842 u44 44),Z3568,Z172⟩,⟨(R (R Z615 u75 75) u92 92),Z2201,(R Z3928 u100 100),(R (R Z615 u75 75) u92 92)⟩,⟨(R Z1041 u92 92),(R Z2487 u80 80),Z4039,(R Z1041 u92 92)⟩,⟨(R u85 Z1481 85),(R Z2856 u127 127),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z293,(R u101 Z1932 101),Z3670,Z293⟩,⟨(R Z721 u80 80),(R u101 Z2311 101),Z3950,(R Z721 u80 80)⟩,⟨(R u85 Z1112 85),(R u115 Z2630 115),Z4094,(R u85 Z1112 85)⟩,⟨(R u96 Z1538 96),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R Z3210 u122 122),(R u65 Z25 65)⟩,⟨Z489,Z2019,Z3854,Z489⟩,⟨Z921,Z2366,Z3979,Z921⟩,⟨(R u96 Z1222 96),Z2688,Z4122,(R u96 Z1222 96)⟩⟩,⟨⟨(R u65 Z115 65),Z1732,Z3385,(R u65 Z115 65)⟩,⟨Z509,Z2112,(R Z3906 u100 100),Z509⟩,⟨(R u115 Z972 115),Z2426,Z4023,(R u115 Z972 115)⟩,⟨(R (R Z1337 u92 92) u122 122),Z2794,Z4144,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨Z179,(R u101 Z1889 101),Z3587,Z179⟩,⟨Z622,(R (R Z2222 u75 75) u123 123),Z3932,Z622⟩,⟨(R u85 Z1064 85),Z2560,Z4044,(R u85 Z1064 85)⟩,⟨Z1500,(R Z2885 u64 64),Z1500,Z1500⟩⟩,⟨⟨Z335,(R u101 Z1937 101),Z3713,Z335⟩,⟨Z748,Z2329,Z3955,Z748⟩,⟨(R u85 Z1156 85),(R (R u115 Z2642 115) u123 123),(R Z4103 u100 100),(R u85 Z1156 85)⟩,⟨(R u96 Z1542 96),(R (R (R Z3102 u92 92) u122 122) u123 123),(R u96 Z1542 96),(R u96 Z1542 96)⟩⟩⟩,⟨⟨⟨Z35,(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u96 Z3303 96),Z35⟩,⟨Z496,Z2030,Z3874,Z496⟩,⟨Z925,Z2374,Z3995,Z925⟩,⟨(R u96 Z1228 96),(R u37 (R u21 Z2716 21) 37),(R Z4128 u43 43),(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1760 u100 100),Z3467,(R u65 Z127 65)⟩,⟨Z565,(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z3915 u60 60),Z565⟩,⟨(R u28 Z1000 28),(R (R Z2456 u44 44) u64 64),Z4028,(R u28 Z1000 28)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z2806,(R Z4156 u60 60),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩⟩,⟨⟨Z261,(R u101 Z1894 101),Z3620,Z261⟩,⟨Z651,Z2255,(R Z3937 u60 60),Z651⟩,⟨Z1076,(R Z2567 u58 58),Z4048,Z1076⟩,⟨(R Z1521 u32 32),Z2907,(R Z1521 u32 32),(R Z1521 u32 32)⟩⟩,⟨⟨(R Z403 u80 80),(R u101 Z1986 101),Z3760,(R Z403 u80 80)⟩,⟨Z778,Z2335,Z3959,Z778⟩,⟨(R u85 Z1167 85),Z2659,(R Z4108 u100 100),(R u85 Z1167 85)⟩,⟨Z1546,(R Z3155 u127 127),Z1546,Z1546⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 (R u65 Z1703 65) 101),(R u96 Z3309 96),(R u65 Z65 65)⟩,⟨Z500,Z2051,Z3878,Z500⟩,⟨Z929,Z2382,Z4006,Z929⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u101 (R u85 Z2746 85) 101),Z4133,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z158,(R u115 Z1808 115),Z3517,Z158⟩,⟨(R Z587 u44 44),(R Z2167 u122 122),Z3920,(R Z587 u44 44)⟩,⟨(R Z1036 u92 92),(R (R Z2461 u44 44) u64 64),Z4032,(R Z1036 u92 92)⟩,⟨(R u28 Z1408 28),(R u115 Z2838 115),(R Z4162 u60 60),(R u28 Z1408 28)⟩⟩,⟨⟨Z288,(R u101 Z1901 101),Z3658,Z288⟩,⟨Z697,Z2265,Z3943,Z697⟩,⟨(R u85 Z1107 85),(R Z2589 u122 122),Z4086,(R u85 Z1107 85)⟩,⟨Z1532,(R u121 Z2939 121),Z1532,Z1532⟩⟩,⟨⟨(R Z455 u75 75),(R u101 Z1996 101),Z3776,(R Z455 u75 75)⟩,⟨Z786,Z2343,(R Z3969 u100 100),Z786⟩,⟨Z1201,(R u115 Z2674 115),(R Z4112 u100 100),Z1201⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u91 Z1596 91),(R Z3206 u122 122),(R u65 Z19 65)⟩,⟨Z478,Z2009,Z3827,Z478⟩,⟨Z883,Z2356,Z3976,Z883⟩,⟨Z1218,(R u115 Z2682 115),Z4119,Z1218⟩⟩,⟨⟨(R u65 Z71 65),Z1726,Z3331,(R u65 Z71 65)⟩,⟨Z505,(R u121 Z2102 121),Z3895,Z505⟩,⟨(R u115 Z969 115),Z2413,Z4020,(R u115 Z969 115)⟩,⟨Z1305,Z2790,Z4139,Z1305⟩⟩,⟨⟨Z173,(R Z1843 u44 44),Z3570,Z173⟩,⟨(R (R (R Z616 u75 75) u80 80) u92 92),(R (R Z2219 u75 75) u123 123),Z3929,(R (R (R Z616 u75 75) u80 80) u92 92)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 (R u115 Z2516 115) 121),(R Z4040 u43 43),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u85 Z1488 85),Z2859,(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨(R Z323 u5 5),(R u101 Z1933 101),Z3708,(R Z323 u5 5)⟩,⟨(R Z723 u80 80),(R u101 Z2316 101),(R Z3951 u43 43),(R Z723 u80 80)⟩,⟨Z1128,(R u115 Z2636 115),(R Z4097 u60 60),Z1128⟩,⟨(R u96 Z1539 96),Z3095,(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 (R Z1654 u92 92) 96),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R u65 Z27 65)⟩,⟨Z491,Z2025,Z3861,Z491⟩,⟨Z922,Z2370,Z3981,Z922⟩,⟨(R u96 Z1223 96),Z2691,(R Z4124 u43 43),(R u96 Z1223 96)⟩⟩,⟨⟨(R u65 Z117 65),Z1755,Z3433,(R u65 Z117 65)⟩,⟨Z510,Z2117,Z3907,Z510⟩,⟨(R u115 (R u91 Z980 91) 115),(R Z2429 u127 127),(R Z4024 u43 43),(R u115 (R u91 Z980 91) 115)⟩,⟨(R (R Z1338 u92 92) u122 122),Z2797,(R Z4145 u60 60),(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨Z181,(R u101 Z1890 101),Z3598,Z181⟩,⟨Z645,Z2250,Z3934,Z645⟩,⟨(R u85 Z1068 85),(R (R Z2562 u49 49) u58 58),Z4045,(R u85 Z1068 85)⟩,⟨Z1507,Z2892,Z1507,Z1507⟩⟩,⟨⟨(R Z349 u69 69),(R u101 Z1941 101),Z3756,(R Z349 u69 69)⟩,⟨(R (R Z771 u75 75) u80 80),Z2330,Z3956,(R (R Z771 u75 75) u80 80)⟩,⟨(R u85 Z1157 85),(R (R u115 Z2644 115) u123 123),(R (R Z4104 u43 43) u100 100),(R u85 Z1157 85)⟩,⟨Z1543,(R (R Z3103 u92 92) u123 123),Z1543,Z1543⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u37 (R u1 Z1672 1) 37),(R u96 Z3305 96),(R u65 Z62 65)⟩,⟨Z497,Z2031,Z3875,Z497⟩,⟨Z926,Z2375,(R Z3997 u43 43),Z926⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u101 (R u85 Z2736 85) 101),(R Z4129 u43 43),(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1761 u100 100),Z3512,(R u65 Z130 65)⟩,⟨(R u28 Z568 28),(R (R Z2143 u44 44) u58 58),Z3916,(R u28 Z568 28)⟩,⟨(R u28 Z1006 28),(R Z2457 u44 44),Z4029,(R u28 Z1006 28)⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R u63 Z2814 63),(R Z4157 u60 60),(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z262,(R u101 Z1895 101),Z3645,Z262⟩,⟨(R Z670 u69 69),Z2256,Z3938,(R Z670 u69 69)⟩,⟨(R u21 Z1077 21),Z2573,Z4081,(R u21 Z1077 21)⟩,⟨(R u96 Z1527 96),Z2908,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨(R Z405 u80 80),(R u101 Z1987 101),Z3762,(R Z405 u80 80)⟩,⟨Z779,Z2340,Z3961,Z779⟩,⟨(R u85 Z1168 85),Z2660,(R Z4109 u100 100),(R u85 Z1168 85)⟩,⟨Z1553,Z3158,Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u101 (R u65 Z1704 65) 101),(R u96 Z3310 96),(R u65 Z67 65)⟩,⟨Z501,Z2052,Z3879,Z501⟩,⟨(R Z930 u81 81),(R u63 Z2385 63),Z4009,(R Z930 u81 81)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2753,Z4135,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨Z159,(R u115 Z1811 115),Z3524,Z159⟩,⟨Z606,(R Z2168 u122 122),Z3922,Z606⟩,⟨(R Z1037 u92 92),Z2478,Z4036,(R Z1037 u92 92)⟩,⟨(R (R (R u28 (R Z1416 u27 27) 28) u32 32) u60 60),(R u115 Z2839 115),Z4163,(R (R (R u28 (R Z1416 u27 27) 28) u32 32) u60 60)⟩⟩,⟨⟨Z289,(R u101 (R Z1904 u69 69) 101),Z3663,Z289⟩,⟨(R Z718 u80 80),Z2268,Z3944,(R Z718 u80 80)⟩,⟨(R u85 Z1108 85),(R Z2591 u122 122),Z4087,(R u85 Z1108 85)⟩,⟨Z1533,(R u121 Z2941 121),Z1533,Z1533⟩⟩,⟨⟨Z459,(R u101 Z1997 101),Z3778,Z459⟩,⟨Z790,Z2344,Z3970,Z790⟩,⟨(R Z1203 u32 32),(R u115 Z2675 115),(R Z4114 u43 43),(R Z1203 u32 32)⟩,⟨(R u96 Z1582 96),(R (R Z3182 u61 61) u64 64),(R u96 Z1582 96),(R u96 Z1582 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1636 96),(R Z3207 u122 122),(R u65 Z21 65)⟩,⟨Z486,Z2011,Z3829,Z486⟩,⟨Z898,Z2361,Z3977,Z898⟩,⟨(R u96 Z1219 96),Z2684,Z4120,(R u96 Z1219 96)⟩⟩,⟨⟨(R u1 Z92 1),Z1727,Z3333,(R u1 Z92 1)⟩,⟨Z506,(R u121 Z2106 121),Z3900,Z506⟩,⟨(R u91 Z970 91),Z2415,Z4021,(R u91 Z970 91)⟩,⟨(R (R Z1313 u25 25) u58 58),Z2791,Z4142,(R (R Z1313 u25 25) u58 58)⟩⟩,⟨⟨Z175,(R Z1844 u44 44),Z3582,Z175⟩,⟨(R (R Z617 u80 80) u92 92),(R (R Z2220 u75 75) u123 123),(R Z3930 u43 43),(R (R Z617 u80 80) u92 92)⟩,⟨(R u85 Z1060 85),Z2541,Z4041,(R u85 Z1060 85)⟩,⟨(R u85 Z1490 85),(R Z2880 u64 64),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨Z333,(R u101 Z1934 101),Z3710,Z333⟩,⟨Z724,(R u101 Z2317 101),Z3952,Z724⟩,⟨(R u21 Z1133 21),(R u115 Z2639 115),(R Z4098 u60 60),(R u21 Z1133 21)⟩,⟨(R u96 Z1540 96),(R (R (R Z3100 u92 92) u122 122) u123 123),(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 (R (R Z1655 u80 80) u92 92) 96),Z3301,(R u65 Z32 65)⟩,⟨Z492,Z2028,Z3866,Z492⟩,⟨Z923,Z2372,Z3983,Z923⟩,⟨(R u96 Z1225 96),(R Z2699 u100 100),(R Z4125 u43 43),(R u96 Z1225 96)⟩⟩,⟨⟨(R u65 Z118 65),Z1756,Z3439,(R u65 Z118 65)⟩,⟨Z513,(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z3908 u43 43),Z513⟩,⟨(R u115 (R u91 Z982 91) 115),(R Z2432 u127 127),Z4025,(R u115 (R u91 Z982 91) 115)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2802,Z4146,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨(R Z190 u100 100),(R u101 Z1891 101),Z3604,(R Z190 u100 100)⟩,⟨Z647,Z2252,Z3935,Z647⟩,⟨(R u85 Z1073 85),(R (R Z2563 u49 49) u58 58),Z4046,(R u85 Z1073 85)⟩,⟨Z1518,Z2900,Z1518,Z1518⟩⟩,⟨⟨(R Z352 u69 69),(R u37 Z1959 37),Z3758,(R Z352 u69 69)⟩,⟨(R (R Z773 u75 75) u80 80),Z2332,Z3957,(R (R Z773 u75 75) u80 80)⟩,⟨(R u85 Z1159 85),(R (R u115 Z2646 115) u123 123),(R Z4105 u100 100),(R u85 Z1159 85)⟩,⟨Z1544,(R u121 Z3137 121),Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 (R u65 Z1692 65) 101),(R u96 Z3306 96),(R u65 Z63 65)⟩,⟨Z498,Z2045,Z3876,Z498⟩,⟨Z927,Z2376,Z3999,Z927⟩,⟨(R u121 Z1268 121),(R u101 (R u85 Z2742 85) 101),(R (R Z4130 u43 43) u60 60),(R u121 Z1268 121)⟩⟩,⟨⟨(R Z139 u75 75),Z1765,Z3514,(R Z139 u75 75)⟩,⟨(R u28 Z577 28),(R Z2164 u122 122),Z3918,(R u28 Z577 28)⟩,⟨(R u28 Z1007 28),(R (R Z2458 u44 44) u64 64),Z4030,(R u28 Z1007 28)⟩,⟨(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R u63 Z2815 63),Z4158,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z284,(R u101 Z1896 101),Z3653,Z284⟩,⟨Z671,Z2259,Z3940,Z671⟩,⟨(R u85 Z1103 85),Z2586,Z4082,(R u85 Z1103 85)⟩,⟨(R u96 Z1529 96),Z2909,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨(R u65 Z440 65),(R u101 Z1988 101),Z3763,(R u65 Z440 65)⟩,⟨Z781,Z2341,Z3963,Z781⟩,⟨(R u85 Z1170 85),Z2663,(R Z4110 u100 100),(R u85 Z1170 85)⟩,⟨(R u63 Z1569 63),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1712,(R Z3311 u127 127),(R u65 Z68 65)⟩,⟨Z502,Z2053,Z3880,Z502⟩,⟨(R Z932 u81 81),(R u63 Z2390 63),(R Z4011 u60 60),(R Z932 u81 81)⟩,⟨Z1288,Z2764,Z4136,Z1288⟩⟩,⟨⟨Z160,(R Z1813 u100 100),Z3546,Z160⟩,⟨(R (R (R Z612 u75 75) u80 80) u92 92),(R Z2169 u122 122),Z3923,(R (R (R Z612 u75 75) u80 80) u92 92)⟩,⟨Z1038,(R Z2484 u80 80),Z4037,Z1038⟩,⟨(R (R (R u28 Z1420 28) u32 32) u60 60),Z2842,(R Z4165 u60 60),(R (R (R u28 Z1420 28) u32 32) u60 60)⟩⟩,⟨⟨Z290,Z1905,Z3665,Z290⟩,⟨(R Z719 u80 80),(R Z2271 u100 100),Z3948,(R Z719 u80 80)⟩,⟨(R u85 Z1109 85),(R Z2592 u122 122),Z4088,(R u85 Z1109 85)⟩,⟨Z1536,(R u121 Z2943 121),Z1536,Z1536⟩⟩,⟨⟨Z471,(R u101 Z1998 101),Z3780,Z471⟩,⟨Z792,Z2345,(R Z3971 u43 43),Z792⟩,⟨(R u96 Z1213 96),(R u115 Z2677 115),Z4115,(R u96 Z1213 96)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z3183 u58 58) u61 61),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u96 Z1647 96),(R Z3209 u122 122),(R u65 Z23 65)⟩,⟨Z488,Z2017,Z3830,Z488⟩,⟨Z920,Z2362,(R Z3978 u60 60),Z920⟩,⟨Z1221,Z2686,(R Z4121 u60 60),Z1221⟩⟩,⟨⟨(R u1 Z99 1),Z1728,Z3339,(R u1 Z99 1)⟩,⟨Z507,(R u121 Z2109 121),Z3901,Z507⟩,⟨(R u115 (R u91 Z971 91) 115),Z2421,(R Z4022 u100 100),(R u115 (R u91 Z971 91) 115)⟩,⟨(R (R Z1336 u92 92) u122 122),Z2792,Z4143,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z178,(R u37 (R Z1888 u5 5) 37),Z3586,Z178⟩,⟨Z621,(R (R Z2221 u75 75) u123 123),Z3931,Z621⟩,⟨(R u85 Z1062 85),Z2553,Z4042,(R u85 Z1062 85)⟩,⟨(R u85 Z1493 85),(R Z2884 u64 64),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨Z334,(R u101 Z1936 101),Z3712,Z334⟩,⟨Z747,(R u101 Z2322 101),Z3953,Z747⟩,⟨(R u21 Z1142 21),(R (R u115 Z2641 115) u123 123),Z4100,(R u21 Z1142 21)⟩,⟨(R u96 Z1541 96),(R (R (R Z3101 u92 92) u122 122) u123 123),(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u96 (R (R Z1657 u80 80) u92 92) 96),Z3302,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z495,Z2029,Z3868,Z495⟩,⟨Z924,Z2373,(R Z3993 u100 100),Z924⟩,⟨(R u96 Z1226 96),(R u37 (R u21 Z2710 21) 37),(R Z4127 u43 43),(R u96 Z1226 96)⟩⟩,⟨⟨(R u65 Z126 65),Z1758,Z3458,(R u65 Z126 65)⟩,⟨Z517,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3913,Z517⟩,⟨Z989,Z2435,Z4026,Z989⟩,⟨(R u91 Z1378 91),Z2803,Z4155,(R u91 Z1378 91)⟩⟩,⟨⟨Z247,(R u101 Z1892 101),Z3613,Z247⟩,⟨Z648,Z2253,Z3936,Z648⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z2565 u49 49) u58 58),(R Z4047 u60 60),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1519,Z2902,Z1519,Z1519⟩⟩,⟨⟨(R Z400 u80 80),(R u37 Z1970 37),Z3759,(R Z400 u80 80)⟩,⟨(R (R Z775 u75 75) u80 80),Z2333,(R Z3958 u60 60),(R (R Z775 u75 75) u80 80)⟩,⟨(R u85 Z1166 85),Z2647,(R Z4106 u100 100),(R u85 Z1166 85)⟩,⟨Z1545,(R u121 Z3138 121),Z1545,Z1545⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 (R u65 Z1698 65) 101),(R u96 Z3308 96),(R u65 Z64 65)⟩,⟨Z499,Z2047,Z3877,Z499⟩,⟨Z928,Z2377,Z4001,Z928⟩,⟨(R u121 Z1271 121),(R u101 (R u85 Z2745 85) 101),(R Z4131 u43 43),(R u121 Z1271 121)⟩⟩,⟨⟨Z141,(R (R Z1791 u43 43) u51 51),Z3515,Z141⟩,⟨(R u28 Z579 28),(R Z2166 u122 122),Z3919,(R u28 Z579 28)⟩,⟨Z1012,(R (R Z2460 u44 44) u64 64),(R Z4031 u60 60),Z1012⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R u63 Z2826 63),Z4159,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z287,(R u101 Z1898 101),Z3654,Z287⟩,⟨Z694,Z2262,Z3941,Z694⟩,⟨(R u85 Z1106 85),(R Z2588 u122 122),(R Z4084 u43 43),(R u85 Z1106 85)⟩,⟨(R u96 Z1530 96),Z2911,(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩,⟨⟨(R u65 Z441 65),(R u101 Z1995 101),Z3764,(R u65 Z441 65)⟩,⟨Z784,Z2342,Z3964,Z784⟩,⟨Z1182,Z2666,(R (R Z4111 u60 60) u100 100),Z1182⟩,⟨(R u63 Z1573 63),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1723,Z3321,(R u65 Z69 65)⟩,⟨Z503,(R u121 Z2093 121),Z3881,Z503⟩,⟨Z936,(R u63 Z2392 63),Z4013,Z936⟩,⟨(R u28 Z1299 28),Z2770,Z4137,(R u28 Z1299 28)⟩⟩,⟨⟨Z161,(R Z1839 u44 44),Z3566,Z161⟩,⟨(R (R (R Z614 u75 75) u80 80) u92 92),Z2198,Z3927,(R (R (R Z614 u75 75) u80 80) u92 92)⟩,⟨(R Z1040 u92 92),(R Z2486 u80 80),(R Z4038 u100 100),(R Z1040 u92 92)⟩,⟨(R u21 Z1455 21),(R u115 Z2851 115),(R u21 Z1455 21),(R u21 Z1455 21)⟩⟩,⟨⟨Z291,(R u37 Z1911 37),Z3668,Z291⟩,⟨(R Z720 u80 80),(R u101 Z2304 101),(R Z3949 u100 100),(R Z720 u80 80)⟩,⟨(R u85 Z1111 85),(R u115 Z2627 115),Z4093,(R u85 Z1111 85)⟩,⟨(R u96 Z1537 96),(R u121 Z2944 121),(R u96 Z1537 96),(R u96 Z1537 96)⟩⟩,⟨⟨Z472,(R u101 Z1999 101),Z3782,Z472⟩,⟨Z795,Z2346,Z3973,Z795⟩,⟨(R u96 Z1216 96),(R u115 Z2678 115),Z4116,(R u96 Z1216 96)⟩,⟨(R u96 (R u91 Z1585 91) 96),(R (R Z3184 u58 58) u64 64),(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
