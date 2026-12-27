import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2752319 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1368103) (lf 62128917192721) (lf 3522881)) (node (lf 86321394720901) (lf 8781505959783715618958) (lf 53332555702301) (lf 9664225296)) (node (lf 7822122132367603810436) (lf 8389107771) (lf 62129454227497) (lf 14228414548)) (node (lf 86322065875085) (lf 1035941177349128326) (lf 2056415) (lf 14362083414))) (node (node (lf 4630683653) (lf 10920940892388331929608) (lf 119311307530389) (lf 3473749)) (node (lf 7674566190327676371080) (lf 1466515) (lf 122610245099679) (lf 13087473688)) (node (lf 10268893319) (lf 4228341791) (lf 62129722662989) (lf 98967321215016)) (node (lf 10551960982613777367054) (lf 1695939) (lf 3416479) (lf 15301738596))) (node (node (lf 11208302727) (lf 1925295) (lf 122609976631495) (lf 3424613)) (node (lf 15944596496403) (lf 12416606359) (lf 59930162274341) (lf 13087506460)) (node (lf 153933305790472) (lf 565315) (lf 16040714415) (lf 12080382004)) (node (lf 88521223381137) (lf 14832738501) (lf 3473689) (lf 88521223381137))) (node (node (lf 22541666230281) (lf 12684992653) (lf 14832853203) (lf 3252619)) (node (lf 99516071190675) (lf 1515673) (lf 128108608413863) (lf 116558836432926)) (node (lf 17044376608787) (lf 125907840311429) (lf 843863) (lf 15436636262)) (node (lf 55528894341157) (lf 14966972615) (lf 3309867) (lf 55528894341157)))) (node (node (node (lf 1597573) (lf 11342766215) (lf 14295916691) (lf 3408201)) (node (lf 918828891648401540) (lf 3288703017) (lf 121510733455517) (lf 125353990062096)) (node (lf 47830433718291) (lf 8389107765) (lf 128108608659625) (lf 1335392)) (node (lf 121508719763613) (lf 5436399625) (lf 1827007) (lf 15772336214))) (node (node (lf 11074117765) (lf 6789194545579406164104) (lf 990910679573217428) (lf 3408215)) (node (lf 7674638256168252833928) (lf 169328817643556) (lf 14967038111) (lf 125354526933016)) (node (lf 118208171532435) (lf 1564859) (lf 68726792429613) (lf 117659019165736)) (node (lf 105014032031895) (lf 1925339) (lf 3547567) (lf 15435956326))) (node (node (lf 11208417415) (lf 1417261) (lf 999917878962176150) (lf 3359079)) (node (lf 15944596496389) (lf 12013854871) (lf 13134568226422339960868) (lf 125354795368476)) (node (lf 119307280507029) (lf 1728707) (lf 13577312605488510992464) (lf 15772057652)) (node (lf 303139) (lf 14832738445) (lf 3359007) (lf 303139))) (node (node (lf 84122371432583) (lf 4228259887) (lf 16846151899) (lf 3219847)) (node (lf 117110136283283) (lf 12416524441) (lf 1071984270166999206) (lf 126454441230366)) (node (lf 87421711769747) (lf 1026937276495052932) (lf 1777849) (lf 917571)) (node (lf 88255274414894044026257412) (lf 14966972559) (lf 3424565) (lf 88255274414894044026257412)))) (node (node (node (lf 1335443) (lf 15503515783) (lf 8043744303020015894674) (lf 3539273)) (node (lf 113811198828687) (lf 62125695639569) (lf 1826911) (lf 9664692240)) (node (lf 47830836371463) (lf 33538661785629) (lf 893035) (lf 15436374118)) (node (lf 8117288054694580748428) (lf 1477237857751449608) (lf 3162371) (lf 15435874400))) (node (node (lf 13221798021) (lf 8560118009301034107016) (lf 1761367) (lf 3408225)) (node (lf 10403094675) (lf 103916265447589) (lf 1585320401457348688) (lf 10201464856)) (node (lf 14429642887) (lf 1564831) (lf 130307833036972) (lf 11275165736)) (node (lf 8191075032088930599054) (lf 6241787981) (lf 3293453) (lf 1015915))) (node (node (lf 1122313) (lf 7315234829) (lf 14564384981) (lf 3285391)) (node (lf 46730922074117) (lf 101167016493206) (lf 1044961022799544484) (lf 10469900316)) (node (lf 119307280507017) (lf 6778626117) (lf 13577312604388730732592) (lf 14228676692)) (node (lf 1466531) (lf 7449747535) (lf 3227943) (lf 1466531))) (node (node (lf 92918464454789) (lf 4228243471) (lf 53332555817045) (lf 3441021)) (node (lf 99516071190661) (lf 12685107379) (lf 1908841) (lf 11274616867)) (node (lf 120407060603027) (lf 6912925767) (lf 16846119099) (lf 117661971955796)) (node (lf 99517145063557) (lf 6510223439) (lf 3391803) (lf 99517145063557)))) (node (node (node (lf 1409359877) (lf 10920688686960707141640) (lf 186923151433748) (lf 3293515)) (node (lf 97316510998665) (lf 97318457409704) (lf 53332690001951) (lf 10939990040)) (node (lf 118207768879251) (lf 103915996946589) (lf 1925347) (lf 917539)) (node (lf 1302559) (lf 1695949) (lf 3260675) (lf 1015904))) (node (node (lf 4764917767) (lf 1417379) (lf 119311441748119) (lf 3514795)) (node (lf 14161207443) (lf 828761849185206420) (lf 193520556802128) (lf 10940022812)) (node (lf 1261021641035644936) (lf 175926021685296) (lf 13503516619794991923246) (lf 12080144436)) (node (lf 8191210140077751713934) (lf 7315496973) (lf 3277079) (lf 8191210140077751713934))) (node (node (lf 2751537159) (lf 15906250925) (lf 119311374647448) (lf 3457393)) (node (lf 83417800140907063963435012) (lf 12416622745) (lf 61029808136231) (lf 92369580261406)) (node (lf 7969822190145161576596) (lf 55531042086981) (lf 1859795) (lf 1597536)) (node (lf 55528357437477) (lf 14027448519) (lf 3506473) (lf 55528357437477))) (node (node (lf 756683911430455428) (lf 11745419407) (lf 53332555767885) (lf 3383707)) (node (lf 117108525670533) (lf 9224227824150620029082) (lf 7584161895) (lf 1597475)) (node (lf 51131384569877) (lf 118211393151111) (lf 208915598639164) (lf 14227955796)) (node (lf 125905692565637) (lf 62128917192781) (lf 3408193) (lf 125905692565637))))) (node (node (node (node (lf 1106053) (lf 10847144907794593103878) (lf 14027440332) (lf 3547567)) (node (lf 95117487743109) (lf 1450033) (lf 68725987057693) (lf 116557896908816)) (node (lf 7822230220957683957892) (lf 68723570860085) (lf 7047258153) (lf 14362001443)) (node (lf 103914386186381) (lf 1035945575395639430) (lf 2056383) (lf 125358687682646))) (node (node (lf 10000343173) (lf 10920940892388331913224) (lf 121510330785989) (lf 3490133)) (node (lf 7674638247921714299016) (lf 12550824083) (lf 14967070879) (lf 116558433779736)) (node (lf 118207768879239) (lf 4228243487) (lf 68727060930637) (lf 11274838056)) (node (lf 88521357582479) (lf 1794255) (lf 3449251) (lf 15301836900))) (node (node (lf 13355786375) (lf 1532067) (lf 118211661586583) (lf 3457381)) (node (lf 29138736029715) (lf 12819308711) (lf 1603340847951945796) (lf 116558702215196)) (node (lf 153933305774088) (lf 581699) (lf 1076488969238724782) (lf 125356405981236)) (node (lf 88521290514584) (lf 15906480325) (lf 3490073) (lf 88521290514584))) (node (node (lf 1677860873) (lf 15906349229) (lf 16846135515) (lf 3309943)) (node (lf 117108257235091) (lf 101716973658265) (lf 127008828350631) (lf 117658348077086)) (node (lf 32437673631771) (lf 125908377182341) (lf 25099550806) (lf 1925187)) (node (lf 55528894275589) (lf 16040714439) (lf 3326251) (lf 55528894275589)))) (node (node (node (lf 1204359) (lf 15503532199) (lf 14698602707) (lf 3424585)) (node (lf 87420906365063) (lf 7583703085) (lf 121510330736797) (lf 126453501706256)) (node (lf 17044108140551) (lf 4094009373) (lf 15638257833) (lf 15301640227)) (node (lf 103914386137229) (lf 1477237857751449668) (lf 16846282975) (lf 14362214486))) (node (node (lf 13221601413) (lf 8560118009301034123428) (lf 972894631594852500) (lf 3211615)) (node (lf 1543675923) (lf 169328817643540) (lf 14966972575) (lf 126454038577176)) (node (lf 14429642899) (lf 12819325087) (lf 110016382146554406048989228) (lf 11275075624)) (node (lf 105014031999119) (lf 1053962173398220994) (lf 3358983) (lf 15436054630))) (node (node (lf 13355901063) (lf 3288703013) (lf 972895731106496662) (lf 3244397)) (node (lf 29139004497941) (lf 12819161239) (lf 128108474179749) (lf 126454307012636)) (node (lf 88520954929289) (lf 1859779) (lf 13577312605488510992432) (lf 12080513076)) (node (lf 319523) (lf 15906480269) (lf 3522847) (lf 319523))) (node (node (lf 92918464454791) (lf 3288719375) (lf 14698569883) (lf 3375485)) (node (lf 86321931657349) (lf 1531963) (lf 1044962122311188646) (lf 15771877406)) (node (lf 102815008792731) (lf 1630279) (lf 15571026104) (lf 1597552)) (node (lf 99517413531813) (lf 16040714383) (lf 3473717) (lf 99517413531813)))) (node (node (node (lf 1597587) (lf 8486285992611741450374) (lf 1744981) (lf 3162443)) (node (lf 927837190414786694) (lf 7583703057) (lf 53332690034775) (lf 85772107743256)) (node (lf 10256777031044682629126) (lf 68723570810909) (lf 909419) (lf 1925155)) (node (lf 8117414157133615939732) (lf 1477237857751433224) (lf 3187075) (lf 876640))) (node (node (lf 7231862348606289805445) (lf 876589) (lf 52232641372183) (lf 3440993)) (node (lf 14161191059) (lf 103915996881045) (lf 193520556818524) (lf 10201563160)) (node (lf 7895918115861830975622) (lf 12819226783) (lf 1957999) (lf 15771959336)) (node (lf 8191210140627843104918) (lf 7315529805) (lf 3178773) (lf 1925244))) (node (node (lf 13745036271623) (lf 11879686309) (lf 119311441764505) (lf 3309935)) (node (lf 46732801155093) (lf 104465954029718) (lf 1062975421309026468) (lf 10469998620)) (node (lf 88520954912905) (lf 6778691653) (lf 2056419) (lf 14362001475)) (node (lf 1859747) (lf 5436465167) (lf 3408169) (lf 1859747))) (node (node (lf 92919001325701) (lf 11879702695) (lf 68725987057755) (lf 3473789)) (node (lf 117108257235077) (lf 12685107355) (lf 62129454243941) (lf 11275624488)) (node (lf 981886983818403986) (lf 5839052807) (lf 68726792364093) (lf 14227865684)) (node (lf 125906229469349) (lf 7583965263) (lf 3277119) (lf 125906229469349)))) (node (node (node (lf 4630585349) (lf 10920940892388331929636) (lf 186922681532436) (lf 3342667)) (node (lf 114908697043081) (lf 1482931) (lf 53332689936415) (lf 92369177608216)) (node (lf 87421443301511) (lf 103916332548268) (lf 2056427) (lf 1335408)) (node (lf 52228882915351) (lf 1679555) (lf 3293443) (lf 126459138850916))) (node (node (lf 4765048839) (lf 1532077) (lf 122610110881991) (lf 3539297)) (node (lf 14161240211) (lf 846776247694688404) (lf 15504023779) (lf 92369446043676)) (node (lf 1261021641035644936) (lf 21475344432) (lf 16040911055) (lf 13087703092)) (node (lf 88521357631641) (lf 14027432133) (lf 3375385) (lf 88521357631641))) (node (node (lf 22541666164741) (lf 12684992677) (lf 6376104027) (lf 3482023)) (node (lf 83418980732527781374738436) (lf 1515701) (lf 13208364209916567142438) (lf 98966650126366)) (node (lf 7969822186296669536392) (lf 97926681115943859833552900) (lf 1859763) (lf 15301640259)) (node (lf 29139809902597) (lf 14966989007) (lf 3522857) (lf 29139809902597))) (node (node (lf 756688309476966532) (lf 16040452263) (lf 68725987057749) (lf 83572547584016)) (node (lf 117110136348821) (lf 1548349) (lf 62129454243881) (lf 1335363)) (node (lf 10478164998020038606868) (lf 127007486173319) (lf 1711436585126035516) (lf 15772319828)) (node (lf 125906229436549) (lf 7584096337) (lf 3440961) (lf 125906229436549))))) (node (node (node (node (lf 1204357) (lf 11745435815) (lf 14430150867) (lf 3227973)) (node (lf 95118293082253) (lf 3288719401) (lf 68725718556749) (lf 117657408552976)) (node (lf 1237015) (lf 4094074925) (lf 7584161833) (lf 14362632278)) (node (lf 121506572230797) (lf 5436399685) (lf 1958111) (lf 126458199326806))) (node (node (lf 11074084997) (lf 101716705222823) (lf 117112149942421) (lf 3539285)) (node (lf 7674638256168252850316) (lf 1482805) (lf 14967038159) (lf 117657945423896)) (node (lf 14429659287) (lf 1432179320012783646) (lf 68727060930605) (lf 13087604776)) (node (lf 105014166282391) (lf 1925327) (lf 3482023) (lf 15435915366))) (node (node (lf 11208351879) (lf 1925307) (lf 122609976533143) (lf 3506533)) (node (lf 46730922074131) (lf 12416508055) (lf 1603340847951945764) (lf 117658213859356)) (node (lf 88520954929301) (lf 1614019) (lf 62129722695729) (lf 126455917625396)) (node (lf 88521290514576) (lf 13758931085) (lf 3522841) (lf 88521290514576))) (node (node (lf 2751602697) (lf 15906218125) (lf 14832853147) (lf 3449251)) (node (lf 99516339626131) (lf 12416622761) (lf 131407143297191) (lf 10603986974)) (node (lf 50029859676187) (lf 954875284410613892) (lf 1908953) (lf 1597547)) (node (lf 88253503491431971867082756) (lf 13893165199) (lf 3375413) (lf 88253503491431971867082756)))) (node (node (node (lf 1335431) (lf 127004935774343) (lf 14430134419) (lf 3457353)) (node (lf 96217938927759) (lf 3288670225) (lf 121510666338508) (lf 15771762704)) (node (lf 47830836387863) (lf 8389107757) (lf 15638241449) (lf 15302156388)) (node (lf 121508719730829) (lf 1477224662940811272) (lf 16846282943) (lf 14362312790))) (node (node (lf 11074183301) (lf 8560118005452542083208) (lf 990909030104334484) (lf 3318163)) (node (lf 1812111379) (lf 169328347742228) (lf 1004422578034032798) (lf 10201423896)) (node (lf 10671546503) (lf 12819226783) (lf 110016824868412175078228012) (lf 125355600674856)) (node (lf 122606218043535) (lf 1679437) (lf 3383707) (lf 917611))) (node (node (lf 13356032135) (lf 4094042157) (lf 999917878962077846) (lf 3309933)) (node (lf 46731190542357) (lf 104465954128038) (lf 1062977070778040516) (lf 10469859356)) (node (lf 101715631349911) (lf 1613893) (lf 13577312605488510795824) (lf 12080611380)) (node (lf 1351843) (lf 1695823) (lf 3227941) (lf 1351843))) (node (node (lf 92919001325703) (lf 4228243495) (lf 9224371956933029675162) (lf 3391869)) (node (lf 99516339658901) (lf 1414164371881811994) (lf 1071984270166769830) (lf 10604118046)) (node (lf 120407194837147) (lf 5839118407) (lf 2056411) (lf 1015875)) (node (lf 95119098552453) (lf 8781650092566125265038) (lf 3506485) (lf 95119098552453)))) (node (node (node (lf 873787397950718084) (lf 1384489) (lf 51132995510293) (lf 3195211)) (node (lf 927837191354310790) (lf 97318524493969) (lf 53332690034719) (lf 86871619387416)) (node (lf 87421443301523) (lf 68723570745373) (lf 1941739) (lf 1335403)) (node (lf 8117414155484147122316) (lf 876621) (lf 3227907) (lf 1925216))) (node (node (lf 1105927) (lf 10994736881380318609442) (lf 1540282755446259734) (lf 3473761)) (node (lf 10403111059) (lf 846777897163571364) (lf 1585320401457348688) (lf 86871887822876)) (node (lf 1253401) (lf 175926021685296) (lf 62129856897103) (lf 11275206696)) (node (lf 8191210140627843104910) (lf 6241755205) (lf 3277077) (lf 1015920))) (node (node (lf 22541666164743) (lf 12685025453) (lf 14564384921) (lf 3408241)) (node (lf 46732801187861) (lf 104465551376534) (lf 1062977070777794724) (lf 10603487262)) (node (lf 6789122479188201341064) (lf 5704818693) (lf 2056403) (lf 14362894422)) (node (lf 1351717) (lf 6375989319) (lf 3424553) (lf 1351717))) (node (node (lf 92919001391241) (lf 12819243183) (lf 53332555816989) (lf 3506557)) (node (lf 117110136316053) (lf 16845873339) (lf 7047274597) (lf 12080021539)) (node (lf 981886983952621714) (lf 6912794631) (lf 208915598770268) (lf 125358553464916)) (node (lf 125905424130181) (lf 62128917192783) (lf 3350935) (lf 125905424130181)))) (node (node (node (lf 2483134469) (lf 89464347790445215167578120) (lf 1531274456545656852) (lf 3391829)) (node (lf 114910844559501) (lf 12148170899) (lf 12913148743045081579550) (lf 98966247473176)) (node (lf 10671562903) (lf 103916332482716) (lf 1941613) (lf 1015843)) (node (lf 52231030431767) (lf 1794253) (lf 3326211) (lf 15301697636))) (node (node (lf 79187223900077411688054791) (lf 1925293) (lf 122610110881943) (lf 3375461)) (node (lf 7748434236364146507923) (lf 846777897163456660) (lf 8634112179769926238370) (lf 98966515908636)) (node (lf 153933305790484) (lf 21475328048) (lf 16040911023) (lf 116560312827956)) (node (lf 88521357631633) (lf 14832771277) (lf 3408153) (lf 88521357631633))) (node (node (lf 1677795333) (lf 11611185293) (lf 6376087579) (lf 3506545)) (node (lf 83418980840616371454885892) (lf 12416524441) (lf 128108608643271) (lf 10603749406)) (node (lf 7969822190145161576584) (lf 125908377247941) (lf 1728691) (lf 15302418532)) (node (lf 55528894308389) (lf 16040730831) (lf 3244331) (lf 55528894308389))) (node (node (lf 1155085) (lf 16040583343) (lf 53332555767837) (lf 92368640737296)) (node (lf 117110136283269) (lf 4094124085) (lf 7047274537) (lf 1597603)) (node (lf 10478164998020038557708) (lf 127008023044231) (lf 1711436585126035516) (lf 14227996756)) (node (lf 6641602578041397330052) (lf 6510223377) (lf 3473729) (lf 6641602578041397330052))))) (node (node (node (node (lf 1335429) (lf 127005338443943) (lf 14698586323) (lf 3375433)) (node (lf 112710479126669) (lf 7583703087) (lf 68725718556701) (lf 9664462864)) (node (lf 17044108140563) (lf 4094074909) (lf 15638257893) (lf 786467)) (node (lf 88521223348365) (lf 7047012421) (lf 1958079) (lf 14362173526))) (node (node (lf 13221568645) (lf 128104447385737) (lf 990910679573217476) (lf 3359063)) (node (lf 7674638256168252850312) (lf 33538661720085) (lf 122609976598687) (lf 10201333784)) (node (lf 10671546515) (lf 12819325087) (lf 68726792429645) (lf 116559507521576)) (node (lf 122606352326807) (lf 1794243) (lf 3514795) (lf 15772467302))) (node (node (lf 13355835527) (lf 1053944579064430754) (lf 999917878962176198) (lf 3539301)) (node (lf 46732801122323) (lf 12819259559) (lf 1603338648727093284) (lf 10469769244)) (node (lf 84122774184073) (lf 1630403) (lf 62129722499121) (lf 12080472116)) (node (lf 1335331) (lf 15906611405) (lf 3522845) (lf 1335331))) (node (node (lf 2751668233) (lf 3288719399) (lf 14967070931) (lf 3187075)) (node (lf 117108525670547) (lf 12416622745) (lf 1071984270166999238) (lf 125354929586206)) (node (lf 32437673615379) (lf 1026932878448541828) (lf 1908921) (lf 1925315)) (node (lf 88255274378863047984037892) (lf 16040845519) (lf 3391797) (lf 88255274378863047984037892)))) (node (node (node (lf 1597575) (lf 15503581351) (lf 14698569875) (lf 3490121)) (node (lf 113810124972175) (lf 7583703081) (lf 121510666272924) (lf 9664593936)) (node (lf 47830433718279) (lf 8389107741) (lf 128108541542568) (lf 15435874339)) (node (lf 6936696433977169445004) (lf 1477237857080344584) (lf 137454927200446) (lf 15301640288))) (node (node (lf 13221666949) (lf 8560118009301034123400) (lf 990910679573102740) (lf 3375457)) (node (lf 10134659219) (lf 1387141674136010772) (lf 53332690051153) (lf 15771828248)) (node (lf 14429708439) (lf 1564847) (lf 130307497500845) (lf 126455112319016)) (node (lf 7010483411371519295630) (lf 5436448837) (lf 3178765) (lf 1925232))) (node (node (lf 7305658333200028598407) (lf 7315267629) (lf 999917328870719638) (lf 3342701)) (node (lf 29138736029701) (lf 104465954128022) (lf 1062977070778040484) (lf 15771861020)) (node (lf 119307817394327) (lf 5704884293) (lf 13577312605488242360368) (lf 14227767363)) (node (lf 1368227) (lf 6376005711) (lf 3309861) (lf 1368227))) (node (node (lf 84122371432581) (lf 7449468967) (lf 1810525) (lf 3416479)) (node (lf 117108525703317) (lf 12819341499) (lf 1071983720075411622) (lf 10604216350)) (node (lf 102814874558611) (lf 6912860231) (lf 2056379) (lf 1597564)) (node (lf 125905692598437) (lf 1712209) (lf 3522869) (lf 125905692598437)))) (node (node (node (lf 1089541) (lf 26940786647049) (lf 186923151433796) (lf 3244363)) (node (lf 44533509398537) (lf 97318390276241) (lf 53332690001999) (lf 10200834072)) (node (lf 10268893331) (lf 103916399665309) (lf 1958123) (lf 1925283)) (node (lf 8117414157133615890572) (lf 12175328519692063703106) (lf 3252619) (lf 917600))) (node (node (lf 2617434119) (lf 1433773) (lf 119311441748167) (lf 3490145)) (node (lf 12013723795) (lf 846777897163571348) (lf 193520556818512) (lf 10469269532)) (node (lf 13745439023113) (lf 21475344444) (lf 62129856897071) (lf 11275305000)) (node (lf 8191210140627843072142) (lf 7315497029) (lf 3326229) (lf 8191210140627843072142))) (node (node (lf 1677795335) (lf 11879686285) (lf 14564368537) (lf 3441009)) (node (lf 46732801122309) (lf 12416622761) (lf 1892455) (lf 10940039198)) (node (lf 7969714099905612644488) (lf 6778560517) (lf 2056371) (lf 786499)) (node (lf 29140078370853) (lf 7449862223) (lf 3457321) (lf 29140078370853))) (node (node (lf 684626317392527492) (lf 12819226791) (lf 68725718605909) (lf 3539325)) (node (lf 99516339626117) (lf 16845889723) (lf 57731273498665) (lf 12080930868)) (node (lf 1286173) (lf 127008023109831) (lf 208915598770236) (lf 126458065109076)) (node (lf 125906229502117) (lf 6510223437) (lf 3375425) (lf 125906229502117)))) (node (node (node (lf 2483200005) (lf 10920940888539839889416) (lf 119311307530437) (lf 3424597)) (node (lf 6493974569610265067656) (lf 1532083) (lf 14967070935) (lf 10201096216)) (node (lf 118208171548823) (lf 1564735) (lf 68727060930661) (lf 1335420)) (node (lf 10551960982613777399830) (lf 1925325) (lf 3350935) (lf 15772450916))) (node (node (lf 10134560903) (lf 1532079) (lf 119311441649815) (lf 3391845)) (node (lf 1220629) (lf 12416606375) (lf 1876069) (lf 10469531676)) (node (lf 1261021641035644936) (lf 1597507) (lf 131407143362735) (lf 117659824472116)) (node (lf 88521357598865) (lf 15906513101) (lf 3424537) (lf 88521357598865))) (node (node (lf 2751537157) (lf 15906218149) (lf 14967087323) (lf 3539313)) (node (lf 86321931657363) (lf 1515689) (lf 131407277777063) (lf 13087522846)) (node (lf 7969822190145161560200) (lf 117111747289221) (lf 137454121795762) (lf 15435874371)) (node (lf 55528088969221) (lf 14027448463) (lf 3260715) (lf 55528088969221))) (node (node (lf 9887797121270329483268) (lf 16040452239) (lf 68725987057741) (lf 98965710602256)) (node (lf 6641530511650192507012) (lf 4094124061) (lf 7584161893) (lf 14227767331)) (node (lf 121506840682651) (lf 963883583311200390) (lf 2056431) (lf 14228095060)) (node (lf 8412490009117514285188) (lf 7583965201) (lf 3506497) (lf 8412490009117514285188))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16fc3dbc6650c65 0xb3a3ddc4b30f73 0x7c415e47bd8536 0x19c42ba47bf81ee) (w 0x13fc26486410b46 0x18fa3e0c51f06a6 0x1f0e32a863f8cde 0x16ec2d686270869)) (q (w 0x1f1e24c87c58282 0x10d2044c3c50111 0x34c15547c98932 0x1f3625284468f97) (w 0x181c3e7c6790c4d 0x19bc3364607886a 0x15d43e9c6310fa3 0x24a3ebc4b30fab))) (q (q (w 0x156c27447d984fe 0x65c17981748fb7 0x39c00a47dd8322 0x1f7e2138429005e) (w 0x523f0c11f0891 0x63a3f1c0e101e2 0x523f2c16901ca 0x19523f3c1150236)) (q (w 0x15242ba87e98fa2 0xa8414f81728fd7 0x1f2608687c88fdb 0x18523f7c66f0bf1) (w 0x19e431746158cd2 0x1fc633285e88cd3 0x1cf420284a90891 0xb4a3f9c73f0db6)))) (q (q (q (w 0x1fde10587f58662 0x18723fcc331059d 0x1ff631887fb8cde 0x13aa334c6690c4d) (w 0x18e431b47ff8416 0x12dc401c5ff1003 0x201e3f785e6900b 0x187a404c5e70559)) (q (w 0x19bc318480b8cca 0x203e2ff833a901b 0x7ac0f9879f048d 0x6ec0d74811839a) (w 0x20560f582469027 0x205e35e80f50d85 0xe5c2f0862d0c31 0x8241684819846a))) (q (q (w 0x207614e82b69037 0x3a400a481f81d2 0x208e0f582bc9043 0x178e11a859f0bc5) (w 0xb4a412c4050851 0x18c425c48278412 0x20ae15082ce9053 0x55a3f0c4a90fc1)) (q (w 0x3bc39e482d8376 0xeaa40bc81701da 0x179a417c4890916 0x18e42f648318cde) (w 0x106c15686231067 0x190c32d8620906b 0x20e63fe84b8906f 0xb4a276c20b09d9))))) (q (q (q (q (w 0xca4123483b840a 0x168430e841a907b 0x2106403833c907f 0x188a421c8390839) (w 0x73c11648458c72 0x19e43244847839a 0x21262ae82d08c93 0x1caa2f0c5e10469)) (q (w 0xf041d5484b85d2 0x5c4236484d88be 0x3b40af4171881e 0x1b5c36f8014881f) (w 0x73c0e882d08daf 0x1fc63f886708dbf 0x21462bc884f8556 0x19c2417c82f0fbd))) (q (q (w 0x1fc42bc48538cca 0x3f441047f1855e 0xa3c42082ae9043 0x120c2bc485583ba) (w 0x216640382aa90af 0x10aa42dc6550aa1 0x2134214485d86c6 0xb6c34e484d8856)) (q (w 0x16042af485f85c2 0x3ac06f801490c3 0x147c26786a890c7 0x1fbc33648658a3a) (w 0x15f4433c3370fdf 0x21ae33785d290d3 0x1404154821b0bce 0x56a436c1dd051e)))) (q (q (q (w 0x19942fd486f817e 0xf0c29848718baa 0x15ac161858e90e7 0x15e405f884e90eb) (w 0x1acc24784830852 0xe8c1f088750aaa 0x1341a3843106fe 0x5243ac30702ee)) (q (w 0x10a4224802f015e 0x10142318469084e 0x21de15f855e88d3 0xddc20283ab08d2) (w 0x73c1a388750d4a 0x1abc27184e5009a 0x21d634e84e10ad6 0x157c2c082c50891))) (q (q (w 0xe641bf8405057e 0x138c026834710ea 0x219243ac4e10ad6 0x141410d855103aa) (w 0x1ac4432c3fb051e 0x19b42d085d30caa 0xb7c34d83090af2 0x15543ef846f0d66)) (q (w 0x13410081cf068e 0x1a74270856b09c6 0x163a43ac8750d26 0x157c202837f07c2) (w 0x1341a382c3057e 0x21ee0ba819290f3 0xd1c1bf8405105d 0xe2a417c04d039e)))))) (q (q (q (q (q (w 0x139443c487d869a 0x21d4270856b09c6 0x175432c886490eb 0x109a432c5a30b4a) (w 0xc3c19e487988de 0x220616d856a90ff 0x182a43ac4e110ea 0x221631988838cca)) (q (w 0x222625b88878722 0x1652445c0650cf5 0x42ee888d8cc2 0x134412f8530911f) (w 0x97c1184891899a 0x652449c53104b2 0x19942ea416f82de 0x10b244bc657112b))) (q (q (w 0x223430b489988de 0x1fb2446c3970002 0xb3c0db81b9037a 0x1f563ea84b08fdb) (w 0xb3a44dc5570b1d 0xa842af889d8b06 0x16843368578913f 0x228e3e985789143)) (q (w 0x205415c48a58972 0x229e1b18890902b 0x141424c86070715 0x49c34d81050d2a) (w 0x181e1fd820b113e 0x15da454c3090551 0x52455c5a10cda 0x229c1a6841f0c0e)))) (q (q (q (w 0x73c1b583471122 0x1abc27184e1009a 0xa6c15c46078d62 0x77434e8821115b) (w 0x168c2ea821b03aa 0x1a6c14785510cae 0x1aa428f84ff0416 0x1acc35883fb0c0e)) (q (w 0x1a941bf83990ad2 0x73c1a3887508a2 0x15e2303c04d0402 0x20e420b48758612) (w 0x18743378608915f 0xd4c27f84170716 0x22ce0ee84c69163 0x184a2cec59f0b39))) (q (q (w 0x167e1cb85af0cce 0x8c4268825910e5 0x16be17281f3099e 0x184e2d0861d082d) (w 0x96c12346678c12 0x1ef415c82b7064e 0x39400a48738536 0x157a45ac2b701ee)) (q (w 0x219431a48b7853e 0xfec35984b90c66 0x138c27082010d62 0x181c35186b308f6) (w 0x2072303c20b0d36 0x1efc00a881d81ca 0x14040ee821a8f7f 0x22e614f824690cb))))) (q (q (q (q (w 0x106245dc1dd0f81 0x179a45ec47d01aa 0x1f4c25c480d901a 0x168c30f8416917f) (w 0x23062bc861f8ce2 0x230e0ee8503098d 0x169c2f683090f95 0x11ec20c87cb8c46)) (q (w 0xc2415548c581a6 0x188c2d385ed118f 0x232606986238832 0x15e2406c80d0555) (w 0x201c19b486790ce 0x12e2465c2ab100f 0x233e31888cd87f6 0x1d0a468c66d0b42))) (q (q (w 0x147428f84cd0612 0x12ca469c5750af2 0x235e18488d59146 0x236637687c90f15) (w 0x236e3e486690965 0x91a46ec3e106fd 0x1fbc2bb48df8ade 0x238e184833d11c3)) (q (w 0x882112c2250531 0x183c2d385d9051e 0x169e28283fb0722 0x4343e348e580ce) (w 0x239e3e885bc8f8f 0x1764474c6390c1d 0x17162d485c491d7 0x147c47148ed8286)))) (q (q (q (w 0x4140a048ef851e 0x23ce1a9841691e3 0x19c247ac0cd0d79 0x211420c48f79016) (w 0x23ee2bc88f98cea 0x2311c47b0c45 0x165e2cb85958b2a 0x181a47ec30910a1)) (q (w 0x21ac30e48ff918a 0x1eee3dd814290d7 0x240639688e50f41 0xe3a481c0670285) (w 0x16f40a149058a06 0x24160338904920f 0x4f2484c3530e85 0xedc2ba490b820a))) (q (q (w 0x83c45c82ce876f 0xc41b4490d839e 0x244614d82b4921f 0x1752489c3fd0cfd) (w 0x176a3dbc4b90f6e 0x22141c645db8b52 0xa7400a438d8972 0x245e1038246922b)) (q (w 0xe4248cc51f0e69 0x19c48dc3fb0a0a 0x247e06982ac923b 0x8d22f7c5a90bdd) (w 0x7dc488488f911e 0x9c1e183649243 0x7cc2d784cf09a2 0x248e16d88ac8b5f))))))) (q (q (q (q (q (q (w 0x862492c8850971 0x1a3c14683fd0f6e 0xe323dbc0670b4e 0x1cd433e83fb00c6) (w 0x9e413980a30f6e 0xf142af856f048e 0x103414e839f0776 0x7dc00a836500f6)) (q (w 0xd3401881d503e6 0xdac1a384cd099e 0xe360268201039e 0x1edc25c83fb0e69) (w 0xefc13c82730146 0x15bc29882470796 0x18c428a8201039e 0x157c2ba866d0b42))) (q (q (w 0x5403d840d053a 0xd1c0ea81f703f6 0x147402681cf06d6 0xd94017892280f7) (w 0x16bc03d84d10786 0x1ee1a3838d0a2a 0x1d2a1c6c0d31011 0x13422d7c0670b4e)) (q (w 0x10743dbc1d5069a 0xe36069861d071a 0x34c1c685a1120d 0xe3623d80670b5e) (w 0xe342d7c8c90e41 0x187420c438d88f6 0x249e31888098b42 0x24ae23d89298972)))) (q (q (q (w 0x91c00a82fb02dd 0x7d41e383cb0afa 0x1344448851d04be 0xd3420b416f899a) (w 0x2fc06686bd02de 0x168430e866d1256 0x1d2c1fd84b90c62 0x73c1a388c50e92)) (q (w 0x8041c6847b009a 0x1ec1c6820706d6 0x138c270820106d6 0x1ee23d84130c0e) (w 0x8d20b7c3fb0715 0xfec494438d8bba 0x1cd2495c47b0bbb 0x16f40a180670416))) (q (q (w 0xd4c20e861d0b42 0x24b623d892b0f42 0x11ec47cc8f90ae9 0x24c628187a0925f) (w 0x24ce033891b071e 0x181a49ac617072d 0x1822496c07b125a 0xd4c1c585750fa2)) (q (w 0x1b4427f83fb0a3e 0x91a49bc47b0d92 0x245218bc319062e 0x245615e82b703e2) (w 0x21a249cc7ef0af9 0x163c3d7831f0a3e 0xc5c49b48698f3e 0x21a617d847b10d2))))) (q (q (q (q (w 0x146c2ab82f51029 0x10ec48a8869102b 0xd1c10382e50ad6 0x138402681cf06d6) (w 0x19c39a486989ca 0x196c32c491587f6 0x154449bc6350cb3 0x12442c7493b8972)) (q (w 0x199c499493d863e 0x246a333c7a106a6 0x199c49fc3fb124a 0x22141c5466780ce) (w 0x13fc4a1c4b91283 0x251e1fd8353128b 0x11ec33387350e5a 0x33405f836b10d2))) (q (q (w 0x1d2c1fd89448ccf 0x24b433387431212 0xdac23d807b11fe 0x20fc304407b8c0e) (w 0x128c0b6846c8ccf 0x34c333446d8ada 0x199e1a9841a8947 0x1ed4472820b0e6d)) (q (w 0x210a41fc36b0402 0x19bc2de486987f6 0x18fc304492d8bce 0x25261478864928b) (w 0x197a4a5c63f0ba5 0x16a630085510b52 0xada4a6c02d056d 0x15a4224494f84b6)))) (q (q (q (w 0x254e32d860c92a3 0x34c47a49558b82 0x255e4aa814291eb 0x25660db81bd0cf9) (w 0x246a4adc2db1221 0x12e24abc06712ae 0x1ef24aec1430f72 0x1ec41f495f85b6)) (q (w 0x1fec2de407b8c0e 0x105a4b0c41b107f 0x1644000496388f2 0xb943df45918b26) (w 0x1efe40485bc8b27 0xa6c16d83171169 0x2cc057889e9013 0x256c15b802d002a))) (q (q (w 0x22d605c855e913f 0x138416d84590ad5 0x175a4b2c07b0826 0x25a62e089678cb6) (w 0x25ae2d085bd1205 0x1cdc069891f0bce 0x25ac30e496d8416 0x1e8c268834d0836)) (q (w 0x1384105873703ba 0x25b40ea80d309c6 0x259630389650e9a 0x227e14d82db113d) (w 0xcdc082831f12bd 0x16842de85f9027a 0x236a4b5c4190c3a 0x1bac12348db8932)))))) (q (q (q (q (q (w 0xb6c4af87f90652 0x146c46f496d8536 0x2e4233841091bf 0xb2c46f855f0b1e) (w 0x2fc491825b12da 0xa6c44f82fb12d6 0x17e2233c413039e 0xd34469496d9142)) (q (w 0x168430e866d082e 0x11ec25988d38c62 0x1d2c472872092df 0x82c107846712e3) (w 0x13940268201068e 0xdac23d88db09c6 0x236e187896a88cf 0x25ae20c883f0279))) (q (q (w 0x1b12233c8c508cd 0xd1c107880911b6 0x1e2423d804d039e 0x259423388ff0e7e) (w 0x202246dc60700f6 0x1b14404c1cf041e 0x23fc39f88db019a 0x1341a384670f12)) (q (w 0x1ee4b2807b0c0e 0x17ec233c6650b7d 0xcec47fc13d11b7 0x25ce05f813c92cb) (w 0xd1c1bf4975820a 0x25e602e814292ef 0x25ee3c588e50e51 0xaaa4bec4050891)))) (q (q (q (w 0x12da2f3c5a10bce 0xbbc2c7497f901a 0x13424c0c24705ea 0x236c0a0498386c6) (w 0x261e4388218930b 0xdfc1d283e11301 0x15ac15b825b08a2 0x83c16d829b1246)) (q (w 0x1340e783471042 0x2292410c4e509c2 0xc3c3be898187f6 0x1ec410877f0906) (w 0x81c18b85929313 0xdac4724207839e 0x1ec100877d0b27 0x1b0c10387270c0e))) (q (q (w 0xd1c026877b1312 0x164a103c82100f6 0x82c39386070402 0xc242bb459380f6) (w 0x262614788e29043 0x50a4c5c3310b1d 0x164c3be498d819e 0x140c10f407b80f6)) (q (w 0x5a40c9459383ba 0x26460268976931f 0x20be4c88451105d 0x20ce2e188330555) (w 0x26560828993827a 0x265e21a8669096d 0x10ba4ccc9550281 0x23943da499b86c6))))) (q (q (q (q (w 0x1cdc303820106d6 0x25a42c9499d8416 0xd7403386c90286 0x11bc24184270d76) (w 0x21341d580bf11aa 0x124428d8469105e 0xb1415f84490abe 0xddc22884050ad6)) (q (w 0x13410081cf068e 0x82c03d84e309c2 0xafe4ce83090c0e 0x1f1c05881b90d69) (w 0x1aec0178067002a 0xd1c3ef84290d8a 0x2c602681cf06d6 0x25c10b89590db1))) (q (q (w 0xcf425c82af033a 0x17a409e8143066e 0x168c2de85f90c62 0x235433686710b42) (w 0xc24237848f0af2 0x25c0588426812f 0x25e2b582c50586 0x2654058c5571139)) (q (w 0x155418480970ad2 0xf941d183990b02 0x82c4ce82bf1322 0x25e270860700f6) (w 0x24041c584ff0e69 0x65435a42179266 0x97412d8127016a 0x2d61b184cf002a)))) (q (q (q (w 0x1f2421a84af042e 0x189c306897b11be 0x16ec2e085ad0b4a 0xd34082836b068e) (w 0x11a62aa846f085a 0x2d424c8915132d 0x2d6082836b068e 0x2d448080671231)) (q (w 0x14741b5897b11be 0x11a40a08555085a 0x15e42bb846f0a3a 0x19c36c40b5820a) (w 0x11a43e4897a88d3 0xd8c48a821688d3 0x245425c4217869a 0x5410b842d08de))) (q (q (w 0x18c40a08469024e 0x168431385bd0c12 0x2d4335866d0b5a 0xc241b58347020a) (w 0xfec46c40b58aaa 0x5fc0db421786d6 0x18c425c82170372 0x19b42d685a10c4e)) (q (w 0x11bc24785790cd6 0x2c42b482c30852 0xf9404b80bf016a 0x16044c883990746) (w 0x13410081cf0aaa 0x82c03d84e309c2 0x26741848607041e 0x239436c4097857e)))))))) (q (q (q (q (q (q (q (w 0x16b431387c911b2 0xc7c19883370bee 0x2d6100897b0b1e 0x25c06589150285) (w 0x181c1f084e50b1e 0x18c419b84b9063e 0x267418485f90b7a 0x5fe4ce83091142)) (q (w 0x85e20482a10abd 0x5fc24180970169 0x13941b5899d0612 0x25e303837707c2) (w 0x2d607381690179 0xdac100809712e1 0x163a04bc2070c0e 0x237c123817f8656))) (q (q (w 0x25e10580968657 0x2fc234c8ed0c75 0x21342d0c4b30b27 0x1c8422480670922) (w 0x114420282df058a 0x1d24026834706fe 0x1d2441786bd0906 0x11442b582bf0e9a)) (q (w 0x81c303834706fe 0x134270807b012e 0x25e173874c80f7 0x1ec27084570ad6) (w 0xafe40184b8840f 0x104204bc09700f5 0xbd43de855f022e 0xadc12d824705de)))) (q (q (q (w 0x1f8c14d820f1246 0xdfc1d283a30e9a 0x73c04b856b08aa 0x138c270804d068e) (w 0x265a04bc20700f6 0x11f4369420787f6 0x169622a856a8b47 0x16b603d82e109c2)) (q (w 0xe2c2f4c3fb0f69 0x25243da45f78c12 0xe2c30786390bb2 0x1652303c3530a06) (w 0x185c2d3866100b2 0x31c06b83970f6a 0x105c20d847108f2 0x16562fb866f0c3a))) (q (q (w 0x16542fbc5050f69 0x16563d8876d0e3a 0x1e8c2ca834d1121 0x138c1b582010c0e) (w 0x82c39b84e1012e 0x165603780a0812f 0xf341cc85e9012d 0x16b4026834706fe)) (q (w 0x115c2b540978efe 0xe942d2837e879b 0xd1c17083cd012e 0x25e03d84e1009a) (w 0x22f22f4c16d0325 0x2142303c47d1072 0x188a306c31301aa 0x201c154461781aa))))) (q (q (q (q (w 0x189e28f85748c47 0x19ae1f0845506fd 0x235a336c2e90799 0x1f7e04b847b0932) (w 0x1e2c403c3091301 0x1f7e04b847b0fbe 0x12741cb86150c55 0x18560408594893b)) (q (w 0x954179c2f30635 0x18ae05281970322 0x237c0aa82a31169 0x9cc04c8225048e) (w 0xca42c74099839e 0x22ec36c42258ade 0xc6c0c981690dce 0x2640538075044a))) (q (q (w 0x18ac0428531099a 0x218c30a801506ca 0x26620982a5039e 0x14403a85a70d75) (w 0x9cc12b832a8637 0x1ad418d80a70142 0x5fe2b7817e84af 0x6c2049c2790125)) (q (w 0x185400a87e702d2 0xd1c1f083d907ca 0x181a139c37f0363 0x1bb435a831b87f6) (w 0x1bb2194c1bf0382 0x2620d8c6d10362 0xe641d2804d068e 0x95c1f283d907c2)))) (q (q (q (w 0x123419486170362 0xe8c1f083d907ca 0x8041bf83a50732 0x1341a3836b039e) (w 0x1f7c23d841309ca 0x25c27084e300f6 0x6c623d89808133 0x18dc31c85ff0679)) (q (w 0xc240d842578972 0x13343d04329812e 0x105c28e834d06a6 0x19bc33a861d0afa) (w 0x12e431b86310c72 0x1384194868f07fa 0x25c184847b09c6 0xcae146833c8653))) (q (q (w 0x12da04cc0990651 0x18e431b832987f6 0xa3c24c833d0bfe 0xcc444d87f88c2f) (w 0x1c9c30b86e1023a 0x13841e6877d0416 0x25c184807b09ca 0x187604c807b05c2)) (q (w 0x1dc4315c2e10799 0x26403d84e10c3a 0x1876184886c8133 0x1341a388dd0131) (w 0x18de170856a8133 0x138404c87df88aa 0xb9c2b5409980f6 0x100446984b88fcf)))))) (q (q (q (q (q (w 0x4d442f484d88f6 0x226e04c807b10c7 0x1341a381cf04e5 0x6d408a817284e7) (w 0xf841f2817f036e 0xd1c139837f0746 0x19fa0bfc1bf009a 0x126436d817f109a)) (q (w 0x1cfc1e6873d12de 0x25bc24c86db0662 0x25c27284e30e96 0x1ec44d83cd0e7a) (w 0x2642d6873f09c2 0x26612d831c812f 0x2024491889f044a 0x138c0268347039e))) (q (q (w 0xf843f1817f89ca 0x16b41a3837f074a 0x1ec0e78097009a 0x25e3e5841a80f7) (w 0x34c184884f0aed 0x34c04b42738a3e 0x13441e184ce812f 0xd4c30f857c8b5b)) (q (w 0x1f9c335817e8f97 0x1341a381cf0fc6 0x19ae03d879509c2 0x1942a888970441) (w 0x964051868707fe 0x91c01884cf0a3a 0x8941b280270056 0xf841ec83e51122)))) (q (q (q (w 0x11541bf85050732 0x1d0430e878f0ad6 0xb8410783cd0cd6 0x1341a381cf0402) (w 0x1e5427284e309c2 0x1ec3cb828f0f32 0x1874448878e844b 0x4fc05f817f0e82)) (q (w 0x1e643ca84e309c2 0x196c2e083e10732 0x183c1c7834d0bae 0x19c11085d90c72) (w 0x1a9c3cb8505051e 0x1ec100836b044a 0x1d04184833c8baf 0x434372833112be))) (q (q (w 0x19942fd85d7020a 0x19c28282210baa 0x1e6410083770f02 0x8943538797051e) (w 0x11241bf437780f6 0x163c2aa80b10ad2 0xddc272804d068e 0x17561bb89908163)) (q (w 0x10ec22088770ad5 0x138405885810baa 0x1e02058c10509c6 0x1b942af810d086e) (w 0xb0c19882c70ad6 0x138c27080b10b06 0x2c603d82250d4e 0x34c363882f0ee5))))) (q (q (q (q (w 0x5fc3a082c78196 0x19942df813d017e 0xc7c2c4833b0bf6 0x1a9c3cb828f0f2a) (w 0x2c41bb807b044a 0x1ec3ca82c682ff 0x10de47f833c858f 0xb1c4198067027d)) (q (w 0x89435387990612 0x2c6058837700f6 0x257c2b5843f06fd 0x5fc058874105b6) (w 0x1ec270804d068e 0x101421540b186ee 0x2c4105872a827f 0x5fe243860c8163))) (q (q (w 0x15da058c07b0161 0x190426142258a3e 0xb3a163c6710cca 0x23ea1bbc2e1023a) (w 0x11442b5437f890e 0x138e13c80948877 0x141411089690285 0x19c110458180ce)) (q (w 0x4ca2eac5050b7f 0x10622ebc011001a 0x2440da45d9890e 0x183625d84ea8123) (w 0xc099460f8a0e 0x214c320461d800a 0x1f8e4a6895a8cd7 0x103422548098536)))) (q (q (q (w 0x1efc09d482f8256 0x213e066837e909b 0x4ee1c889550275 0x214e025804d05a1) (w 0x13a243bc1d50579 0x199432b48978976 0x227613b82129137 0x227e2ae8849059e)) (q (w 0xb4416788531139 0xae244ec1250896 0x22ee078815f004a 0x190245ec8f70af5) (w 0x20dc26146418cca 0x20de09286de8ccb 0xdac277489d913a 0x15ee335857a91a7))) (q (q (w 0x19ae22584e105a1 0x196c32148d9824a 0x57401181588c87 0x2376283856a8cb7) (w 0xae415b82ef0131 0x182e44d860a8133 0x1941ff83930aa2 0x239610782cc9137)) (q (w 0x21da476c16b05f1 0x3d42154877817e 0x15d43f4855091ef 0x23ee2ad82b48fd3) (w 0xe4a2cec59d0001 0x84416848ff80ca 0x20f6197883c9203 0xae248ac23f0639))))))) (q (q (q (q (q (q (w 0x9ec166491983f6 0x1ef413b82d09267 0x253c15c494d8536 0xa3c146868e929f) (w 0x256628f88e092ab 0xce4300c6030c01 0xb4c13c81b692df 0xffc2a84279865a)) (q (w 0x25ee41e87bc92e3 0x1ed24c8c2530531 0x157a4cac6910522 0xc080499d8166) (w 0x124166499f8016 0x268e1ff867a9343 0x10aa4d2c0d50bb1 0x24e419c49a7804e))) (q (q (w 0x180c2e549a98a3e 0x26ae08e81588b97 0x26b614d811d0ff1 0x7fa4d7c3530f45) (w 0x1f624d8c02904ba 0xac04447d987d6 0x138e02284e28113 0x26c2049c0450125)) (q (w 0x145c2a149b1839a 0xe061a383808a87 0x104225ec34b0979 0xd141b244118692) (w 0xd9e1a2836686cb 0x84a1b4c34506d1 0xd1c1c14213839e 0x14c628a85308707)))) (q (q (q (w 0x7f20ffc1cd03fd 0xd1448741fd839a 0x26b616c89ac921f 0x14aa296c5110a59) (w 0x72c101452b8a22 0xd6e1a0835a8407 0x14e20f2c1c903c9 0x7240f345398a26)) (q (w 0x7a60e481e883cf 0x1852404c2db1011 0x145444946158382 0xa46148889a9127) (w 0x2439c94d10e5 0x1664000459b8b36 0xf62d5803c8003 0xbb211ac5df0469))) (q (q (w 0x18641cb42ed8be2 0xe5e30d83968b33 0x17222b1c6630ac5 0x19e401e45ab8cf2) (w 0xbb633782ec807b 0x171a2e1c6390b85 0x19842e645c78c06 0x173633085d08b93)) (q (w 0x22e8c6610c09 0x194411a40018ca2 0x16c631685b0846b 0x16622cdc62d0b35) (w 0x17d42db45998c5a 0x177e3b380148b6f 0x521d0c3a10029 0xd1400a43498692))))) (q (q (q (q (w 0x17c637c8014868b 0x522fac7650029 0xd1c00a433f867e 0xd2e1a58014868f) (w 0x521cdc39b0029 0x1c9400a43a7874e 0x18163ae80148c07 0x5230cc7510029)) (q (w 0x1dac00a461b8ede 0x18e63aa80148c5b 0x52328c7610029 0x1d6400a46618d42) (w 0x19be39d80148cc7 0xeaa00ac6c10029 0x1bf41d540138026 0x2600483aa8cf3))) (q (q (w 0x19e2007c00f0755 0x1c5c2ef43ab8e2e 0x12f60e984bc8bbf 0x17d22f8c1c70be1) (w 0x1bec19f45f58e2a 0xd2e0e9834a867f 0x1812301c6f30c05 0x1c0430c46058e1a)) (q (w 0x186e38f861a8c33 0x18e2316c71b0c59 0x1c4432846398e0a 0x198634c86608ca3) (w 0x19ba331c7090cc5 0x1ae400a466f8dee 0x19e648682d2802b 0xab2148c5050521)))) (q (q (q (w 0x77415446a183ba 0xc1c18486d28d83 0x1bf641886c08df3 0xd12392c63f0989) (w 0xb3239dc121022e 0xc7415b47518132 0x15be2ab856f129e 0x180a3aac83d059d)) (q (w 0x25c23acc0e301e6 0x1d123aec2930a3e 0x7c415c476186e2 0x1af23b3c29b0ecb) (w 0xd223b5c309061e 0x8923b7c8490412 0x1d7432a889b8fa2 0x48408b866e921b))) (q (q (w 0x210642082a892e3 0xcf24d9c1050895 0x65a4acc28f12b2 0xe4a4dac2bd1362) (w 0x20fc20e49b787f6 0x24941c949b98286 0xfd41fc8396924b 0x26ee072861887f3)) (q (w 0xcf24dec4950965 0x72410d49bf851e 0x4a405e421b8396 0x42dc4129881a) (w 0x34406280370226 0x17140a181410442 0x14b2089c5db0436 0x26f22dcc5990c9a)))))) (q (q (q (q (q (w 0x41c09e464d88e2 0x249c25949bd818a 0x2fc0ea82ba924f 0x1d6c20d84c70536) (w 0x42da49c18682 0x16d607d84288003 0x166a4e1c0fd0851 0x13042a849c58182)) (q (w 0xfec1c984c18446 0x180419e49c780ce 0x19c1a983929393 0x15408581409397) (w 0x14442898548939b 0x724262870a939f 0x274e033814093a3 0x1d6c3b6851f0985))) (q (q (w 0x11ec25c49d58682 0x27661a0841693af 0x184a4edc0bf0285 0x75426249dd86a6) (w 0x2786288857493bf 0x278e0e581c9043d 0x15e2126c24d0af9 0x149c2ba49e58602)) (q (w 0x600080dc8a4f 0x37602d80d10285 0x1bba01ec03d0b75 0x9ac0d049e78952) (w 0xcc4377426b84d2 0x27ae2e289d293d3 0xe424f6c2fb066d 0x144426249ef80ce)))) (q (q (q (w 0x27ce1f8839093e3 0xd124fac0ab0001 0x10142da49f78062 0xc04190833693f3) (w 0x27f608289d293f7 0x24009800f0c09 0x936127824c93ff 0x4f2127c0670445)) (q (w 0x25a41114a018b86 0x3ec2164a038286 0x7344fb4a05880a 0x281e191833a93ef) (w 0x282621583c1091d 0x2232505c3b30ae9 0x37432689cd137a 0x27344de888e911b))) (q (q (w 0x18042e289fb01ba 0x2062506c289050a 0x19344f28a0b079e 0x18ec33b84b90966) (w 0x11ec1448285141a 0xc8c186888e941b 0x27ec06e89cd137a 0x18042e2833b067a)) (q (w 0x223e23d84b30c76 0x1782507c7b90281 0x18e2508c2850512 0x1e240098009001e) (w 0x12dc44283929427 0x27943f789fa910b 0xc341918819093a 0x119c2fd833d0676))))) (q (q (q (q (w 0xc92446c49d111a 0x21c411043258be6 0x221c25c45f38676 0x119c2fd8336910f) (w 0x285e46d8142942b 0xe4a50cc5c501b9 0xe3a50dc5c112a6 0xdac2264a1d86ae)) (q (w 0x28344474a1f820a 0x10ac1e08366911f 0x140748a218852 0x2fc23381429447) (w 0x20f419d894f0bf6 0x2fc4dc4a25863e 0x272c0ea84af1246 0x17044b38953043e))) (q (q (w 0xb3408282010282 0x140c16d829b0f7a 0x17ec4f64a2786a6 0x50430c84671012) (w 0x27b608281310256 0xb6c488880903fd 0x17fc400888c9453 0xcec24a849b07ee)) (q (w 0x11ec506888f124a 0x26f406e8596911b 0xd341c749cd939a 0x10ac23785a0941b) (w 0x241b345a1884e 0x28ae214842b0782 0x1682470c8e1066d 0x1b822d0c40508a2)))) (q (q (q (w 0x11442144a2d8952 0xdac4d94a2f880a 0x28c640184b29367 0x24c2519c12f0ff1) (w 0x160c16649318a0a 0x143c26e84e10abe 0x111c14d82db0876 0x137610a840508a2)) (q (w 0x884270c9690281 0x1ef41008105146b 0xb4251bc29b059a 0xc7c4f685f30402) (w 0xa3c14d82db146e 0x24c426e89ed8efa 0xa6c16d8a3289bb 0x270251dc6ed1473))) (q (q (w 0x1fec31f833d05f6 0x184430486010226 0x28e437341139396 0x28ec14783fb0226) (w 0x8042f941139262 0x223c18f8a269383 0x1c641a987b5111a 0x24c43d087690f5a)) (q (w 0xcec0ce8140911b 0x221430886010b8a 0xfec14783531396 0xb6c5128a36911f) (w 0x223c386879f0536 0x44c498888d051e 0x137603384dd0227 0xfec2d0834d1109))))))))) (q (q (q (q (q (q (q (q (w 0x223e07e8922911b 0x19ac098862d13ee 0xb6c21d850f0b42 0x1144511888d0536) (w 0x24c410a89ed080a 0x1244033811300ce 0x19644e3411389ba 0x17ec2fe88951106)) (q (w 0x16861ec840289bb 0x2860d581a50141 0x12ca0d2c47b0965 0x73415a41ab8906) (w 0x1ee425b488d83a2 0xdf422549c78286 0x288e23d861293db 0x289607d80fd0029))) (q (q (w 0xcf2513c63f0985 0x24e618685251272 0x289241fc83f0bb1 0x146425e4a2581d2) (w 0x111c1a58860897b 0x1b7c44f4861905e 0x10341a44a398886 0x28f614d8a329477)) (q (w 0xcec18f8569146d 0x19c3c5828f09ba 0x220408987830a06 0xcec18f8a36947f) (w 0x159c3c5828f09ba 0x1e0c51f850300ce 0xc5c15b41138226 0x239c2bc44dd81f6)))) (q (q (q (w 0x11ec3e048e78282 0xe2c1ea84b6946f 0xdac22343d587e2 0x149e3e88526947f) (w 0x29061a183410715 0x111a521c49b096d 0x1fec2ec4a45893e 0x292605884e8948f)) (q (w 0x11144bb4a4b89ce 0x12da526c04b07c2 0x3b415b4a4f87fa 0x23061a988c094a3) (w 0x294e168804102b5 0x147c163c2c70af9 0x4942244a558612 0x9ec272821294af))) (q (q (w 0x212422544e5809a 0x100449d4a59824a 0xf841c04a5b8526 0x10342258a5d8892) (w 0x6fc08d815c94bf 0x24dc25c4a6180d2 0xfc0af4a638a9e 0x22fc2be4a6582b2)) (q (w 0x299e4a781fe917f 0x3ac3014a698572 0x1ec2744a6b81be 0x126425b4a6d89ce) (w 0x3ac037815494df 0x141c25d84cc94e3 0x24ce13e893294e7 0x180a53ac4050895))))) (q (q (q (q (w 0x183a53bc0fd01d2 0x26844af4a798422 0x12ec53649a18536 0x172449a4a7b8a0e) (w 0x2fc4a74a7d83ca 0xc6618c892094ff 0x29d2490c0f71231 0xd4c20e4a818262)) (q (w 0x2a1627984c49507 0x148c46687d30af9 0x93419e47d388fe 0x12ec2af424d861a) (w 0x280650085ec950f 0x2a26213802f0851 0x10724ecc47b13b1 0x219a545c0cd08fa))) (q (q (w 0x97c0fe4867890e 0x2a3e1a088b2951b 0x112a548c5ef0c8d 0x1122549c44907c2) (w 0xb9c15b4a9588a2 0x6fc03a8154952f 0x10a41e0842a9533 0x282650484288783)) (q (w 0x2a5254dc6770af1 0x18043234a9d894a 0x111c0258448953f 0xd041a1816e9543) (w 0x2a961bc844c9547 0x2a9e20284511541 0x112a554c36509a1 0x18fc4ea4aab8092)))) (q (q (q (w 0x216a556caa30c12 0x1c8c31f828f07f6 0xd04278850b0986 0x23bc39c485b8a3e) (w 0x14bc0fe4aaf8e46 0x2ace03181409563 0x10a255ac0bf0555 0x1afa55bc46b08ca)) (q (w 0x4f255cc0ef0626 0x10a24b0c34112c2 0x48c5524abb8812 0x2af61328530954b) (w 0x2a8255fc4bb09a1 0x38c19f4ac18816 0x2b16285856a9587 0x153a563c8830bf5))) (q (q (w 0xc242be4ac9851e 0x2b362b0875e9597 0x28ba561c0f31585 0x46419f4acf81de) (w 0x3cc42e4ad18246 0x114c202844915a2 0x2b4624c84b290bb 0x2092569c381088d)) (q (w 0x1122412c0f508a6 0xb4256ac40b093e 0x2a342664ad78536 0x1b7256cc55909a2) (w 0x6ec56dc7570932 0x2b7e105822c95bb 0x2722529c12114a5 0x16241694ae1851e)))))) (q (q (q (q (q (w 0x2b961c0804d15c7 0x494225844907c2 0xb3c2c4844c95cf 0x2b9c44f855d10a6) (w 0x1d7c2b08753024a 0x18dc37d850d11ba 0x2b6e0df8ada913f 0x227a573c31f0669)) (q (w 0x7d4268489f85c2 0x2bae24c820695d3 0x1d4c36e87570ed2 0xd0c0828125023a) (w 0x161c12f86788dbb 0x12ec5398a7b09a2 0x1d4c2b0875f0a0e 0x1d8c17084550eae))) (q (q (w 0x1da236ec6dd113e 0x13fc556489f89f2 0x1b763b486dd0eb6 0x1d3c3fd89d90ed9) (w 0x2ab6026838093b3 0x1da455189d90c11 0x1b7636e875693b3 0xb42551c28d0445)) (q (w 0x3d415c4aed8416 0x9c017815a95df 0x1040218a5895e3 0x2bce278862a94b3) (w 0x1043b58ae705a5 0x57407a8ac301de 0x2b743a94ae782b2 0x1244241885d0d7e)))) (q (q (q (w 0x18d457384b70972 0x290430889530c02 0x1d5c39183fb051e 0x2bcc22b83cd0a1a) (w 0x2ae439c485d85c2 0x1d5a412c825145e 0x1d4c2b0875f10b6 0x8942ba846f104a)) (q (w 0x190c33983cd0a3e 0x1d6c1e684f113aa 0xb74557482590ba 0x21743ad882505b2) (w 0xc2455a48258ed2 0x2096412876c90b7 0x4943a9850b1599 0x217617083cd104a))) (q (q (w 0xe3c56d80650d01 0x19143e788e9086a 0x21743918a8f0c7a 0xf340af873909e2) (w 0x1d6c17084571246 0x27dc5618363004e 0x48408b873b0ea6 0xd0c4128105024a)) (q (w 0xd0e36e83410df6 0x1c8a31ec75713b2 0x140c013868195be 0x1b743ad8369121e) (w 0x18f444f875f09e2 0x141434043698686 0x13c401380310ed2 0xa7c13e82468d03))))) (q (q (q (q (w 0x82c0f782d105a6 0x1da23adc7630df6 0x133c3ad87230a0a 0x1a0439d83650786) (w 0x1d7c1b48a7b0976 0x18f42788757113e 0xd0e1a186dd0df6 0x7f2101c5cd0405)) (q (w 0xb841a1425d84ba 0xda616b82b68687 0x173616b81f31159 0x1e6a31ec309066d) (w 0x1862340c7830ac2 0x28ea36ec0e101e2 0x1d6e226844906fa 0x1d8e06f80eb0c31))) (q (q (w 0x1ffa412c03103f9 0x3ec15c485d8976 0x167244fc29b05b6 0x1982487c0c701ae) (w 0x1abc004800f0026 0xb4011822893ab 0x28ee2058a4493b3 0x2172520c0f1129d)) (q (w 0xfac2a1485d8a12 0x724454427f84fe 0x2916282821a9153 0x2a3e241830f11a9) (w 0x2462557c20b0599 0x48408b85f101e2 0xbdc4ce4ab58536 0x82c12385f1097a)))) (q (q (q (w 0x1c4c0e381eb0412 0xa3c2c042f78536 0x2ae62b08702933b 0x16f4561c7fb0ccd) (w 0x20f418c870b027a 0x3dc37f85f11342 0xb6c38981c701f6 0x2b3605780bf020a)) (q (w 0x41450aca150279 0x2b3435b830f017e 0xb6c4d0831f0e3a 0x276612a89d895b7) (w 0x143438587c10e31 0x20fc09e4add8392 0x2b6c2f880fd0dfe 0x2fc0578acd0d6e))) (q (q (w 0xb3241fc1050e3a 0xbd445b4acd907a 0x83c2f882470172 0x268416681fb0976) (w 0x13f418f870b0e1e 0x17fc10f83370a06 0x5042e085c312ce 0x1c4c0e381cb00ce)) (q (w 0xadc17d894f0392 0x20fc16d89230536 0x71c56641cb820a 0x87e16d829b0e26) (w 0x17c440a84bd1169 0x87c02482050416 0x72c37885cd03e2 0x248c4a782b7038e))))))) (q (q (q (q (q (q (w 0x72e14d82db107e 0x221a10fc96913c5 0x213c37f42f587f6 0x1adc17d871d01d2) (w 0x1c4c4af83170132 0xa6c0e581c7129a 0x121c56e483f85b6 0x3f401186ff0462)) (q (w 0x1c74104883f0be2 0xc5c04c86b705a2 0x91c12d82550536 0x25340e3895f05de) (w 0x20fe38982db0396 0xbec18f88670e39 0x1c4c4af83170d6e 0x71c16d81cb129a))) (q (q (w 0x213e21d8ab88d6f 0x13c4033821f0285 0x17c4108870f109e 0x1adc37f80e901fa) (w 0x26405f883f0de2 0x253438981c7062e 0x257c16d829b05a2 0x7cc17b421f8396)) (q (w 0x29c0c380a285ef 0x71c0fb897a830f 0xa6c10f82b50e26 0x27422f8c1cb05b6) (w 0x147c280833b153e 0x17c438c870b051e 0xbdc378831f0e3a 0xadc40482b505a2)))) (q (q (q (w 0xb6c4a6829b043e 0x10620e5c1cb12be 0x2ad43fd897b14fe 0x1f04259870b0c62) (w 0x1bfc381847b0932 0x1c4c0e3845708aa 0x1c7416d829b0392 0x72c34b89ad0daa)) (q (w 0x147c262421f8e32 0x158438785070e16 0x72453786310c7e 0x28e20e4c3fb09e2) (w 0x1d6c07088530ede 0x253c520844d0892 0x4944af897b0b12 0xb6c14d8713038e))) (q (q (w 0x71e10f81cb0d2e 0x15ac0e381c90e05 0x1c7416d8719043e 0x72c34b89ad0daa) (w 0x115c47b41c78e0e 0x72e092844a8393 0x1d9210fc8d91139 0x4c440d42f781fa)) (q (w 0x1a5e10788968be3 0xae235bc28f0e31 0x7ec1b246d58aba 0x1d6e1e183648e27) (w 0x1d962c78555089d 0x12e23e0c47b0831 0xf8c4bb483f87fa 0x1b40aa484f89d2))))) (q (q (q (q (w 0x147c38c48678242 0x13c4286870b13a2 0x71c45486f4912f 0x22a642787fe913b) (w 0x15aa46cc5ef1139 0x1adc10d48f785be 0x89446c86768437 0x1c7418487190e16)) (q (w 0x25da0e3c1c70dea 0x217416986b78096 0x161c29d84310416 0x158438781c714f6) (w 0x259c52241c78e0e 0x1bc4147889d0bd6 0x1c6438e81c70deb 0x71c16f86f4838f))) (q (q (w 0x10aa0e3c7190e3a 0x227438e46f5817e 0x17ac4b3821a8e17 0x86e38c85050e16) (w 0x23da387c5851495 0x1bc40e3870308a2 0x2a4444b41c78436 0x1bc40e3871d113a)) (q (w 0x11ec38e41c78436 0x1bfc38c8707119a 0x1c2c2f68801038e 0x86e0188364838f) (w 0x1a7a378c53d0d2d 0xf2c55e43438686 0x1bfe16d89a08d3f 0x1b72381c4051529)))) (q (q (q (w 0xb5c3b346dd81ea 0x1c2e2028a9c8e0f 0x1d7238cc2dd10cd 0x1214293471d89fe) (w 0x1d760058a5e8a4f 0x16e23b3c5031395 0x25841a145b98a22 0x225e145893890cf)) (q (w 0xe5a44ec4851415 0x271246cc47108f2 0x222a064c1c70192 0x78c156488b80ce) (w 0xc4265836683c7 0xfec28f88be9273 0x25863cf89fe917f 0x1d3435989ad0ddd))) (q (q (w 0x26861718a5092d3 0x271603682090459 0x147c46687250c61 0x2c00181029397) (w 0x148629084c28207 0x6dc0dc81bb02e5 0x274623b841682e7 0x1fec24283b7082d)) (q (w 0x16cc06c43b78fa2 0x2bba06cc1c70b22 0x157a2c8c0f514ce 0x19a421a45b38afe) (w 0x15ee2bd8a848cd3 0x153a4f1c5730831 0xda2133c26704de 0xc342bc43698536)))))) (q (q (q (q (q (w 0x246199809093ff 0xcce024804d0899 0x291601f80430899 0x12ca528c10d0281) (w 0x16721d8c4b70762 0x71c2cb459d838e 0x166e0e3859a8b2f 0x178a2f0c1c70bc1)) (q (w 0x71c1c645e3838e 0x8d60e38234871b 0x284240cc1c71031 0x71c4e64a11838e) (w 0x60e38000939b 0x243a4fac1c713e9 0x117c25641c7838e 0x297e1f88818921f))) (q (q (w 0x1a92533c50d11ed 0x1a8a53fc45108ae 0x1df254ac77108aa 0x67a54ec6b108ae) (w 0x2a52056c0ab015a 0x142c47b419f94fe 0x2a7e3ed82d0952b 0x12ec105850909d1)) (q (w 0x2ae61fe8690956b 0xb401481750329 0x166c2e74175800a 0x1d40ae419583ce) (w 0xfec2a741e78382 0x240078662957b 0xe5a566c7950026 0xdb41c54adb8b3a)))) (q (q (q (w 0x4ac2244add87e2 0x190c4594ae7881a 0x1ac2579c3530c42 0x98c0cb49a39346) (w 0x73c48b426584ca 0x25f6092897c922f 0xaa4155801f0329 0x2bd616b8910832b)) (q (w 0x24d206cc0ab01b1 0x22e257bc4970926 0x22e616982cf040a 0x2be607882d91231) (w 0x2b6a57dc83d0b1d 0xb5c17b4afd869e 0x28de0ee8a3685ef 0x133a469c20111a5))) (q (q (w 0x14541cf84cd0436 0x804277421b8a32 0x27bc46985d495ff 0x88a469c5190a2e) (w 0x10c4bb4b0191d6 0x2c160ee82229607 0x177a210c4210abd 0x1f8c15b855f0166)) (q (w 0x57a2efc5190a36 0x2b4a583c15d015e 0x2062569caa7080a 0xdc41c54b098a4a) (w 0x176c44188d29617 0x234e2a8865f0cae 0x209626788250999 0x572586c0eb02a9))))) (q (q (q (q (w 0xcc43754b0f824a 0x146c24884990b1e 0xb642c846eb8a2e 0x204426745918536) (w 0x145412282410f3e 0x212422442418a32 0xb7408e82d29023 0x2c462b087a69093)) (q (w 0x272a589c29b0599 0x22660ea855d1132 0x2c5617e83050bc5 0xad415c80ed0639) (w 0x21060ee8840856b 0x20622f9c0670be5 0x147c3d94b17861a 0x15d258cc50d0f3e))) (q (q (w 0x1345554b1b88ee 0x2c7629b88189557 0x133a153c2a70679 0x1e7a58fc5190a2a) (w 0x86c1fd83711162 0x29b43d385a50f12 0x11ec3d785190a2e 0xb843d983cd0ef6)) (q (w 0x4144cb421b8f2a 0x1dbc37583fb06e2 0x10ec17b82170f12 0x145c52587a70e2e) (w 0xa6c2af87950f5e 0x1f2a17bc5190a36 0x1ccc17b877b08f6 0x1ebc3d9851f12b2)))) (q (q (q (w 0x288c2fc42f78f2a 0x107c147877b067a 0x9042668733069a 0xa6c2af82f70f3e) (w 0x1ecc28c85150a36 0xbde3ca856b0f5e 0xd9c15b88990579 0x1e543d9839f01f6)) (q (w 0x1e9c3d784f3097e 0xe7e28c85171496 0x107e4668a230c61 0xe7c07285f10821) (w 0x28a42af82b70bbe 0x8f425f829b1012 0xbec28c83a90a36 0x1ecc17b830f0d9e))) (q (q (w 0x19c58089ee85ef 0x10ec3c483fb06e2 0x13ec147821b0d5e 0xcec49e81a4873f) (w 0x18943fd86010c62 0xe7c3bd847b082e 0x1ccc1a681d5051e 0x1e7c12084cd163e)) (q (w 0x1ecc28a851b05ee 0x146428b8a4b0f4e 0x2c42120c7950f5e 0x1e2428c85171496) (w 0x1d24462877b0876 0x86c35787b30482 0x90616d821b8f2a 0x1d2447782df0e65)))))))) (q (q (q (q (q (q (q (w 0x1ebc10d87b30482 0x163c24883288437 0x188c2f6831f1002 0x9043a483090552) (w 0x86c3cf8b1f03aa 0x145c28d87950f5e 0x2b3c367421b8f66 0x11bc23d84830ef6)) (q (w 0x130c4a2838a8483 0x109c23787d485ef 0x18c431f84c3069a 0x10145698491096e) (w 0xfec10d84f1074a 0xd4c23d841e8653 0xca6194877b073f 0x109c21580ef091d))) (q (q (w 0x107e5118828874b 0x1ecc2b083290f11 0x142c3d38b190f2a 0x15943d7850d0f3e) (w 0xcf2194c21b0e66 0x147c46945a59462 0x85427884bf0a1e 0x188e0ea82228bbf)) (q (w 0xd3431d84d30bb6 0x146428a8885096e 0x27bc26c8abc89a7 0x17ec2fe88830cb2) (w 0x163c18f85f30676 0x141c3d384d30922 0x146c3d985df0f3e 0xa3c10d84f10a2e)))) (q (q (q (w 0xca403387af07f6 0x6ec0ba81fe8a2b 0x1b3c40b89b5057a 0xbec187846f08f6) (w 0x23bc4ac893b0e92 0x91411e87b30a3e 0x85410d84f10752 0x1ebc1fd8329051e)) (q (w 0x5d625f85150d5e 0x1b3c2b281c1081d 0xc24187868d0e92 0x134c19e805100ca) (w 0xca4147821b09e2 0x5d43cf85150d5e 0x12dc31d86010f66 0x10ba11ec7af07f6))) (q (q (w 0x1b3c1b880ef10fa 0x11ec24187890ef6 0x200425c846f0482 0x13c42fd85ff1106) (w 0x159418f833b0436 0x1ecc11e84910b1e 0xca414785170a36 0x145435787af07f6)) (q (w 0x5d43cf85070f4e 0xbec51441758436 0x90650b833c847b 0x86c2b381750f29) (w 0xcf4438822282eb 0x91623488cc8437 0x27d215ec0470701 0x14a453e43298042))))) (q (q (q (q (w 0x103e1a989d08753 0x7660ec82890445 0x102415081270169 0xe4c1da84b8816b) (w 0x19c1c943b587ee 0x134e147855088d3 0x12cc25b847307f1 0x424087859c8a2b)) (q (w 0x146618185768a2f 0xcd228dcaed0701 0xdcc2cb43358516 0x177e23c84b88a53) (w 0x1f72346c31f066d 0x1cc58646af8102 0x1bae1a988c28d9f 0x153a38bc47b13b9))) (q (q (w 0x1eb21ebc3d7079e 0x78415747338a92 0x73c4bd4749860a 0x5d416c829b05a2) (w 0x84407086628edf 0x1dbc1688a41129e 0x1dbe3c882d90536 0x13aa2bbc3010aed)) (q (w 0x7c111477b8422 0xb6435947898032 0xc0e18182a88f2b 0x1e7e19083230719) (w 0xb32014c02904b9 0xaba12ec1d1039e 0xe3a188c1d70622 0x186a3d3c37300b2)))) (q (q (q (w 0x1ece08b87af8242 0x24644a781cd12f6 0x1e8c3ca829b115a 0x1f2e0ba874d0d66) (w 0x229a123c175048d 0x5d433c47d582ea 0x21c60ba88728cf3 0x224218bc175062d)) (q (w 0x5d441e487382ea 0x21f60ba897a907b 0x223aac1750ea9 0x5d4007400982ea) (w 0x4e0ba8012801f 0x1372448c1751455 0x5d457d44dd82ea 0x229e0ba89169133))) (q (q (w 0x19ba0bac1751171 0x4b416948b18012 0xd0c08880d89173 0x4c00788b081b3) (w 0x7440e682b88223 0x47419881749163 0x2400986029187 0x245e040803291a7)) (q (w 0x178249ec509157d 0x1aea4a2c2fd060a 0x34c3a0497b861e 0x35434e49b58d4e) (w 0x132206ac8f50d26 0x7cc49e44c98a3e 0x20f418b882293a3 0x23404f4823865e)))))) (q (q (q (q (q (w 0x14e029814093bb 0x27be1b5885d0ec1 0x198a413c121104d 0x5ca4fac0df01d6) (w 0x20620b9c5430746 0x7cc57a4a298646 0xcb419382469457 0x5d641e8174864f)) (q (w 0x52518c1eb15e9 0x29f60048013001e 0x1a4c07280f70cc1 0x2bd647986e6957f) (w 0x2bee3c8885d0f1d 0x2bb2580c03f0451 0x3c4694b0d8542 0x2c4629b854e91a7))) (q (q (w 0x22e258cc29b15d9 0xd5457e48b98412 0x314068859c95fb 0x834284822c963f) (w 0x27be4f78908841b 0x2c860e88aed0e21 0x2c8e3d0885d0f51 0x269424383131179)) (q (w 0x1d4614d8750917b 0x26960e689230ded 0x13aa592c5610e89 0x2c9e285884f909e) (w 0x1942594c20b1649 0xc5c1b44b2b8ac2 0xa6c41182cd040a 0x81419782cc86d3)))) (q (q (q (w 0x14342b54823862e 0x10441d18542965b 0xb32597c55f0b1e 0x2cc636d83311652) (w 0xb242188b271649 0x24dc2a74b338ab6 0xa4c2008a628a9f 0x9fc1d187ed0cfe)) (q (w 0x1fd441d820b0a86 0x163c299874b1666 0x1d3423d8b310aae 0x126436d83311172) (w 0x12444d283690e82 0x2cc612a883c8fdb 0x2cba59ac2cd0452 0x24cc10584bd116a))) (q (q (w 0x21f441e88990ea2 0xa6c2e6894f0ade 0x124405f84310826 0x163c3ec81728ea3) (w 0x2a6410585570542 0x2124167883b0476 0xcc446188b9023a 0x3543a084990db6)) (q (w 0x269424887ed0ea2 0x27bc44240d5817e 0x6ec0aa80511112 0x157c05c834882e7) (w 0xb341058751897a 0x15bc43e883d0dfe 0xda4491894f03e2 0x20ee05f829b0b9a))))) (q (q (q (q (w 0x1f3c20b89ef0869 0x694318862f0ff6 0x4143a6884988f6 0x2a644898172916b) (w 0x18c4010861282e7 0x11ec42481a501b2 0x1d844a3874281b3 0x1b6c06c874c9093)) (q (w 0x2fc09a88b502e6 0x1ffa06cc74102ee 0x158421a874506d6 0x11ec424874a82e7) (w 0x15ac3a6850b0a1a 0x1d04218841308b2 0x5cc25d87429093 0x11ec2b087450c4e))) (q (q (w 0x18bc3e786310fa2 0x3644244173834a 0x2fc4d280d51076 0x25dc581820c81b3) (w 0x29ec42e81ef0a76 0x105c2b089090e8a 0x22d431881750ff6 0x1af43a0847d0966)) (q (w 0x10c406a883b01b2 0x28c206ac0bf134a 0x3661968327062e 0x208a106c30f06fd) (w 0xa6c07689a1134a 0x9d45808132865b 0xc5c10282cd01b2 0x26941b440d98536)))) (q (q (q (w 0x39415980d886d3 0x157c10288de81b3 0xc9c1a58349059a 0x20f437f4627825a) (w 0x7ac31381331047 0xa6c21880d912b6 0x97206cc0f701ca 0x10c406c85d70662)) (q (w 0x256c0f5887c81b3 0xb440e783170baf 0xcb41b480d9129a 0x20543a840d98536) (w 0xc9a196c2050416 0xb321b4c2cb13b2 0xcb414d894f107a 0x7c414d82b70b9a))) (q (q (w 0x26944a788231246 0x51c59a432d8536 0x4ca0a3c2b30536 0x2bc0a3810106d2) (w 0x256c0f5883c8267 0x4ce14d82cd0266 0xbec2b0837f0d95 0xace2b087aa828f)) (q (w 0x4cc1058147828e 0x10c406c80d5065a 0x202459543698826 0x104c099820b06d2) (w 0x36419680af0862 0xc09081008267 0xc744464101815e 0x40409982390486))))))) (q (q (q (q (q (q (w 0x4ce06c8413065a 0x73c2eb8b19028d 0x35406c813305a2 0x5cc3a640d98536) (w 0x1d14285874b0e82 0x41406c87ed0ac2 0x51e06c8b248267 0x142c2b5814908b1)) (q (w 0x3642188413164a 0x6ec38c41338266 0xcb62c387da82e7 0xb441698b250a16) (w 0x364594813301b2 0xb3445c8b328267 0x126436d83310fea 0x17643fd86310356))) (q (q (w 0x51c10587410e9a 0x36406a81330d7a 0xff441c40d585be 0x1b430d40d991e6) (w 0x454373413380e6 0xf0c29841478c0a 0x133a1b4c4d1099e 0x165c57b437f8eb6)) (q (w 0x175e300865e8b9b 0x1ff447945d98672 0x1c6628f82f68c4f 0x1d6a3a8c5610f51) (w 0x1d6e26884cf005e 0x2c223f6c47b12d5 0x199420b47fd8a46 0x175c19d46658a3e)))) (q (q (q (w 0x15441e8854a902b 0x208e2e28a5087a3 0x50241cc01b0835 0x1fe4376483b9436) (w 0x23ca424c105021a 0x45431648b5908a 0x6dc13f858e9173 0x24261b98ada9187)) (q (w 0x12ec489c20b164d 0x268642e804b128f 0x142c56f864113bd 0x158411287910ce2) (w 0x198c3cb80730a3e 0xba406a83090f1e 0x276624c88d4934b 0x11ec4ec88c10dcd))) (q (q (w 0x4740908117134a 0xbda4d2c0d50612 0x79c1b8868707fe 0xba428585650f22) (w 0xcb619682d287ff 0x1e422b2c20b15da 0xffc2b289ef8ac2 0x147c45e86c706a6)) (q (w 0xba406a878f0f2e 0x2bd43fb868087ff 0x200420b8ad106a6 0x15e433886751016) (w 0xc2421883ff08f6 0xffe4d282e901aa 0x17bc33b82250f2d 0xa944da878f0556))))) (q (q (q (q (w 0x1fde1ff80d50612 0x11ec46288c10d51 0x35418483ff0fee 0x1fde429834687ff) (w 0x2c9a45ec50b0ac9 0x7b441e82cd0ab6 0x45c09987af15be 0x142c10585650242)) (q (w 0x10c417485610f56 0x106a099c3ff0e3e 0x4f42de87fb135e 0x142c16f8565020a) (w 0x1acc06985610f56 0x4ce06a83ff0266 0x82c2b2804b164d 0x15843c88afb0976))) (q (q (w 0x143416f84bf0862 0x251c37443ff8266 0x19823d7c11d0242 0x49c09684bb15d2) (w 0xd343d786950d56 0x15e4338880b082e 0x143421889d90ac2 0x1ebe462847b0612)) (q (w 0x1b2c367c1bb0d9d 0xfec15086070ca2 0xe0c59186e90ff2 0x20044e28ad10862) (w 0x22f433a81ef0d56 0x15842bc8b2102ea 0xffc23d88c50f5e 0x4cc28684bf05be)))) (q (q (q (w 0xaca1c1c0d50612 0xffe2188121128e 0xffc2b085650f55 0xb7c1c181330a1a) (w 0x13440ea891e87ff 0xd342b087ab0976 0x16f441887fb0836 0x1ebe0698105027a)) (q (w 0x1acc3d788bd0565 0x143406a82df07fe 0x2062099c3830266 0x19921c1c48508ee) (w 0x165c3cf43ff86a6 0x18c149824088ef 0x19962b086aa890b 0xdda3d7c5610dd1))) (q (q (w 0x121c34948c18662 0x269632c8550928f 0x276614b8295048d 0x197a0e3c1c711b1) (w 0x10043034a1b9392 0x2a66086813c9463 0x2b6e0ee83531069 0x23fa313c6270961)) (q (w 0x196455e48ff87fa 0xdac100860e95d3 0xd061a08afc95db 0x13a213dc27b05a5) (w 0x24b4157453d8a7a 0x91c453853c925b 0x209412984ce8a7b 0x2bd62b0872e914f)))))) (q (q (q (q (q (w 0xbda57bc5610d95 0x4740ae42f786d6 0x1845014afb85c2 0x21ae435841a80c3) (w 0x5024d5c2e11355 0x19c1204afd80aa 0x91c14f83768483 0x1f0c2694b01864e)) (q (w 0x2c0e14389448f87 0x1e24475c8eb136d 0x80c3cf40198032 0x14d458e42038646) (w 0xcc408e88c29613 0x2016402833c9633 0xbe405d846b0821 0x1d8a05dc29f116e))) (q (q (w 0x114c4be42f981de 0x1d8e14d8af888d7 0x2712413c2dd104d 0x13dc459497d85ba) (w 0x24625580909167 0x22f24e2c45115a5 0x22c443848bd85be 0x1ff628887fc90e3)) (q (w 0x272a569c5131611 0x13f43d449cb89fe 0x18c0a14af98a0a 0x2c762ab82d49613) (w 0x292a475c8eb0445 0x2c8625d85070a76 0x1aea4a4c94b1291 0x2762591c69b019a)))) (q (q (q (w 0x2766166822f053e 0xa2c594c2870bc5 0x2cce2ad82ce965f 0x156c29ec29f0a79) (w 0x2cd6105883d059a 0xab60848a010559 0xa3c4ab8aed0b01 0x28361b58a0c9403)) (q (w 0x4f22a7c54f096d 0xfec4e347b98f72 0xb42174aed80ce 0x2ce61b18983166f) (w 0xcea59dc20f048d 0x2702581c3371606 0x12c3ff49c1863e 0xc92489c50b1226))) (q (q (w 0x12444bf4235846a 0x22a610588a8864b 0x1ffa4bfc051142d 0x2b7a50bc34b068e) (w 0xa7c16a4b3d83da 0x39c3374b3f907a 0x263e073898e9683 0xc14157824b0679)) (q (w 0x2d0e1fd84d28497 0xeac00780130689 0x24221d5c36306ba 0x24261c9839106a2) (w 0x2d160a080570b35 0x1f125a3c04b05a5 0x2bf23e2c05706e6 0x43c3e24afd821e))))) (q (q (q (q (w 0xa9e15382228f8b 0x17042e189670bfe 0x2d2e1478b498282 0x2d2a5a6c50508d1) (w 0xa9a5a5c0670a0a 0x12da153c6010bb6 0x184431d891d0866 0xfec1478b4b054e)) (q (w 0x12b25a5c50500ce 0x2c9a256c399073a 0x8400c4b4f801a 0xa3c40240198a0a) (w 0xa4c33e402187f6 0x45c5864b51851e 0x3cc3314b0d85ba 0xba45624b5381c6))) (q (q (w 0x2d5e071862c96ab 0x1f1a33cc14f0cf1 0x24b40a14b5980ce 0xe42496c3070196) (w 0x2a441574b5b9332 0x29460338a50855f 0x24b2548c0af01fd 0x13e4397492d83ba)) (q (w 0x10d25aecaf90e6a 0xfc41cb44358922 0xa1419d4b5f87ee 0x2a8e0328aa296c3) (w 0x1bda5b1c283014d 0x1a40aa488d911a 0x2d9e02d851696cb 0xcf25b4c05b1319)))) (q (q (q (w 0x2d5a185c30b0512 0x1cec0ad4b5781e6 0x144c3994b6b885e 0x6c1ad47338a22) (w 0x16721adc3910716 0x13321c8c0cf0186 0xefe20183bf0776 0x1982236c40708d9)) (q (w 0x17450e4b6d81fa 0x3244bc859a943b 0x82c16b8b128193 0x25e616e8b3485af) (w 0x1f0e27b87c31509 0x26da542cb4b12ad 0x259c1fd828f0982 0x2102260c65912a6))) (q (q (w 0x1bc45c4841860e 0x29845ab815f02b2 0xf8c2a148b9837e 0xef4232848c9627) (w 0x11960548197031e 0x2542399c3fb0e65 0x15743ed832d0b0a 0x1ec418488e092a3)) (q (w 0x14444a882d5063e 0x2242470c7a50f0e 0x1c2c20284510912 0x32c3bc8a2f0d9a) (w 0x774350891f017e 0x2042350c7310f3a 0x1154170895195c6 0x191c2f786a10d5a)))))))))) (q (q (q (w 0x141c3ce81dd13e2 0x1e9445e873111c2 0x25244f848e18f0e 0x141c3ce87ad03ba) (w 0x1eda4a4c2010e62 0x1a8448f841b0976 0x1de406988310ff6 0x19c069890708a2)) (q (w 0x22f439884510ef2 0x112c2ac870e8d43 0x1f7c35686a1089a 0x22f447080b11292) (w 0x24ba350c7a50f0e 0x1ec43bc879301a6 0x1eb2387c5110876 0x1ede28887b11312))) (q (w 0x1c3c16f88e18e62 0x1e4a387c1250d5a 0x241e28888f908f6 0x27c432385c50281) (w 0x1e74398806703ba 0x1ab438785070a16 0x1e1c3508105024a 0x6a18f4a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,4169401036213244305413),(16,508960090515537961),(20,98967322140813),(30,84929621543246900267909127),(41,1261021641035620359),(48,31433842382078812268691473),(61,127006949040225),(68,108313439240333),(72,932341340871843994),(73,113260906021007),(75,562996687229329433),(76,7047484998006233858196),(80,62871189992352237745176712),(86,10551960982613777358867),(88,15503777959),(90,117108659953811),(93,75566202618122521378521275),(100,122414069709916001290829830),(106,761165517469425716),(108,454916894853079057),(110,1261054627659587589),(128,954848893044170887),(129,954862087519248519),(136,981897982156111924),(137,8412530502476195242009),(148,7932901679850289528979),(153,92915712581717),(157,31435023104297871358459912),(159,972895731307806868),(163,68914417101837637952241694),(183,12101573076292473503812),(184,9224371956933029240979),(185,6235715655576512004231),(186,828756900778885270),(191,68725181423645),(195,62870636581021727692275848),(202,6247229765882061438275931940732934),(207,119302783664152),(210,1585335794821480533),(213,1585335794821480477),(216,563012082338537532),(227,2150175606465360032561456377667590),(228,959382182505652377),(229,972895731106496665),(236,10920940921525658525704),(241,1387164214124249093),(242,10773132750418941878276),(243,65288783422203759506407569),(244,10773348927599370608644),(254,810742502202318980),(255,1026915284316102788),(257,32040297639329678275895302),(259,4169401061505099153430),(262,68725181227028),(265,1035923583082487942),(267,137454121820307),(269,3837193009700259790856),(271,576945348234292206862297530521),(274,1711436585461653564),(282,3910993502291873857566),(286,1026920232386887741),(288,270242368672964628),(290,4169401060401426366472),(291,102266259734690),(293,1441321209106374676),(294,1711543788650594349),(295,10920940892388331913241),(299,436899746759016496),(302,12752191651),(306,8744747577974843482260),(307,13577312602188096593959),(309,10551960975468025602070),(313,4612194980716322660377),(316,8191183127276483240086),(317,1076464776895651990),(319,16040902799),(328,508966136084504593),(339,130870057134768111030018056),(342,3209972179398599802899),(343,1607818055877165076),(345,15436054615),(346,56221839829148782371831961),(350,126457663250575),(351,176478126571600),(355,37782916828106975731023932),(363,127006345175209),(374,1878035133500973082),(377,103915929829531),(378,4169432588352093732872),(379,7342290587277540851780),(380,707149264137011284),(385,1387177408666705956),(389,175924880678941),(392,11363433064927097757716),(395,851279847053607069),(396,1031425481885720733),(397,508960089911500829),(402,8227684750022807035924),(403,105014904504479),(404,207994783005536658841307095046),(405,175925887311889),(406,8560329682882238136470),(409,999917878961823879),(410,1441214007326769197),(415,80273342496835),(416,32039855016569794759639046),(417,548888),(418,887298196832829572),(419,896305396087570564),(420,950348591616016516),(421,124804368744580),(429,812186592599971418776158175302),(434,116561924366468),(435,125358017388676),(436,1044961022799347876),(443,104465551319193),(447,70126147164364328347664516),(448,126457663250566),(449,2535563671855448907461402672087084),(454,1783483730447679532),(456,15089733919008555704326),(459,15053020595190753755202),(461,923326993851793540),(463,563012082607071317),(464,932334193106534532),(466,65894427121819315590430873),(467,986377388634980484),(468,1393944955634461165888940487110925186152833028),(469,1031444175731146949),(472,193520556818509),(474,12987985065750416695304),(475,229256563695693),(479,1044961022799651022),(480,972894631594926228),(486,127557644517529),(488,13577312604388730724400),(490,12987985065750416711748),(491,13577312602189103489072),(508,123314603042287727034376258),(511,4612194982366664163413),(519,1531292599561445461),(520,981902380739747986),(527,4612122918174482628676),(528,9224389969681868800149),(538,1540353673946251286),(539,270242367599198228),(541,127557778972856),(562,4300336354627565161153965176488072),(563,3449113),(564,12101532530699741241369),(565,122060220833945),(566,990912328840241309),(571,262463237929012188374643032068),(578,508939744919584785),(590,262472003637517751443241058334),(593,1481731011212910617),(598,122609909473438),(606,15436906723),(608,128452537766644901264826376),(612,107599010140684363212816420),(617,13577312604388730732585),(622,64382089111547529435299997),(624,163279154626568),(625,113260906135695),(626,131404995559591),(630,1071984270166769833),(650,1010265462141191375150966882370),(651,15089828501747556081668),(652,1711436585125765173),(653,62267022343054938212581510),(656,13134590744420476887108),(659,1878069770868924493),(660,14647106646730057334788),(661,13429734148748914294828),(662,13429788191944442740780),(664,15906472108),(668,1648378493358686254),(670,70126220951322479566332066),(673,131407076245678),(679,34156213156237184156172336),(689,27112816726),(690,1044962119492378774),(695,1130504673687732372),(699,208915598770235),(701,309519165960709828213360525348),(704,4169180355983011160084),(712,8412674663849263308932),(713,194073801728008),(714,62870046267194771252543621),(715,1787965337157812228),(716,14942340130748496445506),(717,1823994134176776196),(718,1842008532686258180),(719,9924825742699498405954),(720,14027423943),(721,702629718101041237),(722,436900847075950640),(723,4169401048307872350216),(724,11843318661460032880688),(725,3383583),(726,1044961022799618212),(727,54407860551667615931891737),(728,3318029),(729,131406807842994),(730,8117540287063797440669),(731,3350805),(732,307042076661112988414421516332),(735,10920940892388331929625),(737,3514649),(738,3547417),(739,3547421),(740,3252517),(741,3547423),(742,2150175607069896720337864199553028),(744,3252549),(746,10920981424784978264089),(747,3023169),(748,202864056565808),(749,3547433),(750,508960090381525012),(751,1585320400853270605),(752,1819512527466643500),(753,1842030525603495980),(755,229252201357332),(756,66499000599473590939918484),(759,3547445),(760,968375086901174407),(761,3837202016899514548249),(762,80273342496875),(763,8322359337),(768,3547457),(769,756685010740740136),(770,1026900988382969956),(771,436895898468261917),(773,3023177),(774,1044962122512515238),(775,127008962560166),(777,229254349103172),(778,7674552683927042113669),(779,4169401057654996279327),(780,954843394345042004),(781,80273342496892),(782,963857191877664901),(783,209463139803204),(785,10921215642752396894216),(787,3726679203736405581904),(789,15571001497),(790,80273342496880),(795,15571026073),(796,963850593599782998),(798,175930249560117),(799,3416421),(800,3449189),(801,3481957),(804,3383655),(806,1585320401255964703),(808,1035908187637710950),(812,3481969),(813,7969822190145161576581),(816,684627416702812184),(817,80273342496864),(818,126454038454296),(819,186923755413524),(820,1589822351347335190),(821,576949881743031782161312530582),(822,127557644394649),(823,810728206269186100),(828,69823472825457920598876313),(832,126459139768420),(838,21476401212),(843,1071984270167023791),(847,1941645),(848,481942341579096117),(855,4462669903023358581927225664348293),(859,117661570228375),(864,1387164214594281513),(871,55616823417928518548504709),(874,950360688592978068),(875,711649014467035166),(878,815235655193903188),(879,12349366422),(885,1603336998385786921),(888,127558852845743),(890,972894631594852373),(892,10469482549),(894,1878056573977665577),(895,12752167047),(897,122060220833942),(899,99517144924293),(901,118211795869846),(903,1044953321184256053),(905,8449563661043385147557),(907,1878069770869022805),(908,37783101295547712021250116),(910,1657393389933207569),(914,1878060425221546020),(921,1657386792460812385),(925,887298197302730884),(932,1387164214124453908),(936,15435956311),(938,828760199515095190),(940,7859069664260307075112),(941,8560320698774942154901),(942,1035946675980648595),(944,1035926876180766772),(945,125906229338245),(946,8781650096413811916950),(947,12101519022650443505689),(949,98966516506685),(951,815235655260749920),(957,1044962122311188615),(964,10920940892388331790341),(970,101716973289496),(975,1783483730783207455),(979,12101532534548031938567),(983,126454441107486),(985,84122774044796),(987,7181082665),(988,194065480204308),(989,3579091739243838603272),(990,104465954152598),(991,154487558414356),(992,1531292599292960788),(993,34156139364759487774007332),(994,51682885181447),(995,3579060201952221798408),(996,12618009843414641926169),(997,666600921283067928),(998,972895731106570438),(999,3383639),(1000,3416445),(1001,563012082338471996),(1002,8560320698775009591429),(1003,563009333559541852),(1004,131401304367238),(1005,1071984270166614182),(1006,544759509646406076895413289100),(1007,15571017881),(1008,972895731106177177),(1009,846777897163571333),(1010,56826191963905616159858828),(1011,127557845819545),(1012,37783101313563760603562032),(1013,37783101322573159686963280),(1014,4612122914322164924436),(1015,3121473),(1016,4612100382582011887636),(1017,65288635762643739615854622),(1018,101166211129494),(1019,7342632901535245418628),(1020,101167016435862),(1021,3416405),(1022,309519165997544756919495245870),(1023,1044962122311188649),(1024,3514721),(1025,2892097),(1026,436900846270644272),(1027,563012082338594869),(1028,12617949317),(1029,3449173),(1030,194067829268500),(1031,28723101744),(1032,8191327264456402321558),(1033,57429843203460139597349006),(1034,24763678768),(1035,689132662241525788),(1036,262470492037476332793191841836),(1037,828760199313670279),(1038,846777897163399315),(1039,959370087072440467),(1040,208915598770229),(1041,1950106469487812616),(1042,71335183677961894102401192),(1043,104464947290247),(1044,228704928890960),(1045,104465953898643),(1046,65287861030954679275782280),(1047,118761685827731),(1048,3416373),(1049,154485410668564),(1050,382843355278901268),(1051,118209849352345),(1052,1531270603892400133),(1053,3837283092686849622024),(1054,12819202210),(1055,193520556802065),(1056,454892702644117533),(1057,3579082728199984545812),(1058,3514709),(1059,1044936279962443912),(1060,6789203521437276774423),(1061,101715094011944),(1062,3394583729276255895560),(1063,8560329705974331129990),(1064,563000534983155732),(1065,109413756452999),(1066,4169419057209629024276),(1067,1711436584387575837),(1068,176475643224084),(1069,169334790922293),(1070,127008962560169),(1071,12415565848),(1072,65289927305006455886758020),(1073,12416393268),(1074,89464680070535919931039782),(1075,46733740654612),(1076,4169401060405453291540),(1077,163283181535252),(1078,4169419057209629024294),(1079,7969822186296669437973),(1080,828761847910023316),(1081,1044961022799610052),(1082,208915598639157),(1083,846777897162416149),(1084,972894631594852445),(1085,4462669911486872350414054800654482),(1086,828761848782536854),(1087,175930249445405),(1088,15571026101),(1089,3449161),(1090,3837359668177857445896),(1091,3837359667078345834504),(1092,3837359668177857462280),(1093,83572547723273),(1094,103366442377268),(1095,117110136406149),(1096,68916815471344631917691028),(1097,8744801638214412869768),(1098,3449129),(1099,68727060791341),(1100,1126030763625906338),(1101,1878069771674361916),(1102,1711436583582441549),(1103,117110136406173),(1104,229256563753020),(1105,194072191664188),(1106,563003285909930044),(1107,71335183677961894102442152),(1108,8560329705974331154566),(1109,229256563884092),(1110,101167217803412),(1111,436899747094724676),(1112,101167217795220),(1113,13134545706772720951337),(1114,235852022906965),(1115,137454121795771),(1116,65289853400915128582545520),(1117,65288783476258500376731781),(1118,15503532182),(1119,4612194980717128286268),(1120,11946680473),(1121,75566350228091811432489110),(1122,563003285439946777),(1123,169333179719700),(1124,563000536660877337),(1125,34088887427092),(1126,193521630584924),(1127,228706002673756),(1128,209464549187676),(1129,981897982156013608),(1130,563003286044246076),(1131,563003286044246069),(1132,123314344747336099095494722),(1133,2629913),(1134,127008962707640),(1135,138000387637410),(1136,11275165749),(1137,68726724927536),(1138,1040435979876712623),(1139,4612100382580132724744),(1140,3514697),(1141,279805884528780543951089467400),(1142,75564874335441879278280861),(1143,563012082606710825),(1144,153941761531912),(1145,186923755470933),(1146,810733700538114069),(1147,15571026089),(1148,563009333223923732),(1149,1022420481855627428),(1150,68725651185684),(1151,12101532540045590077457),(1152,1040432680938946695),(1153,153934379556884),(1154,12101519014403300991001),(1155,68726658080788),(1156,3657466509564609364549745593785629328673931268),(1157,153941761531924),(1158,4612194982366663901201),(1159,1004424227301474462),(1160,103366442524836),(1161,1040455773099204759),(1162,103915594285212),(1163,59243416400319521383055493),(1164,8449437547608159715461),(1165,12101573072442370629640),(1166,12101573072442370629657),(1168,8449437547608159789189),(1169,12148048020),(1170,3837359667078345818120),(1171,436900847076155412),(1172,436899747094724628),(1173,563012082338537492),(1174,3726481016211514793992),(1176,15301681193),(1177,131403989008559),(1178,14610298737421724516418),(1179,3023201),(1180,128106796458149),(1181,34156139369260889183748144),(1182,1040457421158686884),(1183,4169401060404446437384),(1184,1589827848435712068),(1185,3837359667078345834564),(1186,1819512527668027438),(1187,5756068766866458976280),(1189,2924841),(1190,101167217893526),(1191,828761849185280148),(1192,972895729361404054),(1193,3481929),(1194,9664077865),(1195,4169401048307872243732),(1196,563012082606768169),(1197,12617949348),(1198,3579082725447514095624),(1199,12752167062),(1200,1026940575633997924),(1201,1531277205324800068),(1202,279249566853939220),(1203,3481897),(1204,68173210828824),(1205,414377896640167956),(1206,176480005619772),(1207,238048428654640),(1208,810732055700734004),(1209,153941627314198),(1210,153941762547737),(1211,117661570228358),(1212,8560329676284497248409),(1213,756690507694317608),(1214,1044928033289609351),(1215,176480810377236),(1216,563012082338594876),(1217,8560320698775009263749),(1218,176473294159880),(1219,11843025890646184722440),(1221,137454927200415),(1222,1261037034399662085),(1223,66498779238544706425299091),(1224,97318457376933),(1225,270245116378267668),(1226,79173159100457),(1227,3579091736498750930966),(1228,180871340670984),(1229,8449599696438547349637),(1230,508929300431577108),(1231,954848893111279751),(1232,1040457422366646423),(1233,83572548050968),(1234,15680241428791619616816),(1235,7969952822021810364549),(1236,37783101282031964128772144),(1237,972865491113812116),(1238,12148007065),(1239,125352647761989),(1240,125355601207437),(1241,972895731105456151),(1242,810731502253547541),(1243,12101573076292473487368),(1244,3394583752915957219336),(1245,64079746868077093224218708),(1246,1261054626988498963),(1247,175929444237353),(1248,7047408394472645795848),(1249,8117540287063797440645),(1250,1035949974516048078),(1251,3579091732646768836616),(1252,29058629680),(1253,4612194980717128286244),(1254,119996218156275477900419097),(1255,1657386792460812368),(1256,1040457421158785193),(1257,153934379556886),(1258,981897982155882520),(1259,1585335794821406800),(1260,574461608994011161171470721160),(1261,153941627314184),(1262,53199193144132843315757192),(1263,1603372184301797477),(1264,208915598762076),(1265,12544348980005004877844),(1266,208915598639163),(1267,122609975918622),(1268,12818808862),(1269,238047019081750),(1270,8523368657784918950023),(1271,15435825239),(1273,12101532540046328512520),(1274,707149264137011296),(1275,108312969494662),(1276,8117540288163510395037),(1277,175930249535519),(1278,153941761663001),(1279,208915598639149),(1280,69823915200490680772403220),(1281,31433842382078812268691464),(1282,8117535783463230546077),(1283,175925082054687),(1284,8043753310768959029396),(1285,1711436584052203597),(1286,1477290092405784584),(1287,194065480204296),(1288,1819512527466668073),(1289,981902380337037398),(1290,279256163923705876),(1291,70126220694607953212260484),(1292,1950105370647273477),(1293,24763662384),(1294,12101532542244747419653),(1295,999917878961037335),(1296,8412688192243149996164),(1297,1878069770600489028),(1298,959366236432547868),(1299,1878060425221546052),(1300,2150158270771006118244577152696351),(1301,125906699329705),(1302,1004420928631373854),(1303,120960709206164),(1304,4169401056555014791185),(1305,118209849475231),(1306,31433842382079911780335624),(1307,37783101282034714451288105),(1308,69521167678161807784345734),(1309,120411020517574),(1310,118209849499807),(1311,999917878962176071),(1312,6789217068525815013509),(1313,1585320400517718047),(1314,999917878961578119),(1315,1878069769794723860),(1316,1071984270166999239),(1317,130857454854370),(1318,14966907031),(1319,193520556818449),(1320,1261055727171264537),(1321,7969822200040766210183),(1322,37783101295547712826540085),(1323,999917878962176153),(1324,7969961814927749488775),(1325,4169450606599229636625),(1326,69521204589670402033369222),(1327,2150175605558518084890695901233196),(1328,7969822189595405721735),(1329,34156213156237184021954608),(1330,7969822190145161560199),(1331,15369699497),(1332,68915560935102388437680260),(1333,6198813158030546354216),(1334,1071984270166999137),(1335,1585320400987488287),(1336,55616491367525793297211525),(1337,129757876101316),(1338,972895731307823254),(1339,7859128219301800099880),(1340,127008962560135),(1341,130857387728993),(1342,981897982155915292),(1343,119311306506264),(1344,972895731307823239),(1345,1531279404817883156),(1346,34155733464315227883773977),(1347,1126026915805282482),(1348,990910679573217413),(1349,12544222866020157857817),(1350,1067452079008948356),(1351,68725987065885),(1352,6641530511650326749316),(1353,972895731106570390),(1354,15503917225),(1355,846776247694598292),(1356,1261055726500126740),(1357,237502900961340),(1358,119304528494616),(1359,8781695141205238923414),(1360,999917878962176135),(1361,1333122667058069521),(1362,8191327264457945718919),(1363,122060220833927),(1364,70126147164364328817426564),(1365,972895731106242695),(1366,126457663250599),(1367,1040435979876712617),(1368,71637304344289428509073540),(1369,153933305790481),(1370,130857387729065),(1371,986407079945396372),(1372,79173159493713),(1373,990910679572709523),(1374,13577312605488242499632),(1375,6678405983748827086872),(1376,999919528296767623),(1377,229254953082900),(1378,127008090030249),(1379,2695489),(1380,13577312605488242360361),(1381,1711436585126035509),(1382,119860593524832),(1383,990910129816969369),(1384,1585320401323089951),(1385,279808000370424893023302664236),(1386,120411020517526),(1387,101167217819798),(1388,70126147096801536703266948),(1389,454910295165706260),(1390,12101532540046865457220),(1391,8560329682881567031432),(1392,238051851206697),(1393,122607895888022),(1394,8486506689886351196310),(1395,122060287959187),(1396,15680241429891131383856),(1397,4169401057655667286038),(1398,4169401061502011777044),(1399,7859141737249454194841),(1400,7969880750134456926341),(1401,12581147888162202624041),(1402,126455112196136),(1403,126454306889756),(1404,15435898921),(1405,972865491113812104),(1406,1261055727171215367),(1407,1071983720075411495),(1408,783720904035393689),(1409,14906410425567597281333),(1410,89464348029142593159110664),(1411,7969822190145161552008),(1412,153933305774097),(1413,12101532543345400348740),(1414,127004935659667),(1415,7969961814928219381896),(1416,111225344837137533896097839),(1417,131407076188334),(1418,1842030525804879918),(1419,2535563670948496279326199804018734),(1420,9224407986825600426137),(1421,1711436585126027349),(1422,138001461330070),(1423,15089819494548301324294),(1424,15504023759),(1425,6198808653876867432469),(1426,126455917502516),(1427,8523413693228685508742),(1428,15089945617330315075628),(1429,1035908187637710935),(1430,125908578402473),(1431,1842034377115516977),(1432,105016045478050),(1433,124807321944214),(1435,8117540287062857785477),(1436,70126147164368727669645445),(1437,1040433780048060578),(1438,70126220762167996480290949),(1439,842267699459670166),(1440,64381941429492603098791988),(1441,13577312604388730871849),(1442,122414069709913802066247684),(1443,896320791800758407),(1444,257507548209541083421793755144),(1445,34155733464305881229500437),(1446,12101573063096387575833),(1447,8523413693228685508771),(1448,92368641335345),(1449,959350843269759072),(1450,127008089907353),(1452,3579060201952892936217),(1453,3837283093786361249800),(1454,15436415081),(1455,15053020599039849799746),(1456,175926021578793),(1457,7674566190327676338225),(1458,55616491349509745386070151),(1459,123615875086324775648419849),(1460,1261037035473543173),(1461,4462664967282427803512542579458180),(1462,64381978300462753186365464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752319,get4 s2752319 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752319 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab42fa89190225 0xb5c092812b0e62 0x253c41e887d0dfe 0xb6c3c9829b0e2a) (w 0x1fc0be479d8f0e 0x213431280630b8e 0x1b343bc847d0832 0x202407b80fd05f6)) (q (w 0x4c435685f5002e 0x8cc08281250256 0x1132119c0bf072a 0x153c356849108aa) (w 0x804058828f0be6 0x22f4168831f0e62 0xfec3ce823312be 0xa6c16d87ad0f26))) (q (q (w 0x1e1c28986a10e8e 0x8ce2b185b10f4a 0x2fc3d889070ef1 0x1e1c16d879d0876) (w 0x1c3c45e88e0872b 0x8cc27883950e8e 0x1de2119c7a50f0e 0xe5621d87b1118a)) (q (w 0x1cca2b1c0fd1231 0x1eb441086730cb2 0xe522d8c5110f62 0x1b321cac5b109e2) (w 0x11ec241877913f2 0x197440088cd08de 0x13c43d683fb139e 0x16c63c3856b0f62)))) (q (q (q (w 0x11ec27c83fb0fd5 0x144c28887b10f5a 0x16c422885138ef2 0x1e1c3c983950e8e) (w 0x1edc3a343958466 0xe5416f82db0e62 0x2b3c36643958d5a 0x11bc23d84830ef2)) (q (w 0x144424887d68b63 0x11ac28945b18b62 0xe543c987b10b62 0x4f2119c7870466) (w 0x141455e439581a6 0x144e147884088d7 0x25b22d8c7d10af9 0xee403f45f388f6))) (q (q (w 0x82456b810280ff 0xee62b087708207 0xa840b487770252 0x1b3c0b98619161a) (w 0x1dd2094c2dd023a 0x23dc286877d117e 0xc1c3b9877f0906 0x40c36e873d0d86)) (q (w 0x2bec0dd82df02b6 0xa843fc4103823a 0x40c039806d0c32 0x1dda081c2df023a) (w 0x2c3408b875d0772 0x5ce039806d0c32 0x1762350c483117d 0x209c149871d063e))))) (q (q (q (q (w 0x56c0f382f90d06 0x22ac31841e785ba 0x4743708a6f0bb3 0x12da356c3fb0a3e) (w 0xfec3ba851f0bb2 0x1fd410482f88bb3 0x176424c86e10252 0x4d40cf87730d5a)) (q (w 0x1dca094c77505ba 0x79c09287710d5a 0x4a63ba812902e6 0x152a0b9c5610eed) (w 0x15320f3c51f0a02 0xb1427442f98bae 0x13bc0e78b3a8a9b 0x19c50745d78976))) (q (q (w 0x163c1ee84028bb3 0x50c00d841c87bb 0x1fec31d85c501a2 0x1224236401b8c62) (w 0x1b3627c8b0a88db 0x14f626781ef0a79 0x1b3e098812b0689 0x86e144830d0435)) (q (w 0x1c3e12689e50719 0x1cce25d850709cd 0x10bc2158461091d 0x1e762ae83c088c3) (w 0x120c30c8a050029 0x14b200ac46f08f6 0xcca296c5e30c9e 0xb444af86dd0b12)))) (q (q (q (w 0x178e170829b024a 0x257c2f1894f1079 0x1c043b8819f024a 0x178e14d82e1026a) (w 0x18643b186ad0ee9 0x21f43be877f022e 0x253c2f187730e02 0x2a5c17d82e114a6)) (q (w 0x8440b946ad8536 0x3b436e810105a2 0x178c14d82e10d5a 0x20f40a4894e8203) (w 0x52614d82cd05a2 0x14cc28f8a7b0ee9 0x1c9c2828ac909a6 0x19642b087770416))) (q (q (w 0x1dfc1fd84b70c6a 0x1b840a484990efa 0xa6c17087011182 0x40608085e30ee6) (w 0x1dfa0a4c50709a1 0x40439e85e391de 0x1df417088dd0eea 0xb842b5850b0e4e)) (q (w 0x54459e86188d5b 0x22f458689790242 0x1ab417087010a16 0x14cc50d8ac882a3) (w 0xc24147877514f6 0xfec080873d11de 0x1dfc0a887270a0a 0x1c9a0a8c77d0ee6)))))) (q (q (q (q (q (w 0x4941dc46ad952a 0x5ca1dcc1510eee 0x1b7609a819f02a2 0x1dd409486a10d85) (w 0x1cf418486370a1a 0x1dcc3bf877d0202 0x1e240b380da8253 0xc842db82ab05da)) (q (w 0x15e423987fd072e 0x14d429b852310ae 0x225432c8ac90aa2 0x17ec2fe88310fa2) (w 0x1dcc1fd833d0bf2 0x1d3c3bf828f0612 0x40439e81350ef2 0x1df4094872709f6))) (q (q (w 0x1a0a06dc1510eee 0x144032815d037e 0x1f843b883710b4e 0x1fd42ae82010ee6) (w 0x1b8408187271182 0x5443bb82e101b6 0x81a06dc6dd0efa 0xee406d410186e2)) (q (w 0xb6c4ed82b681b7 0x1cf417d85c10536 0x19c47789590982 0x1ab427f80db0d46) (w 0x1dcc3bb877f0efa 0x158406d843108b2 0x2fc43841038eea 0x4a60a08143020a)))) (q (q (q (w 0x54616f850b15bd 0x285a0b3c0271125 0x82c116897d00e6 0x1cfa103cb0d05ba) (w 0x253c3a586db15d6 0xdac2b482cd107a 0x1ec05b8011020a 0x13aa176c127015e)) (q (w 0x4421dcc1cf03a6 0xad22d3c4a5093e 0x90c0e681d10472 0x1c3428383688487) (w 0x74c0e6823911de 0xb8441b42398e36 0x90e1738242856b 0x1a6415a85610e09))) (q (q (w 0x16de147860286d3 0x1a0e0e981cf169d 0x1a0c30182390e3d 0x90c33783690e22) (w 0x1c0088699056a 0xa3c19d4243801a 0x3442742b58c06 0xd6a1b4c1d3039e)) (q (w 0xe2a1adc51f0a8e 0xfac3b2454786de 0x28fa1f5c1b707ca 0xf641c046838922) (w 0xbec184888c8d33 0x74c0e685ac8d5b 0x1b7640a8abc8b5b 0x18142fe851f1349))))) (q (q (q (q (w 0x211c141850d0676 0x4145ad80510452 0x73c0e682df0dbe 0x4400680070486) (w 0x2474563833a8ecb 0x16dc36e4789851e 0xdac3c486028b6f 0x4427484ef0a16)) (q (w 0x74c0e7800d000e 0x142c2db47898486 0x34003801109e2 0x4417282b48b6f) (w 0xcda15ac00d000e 0x18f437b82b50d5a 0xad638f863b0c02 0xdc454287650de5))) (q (q (w 0x1c7c12184f907f6 0x1c0c4ba8a2e8d5b 0x17ec23386ad0c72 0x12dc248846f0c7a) (w 0x233423d861907f6 0x1c38f8243056a 0x1bda356c00d0022 0x1ae40e686ad113e)) (q (w 0x233423d86190906 0x44003871f056a 0x10142d946ad801a 0x1e2429985b706d2) (w 0x11ec30c86ad0e22 0x4438f82b5119a 0x74c006800703a2 0x7442d98a6c856b)))) (q (q (q (w 0x1bda2dbc40503a6 0x141c30182390226 0x3400380110a16 0x1c442db871f0486) (w 0x78410142398862 0x160450186050076 0xa3c2828a0112ae 0x180c36b80d300ce)) (q (w 0xb6c16f812f0cde 0x744008825d05aa 0x1c540e7800d000e 0x1c04388831f0486) (w 0x211cc2b50472 0x2ac087849711b2 0x5e45a580190a2e 0x50c0a088cd096e))) (q (q (w 0x17f42e08635067a 0x1814033828f0982 0x2c9c27885070c06 0x1c4411c870506d2) (w 0x73c00680070022 0xfec38a86fb03a6 0x2d2421b40018486 0x4143018067051e)) (q (w 0x4412e82d505be 0x73c006800703a2 0x1c7c27c83090486 0x600082b5063e) (w 0x437b82db04b9 0x2b6a000c2b5063e 0x20c40f1400d81a6 0x2ae477866e8033))))))) (q (q (q (q (q (q (w 0xcf2000c0010e11 0xa6c430410f8526 0x21cc286860282f3 0x1c5c19d8961051e) (w 0x233431d86310c02 0xe841a584510c32 0xd1400a83a70736 0xd1c0bc861b0002)) (q (w 0xe9c1d08acd0692 0x18620e8c0010736 0x11542288661118a 0x285437a861883a7) (w 0x494259866108f6 0x111c2258491020a 0xcdc2ff880103a6 0xd140e8866f0612))) (q (q (w 0x186c5668349068e 0x41cd83a70742 0x17844de8b4483a3 0x225c19083230b8a) (w 0x233436b863b0036 0x186451981050cc2 0x114416d895f08aa 0x74418f833f0bea)) (q (w 0xd1430d80150536 0xe9c1cd83a1159a 0xd241a381790002 0x21e446b40158002) (w 0x18640008349068a 0x12440928661118a 0xd241a384470896 0xe9c1cd83a1159a)))) (q (q (q (w 0x74c00a866f0002 0xe9c1cd83a1159a 0x186c00a866f0002 0x5e62858a16802b) (w 0x74606280d10b35 0x284a0e9c4510855 0xe841d380150ac2 0x10b20f1c0010736)) (q (w 0x8e62378483144a 0x19444b089d10c05 0xe9c27c84ff0a0a 0x41cd83a1068a) (w 0x2cac00081788487 0xe6c1d080151426 0x21ca0bcc001074e 0x175c0ff425d8a1a))) (q (q (w 0x13744a7823f1266 0xb6c53e8a25113e 0x164c21642b58536 0x5dc11c848f119a) (w 0x19c1a382b50c36 0x72433081790c06 0xe8456683450692 0x2cac00083a70736)) (q (w 0xe6c1d080151426 0x19420e4c001074e 0x29cc4b0423983c6 0x7fa15ac51d0a3e) (w 0x14cc491894f14f6 0xfec47c87eb017e 0x2b3414d82db08f6 0x90c1a28239056a))))) (q (q (q (q (w 0x72430d861902f2 0x41d0839b074e 0x23bc09986028393 0xe8400a8a130c36) (w 0x13fc00083a70736 0x21ca0ffc1c90cde 0x19440ff89610a0e 0xe841a2834b03c6)) (q (w 0x78e00083a70736 0x5e430181c90155 0x7fe22b83a48157 0xdc40ff8a850cc1) (w 0x258443985070ca2 0xd241a2834b0156 0x180c00a8a13159a 0x19bc0f1861902f2))) (q (q (w 0xe9c1d0839b0392 0x50a055c61b0002 0x18e20bcc1410652 0x18e20e4c0e101e2) (w 0x26fa0f1c1170242 0xc3c0ffc57d0fde 0xf0449c842a8473 0x1f9c113815a8487)) (q (w 0x88a113c2e308aa 0x11fc25c422389c2 0x1ed2171c3f7056b 0x141c3ae4329937e) (w 0xd2e0188b36867f 0x27e05483df013d 0xe6e1fe82bf0655 0x265a080c4990201)))) (q (q (q (w 0x74a1d0c49707e2 0xb40e943a5880a 0x11320e9c4050062 0x5021d3c3e307ce) (w 0x2201bc057006e 0x15f21efc48b0912 0x65a18ac3150a4a 0x522179c19105e6)) (q (w 0x17bc46341498976 0x138622a87e687cf 0x245a292c4890851 0x115c0ac459386c6) (w 0x292439945b785c2 0x1dac0ff45d78976 0xe343cf8b6083ff 0x1f444fd824d139a))) (q (q (w 0x18ec31886010b8a 0x124425481a50db6 0x17d623d87470e72 0x166440c8a11140d) (w 0x12e432683f707e2 0x17fc31d89e5049a 0x16f42e185c50fa2 0x27fc295461988f6)) (q (w 0xfc449a840f0aea 0x192c23d83f707f6 0xcea207c7d10ff6 0x18ec300824d0f3e) (w 0x2794508840f0972 0x2d7a207c47b0fa2 0x103c31884b90c9a 0x274c085859b0b3a)))))) (q (q (q (q (q (w 0x18644e689bd01ba 0xe8c24740dd88f6 0x12ec4c1440f8732 0x13fc27c87430e8a) (w 0x4422bac1d309e2 0x186622f83db077a 0x10aa325c5d9096d 0x130c0d5834d102e)) (q (w 0x195432e863f1002 0x156428f841309a6 0x120c40b84288357 0x6aa328c41308de) (w 0x16c432a41ab87f6 0x158439f45b18ed6 0x1ab618683828cc3 0x1ae609181190cdd))) (q (q (w 0x19fa36bc0651249 0x1bd630a86f394b6 0x25dc1f283d9081e 0x1d0423784f10006) (w 0x141c3a1874d0a3e 0xfa437a46fb8e96 0x1d0427782cb0b1e 0xb2c30c83dc87d3)) (q (w 0x103c29d84ef07d2 0x1bca1eec46f0732 0x12b40d681a70b2a 0x1d0427782cb0b1e) (w 0x14cc2d88548834f 0x122c1e483bd034e 0x147c37d83dd0222 0x15542ac84070e9a)))) (q (q (q (w 0x25c422b83a50856 0xfec283874309e2 0x11bc3a0862b0e96 0x6b628f87ea834f) (w 0x1b6c27784990355 0x117c2c780a10596 0xd7c448840308c6 0x25c4211802b004e)) (q (w 0x1c8428f82910cfe 0x2d543a681ad0a66 0x11bc0d3834d08ae 0x1d0c3a5874107f6) (w 0x28631584f10a0e 0x103c0e082e102bd 0x19fc4b880270142 0x1d34390851f0522))) (q (q (w 0xd3422b8b550e7e 0x141c3a1874b034e 0x185420740a18c56 0x2844bb85a107ca) (w 0x1d3428f82910cfe 0xc22b8b550e42 0x18ac3a585070e86 0x25c40d3835f069a)) (q (w 0x24dc26940a1824a 0x163c25586db14de 0xb2c17b84ee834f 0x44428f853b034e) (w 0x1cfc1a6835f0e9a 0x10bc2aa8559080e 0xfec0508429145e 0x13c428387430e96))))) (q (q (q (q (w 0x2d5439089710c56 0x20ea050c4570e82 0xc07f4111820a 0x6ae1fd8ac8834f) (w 0x16fc20a803702f1 0x1a7403384690286 0xa3c1fd85050e72 0x197c2ed85c50e42)) (q (w 0x280a01bc6571106 0x134a0d6c1df01a2 0xf0c0b341df8c16 0x59e0fa84cf09a2) (w 0xbde28f84f30985 0xf2623d88a30961 0x112a1eec7b90971 0x19bc07f837d0d72))) (q (q (w 0xfa62d3844881ff 0xe0651d8ac10701 0x108e02e80570b2d 0x111e2288405088d) (w 0x19c57e817908d1 0xb7c5628b2482f3 0x111c24644638e42 0x12b61de83a307b2)) (q (w 0xb262ae82c9089d 0x7a41aa801f0835 0x7a61a78962803f 0xd56150812b05a1) (w 0x222220dc0f3134d 0x112c224836b0922 0x147c51386548963 0x2062277c4f50e3a)))) (q (q (q (w 0x205c416453b892a 0x143433645958d7a 0x2b4c3a18ac90e42 0xc540b281630a3e) (w 0x1f4432c817b0afa 0x18ec31886350b8e 0x1d2c27c83fb096a 0x38c07f830f0e8a)) (q (w 0x2fc079881701de 0x1fcc1f483ad0782 0x124420984310e72 0x114c32881250e06) (w 0x3fe3a68741080a 0xd1a1f4c0f91681 0x111c5538703015e 0x69e00581a688a7))) (q (q (w 0xea21e9c3d31031 0x131c4828a1d07aa 0x18fc4a9863b0986 0x13d42de85c10b8a) (w 0xa5c16f81748753 0x19fc03381870e42 0x2fc37b8b090286 0x11c02187450752)) (q (w 0x2a043a189ed06d6 0xd341ae86cf0776 0x2a24517842707d2 0x1bdc3a3873908a2) (w 0x1a7423785a7075a 0x1af4239840501fe 0x2c5a0c3c7410906 0x27ec19d833d0646)))))))) (q (q (q (q (q (q (q (w 0x61e0c3874c8753 0x11445448453145d 0x11bc0c383ad880a 0xfc452141878dee) (w 0x12ec05b85b287ab 0x1d0c3a2866f14f6 0xe2c27f84f90aea 0x4f405f83a5069a)) (q (w 0x18ec31985c51106 0x10143a588cd07f6 0x4140c380ff0d3a 0x2a9c381836b0e82) (w 0x29fc21440b7888e 0xac1e2836487d3 0x1cdc17486b286cb 0x8842998afe888f))) (q (q (w 0x11da2bac28f1592 0x165a23bc1070216 0x2ea2d0c1070216 0x9f416a45b1907a) (w 0x16c2305c20f0d2e 0xa6c25d82d505de 0x10242aa823b0022 0xada2d8c0b9081a)) (q (w 0xb0e14d82ef0586 0x1ef4158837f09a1 0x155400284bb0176 0x2e605c840d0812) (w 0x2cc05c82c30b61 0x2e446f855e8173 0x8fc00884bb0536 0xc3c36140b98476)))) (q (q (q (w 0xaec074875a8177 0x91c0fb84cf04c6 0x4414d84bb041e 0x16342af42b18172) (w 0x2bc05982c385aa 0x12ec15884e90536 0x133c13182ba8167 0x1bc412342b183ee)) (q (w 0x4405c80b30562 0x14c2008c29b0976 0x133c3ad83610562 0x8441a381fb09a2) (w 0x12ec27484e7039e 0x133a059c0110536 0xe7429888730e26 0x12ec46f855f0822))) (q (q (w 0xac205cc0110536 0xa6c25d81f70eb6 0x13aa05cc0b9039f 0x83c29f860b0d6e) (w 0x2cc14d84bb0172 0x6000871a8167 0x260c1a240b38166 0xd1c0fd80b989a2)) (q (w 0x12ec27484e70422 0xaee05983690022 0x7ec177c0ab0c59 0x109426840b98172) (w 0x20f42af81f70562 0x13ac02582d50b1a 0xa6c25d80b90422 0xaec05983690022))))) (q (q (q (q (w 0x12ec00880b88167 0xdf43bd40b98002 0xd8429884ce83ef 0x12ec1a289f70563) (w 0x7ec00a862c8577 0xee40e782bb09a2 0x2cc0fb80b90022 0xac426842bb8976)) (q (w 0x440e7834703f6 0xaec25d81f70172 0x16b455440118166 0x2e40088007039a) (w 0x1e25d80b303ee 0x2942008c985137d 0x2402059c9bf11b6 0x253c3aa40b98242))) (q (q (w 0x3dc17741cd8536 0x141c00341cf81ca 0x1cdc0d58798800f 0x29e417741ab8f6a) (w 0xac61d584cc83f7 0x1bc40f78b3f048d 0x1aea15dc509127a 0xd16393873702fe)) (q (w 0xda60a48a8d14e5 0x1c22c88bd0756 0xbbc0fd804b06fa 0x141c19688528773) (w 0xcb6025821105c2 0x7ee17781fb0772 0xda2212c32d05dd 0x2a143be4369800e)))) (q (q (q (w 0x1c9c351873d0ee6 0x11ec1fd86d68a7f 0x1c843a0867f0a0a 0xe6a2aac74d0e96) (w 0x1acc33d847b0612 0x20d406989b50d36 0x1e0229fc53f0aaa 0x1cfc352878d118a)) (q (w 0x754051853f0ee2 0x12ec28384cf114e 0xf0c1dd834d000e 0xdac0078369078a) (w 0xbbc023804306fa 0x122c0d34369884a 0xeee2ae879d084e 0xb5441e852f14e5))) (q (q (w 0x1c1b483ab0776 0x7ec00782110002 0x7ee21282ef0096 0x14f21b4c3ab0575) (w 0x12ec15d82c30786 0xda42088ab50a12 0x41be804b03f6 0x7ee177800f0422)) (q (w 0x10ac2138489034d 0x2ac40a442bb880e 0x141c25d83ab0562 0xf2c1e28a728563) (w 0xdf60748b6c86d3 0x15f413483b31031 0x9344f2833d066e 0xeee28385d68767)))))) (q (q (q (q (q (w 0x297a1e2c11b16c9 0xec425984b708e6 0x4ac28d882e8797 0xa1c58844258be2) (w 0x94403f45098e1e 0x78e09281e280ff 0xfaa128c0f506f9 0x1444296437d8956)) (q (w 0x144607c859287d7 0xe821edc3db0959 0x22c40e643a186da 0x12b642389d8839b) (w 0xab2030c28d00c1 0x16c0d642ad8186 0x6b628184c080b7 0xd6a260c9e10e1d))) (q (q (w 0x27841d9435b8a8a 0x1acc069874c8767 0xc2420a88a08a37 0xbcc12d81968a5b) (w 0x99417940298052 0x22417941978d3e 0x2c00181fa8113 0xe6425d885d1152)) (q (w 0x24177425b873a 0x27440f9837e8013 0x8dc48a42658976 0xd1c1a481ca86ff) (w 0xd2622d85788397 0x267222dc3f70bbd 0x11940e086a7136a 0x198a232c7730e56)))) (q (q (q (w 0xcfa29ec1190246 0x2aea19fc4e108aa 0x1764466453f81ce 0x8ec11f82988a8b) (w 0x1e8c37c886c847f 0x3ac017802d09a2 0x1f6403787b502aa 0x84c4c5861b09be)) (q (w 0x80402285570542 0x2ccc3fa87f904f2 0x1cdc08e8331036e 0x1b4c5188690805b) (w 0xb43cc81bb037e 0x2c12016c2e10f6a 0x77c3b340458a06 0x1162ed804483bf))) (q (q (w 0xaca13cc2010b01 0xa841bb42998a0e 0x15562c482ce86ef 0x163607880e10c35) (w 0x18922c9c5f70e6d 0x2b6a2d6c5171432 0x189a0e3c8f3038e 0x76c2ce45b187f6)) (q (w 0x164022861083b7 0x9bc0d540458f4e 0x1bf432e8865128a 0x184430488e90bb6) (w 0x166c57981c715ba 0x20d406b80c7008a 0x164c3b687b106a6 0x7743da828f0f32))))) (q (q (q (q (w 0x1bba0d5c7370f46 0x1e642488499005a 0x6ae14c81aa805b 0x2fc07685a3124d) (w 0x41408681cd0d66 0x1e6424c874d05b6 0x2b419185388533 0x16642ce86670ca6)) (q (w 0x16402f85cb0ff6 0x18c4238847911b2 0x22142a783a10c76 0x126414c8a6f0b62) (w 0xa3c2c9876d0f62 0x1eac00387a30e6e 0x1ed43cc83fb0e9a 0x1fe4033811080b3))) (q (q (w 0xfec02c86ef12d2 0x15843d58007135e 0x6ac3a682db0536 0x1ed42c987370f32) (w 0x1eac30687a280bf 0xdac1b88201035a 0x50c4ab85810b82 0x1e6402f87b5051e)) (q (w 0x146a056c73700ce 0x1acc22c80ad1102 0x17e02f84130862 0x1f2c2b0835300b1) (w 0x17c09a82a512d2 0x21941338944815b 0x23a42ed86fd0cba 0x166c56e86110c12)))) (q (q (q (w 0xd4c5798045038e 0x153a022c3fb051e 0x4463d18a7b0a66 0x164c3b687b1008a) (w 0x1e641fd8737051e 0x35c02f802d0f6a 0x2fc056874d018e 0x2bcc33340458566)) (q (w 0xa3c2c9802d0222 0x1ed43cc83fb0e6e 0x15843d5804500be 0x1c4d78058805b) (w 0x1eac016874d12d2 0xb602f81350ac2 0x7bc17940458266 0x65c53984cf06ca))) (q (q (w 0x75441a40598976 0x17e20980bf0eb6 0x2b6016814f1179 0x17c02c846f115d) (w 0x16625d82a50826 0x1641a6825b04b9 0x1e8c25d88dd015a 0x10c427c84ff0f56)) (q (w 0x1b4c2788215088e 0x11401687990c0e 0x1ed43cc83fb0d66 0x26bc1fd86cc808b) (w 0x142c28687b50f56 0x182202cc02d0f32 0x143402c87a31586 0x116447b4059805a))))))) (q (q (q (q (q (q (w 0x4d401684130862 0x11602280d300b2 0x1e8c25d816704c9 0x13c427c84ff0f56) (w 0xb9420980d50f6a 0xb601680450e9a 0x22ea022c7070f65 0x57c3d9841b0aba)) (q (w 0x1a430d405982b2 0x46430d405f80de 0x3d402c40698246 0x73202cc1350f2a) (w 0x2b607a81350f2a 0x2541de823f0145 0x7141bf831d08c2 0x26c41a58189081e))) (q (q (w 0x1f8c577894f13ee 0xa6c08b81210ec6 0x53407a80450f66 0x26b402c80ad0296) (w 0x7c4034404588ae 0x1dfc016878d044e 0x21a202cc923008a 0x11f404ac7b5135e)) (q (w 0x1e3427087990a1a 0x2fc022877f005a 0x16602c80ed0da6 0x1632056c0250c35) (w 0xb9c0ac815d14b2 0x1dfc016878d08aa 0xb43c68125008a 0x1b52063c0450efe)))) (q (q (q (w 0x1124522840d015a 0x1b544ca8622815b 0x18ec1b585db0896 0x1cdc55c84b71112) (w 0x1384278879900b2 0x54c056849100a2 0xb9c22a80c70296 0x1143bf802d0f1a)) (q (w 0xa7419f8a68815b 0x54c056805f00de 0x1dfc016878d0296 0xb9c0638059008a) (w 0x25604a8798815b 0x107417f834f07d5 0x18043fd83290616 0x12e429b863b0c62))) (q (q (w 0xa3c1fd893b14c6 0x12fc46e87ab0f6a 0xb43c68455012a 0x1b4c3cc847d09e2) (w 0x1cdc0ad80bf01da 0x138422a82e700b2 0x1143bf802d0f1a 0xb43c680ad024a)) (q (w 0x15ea022c0450efe 0xadc15c82fb03aa 0xe2442140598a3e 0x190c3398224812b) (w 0x2fc03387ba815b 0x12442d380c78782 0x10140c3870308a2 0x2bf206bc1050e7a))))) (q (q (q (q (w 0x2c7c28b8055007a 0x16b43f6403d81a2 0x9b4138803d0832 0x166440c8a110676) (w 0xf62498497072e 0x18c433a8a0b13ad 0x18c202ac7fb108a 0x105c1d789d7076e)) (q (w 0x1cf439f802d00aa 0x23cc00f821880ab 0x284419d826d00ce 0x2bf40e885cf0bc2) (w 0x18042e285db049a 0x279420c87390e8e 0x7e39f873d005a 0xe5c28b85450e95))) (q (q (w 0x18ec0d284970926 0x15439c8747003e 0x1cfc016841901a2 0x17340d2401f8e7a) (w 0x19d42e2880115fa 0x314068801f0cee 0xb439c87470832 0x7e02a873d0e7e)) (q (w 0x10cc1cb8b1f0279 0x279401e84970926 0x19d41268afd034a 0x211430085c50c62) (w 0x15400f86250ff6 0x1ce43a3873d005a 0x2d9c0a1401f8e7e 0xfe415a403d827a)))) (q (q (q (w 0x145424b8493072e 0x165402889b680ab 0x29bc21786db069a 0x200440b80a108ae) (w 0x195c32e80371106 0x85424183fb0aa2 0xa3c3a6851f0a02 0x1cf40c3873f08de)) (q (w 0x1fa2050c7450e82 0x1404050874107f6 0x286147874d0a3e 0x154432a87170e81) (w 0x4463a6851f0a02 0x21141808383082d 0x9bc2618645015a 0x19542df81d903ce))) (q (q (w 0xa3c28f85010ba6 0xfec3a040ad80ce 0x7a088c28f0222 0x28200fc41308f6) (w 0x147c5a140a18222 0x4463a085010e9a 0x4ce35e848303fd 0xd4c28783cd0e79)) (q (w 0x130c26b8215097e 0x28408886550c7e 0x217c280874d0a3e 0x5dc01b4111826a) (w 0xa3c09984d31276 0x1cf2099c3fb042a 0x1d020a5c47b030e 0x1d3428f81110266)))))) (q (q (q (q (q (w 0xdb44f941338a02 0x8ec130887a829b 0x22621787dd0112 0x7543078a0d0291) (w 0x2254110824f0402 0x1d0a0a7c0671106 0x54e45e89a109fe 0x54e0a984f90e89)) (q (w 0x52e3a0814b0e99 0x59e46687170c61 0x1d0c3a0874d0e96 0x13020c3c14b14ce) (w 0xa1c30087d10b92 0x18ec318830d03ca 0x147c45f89cb1276 0x13c43a583fb119a))) (q (q (w 0x1d0c0c3873d0876 0x1d343a082df14ce 0x61e00b82150296 0x20bc57383e10849) (w 0x2a820c4c5f10cde 0xbbc0988aab15c6 0xb7c0c4855d0542 0x17d43a64187830e)) (q (w 0x25cc1e041898e82 0x62439e80d7080a 0x17140c387210d3a 0x1d042d384b30c76) (w 0x155206bc14b0922 0xb8422581ab8aba 0x2ab206bc0d7024a 0xb842c482d300f6)))) (q (q (q (w 0x35c22283e10e82 0x624063873c838b 0x1d042d381c50d3a 0x12440c387210296) (w 0x221a063c0d70882 0x35e1fd8545143e 0x52c226836b110d 0x49406380510e82)) (q (w 0x52c02880d70d3a 0xfec0c38721018e 0x159c0ad41898e82 0x18c43fd8419017e) (w 0x1d041fd814b0972 0x3fc39e84f10312 0x35a07fc74b024a 0x1d2c07f869d00ce))) (q (q (w 0x31c0c387210296 0x1d2a06bc4f10e82 0x1c8407fc7430266 0x217c2b54189830e) (w 0xf1c24641c581ae 0x102c26884cd0052 0x24743a540298ab2 0x11341b5862112a6)) (q (w 0x1cf406e86db025e 0x1d0439c8747016e 0x61c39081c50e9a 0x13f43a241c7818e) (w 0xff416a888700f6 0x6f40fc867f064e 0xd3456c802909a2 0x106420b80bf11ea))))) (q (q (q (q (w 0x15742ac836b038e 0x6240978449089a 0x2dc39e80dd0db6 0x31c06b81c500ce) (w 0x1bdc0a581870e42 0x1d343a087390e8e 0x1d0449f874a8053 0x32450840b780ce)) (q (w 0x50c4f2887f0182 0x17143e8888302f2 0x18ec31886330c02 0xdcc1c383850972) (w 0x1d043a687390e8e 0x7c39f80b700ce 0x2de3a0874d0052 0x30644383fb0e95))) (q (q (w 0x31e3a089570e95 0x1d841c285750e95 0x156427880c706d6 0x170432c8967084e) (w 0x11bc21780bf0286 0x7c39e834d016e 0xa439f80670e9a 0x2b6407f40c78e82)) (q (w 0x10bc35e80f9018e 0x2dc2378483084e 0x7c39e8215069a 0x118c3a0874d0052) (w 0x1c6200fc0290e7e 0x23dc3a1876109e2 0x1cfc3a68a67152a 0x1d041fd801f0052)))) (q (q (q (w 0x18442b989c8816f 0xa3c282846909a6 0x120c05b8721006e 0xfec00f81350e9a) (w 0x2a5439040378e82 0x220c3668745169a 0x1cfc01b88cd0c66 0x1d041fd801f0052)) (q (w 0x2374592401f8e96 0x2de18786a0806f 0x31e3908b551649 0x326187848304ad) (w 0x31a06bc01f10bd 0x7c34e874b0222 0xdc3a180290e7e 0x7e014873f01ae))) (q (q (w 0xa624c866915a1 0x11ec53d853314c5 0x1d3400f84570e7a 0x2c943a0874b07f6) (w 0x44414785050e86 0x7c22a873f0e96 0x31e48988bc806f 0x1c8406a81530e95)) (q (w 0x115c39f873d006e 0x195a01bc01f08aa 0x29ec2998ac9029e 0x356282828f07f6) (w 0x1c8406a80a10e85 0x1a743a0874b018e 0x18c422d40a189ae 0x1d0406a872081af))))))))) (q (q (q (q (q (q (q (q (w 0x10fc42e40ff8d3a 0x1d0c07f8111917a 0x52c39e874b02ce 0x7c3a680a108a2) (w 0x59c39e40a18e82 0x7c3a684510296 0xbb433740ff8e82 0xcc4276861d10a6)) (q (w 0x22f416f8aaf0b0e 0x4cc390850b01fe 0x1d0c2ad801f0e82 0x1d2c01b80a10976) (w 0x35e29380d68143 0x4ce1f8836f1285 0xdd458f80951371 0x1d0c07f874a812b))) (q (q (w 0x1f142578b5a81ff 0x54e28b859d0846 0x2843a280ff0cc1 0x59e0508b2481ff) (w 0x7d40ba812b0029 0x156c26a85f103de 0xb7c286825d1126 0x150c46f858e802b)) (q (w 0x20f421e84ad040a 0x14bc26a417582ea 0x541cc817503de 0x220c33f838b069a) (w 0x221c319805100c6 0x1d2c1fd84f9119a 0x7c37b850d05be 0x1d143a080370d3a)))) (q (q (q (w 0x1cfc0a580ff0142 0x13f4060401582ce 0x1a7400a872100ce 0x2843a28741006e) (w 0x560b3873f0296 0x19d458d824d0a55 0x211432783970c02 0xe1420b80950c4a)) (q (w 0x2c6a04ac36f07ee 0x7a432783970a56 0x1f4420c824d163e 0x18ec31886010ff6) (w 0xdbc1ba809513ae 0x12fc0a584510e7a 0x1ce43a68741003e 0x165c28440958e8e))) (q (q (w 0x196420c80d1018a 0x18d430087fb0fa2 0x13e4466863b0c62 0x541ba809507f6) (w 0x1cfc228814b0e7a 0x2843a280ff02ce 0x1ce43a380370d3a 0x5600f874d0e82)) (q (w 0x12e200fc44305a9 0x237c45b40378906 0x42c58f4095848e 0x24d421181430282) (w 0x116c1ea89bd072e 0xf9415e40a18c9a 0x1d8c0f187bc8183 0x3fe24c864a818b))))) (q (q (q (q (w 0x51a0a5c47d0efd 0x258208dc1990236 0x6dc0b681478956 0x21c08d81bd1026) (w 0x101c17880bc8237 0x22c4b082470c0a 0x1c340d7808f011a 0x59e0968604817b)) (q (w 0x11b40a34175816a 0x62c0ba80bc828f 0x60c0de80850102 0x12844b040bd810e) (w 0xc9c05e4175894e 0xfb205ec0850e1a 0x2444b0409b8136 0xfb2048c489030a))) (q (q (w 0x1242a08281013a 0x181400781a90096 0x6f40468091131e 0x5b40438081017a) (w 0x10e021809a8093 0x10c02783d9014d 0x6dc13b827d04ea 0x18140b6800f0092)) (q (w 0x6f4048898f0326 0x23405e8081010e 0x12624485e88087 0x10e0218087028d) (w 0x5ac19384ab0369 0x2143868043048e 0x2f40248961011e 0x6d2021c087037a)))) (q (q (q (w 0x60404381bd028e 0x10c07386050116 0x21438683270102 0x15e416b823c8087) (w 0x5431887d10d02 0x1c3419388c5034a 0x1e8c23d8491010a 0x1dd4043878f02ea)) (q (w 0x23408d40438086 0x21438683271602 0x10e04080430d52 0x5c4151818d11d9) (w 0x258412386050ae2 0x1c34047808d0116 0x10c0408087010a 0x6dc0b481668093))) (q (q (w 0x2040de8049036a 0x1c3404283270086 0x1e3c46287a28087 0x23141bb86a88093) (w 0x25843c7848b0eea 0x5404781b308be 0x6bc04687a3062e 0x13e38681bd02d2)) (q (w 0x1dd435488c50f1d 0x13c0c880e701be 0x23418b80150f46 0x6f43868127035e) (w 0x13e19881690086 0x37c3ba80490d51 0x1f940c7801501ce 0x10c0de8169009e)))))) (q (q (q (q (q (w 0x1264f682ee8087 0x2bba027c56f0029 0xbba042c29b05b2 0x1dfa043ca6901c2) (w 0xbba047c78d005a 0xb4a048c1310256 0x1aca020c041007e 0x120c361409b808a)) (q (w 0xd74298409d88f6 0x141c25d8149099e 0xd3420f40a783fa 0x46e17c833c817b) (w 0x18dc3158455011d 0x8445a38a78828f 0x5a606d86a282cf 0x1df41fd828f0235))) (q (q (w 0x1dc20b5c3630e4e 0x1ca20b6cae7042e 0x12ec0fb878b01aa 0xf1c53941718a0e) (w 0x12ec59c87d506c6 0x196423541758a0e 0x1df414789bf0bfa 0x5c417781750e4e)) (q (w 0x1614533853302da 0x141c25d8a6d0afe 0x1c00a88c50612 0x1c9c06a877c82db) (w 0x231453381750303 0x6020c1c007002a 0x6060038015118a 0x61615580c30329)))) (q (q (q (w 0x1b64241846d0d75 0x1f3c40087c9119a 0x1c8c0c285e50bda 0x61618484bf01aa) (w 0x11b40dc81a7156d 0x1cd403387c70dda 0x12c1b581fb030a 0xbbc01a8a79008e)) (q (w 0x60405382170492 0x299c31b816d0306 0x161c2c28007002a 0x141c25d8a6d0afe) (w 0xdac54240479642 0x1c00a8a7902e2 0xbba0b6c7370f6a 0x5d625d821702ea))) (q (q (w 0x1ed406ac0d50e6d 0x184a023ca67008e 0x11ac42886550a5a 0x1a8c23d828f0612) (w 0x5429981750303 0x12ec536857f000e 0x11c34d86b30d62 0x5d653385070c6e)) (q (w 0x195c1a688830715 0x141423582bb0307 0x6041b581fb07f6 0x5d4005800314f2) (w 0x1ac4359869b051e 0x299c31b8b21008e 0x29b42998007002a 0x21ca023c5070976))))) (q (q (q (q (w 0x14141ce8ac90306 0x2a7434d83b907f6 0x29b4299841308ae 0x2c02385070976) (w 0x5d653c836b06f6 0x29e40ba832d08b1 0x161c1674175808e 0x12ec53682e1022e)) (q (w 0x27520c1c2a10a0e 0x85c2b68b210562 0x5d4177818308b2 0x5d602384bb000e) (w 0x5d20c1c1470d65 0x4a0bac4bb018e 0x85c2b68b210562 0x1fd20c3c0070976))) (q (q (w 0x2d6439a41898ad2 0x6240b681850dda 0x12c0b8836b0772 0xd41088a7906f6) (w 0x29c124818705de 0x31c0ba813508b2 0x11c25d8007002a 0x29e2988824806b)) (q (w 0xb0c2c5807b089d 0xbbc150840d0abe 0x29b401a81f70122 0xb3a01ac5070976) (w 0x20f42ae84390ad2 0x141c25d86f1012a 0x1ed4462877c82db 0x5d647180d482e3)))) (q (q (q (w 0x14bc023800102d9 0x61601a836114e6 0x60c4d183090235 0x29b42998b5102ea) (w 0x540a481f50a3a 0x2542088457000e 0x83c1b08a730a5e 0xc1cc897709d6)) (q (w 0xe7400084bb0a0e 0x11c01a8005030a 0x25544c3832a8237 0x1cd434783091116) (w 0x7d40ea811b0f6a 0x80400380150292 0x14bc04a841108ae 0x13ac107836114e6))) (q (q (w 0x141c001839912ee 0x6141ce80010976 0x46e0238035000a 0x138c0d185690ff1) (w 0x157408d80a90146 0x13ac10780951322 0x7d4012818512ee 0xefc53981490a5e)) (q (w 0x12ec1cc836906c2 0xc02380010a0e 0x5c43584025806a 0x60c0c0869a808f) (w 0xc24462816a8237 0x14cc023811b01aa 0x133c28e87d514da 0x21cc4fb802702a2))))))) (q (q (q (q (q (q (w 0x1428384bb004a 0x1c00a80350006 0x11ec30f8aca81ab 0x147406a814701b6) (w 0x1f541a689f7099e 0x1c00a802510e6 0xc00285070976 0x4440634005806a)) (q (w 0x2a1a012c4bb14ce 0x7dc4fb82a1081a 0x7a01ac5070976 0x25441e80b10aba) (w 0x428384bb0de2 0x7e539814904be 0x23742c282c50899 0x141c27384eb02da))) (q (q (w 0x52412f801f0976 0x16ca00fc00114e6 0xb04162860f0886 0x9e204ac4bb11ba) (w 0x1dcc275828f01a6 0x10fc39587970d4e 0x237404a854c8163 0x12ec04883630162)) (q (w 0x141c3ef8007002a 0x21ac2ea4095803e 0xe3c1b584eb0402 0x34c03385050946) (w 0x1e5c3538773051e 0x141c25d84510e56 0x133c2bf80348163 0x2b3201ac5070976)))) (q (q (q (w 0xe9c01a83c315aa 0xd3404a83bb0162 0x5428387df003e 0xcf200fc005000e) (w 0xc24282814f0bf6 0x1e5c3538035851e 0x141c31b87990e56 0xbba04ac007002a)) (q (w 0x1dcc1ae87d5030e 0x141c25d834d012e 0x25e3cc8007002a 0x14140a786570a95) (w 0x29e404b8a730a3a 0x1e5c395828f0a66 0x7f400189768163 0x1c539814904be))) (q (q (w 0x208c30840d59642 0x14140c4838f0dca 0xd3404b804b00ce 0x2c41b584e501aa) (w 0x25439587970d4e 0x7c28384bb1496 0xd43524097800a 0x5404b878b0e52)) (q (w 0x143cc801f000e 0xf1c33c8196806b 0x1c53988730a5e 0x141c25d8a4b0b0e) (w 0x20ac177409785c2 0x356000873b0163 0x147423282910d0d 0x29c267825904c6))))) (q (q (q (q (w 0x3541b08031004e 0x80404b834d06ca 0x59c4fa897709d6 0x2c8452586c70b0e) (w 0x36c395879702fe 0x1e6401a82e10c56 0x1c00a85070976 0x94002801f012a)) (q (w 0x1ffc21f80c6800b 0x161c16680078ab6 0x23dc10582df0aca 0x1c169401f8a16) (w 0x23dc10582df059a 0xa5c03b40078a16 0xb7c28581510456 0x13fc17a40258416))) (q (q (w 0x1e6418488e68063 0xa437640358d4e 0xa437340958f16 0xd404a80310f06) (w 0x94129822f00a2 0x2c3422c842d08de 0xb7c000834706ce 0xdac28588f70416)) (q (w 0x81a012c9770732 0x52014c61d03da 0xd1c057894f004a 0x41444c83310052) (w 0x12c21f85530ab2 0x13a454f87db149a 0x23dc003801f09da 0x400282df0416)))) (q (q (q (w 0xc2445f40078a16 0x30c2948152803f 0x18244db4025819e 0x1741ab80cf0032) (w 0x220c0bc401989fe 0x6b426985c10cae 0x140408983fb016e 0xa615280670a3e)) (q (w 0x19447f82a70c21 0xd628081de8063 0x72a025c8ef0029 0x2562028a2101c6) (w 0x25457880f30749 0x101422b800513da 0x78c48080aa812b 0x25e14d80f101c2))) (q (q (w 0x132405f81d51245 0x29e1a9863f1586 0x1b42063c9c105a1 0x20f44728317151e) (w 0x1e2c3768499008a 0x290443e8125023a 0x1ac405c80871012 0xa6c16d87970002)) (q (w 0x38e19788e481ab 0x1fb2088c317056d 0xc5c3be82b7017e 0x19da08dc00109ba) (w 0x120c187857913d6 0x1e5c424811b0da2 0xb6c14d80e30f6a 0x35439a87970226)))))) (q (q (q (q (q (w 0xa2414283ca81ab 0x46e24c89fb067a 0xf20a3c4571171 0xfc449a8397004a) (w 0x12cc25b83b108e6 0x2bf41da898d0b9a 0x1ac403382ad004b 0x1a3c08d86ed028e)) (q (w 0x170c40085f90656 0x17ac2f6883112a6 0x1eb43b483090552 0x77449887b50e6a) (w 0x17b201ec7350f42 0x11ec18486c1116a 0x1e843da803d0efa 0x35400a87350f2e))) (q (q (w 0x23ca01ec005000e 0x46e2f6884508f6 0x542f7867710e9 0x51e002800701aa) (w 0x252024c0910091 0x11bc0a34095824a 0x1df422880491512 0x157415086c10236)) (q (w 0xc2401e878b0f2e 0x1c39a80d5002a 0x1ac208dc0050f42 0x87c33585bd13fa) (w 0x114421d84050dfa 0x51e39a87b50612 0x1a3c36881c102b1 0x1fc41cd817f017e)))) (q (q (q (w 0x11c23d8455024a 0x77408d81470efa 0xf43c587350f42 0x543da83090f2e) (w 0xf6002800701aa 0x19aa04ac0010129 0x46e04880490542 0x543d0800d0ef9)) (q (w 0x27f20a3c2e10d62 0xc2437e8a930b7a 0x24b436883df0f6a 0x11443d08a8900ce) (w 0x24b43684149880a 0x124510806701ce 0x1e8422884050292 0x182431880248293))) (q (q (w 0x140c03386fd0b7a 0x1eb43b481dd055a 0x1ed418487970e6a 0x1ac40a381490f16) (w 0x35400a803d05c2 0x1c00287a10e6a 0xf62198010804b 0x19c5428801096e)) (q (w 0x26fc3c185ff07f6 0x12da06ac8ef0612 0x6b411184330c6a 0x7741fd8067150a) (w 0x35414787a30f1a 0xb6c06ac025002a 0x1aca0a3c0051262 0x51c0a4c6a911de))))) (q (q (q (q (w 0x541708025000a 0x534484414785b6 0xc2444d8608829b 0x30c4198138829f) (w 0x13fc0a7814d0212 0x11cc00c830907f6 0x2ca402a4109803e 0x196431d85190aa2)) (q (w 0x16f42e085c50fa2 0x108c1d089348273 0x15209bc0c3026e 0xc2409e8517101a) (w 0x20c43a440198032 0x4dc00c85bd0272 0x7c3e984730212 0x1cdc00cc3090a3e))) (q (q (w 0x1a6c39484ff07f6 0x51c39887230e5a 0xb840128007000a 0x1a6a02ac2db002a) (w 0x9400380050292 0x42616d801505c2 0x39c09bc0b70d75 0x11445178a890092)) (q (w 0x20044664049880a 0x11bc4688aca81cf 0x231428f87270092 0xbd2024c72d0e6e) (w 0x4e603385451366 0xeb405f849115d9 0x24c409c846f145e 0x1240008451080a)))) (q (q (q (w 0xb6c00a80550212 0x4e60028007004a 0x414325868316b5 0x1dd20a3c0670962) (w 0x343d141498bc6 0x4e40a4c149118a 0x9400380050092 0x42402a82db002a)) (q (w 0x4261fd814680ab 0xa6c00080e309b9 0x5361cf87268273 0x5405b86bb0272) (w 0x12639b872d0092 0x2540b4839f0e6d 0x1439680490d36 0x12602a8025000e))) (q (q (w 0x1ec22581ab0899 0x1aca03dc05512a2 0x11540cf86a9073e 0x10c4012800500f6) (w 0x4e61cf86a8812b 0x74c02582511245 0x1acc354813902d2 0x25409281310122)) (q (w 0x2560248025000a 0x53e09280970399 0x52608981490029 0x5220a8c1130029) (w 0x94002807b08a2 0x1ee04a80490862 0x526033828f0445 0x54e280810503ba)))))))) (q (q (q (q (q (w 0x44a0b3c1d3111d 0x10140a3416b8862 0x54c3ba8451028f 0x940b5801507f6) (w 0x14498807b012a 0xec10141538092 0x255c4b28a3503ae 0x34373828f0292)) (q (w 0x54c0a880d300ce 0x10c4119802509ae 0x1ec0978105012a 0x3602480051262) (w 0x35201dc10d01fd 0x1449882a5001a 0x1ee477878c8093 0x1940af81c10d21))) (q (q (w 0x1574460405180a2 0xd34537842b0dde 0x1440d688eb0c6a 0x115c14783fb01de) (w 0x14428986d280a3 0x1ec0ee88ef0d66 0x1402a800d1262 0x1460248169004a)) (q (w 0x254c373863514dd 0xd342ae83931182 0x25622b842f0852 0x299408b806f0155) (w 0x7042db806f82be 0x25206ac0ef08ae 0x1a24032839b08de 0x32436480ef01aa)))) (q (q (q (w 0x1e0c14787a30612 0x24c40b480510d52 0x154006804907f6 0x562028c025000a) (w 0x10c055406580de 0x1b9c08e83c514e2 0x2fc34481c10c2e 0xc2423d88510736)) (q (w 0x1e0c30387a30d92 0x23a021c3fb0d52 0x1442098043146e 0x9402a800d0092) (w 0x286c38e4043800a 0x1aec06a867d16a2 0x62024c0b70612 0x12434d83fb09fe))) (q (q (w 0x1cdc39487230e62 0x1cb40128055001a 0x53400380050086 0x14021872d0e6e) (w 0xc5a00cc025000e 0x1cdc05b86bb01c6 0x405c80871012 0x2c8a021c72d0536)) (q (w 0x11ec47c80bf0222 0x137409b40498536 0x1cdc28f80490e4e 0x10c396829b01c6) (w 0x2fc47c40438002 0x248a024c29b056e 0x19043e080bf13be 0xbec2be86711016))))) (q (q (q (q (w 0x11ec280851f0092 0x1fe448586a88093 0x18c456886e7135a 0x1f0431287fb0b8a) (w 0x6c2028c47b0536 0x14405f82b705f6 0x126016829b0092 0x14614783fb0191)) (q (w 0x120c11c406f8d92 0x23c35f8028811f 0x2dc34940298a3e 0xa60378029011f) (w 0x103c48784df0b1d 0x2642b7834b059a 0x16444d684570c56 0x1374014808501ea))) (q (q (w 0x12414d80e30206 0x4a2014c0430002 0xec0d686ef0b82 0x1e8c04d83fb00ce) (w 0x1952014c0430052 0x7541fd84d30e4a 0x147c35280971246 0x1e0c3c681130a02)) (q (w 0x6400a80430052 0x1c0028055001a 0x10d42c7400d804a 0x79c26985330712) (w 0x174c3148655043a 0xb340ea82011136 0xbec41e88df1246 0x4144048a4101e2)))) (w 0x135c05c876f010e 0x1e3c28f85010002 0x1cac147829b01c6 0x33)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163),(2,1892581),(3,1892521),(4,981897982155833478),(6,1892449),(7,119860593524871),(8,4169234399177667166216),(9,119860593524883),(10,1474612),(12,38386083223295722960106720208379183191),(13,1589821251701121029),(15,4612194980717128286261),(16,508960090515537961),(18,1892464),(22,8322211925),(24,257520847131480663132284821521),(26,34156139355743492426244121),(27,1585335794821365789),(29,3579060207450451075097),(30,279803164076765046957207134216),(32,104465953792135),(34,12147957884),(35,954846691403243573),(37,810716659987554345),(39,1130504672009945140),(40,563012082338177053),(41,1261021641035620359),(44,3732411555168788437774706762621020),(45,31435797935115607229014021),(47,689131017068421244),(48,3837107434709196111889),(50,65288783381669163501232241),(52,968358042658701436),(61,7895715425836689956905),(63,1207024624592855044),(66,117110136406169),(68,299484708734838878058368219269024609091728),(71,47153715338181028124303384),(72,14429642884),(73,113260906021007),(76,7047484998006233858196),(77,12147720216),(78,954848891298914397),(79,7637744768020833730696),(80,871594416375427377095166386201),(83,126037194979191857129234517),(86,566250630036050501543049970356173238771737),(88,855785094337577092),(89,4169356006814040449049),(90,117108659953811),(91,563012082607071261),(93,954848891298807869),(94,7268580168327473307728),(96,15436669071),(98,8449464570855392747606),(99,472948712162434025316034093064),(100,563003285104361501),(106,7859141724053636784241),(107,563005485268770893),(108,454916894853079057),(109,14228332628),(110,309517049934616048952525709337),(113,127005942497455),(115,235852828254300),(128,4169428084752130498582),(129,125358553358420),(132,534855084482230039971581206553),(135,175929444237329),(141,70428452361209934345863300),(148,10331005443125257904136),(153,3837386691425694507076),(156,68914380091244353000480792),(157,31435023104297871358459912),(159,972895731307806868),(163,534855084592869968167760633881),(165,954831297233788957),(167,69823399011458377453543510),(168,8412152194057900466201),(179,118211795656837),(180,14227767320),(183,12101573076292473503812),(185,126458064986196),(193,15570272280),(207,119302783664152),(210,1585335794821480533),(211,810733705035423879),(214,15680241424942858838024),(228,7896021699202881994838),(230,101167217688724),(231,99516339626118),(233,118211795525765),(236,10920940921525658525704),(237,123615100264526885496700934),(241,84122774044758),(243,111225787599531549271654441),(262,68725181227028),(265,1035923583082487942),(267,137454121820307),(269,4612154417530397818888),(273,31433842382078812268707848),(281,876630),(282,3910993502291873857566),(288,270242368672964628),(289,8597155632980245651604),(290,4169401060401426366472),(291,102266259734690),(293,1441321209106374676),(295,10920940892388331913241),(307,13577312602188096593959),(309,10551960975468025602070),(313,4612194980716322660377),(317,1076464776895651990),(319,16040902799),(339,130870057134768111030018056),(343,1607818055877165076),(345,15436054615),(351,176478126571600),(355,37782916828106975731023932),(356,999917328065257639),(369,193522435891277),(375,9798992004),(377,66497561681378247422673036),(379,13134644792563942072388),(385,1387177408666705956),(392,11363433064927097757716),(394,14020088508101261893661),(395,851279847053607069),(396,1031425481885720733),(397,508960089911500829),(402,8227684750022807035924),(403,105014904504479),(405,175925887311889),(409,999917878961823879),(410,1441214007326769197),(416,32039855016569794759639046),(417,548888),(418,954855490448695336),(420,1711436584253612092),(421,990910679572848773),(426,118209849376915),(429,6653432572926306143529197095141425),(446,7933032301282316247190),(447,12685009052),(448,8486502193434690511054),(454,1783483730447679532),(456,15089733919008555704326),(458,1261054628464893974),(459,15053020595190753755202),(461,436899745416683537),(463,563012082607071317),(464,53332153065494),(466,118211795779732),(468,6490680590218210865775342847918111),(469,1031444175731146949),(470,999920077985456290),(473,7708107968795103873711117114556476),(480,972894631594926228),(484,4612122919273994256444),(485,7139717697535322645810782765695020),(488,13577312604388730724400),(489,2150158271677700482952799449350159),(490,193520556695583),(491,13577312602189103489072),(493,121510464987343),(494,3579082725447514112020),(499,238052656455700),(500,8117526774611486359576),(508,123314603042287727034376258),(511,4612194982366664163413),(519,14832754844),(528,9224389969681868800149),(529,1787965337627672585),(539,270242367599198228),(541,127557778972856),(553,8191322759755786788996),(557,193520556744781),(563,3449113),(571,262463237929012188375112933380),(578,508939744919584785),(590,262472003637517751443241058334),(606,15436906723),(612,107599010140684363212816420),(622,64382089111547529435299997),(631,4612194981816908152849),(644,539070414997285363182006972952370163187792),(648,69218862224589580804358277),(651,15089828501747556081668),(653,810731504132595733),(656,13134590744420476887108),(658,8080646798916378140820),(662,15385147554161062486037),(669,17614238573113873849913672600012554271),(670,968358042658701408),(671,990910679572783251),(675,12101532543344930578500),(679,34156213156237184156172336),(689,8449568153646822473861),(699,208915598770235),(704,4169180355983011160084),(716,14942340130748496445506),(717,1823994134176776196),(719,9924825742699498405954),(720,14647012049144898576388),(722,436900847075950640),(724,11843318661460032880688),(725,3383583),(727,54407860551667615931891737),(730,8117540287063797440669),(732,307042076661112988414421516332),(735,10920940892388331929625),(737,3514649),(738,3547417),(739,3547421),(744,3252549),(750,508960090381525012),(752,1819512527466643500),(755,229252201357332),(759,3547445),(761,1445724206372921404),(768,3547457),(769,756685010740740136),(771,436895898468261917),(777,229254349103172),(789,15571001497),(795,15571026073),(796,963850593599782998),(798,175930249560117),(799,3416421),(800,3449189),(801,3481957),(804,3383655),(805,3579091732647842619414),(806,1585320401255964703),(812,3481969),(813,7969822190145161576581),(818,126454038454296),(838,21476401212),(844,126457864577158),(854,2535563671855448907461402873511982),(855,4462669903023358581927225664348293),(874,950360688592978068),(878,4169459613798484131888),(879,12349366422),(885,1603336998385786921),(892,10469482549),(895,12752167047),(897,122060220833942),(899,99517144924293),(901,118211795869846),(910,1657393389933207569),(936,15435956311),(938,828760199515095190),(940,7859069664260307075112),(941,8560320698774942154901),(942,1035946675980648595),(945,125906229338245),(975,1783483730783207455),(983,126454441107486),(990,104465954152598),(991,154487558414356),(992,1531292599292960788),(993,34156139364759487774007332),(994,51682885181447),(998,972895731106570438),(1000,3416445),(1001,563012082338471996),(1007,15571017881),(1009,846777897163571333),(1016,4612100382582011887636),(1018,101166211129494),(1019,7342632901535245418628),(1020,101167016435862),(1021,3416405),(1022,309519165997544756919495245870),(1024,3514721),(1025,2892097),(1026,436900846270644272),(1027,563012082338594869),(1028,12617949317),(1030,194067829268500),(1031,28723101744),(1032,8191327264456402321558),(1035,689132662241525788),(1036,262470492037476332793191841836),(1037,828760199313670279),(1038,846777897163399315),(1039,959370087072440467),(1044,228704928890960),(1048,3416373),(1049,154485410668564),(1052,1531270603892400133),(1054,12819202210),(1055,193520556802065),(1057,3579082728199984545812),(1061,101715094011944),(1066,4169419057209629024276),(1067,1711436584387575837),(1068,176475643224084),(1069,169334790922293),(1073,12416393268),(1075,46733740654612),(1076,4169401060405453291540),(1079,7969822186296669437973),(1080,828761847910023316),(1083,846777897162416149),(1088,15571026101),(1089,3449161),(1096,68916815471344631917691028),(1098,3449129),(1100,1126030763625906338),(1101,1878069771674361916),(1102,1711436583582441549),(1103,117110136406173),(1106,563003285909930044),(1110,101167217803412),(1113,13134545706772720951337),(1117,65288783476258500376731781),(1119,4612194980717128286268),(1120,11946680473),(1121,75566350228091811432489110),(1122,563003285439946777),(1124,563000536660877337),(1125,34088887427092),(1126,193521630584924),(1127,228706002673756),(1129,981897982156013608),(1130,563003286044246076),(1135,138000387637410),(1143,563012082606710825),(1144,153941761531912),(1149,1022420481855627428),(1150,68725651185684),(1153,153934379556884),(1158,4612194982366663901201),(1160,103366442524836),(1163,59243416400319521383055493),(1164,8449437547608159715461),(1165,12101573072442370629640),(1168,8449437547608159789189),(1169,12148048020),(1171,436900847076155412),(1172,436899747094724628),(1173,563012082338537492),(1178,14610298737421724516418),(1181,34156139369260889183748144),(1184,1589827848435712068),(1186,1819512527668027438),(1187,5756068766866458976280),(1189,2924841),(1190,101167217893526),(1192,972895729361404054),(1195,4169401048307872243732),(1197,12617949348),(1198,3579082725447514095624),(1199,12752167062),(1202,279249566853939220),(1205,414377896640167956),(1206,176480005619772),(1207,238048428654640),(1213,756690507694317608),(1214,1044928033289609351),(1215,176480810377236),(1216,563012082338594876),(1222,1261037034399662085),(1225,270245116378267668),(1228,180871340670984),(1229,8449599696438547349637),(1231,954848893111279751),(1236,37783101282031964128772144),(1237,972865491113812116),(1239,125352647761989),(1242,810731502253547541),(1245,64079746868077093224218708),(1246,1261054626988498963),(1247,175929444237353),(1249,8117540287063797440645),(1250,1035949974516048078),(1251,3579091732646768836616),(1262,53199193144132843315757192),(1265,12544348980005004877844),(1267,122609975918622),(1268,12818808862),(1271,15435825239),(1275,108312969494662),(1277,175930249535519),(1283,175925082054687),(1284,8043753310768959029396),(1290,279256163923705876),(1296,8412688192243149996164),(1297,1878069770600489028),(1298,959366236432547868),(1300,2150158270771006118244577152696351),(1301,125906699329705),(1302,1004420928631373854),(1303,120960709206164),(1305,118209849475231),(1308,69521167678161807784345734),(1310,118209849499807),(1313,1585320400517718047),(1315,1878069769794723860),(1319,193520556818449),(1321,7969822200040766210183),(1322,37783101295547712826540085),(1323,999917878962176153),(1324,7969961814927749488775),(1326,69521204589670402033369222),(1328,7969822189595405721735),(1331,15369699497),(1332,68915560935102388437680260),(1333,6198813158030546354216),(1335,1585320400987488287),(1338,972895731307823254),(1339,7859128219301800099880),(1343,119311306506264),(1344,972895731307823239),(1345,1531279404817883156),(1346,34155733464315227883773977),(1348,990910679573217413),(1349,12544222866020157857817),(1352,6641530511650326749316),(1353,972895731106570390),(1356,1261055726500126740),(1357,237502900961340),(1360,999917878962176135),(1361,1333122667058069521),(1362,8191327264457945718919),(1365,972895731106242695),(1366,126457663250599),(1369,153933305790481),(1374,13577312605488242499632),(1375,6678405983748827086872),(1377,229254953082900),(1380,13577312605488242360361),(1381,1711436585126035509),(1382,119860593524832),(1385,279808000370424893023302664236),(1386,120411020517526),(1387,101167217819798),(1392,238051851206697),(1393,122607895888022),(1394,8486506689886351196310),(1396,15680241429891131383856),(1402,126455112196136),(1403,126454306889756),(1404,15435898921),(1409,14906410425567597281333),(1411,7969822190145161552008),(1415,7969961814928219381896),(1417,131407076188334),(1418,1842030525804879918),(1420,9224407986825600426137),(1421,1711436585126027349),(1422,138001461330070),(1430,125908578402473),(1431,1842034377115516977),(1432,105016045478050),(1448,92368641335345),(1449,959350843269759072),(1454,15436415081),(1457,7674566190327676338225),(1460,1261037035473543173),(1461,4462664967282427803512542579458180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752319 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3c3b984dd0d8d 0x93c2e9889b014e 0xa6147829b0a02 0x248c17d80bf0481) (w 0x1a9c01481d51222 0x38c3c780010032 0x1e04395828f0536 0x59c08d40198f32)) (q (w 0xa622884050876 0xd405383f30159 0x10e28f83530a02 0x1e64021814f0d4d) (w 0x6421880290ee6 0x1cac3c987570f1e 0x1e64395878f0096 0xa647787988033))) (q (q (w 0x1400380190049 0xa400a4019801a 0x1e3c395801905b6 0x140038025001a) (w 0x360818770800f 0x6636180f71375 0x2062012c28f03cd 0x11442134029913a)) (q (w 0xc4c4064043880a 0x12e14988048093 0x149202ac1390d61 0x25ec39b406f880e) (w 0x3f41a586d4810f 0xc3c36240959386 0x260078008812f 0x22007c0671331)))) (q (q (q (w 0xbec43b40098026 0x18fc44d8ac30992 0x232a009c4ff06a6 0x124438140a785fa) (w 0x1e0446287708157 0x5040618422815b 0x38e21181408173 0x295207bc2e50029)) (q (w 0x1c57a40ff89e6 0x116451e85ae8207 0x1cac34d872708f6 0x44e24f88d28223) (w 0xeca08dc7e30029 0x3ec00a411d8692 0x21e0438309026f 0x4e656a8a9311a5))) (q (q (w 0x1ca20a4c1030e51 0x26f4071414d8ac2 0x4440a7c6d90b42 0x1f4432c82db0a12) (w 0x18d400d86010b8a 0x23342d7863b0c62 0x115434d8b5d07f6 0x1c39787310e46)) (q (w 0x446393847b0e6a 0xb6c2848a3d029d 0x18042e287d10cb2 0x18ec31886350036) (w 0x1c8c1fd84f9119a 0x16bc003872f0e62 0x6e39b873508f6 0xb84032414f8e4e))))) (q (q (q (q (w 0x1962d28b510382 0x2044226804d1471 0x192026c12514ae 0x2aac184834514d6) (w 0xb3c16980150aba 0x13424885890f7a 0x11ec00382e1024a 0x1cd434d87370e4e)) (q (w 0x1360a787370222 0xc9202cc0590029 0xe6400389c507f6 0x10141e08087017e) (w 0xc7c37f406588a2 0x39c2ff414f866e 0x29dc35d8483029e 0x21c032801501f6))) (q (q (w 0x13422884050782 0x1cbc0a687370e6a 0x108c4c64065800e 0x39e1848832810f) (w 0x44a076c0ed0029 0x1d6455081231526 0x2a9207dc727080a 0x48c56a88d3094a)) (q (w 0x5407880e10c06 0x115407d847b11fa 0x19439b81030e52 0x1fec3e040fb817e) (w 0x3ec00d869a8207 0x103c24f89c48037 0x180c07c8a89091e 0x101400380af0262)))) (q (q (q (w 0x4e400d872700ca 0x19400d8727080a 0x2be4af80148037 0x52400d84510221) (w 0x127c1c0401b8e6e 0xfec4a040fb8746 0x1c39a8b5d119a 0x234c20287cd06d6)) (q (w 0xd34517846f01f6 0x6c0268451074a 0x5200dc00700ca 0x132c534404d853a) (w 0x10bc04a86d50ad6 0x50a032c4290aba 0xb84529409581ce 0x44623988d481cf))) (q (q (w 0x5f2089c8090029 0x48e2438a9b0b8e 0x5209cc1eb0029 0x1ef400a41498572) (w 0x54e15b8014829f 0x520b3c2db0029 0x39400a40f581ea 0x386070801481cb)) (q (w 0x52074c0e90029 0x3f400a40f181e2 0x5ae0f8801481fb 0x520b6c29b0029) (w 0x244400a417183e6 0x5e64ad801482eb 0x520bfc8710029 0x248c00a4181862e)))))) (q (q (q (q (q (w 0x26604c8014830b 0x520c3c94d0029 0x246400a41899176 0x63647d80148317) (w 0x520c7c7070029 0x289400a419189ba 0x65637f80148327 0x520cbca3d0029)) (q (w 0x248400a41998632 0x6a645680148347 0x520d5c89f0029 0xa944da41af8ec6) (w 0x6ce55f80148363 0x520dac81d0029 0x4a400a41b99456 0x7161528a908253))) (q (q (w 0x520e3c2a505e5 0xa9428d41cb903e 0x7360e6801483a3 0x69a0e7c1cf0029) (w 0x158c00a41a7854a 0x79656b801483bf 0x222022c0450029 0x31400a4089854a)) (q (w 0x2160428014818b 0x520f3c8810029 0x72400a409b8136 0x6600c80148393) (w 0x52009c0130029 0x19400a41e98b6a 0xb740f18154802b 0x556003877680cb)))) (q (q (q (w 0x7ae09681270c71 0x53a0f8c859137d 0x3cc4cd41f390c6 0x7e623d805883ef) (w 0xffa0fdc96d0671 0x3cc31c41fd89f2 0x6fc5308b0702be 0xa4c36e41bf80ea)) (q (w 0x80e23d81fc83ff 0x12d424a89fb15a5 0x78434281bf0dc6 0x2004262871d0a92) (w 0x19d430086410cb2 0xd4433b86710ce6 0xba43a98a550afa 0xfec28f830909ea))) (q (q (w 0x1e0c3c582030ee2 0x1c3c2878114ce 0x3544868684837f 0x1dc40df84830d8a) (w 0x1e04184878b0406 0x299c3c184f505d2 0x6fe3c680070f0a 0x245a0f0c31b0f15)) (q (w 0x1d403281f5017a 0x25f2032c47b0382 0x37c3f8863903aa 0x143403280bf01d6) (w 0xc2423d82030f06 0x78436280070f0a 0xfec0df8135033e 0x1963c687810f16))))) (q (q (q (q (w 0xff4184847b1149 0x4d40df819f0f1a 0x1963c080650d0a 0x3c40e481e31035) (w 0x78c0e6407582da 0xba40328075031e 0x1d632184c680cb 0x2f618485f3137d)) (q (w 0x2dac2ae80e700f1 0x3bc23783e903ee 0x215c36285790382 0x1f4405e8771033e) (w 0xc244df87830bf2 0x1e0409a870500f6 0x1e603287290f1a 0x3d40e681af03c5))) (q (q (w 0x1e0c0b6805880f7 0x3d400a846f00f6 0x1c3c2813514fe 0xc7c4d4407b80ca) (w 0x51407682cf012e 0x1c3c2816d00b2 0x11ec0328729051e 0x1e3403c807b0ee2)) (q (w 0x25bc31d40598f02 0xfec0cc84b9012e 0x1c14062831f107a 0x11ec0328729051e) (w 0x1dc402c87830f02 0xb843c6807900f6 0x14b451140598f16 0x22203cc47b11fa)))) (q (q (q (w 0x3bc03789ab0a7e 0x11ec3b8819f01aa 0x1643c0813508de 0x1dc2037c2e10f1a) (w 0xe6c34280d5017a 0xa3c06486c500de 0xc24170878b07f6 0x19439487810f1a)) (q (w 0x1dc40cf801480df 0x11bc241847b102e 0x218c0328781026a 0x67c0fc8782802b) (w 0x4d40c480f1035e 0x218c02c80070f0a 0x1bc0b687810f16 0x3b404b81fa80b3))) (q (q (w 0x78c0a781cd063e 0x1bc431801500b2 0x194394878b051e 0x6c39540158f1a) (w 0x6e003872f029a 0x47202cc3f30a91 0x21a2032c3cf0612 0x1d4310406f88fa)) (q (w 0x1d6541835309ea 0x1ac43598309137d 0x2260dc801a80f7 0x25e1e583d50a75) (w 0x27604e814b0da5 0x50c26c8ae90b81 0x13ec03389570b02 0x8c400d40bd851e))))))) (q (q (q (q (q (q (w 0x3b60b8801a818b 0x386070804d0291 0x7f2078cb2d0035 0x1b400d411d890e) (w 0x1c08c875c80db 0x8b400d411988aa 0x52e4f78780828b 0x2624f84a50011)) (q (w 0x2c5440c83f91485 0xd24088414d860a 0x660c98018829f 0x27120b8c12f03d5) (w 0xb8406a4189800e 0x12e200804a81ab 0x20e20c7c52306b5 0xa3401840d181a2))) (q (q (w 0x5b436f87548063 0x6e6174801a8327 0x6a0dfc2970035 0x4e400d41c983da) (w 0x786286801a8273 0x6a0f1c2df0035 0x1cc00d41eb852a 0x1c6038801a80e7)) (q (w 0x6a035c06b0035 0x3dc00d416b82d6 0x7b6102801a81ef 0x6a0f7c1ef0035) (w 0x82400d41f583ea 0x7e6115801a83ef 0x84a00dc2290035 0x85428741fb842a)))) (q (q (q (w 0x81e0838422840b 0x82622a81b90ad5 0x20c0df80710151 0x121c1a982c68153) (w 0x12dc13583d28417 0x6860d0864d12ca 0x12dc0d083f51451 0x18ec32685bb0b56)) (q (w 0x7ea0d0c13d0b8a 0x14d402c408b8116 0x83e06f82ee80b3 0x8460fb813105a5) (w 0x83a109c3050669 0x4940ae815914b2 0x45c177420f8cb6 0xcbc0fd41178242))) (q (q (w 0x112a090c355059e 0x49452b82e115ca 0x8665498215800e 0xcbc2c4833303f5) (w 0x1f7c16882cf03c2 0x876003812505c2 0x191a104c1e10411 0x1e443cb82f707ce)) (q (w 0x1e3c3cc821f800e 0x4dc213834d0756 0x2b341e0848b017e 0x101400380fb0e16) (w 0xeac10f878e8443 0x122c05f8427069a 0x10142528acd0782 0x89607c8452843f))))) (q (q (q (q (w 0x1e4427a8a550f2d 0xd8c0484227800e 0xeb423782270f1e 0x89409f834d0e12) (w 0x1c07d8709043e 0x27dc0d5421f8442 0x2b343e683790256 0x7a409b848b027e)) (q (w 0x101400380fb043e 0x1c4f7413f8442 0x87e2b0878083d3 0x157420480e705dd) (w 0xdfc0fd82cc81cf 0x14f45558ae28443 0x28240798b5308a6 0x1c384840501f6))) (q (q (w 0x212c0038791043e 0x87e52e8a7481e7 0x3d404280e70485 0x2a04177408583ce) (w 0x74c0c240e78fee 0x101410f40f581fa 0xa84095812083a7 0x2160d780848243)) (q (w 0xa7c16981ed048d 0xbba095c755107a 0x1fe43fa82a103ee 0x8961a984ee843f) (w 0xe5a0d4c0ed0351 0x1ff4291830303b6 0xbbc41e819483b7 0x7e2113c16b0272)))) (q (q (q (w 0x1fa114c2cd1662 0x5f40b2801d0b3e 0x234045401d82f6 0x1b403982ee80ff) (w 0x96412f80c480db 0x12a419888c280e7 0x11dc2cd8b028117 0x7dc09881e4811b)) (q (w 0x7a43c0413181ee 0x8ae597839682fb 0x11da116c1b9161d 0x1482117c28b00ba) (w 0xa42a8423186b2 0x6a014cb1b07a2 0x1b200dc2cb1662 0x226208ac15f022a))) (q (q (w 0x57e11b832f04f6 0xb3c2c78b130591 0x57e2ab815f05a6 0x6dc58e807f0125) (w 0xcc4097808b06fa 0xf542cc407f837a 0x7ca045c64d08b6 0x22c2f04093824a)) (q (w 0xc8404b408b8642 0x1ac03882ee812f 0x236083808c80d7 0x57e000815f059d) (w 0x1aa20dbc1f50a21 0x1a9c35886b3117e 0x8de097815e83e7 0x2c211cc3d70939)))))) (q (q (q (q (q (w 0xc243cc40b18122 0xbbc0fb89508477 0x494036815b01d6 0x682075c4550232) (w 0xe3424d89c7040e 0x11e423882870456 0x2004050420787f6 0x2862fd85ff08ce)) (q (w 0x28419d8213040d 0x284125808a840f 0x16f4418832301a6 0xe5443385c50c76) (w 0x29c103408b81a6 0x8dc37740a181a6 0x11da103c9e913ce 0x41400b812b0492))) (q (q (w 0xc7c04582110162 0x1aca045c0010142 0x78c103808b01d6 0x11ec3b687b5000e) (w 0x50a045c4310466 0x16843fd846701a2 0x2c0c4b285f90bf6 0x29c2cc89350456)) (q (w 0x17bc12540a181a6 0x69c0e940a78c02 0x11dc4c940d1838a 0x2e450a40eb9196) (w 0x41c04385a08173 0x20041ea89350172 0x18f42fd85ff08ce 0x17440c740878612)))) (q (q (q (w 0x8ac3cf836f00b2 0x220c32c833d0516 0x18ec31986350c02 0x24457140b98642) (w 0x7dc0e9410783c6 0x11440038091020e 0xeb422884051512 0x12da0c7c46f0002)) (q (w 0xfec18480870172 0x28b40b480b989f2 0x554239847f0922 0x69e23d874f0ef2) (w 0x8ac3fe85a90751 0x21c24d83230642 0x2e627c83fb0172 0x554239847f02d2))) (q (q (w 0x71623d874f0ef2 0x1c0f18331046d 0x71437081a70427 0x69e0c7847b0efa) (w 0x69c3bf808b0139 0x30c0ed408b831e 0x15441eb803904ce 0x196448d85bf0286)) (q (w 0x20c4441889508ce 0x842fc85fb0bfa 0xa3c1fd8011137e 0xe603383090a0a) (w 0x17143258b6908ed 0x206431d83f10936 0x21c1908323012e 0x25e0eb821a810f))))) (q (q (q (q (w 0x30e0ee82af1165 0x28bc05f80670129 0x19c04b8086812b 0x1de43a786e109fa) (w 0xeb2043c09502aa 0x11a04ac0010952 0x11ec3bc874f0072 0x11bc2398095026a)) (q (w 0x11ec23f8473010e 0x1aaa043c46f0116 0x1b2204ac6cb01de 0x2204bc6a901de) (w 0x30c04b815586ba 0x28bc1a680bf012a 0x1c18483ad0086 0x120c04381690002))) (q (q (w 0x21e045846f08f6 0x10da04bc2a70c75 0x284191819d128a 0x63e069849b0b32) (w 0x11dc2a783f50141 0xc1417e81a115a6 0xa3c069885500b6 0x14d42dc405b89f6)) (q (w 0x196418885511592 0x26fc2fc85fd1062 0x13f4183828f07f6 0x1154170820e8143) (w 0x1c04387aa833b 0x2fc517877e8343 0x1aca0d3c08708de 0x28bc07781c5817a)))) (q (q (q (w 0x3be23787b50efe 0x120423a88550141 0x1db43da86d30df2 0x21c04581a701de) (w 0x1abc03440a18342 0x70402f8157023e 0x46407d80310d22 0x11bc22a80bf000e)) (q (w 0x10540e887b509f6 0x17e092819c8063 0xc620980310139 0x16e147818f00b5) (w 0x16c37789e700fd 0x77427d80610d22 0x16e3b684310466 0x197419188010299))) (q (q (w 0x10045698ac903fe 0x2154348830505fa 0xb8402f82070382 0x1c3b6805b0d66) (w 0x8cc27d847908e2 0x86202dc4310062 0x1154092821d0aba 0xc43d181c500c3)) (q (w 0x104c04e87b500b6 0x684043808b0142 0x28bc54480d08063 0x16e003840508a2) (w 0x1dcc228813f0f31 0x2c09040698062 0xc240f8400b800e 0x84a03fc7990362)))))))) (q (q (q (q (q (q (q (w 0x5c07540878952 0x4ac10880b10492 0x5e000843d0b12 0xc7c062897f066d) (w 0x4ac0af81bf03de 0xa0c062408b8002 0x24421b807103ea 0x1a1c00b808b020a)) (q (w 0x78c0f0856b090a 0x21c37282730f1e 0x1a9c0d8879700fe 0x1e4c03487990612) (w 0x5e00380310eae 0x13dc375894b1545 0x1a1c030878f03ba 0x1c3c8805f0382))) (q (q (w 0x1a1c112879680e3 0x1c3c8805f0382 0x5c03882090f1e 0x5e03480310f32) (w 0x1e6202fc05b0ee5 0x17c034c6c7090e 0x17e00b803108de 0x1e4406181550f1d)) (q (w 0x3cc1a6823b000e 0xeb40218a2f017e 0x1a400084550ee6 0xc4237801700be) (w 0x4f41178142802f 0x17e42de8337067a 0x10e0f589dc8063 0x17e3da847b0ef9)))) (q (q (q (w 0x12e2034c9470d45 0x17fc31d84b300ca 0x16f42e185c50fa2 0x34c3df890280cb) (w 0x1fe000824680e3 0x602043c00111bd 0x441e408b8002 0x2c600081908143)) (q (w 0xc9a061c0011131 0x459840d18002 0x39e00080e681d7 0x6a077c001044d) (w 0x4114401b8002 0x6000812a81e7 0x47e254833102bd 0x1b2090c3f10a8d))) (q (q (w 0x37e0ae815901be 0x4ea095c8070efd 0x42e1ba810b00ae 0x1b8209dc8c90f31) (w 0x1804053811f011a 0x18ec082805700ba 0x1c46683dd12ba 0x1df41fd87790e9e)) (q (w 0x114402bc5dd03c6 0x1762288047002e 0x174069812b0ef9 0x18c202ec451002e) (w 0x18c2046c4b90206 0x5c35984b900f2 0x1740cf86b107f6 0x4ec3b9405d8862))))) (q (q (q (q (w 0x114400b805d0d4e 0x2f4147809680bb 0x9143d44079919a 0x19c03c8776812f) (w 0x34c05e809680f3 0x1e6023806700f2 0x1e403dc2bf00f5 0x2be4228804707f6)) (q (w 0x1c43b94097800e 0x114402e80970d4e 0xdac3e6405d802e 0x78c078407182de) (w 0x41a053c05d012f 0x1c0c0e98aad0006 0xf740828a750e16 0x1e6a001c3fb000e))) (q (q (w 0x1c2083c4f909fe 0x2fc2158891069a 0x233431988830006 0x1c08380fb080a) (w 0x15c069812a8007 0x17400b80a70006 0x41405584b28007 0x15e2f3813d0c62)) (q (w 0x6fc0f580870185 0x414559868f0146 0x2a4c1ed80c107c6 0x9c01580090f9a) (w 0x28bc1e08a211122 0x19402b80bf0856 0x25c02384050612 0x5c00187690f6a)))) (q (q (q (w 0xe003805d01f6 0x10ac004c5ef10b5 0x3fc565834d0cee 0x15428f86a3080a) (w 0x1ac435980a70d52 0x1c00b80030d56 0x2be403c400380ba 0x2be41fd8147000e)) (q (w 0x1940a14027800e 0xae3da876900ce 0xdac082800f071d 0xd341d587cd0e16) (w 0x3ec01580bf0856 0x1014033800715f2 0x194478870a801f 0x3ec01580bf1122))) (q (q (w 0x19c0038405001e 0x9c02387b50ed2 0x1ac41fd807a801f 0x17400b8003001e) (w 0x12a401886e48007 0x103c06581890bce 0x4fc18486c700b6 0x10c411987990eae)) (q (w 0xc353805d0006 0x1dca007c0030f2e 0x1e6400786a71192 0x24a2001c003002e) (w 0x1c2c10a400f817e 0x9e2028455024a 0x4940ad80bf0119 0x210a015c7a30eea)))))) (q (q (q (q (q (w 0x36c1a9812510de 0x1b410483fb0056 0xae0dc84550232 0xb1c00ec5c70039) (w 0x35c36880751536 0x47c0e080bf0dda 0x1a3c092822d02b6 0x18243188121107e)) (q (w 0xc241a984f51446 0x1eb43da877d0f42 0x1c013802b0f52 0x1b410481350686) (w 0x9e0dc84550232 0x1dcc33b80090749 0x3fc0fe8acb069a 0x1e5c3c787990a3e))) (q (q (w 0x1c00b80270f22 0x18da004c0030412 0x11540038061040a 0xe0048003002f) (w 0x263bb88c50f55 0x264a013c4831301 0x1f141d083970722 0xc608282228057)) (q (w 0xcaa023c5571631 0x100a02aca4f1006 0x72404f803306be 0xce0df80a90106) (w 0xcc040804300fd 0x15e2b080148087 0x9a02dc00302f9 0x12401b40278626)))) (q (q (q (w 0x9c3c6404987f6 0x122013c0030f16 0x1c35587ab0196 0x1c3a840498ac2) (w 0x126013804900bb 0x18ec3158ae103c1 0x2dc25c80db0f36 0x1eac18984830c0e)) (q (w 0x1242b083fb000e 0x1c0138751004e 0x9c57b86c4804f 0x9e02d80070006) (w 0x1e2a024c0150d49 0x1b63d480658ac2 0x1c60dd811501bd 0x1e617d80bf086d))) (q (q (w 0x1ee3c680070565 0x6ec4d5407f8006 0x21e07c80328107 0x1f4432c814f0471) (w 0xa4c08785f90bfa 0x27e0b8821e811b 0x7e0e3846f003d 0x2040db80330f06)) (q (w 0x6f4035809f01f2 0x1b8c05a808d0d0a 0x1f4c27c87870ea6 0x1c3c281e30612) (w 0x236001802700fe 0x104c04684950171 0x1c3c287870ea6 0x1fc18480030fa6))))) (q (q (q (q (w 0xbac07c8042811b 0x2d411a809f00d6 0xcf4134828b03c6 0x1b8c30081bd0c7a) (w 0x12dc34280b90c76 0x1f4c046804b0222 0x1d4c3c3878507f6 0xc242098027000e)) (q (w 0x14a021c00300fe 0xe442fd851708ce 0x14e242810f019e 0x23610f812d05dd) (w 0x6dc019801f0f35 0x1ac04680f90102 0x2d4029868b037a 0x1ba43e9839703c6))) (q (q (w 0x9c003875f0f4a 0x125c249807f0612 0x10c2b080430932 0x6f40358086803f) (w 0x78c05a8001043e 0xac082810d0dd2 0x1c3af87a50d16 0x12c3e98043004e)) (q (w 0x1fc184801f0222 0xc0a580430ac2 0x1c001806d000e 0xa9c33b814e8003) (w 0xc2414780bd0072 0x1e1c3a9807f00ce 0xc003878509f6 0x2a1401e8020803f)))) (q (q (q (w 0x7c03f80670612 0x1e2a000c05b0002 0x400fc00300ba 0x115c0dc80708003) (w 0x1c35580950dd2 0x1c332402182ee 0x422b80030092 0x3c444d879a8057)) (q (w 0x840dc8a6f0c62 0x158418480070d56 0x1fc024802707f6 0xac001800102fa) (w 0x126404186e88043 0x1a2a019c0070d56 0x254019805501aa 0xc240bb80070d56))) (q (q (w 0xe62b080488067 0x1fc02480330006 0xac000800302fa 0x1243a880270042) (w 0x600380030002 0x863c8839f0eed 0x1e42015c0471181 0x2b400385610012)) (q (w 0x26001807f0002 0x126437481bb0055 0xfec1e480070922 0x9c00387770d56) (w 0x5f403f83090002 0x600180090092 0x400180090071 0x7b41664001803e))))))) (q (q (q (q (q (q (w 0x152c1f78b628007 0x115c04240098a92 0x4022401f8002 0x101408487b4804f) (w 0x13f43cc80270d66 0x114404b80070f56 0x2e00580e6804f 0x133a013c02700f5)) (q (w 0x3a40a4402b831a 0x2332019c001009a 0x3ac02040398906 0x7dc07b81f9028a) (w 0x144349403d8002 0xf417740418d62 0x77c07680890066 0xce000816702da))) (q (q (w 0x67c024800b012d 0x59c0b681df0826 0x78401940438002 0x1160ca82ee8067) (w 0x66412180a10812 0x5b40ef81ab026e 0x11e00081e702ce 0x40b3816d0015)) (q (w 0x1e2c02886c48097 0xcc01380470096 0x40b3816d03be 0x7340ea8030808f) (w 0x2f405f81850063 0x11443c2878b051e 0x19c0038af9008e 0x4021803302ce)))) (q (q (q (w 0x1fe409380448087 0x40b3816d0662 0x4140808694808b 0x10409b81cd008a) (w 0x77c00386b10d56 0x59c021803302da 0x7e0008027003e 0x59c0d581370061)) (q (w 0x11435a40318002 0xfec01d80c90062 0x7c033805d051e 0x2be40b681df004e) (w 0x59c02180070066 0x1144005401f8002 0x2e000816702da 0xcc005801f02f9))) (q (q (w 0x40b3816d03be 0x954039802a803f 0x9e00080ed018a 0x522015c02d0f19) (w 0x40a940338002 0x10e00080e88083 0x5b2023c00101f9 0x40ba404b8002)) (q (w 0x1460008178809b 0x5fa029c001015d 0x404540558002 0x1ae000818480b7) (w 0x262036c0010225 0x40c340718002 0x1ee000818a80e7 0x542027c001009d))))) (q (q (q (q (w 0x4058407f8002 0x20e00081948103 0x65a042c0010235 0x40cc40878002) (w 0x23600081a28117 0x6ba04ac0010355 0x40d940998002 0x28e00081b4813f)) (q (w 0x72a053c0010251 0x40e640a98002 0x2b600081e48157 0x26a057c00103cd) (w 0x400c409b8002 0x2c600080e48033 0x73a05ac00102cd 0x400940b78002))) (q (q (w 0x2e600080ec8027 0x64a061c00102d5 0x409c40c58002 0x32e00080e08193) (w 0x6a2044c0010111 0x407740cf8002 0x356000813081a7 0x24a06dc00101e9)) (q (w 0x116404b40018002 0x7c3be4093803e 0x26406582ee81bf 0x27a065c1e30172) (w 0x78401e80cb041a 0x2fc04480b901be 0x27e3da81e3019e 0x66c0b080e31269)))) (q (q (q (w 0xfc40bd86ed08ba 0xdc0d28a3305c6 0x2a6c2de86310b8e 0x2dc02f81030da2) (w 0x12c00f87970ed2 0x33c05f808905f6 0x1ed406f809f03c6 0xde218823301aa)) (q (w 0xdc04f81350125 0x23405882ee806f 0x17e0f180cf0096 0x2af426d836f0455) (w 0x5940b1852315a6 0x19640bd83150afa 0x1b842e387d10c92 0x18ec318862f0c6a))) (q (q (w 0x1dfc04e80391466 0x78407984f90402 0x1d3c3bb80190ee6 0x2e4002804b003e) (w 0x33c05f808905f6 0x10c4119803703c6 0x16200cc0d500be 0xd341a084d50a3a)) (q (w 0x5ec545816502c2 0x18d42e387fb0cb2 0x2334085863b0c62 0x81c23e83fb09f2) (w 0x60c3cc87ab0da6 0x33c05f82fb000a 0x35402f84310466 0x2240f180b90032)))))) (q (q (q (q (q (w 0x233a01cc03703c2 0x16635380690206 0x1dc06086990149 0x1624013844f0046) (w 0x1402980c501d6 0x156406a80cb0112 0x7c0f180cf0eb6 0x22013c0b903c2)) (q (w 0x14cc13f86870a3a 0x8c2c7806309aa 0xb2c21e8141005e 0x195401381050122) (w 0x2a6c03e85c5148e 0x1e44243812309f2 0xe402c892b0d8e 0x1d6c2a98a330386))) (q (q (w 0x6404b81e101e6 0x2e4002804b003e 0x33c05f808905f6 0x17c065803703c6) (w 0xf4065809301aa 0x2604480b903c2 0x12c03d80910155 0x2fc05e87728033)) (q (w 0x2d40b4877d0032 0x24002801f0eee 0x9e03086b08047 0x1ed43b480dd0f2d) (w 0x8c21882330012 0x22c4cf402f804e 0xde03980d103f6 0x4bc02a8053015a)))) (q (q (q (w 0x2d40048005003e 0x9c09a802f0dda 0x22943fd89e2804f 0xfec49d84b90c62) (w 0x26c03086a708f6 0x2457c828f0046 0x9c00c80bf000a 0xc7c4074023816a)) (q (w 0x8040a182cd0b86 0x12c011858100ce 0x6405f8009051e 0x235200cc0b5004e) (w 0x249c05f804105f6 0x2d40b4802d08f6 0x12c00f817d0932 0xa2011c0190092))) (q (q (w 0x15cc18687d10cb2 0x16f42e083230642 0x2a644b2896b086e 0x640324027821a) (w 0x5ca014c0050f52 0x7c00c8771000a 0xbec0ea8050805f 0x31c02940398446)) (q (w 0x1e1427d828f0096 0x2d40148067000a 0xf601180090032 0xf408280390021) (w 0x143c284fb00ce 0x24014828f0046 0xe62b080118032 0x2cc05f82fb0081))))) (q (q (q (q (w 0x1d7c3d28af9004e 0xbc01580110072 0x8c05a8029051e 0x6400480050096) (w 0xb4401b80548023 0x14025801f00a6 0x7ea00fc0b50012 0x234110402386fe)) (q (w 0x1e403d402780da 0x4140b8803780da 0x1243718015003e 0xa3c00880190096) (w 0x5605a80090052 0x4b4093803705dd 0x3a00cc01f020a 0x7a4055847b07f6))) (q (q (w 0x4434a8099022e 0x540168029016a 0x4b4013400f805e 0x12c3fc80450662) (w 0x3c05a8009000a 0x4400287ae801f 0x3c09a8019002a 0x12c014828f016a)) (q (w 0x21417740058012 0x11c17740098152 0x30c019400f8086 0x11f406c4011808e) (w 0x1ed4066806e802b 0x26c3bf89af0da6 0x1fc3524019800a 0xb340118008803f)))) (q (q (q (w 0x2d402580070106 0xbbc02782168013 0x12c19780028047 0x3c011400383c6) (w 0x32400d804c801f 0xb44166803f0142 0x44040800f03ee 0x3e00181e30096)) (q (w 0xfec23d8a471051 0x143d0878f0d92 0x6e00287a08023 0x16c02880a301a5) (w 0x22fa001c00303c6 0x1df43ba80bb013a 0x12f400780030efe 0x2011c005000e))) (q (q (w 0x1b4418781f30d1a 0x184c2b0878b0bf2 0xc00c809d06a6 0x6c00387a90826) (w 0x2a6a000c0050046 0x33403a820b003a 0x1e2c04386ed0002 0xc3c00a81330ac2)) (q (w 0x1b441a980d709ea 0x6c3d487ad0ed2 0xc00c809d000e 0x60f180230826) (w 0x2ac0f980c3022d 0x2fc066830f00d6 0x18c400980110d92 0x6400083fb0972))))))))) (q (q (q (q (w 0x8c2098003013a 0x1dca000c00503c6 0x400384bd001e 0x43cb400f800a) (w 0x1e3c08e86c68023 0x1e6400880050f22 0x1c000800f0006 0x406d800a8003)) (q (w 0x34218807e8007 0x812005c77302d2 0x1ac453f8637000e 0x3602e8001000a) (w 0x1df4006805d00fd 0x3600280010f2e 0x140427d80070f35 0x1bba007c0050002))) (q (q (w 0x6b401d85c1014e 0x1e64000806707f6 0x2d4001878d0f46 0xe002800d0136) (w 0x1f0c0ea8095011d 0x1a9c355851f07f6 0x1c102862b0d52 0x14000800d0006)) (q (w 0x160c21080708007 0x2d405780310012 0x1c25e82050096 0xa3c007800300ce) (w 0x2c0028001001a 0x104c001c0050002 0x76456980248013 0x196411885771636)))) (q (q (q (w 0x17f431f87d1112a 0x147c00785f90bf6 0x26fa005c0030002 0x7f450389fb0d5a) (w 0xfcc033828f0016 0x4001851f006a 0x3600b80008017 0x1aa435882030d55)) (q (w 0x10c4003807f0136 0x140018001001a 0x1e6400586e4801f 0x1d5c3cb86a70f22) (w 0x28cc003800f0f1e 0x10c4119804b016a 0x15c005c005001a 0x4002801e801b))) (q (w 0x340be800b0ac2 0x843d440018016 0xac00380010f36 0xc00280090016) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h16 h28 h32 h36 h44 h58 h59 h64 h91 h100 h122 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u60 := (R u124 Z3052 124)
  have u63 := (R u127 Z3211 127)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752319 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z936,Z2031,Z3619⟩,⟨Z284,Z1180,Z2344,Z3904⟩,⟨Z507,(R u32 Z1504 32),Z2660,Z3996⟩,⟨Z702,(R Z1814 u100 100),(R u128 (R u127 Z3240 127) 128),(R Z4124 u112 112)⟩⟩,⟨⟨(R u1 Z44 1),(R Z1014 u28 28),Z2147,Z3712⟩,⟨Z401,(R u121 (R u91 Z1277 91) 121),Z2421,Z3927⟩,⟨(R u91 Z546 91),(R u32 Z1556 32),Z2765,Z4017⟩,⟨(R Z749 u16 16),(R u101 Z1894 101),Z3331,(R Z4144 u120 120)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1068 85),Z2207,Z3778⟩,⟨Z460,(R u91 Z1370 91),Z2560,Z3948⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),(R u127 Z2852 127),(R Z4041 u112 112)⟩,⟨Z814,(R u101 Z1936 101),Z3436,Z814⟩⟩,⟨⟨Z158,(R u85 Z1110 85),(R u101 Z2307 101),Z3854⟩,⟨Z488,(R u124 (R u91 Z1430 91) 124),Z2630,Z3970⟩,⟨Z619,Z1757,(R u59 (R u57 Z3013 57) 59),Z4090⟩,⟨Z901,(R u101 Z1995 101),Z3524,Z901⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u91 Z970 91),(R u121 Z2100 121),Z3653⟩,⟨(R Z296 u69 69),(R u32 Z1193 32),Z2362,Z3910⟩,⟨Z516,(R u32 Z1513 32),Z2677,(R Z4000 u112 112)⟩,⟨Z713,(R u36 Z1825 36),(R u128 (R u127 Z3247 127) 128),Z4128⟩⟩,⟨⟨(R u65 Z67 65),Z1036,(R Z2166 u122 122),Z3718⟩,⟨Z405,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u127 Z2427 127),Z3932⟩,⟨Z551,(R u127 (R u91 Z1592 91) 127),Z2771,Z4024⟩,⟨Z762,(R u101 Z1901 101),Z3339,(R Z4150 u120 120)⟩⟩,⟨⟨(R u65 Z128 65),Z1076,(R Z2219 u123 123),Z3784⟩,⟨Z470,(R u91 Z1381 91),(R Z2567 u58 58),Z3953⟩,⟨Z595,(R u101 (R u65 Z1703 65) 101),(R Z2880 u64 64),Z4045⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1940 101),Z3460,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨Z172,(R u21 Z1131 21),(R u101 Z2316 101),Z3868⟩,⟨Z495,(R u124 Z1440 124),(R Z2642 u123 123),Z3974⟩,⟨Z645,(R Z1762 u100 100),(R u128 (R u124 Z3097 124) 128),(R Z4095 u120 120)⟩,⟨Z908,(R u101 Z1999 101),Z3566,Z908⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u91 Z982 91),Z2112,Z3660⟩,⟨Z346,Z1201,Z2382,(R Z3916 u126 126)⟩,⟨Z530,Z1517,(R u37 (R u21 Z2710 21) 37),Z4004⟩,⟨Z719,(R (R u36 Z1843 36) u44 44),Z3317,(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z71 65),Z1041,Z2170,Z3759⟩,⟨(R u65 Z437 65),Z1325,(R (R Z2456 u44 44) u64 64),(R Z3936 u120 120)⟩,⟨(R u91 Z558 91),(R u127 (R u91 Z1598 91) 127),(R (R Z2803 u120 120) u126 126),Z4028⟩,⟨Z772,(R u37 Z1907 37),Z3378,(R Z4158 u126 126)⟩⟩,⟨⟨Z141,(R u21 Z1086 21),(R u124 Z2252 124),Z3823⟩,⟨Z474,(R (R u91 Z1391 91) u123 123),(R Z2591 u122 122),(R Z3957 u120 120)⟩,⟨Z600,(R u36 Z1724 36),(R Z2885 u64 64),Z4082⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1961 37),Z3501,(R u85 (R u65 Z873 65) 85)⟩⟩,⟨⟨Z179,(R u21 Z1143 21),Z2330,Z3876⟩,⟨Z499,(R u85 Z1478 85),Z2647,Z3981⟩,⟨Z651,(R u36 Z1773 36),(R u121 Z3150 121),Z4114⟩,⟨Z923,(R u36 Z2016 36),Z3591,Z923⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1010 u28 28),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3668⟩,⟨Z391,(R (R Z1230 u96 96) u120 120),Z2389,Z3921⟩,⟨Z542,Z1543,(R u101 (R u85 Z2745 85) 101),(R Z4009 u120 120)⟩,⟨Z724,(R u101 Z1889 101),Z3323,(R (R Z4139 u112 112) u126 126)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1061 85),Z2200,Z3763⟩,⟨(R u65 Z447 65),(R Z1338 u122 122),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3942⟩,⟨(R (R Z586 u16 16) u28 28),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z2832 u63 63),Z4036⟩,⟨Z776,(R u37 Z1915 37),Z3427,Z776⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1106 85),(R (R Z2271 u100 100) u112 112),Z3829⟩,⟨Z480,(R u91 Z1423 91),Z2613,Z3963⟩,⟨Z614,Z1729,(R u121 Z2942 121),(R Z4086 u112 112)⟩,⟨Z896,(R u101 Z1985 101),Z3514,Z896⟩⟩,⟨⟨(R Z190 u100 100),(R u85 Z1167 85),Z2340,Z3881⟩,⟨Z503,Z1496,(R u36 Z2653 36),Z3990⟩,⟨Z690,Z1809,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4118⟩,⟨Z928,Z2025,Z3615,Z928⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z962 u27 27),(R (R (R Z2058 u100 100) u112 112) u120 120),Z3620⟩,⟨Z285,Z1182,Z2345,Z3907⟩,⟨Z510,Z1507,(R u36 Z2663 36),Z3997⟩,⟨Z705,(R Z1815 u100 100),(R u128 (R u127 Z3241 127) 128),Z4125⟩⟩,⟨⟨(R u65 Z63 65),(R Z1015 u28 28),Z2148,Z3713⟩,⟨Z402,(R u121 Z1280 121),(R u127 Z2424 127),Z3929⟩,⟨Z547,(R u32 Z1561 32),Z2767,Z4020⟩,⟨Z755,(R u101 Z1895 101),Z3333,(R Z4146 u126 126)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1069 85),Z2211,Z3780⟩,⟨Z462,(R u91 Z1372 91),(R (R Z2562 u49 49) u58 58),Z3950⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),(R Z2855 u120 120),Z4042⟩,⟨(R (R Z826 u96 96) u112 112),(R u101 Z1937 101),Z3437,(R (R Z826 u96 96) u112 112)⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1111 85),(R u101 Z2310 101),Z3856⟩,⟨Z489,Z1434,Z2636,Z3971⟩,⟨Z621,Z1758,(R (R (R u59 (R Z3024 u27 27) 59) u60 60) u63 63),Z4092⟩,⟨Z903,(R u101 Z1996 101),Z3525,Z903⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u91 Z971 91),(R u121 Z2102 121),Z3654⟩,⟨Z331,(R u32 Z1197 32),Z2373,Z3911⟩,⟨Z517,(R u32 Z1514 32),(R u124 Z2682 124),Z4001⟩,⟨Z714,(R (R u36 Z1839 36) u44 44),(R u127 Z3251 127),(R Z4129 u120 120)⟩⟩,⟨⟨(R u65 Z68 65),Z1037,(R Z2167 u122 122),Z3752⟩,⟨(R u1 Z408 1),(R (R (R Z1311 u25 25) u28 28) u58 58),(R u127 Z2428 127),Z3933⟩,⟨(R u91 Z554 91),(R u127 Z1595 127),Z2776,(R Z4025 u112 112)⟩,⟨Z767,(R u101 (R Z1904 u69 69) 101),Z3340,(R Z4152 u126 126)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1077 21),(R Z2220 u123 123),Z3813⟩,⟨Z471,(R u91 Z1384 91),Z2583,Z3954⟩,⟨Z596,(R u101 (R u65 Z1704 65) 101),(R Z2881 u64 64),(R Z4046 u120 120)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1941 101),Z3467,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨Z173,(R u21 Z1132 21),(R u101 Z2320 101),Z3873⟩,⟨Z496,Z1447,(R Z2644 u123 123),Z3976⟩,⟨Z647,Z1765,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z4096 u120 120)⟩,⟨Z920,(R u101 Z2000 101),Z3568,Z920⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z985,Z2117,Z3661⟩,⟨(R Z349 u69 69),(R u32 Z1202 32),Z2383,Z3918⟩,⟨(R Z538 u27 27),Z1519,(R u37 (R u21 Z2716 21) 37),Z4006⟩,⟨Z720,(R (R u36 Z1844 36) u44 44),Z3318,(R Z4135 u112 112)⟩⟩,⟨⟨Z87,(R u21 Z1048 21),Z2188,Z3760⟩,⟨(R u65 Z441 65),Z1331,(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z3938 u126 126)⟩,⟨Z560,(R u127 Z1599 127),Z2806,Z4029⟩,⟨Z773,(R u37 Z1908 37),Z3412,(R Z4159 u126 126)⟩⟩,⟨⟨Z146,(R u85 Z1103 85),Z2253,Z3824⟩,⟨Z475,(R (R u91 Z1392 91) u123 123),(R Z2592 u122 122),(R Z3959 u126 126)⟩,⟨Z602,(R u36 Z1726 36),(R u121 Z2939 121),Z4083⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1962 37),Z3509,(R u85 (R u65 Z875 65) 85)⟩⟩,⟨⟨Z181,(R u85 Z1156 85),Z2332,Z3877⟩,⟨Z500,(R u85 Z1481 85),Z2648,Z3982⟩,⟨(R Z669 u69 69),(R u36 Z1774 36),Z3178,(R Z4115 u112 112)⟩,⟨Z924,(R u36 Z2017 36),Z3610,Z924⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1011 u28 28),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3670⟩,⟨Z392,(R u121 (R u91 Z1265 91) 121),Z2391,Z3922⟩,⟨Z543,(R (R Z1548 u96 96) u126 126),(R u101 (R u85 Z2746 85) 101),(R Z4010 u120 120)⟩,⟨Z737,(R u101 Z1890 101),Z3325,Z4141⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1062 85),Z2201,Z3764⟩,⟨(R u65 Z450 65),(R Z1339 u122 122),(R u121 Z2516 121),Z3943⟩,⟨(R (R Z587 u16 16) u44 44),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u127 Z2849 127),Z4037⟩,⟨Z804,(R u101 Z1932 101),Z3432,Z804⟩⟩,⟨⟨Z155,(R u85 Z1107 85),(R u37 Z2278 37),Z3830⟩,⟨Z481,(R u124 (R u91 Z1424 91) 124),(R Z2617 u49 49),Z3964⟩,⟨Z615,Z1737,(R u121 Z2943 121),Z4087⟩,⟨Z897,(R u101 Z1986 101),Z3515,Z897⟩⟩,⟨⟨(R Z191 u100 100),(R u85 Z1168 85),Z2341,Z3895⟩,⟨Z504,Z1500,Z2654,Z3991⟩,⟨(R Z694 u16 16),Z1810,(R (R Z3183 u58 58) u61 61),Z4119⟩,⟨Z929,(R u36 Z2028 36),Z3616,Z929⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u91 Z967 91),(R u121 Z2093 121),Z3635⟩,⟨Z287,(R u32 Z1187 32),Z2346,Z3908⟩,⟨Z512,(R u32 Z1511 32),(R u36 Z2666 36),Z3998⟩,⟨Z706,(R u36 Z1819 36),(R u128 (R u127 Z3245 127) 128),Z4126⟩⟩,⟨⟨(R u65 Z64 65),Z1020,Z2152,Z3715⟩,⟨Z403,Z1288,(R u127 Z2425 127),Z3930⟩,⟨(R u91 Z548 91),(R (R Z1579 u27 27) u63 63),Z2768,Z4021⟩,⟨Z756,(R u101 Z1896 101),Z3335,Z4148⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1073 85),Z2214,Z3782⟩,⟨Z463,(R u91 Z1375 91),(R (R Z2563 u49 49) u58 58),Z3951⟩,⟨Z592,(R u101 (R u65 Z1692 65) 101),Z2872,Z4043⟩,⟨(R (R Z827 u96 96) u112 112),(R u101 Z1938 101),Z3439,(R (R Z827 u96 96) u112 112)⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1112 85),(R u101 Z2311 101),Z3861⟩,⟨Z491,(R u124 Z1435 124),Z2639,(R Z3972 u112 112)⟩,⟨Z622,(R Z1760 u100 100),(R u128 (R u124 Z3095 124) 128),Z4093⟩,⟨Z904,(R u101 Z1997 101),Z3563,Z904⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z972,(R u121 Z2106 121),Z3656⟩,⟨Z334,(R u32 Z1199 32),(R (R Z2376 u112 112) u126 126),Z3913⟩,⟨Z519,(R u32 Z1515 32),(R u124 Z2688 124),Z4002⟩,⟨Z717,(R (R u36 Z1840 36) u44 44),(R u127 Z3252 127),(R Z4131 u126 126)⟩⟩,⟨⟨(R u65 Z69 65),Z1039,(R Z2168 u122 122),Z3756⟩,⟨(R u1 Z411 1),(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z2430 u112 112),Z3934⟩,⟨(R u91 Z555 91),(R u91 Z1596 91),Z2778,Z4026⟩,⟨Z768,Z1905,Z3341,(R Z4154 u120 120)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1078 21),(R Z2221 u123 123),Z3816⟩,⟨Z472,(R (R u91 Z1389 91) u123 123),(R Z2588 u122 122),Z3955⟩,⟨Z597,Z1712,(R Z2883 u64 64),(R Z4048 u126 126)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1958,Z3491,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨Z175,(R u21 Z1140 21),Z2325,Z3874⟩,⟨Z497,(R (R Z1470 u25 25) u61 61),(R Z2645 u123 123),(R Z3977 u120 120)⟩,⟨Z648,(R u36 Z1770 36),(R u127 (R u121 Z3143 121) 127),(R Z4099 u126 126)⟩,⟨Z921,Z2009,Z3569,Z921⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z989,Z2135,Z3663⟩,⟨(R Z352 u69 69),Z1214,Z2386,Z3919⟩,⟨Z539,Z1520,(R u101 (R u85 Z2736 85) 101),Z4007⟩,⟨Z722,(R u37 Z1876 37),Z3321,(R Z4136 u112 112)⟩⟩,⟨⟨Z88,(R u21 (R Z1059 u5 5) 21),(R (R Z2192 u41 41) u44 44),Z3761⟩,⟨(R u65 Z443 65),(R Z1336 u122 122),(R (R Z2459 u16 16) u64 64),Z3940⟩,⟨Z565,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2812,(R Z4030 u120 120)⟩,⟨Z774,(R u37 Z1910 37),Z3417,(R (R Z4163 u120 120) u126 126)⟩⟩,⟨⟨Z149,(R u85 Z1104 85),(R u124 Z2259 124),Z3827⟩,⟨Z478,(R (R u91 Z1393 91) u123 123),(R Z2593 u122 122),Z3961⟩,⟨Z612,(R u36 Z1727 36),(R u121 Z2940 121),Z4084⟩,⟨Z883,(R u37 Z1969 37),Z3510,Z883⟩⟩,⟨⟨Z184,(R u85 Z1157 85),Z2333,Z3878⟩,⟨Z501,(R u85 Z1482 85),(R u36 Z2650 36),Z3983⟩,⟨(R Z670 u69 69),(R u36 Z1775 36),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4116⟩,⟨Z925,Z2019,Z3613,Z925⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1012,(R (R Z2143 u44 44) u58 58),Z3708⟩,⟨Z395,(R u121 Z1271 121),(R Z2408 u63 63),Z3923⟩,⟨(R u91 Z544 91),(R (R Z1550 u96 96) u126 126),Z2753,(R Z4013 u126 126)⟩,⟨Z743,(R u101 Z1891 101),Z3327,Z4142⟩⟩,⟨⟨Z113,(R u85 Z1064 85),Z2203,Z3775⟩,⟨Z455,(R Z1340 u122 122),Z2537,Z3944⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u127 Z2850 127),Z4039⟩,⟨Z805,(R u101 Z1933 101),Z3433,Z805⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1108 85),(R u37 Z2291 37),Z3831⟩,⟨Z484,(R u91 Z1428 91),Z2623,Z3967⟩,⟨Z616,Z1755,(R u121 Z2944 121),Z4088⟩,⟨Z898,(R u101 Z1987 101),Z3521,Z898⟩⟩,⟨⟨Z247,(R u85 Z1170 85),Z2342,Z3900⟩,⟨Z505,(R u32 Z1501 32),(R u36 Z2657 36),Z3992⟩,⟨(R Z697 u16 16),Z1811,(R (R Z3184 u58 58) u64 64),(R Z4120 u120 120)⟩,⟨Z930,(R u36 Z2029 36),Z3617,Z930⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z969,(R u121 Z2096 121),Z3652⟩,⟨Z288,(R u32 Z1191 32),Z2348,(R Z3909 u112 112)⟩,⟨Z513,(R u32 Z1512 32),(R u124 Z2675 124),(R Z3999 u112 112)⟩,⟨Z708,(R u36 Z1821 36),(R u128 (R u127 Z3246 127) 128),Z4127⟩⟩,⟨⟨(R u65 Z65 65),Z1031,(R Z2164 u122 122),Z3716⟩,⟨Z404,Z1305,Z2426,(R Z3931 u112 112)⟩,⟨(R u91 Z550 91),(R u91 Z1591 91),Z2770,Z4023⟩,⟨Z757,(R u101 Z1898 101),Z3337,Z4149⟩⟩,⟨⟨(R u65 Z127 65),(R u85 (R Z1075 u69 69) 85),(R Z2217 u123 123),Z3783⟩,⟨Z469,(R u91 Z1378 91),(R (R Z2565 u49 49) u58 58),(R Z3952 u112 112)⟩,⟨Z593,(R u101 (R u65 Z1698 65) 101),Z2875,Z4044⟩,⟨Z830,(R u101 Z1939 101),Z3458,Z830⟩⟩,⟨⟨(R u36 Z161 36),(R u21 Z1130 21),(R u101 Z2313 101),Z3866⟩,⟨Z492,(R u124 Z1436 124),(R Z2641 u123 123),Z3973⟩,⟨Z630,(R Z1761 u100 100),(R u128 (R u124 Z3096 124) 128),Z4094⟩,⟨Z906,(R u101 Z1998 101),Z3564,Z906⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u91 Z980 91),(R u121 Z2109 121),Z3658⟩,⟨Z335,(R u32 Z1200 32),(R (R Z2379 u112 112) u126 126),(R Z3914 u120 120)⟩,⟨Z521,(R u32 Z1516 32),(R (R Z2696 u100 100) u120 120),Z4003⟩,⟨Z718,(R (R u36 Z1842 36) u44 44),(R u127 (R Z3263 u123 123) 127),(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z70 65),Z1040,(R Z2169 u122 122),Z3758⟩,⟨(R u65 Z434 65),(R (R Z1314 u28 28) u58 58),Z2437,Z3935⟩,⟨(R u91 Z557 91),(R u127 (R u91 Z1597 91) 127),Z2798,Z4027⟩,⟨Z771,(R u37 Z1906 37),Z3372,(R Z4155 u120 120)⟩⟩,⟨⟨Z139,(R u21 Z1080 21),(R Z2222 u123 123),Z3817⟩,⟨Z473,(R (R u91 Z1390 91) u123 123),(R Z2589 u122 122),Z3956⟩,⟨Z598,(R u36 Z1723 36),(R Z2884 u64 64),Z4081⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1960 37),Z3495,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨Z178,(R u21 Z1142 21),Z2329,Z3875⟩,⟨Z498,(R u85 Z1475 85),(R Z2646 u123 123),(R Z3979 u126 126)⟩,⟨Z650,(R u36 Z1771 36),(R u127 (R u121 Z3144 121) 127),(R Z4100 u126 126)⟩,⟨Z922,Z2011,Z3570,Z922⟩⟩⟩,⟨⟨⟨Z35,Z1001,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3665⟩,⟨Z372,Z1220,Z2387,Z3920⟩,⟨(R u91 Z541 91),Z1532,(R u101 (R u85 Z2742 85) 101),Z4008⟩,⟨Z723,(R u37 (R Z1888 u5 5) 37),Z3322,(R (R Z4137 u112 112) u120 120)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1060 85),Z2198,Z3762⟩,⟨(R u65 Z446 65),(R Z1337 u122 122),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3941⟩,⟨Z567,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2813,(R Z4032 u126 126)⟩,⟨Z775,(R u37 Z1911 37),Z3420,Z775⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1105 85),(R u124 Z2265 124),Z3828⟩,⟨Z479,(R u91 Z1422 91),Z2594,Z3962⟩,⟨Z613,(R u36 Z1728 36),(R u121 Z2941 121),(R Z4085 u112 112)⟩,⟨Z894,(R u37 Z1972 37),Z3512,Z894⟩⟩,⟨⟨(R Z189 u100 100),(R u85 Z1166 85),Z2335,Z3879⟩,⟨Z502,(R u85 Z1488 85),Z2651,Z3984⟩,⟨Z671,Z1808,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4117⟩,⟨Z927,(R u36 Z2022 36),Z3614,Z927⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1013 u28 28),Z2145,Z3710⟩,⟨Z400,(R u121 (R u91 Z1274 91) 121),(R u127 Z2420 127),Z3926⟩,⟨Z545,Z1553,Z2764,(R Z4014 u126 126)⟩,⟨(R Z747 u16 16),(R u101 Z1892 101),Z3328,Z4143⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1066 85),Z2205,Z3776⟩,⟨Z459,(R u91 Z1369 91),Z2541,Z3947⟩,⟨(R (R Z589 u28 28) u44 44),Z1659,Z2851,Z4040⟩,⟨Z808,(R u101 Z1934 101),Z3434,Z808⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1109 85),(R u101 Z2304 101),Z3832⟩,⟨Z486,(R u124 (R u91 Z1429 91) 124),Z2627,Z3968⟩,⟨Z617,Z1756,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4089⟩,⟨Z899,(R u101 Z1988 101),Z3522,Z899⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1171 85),Z2343,Z3901⟩,⟨Z506,(R u32 Z1503 32),(R u36 Z2659 36),Z3995⟩,⟨Z701,(R Z1813 u100 100),(R u128 (R u127 Z3239 127) 128),(R Z4122 u126 126)⟩,⟨Z932,(R u36 Z2030 36),Z3618,Z932⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
