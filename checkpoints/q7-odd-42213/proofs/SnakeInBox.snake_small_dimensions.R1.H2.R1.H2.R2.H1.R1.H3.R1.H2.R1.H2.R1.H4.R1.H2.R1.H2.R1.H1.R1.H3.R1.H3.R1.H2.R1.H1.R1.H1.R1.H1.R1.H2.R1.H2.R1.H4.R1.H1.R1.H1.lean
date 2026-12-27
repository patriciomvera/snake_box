import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s2611507 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116560447045686) (lf 57349) (lf 57349)) (lf 15637749925) (lf 6376005711) (lf 210015244632158)) (node (node (lf 112709673787525) (lf 14362280022) (lf 112709673787525) (lf 112709673787525)) (lf 106114751733905) (lf 1540282755446259734) (lf 3350935)) (node (lf 3691241495) (lf 139101174472885) (lf 15906660549) (lf 3391869)) (node (lf 999903581552427150) (lf 13758931077) (lf 9298240007368015970476) (lf 11275624488))) (node (node (node (lf 4630585349) (lf 12885778496) (lf 4630585349) (lf 4630585349)) (lf 12685025453) (lf 62127843418185) (lf 3252619)) (node (node (lf 113810124955783) (lf 16108052592) (lf 113810124955783) (lf 113810124955783)) (lf 33538661720085) (lf 1794139) (lf 3539273)) (node (lf 963857191810515078) (lf 69823350956063) (lf 128108608413863) (lf 9664225296)) (node (lf 303139) (lf 127008023109831) (lf 8855513644349823500462) (lf 15033172003))) (node (node (node (lf 9597689991) (lf 1597547) (lf 9597689991) (lf 9597689991)) (lf 11879702671) (lf 123709085556881) (lf 3408153)) (node (lf 10134659219) (lf 12282290327) (lf 69825498701855) (lf 3539287)) (node (lf 837756402579759250) (lf 140200551866551) (lf 62129453998121) (lf 100066027552796)) (node (lf 99517413499013) (lf 119311039013061) (lf 1085497268139327664) (lf 100066832859176))) (node (node (node (lf 4899086345) (lf 138551887888456) (lf 4899086345) (lf 4899086345)) (lf 62125695639569) (lf 8043744303020015894674) (lf 3162411)) (node (lf 3556941829) (lf 16845889723) (lf 140202699612319) (lf 3441009)) (node (lf 846763051944411276) (lf 581699) (lf 1958123) (lf 98966650126366)) (node (lf 127004935774343) (lf 1053962173398220994) (lf 16980599003) (lf 12080144436)))) (node (node (node (node (lf 1106053) (lf 12214689846) (lf 1106053) (lf 1106053)) (lf 10994736881380318609442) (lf 14027448519) (lf 140204578824415)) (node (node (lf 112711552966797) (lf 15033262176) (lf 112711552966797) (lf 112711552966797)) (lf 8855301943827497320616) (lf 999917878962176198) (lf 3547567)) (node (lf 5838921751) (lf 103915996946589) (lf 129757943185604) (lf 3383707)) (node (lf 253969) (lf 47834058006599) (lf 69826572574767) (lf 12215148598))) (node (node (node (lf 10000343173) (lf 138551351017536) (lf 10000343173) (lf 10000343173)) (lf 11611185293) (lf 62128917192721) (lf 3350935)) (node (node (lf 927837190414786694) (lf 16913358972) (lf 927837190414786694) (lf 927837190414786694)) (lf 12148056213) (lf 16846151899) (lf 3260747)) (node (lf 153933104447496) (lf 69823216672799) (lf 1044962122311188646) (lf 117657408552976)) (node (lf 1466531) (lf 7896134315035445444742) (lf 13577312605488510992464) (lf 1925155))) (node (node (node (lf 10134610055) (lf 1597560) (lf 10134610055) (lf 10134610055)) (lf 16040452263) (lf 132505178546321) (lf 3277083)) (node (lf 10403111059) (lf 12953510057) (lf 105785658228184424664121374) (lf 3318163)) (node (lf 981886983952621714) (lf 140200551833759) (lf 15638257865) (lf 109961632350236)) (node (lf 1368103) (lf 7969930299079227113608) (lf 1859795) (lf 109962437656616))) (node (node (node (lf 110510650499207) (lf 126458065109076) (lf 110510650499207) (lf 110510650499207)) (lf 106114751783081) (lf 117112149942421) (lf 3178801)) (node (lf 99516339626131) (lf 1548349) (lf 140202699514015) (lf 3539313)) (node (lf 103364630315148) (lf 1859779) (lf 68727060930605) (lf 13087522846)) (node (lf 127005875298439) (lf 6241755205) (lf 16846119099) (lf 117659824472116)))) (node (node (node (node (lf 1204359) (lf 139650191573046) (lf 1204359) (lf 1204359)) (lf 1532079) (lf 14966972615) (lf 140204511707326)) (node (node (lf 9961593105864873598982) (lf 138553498501216) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12282405043) (lf 999917328870719638) (lf 3342661)) (node (lf 100615985488019) (lf 7084401006900703232156) (lf 129757942939812) (lf 85771570872336)) (node (lf 237585) (lf 98531217785703672605851654) (lf 140203907735759) (lf 1335363))) (node (node (node (lf 11074117765) (lf 14227767363) (lf 11074117765) (lf 11074117765)) (lf 15906218125) (lf 114912858284177) (lf 3547567)) (node (node (lf 792713258540826760) (lf 138554572243056) (lf 792713258540826760) (lf 792713258540826760)) (lf 34638307581975) (lf 1126021967331868826) (lf 3359055)) (node (lf 102815008792731) (lf 140200686117051) (lf 66528037642343) (lf 9664659472)) (node (lf 24741763391493) (lf 12101532530700077023300) (lf 13577312604388730732592) (lf 16107462768))) (node (node (node (lf 13355901063) (lf 17047249022) (lf 13355901063) (lf 13355901063)) (lf 8781505959783715618958) (lf 8855446076609906933904) (lf 3309861)) (node (lf 7748434236364146507923) (lf 12886376616) (lf 123710025162959) (lf 3424615)) (node (lf 1946329101) (lf 4362592305) (lf 128108608430249) (lf 126454307012636)) (node (lf 56628540153895) (lf 8560262142083443753096) (lf 1024121) (lf 126455112319016))) (node (node (node (lf 110512261111941) (lf 14228062292) (lf 110512261111941) (lf 110512261111941)) (lf 132504104607919) (lf 972894631594852500) (lf 3522869)) (node (lf 117108525670533) (lf 106115557187765) (lf 1585320401457348688) (lf 3424633)) (node (lf 122606218076311) (lf 11953868503918561476612) (lf 16175177933) (lf 123155906297886)) (node (lf 10920688686960707141640) (lf 14027432133) (lf 139105067180221) (lf 131953475846196)))) (node (node (node (node (lf 1597587) (lf 116561118134336) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 16040714383) (lf 3162371)) (node (node (lf 96217938927759) (lf 15436021862) (lf 96217938927759) (lf 96217938927759)) (lf 12282388627) (lf 123709622493385) (lf 3408201)) (node (lf 118208171532423) (lf 69823350956091) (lf 1612349146718330918) (lf 92368640737296)) (node (lf 794641) (lf 113812943986823) (lf 140203773452463) (lf 14227767331))) (node (node (node (lf 13221798021) (lf 15033172035) (lf 13221798021) (lf 13221798021)) (lf 7449485359) (lf 123709085556937) (lf 3490067)) (node (node (lf 936845489248256136) (lf 139654889193596) (lf 936845489248256136) (lf 936845489248256136)) (lf 1396149973036613654) (lf 69825498701915) (lf 3408215)) (node (lf 102815008776339) (lf 106115691307167) (lf 66527500754985) (lf 10469269532)) (node (lf 99517413531813) (lf 12101532530700077006856) (lf 1085498367919587504) (lf 16912769148))) (node (node (node (lf 4899020807) (lf 126457259802696) (lf 4899020807) (lf 4899020807)) (lf 62125695672361) (lf 14295916691) (lf 3424553)) (node (lf 5704425491) (lf 12819341499) (lf 123710025097375) (lf 3309933)) (node (lf 86322065875085) (lf 12953559217) (lf 1080992019110232232) (lf 139648446742556)) (node (lf 88859811120685952352403462) (lf 1794253) (lf 1024053) (lf 138549740404776))) (node (node (node (lf 900812294115631236) (lf 126458199326806) (lf 900812294115631236) (lf 900812294115631236)) (lf 132503030833321) (lf 52232641372183) (lf 3473719)) (node (lf 954848892909928580) (lf 139100906021045) (lf 15101313232) (lf 3539321)) (node (lf 855771350710796430) (lf 117111478853765) (lf 16980484301) (lf 10604183582)) (node (lf 10920940892388331913224) (lf 13758931085) (lf 139105000063164) (lf 105565330604086))))) (node (node (node (node (node (lf 548869) (lf 117659958689846) (lf 548869) (lf 548869)) (lf 11879653513) (lf 5302181903) (lf 210015244632126)) (node (node (lf 95118293082253) (lf 138552827412566) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607913) (lf 122610110881991) (lf 3375425)) (node (lf 5838725143) (lf 106115557073053) (lf 15906709669) (lf 3416479)) (node (lf 8191210140077751713934) (lf 14295801989) (lf 1957999) (lf 12080021539))) (node (node (node (lf 2483200005) (lf 15772155968) (lf 2483200005) (lf 2483200005)) (lf 11879686285) (lf 62128917192777) (lf 3260675)) (node (node (lf 113811198697607) (lf 983147) (lf 113811198697607) (lf 113811198697607)) (lf 1387141674136010772) (lf 6376104027) (lf 3162443)) (node (lf 963870385950048390) (lf 34638576148511) (lf 131407143297191) (lf 13087408144)) (node (lf 319523) (lf 118211393151111) (lf 9372026984762365821102) (lf 15033720928))) (node (node (node (lf 10134560903) (lf 16107044931) (lf 10134560903) (lf 10134560903)) (lf 16040468655) (lf 132505178579089) (lf 3473689)) (node (lf 10403094675) (lf 855784546461073558) (lf 69825364451415) (lf 3440987)) (node (lf 981871590655615122) (lf 140200551866527) (lf 66527500509225) (lf 105563585773596)) (node (lf 12148121765) (lf 128107132035269) (lf 2056419) (lf 105564391079976))) (node (node (node (lf 40134926016521) (lf 139651399532616) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446929) (lf 1744981) (lf 3244331)) (node (lf 5704425477) (lf 12550824091) (lf 140202699579599) (lf 3457393)) (node (lf 86321998758028) (lf 1614019) (lf 2056427) (lf 100066161770526)) (node (lf 100617059360903) (lf 1679437) (lf 16980598971) (lf 13087703092)))) (node (node (node (node (lf 1204357) (lf 131953610063926) (lf 1204357) (lf 1204357)) (lf 1433773) (lf 14966989007) (lf 140204578824383)) (node (node (lf 774704907479523460) (lf 15772418144) (lf 774704907479523460) (lf 774704907479523460)) (lf 8855234388183685070992) (lf 999917878962176150) (lf 3178821)) (node (lf 47832446984211) (lf 139100905971885) (lf 129757943185572) (lf 3441023)) (node (lf 532511) (lf 56630687899719) (lf 140203907735783) (lf 12885426211))) (node (node (node (lf 11074084997) (lf 139650862661696) (lf 11074084997) (lf 11074084997)) (lf 15906218149) (lf 101553901350691461298487312) (lf 3449251)) (node (node (lf 927837191354310790) (lf 17046683755) (lf 927837191354310790) (lf 927837191354310790)) (lf 103915996881045) (lf 14967070875) (lf 3293515)) (node (lf 1269787) (lf 69823216607263) (lf 1071984270166769830) (lf 123154966773776)) (node (lf 1859747) (lf 8486430125394151096454) (lf 13577312605488510992432) (lf 1335403))) (node (node (node (lf 11208351879) (lf 16912449603) (lf 11208351879) (lf 11208351879)) (lf 12819226767) (lf 132506252353681) (lf 3211553)) (node (lf 14161207443) (lf 12953493673) (lf 123710025195735) (lf 3490145)) (node (lf 1286173) (lf 140200551768223) (lf 15638257833) (lf 116558702215196)) (node (lf 30239724216359) (lf 8560226109437932765320) (lf 1859763) (lf 116559507521576))) (node (node (node (lf 110512261111943) (lf 14227955796) (lf 110512261111943) (lf 110512261111943)) (lf 97318524493969) (lf 119311307415701) (lf 3375413)) (node (lf 117108525670547) (lf 35738222026805) (lf 9371954918371161129118) (lf 3252619)) (node (lf 1302559) (lf 1613893) (lf 62129722466349) (lf 109961766567966)) (node (lf 6715398561535624495238) (lf 7315497029) (lf 9372081034554964132026) (lf 123157382692916)))) (node (node (node (node (lf 1335431) (lf 12885450816) (lf 1335431) (lf 1335431)) (lf 1053944579064430754) (lf 16040714439) (lf 140204511576254)) (node (node (lf 87420906365063) (lf 139653010145376) (lf 87420906365063) (lf 87420906365063)) (lf 12550840499) (lf 123709622509781) (lf 3162439)) (node (lf 118208171532435) (lf 9298023808194401632412) (lf 1892455) (lf 86871082516496)) (node (lf 532509) (lf 98531217821735768159698950) (lf 140203907735727) (lf 1597603))) (node (node (node (lf 13221601413) (lf 14228676692) (lf 13221601413) (lf 13221601413)) (lf 8707709976289488437388) (lf 132506252353743) (lf 3383707)) (node (node (lf 936828446616682632) (lf 139654083887216) (lf 936828446616682632) (lf 936828446616682632)) (lf 170428463505446) (lf 105181121531399715726917660) (lf 3211601)) (node (lf 120407194837147) (lf 106115691372719) (lf 62129454243913) (lf 138548129792016)) (node (lf 29139809902597) (lf 12101424440460528091144) (lf 132507192107217) (lf 983075))) (node (node (node (lf 13356032135) (lf 116561655005256) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 8855446076609772716176) (lf 3162407)) (node (lf 1220629) (lf 1531963) (lf 140202833862871) (lf 3457383)) (node (lf 4093878293) (lf 1441187619047702576) (lf 16175145161) (lf 131951865233436)) (node (lf 56627600613383) (lf 12175328519692063703106) (lf 991317) (lf 11275165736))) (node (node (node (lf 110512261177481) (lf 138552693194836) (lf 110512261177481) (lf 110512261177481)) (lf 132503030849681) (lf 117112082825364) (lf 3359031)) (node (lf 117110136348821) (lf 106115557187741) (lf 123709958062288) (lf 3449251)) (node (lf 105014032031887) (lf 117111747322053) (lf 16175177901) (lf 126454441230366)) (node (lf 10920940892388331929636) (lf 15906513101) (lf 16980590828) (lf 12080578612)))) (node (node (node (node (lf 873787397950718084) (lf 117660629778496) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094009381) (lf 8781650092566125265038) (lf 3187075)) (node (node (lf 113810124972175) (lf 138553901154406) (lf 113810124972175) (lf 113810124972175)) (lf 12550824083) (lf 119311374647496) (lf 3424585)) (node (lf 118209782210711) (lf 35738356211743) (lf 1612345848116068390) (lf 98965710602256)) (node (lf 794689) (lf 127008023060679) (lf 131407143362735) (lf 14228414548))) (node (node (node (lf 7231862348606289805445) (lf 15033983072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468967) (lf 132505178579145) (lf 3277077)) (node (lf 936845489248239752) (lf 12282388631) (lf 69825498701911) (lf 3424599)) (node (lf 120407194820755) (lf 140200686117039) (lf 57731273269289) (lf 10940022812)) (node (lf 11611218085) (lf 114912455614661) (lf 8892402629997261095088) (lf 17046683683))) (node (node (node (lf 4899020805) (lf 13422649416) (lf 4899020805) (lf 4899020805)) (lf 62126769446957) (lf 14698602707) (lf 3457321)) (node (lf 1946329093) (lf 12685107355) (lf 140202833862815) (lf 3285391)) (node (lf 103914386186389) (lf 106115624304816) (lf 893035) (lf 10603487262)) (node (lf 96218610196615) (lf 1695939) (lf 696373) (lf 139649252048936))) (node (node (node (lf 1155085) (lf 14362173526) (lf 1155085) (lf 1155085)) (lf 106114751766673) (lf 188022797295686) (lf 3506487)) (node (lf 1237015) (lf 139100906021021) (lf 123709958062288) (lf 3187075)) (node (lf 999886538786652302) (lf 13490495621) (lf 16980484269) (lf 138549069316126)) (node (lf 92919941079177) (lf 15906480269) (lf 16980476092) (lf 12214362166))))) (node (node (node (node (node (lf 155655) (lf 123157516910646) (lf 155655) (lf 155655)) (lf 15637749897) (lf 7449862223) (lf 210015244501054)) (node (node (lf 112710479126669) (lf 139652339056726) (lf 112710479126669) (lf 112710479126669)) (lf 132503030800529) (lf 119311441649815) (lf 3440961)) (node (lf 3691175943) (lf 139101174472877) (lf 15637979301) (lf 3506557)) (node (lf 253981) (lf 7822338331541218279556) (lf 69826572574823) (lf 12080930868))) (node (node (node (lf 4630814725) (lf 131954281152576) (lf 4630814725) (lf 4630814725)) (lf 15906250925) (lf 53331750363153) (lf 3293443)) (node (node (lf 113811198828687) (lf 1925240) (lf 113811198828687) (lf 113811198828687)) (lf 12685058213) (lf 1558297154291458074) (lf 3195211)) (node (lf 188425) (lf 69823216705591) (lf 1071984270166999238) (lf 109960827043856)) (node (lf 1351843) (lf 127007486173319) (lf 1974385) (lf 15435874339))) (node (node (node (lf 11208302727) (lf 16107724912) (lf 11208302727) (lf 11208302727)) (lf 12819226791) (lf 132506252353737) (lf 3490073)) (node (lf 12013707411) (lf 12953510069) (lf 69825364418639) (lf 3277149)) (node (lf 981886983952629915) (lf 105015642808479) (lf 13282196222757367775272) (lf 10469531676)) (node (lf 12148056197) (lf 128107668906181) (lf 2056403) (lf 11274838056))) (node (node (node (lf 4899282953) (lf 117661971955796) (lf 4899282953) (lf 4899282953)) (lf 91880723694654925561987088) (lf 51132995510293) (lf 3309867)) (node (lf 5704687637) (lf 16845856923) (lf 122609976598687) (lf 3482023)) (node (lf 103364630364308) (lf 1630403) (lf 1941613) (lf 105563719991326)) (node (lf 127005875364007) (lf 5436448837) (lf 17114816731) (lf 109963242962996)))) (node (node (node (node (lf 1335429) (lf 12214796342) (lf 1335429) (lf 1335429)) (lf 1532077) (lf 16040730831) (lf 140203773386943)) (node (node (lf 918828891648401540) (lf 131956428636256) (lf 918828891648401540) (lf 918828891648401540)) (lf 8855301943827497287824) (lf 972895731106496662) (lf 3227973)) (node (lf 47832447049751) (lf 139100905971869) (lf 127558517031076) (lf 3506559)) (node (lf 794655) (lf 47833655336967) (lf 132507192058063) (lf 12886237248))) (node (node (node (lf 13221568645) (lf 13422362691) (lf 13221568645) (lf 13221568645)) (lf 12684992653) (lf 123709085573321) (lf 3482023)) (node (node (lf 82209907429028706310520840) (lf 17047576702) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 846776247694688404) (lf 14698569883) (lf 3342667)) (node (lf 10404369013426501156891) (lf 106115691405495) (lf 1071983720075411622) (lf 126453501706256)) (node (lf 1351717) (lf 8486466157489704943750) (lf 13577312605488510795824) (lf 1925283))) (node (node (node (lf 13355835527) (lf 16913031292) (lf 13355835527) (lf 13355835527)) (lf 16040583343) (lf 8855446076609906966728) (lf 3178789)) (node (lf 12013756563) (lf 12215287976) (lf 140202833862875) (lf 3514795)) (node (lf 1946378261) (lf 9371810785588751548590) (lf 132506789404873) (lf 117658213859356)) (node (lf 56628003282983) (lf 8560262138234951729288) (lf 1728691) (lf 117659019165736))) (node (node (node (lf 92918464454789) (lf 15772319828) (lf 92918464454789) (lf 92918464454789)) (lf 132503030849705) (lf 118761551708356) (lf 3391797)) (node (lf 117110136283283) (lf 35738221977645) (lf 1843297) (lf 3375481)) (node (lf 4228112407) (lf 46734412161093) (lf 13429788191944845393964) (lf 116558836432926)) (node (lf 8486285992611741450374) (lf 7315628109) (lf 2072701) (lf 126455917625396)))) (node (node (node (node (lf 1597575) (lf 13087801408) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 13893165199) (lf 140203706269886)) (node (node (lf 96216999387271) (lf 15435915366) (lf 96216999387271) (lf 96216999387271)) (lf 12148170899) (lf 119311441764553) (lf 3227975)) (node (lf 118209782145171) (lf 9298010295745849426076) (lf 61029808136231) (lf 9663963152)) (node (lf 794653) (lf 118211393167559) (lf 132507191861423) (lf 13422362659))) (node (node (node (lf 11074183301) (lf 14362001475) (lf 11074183301) (lf 11074183301)) (lf 1433647) (lf 123709085573265) (lf 3211535)) (node (node (lf 7674638247921714299016) (lf 16912449656) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 170428463505430) (lf 105181121517887267174711324) (lf 3391829)) (node (lf 102814874558611) (lf 106115691372703) (lf 62129454243881) (lf 139647641436176)) (node (lf 10773096719422698307588) (lf 12101532526851584983048) (lf 132507057856721) (lf 1335416))) (node (node (node (lf 7305658333200028598407) (lf 117661166649416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695688745) (lf 14430150867) (lf 3309863)) (node (lf 1946329107) (lf 4094124059) (lf 123710025162911) (lf 3506535)) (node (lf 6241361941) (lf 12953575613) (lf 16175145129) (lf 10469965852)) (node (lf 56628540137479) (lf 1695949) (lf 991285) (lf 131952670539816))) (node (node (node (lf 900812293645844612) (lf 139652204838996) (lf 900812293645844612) (lf 900812293645844612)) (lf 106114751766697) (lf 118761551593620) (lf 3408183)) (node (lf 117110136283269) (lf 139101174472891) (lf 123709958062288) (lf 3473785)) (node (lf 122606218076303) (lf 13758963909) (lf 139104396091597) (lf 10604077086)) (node (lf 10920940888539839889416) (lf 14027432077) (lf 139105000063164) (lf 138550545711156)))) (node (node (node (node (lf 1089541) (lf 123158187999296) (lf 1089541) (lf 1089541)) (lf 7315234853) (lf 1712209) (lf 3195139)) (node (node (lf 113811198713999) (lf 139653412798566) (lf 113811198713999) (lf 113811198713999)) (lf 6863008549520194945170) (lf 123159866687688) (lf 3457353)) (node (lf 118209782145159) (lf 69823350956087) (lf 131407277777095) (lf 100065222246416)) (node (lf 10625756967207314882576) (lf 118210990497927) (lf 140203773255855) (lf 14362001443))) (node (node (node (lf 1105927) (lf 15435874371) (lf 1105927) (lf 1105927)) (lf 11879702695) (lf 114912724066449) (lf 3326229)) (node (lf 1204243) (lf 12819292327) (lf 53332690001951) (lf 3473751)) (node (lf 120409073901723) (lf 140200686117023) (lf 66528037642313) (lf 92369446043676)) (node (lf 12148088997) (lf 119310502125765) (lf 1085498367919390896) (lf 17046986878))) (node (node (node (lf 40134925950981) (lf 131954818023496) (lf 40134925950981) (lf 40134925950981)) (lf 35737416572945) (lf 14430134419) (lf 3506473)) (node (lf 3557007381) (lf 16845873339) (lf 140202699612375) (lf 3375473)) (node (lf 103914386186381) (lf 1597507) (lf 909419) (lf 10940039198)) (node (lf 127005338443943) (lf 1794255) (lf 25233924200) (lf 100067638165556))) (node (node (node (lf 86321394720901) (lf 15772336214) (lf 86321394720901) (lf 86321394720901)) (lf 132504104607917) (lf 188022797295638) (lf 3522871)) (node (lf 3691175955) (lf 106115557138605) (lf 15101264080) (lf 3219847)) (node (lf 999903581552459926) (lf 14295867589) (lf 15906480301) (lf 139648580960286)) (node (lf 11879653543) (lf 1062963875027648652) (lf 2089087) (lf 13087719478))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126456051843126) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560081976655523119240) (lf 100949364644900102929432590) (lf 1720444884026638398)) (node (node (lf 112711552868493) (lf 126458870415456) (lf 112711552868493) (lf 112711552868493)) (lf 132504104607889) (lf 122609976533143) (lf 3522881)) (node (lf 5838659591) (lf 139101174472861) (lf 15906414757) (lf 3359103)) (node (lf 6509813789) (lf 1630279) (lf 69826572574799) (lf 12214255651))) (node (node (node (lf 9463472261) (lf 12885884992) (lf 9463472261) (lf 9463472261)) (lf 12684992677) (lf 62127843385361) (lf 3326211)) (node (node (lf 783713206245908614) (lf 16912449643) (lf 783713206245908614) (lf 783713206245908614)) (lf 12685058197) (lf 14967070931) (lf 3244363)) (node (lf 172041) (lf 69823216672815) (lf 1071984270166999206) (lf 116557896908816)) (node (lf 1368227) (lf 127008023044231) (lf 62129722499121) (lf 15436374118))) (node (node (node (lf 13355786375) (lf 983107) (lf 13355786375) (lf 13355786375)) (lf 11745419407) (lf 123709085524113) (lf 3522841)) (node (lf 14161191059) (lf 12282405033) (lf 69825364418591) (lf 3211615)) (node (lf 981886983818403986) (lf 140200551833775) (lf 16175145191) (lf 13087506460)) (node (lf 6641602578041397330052) (lf 8560262142083443769540) (lf 2056371) (lf 13087604776))) (node (node (node (lf 92918464454791) (lf 123159530176596) (lf 92918464454791) (lf 92918464454791)) (lf 91882494649641645491191824) (lf 1531274456545656852) (lf 3326251)) (node (lf 83418980840616371454885892) (lf 9224227824150620029082) (lf 140202699579551) (lf 3506545)) (node (lf 103364630364300) (lf 1728707) (lf 68727060930637) (lf 10603749406)) (node (lf 127005338427527) (lf 6241787981) (lf 17114816699) (lf 116560312827956)))) (node (node (node (node (lf 1597573) (lf 138550679928886) (lf 1597573) (lf 1597573)) (lf 1433763) (lf 14027448463) (lf 140204511707358)) (node (node (lf 918828892453707908) (lf 15033368672) (lf 918828892453707908) (lf 918828892453707908)) (lf 8855301943827363070096) (lf 999917878962077846) (lf 3293509)) (node (lf 47832446984199) (lf 139100905906333) (lf 129757540286628) (lf 3539327)) (node (lf 6510092319) (lf 56630687883271) (lf 132507192058031) (lf 1597475))) (node (node (node (lf 10000375941) (lf 13423370312) (lf 10000375941) (lf 10000375941)) (lf 15906349229) (lf 132505178595529) (lf 3514795)) (node (node (lf 114910844559501) (lf 16107110512) (lf 114910844559501) (lf 114910844559501)) (lf 1499191) (lf 16846119067) (lf 3490125)) (node (lf 87421711769747) (lf 106115691405471) (lf 1908841) (lf 131951059927056)) (node (lf 29140078370853) (lf 1646665) (lf 13577312605488242360368) (lf 16107044899))) (node (node (node (lf 11208417415) (lf 17046683715) (lf 11208417415) (lf 11208417415)) (lf 16040452239) (lf 8855378520966094717072) (lf 3195173)) (node (lf 14161240211) (lf 12886393000) (lf 123710025195679) (lf 3359079)) (node (lf 4093878299) (lf 1581121) (lf 132506789404841) (lf 123155772080156)) (node (lf 30239321546759) (lf 8560262142083443769480) (lf 137454121795762) (lf 123156577386536))) (node (node (node (lf 110510650499205) (lf 131955623329876) (lf 110510650499205) (lf 110510650499205)) (lf 106114751783057) (lf 118761551708308) (lf 3506485)) (node (lf 99516339626117) (lf 68723839311901) (lf 6510338141) (lf 3408249)) (node (lf 87421577519247) (lf 46734143692805) (lf 16980517101) (lf 117658348077086)) (node (lf 1384489) (lf 100344827939109294114897932) (lf 1711436585126035516) (lf 12080472116)))) (node (node (node (node (lf 1335443) (lf 109964048269376) (lf 1335443) (lf 1335443)) (lf 3288703013) (lf 16040845519) (lf 1148555359906676926)) (node (node (lf 113809185431687) (lf 131956831289446) (lf 113809185431687) (lf 113809185431687)) (lf 12550856883) (lf 123709622509769) (lf 3375433)) (node (lf 100615985488007) (lf 1564735) (lf 1612349146718330950) (lf 10939924496)) (node (lf 532497) (lf 127007486189767) (lf 140203773452495) (lf 13423108168))) (node (node (node (lf 13221666949) (lf 14362894422) (lf 13221666949) (lf 13221666949)) (lf 4228259887) (lf 132505178595473) (lf 3490065)) (node (node (lf 936845489248256140) (lf 17046683768) (lf 936845489248256140) (lf 936845489248256140)) (lf 170427993604118) (lf 1826911) (lf 3359063)) (node (lf 120407060603027) (lf 140200686117047) (lf 66527500755017) (lf 86871887822876)) (node (lf 10773132750418740527108) (lf 12101532530700077023240) (lf 1085498367919587536) (lf 16912449571))) (node (node (node (lf 1122313) (lf 123158724870216) (lf 1122313) (lf 1122313)) (lf 62126769446959) (lf 14698586323) (lf 3375401)) (node (lf 3556941843) (lf 1414164371881811994) (lf 140202833862863) (lf 3178857)) (node (lf 6241624093) (lf 12953575601) (lf 15638012073) (lf 138548935098396)) (node (lf 88859811084653856798556166) (lf 1679555) (lf 1024085) (lf 11275272232))) (node (node (node (lf 900812294115631238) (lf 123159664394326) (lf 900812294115631238) (lf 900812294115631238)) (lf 97318390276241) (lf 1761367) (lf 3424567)) (node (lf 810733704834072708) (lf 103916399665309) (lf 15101313240) (lf 3506553)) (node (lf 105014031999119) (lf 14295834821) (lf 139104396091565) (lf 131951999451166)) (node (lf 10920940892388331929608) (lf 15906480325) (lf 16980590780) (lf 139650057355316)))) (node (node (node (node (lf 1409359877) (lf 126456722931776) (lf 1409359877) (lf 1409359877)) (lf 11879686309) (lf 62127843434569) (lf 3227907)) (node (node (lf 96217938911367) (lf 16107044971) (lf 96217938911367) (lf 96217938911367)) (lf 1482805) (lf 123159866671304) (lf 3490121)) (node (lf 819742003734659206) (lf 69823350956079) (lf 131407277777063) (lf 105562780467216)) (node (lf 1335331) (lf 127007083520135) (lf 9372026984762366017742) (lf 14362632278))) (node (node (node (lf 2617434119) (lf 15436636262) (lf 2617434119) (lf 2617434119)) (lf 12819243183) (lf 132506252353741) (lf 3375385)) (node (lf 1234000593027235859) (lf 12819292311) (lf 69825498701903) (lf 3490135)) (node (lf 120409073868947) (lf 105015911309471) (lf 66528037642281) (lf 98966515908636)) (node (lf 11342749829) (lf 119310502125705) (lf 1085498367650955440) (lf 98967321215016))) (node (node (node (lf 2751602697) (lf 13422755912) (lf 2751602697) (lf 2751602697)) (lf 62126769446953) (lf 14698569875) (lf 3522857)) (node (lf 5704491029) (lf 12819325083) (lf 122610245099679) (lf 3408241)) (node (lf 103914386137229) (lf 565315) (lf 1941739) (lf 92369580261406)) (node (lf 127005875314855) (lf 1794243) (lf 17114833147) (lf 105565196386356))) (node (node (node (lf 95117487743109) (lf 131955757547606) (lf 95117487743109) (lf 95117487743109)) (lf 132503030833297) (lf 188022327394326) (lf 3391803)) (node (lf 5838659603) (lf 106115557138589) (lf 1892579) (lf 3375485)) (node (lf 999903581552459918) (lf 117111747289221) (lf 139104127393965) (lf 11274616867)) (node (lf 11342749833) (lf 5436465223) (lf 69826438225983) (lf 109963377180726))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x181245dc38b08f5 0xcec10948bd8652 0x14420d43318662 0x90c0a484d90302) (w 0x23245fc211047e 0x138c24448c187f2 0x231638486b69187 0x1af431686d30a35)) (q (w 0x14ec0e884810c5b 0x1c2433948c78716 0x232e26088bc9193 0xaca380c7030e01) (w 0x6d410483270396 0x186c310864d0cc6 0x6d600386190c3e 0x149a326c24f0151))) (q (q (w 0x161430148cd8b96 0x11a40de82ac919f 0x171430748d18b9a 0x23562b785f291a7) (w 0xb6c0a448d78bc2 0x181246cc16302d2 0x18ae35d862b0e16 0x236e26c84cf07c1)) (q (w 0xad246ec5c508dd 0x177c2f948df821a 0x1c1e384870691c3 0x238e09780e902c1) (w 0x131c472c62b08f9 0xde423848e7821a 0x1c0436f48e981ea 0xa6414b81468dbf)))) (q (q (q (w 0x1fc42b787f491d7 0xcbc19c821291db 0x23c62ef85f691df 0x2094479c56f11c1) (w 0x1a9247ac8291056 0x2441e986350dfa 0x23c2000c0030002 0xc2c2fb40038602)) (q (w 0x14c42d740918bbe 0x23de19e86128c6b 0x142235ac7030d69 0x14a247cc3770ade) (w 0x23f61cd88fb83be 0x1232365c6cd0d95 0xdcc23648ff8736 0x240e2ef85f49203))) (q (q (w 0x1812482c39d091d 0x178c1734907863a 0x9d613a82129213 0x1e6c436833110e9) (w 0x24361b984749217 0x17d2487c56f0bf5 0x1b2435549118b8e 0x244e10483d30cca)) (q (w 0x17da201c40308f5 0x18a433349158602 0x115423746678412 0x246618685f6922f) (w 0x19b248dc5e30425 0x212400d466d8e06 0x15d42fd48498f6a 0x247e1ce848c923b))))) (q (q (q (q (w 0x2462490c12f0035 0xd0410949238bbe 0x1bc637986f0924b 0x1c2436749278d0a) (w 0x24a62f084b08d9f 0x11f2332c6650411 0x6a35bc6330d6e 0x11c23b4c75d0ed2)) (q (w 0xfcc284492b86ee 0x11b2497c3f1125b 0xc74159493186fa 0x24d61bb850c9267) (w 0x1aea49bc5e90b9d 0x24e638586bb8de6 0x1bcc34d493b88f6 0x24fe2ef860e927b))) (q (q (w 0x1c2c33bc6f30ced 0x250e30282b31283 0x1a8c30d868b06e1 0x8ac2c0494587a6) (w 0x84a4a3c5090a1a 0x1bcc32c49498616 0x25224a5c6e10cb3 0x19cc15b494985f2)) (q (w 0x4cc258494d8c66 0x25462bc8508929f 0x84a4a9c5790a15 0xd324aac2fb061e) (w 0xd360c0817b05be 0x342313c6290c4d 0xa5c2e74629852a 0x256636686be92af)))) (q (q (q (w 0x17842e7495b8cf6 0x257e1b5850c92bb 0x258626083291285 0x258e2df82250b6d) (w 0x1afc317867b056d 0x1afe2f382128c5f 0x20aa34fc6cd0d3d 0x18c432349658336)) (q (w 0x188430f80068c8f 0x91411e835a8c3f 0x1886098817c848b 0x197a49bc45b126d) (w 0x18c433e465f8c62 0x259e0ee82128cfb 0x25a62118541076d 0x4c40b3496b80ca))) (q (q (w 0x18c6318867092db 0x173a338c1ad12bd 0xec24afc5e70536 0x198c104496f8846) (w 0x25c603283b48cc7 0x84a353c6a707a5 0xbdc10942f185e2 0x208c3a189738612)) (q (w 0x1b8e37286e292eb 0xc3448c85c70559 0x1794270894e92ef 0x18cc339893292f3) (w 0x1a76372869c8c67 0x8ca4bdc0cd0539 0x6543a1497d8106 0x15ec2fc497f8336)))))) (q (q (q (q (q (w 0x19403087189303 0x26162bd850a9307 0x1a4c3c1010571 0x1dea30cc61b0c32) (w 0x4bc0be461b831a 0x261e19489869313 0x11fa4c5c19b1051 0x1b9432d498d8c5e)) (q (w 0x12024c7c6430cb7 0x158c35f499181f6 0x264e09983e08d7f 0x18424cac29705cd) (w 0x115424549978bbe 0x266e1c1850c9333 0xc4a4cec0fb08fd 0x185a4cfc22f05ba))) (q (q (w 0x4bc0b249a18692 0x269604180b69347 0x5a40b2807d1241 0x9fc05b492188d6) (w 0x26a61c18474934f 0x11b24d5c37707a1 0x3ec0c049ad86ee 0x116414c85ce935f)) (q (w 0x3ac09780d09363 0x26d60cd87de9367 0x17ba4dbc1950e7d 0x1c2432b49b98aca) (w 0x116423746738ce6 0x26f619488e69377 0x5ea4dfc13302c9 0xb8c2e749c18186)))) (q (q (q (w 0x91c05442e585ca 0xbc617e82f09387 0x6040be84151325 0x13d246dc36511b6) (w 0xfdc285499389aa 0xdac23a49c58a1a 0x27264a581f6938f 0x272e26383210c09)) (q (w 0x15044e6c06503ed 0xe2c2638480939f 0x274e21383b693a3 0x2e24eac0a502fd) (w 0x161430049d78132 0x276e379870a93b3 0x277600580090241 0x84a4efc08302d1))) (q (q (w 0x134424449e18b32 0x116c265848893c7 0x45422e848c93cb 0x27a608a884893cf) (w 0x27ae2de851f0b81 0x27b6032805f0e49 0x27be18088a905e1 0xbce17983030425)) (q (w 0x168a4f8c4db0c25 0x8a40b449f38826 0x27de27f852693eb 0x16ac4fcc6f30dc1) (w 0x1b742d749fb8da2 0x27ee4fd851893fb 0x17d24ffc43909f9 0x276c3684a018aca))))) (q (q (q (q (w 0x280e155850e93b7 0x13ea369c6e50da5 0x13da372c43309a2 0x27e434d4a058996) (w 0x109c1dc85b10d37 0x26412849f980c6 0x282646286ec940f 0x4c41734a0b88fa)) (q (w 0x24e649c847c941b 0x5924ccc4931331 0x14e442c4a0f8262 0x174c4394a118a86) (w 0x17d250ac5d11427 0xe2c42e4a178ade 0x11c2944a1990fe 0x28762e186109437))) (q (q (w 0xee250fc36b0771 0xfcc27e4a21884e 0x189e31380069447 0x289627f85470a51) (w 0xee2513c2250a1d 0x2640c04a2980c6 0x28b604980b89457 0x2492517c5530b81)) (q (w 0x1a6c1db4925868e 0x1a6e21385850b5e 0x16aa518c39f079d 0x280c2fc4a338b0a) (w 0x97c12e872e9407 0x28de16e85ce946b 0x5a2343c6890d0d 0x24e44e546898062)))) (q (q (q (w 0x1afc3084939898e 0x11402580b09473 0x217413087249477 0x1b4637986d0947b) (w 0x1bce2b883750a11 0x28fe18282f50425 0xc5610582110629 0x2092520c4ff0a49)) (q (w 0x1afa521c71f04c2 0x291630a86130b26 0xbbe43082ef0e91 0x291e2a1853f10b9) (w 0x17cc524c5c30a1d 0x84c1a186129497 0x131c3024a4d8d7e 0x193620c864c949f))) (q (q (w 0x270a460c0331181 0x6a414e49c38096 0x17ae2b185ea853b 0xeb22cfc5610b3d) (w 0x15842d043ad86ca 0xeae1b283aa8b43 0x11821d4c3650751 0xd8c1c2446186ce)) (q (w 0x7ae0d381ea870b 0x168a0f6c1a703d9 0x157c2c045a38ac2 0x71e0d281c68b03) (w 0x267a171c2e312f5 0x15844f9497b8be2 0x15b62ad856c933f 0x75a0ecc1a303b1))))))) (q (q (q (q (q (q (w 0xd7c1b841d78346 0xe4e1b0839286e3 0x6da1c8c3610721 0x1e344ba41b78342) (w 0x274608189d092eb 0x27e2201c4c50805 0x90445f49f384c2 0x24861b18920917f)) (q (w 0x6d234dc5330d35 0x189400341b58342 0x187630e80068c4b 0x2fa003c623000d) (w 0x198410440bf8c72 0xb5e33f82d68413 0xf4a311c6a307a5 0x1aa41e946398d4a))) (q (q (w 0x19fe35583d28cc3 0xfba1e9c6ad07a5 0x1ac420343ef8d5e 0x129636184a4880f) (w 0xb5a203c709080d 0x1b3431b42d78e06 0x191636686448c6f 0xfba05fc6cd017d)) (q (w 0x1bec32943ef8d9a 0x1a4e37d86928ca7 0x188a104c6fb0411 0x1bf432746238df6) (w 0x187637e861c8c9f 0x1a3231cc6fd0c71 0x1bac34a468d8dd6 0x1e36d80068d2b)))) (q (q (q (w 0x1a3a330c6db0cc1 0x1b24312468f8d92 0x19fe364867e8c4b 0x6a31ec6810c79) (w 0xd9c00d43db87b6 0xd8e1b1801a86cf 0x6a340c78f0035 0xd7400d46a39082)) (q (w 0xd961b2801a86bb 0x6a1b4c3690035 0xf7c00d43d787ae 0x1a963e3801a87bf) (w 0x6a354c82f0035 0x205400d46ab9066 0x1abe426801a8d5b 0x6a358c8510035))) (q (q (w 0x20dc00d46c3908a 0x1b363fe801a8d93 0x6a36dc83f0035 0x1f8c00d46eb9076) (w 0x1bf6391801a8df7 0xf8200dc7470035 0x1e4c1f040198032 0x3e00783e08e07)) (q (w 0x1c0a00ac01507c1 0x6a417143e18f5a 0x1a060cf868085c7 0xd72351c7ab0d45) (w 0x6ac1b4435d8f22 0x1a963c086a486d3 0x1aaa354c7970d51 0x1e3435646ab8f36))))) (q (q (q (q (w 0x1abe3dc86ae8d5b 0x1b0a358c7bd0d61 0x1e7c36446c38f62 0x1b363c486cc8d93) (w 0x1baa36dc7a70db5 0x1e1437d46eb8f46 0x1bf638b86fc8df7 0x27ca00dc73b0035)) (q (w 0x4445f47038a82 0x11641bc83668e13 0x26aa38bc46f08ea 0x2122391c4450aa6) (w 0x229400780150032 0x1e3e33e82b48e8f 0x9e418847938e1e 0x17ec2f985c10bc6))) (q (q (w 0x16da3d6c5550ade 0x523e3c571087e 0x17da3f1c4cd09ae 0xe2c3f647fd845e) (w 0x77c29348158fca 0x20be2aa84ff0b16 0x7e4419c94b0b61 0x10a6130805f0852)) (q (w 0x11c241bc36b08e5 0x108c1dc483b892a 0x17dc112891a907f 0x177c30948418bf6) (w 0x9ec1378212908b 0x214607e861e909b 0x123245fc0e90d55 0xa4c506491b8b8a)))) (q (q (q (w 0xd6c42685e31297 0x156c2ae85aa9357 0x68c0d081f293e7 0x137c22d894e93f3) (w 0x44c0684a518bc2 0x4bc14a8a5388ba 0x21343984a5581d2 0x15b252bc7b5114a)) (q (w 0x1bd22b6c67f0db2 0x139c42246d98cb6 0x296e0d682ac94b3 0x211252ec5e30bed) (w 0x29862738a5f867a 0x23a003c0070c75 0x74428d463b87f2 0xca4260860694c7))) (q (q (w 0x299e079846e94cb 0x1d1a534c3951185 0x1ab2535c4e509be 0x29b600780150032) (w 0x1ac2537c1cf056d 0x29c6456800f002a 0x29ce03e806f0175 0x2c2516c0691459)) (q (w 0x29de0498a758106 0x4a2428c10510a1 0x40415a4a7981ce 0x241608c890494f7) (w 0x11ba53ec7070c09 0xc5c1ad4a7f81a6 0x247e08c891e9503 0x28b65398a2d1091)))))) (q (q (q (q (q (w 0x2a0e08981191091 0x180a4f4c11d13d1 0xb3a11bc2370472 0x19a211cc2ad0522) (w 0xaca133c2670412 0xe6c2444a85864a 0x281e1a28a06950f 0x2522544c3491089)) (q (w 0x2a2e0d385610492 0x20aa003c00701cd 0x1d5a073c76509ce 0x1be2546c30105fe) (w 0x139c3bd4a8f8c8e 0x162c2df4a919172 0x2a5603281f49527 0x17da54bc9490559))) (q (q (w 0x2a6e1568a998b8e 0x15743004a9d8602 0x2a3e54785dc953f 0x1534550c39b0a49) (w 0x11542394aa38b16 0x2a9e03283b6954b 0xee2554c03906c5 0x7941614aab884a)) (q (w 0x8e01181f4955b 0x23fe22a849511fd 0x1772557c0f50d5d 0x7e2558c65b0dea) (w 0x1a7c37b4ab3931e 0xc043dc89ee956b 0x2ade0f482c293df 0x2ae622a80f308e5)))) (q (q (q (w 0x1772554c1a51551 0x46c1614927924e 0x208e4118a6c9577 0x22e43bd8a9111ed) (w 0x29b608082b691ef 0x2af618585771205 0xd6a55fc01906c9 0x2b0619e8a4504fa)) (q (w 0x2b0e079830d0471 0x2b162c781e50a4d 0x6400780150d91 0x27a4245487d90fa) (w 0x2b1e22a849093d3 0x123a564c5e30bf1 0xad2565ca8314d6 0xcc451c4acd9192))) (q (q (w 0x17da51cc27d04e2 0x7440fa4acf8bc2 0x2b4e143835a95a3 0x2a1e24a8455150d) (w 0x123a56ac5830c01 0x84a56bc0fb070e 0x178c29485250492 0x17ec2fb85770b86)) (q (w 0x2b6e4a088ca95b3 0x22e256ec91d0e8d 0x14aa56fc77b0982 0xdac1da4ae18b1e) (w 0x2b9600a8aa895c7 0x1a9a573c34b1489 0x29c225cc4bf0972 0x84a25fc8ad0032))))) (q (q (q (q (w 0x124213ec27d04e2 0x29c607d88ad870e 0x6a574c3a70919 0x1cda575c0f301ea) (w 0x2bb60798aeb0232 0x2afe1ca839d157d 0x1b0a577c273016d 0x2bc64508019002a)) (q (w 0xd92566cacd0d05 0x11544744af381da 0x2bae0768aea95eb 0x14a4292824903d5) (w 0xf3c01683c695ef 0x2bee076847095f3 0x5a257ec24d0b41 0x15d44704aff810a))) (q (q (w 0x2c0e04c80b69603 0x24c0584b0584e6 0x2c2633981f4960f 0x2aaa585c40d0b45) (w 0x3cc1564aab80c2 0x40418d82b4961b 0xd7c1d8882c961f 0x9c05b4b1186c2)) (q (w 0x104c1d54b138172 0x121c1d44b158a3a 0x522243c0510822 0x108c2784b178192) (w 0x2e4013808e9633 0x10b427d4027816e 0x2a258ec4d91637 0x133c0be817b0496)))) (q (q (q (w 0x10441d640a987ba 0x2c8620483a8963f 0x1a6a51cc58b1471 0x11450d469b8716) (w 0x2c8e121828a9437 0x2c963e485370fa1 0x1efa593c45708e5 0x70c2854b298baa)) (q (w 0x14f43ea4b2b8ae6 0x2cbe2838472965b 0x1422598c4ff0a15 0x45c3524b3389fe) (w 0x11542464b358222 0x2ce61bb8474966f 0x2cee07a80ed0d49 0x23c24edc9db0a31))) (q (q (w 0x100c2034b3d860e 0x100e46285870712 0x26b2203c45508d9 0x18434d49ad8932) (w 0x2ce624c8b38967f 0x28825a0c493122d 0x231423f4a2180c2 0x2d1612186149687)) (q (w 0xeda5a3c23d03d9 0x11142e04b498d2e 0x2d3625b847c9697 0x58a5a7c11d166d) (w 0x68c159417182e2 0x2d46084847e8567 0x112c1d980610e41 0xece1af8361083a)))))))) (q (q (q (q (q (q (q (w 0x11ba390c4ff0b9d 0x1d125a9c46d006e 0xc743154b55832a 0x1e3c3604b578976) (w 0x164e2c9861496b3 0x20c25adc24f0301 0x17444254b5d8ba6 0x2d865a8883496bf)) (q (w 0x2d8e078837908e9 0x25ba5b2c5d50fc1 0x25be1af83610a7a 0x25bc416849516c1) (w 0x1bb437b88c50d3e 0xddc4164b6186c2 0x11cc5b085dd0a7a 0x28242ee4b6788de))) (q (q (w 0x26b44164a0996a2 0x17742e9853d1062 0x2dae22584f896d3 0xab25b6c4451059) (w 0xe5c2924b6f838a 0x2dce052818096e3 0xed25bac58b0c1d 0x135c30a4b77956a)) (q (w 0xed25bdc59116f3 0x2df61af83610a86 0x2dfe1cd84ff15ed 0x17ea5c0c22b038d) (w 0xd845314b83860e 0x2e1618385f694c7 0x2df455acab50bb9 0x240a5c3c0650a86)))) (q (q (q (w 0x2cbc2fd49038ade 0x2dce26c8b729713 0x18525c5c4db0c29 0x2e3e2c88b8d89d2) (w 0x2e4637688c516a1 0xc142fa4b93906a 0x2db25cac57b0bbe 0x1bb45b443b38766)) (q (w 0x2da61b08b51118a 0x24d25b6c49316b9 0x17e25cbc1bd09fe 0x3bc5b74b998af2) (w 0x2e6e019816896df 0x12325cec43509f5 0x17ea5cfc48b0822 0x14ec5314ba18af2))) (q (q (w 0x29ee1948a7a94c7 0x122a5d1c31d119d 0x12425d2c48900a2 0x15bc2854ba78232) (w 0x2eae1c2850c9753 0x184a5d6c04f0919 0x2ad257ec60f15fa 0x1f124b7c96f0a7a)) (q (w 0x115441d4baf837a 0x1254480483b86ee 0xe8c2484bb188aa 0x178c25781469767) (w 0x2ede21783d0976b 0x210a5dcc6ed0bb9 0xb6c2fb4b6996d2 0x17145d24bbb8282))))) (q (q (q (q (w 0x288e51185fa977b 0xecc588853d1085 0x126a1d9c82d083a 0xbfc0b24b1196da) (w 0x2efe24c8b5c96db 0x213c5e0c4db09f1 0x2c3c15a8767063a 0x2d44360867d0212)) (q (w 0x1af434e83b306c2 0xd84249883516a2 0xece5df87fb1622 0x2da23b3c2830b81) (w 0x245441a890f0b8a 0x20c43f084930602 0x17442e985d51096 0xece3fd83b31026))) (q (q (w 0xf1c22c804706cd 0xddc4d689350056 0x2e1c41684450e46 0x2d7a015cb5d0f22) (w 0x1f140de850b0ade 0x2d7a015c3b30056 0x20c423685010be6 0xac2e185c90ba6)) (q (w 0x1945be402b8766 0x298c36a869f105a 0x155441e882d0f8a 0x1fec01585470aa6) (w 0x14062b78ac88057 0x24aa3c8c2310b01 0x13fc286483588b2 0x204c2e28914907b)))) (q (q (q (w 0x17440c9884b08da 0xddc23a80f30e8a 0x213e1d985d31062 0x24a2531c4d909e9) (w 0x2e4c2ee49298996 0x174c418846f08aa 0x210c29e83b306c2 0x213c41687fb0056)) (q (w 0x64c16588128057 0x3cc3a28b870f8a 0x213c0158b5d105a 0xd8618e83528057) (w 0xece26685e50961 0xd92015c02b16c9 0xe5c1e34745974a 0x11b42e285f28f8b))) (q (q (w 0x2c461f883f3109f 0x16025aec31d0569 0x24f43424b5f845e 0xae01588468d0b) (w 0x180a5b4c25f0b5d 0x3ec15a4b7d863a 0x110c04280ba9727 0x2f0e186890e977f)) (q (w 0x2f162ef830d142d 0x2d925e3c42f0b7d 0x211c425890f0602 0x66c42385d11026) (w 0x1432409c02b1072 0x1774297853f175e 0x2d9c23a85c916c2 0x20c41bb85d50fc2)))))) (q (q (q (q (q (w 0x210c4b7882d0ba6 0xac41c87fb1026 0x3cc5aa47fb908e 0x175441887e10ff6) (w 0x211c01588390ba6 0x1fee2ca85b88057 0x204e20884130c1d 0x84a416c3ab0911)) (q (w 0x101a41cc9491302 0x116c245440786ee 0x14345c085089087 0x107427c496f8b92) (w 0x23144ce4981896e 0x2d861a482c296ab 0x1aaa5b2c06f0791 0x21b400a800f0032))) (q (q (w 0x252e1a1894a90db 0x168a5b3c08502c5 0x9a413a4b818486 0x163c13685b884eb) (w 0xeb25d7c5fb12aa 0xf1c1e88413008e 0xc9419389129793 0xe601c81c69797)) (q (w 0x1d0a5e6c509044e 0x13fc47d4bcf861a 0x84c4aa8ac897a3 0x2f4e29e85dc9593) (w 0x2f5622c80ed0c51 0x24a24e0c0c11381 0xcfc41c492988b6 0xb7c0a34839868a)))) (q (q (q (w 0x2f5e2e289f085bf 0x2f6621684390029 0x280e2e485c51405 0x2f6e29b853d112d) (w 0xad25eec925132d 0x2f864648bdf8212 0x17cc11782d90425 0x3c5784be38bee)) (q (w 0x15f428748a19142 0x2f462a58bd095e3 0x168612784190b41 0x14625f2c4bb08f9) (w 0x15243d787a50b0a 0x2f9e29781a30aa6 0x2a525f4c5d10f65 0x1eba54ac1a10346))) (q (q (w 0x27e43ca825f0aa6 0x2fae37c865f152a 0x1e6257ac49515e9 0x2fac2ee4bed8ba6) (w 0x1dfc29782c50f16 0x1eda5f5c7b3058e 0x40c49c4bef8ba2 0x27de0f289f69273)) (q (w 0x2a52340c0ed0d01 0x15bc5f74ab19562 0x1edc47c879897df 0x13fc5f585d10ba6) (w 0x150c3ca85390f4a 0xb1c3bf853f0f5e 0x11242e048f98f66 0x2fac3c5825f0f5e))))) (q (q (q (q (w 0x2ac43ca89f904a6 0x197c0fa805f0e2a 0x6840d185dd0df2 0x1ecc163877f11f2) (w 0x2fbc3d741a1858a 0x684162878b04be 0x177437c865f13f2 0xb1c3bf88f90f66)) (q (w 0x1e545bf87a48343 0x14bc3bf85430a72 0x6f42b78b308e2b 0x23e629785370f4a) (w 0xc5c5bfc4d31089 0x68c49982b30f76 0x19e4369851897d7 0x14f447c87ae8da7))) (q (q (w 0x2fbe4648bb891f3 0x2fac15b81090f39 0x12642034beb8346 0x2fce5a684f297e3) (w 0x14c43bf8b970f49 0x2fcc22287af0a7e 0x12645f8879d0212 0x1e1c5f5867b12b2)) (q (w 0x14bc2e987990342 0x23e42a1877e972f 0x17745cb879511f3 0x1e1c5f588c90dda) (w 0x17144d64b978342 0x2fb45cb878b122a 0x2fb6165877e97d7 0x1e2c5f587951562)))) (q (q (q (w 0x14fc5f64beb972e 0x2d2a5f6c56f0f5e 0x1dfc29f87af04e2 0x142c0e181bd0426) (w 0x2fb42fa85c30bc6 0x1e2c18087a9033e 0x23e43ca852f172e 0x11f25a5c7b317d6)) (q (w 0x70c4c2462f8c5e 0x2ac655887b2972f 0x1d6c18b8a590f75 0x19f453682b31266) (w 0xb2c3c585dd0df2 0x68c3ce8ab10efe 0x24ce3d981a10f0e 0x2a543d2854b0efd))) (q (q (w 0x19e44c6865b0716 0x68c4998109056e 0x24ce29781a10f0e 0x68c54acbef056d) (w 0x2f9c3dd4ab18a5e 0x1b3c159831714b2 0x177437c86ed0cfa 0x424080879d0eb6)) (q (w 0x14bc49987951562 0x24ce3d981a10f0e 0x197c4fc825306b5 0x247a4fcc5dd0df2) (w 0x9f44f585090782 0x140451284ff0b8a 0xe743d787a50bea 0x14fc29c8bed0f2a))))))) (q (q (q (q (q (q (w 0x1dfc4fc88f90e2a 0xc743c583010596 0x1e1c3d4819f062e 0x1ecc3ce89330342) (w 0x24ac4828680833f 0x12dc22a849515ea 0x174c3ca86050f32 0x1bb438785dd11f2)) (q (w 0x67c15988c90cfa 0x1ecc3ce81a10f0e 0x67c4b0875a833f 0x1e840d087870346) (w 0x20ec3cc419f9696 0x177447c85d30f2a 0x1d6c18b8a588783 0xace0d18a6d0566))) (q (q (w 0x1bb41e082a70bed 0x1eec2ef82b31192 0x6843c3879d033e 0x65439c419f8f66) (w 0xace5a587a11246 0x25641598be50f75 0x67c08482b70cf6 0x1e1c5a587a10346)) (q (w 0x162c4cb419f8342 0x68e27f8aa08343 0xace467858513b5 0xc741e0c9410c05) (w 0x1c561fb83848d03 0x7d239cc4b713b1 0x2fa43db46d98db2 0x774570419f833e)))) (q (q (q (w 0x149c20983a88eb7 0x1e1e1bb84728eff 0x2f1a3bfc77f11f5 0xe7c294478b8b22) (w 0x1e661c3899c8f2b 0x2f923cec5c508e5 0x1e9608487a196ae 0x13f23d4c26b13ad)) (q (w 0x126427e47af8816 0xa5c50647b7888a 0x1ece2ea87b28f77 0x149247cc4ff11f9) (w 0x170247ec3a10b36 0x1e0a48fc575087e 0x1e420cfc19f0f66 0x1254203478387f6))) (q (q (w 0x1c8e24c8722880f 0x23e23adc54f0eb5 0x126438b47918a96 0x1ece0608aec8e2f) (w 0x15b2384c3dd0e11 0x1314201456d8ab6 0x23e62a78bae8807 0x1de03b800900f1)) (q (w 0x1e6146820b051d 0xa3622983d508a1 0x26aa147c41f0805 0x1cc3984403860e) (w 0x1ac42444518fae 0x171459744538fae 0x24ae2fb85fb1536 0x2b92499c0f3061a))))) (q (q (q (q (w 0x284459249418032 0x26ae2f08918933b 0x13f24f5c3f70bf5 0x65440e49f9888e) (w 0xe2c07f847e9423 0x13e4222849a94b3 0xe2c28b4a6d89ee 0x2ac608481289543)) (q (w 0x17ea570c5df0b9d 0x11f2572c5770616 0x1b1c2644aed81fe 0xe2c23f44c98c72) (w 0x2bce07a8af28d8f 0x2bcc23983bd08dd 0x2d2e08582b6964b 0x22125d7c217036d))) (q (q (w 0x1df25e3c4c1097a 0x2f1e5e3876f0976 0x4345f3c4c708f9 0x2fae2e8888297d3) (w 0x1586296856113c1 0x13e23d7c7af09ed 0x124c23649e1887e 0x2fc619e89f097db)) (q (w 0xd4a4eac34b13a9 0x123a566c31d159a 0x2d925fac043008e 0x130c3004b6586f2) (w 0x2f9e0818be697ef 0x2fe62208435001d 0x11ca5fdc57b0be5 0x67c30c4bfd8b92)))) (q (q (q (w 0x18760cf861c8c33 0x187a313c19f0c4d 0x67c312461f833e 0x19960cf86648c4b) (w 0x198a333c19f0ccd 0x67c1044663833e 0x244e0cf89128413 0x1a133c19f04cd)) (q (w 0x67c4284007833e 0x67e0cf8bca90a3 0x75e312865503ad 0x68a32ac6610d89) (w 0x152c29341a38a92 0x16ba5e5c4ff03be 0x543754bff8846 0x222e4458019001e))) (q (q (w 0x1462600c62707a5 0x17740e886ed0d9e 0x30162aa85b89807 0x301e22e81150915) (w 0x5a2604c5c70be5 0x259a605c231045e 0x12b40a34967834e 0x8441884c0d819e)) (q (w 0xe9c2944c0f8416 0x185a609c1e11823 0xdb46004c15924a 0x11d401483c8982f) (w 0x3d4239437986f2 0x170c2e582e69833 0x30760e4852c9837 0x149a60fc0470751)))))) (q (q (q (q (q (w 0x17444544c218a8e 0x149c02985249153 0x2e9e1d38ba69847 0x244a612c6470251) (w 0x157c2f945698ad2 0x7440fb455f8ac6 0x309e1c583b08ac7 0x14aa614c0dd0545)) (q (w 0x4244a64c2b870e 0xb0c1c38990929b 0xe1c29249918a5a 0x142c01c8508985b) (w 0x11ee1c3847a985f 0x30e01b80c306c9 0x120625d8b570901 0x2d4a5abc45517d9))) (q (q (w 0x6cc0fc4bed88aa 0x30ce03281f89863 0x2a825d6c0531759 0x1e4c3034c358d9e) (w 0x181e25d8109063a 0x12ec24085151285 0x1206084831d0c0e 0x13c2303c1ad0545)) (q (w 0x241a4a1c4230976 0x30de18e81090f26 0x24ee1c5893b13b1 0x71a61cc04d0755) (w 0x1a441b84c3b806a 0x124c27a4c3d8c4e 0x4444d94c3f89aa 0x180a4d9c4590532)))) (q (q (q (w 0x125c4c94c418632 0x22942af88a89327 0x229603283b88abf 0x3fe07f81070c4d) (w 0x1bb2083c5890cc5 0x1c1c4ec48a994fa 0x1774621c6ed14fb 0x22a645485dc988b)) (q (w 0x126a623c38d0c3d 0x312627c84f7088e 0x1992625c3e70b61 0x26a218cc31f0632) (w 0x249c1a949a981e2 0x31362a48524924f 0x100620284010b5d 0x7b2202c4db1511))) (q (q (w 0xd240c0804b048e 0x248c44e4c4f96c2 0x1cda628c7511136 0x314e3a0875916c2) (w 0x12ca627c4db189d 0xeb2259c6610d8a 0xf2c05c84150126 0x315626d8b6a8d8b)) (q (w 0x20aa5e7c301179d 0x20743fc8765080a 0x316602f81f898af 0x20aa62dc5a9113d) (w 0x2a263fc87651512 0x1d6262ec25f03ed 0x243c46a830d0bbe 0x7d45d781f698bf))))) (q (q (q (q (w 0x31860988178975f 0x318e30185150571 0x100c30a8b2306b5 0xcf417f8bc5172a) (w 0x10143fb4b238abe 0x1f743b087f50fd6 0x2b041818a44978b 0x111c007808c948b)) (q (w 0x15e42f0849b085a 0x13e40b484f70462 0x157c5c183070bee 0x210412282c29583) (w 0x218a632c55f06b6 0x319e3ff876b080a 0x31a62a68445078d 0x1fc2517c56f145d))) (q (q (w 0x31ae3fa87f711e6 0x203a636c25f13e5 0x7a42944c6f858a 0x7e00f802298e3) (w 0x8e2ef89190e81 0x3192639c21903f1 0x15ec2874a999532 0x31d6049805498cb)) (q (w 0x31de2a3858b1481 0x31e63a083070ff1 0x157c19b878d1249 0x96412a866298f7) (w 0x31fe63d82c298fb 0x32062b785530a21 0x2242641c30706b5 0x321644987eb0006)))) (q (q (q (w 0x20a2643c2c51021 0x157c3ef878d152e 0x322602581ec952f 0x322e17486071495) (w 0x243a303c2e90c0d 0x312a645c56f1916 0x100425184b307da 0x312e19b88448803)) (q (w 0x3082646c10b017d 0x184a610c4ff0b16 0xb143f54c8f866e 0x324e4028c91903a) (w 0x1f7a328c68f0ca1 0x1a3e3fb87dd1896 0x24fa64ac5c30a11 0x151c2844c978b32))) (q (q (w 0x326e08582b49933 0x1fdc3f68c210fe1 0x327e2bd81c6993b 0x3262650c25f0b61) (w 0x23b43f88c9989fe 0x157c1984ca38fda 0x84e2af82128663 0x2552477c55f11dd)) (q (w 0x157c4b949558abe 0x251e2af894692e7 0xbca178c55f05e1 0x157c46d42f38abe) (w 0x24962af892491b7 0x252251fc55f147d 0x157c52649498abe 0x3e2af800e949b))))))))) (q (q (q (q (q (q (q (q (w 0x2102201c55f0805 0x157c42648418abe 0x562af8014909b 0x1f8a00cc55f0031) (w 0x157c56c47e38abe 0x9f62af827c95b3 0x2afa51cc55f1471 0x157c41c4abf8abe)) (q (w 0x2f8e2af8be29073 0x9d25eec55f17b9 0x157c47c42758abe 0x2f662af8bd891f3) (w 0x2fe2564c55f1591 0x157c4a04bf98abe 0x30562af8c149283 0x1fda2afc55f12cd))) (q (q (w 0x259e3b087df14be 0x132252fc00f0df5 0xc8e0cf89130646 0x281a264cc851039) (w 0x643574c858b1e 0x10b45ec800f194b 0x10b425f4ca78872 0x5436d4ca98872)) (q (w 0x183a655c00f0032 0x5452f4cad8b86 0x15cc2854a5f8032 0x15cc2884caf8376) (w 0x1a92658c5550376 0x16a2659c00f0032 0xd2c2c94cb587d6 0x84a65bc9490b27)))) (q (q (q (w 0x31ec3094cb98696 0x32ee03e803a98f7 0x329265ec54b1079 0x1992652c00f002a) (w 0x1442175c2eb05da 0x23c2176c5550ade 0x32dc478466592aa 0x32fe0de8cbc996f)) (q (w 0x84a660c0990161 0x84a661c26d04f2 0x5940418cc58262 0x1d7a663c95502d2) (w 0x33263ec87c1080a 0x332e1a2833f0425 0xeb2666cc6f0fe9 0x13a441148139026))) (q (q (w 0x27c02a4ccf89c2 0x89c2fd4cd183b6 0x33562bc882299a7 0xf2a66bc9490bed) (w 0x10741dc4cd987e6 0x10d42208ca499b7 0x32ce00a8cb299bb 0x84a196c32d0425)) (q (w 0x23e266fc955141e 0x30437d48f98ade 0x338e162880499c3 0xcb2672c2e70425) (w 0x23b4602432d8666 0xdbc60b4c058fe2 0x44408b86ea86df 0x339e2c48602982f))))) (q (q (q (q (w 0x2f2a41ec1bd1079 0x297a674cbd1133e 0x13e2675c4cf09b2 0x18841094ced8866) (w 0xd145ad46219996 0x2d6e47d8527133e 0x23542aa856f1929 0x33be13e835a992b)) (q (w 0x33c608b81111091 0x1d52679c99f0a4d 0x16840bf4cf581be 0x33e60dd898499ef) (w 0x33ee2e982c70fe5 0x1d1a67ec58f0a4d 0x252a67fc4350882 0x1b724a5c2130d7e))) (q (q (w 0x1b8c35e4d019686 0x18b63168b509a07 0x2b762f084d915b9 0x29b2682c4d90e8d) (w 0x29b6186891915ba 0x13e256ec4d919d9 0x16542de4d0787e6 0x342e27087469a13)) (q (w 0x29da686c1990e61 0xe245a44a7780ce 0x15542854d0f851e 0x15ec1094d118ade) (w 0x8fe11f81809a27 0x209c68ac1930ea9 0x3466180830d1a2f 0x346e28687150a15)))) (q (q (q (w 0x14aa68ec5830a4d 0x16240eb4d1f8486 0x1b022c4c60300b6 0xdc38a4c25984a) (w 0x29da38ac50d0a16 0x159c2b44a7784ee 0x7742d185248ad3 0x348e1298b3e9a43)) (q (w 0x349639f83070fbd 0x33d2693c3090559 0x6f42e980d312ee 0x1c545cd838492ef) (w 0x13fc41e8441061a 0x1cc427a87550a96 0x1b1c03081931132 0x19ec32289590252))) (q (q (w 0x6f408484b7056a 0xebc24d888f116a 0x1d52694c46308ee 0x22dc0c988f1061a) (w 0x4244bb8d2911ca 0x27c24bbc5d3116a 0xc6c45b87790bbe 0x25dc695c317063a)) (q (w 0x25de2e9888f116a 0x81c0b4826b1181 0xdec424845303b6 0xa544c2850d0426) (w 0xc3415685cb0526 0x1ed40f780d319ea 0x22620edc557037a 0x233c2c183871482)))))) (q (q (q (q (q (w 0x256438785a916a2 0x19e433d867d0dc6 0x12cc1f683e7056a 0x23c445788b7098a) (w 0x4240a5830d121e 0x128c2ab85d3116a 0x174c4bb885f1a2a 0x4245ac847c88a7)) (q (w 0xdac41e88988947 0x1ad43878467119e 0x22dc15a86750cfa 0xc3448788f1115e) (w 0x114c68a883d8212 0x155c45a81db0946 0x34ac2e9897710be 0x114e2e988b5111e))) (q (q (w 0x114a251c59d0c2d 0x209c40685d70336 0x174c67d802b0596 0x24fc1268be288a7) (w 0x1d824bbc5df108a 0x64c39f4cfb8316 0x29365738a4c9a57 0x114e2e984530fe5)) (q (w 0x24fa573c2c50f19 0xdd42884d2d8b2e 0x135c3a34d2f8ae2 0x13fc6884d31899a) (w 0x342e2748d0a9a67 0x1cc25accb590d8d 0x4bc4244d35832e 0x114e2ed84529a6f)))) (q (q (q (w 0x34e620e82530b5d 0x2d261c58b431691 0x24ea69dc78302d1 0x6343be4d3d8976) (w 0x35061a282c29a7f 0x13f26a1c9bd0ef1 0x136c27b4d45887e 0x15c1c383ca9a8f)) (q (w 0x352e09981629a93 0x1d1a6a6c99f11f5 0xec26a7c5f90af2 0xea42964d51883a) (w 0x16641a589969aa7 0x23542e18d109aab 0x9a613488409aaf 0x172c14b8cfd0425))) (q (q (w 0x25026accccb0586 0x32542f08433087e 0x1eb646a8d570f5a 0x12dc2638c4b116d) (w 0x1b1603986c49aaf 0x1d6e3ad895515b1 0x1a6a56cc67d16b9 0x34443d8426384c6)) (q (w 0xe344c6469b834a 0xe1c4c64d5b839e 0x263629385250392 0x184c6aecb950661) (w 0x184420b88449abf 0x21341ad4d618bbe 0x4240e8862e9ac7 0x359e612847c9acb))))) (q (q (q (q (w 0x4a2612cc250d8d 0xd7c1b74ab39566 0x27fc67584f686bf 0x35a64ec881e86df) (w 0x84a6b5c58d0a55 0x1cc3d44d6d941a 0xc1418080389adf 0x84a01cc5090a16)) (q (w 0x28fc4784d71813e 0x2e5419889970b32 0x1fca5cac7b5132f 0x8f42954d738bb6) (w 0x142464f850c9aeb 0x35de5ca88b6993f 0x35e61bd81c50a19 0x1f5a6bdc04f0a51))) (q (q (w 0x28fc1ad4d7d8596 0x250421785c09aff 0x14242f0827d06ea 0x140413e4d818a16) (w 0x361652387c89b07 0x285c28085c31b01 0x16642934d818ade 0x1fc429f87be9b0f)) (q (w 0x34ce0de8d329b13 0x362e3e8853f112d 0xdee1bd81bf1979 0x22ba6c6c70f13b1) (w 0x14bc3da85351b02 0x36461808d729b1f 0x265269ecd3d111d 0x14a24cac1310bc6)))) (q (q (q (w 0x12ec4724cf399e6 0x66420187309b27 0x20343da89bd0ef2 0x14aa6caccf5058a) (w 0x1d1c1228243072e 0x26ac5c185791082 0x21026cbc5490f6a 0x6443988d9984de)) (q (w 0x347a6cdc7550f6a 0x365c6cd4d1f848a 0x23bc6a14d9786b6 0x152427f8b971b2e) (w 0xb14406885f0f6a 0x35dc2ed87f31132 0x133c4754d779132 0x35da475c18102f2))) (q (q (w 0x7946b64d779b22 0x10c45164d6d8586 0x4cc09780850e8e 0x364a6cbc16502d2) (w 0xb2c6b94d9b8212 0x2b0467a4d9d8fae 0x36026cfc46301a6 0x1b4c15b4d818aa6)) (q (w 0x360445785850da7 0x363c3da810903a2 0x368e162880c9b43 0x20326d0cd731b42) (w 0x1de26b2c2c51aca 0x367c44784bd1646 0x12dc3da847719ea 0x367e0c287789647))))))) (q (q (q (q (q (q (w 0x1b4c2c18615067a 0x359425b89230eaa 0x20340e881091b1e 0x35cc6d088b7058a) (w 0x359642f8d771b3a 0x3592517c445145d 0x23bc6774d659b22 0x3c00a86a89aef)) (q (w 0x9a41ad4d8f8032 0x364616287c084d3 0x35926cecd8110c5 0x174c6b94d658ba6) (w 0x365418b8d929b43 0x1ebc3a34d938212 0x26ac6c9888f1446 0xebc24d8d6719ea))) (q (q (w 0x194180847708c6 0x13dc4474a238212 0x126c51184b70976 0x368423b8463075e) (w 0x35f46d08da31aca 0x231a511c5d31b42 0x2e5444c8c251646 0x35cc03281ef0212)) (q (w 0x35cc162880d1afa 0x174c5118d65116e 0x17842c688229447 0x87c4f58a170b72) (w 0x142c6178509044e 0x209440f856f09fe 0x14bc0f7853f0a72 0x2e561cb8d6a9647)))) (q (q (q (w 0x3096109855f1b0d 0x16da4a8c37512a1 0x84c411858f085e 0x1e3450b85010bc2) (w 0xeec6ba4a178ade 0x25242c785b70b72 0x2e5c2848375142e 0x14e440b881f09fe)) (q (w 0x15bc297878d0a86 0x157c2cd85268777 0x17842f188230426 0x174c4134a178f1a) (w 0x332c6b64a239446 0x35ae2bb82129acb 0x170c2f18ac50bf6 0x9cc4eb4d6d8bee))) (q (q (w 0x356408b83a89aeb 0x25540f28add0a56 0x2dc62c68b709afb 0x84a6c3c23d0b71) (w 0x9246c347bb8f76 0x364e0c9874e9b0f 0x17e26cac19b0fd5 0xd0c65c4da18bc2)) (q (w 0x178c56282128687 0x163c6be4cb98b86 0x6026bec955061e 0x151c5984da39996) (w 0x2f762cc8bdc9663 0xbaa4fdc1c913f5 0x344a175c1cb0c4a 0x332c3dd46258bc6))))) (q (q (q (q (w 0x17ca3ddc5f90af6 0x170c6174d138af2 0x27ec1614da58be6 0x17dc6aa895493f7) (w 0x17dc31285fa9b4f 0x7946a0462592aa 0x15ec66989849b53 0x36ae113850e99a7)) (q (w 0x107c147858713f9 0x10f404283fc851f 0x168a2c3c57906ea 0x15944fd49fd94c6) (w 0x172c3dd85f9068a 0x12ac0a449fb8b86 0x33c256846094c7 0xa5c4ab82e7019f))) (q (q (w 0x27c1278d52895b 0xcc31d4d53814a 0x36b62498bec8c77 0x2e52697c5531a5d) (w 0x13a44ea4b958a9a 0x31b629f8c6c93ab 0x2dc234dc1ab0d35 0x14c45194b718a9a)) (q (w 0x158e29c85629b5f 0x252a651c5ed1945 0x156c2b4494b92e6 0x354e1238d528ad3) (w 0x343a522c33d1489 0xeec5914d0f883e 0x285e2e18a168777 0x1d6a200c9f30801)))) (q (q (q (w 0x25543dd475b8a9e 0x211464b8be28f77 0x2c8e18b82b493e7 0x1d6264bc0651561) (w 0x64c3a44db18326 0x36d60c9873c9b67 0x14926dbc1930e81 0x1746004db98812)) (q (w 0x14ec44b405d8842 0x178c6b54dbb8a82 0x25546b5c5f70bf6 0x36fe1cc83ca9b7b) (w 0x33c25e4cbc90b6d 0x77c5ad4dc186f6 0x370e2e382c296b7 0x168a682c4cf1a09))) (q (q (w 0x33441e7852b081e 0x1561cf81e100aa 0x288c1e7c19b111d 0x1de453687549b8b) (w 0x118c23b818b0326 0x37146b98a2314db 0x84c2f184ac9b8f 0x36a45cb89491996)) (q (w 0x37262a4829109fe 0x28ae6658a2b0c41 0x15ec5cb83c50a1d 0x14d44fd8a2b0386) (w 0x1ed46e488990b0a 0x161c68284f5061a 0x2dbc67843c5888e 0x1d54398830d078a)))))) (q (q (q (q (q (w 0x97c1488193032e 0xb1c3eb818b0ef2 0x35cc511846308ee 0x22bc6e2880d116e) (w 0x36a431243c59b8e 0x24ec6b3889901f6 0x371c45782910f6a 0x1940c58779116e)) (q (w 0x64c3aa82c70fae 0x217c6b9880d1446 0x2640bf4587878a 0x178409988390f76) (w 0x13d421a84410e8e 0x1d543988587096e 0x62c0c981970ef2 0x118c23b83c50936))) (q (q (w 0x20346b98a230f6a 0x30dc45b43c59b8a 0x35ca2c3c3c51446 0x4243d0888f14da) (w 0x27ee1e28a23116e 0x7442c285350da5 0xabc1a782ce94db 0x30de1e28a2316df)) (q (w 0x160c5a88d030b59 0x7f401e852b0722 0x3a4516884904a6 0x1a4c1098293055a) (w 0x32fc36b8b97077a 0x22642a284ff06f6 0x155c0f783af0f6a 0x1e3c37441fd837a)))) (q (q (q (w 0x3a451643918212 0xe442d682531b2e 0xf9c1f681fd0b0a 0x111c3d484f50966) (w 0x1d543988451107a 0x114c2ab8193032e 0x22bc68c8c3703de 0x12dc26284c313f6)) (q (w 0x1e843bc888f0b0e 0x228c2f681090316 0xf1418e8d73108e 0x161a0fec8b71446) (w 0xe4645b888f0976 0x27ac2db858f1291 0x14240e28385087e 0x15bc2a384ff1662))) (q (q (w 0xfb64fd88ae87cf 0x119c1a981570801 0x1ad4371868302af 0x100633a86791192) (w 0x15041d8805d0769 0x1ad4373815680bb 0x1a8434c869f0d0e 0x43c23c835f00ba)) (q (w 0x17612f85410216 0x19240a782d50259 0xd7c1a98661017e 0x2324200868306da) (w 0x17415a8d5b0cf6 0x97c14785870986 0x211c45185ed0a82 0x26f41c884ed063a))))) (q (q (q (q (w 0x217c1e28a2307da 0x161a02ec8b703fa 0x17b402e87d71a52 0x288c1e2831d1ae6) (w 0x13b40fe885f116e 0x62c3bc405d8722 0x2445ee8948817f 0x64c511410b91e2)) (q (w 0x1742ef89190eaa 0x4cc0be405d9ae6 0x13a41a584a2825b 0x7441c5862c829f) (w 0x7f621a84f882af 0x13e211fc23f0699 0x33c40c0428f9a0a 0x1de46658d05014a))) (q (q (w 0x15e43a382cf1272 0x2a6c2fd88b7038a 0xd3c18689ab11e2 0x189451187f30416) (w 0x1740698cf501ca 0x1d1a16ac7b51b8a 0x233c44c434d886a 0xdb62248d6e86bf)) (q (w 0x95e12d82570ccd 0x35ca12dc59b0751 0x76e02e82d503b6 0x13d439883f50699) (w 0x4cc0ed849b032e 0x1de425b816502d2 0x22dc18e89bd11ca 0x2034186810911e2)))) (q (q (q (w 0x118c23b82c719ea 0x288c16a805d01a6 0x221a02ecd731b8a 0x1f520edc7cf0a72) (w 0x223216ac5310a72 0x6821c8c7cf0a7e 0x36120d0cabd124a 0x227a1e2ca47165a)) (q (w 0x13da1f6c7d30a7e 0x174c02e4401899e 0x13fc5e68b3080bb 0x169434d88f888a3) (w 0x252452e821288a7 0x128e00c876888cf 0x5400c800f06d1 0x15162e185f68967))) (q (q (w 0x17543f885310fd9 0x217429888588b0f 0x16de03288528b5b 0x11d2324cd550cc9) (w 0x126464f8661806a 0x13fc2a48377126a 0x15bc228890e8ccf 0xd3c16846758a8e)) (q (w 0x1a4e07589ba8d07 0x259a19bc3371ac1 0x12f625b84bb097a 0x320a35ac58f0b7d) (w 0x178c52b46d7850e 0xcd418385f706b6 0x6640ca87790eaa 0xd434446e9831a)))))))) (q (q (q (q (q (q (q (w 0x15241bb8935193e 0x19844cd468989fe 0x1ba441346618706 0x13da374c80d0d06) (w 0x223c3bc89ff1a0a 0x1e866cc835a8f1f 0x79441ecad5140d 0x1c1c3d08a3f06b2)) (q (w 0x173a472c3350c7e 0x44415d8bb5181a 0x12dc04c818102fe 0x239418382f5147e) (w 0x22dc3bc83350f42 0xaee3da8827132e 0x13f40c484470e61 0x1e3e44784990f1e))) (q (q (w 0x3ec6a988eb1b51 0x1e840948307147e 0x223c3da84770576 0x1de419a885f00ca) (w 0x10243a342bb904e 0x90c2f0828f0a5a 0xd6c2fb857903ca 0x1d541838b830c4a)) (q (w 0xcd415d87310322 0x209c44787b50ef2 0x13fc02e88710f1e 0x189419987a08577) (w 0x6143988755060e 0x20343da82bb0312 0x1a0c3eb86e9104e 0xcce2ea87dc8577)))) (q (q (q (w 0x1ba62ef87fd11c1 0x1f923fec5d50fbd 0x175465187e706ee 0x28fc0f28c8491cb) (w 0xd6c4ca884c91f3 0xcd4393874b060e 0xc1c3d049678f36 0x26ee3978753132b)) (q (w 0xc1c6de827106b5 0x1e8414388f893f7 0xcd44dd89fb0e22 0x1cec36b86fc91f3) (w 0x5c00680130f62 0x264236bc33511f2 0x90c0f285c70976 0xd6c42085f70e6a))) (q (q (w 0x1cd64cb85450f42 0x1cd418385d50e7d 0x1a2403287968e6b 0xb0c18380fb0252) (w 0x1cd40d481a70e76 0x1be43768647118a 0x259c36b853f0bba 0x1d82344c05d066a)) (q (w 0x63416886890baa 0x2652344c1950332 0x1d7c38c873d066a 0x66c34487810f86) (w 0xb340ca8199031a 0x17543f346898576 0x239239ac05d0daf 0x1fda47cc5dd0a7e))))) (q (q (q (q (w 0x150c47c49678baa 0x12f423e48f98bba 0x26560f282129323 0x2ca24ddc57b0bf5) (w 0x12644fc48f991f2 0x1f4078816893f3 0x288e04d818093f7 0x152449a4a5d89b2)) (q (w 0x102c05c4a9b89fe 0x143a55ec09b0302 0x370a56ac57906fa 0xd6c2fb884103ca) (w 0x2cb62ea87ea9083 0x370a344c2bb0d12 0x21062fb8841034e 0x2f364fc87970f41))) (q (q (w 0x354c1b7c49906dd 0x28fc6d485cb11d6 0x1d8419a8841060e 0x1e1423b80fb0206) (w 0x1f944fc871a9083 0x2104094806500be 0x1be43238b290baa 0x1a2402e851311f2)) (q (w 0xccc16882bb0e6a 0x2f9445b405f8576 0x1a260cd88268577 0x24043a34735911e) (w 0xc42475c5c50bc2 0xa5c47d890111b6 0x332c16185cb0b9a 0x23ac2fb85f3045e)))) (q (q (q (w 0x1ed40ef8499163a 0x23ec6d4899e8623 0x17dc2a285c70a4e 0x13fc5ad48eb83be) (w 0x9ac5814c37880a 0x64c3aa8955010a 0x1cc461b8d050882 0x14b261bc8eb032e)) (q (w 0x1eb2641cb0b0812 0x11dc6b687b71afa 0x321602e88710f6a 0x30da188cdc10621) (w 0x1dfa61bc4050f6a 0x45c27f877f83be 0x11dc6428311186e 0x152c02e8871104e))) (q (q (w 0xc46413818b0ef2 0x2032607cc0f19d1 0xc4602f87350622 0x17c18882c91019) (w 0x1ff42ea8d948623 0x13fc0df899a986f 0x45c08886fb190b 0x30de61b8310993f)) (q (w 0x23ea681cd4d0a4d 0x340a68cc36906ca 0x340e0ef81ab041e 0x1edc0c98d7d0e7d) (w 0x11ca3dbc7851ada 0x236c0bc83f702b6 0x233460488fb049e 0x332c6d485cb0b9a)))))) (q (q (q (q (q (w 0x56e0ef830f12aa 0x10143c288eb1a56 0x1f9c23b87b7193e 0x175467d805d0baa) (w 0xa1422586b48f6f 0x1ba45ee46b59b7a 0x1edc3fe48db8cca 0x1ede61b805f0622)) (q (w 0x1eda252c4c30949 0x17c164805f0a96 0x177c26d89f280bf 0xc4402f83328f6f) (w 0x45c035805480bf 0x116468c40558aa2 0xe7c2a88c85135a 0x1624558431197a2))) (q (q (w 0x1c1c1c682b91936 0x1bb45c8867d0c8e 0xabc0158bd30df2 0x1ad438d45898212) (w 0x1e140c981970e7e 0x1fc40cd87eb0a9e 0x17543ef831d0b12 0x1d8235ac1ef0a26)) (q (w 0x66c0c587eb0f6e 0x17543ef87f70f0a 0xf4235ac6b511d7 0x1c6c24c8377088e) (w 0x66c02b81970fd6 0x15445f0863f1562 0x1f9c3ef87e5063a 0x17435a88eb0baa)))) (q (q (q (w 0x2409146b580be 0x33ac04781810016 0x2643d480b10882 0x1e841838305147e) (w 0x1faa091c2810f0a 0x2f8418b81231322 0x15c03087610e36 0x191c4628ab117d2)) (q (w 0xabc23b86f90dda 0x175435a834f0212 0x28fc567412380be 0x30142c6858f1282) (w 0x13fc688837d0506 0x17b45e98ca30fe2 0x1faa3d4c7850a26 0x265c3fb48eb832a))) (q (q (w 0x1e143d4812311f7 0x1ad402e85d50fce 0x11645c280f68247 0x12644d684750b8a) (w 0x3ac37d494186ee 0x18042c1898c9323 0x12f423e89590e1a 0x13fc1bd89410fd6)) (q (w 0x1f9c35a834f0212 0x17543f2855100ba 0x1e1447d812300be 0xabc16686b50baa) (w 0x3ac4d1412380be 0x337c07588488d6b 0x321429581dd03c2 0x160c1c384ff19f2))))) (q (q (q (q (w 0x1de43da860308fe 0x2564387854b0eaa 0x64c18e867b0cfa 0x4240918b5d0316) (w 0x1c36091882700be 0x21c247dc43510d9 0x1c3602e81230e1a 0x22da4c6c1090d6d)) (q (w 0x268e3da87790f6e 0x224a4f9c8270316 0x1d3c3d187710c92 0x27cc0c581930336) (w 0x1d92324c1230e1a 0x1e344bf818d1b4e 0x192440e882b0bbe 0x1926091870d13e6))) (q (q (w 0x2ea386c4bb1319 0x1784118857f069a 0x1e842fd85f711de 0x152c103434d8f6a) (w 0xbd4151855f035a 0x1de2151c2e9060a 0x1e841a6831711ce 0x4ac646434d8f6a)) (q (w 0x23bc04c81d702fe 0x26343bc82b7096e 0x19ac33781851192 0x28fc1518755046a) (w 0xa041a68307060a 0xac28987b50e62 0x4a402b81ef055e 0x16402d80610212)))) (q (q (q (w 0x5fa095c1090252 0x13fc4a980190276 0x212423e859b096e 0x7fc033806d04a2) (w 0x28fc1518099040a 0x7fe3da82810f42 0xc1c102c1910ea9 0x1de40ff873104d2)) (q (w 0xadc5f483170392 0x19b446488c517be 0x42409586410c7e 0x1e3c42f412b8f6a) (w 0x17427688710256 0x29dc47782688257 0x27ec35a884903ff 0x1d543988779060e))) (q (q (w 0x1ed40ca8199031a 0x4ac447805d10e2 0xa8e0ca888e8257 0x1ed40958997116d) (w 0x1fcc02f81230c92 0xabc16641238246 0x1cf202fc05f0246 0x334c6d24123832a)) (q (w 0xd3600a83a88257 0x56a2bfcc0f0e81 0x1ed42a58c8519e2 0x2d6a320c80d0ef2) (w 0x13fc5e8877f00a2 0x14f42d446498a96 0x15fc2ea86408cd7 0x104c1a646418bee))))))) (q (q (q (q (q (q (w 0x157c1be85290a4e 0x17142f185e108e6 0x19041a6c54b09fe 0x17f427f854b19a6) (w 0x19243b54641875e 0x2c82336cb390ffe 0x16fc08b846f077a 0x163c6ac85c917fa)) (q (w 0x36f41878ac504da 0x77c2a78d6d0eb6 0xc441a685f6877b 0x334c3a0873b0afe) (w 0x2f42188c54b09fe 0x374320447b88f6 0x15fe23b805f01a6 0x19062e289ad0699))) (q (q (w 0x1dac5e8848702b5 0x19b42a587ff0f2e 0x17f406e83110afe 0x13fc66986410bee) (w 0x34c59c84770a96 0x115c597415b80be 0x90c50d8015040e 0x2f2c674877f0826)) (q (w 0x15fe2a584ff17a2 0x56c2bf89390ff1 0x344c17d855f1672 0xc4432085f70be6) (w 0x11dc27f854b19a6 0x17c06e85fd01a6 0xbee2ea875482b7 0x17c06e815b08a6)))) (q (q (q (w 0xc462ea888e82b7 0x37417d415b82b6 0x30242da88cc8aff 0x5400c83628b6b) (w 0x19b61c1837d07c2 0x21c20adc15b05a1 0x1740ad866f8baa 0x1d6e2ea868882b7)) (q (w 0x15438b415b82b6 0x1562a88d030932 0x190212dc25b0a51 0x1c5e5c185f70af6) (w 0x126a473c307121d 0x1ebc2088417189a 0x5a425583fb10da 0x2e0c560854502ca))) (q (q (w 0x1e824a9c74b060e 0x5a460588c1065a 0x17dc2e28473060e 0x1d54460c3071706) (w 0x175440687b510e2 0x17c06e80d300ba 0x1a2c1b8415b82b6 0x1f409786aa93e7)) (q (w 0x271a560c16502d2 0x19224e3c83f093a 0x11ec23b84b70bfa 0x1f945e986ed118a) (w 0x1d842fe80d300aa 0x1743f387df1272 0x1f7402f82d10fe2 0x19d202ac15b0fe6))))) (q (q (q (q (w 0xb4223dc0550f5a 0x11dc23d8055077a 0x1e143f3805f01a6 0x24e43b087dd00ba) (w 0x1f7c6ca815b0fbe 0x115c52f405582b6 0xdac21a844108e6 0x10740c888a50e36)) (q (w 0x1743f384b709f2 0xef4420847c877b 0x1743f386670fca 0x231434f88eb0f7e) (w 0x23e46c486ed0dee 0x34c289805d0592 0x1543f987dd00be 0x6343b043bd82b6))) (q (q (w 0xef4460873e88f7 0x1e143f3805f01a6 0x1540ad87dd00ba 0xef41648674877b) (w 0x1560ad87dd00aa 0x56e2f08457129d 0x1d1c2cd8c2b16a1 0x9ac04c80b7010a)) (q (w 0x13fc2a58cf919be 0x12dc0ad8cff0f6a 0x19ec4ac89cb0ef2 0x1d545ae867d0e1e) (w 0x65c398805d10e2 0x331c0ee888f0212 0x272c3bc81970e62 0x4245ae867d0e1e)))) (q (q (q (w 0x256423e87b50eaa 0x2f940848b5d0cf6 0x209c5ae867b12b2 0xbaa1dec1090baa) (w 0xa8409381f1039e 0x97c33c8acd0cb6 0x209c45787d716ba 0x34c1de85d51146)) (q (w 0x374157802b0212 0x2f92150c0d701c2 0x114c33a42eb8212 0x37415085d50eaa) (w 0xef65f086ec8543 0x1faa229c31d17a6 0x114c3f2819b1672 0x1fc402e87e701a6))) (q (q (w 0x1fac32088d488a7 0x33e433d895905d6 0x11dc2a782b509fe 0xc7402e87e70212) (w 0x19041de88f88c83 0x1fcc3ef831d08a6 0x34c289805d0542 0x1c5a150c05500be)) (q (w 0x18ac15d4453860e 0xaee25d81090bfa 0xf442489fb1a19 0x1de435a862f03ae) (w 0x42415d83270652 0x223c25d82af0056 0x144c23b81ef08a6 0xb3402e8871060e)))))) (q (q (q (q (q (w 0xabc06985d50eaa 0x38406e80550542 0x2f8206bc05f01ae 0x1ea43768269062e) (w 0x171423784990fca 0x1743f387850bee 0x2f4c59c87e481c3 0x15941a685f283af)) (q (w 0x17fc27c841d0cd6 0x1743f38477096e 0xdbc18283bd0fca 0x2fa43b0898d01c2) (w 0x1bb437a88c50dc6 0x1743f380d303ae 0x1e5437d40e18fe2 0x1e1c1bd81c908b2))) (q (q (w 0x1f94297862f09fe 0x1bb20ebcbd30bba 0x1fac25e81d70e1a 0x42406987f101c2) (w 0x38602e87e7069e 0x1d8456e88d714bd 0xa0c48f88c517d2 0x1ea447241d78a9e)) (q (w 0x1faa134c7e70a26 0x9a4376870d03ae 0xb3402e80e10b4a 0xabc15080d70fe6) (w 0x229202ac05f00aa 0xce43d040d78a82 0x1d3c202873681c3 0x17544d141d78eb2)))) (q (q (q (w 0x1540c5831104d3 0x1e3446d882a8543 0x15415087f90e86 0x265a150c05f01ba) (w 0x204215dc7590e76 0xaec59e87bd1182 0x75e0eb874086df 0x154069836f0541)) (q (w 0x22da150c05f01ba 0x62c134436f8baa 0x184418b88de84d3 0x1be42cc87650cfa) (w 0x1e345e986650f6e 0xdbc13485df104e 0x37402a82fb0622 0x114c166426980be))) (q (q (w 0xaee15d8b3d1126 0xaec13485d5115d 0x34c23b82a1055e 0x9a602f80dd00aa) (w 0x254c3b6818b1031 0x21d4433849b1a8e 0x17423b83af04d2 0x17c06e805501a6)) (q (w 0xa862ea885e84d3 0x34c13483111672 0x9a602e866f00be 0x23cc15dc05506dd) (w 0x2cf43ad426984d2 0x17c13482bb0afe 0x9a62cb866c80bf 0x209a15dc37308e5))))) (q (q (q (q (w 0x1edc47542fb817e 0x17c02a87f70f0a 0x1cfc59e89b486df 0x1e143db87eb06de) (w 0xdbe02f80550fee 0x1e144cb818b0fbd 0xdbc3b080550fee 0x6343f5405580be)) (q (w 0xdce01680b286df 0x11f210ec21d0ad9 0x15ac083437b8986 0x31f421085b10b5e) (w 0x107465041078d4e 0x114e2f984fd0aca 0x2ca25ec4570e41 0x1ebc336456b8126))) (q (q (w 0x43e0878a6e8aff 0x84a188c3110fd5 0x34c41b462b9b52 0x178c2bb8d768c5f) (w 0x18aa320c5f70bf6 0x17dc2bd85c70bc6 0x115c237462b8bf6 0x19961828da48c93)) (q (w 0x3582333c45708d9 0x151c22846759aba 0x50c17344518ade 0x1ef44638d9c8cf3) (w 0xb2c3ed410d821a 0x84a086c301021a 0x14042dc8b970b1e 0x15bc27f85471b06)))) (q (q (q (w 0xc043de810d113a 0x61c3a1410d8fee 0x61e3ef87651266 0x297c10984e10b25) (w 0xc0418282f50f0a 0x2c04481833d171e 0x164c00187f08b27 0x1c5e180890e8b27)) (q (w 0x217a2c9c5930fee 0x173a3adc73100c2 0x6ac1f0879588ae 0x3dc23947a98352) (w 0x64007801506ce 0x1eb62bc866d07c2 0x1ede2ef834b17c5 0x19b204fc09f02f1))) (q (q (w 0x20de46a8c950bc2 0x322a420c5c508d9 0x16f244ec47301a6 0x23062198ced082e) (w 0x231e2878c3b08e5 0xbd451f827d1a11 0x236e2668b7491af 0x23d246fc8f312cd)) (q (w 0x16942f68c5f0326 0x35aa472c90f0602 0x1fec10948f5947e 0x170c2f18cf91986) (w 0x28fa47cc5550ade 0x2de23fdc2830ff6 0x23e441b433b8676 0x1fc247cc69b11aa)))))))))) (q (q (q (q (q (w 0x74431649038baa 0x265c3f6881512a7 0x17543c287bf0d1e 0xf14266834f0bfa) (w 0x23843d68457135a 0x240a347c003167a 0x231a4d1c5e1122a 0xc1418085c30b8a)) (q (w 0x19b42bc85fb0be6 0x259a4d1c9a31142 0x167419d49b5922a 0x28fc2ea87848677) (w 0x29be47880030676 0x6040bf80c9028d 0x136447780a5159b 0x28fc3a981850eee))) (q (q (w 0xf74182830705ea 0x286431640a58f62 0x2a7250cc47703a2 0x2b3e2fb85c51712) (w 0x166c0f383a50a59 0x2864162880a9643 0x3b41ed8b21112e 0xf144818acf01ea)) (q (w 0x17142f189ad0426 0x17ec2fb85450af6 0x2963ea87b1014a 0x2d322d6cbdb0b59) (w 0x1fe462b8c7b0206 0x1ba637485df0bfa 0x3da50cc4991635 0x6143aa4acf8182)))) (q (q (q (w 0x238426b8cd4965f 0x19b43d6884e969b 0x2d6e1f08366909f 0x26a42e28d13002a) (w 0x19b4427846d0d26 0x217429a8858909f 0x14cc3e84b899b76 0x2e265c487d50f92)) (q (w 0x34b25c7c0d30251 0x2b942334bcb89ae 0x2f763cd858f17a3 0x6025efc53b02ad) (w 0x15d44364be3809a 0x286050841a980b 0x1df2320c3070c81 0x11dc2c98bc7021a))) (q (q (w 0x6543a8410d8b4a 0x1df60ca87408b27 0x1e340c38ccf196d 0x61e580829f0006) (w 0x2ca2580c1950e75 0x48a5e3c90f0602 0x48e2b787c31706 0x61c415810d190d)) (q (w 0x3542086c8df053e 0xdac2de87e5102a 0x3694463827d0aa6 0xc0418284510f0a) (w 0x17142e1890f0ade 0x25fa0c3c8d50bc6 0x17540c387df1266 0x43425d86010b06))))) (q (q (q (q (w 0x1bdc34f86ed0e0e 0x8b4013410d8bba 0x235c52f4187816e 0xe2228c3010f0a) (w 0x15bc46a890f0b86 0x43429783bb0073 0x94c05c410d8246 0x292c15584728247)) (q (w 0x4360cd810c8557 0xc4608687170621 0x364a1ddc2730425 0x20742ea87eb1266) (w 0x3492086c10d0622 0x17540ca8311979e 0x20560ca87588c03 0x287a46bc60111e1))) (q (q (w 0x24cc40a4c098846 0x205646b85d50fee 0x1cbc070c0e10c49 0x6540cc87770ea6) (w 0x17da397c7b1031a 0x21061bb87b19082 0x1d7c39e80e10e31 0x1e040c681950332)) (q (w 0x6643d0872c81c3 0x276430287a7062e 0x1cb625d870700aa 0x24cc162870d0ef9) (w 0x14fc2ee86ed0e5a 0x2054086872f01c2 0x1546b440e18c02 0x1bb4383897f1266)))) (q (q (q (w 0x209429f84bb0bba 0x43440a80e10f86 0x18060e886d281c3 0x32ca070c19b01c1) (w 0x119c2f08b3b1642 0x13fc3c085f71256 0x1d3c4998b2c8da7 0x3841808b2c8e5b)) (q (w 0x1cbc0c9881c8e5f 0x1cbe070872d01c2 0x38439788f11125 0x1bd43718dae8efb) (w 0x1bac59085dd110e 0x3b407a84671116 0x15942bd85790bc2 0x17ec2fb85451256))) (q (q (w 0x161430048158f46 0x205640a87ea8c03 0x19f40848b2306b5 0x94c64985dd0df2) (w 0x22341c885d5102a 0x20743be872f021a 0x384396819301c2 0x43632a84b481c3)) (q (w 0x227a1c8ca9f1155 0x3fc23f44b598da 0x19562ea87e481ff 0x143c28884ff0ab1) (w 0x7e41b58565035a 0x9840318a290b62 0x63875e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,262470492037476321796196261893),(1,140204712665269),(3,207993875794555023565875363844),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,10920940888539839766533),(17,9408978988365301334044),(19,62871669684270893469147278),(21,1491011),(28,1139543212446720168),(42,139103724535895),(46,16979255381),(47,1139537711398051893),(49,500950148459636104447681762642802568929297),(59,109962438246537),(60,1080969475564830864),(72,140204712566957),(79,7010550965365929853063),(80,71939277558301698171330695),(82,42041703702140241497621581940768243799),(84,68010157743384189075587206),(95,10604183617),(97,7342691439533838475398),(103,117661972979867),(107,12101573063096723341353),(112,9335061424722827747415),(115,8228216236355917185054),(127,15090976931200427900932),(131,4416048466056957611287766147088211074752135209),(133,9408979015303471472802),(134,2515281262251981731506388558430236),(135,1396163716931985415),(145,936828446616649777),(149,9335115478367609454760),(150,8191340761509711290518),(167,1148555357825917087),(171,3837386685926861103145),(173,9335052420825128099997),(184,8227964015537009361036),(195,62871669742819887648219278),(207,2576128490155799620174094440783916),(208,77078356138428422992339106),(209,130857387614409),(218,421971238626495623837783320726126714732548),(219,1315079681447600132),(227,810742502202318980),(235,76470314042282625911210012),(236,10847144912193109417990),(237,8486511172590022500448),(245,819750800968704134),(246,1035923583082487942),(254,123709957988497),(255,5131927531404786025099812022657159),(258,10469965841),(260,1751958533056086060),(265,102266259734690),(270,37480722203628425615786021),(283,210015244132399),(284,7084396500551491420308),(287,628940642424331268322051145870),(290,106115489980583),(299,15089945617330784911409),(301,4848070369274782622717380973084806),(305,314470925933311835586848497672),(307,277330607695589446404865884176),(308,9408915964911037358277),(314,869296994543542434),(318,1085473625552068770),(326,1080987069898621072),(327,1013424279059161208),(334,837769598330101906),(336,13422362677),(337,15033368605),(341,76473265913210268714246325),(345,4685981958661636341798),(349,959382183109795988),(362,1080956277666685031),(363,1878035133500973082),(367,981889732597473426),(369,100067639189659),(370,124258908332187),(373,1540300898059345975),(374,1139543210030604452),(375,9298059818841827450941),(376,869298644079460514),(377,869298643609600157),(381,12886196344),(392,1139514613868953628),(394,1135011022027219100),(396,14905541226988472623148),(401,144295676237479092629783422816950273032236),(406,869299743725289634),(408,1148524020670759074),(409,100067638714422),(411,1148557007093506231),(413,1148541613930717359),(417,1148522919883980959),(422,5132071145446956126741719799898260),(430,80273342496835),(431,14094348370055435001918),(432,11806488200064943972400),(433,887298196832829572),(434,896305396087570564),(435,950348591616016516),(436,124804368744580),(438,8892235963271715479697),(439,123157382332447),(440,1459212463857246212),(441,7674732823513889079429),(444,7969952820925856006277),(445,1540300897656692758),(450,954875284611965060),(456,210023767433310),(457,12027736550504854511622),(468,963883583378350214),(469,1035941177416278150),(470,1035945575865442438),(473,1148541614736162970),(477,8892168410377017901201),(478,207263780814903),(480,170982581846078),(482,1080973873006977129),(487,15033368641),(489,15053020595190753755202),(491,923326993851793540),(493,932334193106534532),(495,986377388634980484),(496,119860593524899),(499,626470506182443389038359912610),(502,1080956277666701417),(503,129661279064764051601522700),(512,123709756735647),(513,626455997559776813569933549713),(514,1148557008301383839),(515,14430150857),(532,34156139369260885760835601),(552,5132046388157475245091300258062388),(553,7464553207369858852018829046325289),(560,981902380739747986),(563,1139510223205400738),(573,98966650495028),(576,4685936918815998222391),(579,122608969900183),(593,65894058146376852752597022),(594,15495837029652341907482),(598,619038331847659695132846284983),(601,124809201172684),(602,13577884568688433569833),(604,119688342092277903713206338),(606,1126026915134218418),(607,1144034165945630846),(612,8264708866751091703860),(640,139104395690171),(674,16980402364),(687,1040433780048076967),(688,631419243840446821342454792354),(689,89464975227449398050234376),(692,309519165997544756919495245870),(693,7674561686727914750087),(694,37480722203628425615786028),(703,1013429777423048901),(704,1135039063399170220),(707,1080990366486700137),(708,21103948884452861031427615557324963860),(713,126454307012705),(719,1144046262788341966),(720,131957436235919),(721,1144046262788145326),(726,1080990367828877417),(730,76473450493252542238449830),(731,954873077802803209),(757,1144052860663316666),(768,38387564205356124442271766),(771,1387212600152334356),(780,1751936540138848260),(781,138549069316193),(782,1769950938648330244),(783,1787965337157812228),(784,549700692219197857197899096214),(785,14352044320389790793794),(786,139099899183261),(787,1842008532686258180),(788,7748447747163028619411),(789,76473081333164695245545622),(790,3837386685926659776550),(791,117112081784853),(792,3547445),(793,1860056469454905382),(794,111225640025578959729721392),(795,3514641),(796,14499618272979467206722),(797,108313439338637),(798,3350805),(800,9335137974920974426269),(802,3514649),(803,3547417),(804,120411020501140),(806,131401304367238),(807,3219749),(808,2662693),(809,3186983),(810,109963243364424),(812,3449129),(813,3481897),(815,3547433),(816,1044959372861153413),(817,1783483730447679532),(818,76473265998769315315613864),(819,120411020501188),(821,111225640025578960065265737),(822,119861063303365),(823,14227767349),(824,127558515990565),(825,2548009),(826,1148557007093506210),(827,3449143),(828,5071142200200959281524266887250066),(830,3547447),(831,14942340130748496445506),(832,1400689310483095607),(833,12080971841),(834,2695489),(835,3547457),(836,12885885025),(838,3252549),(839,42374274409553146115002786581322866775),(841,118761551274131),(842,3252551),(845,139099563647088),(846,3481929),(847,3514697),(849,80273342496875),(850,756685010740740136),(851,14610298737421724516418),(852,900800198816596040),(853,954843394345042004),(854,864771401797632064),(855,1134987379439861884),(856,1143994578694602878),(858,959370085394522259),(859,227055460081686),(861,3449175),(863,1148555905367113890),(865,1080944183911415920),(866,38552277361872608571644550916405977233),(867,1540287703248609302),(868,963850593599782998),(869,3514721),(870,819735405523927094),(871,3383655),(872,3449191),(873,5132021622404849475782982312984616),(875,116560313131092),(876,13909313428480787251208),(877,1035908187637710950),(879,3121521),(881,3481969),(882,1085491219751690447),(884,846828065227117785848773869622),(885,1008886589873487968),(888,3449209),(889,1085495068713394377),(893,810728206269186100),(894,657604719426961424),(896,3416445),(897,4169450589554852831249),(899,3383679),(900,68009752131199995640766599),(902,1860056471602651191),(906,8560307180278673342613),(907,139104395731125),(912,137454457340082),(913,1085491219550249096),(922,15033958520),(924,1720497661725778023),(930,549710667370013849059780083844),(931,119860593524856),(941,109960827437065),(947,8892393620597372362921),(948,711649014467035166),(959,574474002033391393988452622470),(961,138554573168781),(963,117112082866324),(965,9408924972659309617328),(967,117111478222944),(968,1040449724912951465),(969,210560637919254),(970,1126024166355148978),(972,188029844250711),(974,138003005079700),(976,9334921800491338055825),(978,572010484829003831),(980,1126017018657079459),(982,76473302829218064208658588),(983,15101264079),(984,1139529467276329148),(985,64987621932496274090868764),(987,1148557006019510431),(989,76473782286916550269329565),(994,70126220906302428560302276),(995,1085498367651094733),(1009,1148541615004549255),(1021,5132046388157991749415716915585186),(1022,105565196853312),(1033,9408965503956914069638),(1041,981897982156210240),(1046,569519521424225367597751271558),(1047,1148550411634270377),(1049,10957874945921974403120),(1050,972894630990479507),(1051,1139543211171758249),(1052,76473782322950296365711519),(1053,118211795820692),(1054,7748333607848509722282904150597726),(1055,99136086640987943144554504),(1056,1139529467276370108),(1057,999919528296767638),(1058,140204712902846),(1060,80273342496888),(1062,869296994543485073),(1063,9335034404777351561396),(1064,1787965339640979460),(1078,981901280825409620),(1086,981902380337037398),(1093,1008926177124515936),(1102,93096623248312365764608053),(1104,1080983771162443888),(1106,12101532530700077006889),(1108,572023680109625406),(1110,999917328870326343),(1117,1540287703718486089),(1118,1720444882952577055),(1119,64079746868077093224218708),(1120,1085497267669557424),(1121,9408812373322977894598),(1122,3383639),(1123,584376010710766555386994852008),(1124,3383607),(1125,1720444883153903647),(1126,1071984270166614182),(1127,1720444884228038718),(1128,7859263343236157448361),(1129,140203706269907),(1130,16980590833),(1131,1148557001321357376),(1132,8043492071200085131404),(1133,9408965510005369086171),(1134,138003206545556),(1135,1139543208956510329),(1136,17114833132),(1137,6936791010669057171596),(1138,139104395632766),(1139,139104395731101),(1140,7969952822025367494789),(1141,123157382332445),(1142,1067452076055724084),(1143,869299742987010207),(1144,17114833084),(1145,17114833137),(1146,1139543209829318818),(1147,76171550976138523995766814),(1148,1139543211171455088),(1149,68010121088617062100770900),(1150,8560329705974398574767),(1151,1040449725718405270),(1152,972894631594926281),(1153,131953475919984),(1154,8191327264457543114887),(1155,1720444882952658999),(1156,9334908288592877338778),(1157,7822288786995836600404),(1158,972894631259349140),(1159,16980517052),(1160,139104060145843),(1161,262470492037476332793191841836),(1162,139104999710901),(1163,118761685950612),(1164,139104999612573),(1165,1130522268155822230),(1166,139104395829436),(1167,9335137996365679403184),(1168,4401810305995681375456423547379846),(1169,140204712566941),(1170,1148522920622260386),(1171,4464580475937247166512),(1172,1139534415481462938),(1173,1139527816331042964),(1174,1044959372391325892),(1175,127558517137613),(1176,118761551708365),(1177,139102516584605),(1178,1044959372659728548),(1179,1017933926738911410),(1180,69824827367455),(1181,4685981958111276752969),(1182,3449161),(1183,140204713033950),(1184,76472860084835699100385412),(1185,106390158108042179981795401),(1186,262470492258846274375257702404),(1187,9298240004618700030148),(1188,1139514621721690274),(1189,77075699505508196780597405),(1190,227054990057510),(1191,9224371956382669463709),(1192,1139538264241840329),(1193,3837386685926659776553),(1194,1139514621251829917),(1195,1126024165750956215),(1196,3514711),(1197,2810167),(1198,1139534965237235890),(1199,1148542163887808659),(1200,572010482681298975),(1201,1085498367650955437),(1202,139650862661729),(1203,139650057355385),(1204,99136086609449551411879944),(1205,12101573072442572193833),(1206,846779544954445964),(1207,8560239617486827618436),(1208,12101532526851584983081),(1209,851279847053607069),(1210,7084401004151520624668),(1211,140204712902818),(1212,1148538315596882077),(1213,1130533811484336284),(1214,71333560125763489279221905),(1215,12886179937),(1216,15100272721),(1217,92368641007625),(1218,1139538264241578148),(1219,1396185707164516383),(1220,8191210140077953040531),(1221,138551351017569),(1222,227055460081719),(1223,2433305),(1224,64381941429492603098791988),(1225,1013428127618637983),(1226,8523233532201361793186),(1227,1148557008704118946),(1228,1013431976379195542),(1229,1044959372659425413),(1230,1035937876733272169),(1231,1144046262788087982),(1232,9408965508355497320607),(1233,626470203286820119887093899376),(1234,7674638263315883761806),(1235,8892267487367984693388),(1236,118761551274117),(1237,139102919237789),(1238,123709354033353),(1239,999903581552361495),(1240,1126024165952250003),(1241,959367336615452819),(1242,9372085537602083471481),(1243,98966516277300),(1244,1711498158918041660),(1245,16980082861),(1246,69824827285535),(1247,986391683158745236),(1248,999886538451083406),(1249,113260906021007),(1250,127558517104804),(1251,446487688125116319798333560211202315460616),(1252,13614165527149926465544),(1253,1720444882482896927),(1254,10920940906132697063462),(1255,10920981438529343397926),(1256,12618144960200697258015),(1257,99136086640974748803276808),(1258,1148531716178305178),(1259,7674638264415529607304),(1260,1720444884228038750),(1261,1724939137402593318),(1262,117658348609669),(1263,846771848238760081),(1264,132506252460237),(1265,8302007728900404797638),(1266,1013430327178879174),(1267,972895730301067411),(1268,67103352950441142610067576),(1269,139101979844796),(1270,109960826789897),(1271,869298644079460476),(1272,1148555359033999519),(1273,1747442840008957956),(1274,846771848775704724),(1275,1071984270166646959),(1276,123709353959569),(1277,959370085260206213),(1278,628946084324707153309777379487),(1279,123709555318985),(1280,139104999669869),(1281,9335115466820724105365),(1282,123709756735703),(1283,71937838568131166416920721),(1284,544992735355519031),(1285,207264250781718),(1286,75564874335441879278280861),(1287,846779544954445972),(1288,123158187737117),(1289,138552693194873),(1290,16913170553),(1291,5132071145749814730407088525484096),(1292,1013431976244928713),(1293,1044962122310688903),(1294,140203706310846),(1295,12101951378660031799304),(1296,12101573076290862874641),(1297,8191286718314182787217),(1298,132506654916774),(1299,1017921279804940452),(1301,549700692145365843257385468049),(1302,515043811359123902082040602744),(1303,1139543211977023664),(1304,70126220906302428157116551),(1305,111225861386506744800010288),(1306,1080943079768596521),(1307,1017928977191755954),(1308,9408924972108614082722),(1309,792725353370058887),(1310,8855337954475728314409),(1311,1139516821281816738),(1312,130857454854342),(1313,8855301925678172479529),(1314,77077913330981368912666781),(1315,1080973869852729385),(1316,138004548583588),(1317,139104060211364),(1318,9408924967159402348703),(1319,1720444882482872351),(1320,1139531116677685405),(1321,7932901679850289528979),(1322,968373436358566035),(1323,869296994543140880),(1324,1540287703248609299),(1325,846776247694557221),(1326,8301967182756440096913),(1327,981897982156111924),(1328,1148557007630377119),(1329,1004404982089474194),(1330,14093884489946423025695),(1331,972894631594729629),(1332,9408812373322977894601),(1333,1004420928095117432),(1334,4685981958108659130390),(1335,9408979012006547300473),(1336,999917328869679127),(1337,7674750854955835465861),(1338,6494033123002691993736),(1339,6383334645262242160775),(1340,5679758057313514048020738541158404),(1341,170432825581599),(1342,1860056472676524126),(1343,118761551708181),(1344,106115489988671),(1345,968361341193584760),(1346,1396185707433091110),(1347,1040453574143418569),(1348,76472749309754424324177950),(1349,1139542110049312935),(1350,869298644079050780),(1351,18858582120),(1352,9298163434072474353694),(1353,9408924972660920287408),(1354,544992733207773206),(1355,475422778704764485921533329460),(1356,76471679389625042762743958),(1357,127007888842916),(1358,1139516820744863892),(1360,13208364209916567281737),(1361,9408924972110828986569),(1362,118211795779732),(1363,12101532530700077023273),(1364,108312969494662),(1365,12101532540045925842961),(1366,8523251546600273993878),(1367,76170185763930494244798588),(1368,1261055728110698504),(1369,31433842382078812067364872),(1370,22079807592),(1371,8523251546600273789063),(1372,968391031027835037),(1373,7932955736241568268447),(1374,62568921720526025079791752),(1375,65894390187793823386845316),(1376,524943402037294886083166781524),(1377,76472417268391341102235805),(1378,8892375605650314944687),(1379,999917329072046230),(1380,9335115446478148223133),(1381,65289927277984856847450232),(1382,67103426624814251014062222),(1383,810733704968315012),(1384,89464348038150891455676424),(1385,1085473625820594321),(1386,1139534964834541732),(1387,999917878961037335),(1388,1950128462002315286),(1389,1400689309610598431),(1390,132506252337311),(1391,9372080983420290474079),(1392,1148557008368713906),(1393,12101951378659562012680),(1394,139104395632813),(1395,100617461981248),(1396,8523368657784918950023),(1397,959366236432547868),(1398,188022797295635),(1399,8892267488467496321164),(1400,1017926228882333860),(1401,7859209291242790887558),(1402,968391031363379333),(1403,70126220951332925597876358),(1404,8560262142083443769477),(1405,7969952822025031950483),(1406,9408965509455546138830),(1407,923341288241266833),(1408,10940022881),(1409,7674638264415529607308),(1410,8892267488468435869836),(1411,6493970066010503446663),(1412,11474343210751126437896),(1413,1144046262788169902),(1414,7859159751647963676829),(1415,170428664832031),(1416,1139529467276435661),(1417,936845489248256133),(1418,1076488417469587590),(1419,981886983952621719),(1420,12987016787982040137801),(1421,1013431976446255305),(1422,1013428677307343007),(1423,1035950524204638342),(1424,1040455772629491847),(1425,170437120548886),(1426,64383048432322900221247622),(1427,120410819035284),(1428,98967321780264),(1429,1085495068713197741),(1430,123157382897760),(1431,10469965855),(1432,132506990731428),(1433,129757943226564),(1434,6752265023136403062824),(1435,972895731307823254),(1436,123709353959572),(1437,7859128219301800099880),(1438,140204712665245),(1439,38387564200843729929895953),(1440,123709488275604),(1441,227054990180374),(1442,1148539963522293935),(1443,1035925232349929606),(1444,31435871731116695655464968),(1445,1396163716931960851),(1446,77078356066366433256800320),(1447,7969961830873688367239),(1448,188022327394359),(1449,118761551708293),(1450,227059285286982),(1451,123709488275652),(1452,3800421132488084480022),(1453,65894242622850078675615876),(1454,1396185707835744278),(1455,1135039063399170237),(1456,9408663734191356371094),(1457,972894630990553221),(1458,65289853509024612403519621),(1459,923324245609709713),(1460,111225344864159681416273961),(1461,132506252460177),(1462,869294244422172820),(1463,11274821687),(1464,1085494518957596873),(1465,8301967182757513912470),(1466,1148555360108077278),(1467,13909313446075121041416),(1468,1148548761964372158),(1469,1148550411231813822),(1470,1720444884026400823),(1471,1148557008301646014),(1472,1144046262788145329),(1473,139104060186781),(1474,139104999710877),(1475,66525352976425),(1476,1080990367829262441),(1477,1148548761964232863),(1478,1148548760756273311),(1479,153941627289608),(1480,207263780880439),(1481,170434436251703),(1482,1085494517682479270),(1483,1139538264241643693),(1484,139104999809212),(1485,887312491222302853),(1486,1013431976446255249),(1487,972895731106570390),(1488,16980222140),(1489,14093884491596093202487),(1490,999917878962176135),(1491,8523395679382683246727),(1492,1139543212446990500),(1493,70126036420845093461983364),(1494,972895731106242695),(1495,732948758678933967724783665156),(1496,118211795853513),(1497,8191322758109539254407),(1498,1139548704904274066),(1499,72846340893922941463986312),(1500,27649843304),(1501,9335178488075764588690),(1502,1130525566757953671),(1503,8892253978219175354504),(1504,140202833739935),(1505,139104395632797),(1506,54406311020664021645164574),(1507,9335137974921376768040),(1508,4888645092304779284478619689754820),(1509,1148557008704381135),(1510,626465669814938016584607866952),(1511,1139514621720789020),(1512,1139543209024012450),(1513,206716307120201),(1514,959366236768223379),(1515,1148541614199128223),(1516,1013429776953188487),(1517,1080990362527146057),(1518,76473450497756142067163220),(1519,463918595274367017),(1520,227054990114871),(1521,8191250689517163823239),(1522,1540300898059345942),(1523,188025011888159),(1524,1540300897387995167),(1525,138552827387990),(1526,118761685950597),(1527,20871848040),(1528,1148555359034024095),(1529,12618586375094706823190),(1530,999917878961578119),(1531,1720444884026613847),(1532,1013429776952729733),(1533,16980590765),(1534,124808865546388),(1535,111225344864159682557190192),(1536,262470492037476332790507159556),(1537,4464607518978239553577),(1538,76473450488741795987046484),(1539,999917878961954963),(1540,99139185734528572896911368),(1541,130303739011220),(1542,116010960257179),(1544,8560329705974398238855),(1545,8560329705974398263431),(1546,77078245444448234050519202),(1547,8264965591174996852832),(1548,959382182505652357),(1549,1022421581635739802),(1550,1071983720075411495),(1551,963883583378350217),(1552,140203907670182),(1553,1071984270166999175),(1554,631419546256495266526410383522),(1555,99135754595085519656919108),(1556,1387141674136010781),(1558,1071984270166999111),(1559,8707908162161353261224),(1560,89464347812967061796225029),(1561,10920940906132697063460),(1562,15237506058024617959497),(1564,1035941177416278159),(1565,810742502202318997),(1566,25390246427791075900964868),(1567,1013428127954239647),(1568,1720444884026400827),(1569,1697926886091186270),(1570,4686017992406525075550),(1571,119989097659022580941733892),(1572,1013431976312078481),(1573,1148557008100139191),(1575,631418941572030871145016451222),(1576,8486317494716502687772),(1577,440756830163169145189180882972),(1578,1148550411231420561),(1580,10920940892388331913233),(1581,111230030337156604477898832),(1582,89464680084053315413131272),(1584,7010605008561659625614),(1585,945879886450987568304639893526),(1586,1139534963693428900),(1587,76472860026247664137322526),(1588,72846304040972138493558980),(1589,810717210481655860),(1591,1135013221117165622),(1592,8560329705973257527431),(1593,89464532510089730620424200),(1594,59847953106111429574983815),(1595,140203907670214),(1596,9334903781686459678748),(1597,9408965499556786962496),(1599,77075773310498890396647488),(1600,1139543210366369956),(1601,628946084029563747881694118054),(1602,1044962121438535813),(1604,1035923583082487951),(1607,1148555358832697527),(1608,1008906928287907892),(1610,139104395755689),(1611,10330568534580795875348),(1612,132506990731460),(1614,6641575533350331662388),(1616,111225344855152482161532969),(1617,9334935305787561263156),(1618,1135026966690889852),(1619,9298172442926567202940),(1620,9371959419221405409406),(1621,1035947774888738918),(1622,140203706310878),(1623,1085495068713132201),(1624,132504305901737),(1625,981897982156013608),(1626,111225344864159681416372293),(1628,626473528865958842727098843298),(1629,59243416400319521383055493),(1630,127006747730084),(1631,127006747828393),(1632,6494042131301458346120),(1633,1085469776657326242),(1634,6420241645857945133211),(1635,76470978287233507569860753),(1636,77077322791938689929117726),(1637,860288145685758111),(1638,1135013217291386932),(1640,59848285192545700758487175),(1643,1139548156826337442),(1644,71637415024765417651994760),(1645,12102005421855090442248),(1646,9298172442926566744188),(1647,76470978332271153245298836),(1648,6641507992001781465140),(1649,1008912431550562358),(1650,619027450555899340452879679642),(1651,1720444884227702831),(1655,8892199942722309013666),(1656,824246153117728888),(1657,76775645027646455489609894),(1658,85769960726549),(1659,72544367756494956485927066),(1660,1139538264241578153),(1662,8892375605650314879142),(1663,1013429776952729720),(1664,202865734369302),(1666,1013432525396369528),(1667,130307229204685),(1669,1148540514217484408),(1670,9664659553),(1671,38387564205347329960124424),(1674,10469965889),(1675,12886179960),(1677,8560307180278673342596),(1678,1044962122310926447),(1679,70126220825229387655159983),(1680,5152326320672602221551878124413095),(1681,53499653499905451787624465),(1683,6678523090535292575892),(1687,132504910110884),(1688,1148541615004549240),(1689,1139543212379513001),(1690,9664659521),(1691,5866771765802279403640),(1692,13577744987886713684072),(1693,9298240007364928577684),(1694,67704531911908040614010953),(1695,139648580960353),(1696,6752310067929776644246),(1697,711638568166678583),(1698,132506252411085),(1699,140202833805471),(1700,8560226109437797523465),(1701,986375740105851020),(1703,9335178521064469135480),(1705,69823804974946434722029711),(1707,76471679358062456069611551),(1710,1148557006153965730),(1711,9408979025751449280674),(1713,7121298999747663904913),(1714,41543060570417834259477853543242899606),(1720,6862963503626974257287),(1721,12080578645),(1722,8892267488468435869832),(1724,1044959371854258309),(1725,8560329705973257265287),(1727,9334921800490532847778),(1728,9335137979321101549730),(1729,9335137974922719404194),(1731,1085497268139057319),(1733,8855473075661977755750),(1734,1945624865596563550),(1735,981897982156275784),(1736,869294245159551016),(1737,123155772080193),(1738,123157382438964),(1741,572010484828979255),(1743,10604183581),(1744,139104060399804),(1745,67102135271651103913197710),(1748,8523220018653901873302),(1749,1062973770028261549),(1750,123709488275589),(1751,111225861422538290866479152),(1752,139648446742593),(1753,109961632350273),(1754,92369446248488),(1755,100066027642934),(1756,8781695141208057848015),(1758,1139543208554152093),(1759,70125372315538792245166215),(1761,1130507972356915350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611507,get4 s2611507 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611507 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fb2396c6190d15 0x13b4070472f8baa 0x20560d68b308efb 0x1f7a514c01506cd) (w 0x1fc254fc7f9058e 0x1ffa598c80b058e 0x157462d4c0f858e 0x841b8455b8ab6)) (q (w 0x1b1a010c3b70762 0x66c46b4c2b8212 0x20ac165896691af 0x1bb4462847d0976) (w 0x235c3be81090bba 0x17744c686ec91af 0x235e0cd88d6931b 0x30de2ab83770795))) (q (q (w 0x1b0a626c2c90e85 0x30da038c06b00e2 0x155c49a407380e6 0x1ad40ff86cc98af) (w 0x31e43b1871d13f6 0x1df43c487f90e82 0x6340ca819b11ae 0x2cf43fe41ff8332)) (q (w 0x6540cd877d189a 0x22ec40b4c4d83fe 0x1bb44628dbd06da 0x1d9438f88250bba) (w 0x1df4164878d0e86 0x6640c681950336 0x3114415436d83fe 0x1df4626836d0592)))) (q (q (q (w 0x2a221b6c1ff0336 0x2a2625b84bb0592 0x2a241b682c9103d 0x66c46b877d00aa) (w 0x7fc16381ff031a 0x1fec41b41ff8efa 0x1e1447687e51b02 0x14dc298852f0bda)) (q (w 0x161c0ff877d0baa 0x154397805503fe 0x1754635436d8ffa 0x1fee2d285ed0bfa) (w 0x17543ee84810fed 0x14c4481836d0ff6 0xdb60ff80550e5e 0x207a3fdc2cb102d))) (q (q (w 0xb2c41248d78596 0x235e46b85311207 0x2a6c481853d0ff5 0x1df43fdc8d7037a) (w 0x173a1b6c36d03fe 0x309417c829311a2 0x2e0c3a448d18bbe 0x2e0c2c94903902e)) (q (w 0x11243884593903e 0x1b123b3c7671706 0x1d9438f82850892 0x14dc48183770ece) (w 0x6540c681990b26 0x14bc3be84770ade 0x34cc02a459383fe 0x164e0cd877d0b26))))) (q (q (q (q (w 0x1b163a4853d0ea5 0xdb60cd859306d9 0x1f923b3c00f06cd 0x207a481c7ed0a6e) (w 0x315a544c8250a62 0x161a622c1a50356 0xdb40ff877d058e 0x6f402a41ff8b26)) (q (w 0xb1c02a45879536 0x7fe3be836d03fe 0x1dca1b6cbc70f85 0x19b22c9c76b02ae) (w 0xc14463877d95ba 0x2fa41b685930ffa 0x17ec2ee86ed118a 0x26b44ce85e10b86))) (q (q (w 0x237c2b785f30b8a 0x205a2c9c33301c2 0x1f0c3fc881f02ae 0x26742fd85930602) (w 0x15bc2f985c5135a 0x227452f459381c2 0x230427c866d087e 0xd844838253096e)) (q (w 0x1bb434386310e0e 0x17ec17485dd0df2 0x15bc2f985c50bc2 0x241e1b589708ffb) (w 0x267446f87fd0665 0x15bc2f985c5135a 0x2302199c59301c2 0x1be4343836104a6)))) (q (q (q (w 0xe2c4b843618bba 0x1f0440387ff0ffb 0x177437b869f06c2 0x2394155836b0cda) (w 0x26b44ce85930666 0x17cc17485c50bc2 0xcce2b780e10bf6 0x10ac1b8825d1861)) (q (w 0x18e435386b30d1a 0x130c1da83b707ca 0x7fc596425d898a 0x10cc2ea845086c3) (w 0xc14463837d0cda 0x17142e1890f0ade 0x2272215c8d50bc2 0x1f7c1c5806515c6))) (q (q (w 0x23542e2842b102e 0x1bdc318869f06da 0x267407085dd0df2 0xaac1c5890688a3) (w 0xdb418085c5102e 0x1a7c2b7890f11aa 0x267422885dd0dee 0xdb4215881e86db)) (q (w 0xdb440f82c501c2 0x97445d436d8666 0x1d7c3be889c84bb 0x23542f085c50f7e) (w 0x1ff456e876a8857 0x23542f0836b0cda 0x164e6d588c688a3 0x19b42288add0ee5)))))) (q (q (q (q (q (w 0x17844e5842b0b26 0x235446f85c30b8a 0x1c1c34f856f121e 0x1be437686f70c62) (w 0xdb44ce80e10bba 0x165411e85bc8857 0x2cd45e88ccb1b86 0x18e657287810ebe)) (q (w 0x1144346c1930ea1 0xe0c33684330c72 0x17142f082ab1396 0x15bc48788d511ca) (w 0x1bb437b87070d3e 0xdb421589330bba 0xaae0708333133a 0x15bc1bb85531791))) (q (q (w 0x3841558499088a 0x161455042ab88ee 0x1a3a1b6c7db0667 0x2944d1442b94de) (w 0x11462c28c34814b 0x17ea31cc5dd0dda 0x10742d485650cca 0x161462184b709f2)) (q (w 0x177437a86e3014a 0x19961e2842b12ce 0x55c31c86e91055 0x205c2ee86ed118a) (w 0xf140ff8665104a 0x38415585590e5e 0xc5c0bf46659652 0x28c30184b70ebe)))) (q (q (q (w 0x119c2c2893b13a2 0x1f243ed8cb31676 0xaa428640a38f02 0xc042a287fd06d6) (w 0x28f418b8bcc8d1f 0x218c2c28daf0c06 0x3b40a380a30d1e 0x24ac2bc857b014a)) (q (w 0x178c00189330ab2 0xc042fd85650bc2 0x1a7c3768707118a 0x177437a86e30dee) (w 0xf140708665122a 0xb1440340a38556 0x216449580d3192e 0x1be432380a30fa2))) (q (q (w 0xaac1e283010bba 0x13345a640a38cca 0x2462ef809118f6 0x20ac49d84b709f1) (w 0x2a9c3fc841d0122 0x177437b869f02ae 0x207c41288170716 0xaac1e280a30f86)) (q (w 0x2d0a048c66501c2 0x17b45c88cc90206 0x1b3c3ea836d0dda 0x22ca051c38b0dda) (w 0x202c3bb840504ba 0x9761c5805d0fe2 0x2f140e981b31879 0x97c31c89cf03f2))))) (q (q (q (q (w 0x2a9c0c583e504ba 0x2e1c0ab80650ffa 0xe2c52c80a3096a 0x197c0ff805d0bda) (w 0x1a7c37688c50df2 0x177437a86e30dee 0xaac1e280e10122 0x2fdc10e41b38caa)) (q (w 0x107c2c28daf03f2 0x64c3a981d704be 0x1ff4553818b07ca 0x28c5c3815700ca) (w 0x197c383869f0dc6 0x1be437686f70dea 0x7fc2f6838b0bba 0x6cc4998db31266))) (q (q (w 0x24407082ab078a 0x15941b58a4a8147 0x1a320abcca1114a 0x7e40d686831586) (w 0x177437c865f00ca 0x1f4444b885904be 0xf14048834f0146 0x2c743af40918556)) (q (w 0x1f6c1808be7109e 0xddc21586670f62 0x7fc3e784990f86 0xb542ee86ed118a) (w 0x6ce3db8bd68147 0x143c2fc86070f7d 0x34c2e485c51406 0x15e458e8cb283af)))) (q (q (q (w 0x199c0c5875f03ae 0x28c1bb89ad1672 0x12642ee86f90c62 0xb5404881ff0f9e) (w 0x115c4bc40a38556 0xf4402383c683af 0x107439c84f2843b 0x1bd438386e30b52)) (q (w 0x9762c285dd0dda 0x208a052c0a51049 0x199c2158b4d1432 0x17cc2bc849906ee) (w 0x20aa1b6c9ad0b8a 0x2941b6825d136a 0x126416a85f30aca 0x29f2052c9ad0b8a))) (q (q (w 0x2c743bb425d896e 0x1b8c0c584531142 0x17cc2bc85dd0dea 0x12641bb866705aa) (w 0x38405289ad0b8a 0x28e15580910146 0x1d4a052c1170585 0x136405042d58326)) (q (w 0x1dca050c5830732 0x15e46558b1d030a 0x199c5c285f30ea2 0x26b42e2849906ee) (w 0x2440ff80a3110e 0x10ae14f82d086db 0x2f64050445386da 0x15e41b385ab1956))))))) (q (q (q (q (q (q (w 0x1fb450180f50aca 0x1b8c0c5877308a6 0x207c12f85dd0dea 0x2ce4333845906da) (w 0x225c24c8377135a 0x221c6c587d10f4e 0x7fc15580910146 0xc746318b908123)) (q (w 0x1c1c37c867d0212 0x169447c40a18dda 0x26b42e48c568147 0x175416587ea8557) (w 0x28221b6c1ff103a 0x3cc5fe44538716 0xddc62b81930e9e 0xb1c402845310ae))) (q (q (w 0x17543f581bd06da 0xb1c402445383fe 0xbb40de8b2c8c0f 0x14dc446885706ee) (w 0xbb60ff84530a62 0x114e4a081bf0555 0x2a7c16582c90fb9 0x18e62ea838b1412)) (q (w 0x205c32ac1bd0555 0x114c3f246658fbe 0x175431c86650596 0x114a31cc09105da) (w 0x18e454485ad11ae 0x114e04882ed0146 0x1a4c1e6806b06cd 0xddc2ab89ad1352)))) (q (q (q (w 0x1dac3ae87370932 0x1a0e4628c2a8c73 0x2042346c1030d8d 0x2f140c982c70046) (w 0x7fc2f686830d1a 0x8e2ee86ed118a 0x1f9443189230e91 0xf1c0d98ca88d1b)) (q (w 0x155c62289ad0cce 0x18e4346849906ee 0x1bb45a183870326 0x1774011818b0212) (w 0x303c3f241b385da 0x195463346399672 0x8c0d9818b178a 0x8e17681ff0bda))) (q (q (w 0x1f9438d8447186d 0x3cc15587488367 0x15c0cb81b3037a 0x2d0c0c98129070e) (w 0x11e453e41b381a6 0x114431c81b30a2e 0x8c0508b310b0a 0x1bb432386cf0baa)) (q (w 0xbb405185dd0df2 0xf42011c4530122 0x1c436180a197b2 0xaac3338459037e) (w 0x16b424c8377135a 0x28c011852f0a62 0x201a011c09105da 0x1cba038c109058e))))) (q (q (q (q (w 0x6ce04880230596 0x17543f6819318a1 0x8c0d9881f0bda 0xb1c5ae880685db) (w 0xbb42ea87ed00e2 0x207c2ee86f90cfa 0x1c601180910366 0x6fc36d806b0141)) (q (w 0x26b4155866708b2 0x28c2d6849906ee 0x8c44380710a5e 0x3162011c1ff0122) (w 0x14c1d4407184c2 0x2f82048c5250a4e 0x2cd46d440a1863a 0x260423e41b38ebe))) (q (q (w 0xbb612f8c328557 0x1e043e0810b0fb5 0x11460798db48217 0x1e32052c1e90149) (w 0x1dfc3c444538596 0x81a23cc0130356 0x141c1564639854a 0x181a346c5f90cab)) (q (w 0x1bb446888930142 0x32fc446853d0bba 0x33e41b683611a66 0x1e8c42b80e10a96) (w 0x7fe01184ff03fe 0x2c9a1b0c0550045 0x10d4452882306d6 0x12dc27c841d0882)))) (q (q (q (w 0x1a7c0c8871f08fa 0x177437686f7118a 0xc043e185430212 0xdb60ff83611256) (w 0xd841b68bcf1255 0x150c5478c9686db 0x191c64b46078f86 0x15ec2ee86d30df2)) (q (w 0x243c2fd83c50af2 0xdb406986070602 0x5fa1b6c02306c2 0x11cc606847d096e) (w 0x44408b86ad0706 0x354c6d4834501f6 0x1bb446281850eca 0x1fe42a182910bba))) (q (q (w 0xbe44a48bcf0f86 0x11dc499892b0602 0xd841b6802309fe 0x1a3e1c1850e8c0f) (w 0x27a359cd910f85 0xb143b186cd11de 0x19409480fb0206 0x178c5da857b0426)) (q (w 0x191c18089150bf6 0x27e2a185dd0df2 0x3ec6d489490c55 0xa440c281290eca) (w 0x27c3fc874300ca 0x150c2ee86f90c8e 0x3d407980d30d66 0x8c1b0860701da)))))) (q (q (q (q (q (w 0x2b9c3c4409f86da 0x27e1b0836d013e 0x1aa46c78b2108cd 0x3b407a85790af6) (w 0x245449585fb0bc2 0x27c3cb88170602 0x27e01184ff06c2 0x151c2b78d8719f9)) (q (w 0x2dbc04f410389fe 0xd841868db686db 0x3ec15581568c0f 0x1cdc3a98da9054a) (w 0x62c30382910326 0x231434f86e31b6a 0x177437686f70dea 0xdb40118103078a))) (q (q (w 0x27c1b08949061a 0x714347410383fe 0x24e414881b282af 0xd9a155c10b0f82) (w 0x255c59a89b1156e 0x84c3af85e3067e 0x1f0415589390522 0x42e01184ff0216)) (q (w 0xb0c35a81170d85 0xa440c98ccb0ea6 0x97c0e4880b0eee 0x1940c581f903ea) (w 0x177437c865f0216 0xf140d681c3038a 0xdb4081890f0472 0x40e04f834f06c2)))) (q (q (q (w 0x1cda085c2a706c1 0x64c07d87410c56 0x62c22880650252 0xf142ee86f90c8e) (w 0x3cc1b6810b121e 0x27c1b0810301a6 0x64c39d41038046 0x40c0d28ac30217)) (q (w 0x40e04f834f06c2 0x1aa2155c30d1b65 0x7241618111022e 0x70c0e281f31996) (w 0xcfe1488797035a 0x197c19f8ac31b65 0x97c49c86f90ed6 0xf1442e88630bba))) (q (q (w 0x1ffc155890f11e2 0xd8408187c916de 0x336a04fc09f069e 0x26431c80b700ae) (w 0x18ec0c8871f04d6 0xc345e789490abe 0x81a081c36b05f2 0x84c50d88cd0486)) (q (w 0xa4c356833f8abe 0x40c3b2436d852a 0x1bdc462869f17d2 0x1a343fc8bd30dda) (w 0x13fc2a58cf9058e 0x40e22982cb197e 0xdb408184690b9d 0x1fec50b88d11056))))) (q (q (q (q (w 0x32140518453104a 0x2b541658cbf19f2 0xd842a584ff037a 0x1b12081c023013e) (w 0x28437685dd0326 0xc346db830d1b62 0xa4c19f836286db 0xdb4346433f852a)) (q (w 0x40c23b82c7069a 0x32fc19f80a311a2 0x321467c8361037a 0x8c27f809f0a96) (w 0xc742c482d486db 0x34c0f785131b62 0xdb407982c71b6e 0x32fc67c80a311a2))) (q (q (w 0x27c1b0854b09fe 0x1ea2051c1030046 0x2843de85df1796 0x11e429e85dd0dda) (w 0x11dc08180a30d36 0x13fc0de8ad50a96 0x8c0ff809f06c2 0xd34155868c8147)) (q (w 0x1994642833f08ee 0x6f43cb82cb053e 0x32fc2a58cf903fe 0x8c27f809f06c2) (w 0x3cc6d941038146 0xb2c05186650206 0x7fc04f8361053e 0x27c2c380e0813f)))) (q (q (q (w 0xe7c1e340a38046 0x199c076836717b2 0x28c24c8b39135a 0x15240d28361038a) (w 0x8c04f8a9b06ee 0x27e10486688047 0x28e26984970911 0xfb429e879110b5)) (q (w 0x150c42d40e1913e 0x162c41781a30fa6 0x154429440e181c2 0x108c2ad41038736) (w 0x174c43541ff913e 0xaae2e888a68413 0x1bd437184b50342 0x1eac16288210bba))) (q (q (w 0xb1c3e988ab112a 0x21ec455889501c2 0x6862ea87ee81c3 0x38640488a301c2) (w 0x12d2155c2ab1145 0x177437a86e311e6 0xb143e988210a72 0x228c2ea87ef058e)) (q (w 0x22ac155880901c2 0x1154249848881c3 0x124c10488a28557 0x2902104c87b09ee) (w 0x19b45ab42d58b1a 0x228c2e9886b067f 0xd86336846c869b 0x82426884cb0699)))))))) (q (q (q (q (q (q (q (w 0x34cc44f420990f6 0x14dc29e87d3112a 0x205444a434d8a86 0xe1c0e4851703ea) (w 0x46c03284910586 0xb1c2b787750fa6 0x7fc25b84c1062e 0x1c1c37183910c06)) (q (w 0x1bb437a865f0d9e 0x216c1a685dd0df2 0x229c4358455080e 0x157445185d10ba6) (w 0x222414885fd10f6 0x202407082090342 0x17643ec40e19146 0x8262a08bfe8343))) (q (q (w 0x206a1a6c27f0425 0x1b5a1b6c8190046 0x246436b4391922a 0x114653883b687db) (w 0x1fa21f6c5e107d9 0x8c24984538baa 0x13dc2f0891907da 0x644624872687db)) (q (w 0x114c01186d688f3 0x8c23c874a896b 0x64c3a6447987da 0x24541b684790aa3) (w 0x11e61f685e1096a 0x1d2c0c983911031 0x17841f684790926 0x6ac2e7439189ee)))) (q (q (q (w 0x62c38943ed8352 0x62438f4479832e 0xb0a25ac4790eca 0x2ab4109455b80a6) (w 0x4fc06683ab065a 0x2a62066c3dd0022 0xcb4066814105b6 0x125c2f0848517f6)) (q (w 0x336265892909ee 0x33424881151775 0x132c22d89290bc2 0x2644268d7e819b) (w 0x19342da82c2827f 0xeac09f844f1386 0x46c0c08491009a 0xf641ee813d066a))) (q (q (w 0x2e14066413d88b6 0x125c49485e1027a 0xfb426584f909ee 0x1fa2066c45b0bc2) (w 0x220209ec7e700ba 0x24543f481418baa 0x8c2ea813c85b7 0x16262668c8e8b0f)) (q (w 0x16d6011805d0d55 0xb6e06685e105b5 0x4fc303c9af1691 0x13e43bc841d089e) (w 0x22bc49d84b71aae 0x217c46a80650a76 0x21c444c88b70932 0xf641ee83550f6a))))) (q (q (q (q (w 0x1742fb82f50b12 0xb6c2f0891500aa 0x10045978778827f 0xb243eb413f827e) (w 0xb6c2c3813f0803 0x2e142f080cd122a 0x8c3f940cd8bc2 0xb6e337813f8fce)) (q (w 0x1de420e840f0c0d 0x19425b8d5709f2 0x226445788b71276 0x1ebc24c885f1712) (w 0xc143d6832d066e 0x100446a85f70be6 0x15416d8023170a 0xb6e16480cd058a))) (q (q (w 0xd6433688c10ab1 0xc142f888c70256 0xb142e182c9019a 0x1cc2095c5c5135a) (w 0xcb43d0835b1a46 0x226445b885f115e 0x4ac2fd890f0af6 0x177c2e28023135a)) (q (w 0x4fc33782c500aa 0x1ed2095c2db058a 0xde209fc79b0046 0x4fc09542db8822) (w 0x4fe1ca84888257 0x124c6d680f708dd 0x1ebc1f0430588aa 0x2d5c182830713d6)))) (q (q (q (w 0x5c3cf879b0926 0xcde2688b1a860b 0x100616286d710e1 0x36b44f484d1109d) (w 0x161e44084550926 0x13441558c070e89 0x11542498dad109e 0x162422985868b13)) (q (w 0xb141828401019a 0x2122066c12b019a 0x125c09f412b8ba6 0xb146b9413f89a2) (w 0x69c4ca4305819a 0x1f22200c4ff0a5a 0xcda229c98313da 0x174c1824337892e))) (q (q (w 0x14fc43740cd819a 0x21f402e886c860b 0x16262e9880c8b0f 0x2d5a303c5d30fe5) (w 0x5400c83e106c6 0x18ae2208bf910da 0x1bea31cc4d11739 0x135408f463b8baa)) (q (w 0x2afc0668489091a 0x1b5a246c497140a 0x4fc00a464d8ba6 0x123624b8a05091a) (w 0x521f0c33707c1 0xf842468367066e 0x17ca1f0c497140a 0x176c37d448d9236)))))) (q (q (q (q (q (w 0x125c4ff83e08ccb 0x309a1f0c019001e 0xe8429246698a66 0x4541b1468d8b2e) (w 0xe3c316468f823a 0x33c416141d583aa 0x176445a438f8522 0x834108828a8d37)) (q (w 0x31dc0298c208d67 0x1b160798b4080a7 0x117414c811501a1 0x1b5e2e684888da7) (w 0x1ba61b283670911 0x1abc36d8d330d49 0x1bec29b85430d86 0x17542ee8bd30ba2))) (q (q (w 0x1cbe2e886ae8e27 0x200239cc5d30d55 0xdb23a2c80300ba 0x109c03147638ba6) (w 0xe4626783908ee7 0x219a090c0c10241 0x14a23bac05d0046 0xe6c3bec1a70356)) (q (w 0x137452f477f8f3e 0x8c09e478989c6 0x11541f6413d8fd2 0x1e462e887b887db) (w 0x343cfc79f0b6a 0xfb23d3c0170026 0x174c3cd43ed8bbe 0x1eae2bc850e8f53)))) (q (q (q (w 0x13c627884b70911 0xeaa3d8c5690b51 0x6944e243ab8812 0x6343b441ab8356) (w 0x1f4e2e888488f6f 0x34c0938a1f1549 0x1e1417f8b0c824f 0x6a43558b010baa)) (q (w 0x340cd878d034a 0x1fee2e98013002e 0x1ed204fc09f04c9 0x1e443da42658ff6) (w 0x201e09381288ff7 0x4aa404c3250c05 0x1e6c009800d002e 0x205626989989023))) (q (q (w 0x15fa417c5e515f9 0x15fe2498b57140a 0x1e344f782ad01f2 0x83c0d281a90216) (w 0x1b242f682650f46 0x5c00688490b6a 0x2042085c7fb0026 0x42c13287a30d8a)) (q (w 0x5c00688490f3e 0xcd4161410b8026 0x42c31d41a98236 0x5c00680131092) (w 0x83e22389928217 0x1b6a132c11b1455 0x160c2c281c90a5a 0x46c36686030572))))) (q (q (q (q (w 0xd941b4849101f6 0x1aaa3c6c10b06ce 0xd8c5ab812b8256 0x66c445479f8216) (w 0xf5c1ed83df0f3e 0x175c35548118216 0x7ec1e648598d5e 0x1b6c24a89350206)) (q (w 0x14fc2988d8f0d4a 0xda42ee8bd30a5e 0xf6c1b2836307be 0xad2081c10b07ae) (w 0x40c39c41fb8cee 0x152c69085288207 0xf6c1b283690b4a 0x2eba33bc5fd0216))) (q (q (w 0x192c327861d039e 0x3640718773033a 0x19409480e501be 0x1aac07d86770d4a) (w 0x222c26a82ab0922 0xd9c1b2835d0b4a 0xf5c1ef83db1022 0x1be432f86470216)) (q (w 0x1bd437186f70d3e 0x366194876917a6 0x118c232849f09e1 0x49c35540e389da) (w 0xd9c1b2812901c6 0x1b2c37c86470216 0x1bdc34f883f0846 0x38e42486a90e26)))) (q (q (q (w 0x7d412c80250369 0xac408280fd139e 0xd74351832501c6 0x20fc37c865f0cfa) (w 0x1c4c37b869f00ca 0x18ea071c8490d52 0xf6c4088823058a 0x212408583d707be)) (q (w 0x11c2071c0e30d9a 0xb1437d40fd8926 0x34c07e86ab01ca 0x124426a876881cb) (w 0x39409480fb02da 0x38c44580d90d9a 0x19438986f90c8e 0x152c35488490d4a))) (q (q (w 0xd941b1852f0a92 0xf6c408882306ce 0x36608583d707be 0x14a429282490b45) (w 0xda42d280d901c7 0x17f408583db06ca 0x41616286cc81b3 0xf6c40882cb1045)) (q (w 0x5b608583df07ae 0x3ec376825d0921 0xd9442486010bba 0x1a9429a810b06ce) (w 0x41406c86db02da 0xf7c1ed88111046 0x36631d810b07ae 0x1d1a082c67d1b19))))))) (q (q (q (q (q (q (w 0xf5c1ef83db01b2 0x1e4c30240d98216 0x676397884882db 0x14943c6852f17dd) (w 0x160c2c287690db6 0x181430184b70982 0x222c06c836506d2 0xf6c1eb88490f3e)) (q (w 0x1b6a06cc10b07be 0x1694297853101c6 0x42c1ed836506d2 0x3620dac8490bfa) (w 0x21242ee86ed0e0e 0x139c3db40d9836a 0x36435884d31116 0x42c1eb83db07be))) (q (q (w 0x73e2eb86ae836b 0x6343b48a610e5d 0xf7c1ed88111046 0x1ac4085884907ae) (w 0xb24352425d81b2 0x47c072812900ca 0x1992072c0fb02d6 0xbc46b1411f8596)) (q (w 0x15643b985990dfa 0x169408f86a5059a 0x1b8c37b869f0cbe 0x179c24986ab0dea) (w 0x46c19e861517e2 0x1aa429e80e50ed2 0x191c12e888b0146 0x208c42484890df2)))) (q (q (q (w 0xd8c1ed83d71022 0xd940da849107be 0x364358810b06ce 0x47c5308946823f) (w 0x28c35480e50ed2 0xda42d2825d1116 0xf6c408882306c6 0x6d424883d707be)) (q (w 0x1ac4085836706ca 0x40c37c864701b2 0x20c0b040a39092 0x143c11389f481b3) (w 0x87c51340e59816 0x21242da872e8207 0xf6c1eb80a310fa 0x2e9208fc10b07be))) (q (q (w 0x132c5d2416189a2 0x173c2578018836b 0x2d7a10fc4ff0742 0xb1411c850d0a8e) (w 0xb1c1c181c502ae 0x25ec287422789fe 0x115c6a7425d854a 0xaa415284730b8a)) (q (w 0xac602e805510e2 0xd765ea845905c9 0x174232c5d71169 0x166c33682b08983) (w 0x178c2f082130802 0x140c2fa42b18f6a 0x26c442481e90a52 0x70c0e284ff0562))))) (q (q (q (q (w 0xac60de82cf054a 0xe3e3da8ccb071d 0x71442481e9017e 0x18062f2879489e3) (w 0x251a302c18b104d 0x18ee1e3861d925a 0xb52325c0690ad5 0x2c2415b42d58742)) (q (w 0x2ec20780b08c9f 0x19962b88508881f 0x19de08981190d61 0xb0a351c20b0b45) (w 0x26c40ef821305c2 0x77e08a8ac50532 0xa663ed81bd12cd 0x101c43186db8a86))) (q (q (w 0x1cbe45b88750bba 0x259a39cc40710e9 0x22e23c6c8b70552 0x105c24747938ba2) (w 0x1e3448b47958826 0x194568479f90ea 0xdac45683b48f6f 0x21d422a873910c6)) (q (w 0x204403282989023 0xa6645b873910c6 0xc1c3fb8c290eb1 0x6b44b282e90602) (w 0x19b42728d3e9023 0x18c440885f90bc2 0x124c449872f0df2 0x1e4c3cf88750a0e)))) (q (q (q (w 0x34214cc8b70532 0x1b6c14c46318b8e 0x218c39786f70d3e 0x1e3455288b70e72) (w 0x7144b3429990ea 0x22dc14c8d3f0cee 0x21d43cf84931126 0x19de6bd8af68533)) (q (w 0x2bea36dc3a113c5 0x1a41e5472f88b2 0x1e362248739873e 0x13d23cfc5431865) (w 0x8c3c948118932 0x22dc43a8299110a 0xf961f283708533 0xe14019803702d1))) (q (q (w 0x208e2fc85c30a1e 0x19b2421c4cb1085 0x3b4237486b89be 0xc045af487b88b2) (w 0x2d4c567884290fb 0x225622d849308de 0xe5655f8395001d 0x297a44ec37d08e9)) (q (w 0x20ba44fc441086a 0x93c055482f87ba 0x2306656852c9143 0x1faa466c4dd06c1) (w 0x41415b48d188f6 0x2407b410583a2 0x123c1c3896a856f 0x237e25b84f691af)))))) (q (q (q (q (q (w 0x2662472c41d09f5 0x17443fa48f98236 0x248e0cc871a920f 0x11ea495c4e71489) (w 0x1394435492d89ce 0x25064ed860290d7 0x1fca4abc13314bd 0x4f448349658ba2)) (q (w 0x9c451f8d82827b 0x210c060846e92cf 0x304c64286fb06c2 0x150c27f86db0f7e) (w 0x124c20387e51206 0x173a4b8c52f08aa 0x304062848b0952 0x31627f845508de))) (q (q (w 0x19b44bdc5711931 0x31416a8a5f1303 0x1fc46098c850df6 0x150c29e84ff0f7e) (w 0x101c29787e51206 0x268e089847a932b 0x137c09d86310961 0x4ee22a846b0cda)) (q (w 0x11ea235cca3120d 0xb5429b846b0276 0x304c64286fb1346 0x1fc42a187bf0a5e) (w 0x240c27f87e50a7a 0x3092318c995092a 0x132c1b0490392be 0x1faa4cac6db12bf)))) (q (q (q (w 0x3382318c63112e2 0x210c0da846f16a6 0x25c622a86db06c2 0x173c2d182110539) (w 0x12a43c4852d169e 0x11545d68ba5074e 0x2d4c37d429d87b2 0x13fc22a80c5053a)) (q (w 0x11ea14ec45506c2 0xa741d0848909ca 0xa7622a89710fd6 0x191c21180fb100d) (w 0x1bdc34f80650df2 0x12543f28bd30f7e 0x124c3f587f10c62 0x14b435188c68f13))) (q (q (w 0x13fc05b8a3b07e6 0x2e0460e89ce8d47 0x1bec04986a304a6 0x21423980eb01e2) (w 0x137c27284e714be 0x1d8439f87890922 0xe1c1b5818d032a 0x18c4b5883f0e36)) (q (w 0x1bd432f869f0dc6 0x1945e986f90dee 0x13fc31884550f7e 0x1fac24a87e50846) (w 0x18e3f8829d0926 0x77420b892d0b45 0x13fc24185290a4a 0x24dc52f46a38a96))))) (q (q (q (q (w 0x157c010829b07c6 0x160c30c85270d16 0xedc335805b00b2 0x1bdc37a869f0dc6) (w 0x108c31884630fc2 0x6ec1c380bd0fe2 0x4ec2848565197a 0x44c22a84910742)) (q (w 0x1fac351818d0ec2 0x1bec24a87e50926 0x13fc14e8c13190a 0x18c42ee80630a96) (w 0x166089813a8043 0x11ac02c88cb0ec1 0x169428984930fd6 0x115448187f705aa))) (q (q (w 0x1f742ee86ed0e0e 0x304c64286fb03be 0x13fc0108547195e 0x11aa031c6310f0a) (w 0x144c03180c50cda 0x321437d82d50b4a 0x13fc01085471826 0x30bc2e888ec80c7)) (q (w 0x842a385a509fe 0x16446840bd80c6 0x142433680c50926 0xb5427f80bd0ae6) (w 0xed202cc0210a8e 0x197c34f81f50ce2 0x1942ee86f90dee 0x31dc0e487e5070e)))) (q (q (q (w 0x144c3fb8c9d1546 0x2f62a385a509fe 0x3162d2851308d5 0x1a5410b82370cc5) (w 0x7dc0fa87dd1012 0x7240f485830726 0x2294512852507fe 0xf41d38065076a)) (q (w 0xe0c1bb86fb0fca 0x1c1c34f80c506d6 0x1be437686f70cbe 0x144c23b87ef0bba) (w 0x2f402c854709fe 0x18c401080630f7e 0x16612985ba8043 0x2282031c11b0921))) (q (q (w 0x14c1d440bd8832 0x33dc30b405398ee 0x102446988c2818b 0x15cc64c413b881a) (w 0x137c2728a5e83bf 0xe4e08986fa853b 0x61e1378099030d 0x13fc2a482490a51)) (q (w 0xffe2cf85a30736 0x1e1a16ac54705a9 0x1fb220cc45901d6 0x3c44c8446b8042) (w 0xe4e08c83928abf 0x24c209cc13914a5 0x253c52f45bb88aa 0x4642478bbd0746))))))))) (q (q (q (q (q (q (q (q (w 0x157c0c68761053a 0x198e2dd891708aa 0x12c215bc011056d 0x26da061c46d0186) (w 0x134452f44b18cc6 0x227c61f46638996 0x6143b081910e36 0x52c44a84b10fd6)) (q (w 0x157a338c4b10fd6 0x198c338873f174a 0x245c2dd84b10fd6 0x33140bd44b188aa) (w 0x4640498a7719a2 0x26419c81808b77 0x24840cd87df05e6 0x124c3f58785154a))) (q (q (w 0x2c2331c55f0962 0x1f7c0b1828102de 0x198c1c9819b00fa 0x157c25884930fd6) (w 0x1d840b7c7850b76 0x15c555871b031a 0x1efc1d883870772 0x177437b869f114a)) (q (w 0x1fcc31884930fd6 0x26dc25884950fca 0x16ee25884930fd6 0x198e258849311d5) (w 0x16ee2dd836b1549 0x24c1d1895702f5 0x16ec2af816f0232 0x1f9402b80610e36)))) (q (q (q (w 0x1fac0c68761092a 0x198c39f84b10926 0x184228812880c3 0x191c24a87e508aa) (w 0x177437b869f0df2 0x18625887f30c62 0x1945538a710251 0x1f9422a80610f7e)) (q (w 0x1a7c37c8647092a 0x1fcc31885dd0dee 0x15c05940618962 0x3ec1c9812900fa) (w 0xd36582834c82df 0xe8c37d807d1626 0x5ec248812f0262 0x11543c2809b02de))) (q (q (w 0x18c42ee86f90c8e 0x5bc0bd43a38fe6 0x84c0418d4a82df 0x5bc04980990abe) (w 0x297c099894f0bd2 0x191c22a87850746 0x1fcc31885dd0df2 0x1c6c21187f1083a)) (q (w 0x124c3f58061084a 0x26dc25884950fca 0x11ec25884930fd6 0x18625884930fd6) (w 0x1f46a5840f14bd 0x34c14081950e7e 0x6343b0839300da 0x12c424987eb00c2))))) (q (q (q (q (w 0x177456c86f882df 0x1c6c0b782cc8727 0x1f741c987df0332 0x12140c6876100c6) (w 0x124c3f5845501f6 0x5be25887f30c62 0x6040be809b12ad 0x20c18181688727)) (q (w 0x1d8439f839311de 0x66c0c681950fbe 0x34c0cc871b0f0a 0x12c424987eb00c2) (w 0xf941da406182de 0xc1c483416f876e 0x2140cd81690fbe 0x12c424988d08607))) (q (q (w 0x1fb446787f08727 0x110c1a680b68747 0x60409883170746 0x1e1408c809302f6) (w 0x157c181434d810a 0x17743768707069a 0x1fcc24987eb0c62 0x184331873f0962)) (q (w 0x248c3f983930042 0x8625884930fd6 0x186258849306dd 0x2140b48b0505e5) (w 0x2da181c7850abe 0xa1c181834d8126 0x25b2181c0850886 0x9be137884d05e6)))) (q (q (q (w 0xc0c3f889d908d5 0x66c0ca87df0e7e 0x1c1c0308761053a 0x66438d85dd0dda) (w 0x1fac3188021096e 0x8625884930fe6 0x168a030c3831549 0xfe41c2429d849a)) (q (w 0x10f432543038066 0x21341978c6086df 0xe8e2a185dc8727 0x30721fcc1c91a39) (w 0x97c5b481f70b06 0x110e2298128884b 0x3292228c0dd0e99 0xff2229cb1d099e))) (q (q (w 0x31c2040c37f0102 0x3b4239446b873e 0x1abc23dc37708b2 0x121627f846b1af2) (w 0x12c643985d31169 0x149a242c549090a 0x12b415e8925053a 0x16ee16086288abf)) (q (w 0x13fc0e184851a35 0x198e12682c28c63 0x157a338c1e513ee 0xb6400c83a90de6) (w 0x13fc29482c30826 0x83400b80110522 0x32c22e84590b8a 0x2dc400c455f88be)))))) (q (q (q (q (q (w 0xfdc1c286958b02 0xbe4152850d0a16 0x83400584ff095a 0x117c22e84590b8a) (w 0xaf42af852688bf 0xea222fc4ff08be 0x267c08a80190de6 0x14a429382c30826)) (q (w 0x1afc17085e90022 0x13fc148845f0b9e 0x12b61068211002e 0x143428583f70d29) (w 0x16ec07682a90e2a 0xb942f185e9095a 0x13fc106845f0b9e 0x174468b445f8522))) (q (q (w 0xb1407480ed0c62 0x2e5c285822f055a 0x13fc0f282130386 0x117c00b800b0522) (w 0x142c2b9829c895b 0x173c10982a90c16 0x30406386710586 0x104c22f80170522)) (q (w 0x13fc25685270a52 0x142c11782ac818f 0x178400c455f8386 0x175c43845bb92a2) (w 0x12c434ac5d10c63 0xea42e785bb164a 0x84c33881150196 0x149c20980c70abe)))) (q (q (q (w 0x5c22f84ad0a52 0x31e14884ff0022 0xab41098461146d 0xea438a857307ba) (w 0x240e28d790a16 0x252465c85f688bf 0x1441d286710b46 0xa440f485290a4e)) (q (w 0x1b22256c4ff172e 0x31c25686ab00ba 0xb142e88734895b 0x79412d89f68b77) (w 0x35e438a82ad1292 0x13fc2568009038a 0x42c258825b8522 0xbe410944ad8b76))) (q (q (w 0xe042af82ad0b02 0x117c286850b0e2a 0x7a41b281c51af2 0x149c29289f7034e) (w 0x69e063829109fe 0x2494067894919c9 0x96c57085df0b32 0x69c14884ff172e)) (q (w 0x2aa42358384819f 0x16044a3850b038a 0x1afc2e7846107b2 0x33c063829109fe) (w 0xd8a12dc1a70b16 0x143401b871508d6 0xa4427f81c30abe 0x16cc279445f818e))))) (q (q (q (q (w 0x129c1ec83850a12 0x12b417085cf08c2 0x1444cf82c30936 0x13fc23581e90a52) (w 0x21640d380c70522 0x96c10980cf018e 0x129c27944b188be 0x16342d985cf001e)) (q (w 0x12b424d858105ba 0x142c38a8381055a 0x12c40e28d790a1a 0xa4427f821304b6) (w 0x33e22f80cf034e 0x1441b28d790751 0x7942cd86710a52 0x31c14884ff019e))) (q (q (w 0x52067c10b034e 0x173c22b866d0cca 0xea402882c305c2 0x2cac10982910a46) (w 0x33c08584ff158a 0x7140ce41a78b1a 0x266c1b1419d83d2 0x15bc0ce425b8a1a)) (q (w 0x69c29481e904b6 0x33c08584ff018e 0x7a412d8aa90a12 0x31c27f81a70a52) (w 0x96a0cec0cf0216 0x14940f48365038a 0x42c06384ff0a4e 0x47c36141a7819e)))) (q (q (q (w 0x96c256c1c5094f 0x157c234850c8963 0x182c49285cf0386 0x14433882c3133e) (w 0x13fc25881e90a52 0x33c08580c70522 0x1f4c2424523834e 0x35e41bb85090ade)) (q (w 0x69c291819d08d6 0x33e06384ff019e 0x31dc08d8c6909d5 0x2a1c25883df07b6) (w 0xddc3bf88ff092a 0x13fc2358d790736 0x6760678477018e 0x21242a186d90e25))) (q (q (w 0x1aa451281c900ca 0x6f40e286a506ca 0x31c12d84b1035a 0xe8a0d3c19d09fe) (w 0x96e032854316ee 0x1ed412d82c70d49 0x1e5c286838706d6 0x69c00681a50efa)) (q (w 0x6760ce84ff018e 0x16020d3c3a718e1 0x142c00782f90b1a 0xdc5548381055a) (w 0x73a235c4ff06c6 0x28c35586c30ade 0x11ac2868509038a 0x79422f8213126e))))))) (q (q (q (q (q (q (w 0xa4429485250efa 0x33c0d3819d018e 0x17c42c041cf89fe 0x84c2e781e519fa) (w 0xab4007893708b6 0x143428587150702 0xa4422f8365038a 0x13fc0d3819d018e)) (q (w 0x33c0e783a10736 0x6940d58baa818f 0x73c1cd80c7001a 0x13fc06781a7033a) (w 0x33e2e888b0818f 0x15f42bc89250bd5 0x1b4a0cec3d905c2 0x174c45741a58552))) (q (q (w 0x6ae0638547034f 0x1eaa0e7c45b12b9 0x21ba22fc00f0702 0x6ae06385470356) (w 0x1d5222fc1c508bd 0x64c3bc82e911c6 0x1a84343818b06a6 0x217c12f8065076a)) (q (w 0xc0c2e988270fae 0x110405c446b86d6 0x143c15285fa890b 0xb0c2bc831708d6) (w 0x28c08a8019058a 0xa4427f81cf08be 0xe1c2a585490a5e 0xe841d380c70a42)))) (q (q (q (w 0xb1440b446b8356 0x2ad41db44eb832e 0xede27584271306 0xedc1628197104d) (w 0x13ae077803a876f 0x1174161819d0b9d 0x1e0c27580a3022a 0x197c0fc81ad0a1e)) (q (w 0x177412d86f906d6 0x1c6438f89ed04be 0x1dc1db87250e62 0x1524297829109fe) (w 0xb141d383870a96 0x31c2a3810b0a42 0x24940e18d2680ef 0xb0c2e781350bd6))) (q (q (w 0x45422e80e90c52 0x676085829109fe 0x23621dbc5d11051 0x13ae04283d91996) (w 0xc242758abb11b1 0xd940e280ef055a 0xa4403b8085033a 0xe9c06385210216)) (q (w 0x174c68b407787b2 0x11ac03b82c5033b 0xe0428740778356 0x2d7c28744eb838a) (w 0xec46d988168a47 0x14a62ee86f70d3e 0xc2427c841d1a2e 0x157c0b183128abf))))) (q (q (q (q (w 0xb1415f848b093e 0x157e05a84b48917 0x2ac68b8529083a 0x58c189820b0442) (w 0x12bc254848b1576 0xb401b85cf055a 0x24dc22d836b0606 0x13fc0e2800f0a1e)) (q (w 0xe1c2a4852f0522 0xe841d380c70a42 0x2ae2358077058a 0x117410f81a50a1d) (w 0x13fc05580a3070a 0xe9c06385490522 0x672055c0770356 0x3bc0ce41a581d2))) (q (q (w 0xab40d283650917 0xb14055850316be 0x151c085829100ee 0x1de23583a7018e) (w 0x86c0db865107c9 0xd4c3cf8aa7004a 0x1bdc343865f0d3e 0x97c12d85dd0df2)) (q (w 0xb141618819062e 0x2ae148829f022a 0x117c0d2c5d110e5 0x107c34586230942) (w 0x1a7c55383e50842 0x13fc12d85dd0dee 0x2ac1b2801d1062 0x1dc3e5885310e2)))) (q (q (q (w 0xe9c1d080e10356 0x152429782af08ee 0x14841c3810b0a96 0x3fc348401d818e) (w 0x1e7c553802507ca 0x1bdc32f88c50d3e 0x96c2ee86f90dda 0xb1440c407784be)) (q (w 0x2194418838700ee 0x14bc3e5885310e2 0x74063854b0a92 0x1e418183728157) (w 0x25cc5af82510a1e 0x122c156819d061a 0xf540858365038a 0x1441d48409082a))) (q (q (w 0xa94186852280f3 0x6ae2e982fa81ff 0x13fc15f80790222 0x14742a585490522) (w 0x7406385470a42 0xab203cc0ab058a 0xe140ce80e901fe 0x2c00883a907aa)) (q (w 0x8c40588730836f 0x1de41c78197044a 0x31c2908605104e 0x133c0bd421b858a) (w 0x174c10d43738266 0x3bc1b2804d008e 0x2ac16281b7033a 0x13fc1488549003a)))))) (q (q (q (q (q (w 0x86e06385470216 0x1f34440825b10a9 0x18145b0877888d7 0x11ac02e85d30bd6) (w 0xf6423085cf05c2 0x86c287836b070a 0x1e4161838701de 0x2ac16281b7033a)) (q (w 0x151c2a58521003a 0x13fc14880c70a92 0x6ae66581aa803b 0x67400e82ad0612) (w 0xb0c05582c50216 0xa44063852100f2 0x740e181aa803b 0x2ac16280790586))) (q (q (w 0x31c08585210522 0x740d3886e803b 0xd9200ec0c70a8e 0x332c16180510222) (w 0x1e614881c50386 0x74055c023019d 0x21fc0638547115e 0x1f6a0d3c0c70a8e)) (q (w 0xd4c12f875f149e 0x1be437686870e0e 0x24941a280bf0bba 0x1bb20d5c20b062e) (w 0x14bc17d85dd1686 0xb0c07d82c5070e 0x6de14880c70a42 0xe0c07f814702fd)))) (q (q (q (w 0x10540db811106ca 0x1441d483d507ba 0x8440d582c3090e 0x1524297829109fe) (w 0x42c290801d0a96 0xba40d380c70a8e 0xd9408881b681ff 0x1441d483d5044e)) (q (w 0x152414882c3054e 0x3fc4a48521003a 0xed20d5c0c70216 0x217c03283530d0a) (w 0x36d20dbc9270fae 0x143c1b581b704be 0xb6410981c3045e 0x3fc4b981ab062e))) (q (q (w 0x152429784ff05d2 0x31c08583870a96 0x17443ec40ff834e 0x1f5c0dbc0230357) (w 0x74063854b04be 0x23143cc421b834e 0x31c29785dd0dda 0xbbc5c3807685b3)) (q (w 0x6b409281f880ef 0x11fc03b80f3055a 0xb641618317124e 0x1bb432f88c5036e) (w 0xa4401185dd0df2 0xe1c2a585490a5e 0x7423180c70a42 0x1de10d80ff034e))))) (q (q (q (q (w 0x1484162807905f5 0x345203cc0c70216 0x1dc03c82ad01e6 0x1de00e829101fe) (w 0x1401f819314f1 0x18f42d5823b03b2 0x1a2c34885650ca6 0x6b401283e50a1e)) (q (w 0x1b8c4e78c33154e 0x1bd4323865f0d3e 0xdac2ee86f90dee 0x2154235825f00ca) (w 0xabc03b87cd1102 0x14bc14f84ff0a26 0x118c1c3854b0a92 0x160d380c7003a))) (q (q (w 0x14413836d076d 0x1600e8463058a 0x87c01fc37d08e5 0x1841b2811517aa) (w 0x141d3845515e6 0x160858291003a 0x26ea00ec455007d 0x10042f58145061e)) (q (w 0x6420b84e309ca 0xd7424884af003a 0x173c002811517aa 0x7627f829108aa) (w 0xa7201fc0a30d85 0x14b416184170c12 0x1de08e81e90922 0x7203cc0f500c1)))) (q (q (q (w 0x1dc03c803f01da 0xa4427f84550b9e 0x7600280c70a8e 0xfe0e1830b0559) (w 0x84c20081e50cc5 0x1de002810b0522 0x1e60cb81930e21 0x19b41a485971719)) (q (w 0x8bc184850f028a 0x70c01f82ad0bd6 0x2f541ae84af00ee 0x13fc4d880ed0522) (w 0x2da4452885c8147 0xdac24e84f9083a 0x17ac254847310f6 0x1a7c16e80ed08b2))) (q (q (w 0x3fe37a86e30dee 0x4962f08ad50031 0x1f340d989cb0fb5 0x2c14880ff028b) (w 0x1c1c08582dd0426 0x2f9c41540ff8dda 0x231407f881b0eca 0x177417d40ff8dda)) (q (w 0x15842cd812501fe 0x14b42c1810b0426 0x44416280050582 0x151c2a5801d0146) (w 0xb74063852f0a92 0x3fe15284ff1362 0x3fc110822d0161 0x14b405e800b00ea)))))))) (q (q (q (q (q (w 0x4400284ff0582 0x28c08882c5096a 0x28e06385490a96 0x2f6156850508e5) (w 0x31c22c82910146 0x179c2b040a381da 0x7a408b8b6081ff 0x55c0c2811f0eca)) (q (w 0x70c156822f12ea 0x28c14884ff0416 0x4960638547104a 0x69e2f583dd0b45) (w 0x14b40d385e504d1 0x9740ab836303d2 0x70c1568309045e 0xa4427f820b041a))) (q (q (w 0x1406385470216 0x62c3b541a78146 0x272c43141b38772 0x5120dbc8550ed6) (w 0x10740d981b700ca 0x1bdc27c87070d3e 0xd8c2ee81170dda 0x11bc113836b093a)) (q (w 0x17ac1ec84a908e6 0x152429780770426 0x28c00e810b0a96 0xedc27f82910b9e) (w 0xb7405e4145818e 0x31c08580ff028a 0x13fc14885cf000a 0xb7425682ac817b)))) (q (q (q (w 0x2f428f81e90802 0x140638547034e 0x13fc14885cf0146 0x166c3368472817b) (w 0x178c01f84010426 0x1408580bd0bc2 0x2f627f82910b9e 0x84c56a859b0e8d)) (q (w 0x178c01f82b10802 0x42c14884ff0bc2 0x3fe00e8881000a 0xf643bc8227071d) (w 0x147c2cc85eb0316 0x1408584010426 0x7a41c74145818e 0xab40e282fb1092))) (q (q (w 0x3fc0d3814505ba 0x173c05180bd104e 0x13e205ec4ff0522 0x2d9c25a40ff82e2) (w 0x11d424e80ff162e 0xc4c5af878307e6 0x117c56a8a2881ff 0x42c152850f01fe)) (q (w 0x220a07fc4570cda 0x206a0a2c5d11272 0x1bb4462814517ce 0xbb43b541458bba) (w 0x5143af87650eee 0x17e42ee86f90cbe 0xa641b3811705f6 0xab40d681c50a06))))) (q (q (q (q (w 0x84c2cc859b01fe 0xa4427f840100ee 0x42c2a585490a5e 0x118c00280c70a8e) (w 0x2f42e280a3003a 0x69e2e8877a81ff 0xeda0d9c76f0046 0x6cc0c581b78ec6)) (q (w 0x34520ecc2fb003a 0xa4427882ad05ee 0x86e07f80a3104e 0x174410fc1930ead) (w 0x88601182ad05ee 0x8843e68c5d10fd 0x117c16181c9076e 0xec02b845707aa))) (q (q (w 0x742a581c507f6 0x55c2ee86f90cbe 0x28c14880a506ce 0x13fc2a3810b017a) (w 0xee063852f06fa 0x55c0aa81531371 0x3ec3a183670252 0x332c63f894b014a)) (q (w 0x83410881d90b46 0x28c2a3810b0522 0x13fc29680bd07aa 0x152440b8065000a) (w 0xb14063854b0f86 0x82c09285a2845b 0x191c380822d01fe 0x20a45e986f90dde)))) (w 0x15243b18817104a 0xf5400e80c70a8e 0x1427f852d058a 0x24b)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,262470492037476321796196261893),(1,140204712665269),(2,127006949171381),(3,207993875794555023565875363844),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,1040449725718257845),(15,10920940888539839766533),(16,968391029953650740),(17,139102516093015),(19,62871669684270893469147278),(21,1491011),(28,1139543212446720168),(29,2576026025072265697524355582372929719464263801),(31,1139510223473844372),(41,9408924972110023606472),(42,139103724535895),(44,8892402629997261094961),(46,16979255381),(47,1139537711398051893),(48,118211795386501),(49,8191322758108935544991),(56,10920981455571303825425),(57,7859249834636969582737),(59,8523233532201965813910),(60,10470162497),(64,8707822583874506072197),(72,71939646596776410226475208),(79,262462633281657466569179332624),(80,1860056470931382327),(81,1040448624193347731),(82,8523251546600273862791),(84,68010157743384189075587206),(85,1080981016678367319),(94,69823325341581722254745748),(95,10604183617),(97,41542878105493658759592678039093420166),(98,631424986754742959875395149978),(99,127558852468917),(102,139103321989303),(103,138554572218480),(107,12101573063096723341353),(108,6936754980772325261457),(112,7181353014),(113,76775645027646455489872070),(114,1017921279536373908),(115,8228216236355917185054),(126,8302003224201265709204),(127,571992680534127660459569283220),(129,124257968726189),(130,38387564200847577012576278),(131,4416048466056957611287766147088211074752135209),(133,163),(134,2515281262251981731506388558430236),(135,1396163716931985415),(143,80273342496881),(144,963857191810539654),(145,936828446616649777),(146,4685764042864472018752446925840448),(147,99139850267675188036968469),(149,116558031536260),(150,8191340761509711290518),(156,7932942222692631871635),(157,9408839395470833492175),(158,117659824758836),(159,1013428127752904905),(160,14362001461),(162,76170222706946141259104287),(167,1148555357825917087),(171,1062973771169046661),(173,9335052420825128099997),(176,8302007728900404797575),(182,572008833883758614),(183,812186592599899355134134648836),(184,8227964015537009361036),(195,515044718680813029445344657553),(206,12886179925),(207,2576128490155799620174094440783916),(208,138549739823144),(209,130857387614409),(210,138552693170260),(211,138549069291550),(212,7932969247040450379935),(213,138549740380200),(217,963887428849836062),(218,8302021240249378291847),(219,117660630065216),(227,810742502202318980),(231,1139534965237276850),(234,468430991934283783),(235,1148538315798208669),(236,8523355134339841433758),(237,8486511172590022500448),(239,132506654900397),(245,819750800968704134),(246,1035923583082487942),(253,231451358846998),(254,123709957988497),(255,13577884560991651110985),(258,10469965841),(260,111225344864155832655675433),(263,1013428127148531857),(265,102266259734690),(269,571992680534114148560571367544),(270,8560262142083443753095),(271,138548935098433),(272,4320616289862959649647498422313025),(275,623991603125146213725712318597),(283,210015244132399),(284,7084396500551491420308),(287,628940642424331268322051145870),(290,106115489980583),(299,15089945617330784911409),(301,544975691784421417),(305,314470925933311835586848497672),(306,549710363957796167558068674705),(307,277330607695589446404865884176),(311,58337201673478512206553228),(314,869296994543542434),(318,1085473625552068770),(326,1080987069898621072),(327,1013424279059161208),(334,1144046262788145343),(336,13422362677),(337,15033368605),(341,1013431976379195590),(345,4685981958661636341798),(347,98966516703367),(349,959382183109795988),(362,132506655056079),(363,1878035133500973082),(365,67405584396336502748553349),(367,981889732597473426),(369,100067639189659),(370,124258908332187),(373,1540300898059345975),(376,869298644079460514),(377,869298643609600157),(381,12886196344),(385,116561655931021),(386,8855391985029087920169),(392,1139514613868953628),(394,1135011022027219100),(396,14905541226988472623148),(401,144295676237479092629783422816950273032236),(406,869299743725289634),(408,1148524020670759074),(409,108203546837467972772749385),(411,123709488226505),(413,1148541613930717359),(415,1013429777355940046),(417,1148522919883980959),(422,7674638255618497020039),(431,14094348370055435001918),(432,981903480318476494),(433,887298196832829572),(434,896305396087570564),(435,950348591616016516),(436,124804368744580),(438,9335016377178527531072),(439,7564070381166923972743),(440,1459212463857246212),(441,8302021208909404094606),(444,7969952820925856006277),(445,1540300897656692758),(450,954875284611965060),(455,55315034743434373644714104),(456,9335065931620386021460),(457,477898356109135971996419629198),(458,8043748802220925706402),(465,206716306792489),(468,963883583378350214),(469,1035942826683719814),(470,1035945575865442438),(473,1148541614736162970),(475,138551350992960),(477,8892168410377017901201),(478,207263780814903),(480,170982581846078),(482,1080973873006977129),(487,15033368641),(489,15053020595190753755202),(491,923326993851793540),(493,932334193106534532),(495,986377388634980484),(496,626465669999504545310672756929),(499,626470506182443389038359912610),(502,1148557007630540963),(503,129661279064764051601522700),(508,1044962122310475815),(511,9372026984761090752713),(513,626455997559776813569933549713),(514,1148557008301383839),(515,14430150857),(519,932341889620869256),(524,117111478526099),(530,500944830229261687292675226320011211907080),(532,34156139369260885760835601),(533,12886278197),(545,10331077493571463594004),(552,963856087936049173),(553,623989790105405727997884096636),(559,9335070434673412186245),(562,16912416853),(563,1139510223205400738),(572,10604380225),(573,117111478722707),(576,4685936918815998222391),(578,8301958167859664371848),(582,9335115469570778382486),(593,65894058146376852752597022),(594,15495837029652341907482),(595,131951194325124),(600,594281344893407867997734977670),(601,124809201172684),(604,119688342092277903713206338),(606,1126026915134218418),(607,1144034165945630846),(608,8053776469),(612,8264708866751091703860),(629,1062973770632175749),(640,139104395690171),(674,16980402364),(680,117658213859393),(685,7342659925882862485639),(687,62871226962405426918949000),(688,631419243840446821342454792354),(689,89464975227449398050234376),(692,309519165997544756919495245870),(693,7674561686727914750087),(694,37480722203628425615786028),(703,15101255893),(704,1135039063399170220),(707,9335034403677772824780),(708,12214509622),(713,584376010710766555387598897320),(719,1144046262788341966),(720,131957436235919),(721,1144046262788145326),(726,1080990367828877417),(730,9334710100518767632471),(731,954873077802803209),(757,1144052860663316666),(768,1148542164492001458),(770,12885884959),(771,12080291892),(780,1751936540138848260),(781,138549069316193),(782,9298240004618700071108),(783,1787965337157812228),(784,549700692219197857197899096214),(785,14352044320389790793794),(786,139099899183261),(787,1842008532686258180),(789,68010121102127861117100116),(790,3837386685926659776550),(791,117112081784853),(792,14228103288),(793,1860056469454905382),(794,111225640025578959729721392),(795,3514641),(796,1013428677844263057),(797,623994323909315718777404965060),(800,9335137974920974426269),(802,3514649),(803,3547417),(804,120411020501140),(805,7674750845609181282439),(806,14228553849),(807,31434100636496944452255752),(810,8744644003431160627348),(812,3449129),(813,3481897),(815,3547433),(816,1044959372861153413),(819,120411020501188),(820,99136086636478846428848196),(821,111225640025578960065265737),(822,119861063303365),(823,14227767349),(825,2548009),(826,1148557007093506210),(827,70126220951332925597876375),(828,5071142200200959281524266887250066),(830,3547447),(831,14942340130748496445506),(832,1400689310483095607),(833,1860043276791914551),(836,12885885025),(838,9408884439714182652111),(839,7932987261437885997188),(841,118761551274131),(842,1736829),(845,16912416821),(846,3481929),(847,3514697),(850,756685010740740136),(851,14610298737421724516418),(853,954843394345042004),(854,864771401797632064),(855,1134987379439861884),(856,1143994578694602878),(857,1080966726785761424),(858,959370085394522259),(859,227055460081686),(861,3449175),(863,1148555905367113890),(866,1013428127954018461),(867,1540287703248609302),(868,963850593599782998),(869,3514721),(870,819735405523927094),(871,3383655),(872,3449191),(875,999917878962077875),(877,8523409190731657134287),(879,3121521),(881,3481969),(882,1085491219751690447),(884,67103352950414751847989380),(885,1008886589873487968),(888,3449209),(894,657604719426961424),(897,4169450589554852831249),(899,3383679),(900,68009752131199995640766599),(902,1860056471602651191),(906,8560307180278673342613),(907,139104395731125),(912,137454457340082),(913,1085491219550249096),(918,1463706163987136516),(919,972894630655205523),(922,15033958520),(924,70126220870269782511984775),(930,1139528367697477686),(931,119860593524856),(941,109960827437065),(945,1139528366354800704),(947,65894242622850079749456006),(948,711649014467035166),(953,61151141169389172906211152665887711249),(954,1139533859148005463),(961,138554573168781),(963,117112082866324),(965,9408924972659309617328),(966,72846340961473637003698311),(967,117111478222944),(968,16912769145),(969,139654889193593),(970,1076479072627450006),(974,138003005079700),(975,10921017467326362361892),(976,9334921800491338055825),(978,572010484829003831),(979,14362632313),(980,14228414585),(982,76473302829218064208658588),(983,15101264079),(984,500916415587240220985275169935878724730926),(985,64987621932496274090868764),(987,89464348038160787999891492),(989,76473782286916550269329565),(994,70126220906302428560302276),(995,1085498367651094733),(1001,80273342496893),(1009,1148541615004549255),(1021,2064547),(1022,99135754595085519187116073),(1028,1720444884026351671),(1032,1013431976244936905),(1033,9408965503956914069638),(1034,1148541614467752086),(1041,626468994324098013760878575773),(1046,569519521424225367597751271558),(1047,1148549861811667163),(1049,10957874945921974403120),(1050,972894630990479507),(1051,1139543211171758249),(1052,76473782322950296365711519),(1053,118211795820692),(1054,7748333607848509722282904150597726),(1055,99136086640987943144554504),(1056,1139529467276370108),(1057,1013430327178879126),(1058,140204712902846),(1060,80273342496888),(1062,869296994543485073),(1063,9335034404777351561396),(1064,1787965339640979460),(1077,1004420928699408543),(1078,981901280825409620),(1085,118761551470739),(1086,8855504620655411175605),(1093,1008926177124515936),(1102,118761551667348),(1106,12101532530700077006889),(1108,572023680109625406),(1110,999917328870326343),(1117,1540287703718486089),(1118,1720444882952577055),(1119,64079746868077093224218708),(1120,9408911461311678300326),(1121,9408812373322977894598),(1122,3383639),(1124,3383607),(1126,77077249221185215655461070),(1127,1720444884228038718),(1130,16980590833),(1131,6653180060665117642640497196998697),(1132,8043492071200085131404),(1133,9408965510005369086171),(1134,138003206545556),(1135,15101263967),(1136,17114833132),(1138,123709958062161),(1139,139104395731101),(1140,7969952822025367494789),(1143,869299742987010207),(1144,17114833084),(1145,17114833137),(1146,1139543209829318818),(1147,76171550976138523995766814),(1148,8302034750498370150559),(1149,68010121088617062100770900),(1150,8560329705974398574767),(1151,1040449725718405270),(1152,972894631594926281),(1154,8191327264457543114887),(1155,138550545686580),(1156,9334908288592877338778),(1157,7822288786995836600404),(1158,972894631259349140),(1159,16980517052),(1160,139104060145843),(1161,262470492037476332793191841836),(1162,139104999710901),(1164,139104999612573),(1165,1130522268155822230),(1166,139104395829436),(1167,9335137996365679403184),(1168,4401810305995681375456423547379846),(1170,1148522920622260386),(1172,1139534415481462938),(1173,77077913299456171521073309),(1175,127558517137613),(1177,139102516584605),(1178,1044959372659728548),(1179,1017933926738911410),(1180,69824827367455),(1181,4685981958111276752969),(1182,3449161),(1183,140204713033950),(1184,4685968447862754230310),(1185,106390158108042179981795401),(1186,262470492258846274375257702404),(1187,9298240004618700030148),(1188,1139514621721690274),(1189,77075699505508196780597405),(1190,227054990057510),(1192,1139538264241840329),(1193,3837386685926659776553),(1194,1139514621251829917),(1196,3514711),(1197,2810167),(1199,68010305574075496845164750),(1200,572010482681298975),(1201,1085498367650955437),(1202,12080619572),(1203,1139543209829343394),(1204,99136086609449551411879944),(1205,12101573072442572193833),(1207,8560239617486827618436),(1209,851279847053607069),(1211,140204712902818),(1212,1148538315596882077),(1213,132506654974148),(1214,71333560125763489279221905),(1215,12886179937),(1216,8892371094902989766861),(1218,1139538264241578148),(1219,1396185707164516383),(1220,8191210140077953040531),(1221,138551351017569),(1222,544992735825420343),(1223,2433305),(1225,1013428127618637983),(1226,69823768121999482727080146),(1227,1148557008704118946),(1228,1013431976379195542),(1229,1044959372659425413),(1230,1035937876733272169),(1232,9408965508355497320607),(1234,7674638263315883761806),(1235,8892267487367984693388),(1236,118761551274117),(1237,139102919237789),(1238,123709354033353),(1241,959367336615452819),(1245,16980082861),(1246,69824827285535),(1247,986391683158745236),(1248,999886538451083406),(1251,446487688125116319798333560211202315460616),(1252,13614165527149926465544),(1254,10920940906132697063462),(1255,10920981438529343397926),(1257,99136086640974748803276808),(1258,1148531716178305178),(1259,7674638264415529607304),(1260,1720444884228038750),(1262,117658348609669),(1263,846771848238760081),(1264,132506252460237),(1266,1013430327178879174),(1267,972895730301067411),(1269,139101979844796),(1270,109960826789897),(1272,1148555359033999519),(1273,1747442840008957956),(1276,123709353959569),(1277,959370085260206213),(1278,628946084324707153309777379487),(1279,123709555318985),(1280,139104999669869),(1282,123709756735703),(1283,71937838568131166416920721),(1284,544992735355519031),(1285,207264250781718),(1286,75564874335441879278280861),(1287,846779544954445972),(1288,123158187737117),(1289,138552693194873),(1290,16913170553),(1292,1013431976244928713),(1293,1044962122310688903),(1294,140203706310846),(1296,12101573076290862874641),(1297,8191286718314182787217),(1301,549700692145365843257385468049),(1302,515043811359123902082040602744),(1303,1139543211977023664),(1304,70126220906302428157116551),(1305,111225861386506744800010288),(1306,1080943079768596521),(1308,9408924972108614082722),(1309,792725353370058887),(1311,1139516821281816738),(1313,8855301925678172479529),(1315,1080973869852729385),(1316,138004548583588),(1318,9408924967159402348703),(1320,1139531116677685405),(1322,968373436358566035),(1323,869296994543140880),(1324,1540287703248609299),(1325,846776247694557221),(1326,8301967182756440096913),(1329,1004404982089474194),(1330,14093884489946423025695),(1331,972894631594729629),(1332,9408812373322977894601),(1333,1004420928095117432),(1334,4685981958108659130390),(1337,7674750854955835465861),(1338,6494033123002691993736),(1341,170432825581599),(1342,1860056472676524126),(1343,118761551708181),(1344,106115489988671),(1345,968361341193584760),(1346,1396185707433091110),(1347,1040453574143418569),(1349,1139542110049312935),(1350,869298644079050780),(1351,18858582120),(1352,9298163434072474353694),(1353,9408924972660920287408),(1354,544992733207773206),(1355,475422778704764485921533329460),(1357,127007888842916),(1358,1139516820744863892),(1362,118211795779732),(1363,12101532530700077023273),(1367,76170185763930494244798588),(1368,1261055728110698504),(1369,31433842382078812067364872),(1372,968391031027835037),(1374,62568921720526025079791752),(1376,524943402037294886083166781524),(1378,8892375605650314944687),(1379,999917329072046230),(1380,9335115446478148223133),(1381,65289927277984856847450232),(1382,67103426624814251014062222),(1383,810733704968315012),(1385,1085473625820594321),(1387,999917878961037335),(1389,1400689309610598431),(1390,132506252337311),(1391,9372080983420290474079),(1396,8523368657784918950023),(1397,959366236432547868),(1398,188022797295635),(1399,8892267488467496321164),(1400,1017926228882333860),(1401,7859209291242790887558),(1402,968391031363379333),(1403,70126220951332925597876358),(1404,8560262142083443769477),(1406,9408965509455546138830),(1407,923341288241266833),(1409,7674638264415529607308),(1410,8892267488468435869836),(1411,6493970066010503446663),(1413,1144046262788169902),(1415,170428664832031),(1416,1139529467276435661),(1417,936845489248256133),(1418,1076488417469587590),(1420,12987016787982040137801),(1423,1035950524204638342),(1424,1040455772629491847),(1425,170437120548886),(1426,64383048432322900221247622),(1427,120410819035284),(1429,1085495068713197741),(1433,129757943226564),(1435,972895731307823254),(1436,123709353959572),(1438,140204712665245),(1439,38387564200843729929895953),(1440,123709488275604),(1441,227054990180374),(1442,1148539963522293935),(1443,1035925232349929606),(1444,31435871731116695655464968),(1445,1396163716931960851),(1447,7969961830873688367239),(1448,188022327394359),(1449,118761551708293),(1450,227059285286982),(1451,123709488275652),(1452,3800421132488084480022),(1453,65894242622850078675615876),(1455,1135039063399170237),(1456,9408663734191356371094),(1457,972894630990553221),(1458,65289853509024612403519621),(1459,923324245609709713),(1460,111225344864159681416273961),(1461,132506252460177),(1462,869294244422172820),(1464,1085494518957596873),(1465,8301967182757513912470),(1466,1148555360108077278),(1468,1148548761964372158),(1469,1148550411231813822),(1470,1720444884026400823),(1471,1148557008301646014),(1472,1144046262788145329),(1473,139104060186781),(1474,139104999710877),(1477,1148548761964232863),(1479,153941627289608),(1481,170434436251703),(1482,1085494517682479270),(1483,1139538264241643693),(1484,139104999809212),(1485,887312491222302853),(1487,972895731106570390),(1488,16980222140),(1489,14093884491596093202487),(1490,999917878962176135),(1491,8523395679382683246727),(1492,1139543212446990500),(1496,118211795853513),(1497,8191322758109539254407),(1499,72846340893922941463986312),(1500,27649843304),(1503,8892253978219175354504),(1504,140202833739935),(1505,139104395632797),(1509,1148557008704381135),(1513,206716307120201),(1516,1013429776953188487),(1517,1080990362527146057),(1518,76473450497756142067163220),(1519,463918595274367017),(1520,227054990114871),(1521,8191250689517163823239),(1522,1540300898059345942),(1525,138552827387990),(1526,118761685950597),(1529,12618586375094706823190),(1530,999917878961578119),(1534,124808865546388),(1536,262470492037476332790507159556),(1537,4464607518978239553577),(1538,76473450488741795987046484),(1540,99139185734528572896911368),(1541,130303739011220),(1544,8560329705974398238855),(1546,77078245444448234050519202),(1547,8264965591174996852832),(1548,959382182505652357),(1549,1022421581635739802),(1551,963883583378350217),(1553,1071984270166999175),(1558,1071984270166999111),(1561,10920940906132697063460),(1563,7859249834636969582728),(1564,1035941177416278159),(1565,810742502202318997),(1567,1013428127954239647),(1568,1720444884026400827),(1571,119989097659022580941733892),(1572,1013431976312078481),(1573,1148557008100139191),(1575,631418941572030871145016451222),(1577,440756830163169145189180882972),(1578,1148550411231420561),(1579,1017930627264356516),(1586,1139534963693428900),(1591,1135013221117165622),(1593,89464532510089730620424200),(1594,59847953106111429574983815),(1595,140203907670214),(1600,1139543210366369956),(1601,628946084029563747881694118054),(1604,1035923583082487951),(1608,1008906928287907892),(1610,139104395755689),(1611,10330568534580795875348),(1612,132506990731460),(1618,1135026966690889852),(1619,9298172442926567202940),(1624,132504305901737),(1625,981897982156013608),(1626,111225344864159681416372293),(1629,59243416400319521383055493),(1631,127006747828393),(1632,6494042131301458346120),(1633,1085469776657326242),(1635,76470978287233507569860753),(1637,860288145685758111),(1638,1135013217291386932),(1643,1139548156826337442),(1644,71637415024765417651994760),(1646,9298172442926566744188),(1647,76470978332271153245298836),(1649,1008912431550562358),(1651,1720444884227702831),(1655,8892199942722309013666),(1656,824246153117728888),(1657,76775645027646455489609894),(1658,85769960726549),(1662,8892375605650314879142),(1663,1013429776952729720),(1664,202865734369302),(1666,1013432525396369528),(1667,130307229204685),(1669,1148540514217484408),(1670,9664659553),(1671,38387564205347329960124424),(1674,10469965889),(1675,12886179960),(1679,70126220825229387655159983),(1687,132504910110884),(1688,1148541615004549240),(1690,9664659521),(1691,5866771765802279403640),(1692,13577744987886713684072),(1693,9298240007364928577684),(1694,67704531911908040614010953),(1696,6752310067929776644246),(1697,711638568166678583),(1698,132506252411085),(1699,140202833805471),(1700,8560226109437797523465),(1710,1148557006153965730),(1711,9408979025751449280674),(1714,41543060570417834259477853543242899606),(1720,6862963503626974257287),(1722,8892267488468435869832),(1724,1044959371854258309),(1728,9335137979321101549730),(1737,123155772080193),(1738,123157382438964),(1741,572010484828979255),(1743,10604183581),(1744,139104060399804),(1745,67102135271651103913197710),(1748,8523220018653901873302),(1750,123709488275589),(1751,111225861422538290866479152),(1756,8781695141208057848015),(1759,70125372315538792245166215),(1761,1130507972356915350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611507 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x762116c1c315e1 0x14b42d18925014a 0x151c085829103d2 0x8441ea8005018e) (w 0x13fc1be822d01fe 0x97c2d5422f858a 0x49411085508477 0x332c17b803b0582)) (q (w 0x7140ec82ad0436 0x2f407f822f06ce 0x740858291058a 0x13fc1be822d0146) (w 0x29415386788077 0x8442d185e7124a 0x157a05ec10b0522 0xaa428783f307f6))) (q (q (w 0x45c0218049058a 0x2f42b080771702 0x3cc1eb81e90a5a 0x151c085803b01ea) (w 0xf540518005018e 0x13fc1be822d07b2 0x2f60db88268077 0x49600a86010539)) (q (w 0x2da421184f91125 0x1b8c3ed88b310c6 0x180c0dbc5dd0dea 0x7662ee86ed0e0e) (w 0x7640cd84f9111d 0x49420b8597081a 0xa4418b82c5017a 0xec2a3854b0a5e)))) (q (q (q (w 0x13fc0f4852d0b06 0x31c2a4801d000a 0x76419081b2817b 0x168c5858417036e) (w 0x1cda092c583017e 0x3cc0d9c1930316 0x494105821101fe 0x14b42a585470a5e)) (q (w 0x152400e800509fe 0x2f416280a5018e 0x20aa092c29103d2 0x209c3b18765028a) (w 0x31c00e852f024a 0xa4405e82c5014a 0x165c3008014803b 0x140f4852d003a))) (q (q (w 0x7627f82910076 0xab42bd82f901fd 0x7140ab8227058a 0xec00e84a701ea) (w 0x31c2a3829109fe 0x174c437401d8146 0x31c2a3801d0077 0xbdc18480768147)) (q (w 0x2f600e8a14814b 0x1f2a07fc5d110c1 0x46c42a41258ba6 0x4a40c580650ed6) (w 0x177437c864701f6 0x3a407784a6828b 0x70c2e28d64836f 0x29409782ad01a2))))) (q (q (q (q (w 0x21c2068c10b0522 0x34417d419d833a 0xb1405e801d033a 0x7a41c782fa81a3) (w 0x151c0e281c3094e 0x345a0cec2c5018e 0x3440ce82ad014a 0x29616280bd0522)) (q (w 0x223c03e81711891 0x33c40cb819b0e62 0x345c0c587790236 0x2f41628827003a) (w 0xc0c28740a5814a 0x1242d580b30aca 0x14b40db85830086 0x72420e81ad0eaa))) (q (q (w 0x109461981930e62 0x1a743718773139a 0x3ec09486430cb6 0x194457825f09fe) (w 0x346069885f0fae 0xf5405b83850205 0xe3c2d18b0b0106 0x7a4049852d16c2)) (q (w 0x1d546d480ef036e 0x62c0c987310ef2 0x209c05280d1032e 0x14bc14884ff017a) (w 0x31c2a585470a92 0x296162801d000a 0x168c2bd83d51045 0x62c3bc8b61071e)))) (q (q (q (w 0xa44161824d061a 0x6dc0ce81e90a5a 0x1de43aa8a5501de 0x1427f818b0326) (w 0x220416288270a8e 0x7443880a500ba 0x67205ec0c70a92 0x178c15685cf08ba)) (q (w 0x2f401f807705f2 0x174440829109fe 0x2f6052801d10e2 0x220405e811b017d) (w 0x74438882700ba 0x84a05ec0a5058a 0x50c287857b1212 0xab40db8037057e))) (q (q (w 0xb04296859b1292 0x46c25381c508be 0xa4427f81cf023a 0x1406385470216) (w 0x1742db4037814a 0x191c07d81450252 0x296a068c5dd0df2 0x1d3412f879f061a)) (q (w 0x17406f887f10aa 0xc3456040df81a6 0x1c9c3b6874b022e 0x21bc3b9818b0326) (w 0x34406980df10a6 0x1a7c37c865f0522 0x177437a86e30dee 0x1f2c02e87cc81a3)))))) (q (q (q (q (q (w 0x3463b180d101bf 0x151c2a4852f006e 0xb1400e80c70a96 0x34201bc0bd014a) (w 0x15242978037022a 0x74063854b0a8e 0xde05e80a5058a 0x36a45b089fd0a59)) (q (w 0x1db4433841d0392 0x62c0cd8425139e 0x214c437806504be 0x197c148849b0ba6) (w 0x177437a86e30df2 0x8b2068c0df0ec6 0x1dc00c830b13d6 0x124424f85e309a2))) (q (q (w 0x73c22e89e70b9e 0xb1405e803701a2 0x151c2a58005003a 0x294063852f0a92) (w 0xb0a06fc4ff0522 0x129c0f4852d053a 0xdc06881cf08be 0x1400e82c5017a)) (q (w 0x14bc2a485470a96 0x13fc14880a5018e 0x70c632410381be 0x20ac11d88b2828b) (w 0x17d42b281250c06 0x166c1618949062e 0x42c14885830a3e 0x1bb438384910b8a)))) (q (q (q (w 0x13442ee86f50dc6 0x29401b80d10206 0x15242a3801d058a 0x152c297800509fe) (w 0x290a0cec0bd018e 0x7664f681f7146a 0x2d604d84350169 0x7643e181970e31)) (q (w 0xa41738143016a 0x1dc14481b7005e 0x7142bd82ad057a 0x7a44a484a70bea) (w 0x67429681c903ca 0x17142ee86f90cbe 0x73c08584d10922 0xb1405e803701a2))) (q (q (w 0x151c2a58005003a 0x294063852f0a92 0x40c06f84ff0522 0x14b40f28cd68053) (w 0xa424f891b0f2a 0xdc068810b0206 0x1400e82c5017a 0x14bc2a485470a96)) (q (w 0xa627f80a5018e 0x7a4296860d0585 0x73c271845f094e 0xb1405e803701a2) (w 0x151c2a58005003a 0x294063852f0a92 0xa406f84ff0522 0x117c07c803e80ef))))) (q (q (q (q (w 0x2dfc5e58919124a 0x177c03b848f093e 0x3440e780df0052 0xb1405280bd006e) (w 0x152c0858005003a 0x31c29785490a8e 0x1422002c4ff0522 0x1304440401d8cda)) (q (w 0x174440402990e2 0x176c438403790e2 0xb0c14882d080ef 0x2d61bb81de814b) (w 0xc3456e891d10d9 0x1db40c983910e96 0x15402e80231272 0x1e6c6c083e6817b))) (q (q (w 0x8c02e80550602 0x133460285f2818f 0x21d42ef8bcb0c1e 0x2f740638819017a) (w 0x2f6011805d00aa 0x1acc14582411599 0x1e9c1f68790818f 0x174c19885fd1216)) (q (w 0x1b241f687a881a3 0x4c00680170b6a 0x37e098817e8027 0x23e207cc5d30981) (w 0x133427b410389aa 0x4e614d81388287 0x6d20cec4991201 0x15343c641b588b6)))) (q (q (q (w 0x3f622a80fc83b3 0x18aa09dc4e30275 0x14ec3fe41df886a 0x7a6299833283cb) (w 0x2d22108c53b0f6d 0x1504083421b8a66 0x8860f78772820f 0x89e43085371135)) (q (w 0x8be3ec853f1161 0x8ee45885311135 0x25ea120c45309e9 0x179446d424d86ea) (w 0x9a626784f884bb 0x170c35f823d0a4d 0x218429e88b08517 0xa6e00784a68533))) (q (q (w 0x1f62152c133025e 0x1f2a153c8610a86 0x5a2158c8690a72 0x4403a42bd861a) (w 0x2141b7400b8016 0xb662698ba485a3 0x2bba170c4d509ed 0x8c43442e78896)) (q (w 0x28140ef42e980ba 0xba444c42ed89fa 0x1b143f642ef90f2 0xbbc2e985d510d2) (w 0x8c3e542ef9132 0xc745ac42fb8fb2 0xc4e2cc86be8617 0xae64e786730571))))))) (q (q (q (q (q (q (w 0x28ca0b7c72d02dd 0xe0c07e43218a6a 0x154c43e82ce81fb 0x24d462b82ad0a1e) (w 0x23a40e285cd0b92 0x1cbc3dc86af15e6 0x115c4d6433386ee 0x155c4a987d886a7)) (q (w 0x144c39183d10476 0xd4c65383770932 0xd7645a85d310e6 0xccc1b7c5d50fe9) (w 0xd7402383ad07aa 0x21cc24c82af0a26 0xe1c44188b50ba6 0x1f640e88a948667))) (q (q (w 0x329c1e3852f0aae 0x1264199837706a6 0x42445a85d310e6 0x66439943339106) (w 0x42425d810486bb 0x179409980c4820b 0x17942708612818b 0x1abc23d81c6871f)) (q (w 0x76405a8a9b00de 0x226c11782a706ee 0x2c9a1d6c7d90a72 0xf461bb87b915e6) (w 0xf440e380350f0d 0xf2c1cb8ca508ae 0x2d412681d9075a 0x226c2978a9b06ee)))) (q (q (q (w 0x8bc15384490a72 0x22420ecca130fb2 0x76439984450332 0x12f21d6c22f054e) (w 0x84c65282970bd2 0x13fc3dc8ac516e2 0xd7205ac24d016a 0x1f1465241d983b2)) (q (w 0x76444883530932 0x21cc1bb824d075a 0xa9c117852f01f2 0x7663ec85391136) (w 0x13fc47f80b50ced 0x14bc14bca130736 0x14e444d81d91106 0x766153822f0fb2))) (q (q (w 0x169405180b50c99 0xf2c02b864e8147 0x15e5ca842f0392 0xd4c448870d1771) (w 0x6b40848057194a 0x21cc54d8377049a 0x203c14b888301f2 0x1f6463b88b90146)) (q (w 0xf441b7405783b2 0x3e4439824d194a 0xe6c1cb839f1106 0x2c9461d405780ae) (w 0x12c41b740a38f0e 0x142411580a308b2 0x3e44398a9b06ee 0x1ee41cd839f1106))))) (q (q (q (q (w 0x1422051c05709fe 0x2bda05ac37519b2 0x2244214873300d2 0x18ec2b280b50932) (w 0xddc0d68509128e 0x142e988731536 0x15c45880a306de 0x15e0ec87d909fe)) (q (w 0x22e43bd8adf1179 0x13743d685f28147 0x2cf43c28d5f0cea 0x1fd401087f70bbe) (w 0x4f205ac64d12ca 0xdfc23a422b88ee 0x93622084fc845f 0x2a9a14bc27f0775))) (q (q (w 0x20c4d342a78a86 0xeb622584f486df 0x1f9c010813d0fe5 0x25dc48340218c0e) (w 0x843fb878509a6 0x1fcc09e87f31b2a 0x4f611587f28043 0x1fa2039c44900e5)) (q (w 0x843ef813d016a 0x21405b40218fe6 0x4f626d8810816b 0x16a42d78219013d) (w 0x8664a686ec813f 0x2192115c4151871 0x259c51743bb8ba6 0xf966ae884487a3)))) (q (q (q (w 0x82178c2f10041 0xc0401043e78596 0x10060768aae87db 0x5202bc54900ad) (w 0x22420b0c1b502c2 0xd744484415832a 0x105e0e8894c86bb 0x20ec02b88831136)) (q (w 0x1bb43ec806510c2 0x2d2c00f8006884b 0x197c33e81d103aa 0x15c4e38860800f) (w 0x11dc55880071136 0x191c458884b08c6 0x109437b869f0df2 0x1f640ec85dd053e))) (q (q (w 0x31bc3ab80f31122 0x20fc1b58ab8800f 0x1c441883b10c2 0x22c43ab80f3084a) (w 0x7642ee86f70d3e 0x99a003cc6f1122 0x2b4c003401f950a 0x28a003ca8d06ba)) (q (w 0x28e3dc833111de 0x75627f85471655 0x28c0cc89df0e65 0x1c2ee86ed0e0e) (w 0x2a340ec8c6f1122 0x220a003c75701e6 0x1b142ee8317077a 0x13e43f186ae8147)))))) (q (q (q (q (q (w 0x166c1284135826a 0x21404a801503ce 0x8840ab87330d5e 0x1be432f87d909fe) (w 0x1bd437186f70d3e 0x4cc35a81d90bba 0x5a43c188b102ca 0x2434120409581e6)) (q (w 0x84a120c499194e 0x1ccc041884d012a 0x22c4536889b0442 0x28c08481690f72) (w 0x1bdc34f86f90cbe 0x7642ee86f50dc6 0x4cc12088610262 0x220c4de877b02ca))) (q (q (w 0x3cc3ec8c6f0d8a 0x33bc5468757000e 0x1ee44de877b0262 0x1b1444180f302ca) (w 0x2a343ab80070146 0x252a04acc6f03b2 0x4d2120c4db168a 0x27ec042884d015e)) (q (w 0x9043bd81890e66 0x25445c835b0446 0x3cc0b481650f72 0x2a343ab80070146) (w 0x2812003cc6f03b2 0x15c43040958926 0x2184199841480af 0x1dea051c88317be)))) (q (q (q (w 0x2f4a09ac007030a 0x260408488b11416 0x329422084f9096e 0x906051889b1106) (w 0x4d4133c4d903f9 0xcce00381910e66 0xd7617e827b06b5 0xee21dec5e50c25)) (q (w 0x191c34f8c970c5e 0x177403286f90dee 0x115c26784f9083a 0x220c09a83330482) (w 0x1ccc3ec8c6f03b2 0xb5a120c0070322 0x90402b42d7864a 0x31bc00380a31136))) (q (q (w 0x15e00384150fb2 0x3f2051c4d51331 0x44c08c86af0802 0x4d402b84150146) (w 0x2c12003c8b5000e 0x15e04c817f02ba 0x28e179826f1981 0x3f621a87090171)) (q (w 0x213413d88ef01bd 0x4d6002802081bf 0x57643d8b530d59 0x129a120c4dd105d) (w 0x12e213dc0f101d6 0x2b6c53d433390a2 0x8c02e886e8773 0xf1a067c87f019e))))) (q (q (q (q (w 0x33c45743c78732 0x33c203803a819f 0x82067c8af10ba 0x17540104415858a) (w 0x28a162c2c5084b 0x1d2a051c06f00fa 0x126448644298ba6 0x117e2e9886888a7)) (q (w 0x9c413e82f3141d 0xbce2e9886684fb 0x21e2230c5d11121 0x1dd443b42e985d2) (w 0x11ee028818088d7 0x4b223fc40d0899 0x62c3b8412d89c2 0xe061c0800e890f))) (q (q (w 0x47a1dec4cd0779 0x1c2245c9fb0d6a 0x11fa250c2611066 0x1a4c08f447f87ea) (w 0x464574411f96c6 0x1d2c02e874c8953 0x12d64b98168895b 0x12e63a580ef117d)) (q (w 0x12f614a80ed0559 0x2df2260c22f001d 0x165c5bc44dd8e0e 0x165c20488c089c3) (w 0x13d650d8a3089e3 0x147604c834b02fd 0x14744a5897301b1 0x1d9a06cc0e9025e)))) (q (q (q (w 0x147621c842d17b2 0xe7e1cf8a1b0799 0x195228fc00f16b5 0x23a234c5cd08d2) (w 0x23e05c80b30446 0x88e00c80150535 0xa940b1807d089d 0x66c42b429b8012)) (q (w 0x14861548714854b 0x148e40c805d1035 0x29ea28fc0150a3d 0x88a294c70f0cfa) (w 0x46435645358872 0x62c3e1454d8226 0x30c23745518ebe 0xbfc01040c38bc2))) (q (q (w 0xb7616e85ea8abf 0x28321bcc81306f1 0xbfe17f8293065e 0x24fa294c52914c9) (w 0x138e27188c30826 0x115427188cd12ed 0x1f5c3c080230f9a 0x17443eb44e38356)) (q (w 0x15f62e987d68ac3 0x16ce3e685d105f5 0x1f5c39e8b3d0355 0x139c08989888357) (w 0x3c403045b5867a 0x1f6c0ca81aa8b6f 0x16ee00184248357 0x17442f4c5d305f5)))))))) (q (q (q (q (q (q (q (w 0xaec24e45eb8f9a 0x28ec24542bb88de 0x13a451145f5810a 0x18062e2847089d3) (w 0x1f3c3eb84930b65 0x138c2be87cb0356 0x1f6c3eb857d0f96 0xbec20387cc8357)) (q (w 0x138e23187d70ac2 0x26722b0c1950f9d 0x11c1d5457d85aa 0x8ac04189a50162) (w 0xeae5798424808f 0x1bb22d9c6f717a5 0x1b1401044dd89ba 0x181e07980208c07))) (q (q (w 0x82304c4e71499 0x3cc25a4295852a 0xd6c69c886e81e7 0x17fc23580bd09f6) (w 0xad45f284b7062e 0xebc24d810908fa 0x1be433e85d308ee 0x1bd437186ed118a)) (q (w 0x8c32683010bba 0x12d40018874896b 0x12d62e980230c9a 0x1d1227dc2cb0849) (w 0x11dc01184b5000a 0x8c180864c800b 0x18366c088528c17 0x1e6c306800500a9)))) (q (q (q (w 0x1630585d30046 0x182e0e882190bb9 0x14de1c585371411 0x1c34235879b07a1) (w 0x17423b85dd0dda 0x17a4165864c8c1b 0x17b4306886f14da 0x17a602e88690212)) (q (w 0x148c5be85150431 0x282437687070bd2 0x17443484770bba 0x140417c84248433) (w 0x12042358a2f1986 0x13ec29142f988ee 0x14c4158886f05f2 0x1e6c23b88690432))) (q (q (w 0xc143e5421980ba 0x1e6c18082cb1b02 0xac610c805500ba 0x77425681b719bd) (w 0x14fc17d819303c2 0x160c05e852b10de 0x2d445be846b070e 0x25643878b9705d6)) (q (w 0xad433d867d09fe 0x14bc1588523063a 0x4243cd84770bda 0x15402e89bd0eda) (w 0x28437642b18432 0x178c50042cb8bba 0x347c2c182130b56 0x21b412983970a4a))))) (q (q (q (q (w 0xc5c235839106b6 0x2f843868951172e 0x1db43cd854909fe 0x1bd437186ed137a) (w 0xb2c3b183010bba 0x15423b82b100ba 0x1443740558432 0xac4165876300aa)) (q (w 0x1602e84770432 0x24740428b0512a9 0x112c56e826910da 0x192c0db40558f36) (w 0xd146658cc70106 0x125c43280051002 0x77c27c42198f36 0x23ea0efc4d514a2))) (q (q (w 0x77c24d42b18882 0xbae0db8ac08597 0x45c52e83730445 0x21c410c80051002) (w 0x24c165844705a2 0x21d40ef886505d6 0x154010830d11e2 0x135424d40558cde)) (q (w 0xac427e41df89f2 0x15427b8055099e 0x866184802080ab 0x820e0c1c10041) (w 0xbf401041b98372 0xab615680208597 0x8207bc29f01ed 0x3a401040ef81de)))) (q (q (q (w 0x3b6076802081d3 0x8207ac0f50041 0xb1c01042a98552 0xa461488020858f) (w 0x82149c2930041 0x6f401042eb85ee 0x70e0e18020837b 0xb320e2c1c50041)) (q (w 0xa7c0e342cd853e 0xbde1868020838f 0x8217cc9190041 0xa7c17142fb92e6) (w 0xbf64a4802085c7 0x82180c29f0629 0x2954010430594ce 0xc3620180208613))) (q (q (w 0x8218acab90041 0x23a401042398472 0xe001802086e7 0x821cbca8d0041) (w 0x2a2c0104403953a 0x13ee5758020884b 0x82280c7b30041 0x2454010451596da)) (q (w 0x17a641c80208a47 0x82306c29f12dd 0x2f0c010462995ea 0x18be4d580208c57) (w 0x8231dc9330041 0x3064010463d95e6 0x193e67180208c9b 0x82328ccbf0041)))))) (q (q (q (q (q (w 0x2e5c01046539296 0x198e6bc80208cab 0x8202fc29f00bd 0xa7c2c9446788ce) (w 0x199614f884e8b27 0x2b3a0abc1570041 0x21ec010466f853e 0x19ce39780208ce3)) (q (w 0x82275c4eb0041 0x8b401044b18962 0xfe01f8020845b 0xada0dbc1b70041) (w 0x514010429f853e 0xade15e8020828b 0x820aec15d0041 0x12f401042bd86ba))) (q (q (w 0x1006200802086bb 0x8225cc4b90041 0x1c5c0104007800e 0x7560ea8020897b) (w 0x8206cc0d90041 0x1484010446988d2 0xbfe17f80208a43 0xab2010c0f30041)) (q (w 0xb7c05b8229052a 0x26c0bd835711de 0x44436440f394ba 0x12f45f542df822e) (w 0x524531882e8ceb 0x19e62bc88e08cef 0x128e00a800f0945 0x1a16011805d0ed9)))) (q (q (q (w 0x1a1e3b6805d0edd 0x1a460348b651091 0x194a216c42d0a69 0x2ca29ac2fb13be) (w 0x4bc1eb46a380de 0x6040be87470126 0xd2467880c509d2 0xbac15646a98216)) (q (w 0x61c17846b38526 0x3045d286e8830f 0x134c22a8dad08de 0x1d5235fc493102a) (w 0x125453446c3832a 0x1442946c588aa 0x1b6609784a68da7 0x21d2379c05f0005))) (q (q (w 0x12d442986f3000a 0x21a405e88708de7 0x1f2c02f83e6817b 0x21c405e886f0a7e) (w 0x21c443486f310d2 0x3341b640bd90ca 0x11dc3ba80230e8a 0x220c081880e8de7)) (q (w 0x1bee43988910ef6 0x20643b2810306d9 0x15fc4014701819a 0x20122bfc7011002) (w 0x1bec2bf881d058a 0x1e2ea80068aff 0x15fc379882910e6 0x1bcc40788290592))))) (q (q (q (q (w 0xcac19385d30afe 0x210c336431f863e 0x11542498b57173e 0x115424989948657) (w 0x2e942ea815c8aff 0x209c22a84930afe 0x1bce1ff81a28aff 0x8343988a5714e9)) (q (w 0x6be0d78c72841b 0xdd42b885530a11 0x155c0de851086eb 0x1c060cc87288df7) (w 0x504440867510fd 0x116433080f68283 0xddc23684750b92 0x2edc00a46618aa6))) (q (q (w 0x18341b3837500d6 0x26a434985c908ae 0x154c1bb810b08da 0x10bc1e343758cc2) (w 0xd9c23643c7802a 0xddc1ba86730216 0xf1c21d821c885f 0x198c2e48372843b)) (q (w 0xddc10e842e86e7 0x8762a9837506e6 0x1d521b9c5d1101d 0x199c10e42a38546) (w 0x1744399421d86ee 0xf1e224819906eb 0x12541e380230e01 0x1bea1e3c449043a)))) (q (q (q (w 0x115c28f442f8baa 0x11ac230443b88b2 0x12641e38449892a 0x126422443c7843a) (w 0x1ac6df4449843a 0x147e028855a88af 0x156e2b981c30a21 0x26320f3c1e719f9)) (q (w 0x12ec2b785d103b2 0x15bc5f541d98892 0x2faa25dc21d092a 0x15bc10e849503b2) (w 0x12041f3882883b3 0x17442ea86511136 0xddc2b781d90976 0xddc21781d98892))) (q (q (w 0x7d46a4851a885f 0x1be4376865f0d9e 0x21e429c81d10bba 0x14e430541f58f9a) (w 0x12042e8889a8903 0x10bc0fa802309c6 0x76464c8511035a 0x87424a855306ee)) (q (w 0x1c4c541d9878e 0x1e01184490ba2 0x76444288f317d5 0x1c0fac21d092a) (w 0x10be2c88a1c800f 0x2c7c3c582030795 0xf1c22b821d092a 0x80e1bb80070aa6))))))) (q (q (q (q (q (q (w 0x1cc20d824b014d 0x80c1bb855308ae 0x16441e3821d077e 0x1c658810b0686) (w 0x204c1e5407386ee 0x125422b842f00e6 0x170c00383c7043a 0x1ce2a9837709fe)) (q (w 0x8c1a1818d034d 0x69c0c68448814f 0x34bc03984b3071e 0x32c40fa80a70046) (w 0x42c1bb8449000e 0x29e2ea81bc80e7 0x7643c9800700e6 0x24d2039c1f50046))) (q (q (w 0x1cc0038553014e 0x200c0118372800f 0x1e10e8007092a 0x162039c5d11315) (w 0x72428c81f30b06 0x1dbc16f8ccb014a 0x1bb40c7865f0d9e 0x1f3429c85dd0df2)) (q (w 0xdb417481ad038a 0x1cc2b78c810046 0x1c09a82c5058e 0xf1c24a810b08c6) (w 0x17542ad821d0892 0x1de2003c3770aa6 0x1c39a4059831a 0x209a039c21d0932)))) (q (q (q (w 0x105434440a5882a 0x8740038499111e 0x22dc1988688814f 0xf3a0c7c3171b36) (w 0x76610e80070932 0x157c0cc8ad30e61 0x76441381950eaa 0x156c053880d031e)) (q (w 0x125444083770aa6 0x8740038499111e 0x325401c40a78216 0x7666a188b6831f) (w 0xddc039818f0d35 0x1e05380070aa6 0x65c44789f90e61 0x20d2039c8270336))) (q (q (w 0x1a441e440a781d6 0x26c51680df0822 0xb4421d40eb8862 0x29c075846d023e) (w 0x1c45783770216 0x1de40cc873100e6 0x1e3c0ca8755031a 0x41454d8898814f)) (q (w 0x1c45787d7038e 0x29c24a88810f1e 0x2c40af835a81d7 0x45c40680eb0502) (w 0x23bc45b81790c0e 0x8344bc81330f0e 0xb4403482230876 0x1c08580090126))))) (q (q (q (q (w 0x1de40cc873100e6 0x1e3c0ca8755031a 0x129c051848a8013 0x22dc082880c8147) (w 0x1f5c68581171132 0x30dc06f83930a92 0x10c41cc8a2d0796 0x24c16880690012)) (q (w 0x22bc1bb810b0146 0x6643988073000e 0x6543aa818d0ef2 0x29c24a88810f1e) (w 0x1ce20a880c8013 0x6543aa84190011 0x2bb431340098f1e 0x18a407684a68147))) (q (q (w 0x1a6a053c0071076 0x10ac30340eb8af2 0x32ca082c5c50576 0x47e4ce857d1302) (w 0x2d4c23780c10dd1 0x47c42181b50996 0x11542038781078a 0xeb422140c18926)) (q (w 0x3d20f9ca7f023f 0x454352822f0baa 0x32cc45e87c1023a 0x135426887db0ebe) (w 0x1c1c24984b709a6 0x7d606085dd0dda 0x29fc2498407023d 0x177437c864701f6)))) (q (q (q (w 0x7d424984550182 0x47c26581f2823f 0x191c249845501f6 0x101c06085dd0df2) (w 0x13444af411f9332 0x47e2498455023e 0x1a9407881850e79 0xeaa0f9cb4f13ce)) (q (w 0x7cc4ec87d1074e 0x124c3c088bd0f82 0x3042ee86ed0e0e 0x124c46f811f0faa) (w 0x18f406181a083e7 0x110411182ab174a 0x11543c08443187e 0x135406984070926))) (q (q (w 0xdac47283b08343 0x3ec247838708da 0x124c22a84d50342 0x15420d0c4070f92) (w 0x6843af81f30356 0x1bdc34f86f90c8e 0x11bc08f80c10bba 0x1c620d0c49308aa)) (q (w 0x2d5c1b58a210c72 0x1a7c08f87d50342 0x1f2406085dd0dee 0x3062f584070926) (w 0xab208fc1c10559 0xc1c4fd41a18386 0x1f642ea863a8357 0x3042b041c18ba2)))))) (q (q (q (q (q (w 0x13ca060c1c10e7a 0x3043eb41c1885a 0x5a2060c7d7024a 0x19aa092c07d01de) (w 0x71420141f38846 0x80e0e282ac83eb 0x17ea106c5e305fd 0x50c0e0421d85ee)) (q (w 0x2e20e0c49709a6 0xd5c1258223086a 0x1e8423385e10af2 0xfb408585230bf6) (w 0x92e3de83d0845f 0x281419b89ff097d 0x134c27942bb892e 0x92e24b84450496))) (q (q (w 0x70612581c10575 0x17443a8023116d 0xd9a125c1c1110a 0x67414f845906f2) (w 0xcec3a38b1108a6 0xc4cb8a3f0286 0x1ed44788499167a 0xeea0a1c5df006e)) (q (w 0x50a0cec46300ba 0x50e0e0824b0b76 0x70624b8a0507c1 0x70209fc45d027d) (w 0x70624b833713fe 0x7040a180050775 0x21020a1c1c1006e 0x7060a1849907da)))) (q (q (q (w 0x92e24c83530cc9 0x28645c282db01ed 0x92c2e284590a3a 0x42c4d683531672) (w 0x3de0a184990382 0x37422880230ea9 0x50e0c8873081bb 0x1de468284f919fe)) (q (w 0xf741ea8755030a 0x1d6c10d41c18baa 0xa3c457841d19fe 0x26f444c87790c82) (w 0x220445b810900be 0x2cf42ea885f0f6a 0xf741ea80f70382 0x175403b87af0926))) (q (q (w 0x92e07b82a08383 0x38c27e848309f1 0x13fc085892f132e 0x24a417181ce8543) (w 0x124c5028664839f 0x247c1c083848577 0x17cc4b3818f0bc2 0xaec297856f0f6a)) (q (w 0x63e07b81c10baa 0x13fc0e782a10e8d 0xabc45785331132 0x70412585d50a5e) (w 0x17c44c418f831e 0x92c45788810a66 0xe20e7c5d5031e 0x73c2978037106e))))) (q (q (q (q (w 0xe60e085d5031e 0x164a0c7c05d10e1 0x170c2e285e10cda 0x63c2b7890f11aa) (w 0x5062d281c10282 0x7040a08837006d 0x16f458a848c8283 0x19bc5888575123e)) (q (w 0xc1c1388747053e 0x243c47a8a0508de 0x1dc6d684550926 0x5040e080f70f6a) (w 0x33fc3ad41418baa 0x12dc31f84f90252 0x22641c5893b1686 0x17c42f88af01ba))) (q (q (w 0x17540a080f70212 0x3765d0830707b2 0x220406e8679116d 0x34042d440dd8baa) (w 0x13e430a841d0b06 0x113c27c418f9a62 0x24ec3bc84b70132 0x167c45b8251030a)) (q (w 0x4244578355031e 0x217c1c5862d0392 0x2f7c06082751132 0x3dc42f87551132) (w 0x1754440805f0072 0xbd42f98565170a 0x88c2f085f7147e 0x50408581c101ba)))) (q (q (q (w 0xe603b81c10576 0xe206ecd070bf5 0x67444040398baa 0xf9c060414180ba) (w 0x219405e8bdf031f 0x2f607b88530072 0x6764298543031d 0x15bc0a4800b045d)) (q (w 0x14543178c0b0bc6 0x1d2c39385230bf6 0xfb43b681850312 0x304032812901a6) (w 0x1284393400b90a6 0x6b420e843510de 0x100c27c8add0aca 0xfb406e886d0bf6))) (q (q (w 0x34c00584d50722 0x214c06080650252 0x2a3c1f38871033a 0xe405e8871033a) (w 0x6742ee400b81ee 0x73e01c84bc8383 0x8be43782210e4d 0x27040bd832f028d)) (q (w 0xac404d8a5d01e6 0x1b8c0e7822f00aa 0x1bdc37a865f0d3e 0x30443681c10df2) (w 0x13541c883e701ba 0x2c07d81010eda 0x1e6c05e8871033a 0xe41f680f710a6))))))))) (q (q (q (q (q (q (q (q (w 0x2f62068db88017 0x37601c83ed1375 0x1364079c5790445 0x23bc1ad87a1018e) (w 0x17ec31d810b01ba 0xf9c29185e107da 0xe41f6890f0072 0x37601c83e6818f)) (q (w 0x18ec3a681850edd 0x7620cec0c70072 0xfb4478819d0046 0x31e00580c70072) (w 0x27ac338816106c5 0x31c5ab8dad0926 0x2c29185c50216 0x1d52005c03907da))) (q (q (w 0x263c4e740c78286 0xbbc07d81d10252 0x1034204852d0922 0x22bc268826109f2) (w 0x15e42e282450446 0x18bc312862b0a8a 0x1ed41f68b8305f2 0x3dc01c885f00ca)) (q (w 0x1cc410280dd0182 0x8c40fa808c81bb 0x33d415b8b8307f6 0xe400580dd01a6) (w 0x37426881fc81bb 0x243c2f080f281bb 0xfb406e85230bf6 0xe600585d30072)))) (q (q (q (w 0x2e01c81410015 0x1c9c0c980550959 0x8c0c581970d0e 0xe6005805d06da) (w 0x25da02ec1090615 0x1ed447085791a62 0x1b4033884881bb 0x78c6a040f38182)) (q (w 0xb1c06040f7823a 0x50e2e988008283 0x200a0cec1bd0181 0x22620dec00b019a) (w 0x7e40e8852f1666 0x17443aa41c183e2 0x76638285ee839f 0x14c51c84090b7d))) (q (q (w 0x14e2a38c770b16 0x241427284df1115 0x219c5d88495014e 0x7c623585d50ba6) (w 0x11545d880c30729 0x24c69b40c3873a 0x339a0fac18102fa 0x14f444c422f863e)) (q (w 0x24c0f642318a66 0x139c13281810416 0x92430842458692 0x1302082c1050042) (w 0x2c42ce806f093a 0x2640eb807d140e 0x2d622080b480df 0x10d4225882f0029))))) (q (q (q (q (w 0x92e24280b90fc6 0x82c12184af1829 0x840b188d90fc6 0x181c00880af0882) (w 0x30542f28014815f 0x2dac14482430836 0x2cc04180850fc6 0x3222057c24b015e)) (q (w 0x60416380b38132 0x1cdc62984db0692 0x17f414882af00f2 0x69a125c1930316) (w 0x2d425141a7927e 0x1de40d384cd09ae 0x7b45a382470492 0x1db205ac291189e))) (q (q (w 0x20c1a385d30042 0x11e40c5875d124a 0x9262e9876c834f 0x2d416181a70ef1) (w 0xa441258c4f08f2 0x2dac41740b58316 0x20c0b38a630292 0x1d7449283410432)) (q (w 0x5260088291189e 0x2be3bc80af0491 0xb0c28f80450096 0x11e43ae80b50292) (w 0x62c1a78291189e 0x219a025c2c70496 0x222c04285d3020a 0x13a41638245111e)))) (q (q (q (w 0x1dc41a48b61025a 0x12c3a787a30e56 0x66c0cb834f0522 0x1ba025c1930316) (w 0x1be1a480ef168a 0x2d632982fb023d 0x174c433817100de 0x1e8c14882c1111e)) (q (w 0x46c60b807d01de 0x1be3a7872b0ee2 0x41637e8c55094d 0x2dec4f0838f001d) (w 0x193424d411f89b6 0x13dc27c843907e2 0x167405a412d801e 0x27c45c585c5025a))) (q (q (w 0x314077800d09b6 0x1c9a006c4db023e 0x3205ac7310ba6 0x45c08881050522) (w 0x64c025806f0236 0xd240cb819b0316 0x128c26b81fc801b 0x3240658b670766)) (q (w 0x3164ee87690242 0x1240288043015d 0xd3c163875d018a 0x58c17586768093) (w 0x3bc269812516d6 0x45408e876900fa 0x1bc00684790092 0x66c0c581930096)))))) (q (q (q (q (q (w 0x73c3ab400d832e 0x1bc0068737080a 0x66c0c581930096 0x66c243400d832e) (w 0x12e0cd8d928093 0x12e2006c1350019 0x1be08b80518ba6 0x1caa057c0450ad5)) (q (w 0x111c14d40c58336 0x2c4c17384350882 0x1f604c80ef00fa 0x3263a680230851) (w 0x3452065c1350ea1 0x2cc0c041058ba2 0x1482059c11b0586 0x17a410785c30ab2))) (q (q (w 0x40c26a82c716d6 0x2cc1488ccb007e 0x1cec14882c709aa 0x1d5c06480790a26) (w 0x34540c9804b020a 0x87203cc1930196 0x181c01f40b38aee 0x1562e980548197)) (q (w 0xf0c05a80830c95 0x170c0db89850ab2 0x70c2bd803f1492 0x2cc06587bb026a) (w 0x65c16382910416 0x15401b403f80f2 0x370c5cc4055816a 0x337c5b981e30446)))) (q (q (q (w 0xbdc02a8607137e 0x1b6202acccb022e 0xadc11c81650062 0x1882059c2f7036e) (w 0x45c02a84d501ee 0x18a02ac2910166 0x6400a836509aa 0x15d431d800f0b0e)) (q (w 0x87456e85c50bc2 0xd3c01f805505f2 0x42c03c8197058e 0x9940418162807f) (w 0x4cc1ef80a901de 0x15626a83090236 0x7d451582190249 0x49405788488153))) (q (q (w 0x34140428b0505f6 0x112c14882c30152 0xdbc0b981668153 0xd1466582fb0106) (w 0x33c405440af8896 0x3412054c0af024a 0x15c04c82e7010a 0x592059c44b05f6)) (q (w 0x2a405ac12f01d2 0x2a639880af0166 0x144037809302f1 0x1be0a581650c0e) (w 0x181c02881590699 0x297400a40518296 0x11cc35540af822e 0x2bc1b183670ba6))))) (q (q (q (q (w 0xa5c0288169010a 0x112c03781330262 0x59a037c0b5024a 0x20c13f816900a2) (w 0x146225806f1996 0xb7400c83670b9d 0x133c04280150966 0x264173807d09b2)) (q (w 0xbec665827300ae 0x15e22582910432 0x1be0bf82bf02f5 0x2a401f805700a1) (w 0x1460068079032e 0xd1466580890041 0x2a4028837480af 0x1fec01f819700f2))) (q (q (w 0x8f41614051807e 0x840b88175016e 0x88c0428b6700ae 0x42c14884f904d2) (w 0x14403c82670c0e 0x133c049806e80af 0xa6c11184a70266 0x27e413380570882)) (q (w 0x14403c86071366 0x1bc049805480af 0x15609984cf1892 0x88c126844103bd) (w 0x1e4133810b00aa 0xf5a02ac05700a2 0x58c09781750d46 0x13e404282d1036e)))) (q (q (q (w 0x111c13482670446 0x144085807900aa 0x1441ba873080a3 0x221a01fc197007e) (w 0x7c44484051826a 0x1565e985d110ae 0x1e42b2821d08c1 0x15e0cd803f111e)) (q (w 0x1b8c02b8daf00a1 0x223412f80550dea 0x3444982c70182 0x1460cd803f111e) (w 0x1acc17d82971079 0x27340d681c9055a 0x1bb432f87070f3e 0x112442b83a30df2))) (q (q (w 0xb1c06082910c0e 0x1e4179888f0f46 0x344498197018a 0x1440cd803f111e) (w 0x1541a888a880ab 0xfc447800d1126 0xaa4663400d8336 0x15dc041827f0466)) (q (w 0xbdc23582650416 0x12dc23087a3111e 0x65c0628079001a 0x1440cd803f111e) (w 0x3409a81da801b 0xb1c0cd803f111e 0x342e880be801b 0x1dbc3018248807f))))))) (q (q (q (q (q (q (w 0x62c01f877b0d0a 0x3402481b3017e 0x30c6d68856801b 0x11545d284890dd2) (w 0x200c0118744807f 0x156085836280a3 0x15e066800b0d99 0x1be35788e7094d)) (q (w 0x1bac03781950035 0x1d1a00dc6af00ae 0xf5c1ef83db0046 0x1baa02bc6af0216) (w 0x6c3568b570336 0x6e02b86c900aa 0x12e202ac4450859 0x65c062405789f6))) (q (q (w 0x1e61ea898080df 0x13c2002c0230009 0x42c258407d8816 0x27604e80fc8133) (w 0x61a00bc01701b1 0x9dc06040a98abe 0x2ce13c80c0815f 0x302062c1b90181)) (q (w 0xa0c06040cb8502 0x3a62aa80c081b3 0x302077c54b0181 0x153c06040f78aae) (w 0x40e16480c081fb 0x302082c2850181 0x9ac060411184da 0x1b603680c0822b)))) (q (q (q (w 0x302033c0670181 0x804060406b80d6 0x47e0ee80c0823b 0x302090c1e10181) (w 0x6fc060412d8376 0x30610380c08267 0x7b20a4c1ef03d5 0x7bc0e3414b83de)) (q (w 0x5c60f782ce82c7 0x1d20b9c1ef0ab1 0x7bc166407583de 0x5ee2d2822082eb) (w 0x6e3e9801b0255 0x3a4095c19d0a19 0x42c1b2852482ff 0x1ac41b484a70b16))) (q (q (w 0xba20c3c4a701fa 0x69e23b8763096a 0x187c16b84a5020d 0x36c0a9814d01aa) (w 0x2242083c2af0056 0x49e09386030846 0xdac2e9831510e5 0x1d5c458853f114a)) (q (w 0x180c50941b39106 0x220c0d984231122 0x22c4322869f192e 0x6ce45885b30eae) (w 0x43641f83e90219 0xe623b803908d5 0x6de1a585990c29 0x2ce05981110425))))) (q (q (q (q (w 0x44643284d50ed9 0x6e62b8837d0a21 0x2d5c42a802301fd 0x170207fc49906fa) (w 0x17540ce41bb81b2 0x3fc2a1852f0372 0x6fc055887e837f 0xdf45ab80ff0a7a)) (q (w 0x15e434d819c8157 0x22bc284850d0a82 0x14bc1ec807909fe 0x1264055885f06fa) (w 0x1cc408285c081ff 0x6fe21f8827032e 0x22bc21f85710376 0x3fc44c82310a76))) (q (q (w 0x126429780ab10be 0x36407485c08157 0x170c2f9869a81ff 0x1cc43ad89d28377) (w 0xf540dd801c838f 0x6ea0e7c3fb07b2 0x47428741bb87f6 0x73c1fd837d0376)) (q (w 0x6ee0e3885e823b 0xdf422080eb07f9 0x40e081880c838f 0x109c44c821b0212) (w 0x73e3ad873110be 0x3fe21f857101fd 0xdf41fe811d031d 0x47467f81ce823b)))) (q (q (q (w 0xdf45ab888107b2 0x47607f88af0932 0x6c22c80ed08e5 0x71c05d806d00ce) (w 0x15e43c181cf0196 0x3fc457811d07e6 0xdf45ab88810932 0x217c5ef807281ff)) (q (w 0xd32039c8990932 0x3ac20a411d84de 0x217c07f8bdf101a 0x2d5c44088990932) (w 0x6b403841c786fa 0x5cc35085110cbe 0x73e39885a50376 0xc601881630829))) (q (q (w 0x57c0ac8c1b19dd 0x143c5fe802f0116 0x812017c32d0062 0x10fc1fe802f0112) (w 0x2ac39881cf115e 0x2f7c406838b0f6a 0x226424c885f01fe 0x71c1be8b571102)) (q (w 0xb0c180814a805f 0x1054337835b053e 0x5cc2e58bfd050e 0x33424c85110a1e) (w 0xc40b180728063 0xff40428087065a 0x71c01784410102 0x1ed407f8bdf101a)))))) (q (q (q (q (q (w 0x217c1be8b571102 0x3452017c8990932 0xdf41fe8031810a 0x1ce220802f104e) (w 0x7e40e9802502dd 0x1aec32c8a59139a 0x2060f280650716 0x268435480f10f39)) (q (w 0xc842c188b709b6 0x21e45788990b56 0x2fa040c93d0101 0x1d5404086e1010e) (w 0x15c4457825f0326 0x2ac23180730aca 0x20340178827108e 0x226424c885f17be))) (q (q (w 0x34d41be8b571102 0x6fa039c02f104e 0x1cc017857101d2 0x65c0188730810f) (w 0x2260a0880c8063 0xc60178031104d 0xff2078ccff1a69 0xbc41380f10062)) (q (w 0x28aa018c3d906fa 0x3fe40684b701f6 0x1b1a0a5c60702d1 0x1ed45a888bb01fe) (w 0x45458140ff8716 0x65c39885d90042 0x1e0c45a8d15017e 0xf6407880310af2)))) (q (q (q (w 0x21c03988270f6a 0x3ac0954021805e 0x761ea80ef003a 0x14b2017c05f0d35) (w 0x2dc60f824f048e 0xc617883590176 0x10605d8041016d 0x1ce30a83130c25)) (q (w 0xdf45ab802f1101 0xdf400e402f8042 0x6a00ec4ff07b2 0x28a043c9b3023a) (w 0x244c1e984b70362 0x343c1bd81810396 0x10c4e78c3305a6 0x23bc1298a57116e))) (q (q (w 0x1040498bc10ad6 0x231432d87310ef2 0xf44138191030a 0x34543aa863f0c86) (w 0x3b43038c970036 0x211c3da88a301a6 0x31a051c10900ca 0xab40b8855f0062)) (q (w 0xc63da84730b9a 0x1de2051c0f50145 0x6440c287310ad6 0x15ac69a8826818f) (w 0x1d540b488d90abe 0x140c00d8a1b018e 0x11cc0188459038a 0xf542bc87830146))))) (q (q (q (q (w 0x22bc42f888107c6 0x2ac00e83d900f2 0x203427f822d0932 0x2d5c010802f026a) (w 0x44f9403186fa 0x288411a8d0f0c46 0x84c45b837b015a 0x2f0446286370d3e)) (q (w 0x1de432b865d05fe 0x109c0c48071104e 0x1e74398819704c2 0x118c1f18607010a) (w 0x22bc42387b51146 0x7403283d900f2 0x8b424c885f0156 0xbc09a880d0212))) (q (q (w 0x143c0d68b571102 0xff403d802109fe 0x2e2000c37d0062 0x13c021852d1702) (w 0x11f41c384b70302 0x13e049810916a2 0x325c03dc155020d 0x1af435d86470dc6)) (q (w 0xf402786c10d72 0x11ca01ec45906ce 0x22dc687803d0552 0x6143bc8bc111de) (w 0x34543aa808b104e 0x1ed445183d50002 0xf6403c88af1102 0x217c055801d00ca)))) (q (q (q (w 0x4d4406822d0932 0xff401784eb16ae 0x8427f80310a1e 0x157c0a5400186fa) (w 0x65c0c888270eaa 0x467f83f50e62 0x2e2000c3d9005e 0x15fc40f401d8086)) (q (w 0x13d457c801a8043 0x152427f83ff081a 0x266a017c39b0346 0xc607784ff0266) (w 0xca408083c10569 0x123c1158180807b 0x4c46b8801a809f 0x1e60be8181025e))) (q (q (w 0xc842d784210ad9 0x2c1a045c5850a76 0x1340c140a380ce 0x4642f38ac7028e) (w 0x2a4419e892b071e 0x44085877b11ee 0x1363368aa48023 0xab2055c16b0c35)) (q (w 0x23dc0e185c70596 0x186c085816b0c12 0x2b643985d50802 0x31e2c8813b0b7d) (w 0x2ea2075c007044d 0x47c67e40f18b86 0x6400d410781fa 0x2002007c00f002a)))))))) (q (q (q (q (q (q (w 0x5640c800b019a 0x6626982d91059 0xa2a08ec5470f8d 0x4ee2c58a9312c6) (w 0x52e44d8bdf101d 0x88a0acc63d08dd 0x3a0afc4e1077a 0x124c17041639a8a)) (q (w 0x1b9404a816282d7 0x11fc05840958926 0x168431a82530172 0x2bc11941638b06) (w 0x142a0b7c12d0106 0x216a096c57b025a 0x17540a0417d83fe 0x62612b83d28307))) (q (q (w 0xab20d1c06d0a99 0x25c11141b18b9a 0x25e02080b9010a 0x25c22084350445) (w 0x2dec1c7800e837f 0x73e04d800e838f 0x5ba0e9c0551325 0x177c17c416f8af6)) (q (w 0x7760cd886683b7 0x63a0efc1930e95 0xfcc22641e18baa 0x20c05d840f0466) (w 0x1a3421f800e83c7 0x134c5ba85c30276 0x46463a41e584ba 0x7ae1d3812100ce)))) (q (q (q (w 0x2d7a0eec5d303b9 0xc40e41ed87ee 0x39e0c680e683df 0x1ca0d0c2190341) (w 0xa4c49b407381a2 0x70c2bd897c81a3 0x127c46b41f185ee 0x20620fac86710a6)) (q (w 0x175443981dd0006 0x77a0eec5d10ba6 0x21cc00a85d503b6 0x7762e885d303ba) (w 0x162c12e811d001d 0x77e08c8bb2823b 0x10341a180af1349 0x2bf4309860f0136))) (q (q (w 0x1b425341f98216 0x2e4c563406780ce 0x7e42ef846083fb 0x1dc4273804b00de) (w 0x19f40cd8805161e 0x1be2d685dd0df2 0x16840b181a30301 0x2094211881f0c2a)) (q (w 0x7f20b1c81d102e 0xc5c1a180af008e 0x39c38f876502c6 0x1b8c0cc897f031a) (w 0x177437c86f50cfa 0x16b4037881d0ff2 0x1be08581dd0bfa 0x1b141208bb10445))))) (q (q (q (q (w 0x1be0c181dd00de 0x3c00d80850145 0x4c4bb41638b6e 0x20a2009c19b08c2) (w 0x175430185d1043e 0x641558413127e 0x77422a806f0926 0x60e2db84a680df)) (q (w 0x29a037c1e100dd 0x1bc24a8ba50baa 0x122a037c1dd08aa 0x31410941a383d6) (w 0x42c076813906ba 0x3140188186818b 0x1240db8ba705fa 0x175403784550bfa))) (q (q (w 0x1c7a09cc10b03ba 0x664129844d0176 0x19341bf8033005a 0x3142b281870b62) (w 0x6dc5d382fd0bf6 0x2074211818d0eca 0x17f409c8817104a 0x17540378a8708aa)) (q (w 0x7742ee86f50dc6 0x66c23040338216 0x2c2019c033076e 0xa34036807f015e) (w 0xd0c089841b030e 0x165c2fe81df02ee 0x1b608583a10922 0xcc2cb86150092)))) (q (q (q (w 0x77422a806f150e 0x1d940c6881c80ff 0x165c30a806d00fe 0x1bc54384550066) (w 0xaaa019c1e103ba 0x115424982d902b2 0x484608406d8216 0x1c8414a818700ff)) (q (w 0x1a34286866d0bca 0x14bc018819d09fe 0x1bc2ea806d0066 0xc60ee84550bfa) (w 0x42c4bb80131051 0x4e2ea818f0ba2 0x179c05980e9018d 0x115400c85910c1e))) (q (q (w 0x660858493080e 0x6408580fd03c9 0x4e0ee80310026 0x4a00cc04700c5) (w 0x34414403182e2 0x1754018810b12ee 0x1d5c09381b28063 0x150c0ee88b1032a)) (q (w 0xf941d186f70d3e 0x2b2019c10b0026 0x118c05580330022 0x17f41f2886103ba) (w 0x333408585d50062 0x42c2ea803107ca 0x12545d280a68023 0x17540ee84550022)))))) (q (q (q (q (q (w 0xd3c0f740118ba2 0x442ea801302e2 0x2072009c01108c2 0x4c2308c4b001a) (w 0x1afa008c0110baa 0x460ee80110216 0x4427384d30091 0x4c07384c88027)) (q (w 0x4426985fd0006 0xc30d88908007 0x175400884e709a6 0x73c05c40038ba2) (w 0x10dc0074011977e 0x4e0828bbf0022 0x26c1b784e51b45 0xc6085811b086e))) (q (q (w 0x170c2ca892f001d 0x2b2a019c5c10b72 0x2ec45a98a6b0186 0x2442f4047892a) (w 0x142a031c2310093 0xc3c0b7406d81de 0x6c01a81e280df 0x59c051812f00ce)) (q (w 0x2bc187820b198e 0x99201ac10b0106 0x42c22d84df0032 0x23542b780328033) (w 0x28e08a8cc08067 0xd6a055c1950e95 0x2af40b140ad8672 0x32c033803511de)))) (q (q (q (w 0x42c18386b514a2 0x6c5cd8aa4806b 0x178401940af84f6 0x23d406c88d501d2) (w 0x115402340338216 0x288c3a340478216 0x294419a811b14d6 0x6c5f18ac68163)) (q (w 0x139c19e85b51506 0x2c066880c8167 0x132c268833e8173 0x209c05c869a8177) (w 0x170c47e800e8187 0x42c2fc8da11592 0x46401a8d0c818b 0x1de402386b5015e))) (q (q (w 0x22bc44c85850a52 0x223c59e88b7060e 0x1de40d18730806b 0x22bc01a818d0332) (w 0x1dc081888f060e 0x1a6a01ac69b0546 0xce39a80350066 0x244201ac2af02e9)) (q (w 0x2140d4808707e6 0xd440680b10bea 0x122c54180930726 0x6643bc87310356) (w 0xcc4478307031a 0xa8c457869b0216 0x223c0cd882700ee 0x42c32080588067))))) (q (q (q (q (w 0x223c01982a30d36 0xce447819b104e 0x84a01ac10b0661 0x42c47740478216) (w 0x21e08582fa810b 0xc32057c10b1241 0x42c42640b18216 0x32e085863c818f)) (q (w 0x337a06cc10b0ca5 0x42c51540e78216 0x40e085864081fb 0xe4a082c10b0d1d) (w 0x42c13e41278216 0x37e08580de8273 0x2a20acc10b0a69 0x42c02940a98216))) (q (q (w 0xfe085803e80a7 0x24aa03cc10b00f1 0x42c09d41638216 0x1ce08580728277) (w 0x2d046d6866f0655 0x9ea085c03300ee 0x124c5a080bb174a 0x176c019887108aa)) (q (w 0x25403b410b8216 0x822019c10b0066 0x15042c281d11392 0x73411b81f680ef) (w 0x6413f80fc8217 0x11ec1d4401989be 0x38c14e85a3049e 0x226205ec0bd0122)))) (q (q (q (w 0x220402f80b91a7a 0x43a340e38066 0x38c024416786c2 0xcc45a8037104e) (w 0x3452071c8b7115e 0x1b5410a895901fe 0x228c46781e90632 0x32ea0b7c0331102)) (q (w 0x33c413d83830266 0x45e4d98067022e 0x1be08b806f01f9 0x62459f816f0e61) (w 0x1de407185851882 0x24ec262867f098e 0x17c44c88af10be 0x22dc0198881116a))) (w 0x8bc8471146 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1013429227465842808),(1,17114521721),(2,9334957794649243836471),(3,16174981321),(4,14295834744),(5,139103321989175),(6,12281454644),(7,14631420108),(8,596752993067360545410701729928),(9,72845824128356207287140392),(10,1139534415010627648),(11,77077212070959999209316404),(12,40047658869512154904747417920039207057),(13,9798992004),(14,7674638251220450525319),(15,421971238748289118476224925636693598715920),(16,8302003224200056979520),(17,139102516093015),(19,62871669684270893469147278),(20,14363033720),(21,1491011),(23,76775645023134608787054738),(24,72845713664078841734471825),(25,14429388853),(26,140200686117036),(27,139102583947384),(28,1139477232621379639),(29,131955623403632),(30,69826370789407),(31,626464763231352861888351043656),(32,936845489248239751),(35,12483674284),(36,14295171144),(37,15033663553),(38,981902930562629780),(39,569519521424225362099119054998),(40,1139528365683712054),(41,9408924972110023557313),(42,123709689569481),(43,671110017394835484),(44,10604183649),(46,4685936913317500559415),(47,139103723774005),(48,118211795386501),(49,1035945020337561705),(51,1080944184649654312),(53,110510113611816),(54,1062976520820391976),(55,42041703694712600376312456320281149480),(56,10920981455571303825425),(57,9408879931164538011769),(58,900795251014271017),(59,2576145825246059492003441606467592),(60,67102393526066486445260932),(61,314319406581570298937352156050341089583106891620458502),(62,1148544912599933094),(63,8560329705974397984808),(64,8539151965798574574467003823030313),(66,106115691282591),(67,103915527053364),(68,65974321971240),(69,4103510000577356596776272026985329673336356905),(71,62871669594184056575164548),(72,71939646596776410226475208),(74,132506252402901),(75,594277112988789783760586473607),(76,72544109484058575287402548),(78,68009715093584563504480391),(79,500914421684389411279827512961182669799440),(80,1860056470931382327),(81,6457076577863084343336),(82,100613367529524),(83,968391031362994228),(84,62871669760841433184608308),(85,116558702321748),(86,869298093988110495),(87,537330359618613447502993694854),(88,76471679389609098099171380),(89,631414407657530484066756886648),(90,846764151657357364),(92,139103321989240),(93,123710025162965),(94,42207857218949957399025051988007649439),(95,10604183617),(96,8560081975006121230376),(97,123703111712821),(98,5132034007548636218545035596365981),(99,106115355779217),(100,1139528363938881564),(101,959376132037197876),(102,139103321989303),(103,16107044936),(104,1017933926738911284),(107,12101573063096723341353),(108,9408623198495705374772),(110,140204712927352),(111,67102504229048926839382158),(112,7181353014),(113,9372026921532795650101),(114,1017921279536373908),(115,9334836222200867168404),(116,16175145000),(117,76171219002310186616430697),(118,117107988783156),(119,15638257704),(120,1139548710609158308),(121,657605269384003624),(122,117107988668468),(123,15638011944),(124,712789),(126,67102135271649454511538321),(127,6937009983882979716213103311642697),(129,1139543209829195933),(130,968382234062151812),(131,1085494518957334568),(133,945875655210623438293335089160),(134,245450066864628227691556349249283606827524761254592520),(135,1396163716931985415),(136,8302039252440206442526),(138,97318524297256),(139,7748509414677823508147063581409333),(142,1148550411634614478),(143,127005338427432),(144,127004801294376),(145,936828446616649777),(146,846763051340308532),(147,58337201659966613343051918),(149,1044959371517657128),(150,1139538264241578024),(154,15503646772),(156,8892199935573537038484),(157,9408970013605063614672),(158,9408852904619978334367),(159,1013428127551529107),(160,12281348136),(161,116560447348790),(162,1139534963693428788),(164,819750800901324841),(165,76170812957718852141654057),(167,1148555357825917087),(171,1062973771168653364),(172,77075441183528923159470132),(173,9335052420825128099997),(174,65289853518026859560304692),(175,9408920468511134417086),(176,8302007728900404772999),(177,9408924963312520913053),(179,8302016735000147902584),(181,123709488275615),(182,572008833883758614),(184,12886392873),(185,1080992019110232105),(189,911223011752229737491532685329),(190,13577884612119143186529),(191,1085491768163991592),(193,8855405546408995078278),(199,12952436776),(206,11073388584),(207,2576128490155799620174094440783916),(208,801735851965055028),(210,138552693170260),(211,626434233721827943958725525559),(215,89464532510094128935411720),(216,950362886475251764),(218,1013430327178879111),(220,1085495067840979108),(221,99139296554613400769724486),(222,1139534415145738326),(223,594279228977908990835833241735),(224,6004177609621229772397029156487176),(225,11611185204),(226,11074052148),(227,9408924968810817503391),(233,1013429777355841695),(234,132506654711860),(235,1148538315798208669),(236,1927609367239819324),(237,140204712370228),(238,17114497145),(239,8191322758109539328135),(243,8892375605650314879111),(246,1135039063399112893),(248,9334845229949743407156),(249,111225640025578960065405001),(250,54502891636643133791064471678413865001),(253,231451358846998),(257,846774596413726772),(262,9334921798840124416052),(264,10920936402533539455012),(268,103915459944500),(271,138548935098433),(279,115457101804704690242060335),(285,9298240003512342618217),(287,628940642424331268322051145870),(301,544975691784421417),(305,314470925933311835586848497672),(327,1013424279059161208),(329,12550823988),(330,12013690932),(332,9298239987019668201577),(337,15033663608),(338,123158724673601),(339,12101609091893742321705),(340,11074183220),(342,846774597487591476),(345,4685981958661636341798),(348,279796514062347898620161081366),(350,869299193298165812),(354,12953510009),(362,132506655056079),(370,124258908332187),(372,1139537163924217958),(374,1013428677843755092),(377,123159530381408),(379,139100905775156),(383,9224241334397867106356),(385,116561655931021),(386,972894631594532916),(388,968361341596360756),(392,1139514613868953628),(394,968391031027638324),(400,111225861386506744732450857),(401,144295676237479092629783422816950273032236),(405,123709488275606),(409,2576128492272046993798201084141572),(430,959370085729984564),(431,14094348370055435001918),(438,9335016377178527531072),(439,8892267487368790024334),(440,1459212463857246212),(445,1540300897656692758),(450,954875284611965060),(459,869298640253255708),(463,70126220951342822477824135),(465,206716306792489),(476,69825498374175),(477,117661972242518),(487,15033368641),(502,139101174472756),(503,129661279064764051601522700),(508,1044962122310475815),(515,14430150857),(522,12953509940),(523,1860043276791767081),(530,1139542110049198132),(559,126458065264742),(562,16912416853),(564,8744716073670656098356),(581,64382236586409380491083889),(594,15495837029652341907482),(596,8523368657784919023751),(606,139104395730996),(622,1697926885889548343),(640,64987621797387179248566300),(650,869281050081263668),(667,544992185599729719),(687,106115556941876),(689,89464975227449398050234376),(692,309519165997544756919495245870),(704,1135039063399170220),(708,12214509622),(726,1080990367828877417),(768,1130522268021588116),(769,1013428127953821748),(770,12885884959),(771,117108525670452),(780,1751936540138848260),(781,138549069316193),(782,9298240004618700071108),(792,14228103288),(793,1860056469454905382),(797,139102516387892),(803,3547417),(804,120411020501140),(807,1008912425845964852),(810,1139538264241578036),(813,3481897),(815,3547433),(820,99136086636478846428848196),(822,119861063303365),(830,3547447),(832,1400689310483095607),(833,1860043276791914551),(836,12885885025),(842,1736829),(845,16912416821),(846,3481929),(847,3514697),(851,14610298737421724516418),(858,959370085394522259),(859,227055460081686),(861,3449175),(865,10469965921),(869,3514721),(871,3383655),(872,3449191),(873,626461737632859972556747767863),(875,999917878962077875),(877,8523409190731657134287),(879,3121521),(881,3481969),(888,3449209),(889,9372026980363044241609),(897,4169450589554852831249),(899,3383679),(902,1860056471602651191),(906,8560307180278673342613),(912,137454457340082),(924,70126220870269782511984775),(931,119860593524856),(961,138554573168781),(963,117112082866324),(978,572010484829003831),(984,500916415587240220985275169935878724730926),(1028,1720444884026351671),(1034,1148541614467752086),(1055,99136086640987943144554504),(1060,80273342496888),(1077,1004420928699408543),(1102,118761551667348),(1106,12101532530700077006889),(1110,999917328870326343),(1122,3383639),(1124,3383607),(1130,16980590833),(1134,138003206545556),(1165,1130522268155822230),(1181,4685981958111276752969),(1182,3449161),(1184,4685968447862754230310),(1185,106390158108042179981795401),(1186,262470492258846274375257702404),(1187,9298240004618700030148),(1196,3514711),(1197,2810167),(1200,572010482681298975),(1204,99136086609449551411879944),(1205,12101573072442572193833),(1215,12886179937),(1219,1396185707164516383),(1229,1044959372659425413),(1246,69824827285535),(1247,986391683158745236),(1258,1148531716178305178),(1259,7674638264415529607304),(1263,846771848238760081),(1266,1013430327178879174),(1288,123158187737117),(1290,16913170553),(1293,1044962122310688903),(1296,12101573076290862874641),(1297,8191286718314182787217),(1315,1080973869852729385),(1320,1139531116677685405),(1323,869296994543140880),(1326,8301967182756440096913),(1333,1004420928095117432),(1334,4685981958108659130390),(1337,7674750854955835465861),(1342,1860056472676524126),(1344,106115489988671),(1345,968361341193584760),(1355,475422778704764485921533329460),(1357,127007888842916),(1362,118211795779732),(1363,12101532530700077023273),(1369,31433842382078812067364872),(1385,1085473625820594321),(1387,999917878961037335),(1407,923341288241266833),(1415,170428664832031),(1417,936845489248256133),(1420,12987016787982040137801),(1424,1040455772629491847),(1425,170437120548886),(1427,120410819035284),(1435,972895731307823254),(1438,140204712665245),(1440,123709488275604),(1448,188022327394359),(1450,227059285286982),(1451,123709488275652),(1455,1135039063399170237),(1461,132506252460177),(1466,1148555360108077278),(1470,1720444884026400823),(1479,153941627289608),(1481,170434436251703),(1484,139104999809212),(1489,14093884491596093202487),(1491,8523395679382683246727),(1492,1139543212446990500),(1513,206716307120201),(1517,1080990362527146057),(1519,463918595274367017),(1526,118761685950597),(1529,12618586375094706823190),(1530,999917878961578119),(1536,262470492037476332790507159556),(1537,4464607518978239553577),(1540,99139185734528572896911368),(1553,1071984270166999175),(1558,1071984270166999111),(1561,10920940906132697063460),(1567,1013428127954239647),(1571,119989097659022580941733892),(1601,628946084029563747881694118054),(1608,1008906928287907892),(1611,10330568534580795875348),(1626,111225344864159681416372293),(1638,1135013217291386932),(1646,9298172442926566744188),(1657,76775645027646455489609894),(1663,1013429776952729720),(1666,1013432525396369528),(1669,1148540514217484408),(1671,38387564205347329960124424),(1674,10469965889),(1675,12886179960),(1688,1148541615004549240),(1693,9298240007364928577684),(1698,132506252411085),(1699,140202833805471),(1722,8892267488468435869832),(1741,572010484828979255),(1743,10604183581),(1750,123709488275589)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611507 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x24f40dd806f1a29 0x12dc1c581170e16 0xdc031805d101a 0x24ec263877901c6) (w 0x17c44c88af10be 0x22dc0198881116a 0x3f45aa865680df 0xc8468a8215035e)) (q (w 0x20439886e10116 0x211c032825f04c6 0x131425b838b01f2 0xdc031805d101a) (w 0x217c49d84c70ef2 0x220445a805f1132 0x22bc071806f0066 0x32d4334406f916e))) (q (q (w 0x1b54367869f0dba 0x161403785170842 0x217c01b80630716 0x22dc45a805f1132) (w 0x240198881115e 0x18e01988b5006e 0x18c261893b0091 0x22d402f80371132)) (q (w 0xcc44088b7115e 0xc9c0e582b88093 0x12202fc2550212 0x2e415140498bb2) (w 0x209c02488b5167a 0x1be000815e80c7 0x18a040c0011139 0x1b2031c19b0bb2)))) (q (q (q (w 0x15409e406d89fe 0x18c06e888e80ab 0xa8a024c69b0092 0x209c02480b90206) (w 0x10cc14740638d36 0x46a2408b87aa 0x18e031805881bb 0x18e03180c3111d)) (q (w 0x18a009c0f30025 0x345403140c3879e 0x34140ad874681c7 0x38c05f808b01ba) (w 0x18c02488b5006e 0xce2ec80c30066 0xd401bc35513bd 0xde01b8084806b))) (q (q (w 0x1d22024c08500f1 0x10c40074063832a 0x22e07888d480f3 0x30e3bd89bd101d) (w 0x20fa019c5d50065 0x226a012c05b004a 0x8c3a6405b85d2 0x107c15340e38eae)) (q (w 0x30fc3bd40f18712 0x334176871c81e7 0x288207ec49308c6 0x3f65ab80fd06d6) (w 0x229c5be800b1041 0x3862ae80e11156 0x2cda081c1bd1035 0x4a412d80fb070e))))) (q (q (q (q (w 0x2d045ab80d306d6 0x279208bc0650926 0x107466e82a7070e 0x1bb4383822e8267) (w 0x5600a8872827b 0xed2081c1031105 0x56e4a286a7188e 0x16a42d5841d0245)) (q (w 0x2c066880a8247 0x5be5d3801a819b 0x2d5c6d681050655 0x22e40018882820b) (w 0x20ac001881a82eb 0x21dc001889282ef 0x146028880e830f 0x6601880190099))) (q (q (w 0x21da018c1610035 0x5443341038206 0x21fc00188b2802b 0x1560eb80548313) (w 0x1e20d1c4e51445 0xb143ff4079887a 0x77c00d41a9902e 0x1154336806110d6)) (q (w 0x45608a89d680c3 0x74a070c0e11111 0x3ac11d41ab94a2 0x6c034809681d7) (w 0xc431406994e6 0xc3a6409790aa 0x77443a41af8eb2 0x1a603c80688367)))) (q (q (q (w 0x125c379813f005d 0x135c09d8b74805f 0x3a03cc11d0866 0x300a08ec9bf15fe) (w 0xbdc2fc413b8b0a 0xcc068413f8066 0x19b40dbc04701a3 0x75416a810702fe)) (q (w 0x62083c03309fe 0x66019811b026a 0xa640758543020d 0x180c10f40eb90c2) (w 0xcc0cd88911106 0x160c6168b50820f 0xad433d868112b2 0x218429b805b09fe))) (q (q (w 0xc7423b800701d2 0x177208dc1070212 0x14c40bfc58509ba 0x21843768bd28377) (w 0x6ec02d8a9b0142 0x41c23b811b1162 0x16a050c033033a 0x3a443080790a6e)) (q (w 0x11dc0cd8891000e 0x46e05088b9020e 0x1dec071805510c1 0x19f458781930d06) (w 0x14c42ee86f90dda 0x15645c84771122 0x2640908a1b0181 0x16045af822506ba)))))) (q (q (q (q (q (w 0x3bc036812b07ee 0x22c402a805b09fe 0x66c0ce80a10236 0x5c4019810708ee) (w 0x14202ac34f055e 0x11dc02a8051801a 0x63a02ac033020e 0x63c41440a18066)) (q (w 0x7a083c03300aa 0x74433e88a70332 0x85c37687070216 0x197c03285630422) (w 0x224200fc3a30df2 0x261c3bd801f02d6 0x1be433e85a503a2 0x181c08e401f8746))) (q (q (w 0x1dec3ab83970e66 0xcc1dc81950332 0x42c04a88908217 0x3ac00f889b05aa) (w 0x154414800710c2 0x7e08381751106 0x3ae458853f0275 0x2b458981491905)) (q (w 0xc245d380df0036 0x1d5c1cb84e50136 0xee40ca810b0ef6 0xcc157800308aa) (w 0x1d5c0c280f2815b 0x224430184930266 0x21840bd8733015a 0x3ac44d84ff080e)))) (q (q (q (w 0x1bd432f869f0dc6 0x14fc2ee86f90dee 0x154414801f1162 0xcc083888302ea) (w 0xcc02a8829199a 0x157c09c835a803f 0x2dac39940ad8066 0x34c05680e30322)) (q (w 0x325c0428891096e 0x191c061870d0d6e 0x14c37c86ed1172 0x21840a583a303aa) (w 0x203c084818f000e 0x1544148477082a 0x203a056c033003e 0x17743768415082e))) (q (q (w 0xcc414818f0a7e 0x1ce422c801a81d7 0x187403887330f0e 0x15240d682a9038a) (w 0x3ac02d84ff1536 0x177437c865f06ee 0x63c05688b10a7e 0x7c02a882908ee)) (q (w 0x654086405b8066 0x3c4032853f1286 0x297406f801c81d7 0xdc66e84d90136) (w 0x157c4df811d0916 0x1ec071401d8066 0xdec0758891003a 0x229c42584630186))))) (q (q (q (q (w 0x1b8c36586f10dde 0x1bb4462810f0dea 0x1bdc34f80f10cfa 0x1be43238c9701a6) (w 0x4240c7853f0bba 0xcc23b8415101e 0x53c0d080d8803b 0x11c4300811d0b9a)) (q (w 0x12741b580e3072e 0x13b430d883f032a 0x191c0328c9701a6 0x1ccc00e88b9101e) (w 0x1b8c37b869f02f6 0x177437c865f0dea 0x218405688b10a7e 0x11dc0c7841500b6))) (q (q (w 0xcc00f80551052 0x2bfc01a815e806f 0xcc0718397006b 0xcf415e80728187) (w 0x30c0c2877b09b6 0x7445c80371122 0x325c0bd80d30e66 0x1b8c02d88610296)) (q (w 0x1bd4323865f0d3e 0x14fc2ee86f90dee 0x105440780ad1162 0x20a400f8477031e) (w 0xf3200ec03300aa 0x125407b839d00d6 0x7e0198377014e 0x145a01bc58509b9)))) (q (q (q (w 0x19f436882b515ae 0x205a02ac70f0e16 0x17c4390405b831e 0xa92035c29506ba) (w 0x2ec01f4073803e 0xfe5a0849301da 0x16c019807309da 0x7e019801f003a)) (q (w 0x2540258a110621 0x170c2fc83ed027e 0x6742b780e91752 0x18ec3a7404b8066) (w 0xdc3a8405b8066 0x15c3a987370952 0x16c5a086030926 0x19f40c98b0f0336))) (q (q (w 0x115423185dd0df2 0xcc03540378066 0x16c03f809880b7 0x14bc5ed84ff00da) (w 0x16e0198455033a 0x224c3018193035d 0xc01180370336 0x7c00e804b00b6)) (q (w 0x18ec4bf40378066 0xcc0c7806b8066 0xcc0c7881c80e7 0x27c20e8c3e80ff) (w 0xf4404813d0eca 0x20941b585851442 0x1fc0058b570042 0xc011807301c2))))))) (q (q (q (q (q (q (w 0x1bdc34f86ed0e0e 0x16c2ee86f50dc6 0xdc00f801d0096 0xc0c781768007) (w 0xcc00e8023006e 0x7e01981408007 0x2d5c076837d0061 0x20145a08dad0926)) (q (w 0xc601984550336 0x7c018818f0ff1 0xdb2001c0330006 0x6c4182401f831e) (w 0xde019860705ee 0xcc0c9863b0191 0xc00e8463003e 0xd3c0b840038066))) (q (q (w 0x205a025c2af003f 0xcc003804b097a 0x125427f839e800f 0x291c44b8377014e) (w 0xcc297853f0a72 0x181c030831480b7 0x1ce019835d14a2 0xac536833314f9)) (q (w 0x21ac0b7407f855e 0x18a04fc4550706 0xee43b583ed00e6 0xcc2038023012e) (w 0x47408c81a2814f 0xcc30383090306 0x1c4042872500c6 0x1dac05381ad0386)))) (q (q (q (w 0x25c40b83b907da 0x1be4067865f080e 0x16c01185dd0096 0x215a003c033000e) (w 0x740038407007e 0x6a2003c0330006 0x1c20387ff001a 0xcc00640078066)) (q (w 0x137c1728146807f 0xabc0b8405b82f2 0x1c601984bd00c7 0x25fc01986070031) (w 0x66438f818d0eca 0x6603883af0ff2 0x12f2038c3ed0bf5 0x66c00c40978066))) (q (q (w 0x740038003012e 0xdac41f87768033 0x1ce019831500e6 0x940f983eb00fd) (w 0x1cc3a98585107e 0x1bb40328211035a 0xee437b869f0cbe 0x65437c819b0622)) (q (w 0x177437a86e302fa 0x9601983af0a86 0x1d4441f836b0629 0x31203fc033112e) (w 0xdf428282290a0e 0x181c18a816900e6 0x24c02d40738066 0x140402b849100b7))))) (q (q (q (q (w 0x5140428aa501da 0x25ac41f838706d6 0x1cc3a987370e22 0x9403f84ff0332) (w 0x6540cd80630622 0x19422a84630772 0x150c2ee86f70d3e 0x302440540258066)) (q (w 0x15e0198415062a 0x65401984150e81 0x194012806b00ae 0x150c2ee86f70d3e) (w 0xc540ca81ae804b 0x940c4883f06d6 0x19400e80230032 0x150c2ee86f70d3e))) (q (q (w 0x660198003000e 0x15bc02580711039 0xfc64840258066 0x6404a8025100a) (w 0x96019801d0006 0x48a02bc0330c75 0x1d9404988a50b4e 0x2fd41b585850ac6)) (q (w 0x61438f80bb02ba 0x5ec2498b570042 0x1154412881d0e86 0x1a7c37c865f00ca) (w 0x177437a86e30dee 0x8601980570a86 0x22b2035c5430275 0x21ac04f825b0226)))) (q (q (q (w 0x2e9a038c45506d6 0x4a400d80fb00b6 0x115406980ed01ea 0x5140428aa50066) (w 0x1ac44384ff00e2 0x5ec0c2872b0ee2 0x84005888d0e9e 0x19400e804b00ae)) (q (w 0x1a7c37c865f0c8e 0x177437a86e30dee 0x6400180070a86 0xc2010c033004a) (w 0x2072018c033001a 0xc601887f9020a 0x33202dc0330c9d 0x84018805b01fa))) (q (q (w 0x177400c86f70d3e 0x7400180070a86 0x45c0c34021804a 0x1be432380190042) (w 0x8c00385430bba 0x1d32003c003003a 0x8c0038057032a 0x6f40314019803a)) (q (w 0x74011801910ee 0x40c0288003000e 0x7401180070032 0x1e45a80038066) (w 0x3b4424837d02c1 0x2d046d6849316ae 0xc3444019911e 0xcc22a80030032)))))) (q (q (q (q (q (w 0x7601984148033 0xc541848a5100c1 0x1de40ca87550c0e 0x6405c888f031a) (w 0x1e0198003000e 0xcc0ce80e90115 0x226402e80888033 0x86019800910be)) (q (w 0x47407380670139 0xdc35a80af02ca 0x3454303803305ee 0x26f40cb87790e62) (w 0x3bc406812b0caa 0x6401084ff026a 0x1c440819b111e 0xcc0ce8003116a))) (q (q (w 0x22dc0ed8d148043 0xc41388b50042 0x11a423a40218066 0x181c17b846f027e) (w 0xfc0b840238066 0x8600188270042 0xcc30388dd0045 0x2e4447849d0d86)) (q (w 0xc45a80090042 0x1e2e88003800e 0x86019855f0239 0x3bc03681ed0a19) (w 0xcc0ce80030bda 0xcc0e2899a8047 0x5640338114804b 0xcc26d8607002e)))) (q (q (q (w 0x181c2af8034802f 0x8c69d40318066 0xc2f684ff00da 0x8e0198607033a) (w 0x209a01ac007079d 0x1c01a8037831e 0x28468b40358066 0x1c44080350c06)) (q (w 0x2a0c02740518066 0xc5c194877909aa 0x22dc0e38778809f 0x15e18b831d0636) (w 0x181c1ae89bf0025 0x256c07f40138066 0x34540098219056a 0x217c0cb8731017e))) (q (q (w 0x2402880330212 0x3a40ce81b900ae 0x4e0198007006a 0x12dc0cb8b6b0e61) (w 0x226403c88b702da 0x3a40dc80570026 0x1c0288109033a 0x5a009c033006a)) (q (w 0x17445b81d719fe 0x345439880231132 0x217c0098197017e 0xd4003800900a2) (w 0x4e0198007006e 0x4dc02381e70035 0x157c026816501a2 0x151c01281d50c0e))))) (q (q (q (q (w 0x5e01982d509fe 0x20c20d859b008d 0x10d404d8131074a 0x1454245816909b2) (w 0xcc303855f0042 0xd602580128047 0xdbc5898a830091 0x84535809b086e)) (q (w 0x664398828715fe 0x223c30389610ef2 0x7443aa855f0c06 0x58c02c40218066) (w 0x180c4478021116e 0x2262010c0330eaa 0xd44138021002e 0x5e00387550026))) (q (q (w 0x16141298a811281 0x157c2a0806500ee 0xab2010c03303a2 0x2cc0e2899b0b96) (w 0x8445b818d0ef2 0x217c009851302e6 0x24301888f0c0e 0x209c2af8017115e)) (q (w 0xcc0038755006a 0xc2404f8314802f 0x180c447818d0ef2 0x1c00b88990eaa) (w 0x22040ca80178066 0xacc4574021800e 0x144c249804f012a 0xd642f853b03a2)))) (q (q (q (w 0x22dc40a8a831b3d 0x5c0048013006a 0x84447849317da 0x279200bc0071102) (w 0x59c23781b50196 0x124c00b88990db6 0x220422a8021111e 0x14aa00bc033000e)) (q (w 0x8603a8045074a 0x1cc414384370021 0x26f441387790332 0x14c0b840118f4a) (w 0x840088035916e 0xabc2a3858d004a 0x4c5ef889909fe 0x2274324800f10be))) (q (q (w 0x5c23b84ed093a 0xcc30380070012 0xd6c17f8a568023 0x11bc18b855f0b8a) (w 0x1e946cd88270332 0x11dc276849d0c0e 0x5c004818d0ef2 0x26201bc033000e)) (q (w 0x141459089d5025e 0x18040d082ad01b2 0x157c19e86170b8e 0x165c685819b104e) (w 0x6343bc8037116e 0x2274324800f0022 0x13fc23b84ed093a 0x4c00b8bdf1132)))))))) (q (q (q (q (q (q (q (w 0x181c003800910be 0x35d40a440118066 0x24461180210a4e 0x1634043811c8043) (w 0x1cc422580210b1e 0xabc0c58779032e 0x13fc2a380250c0e 0x2264008888f08ee)) (q (w 0x217c009801717be 0x8601980070012 0x16fc255858d001d 0x234143844b16d6) (w 0x209c2af851502d2 0x7542a380250042 0x5c5ef889909fe 0x204004885f0026))) (q (q (w 0x181c0038011111e 0xdec0cf40218066 0x159c33e88c5056a 0x229438186a10d2e) (w 0x109c10a80e506d6 0x1de40118731011a 0xabc01589bd1a1e 0x150408480651146)) (q (w 0x5a43c18157115e 0x20402588270abe 0x84008888f0c0e 0x226427f80030bda) (w 0x217c009801717be 0x8e01980070012 0xc5c13081c90571 0x57c398844f00fa)))) (q (q (q (w 0x22dc698803109f2 0x22bc02588270046 0x4444780810042 0x2f7c44c81090c0e) (w 0x2442f8013002e 0x2b4a008c033000e 0x644398844b0152 0x1de40428195111e)) (q (w 0x64c41381d5137a 0x2f7c44c80110eaa 0x4c004885f002e 0x223c06e8033000e) (w 0x1c0088755032a 0x226423b82af006a 0x217c009801717be 0xad2010c0070012))) (q (q (w 0x8e157802b0646 0x159c21083ef03b1 0x43c1bd8c008063 0xabc01588c9118a) (w 0x30cc2d388a4806b 0x1bfc32b86970bde 0x5540a98031006a 0x42406a80db02a2)) (q (w 0xc62a080651a1e 0xdec45284210045 0x232446286b70d3a 0x2acc31f864304b2) (w 0x17c0848031192e 0x8e2a080651a1e 0x89442480bd0081 0x1e0c5af858106ba))))) (q (q (q (q (w 0x1cc401181ad0a16 0x944a3836b0322 0x13fc23b88a30bda 0x34142fe8bdf1132) (w 0x223c0c287790102 0x844578003032a 0x217c00b80110eaa 0xcc00380130012)) (q (w 0x67c10a80268047 0x212415a80c70126 0x1414156835d0526 0x228c157802b0706) (w 0xdec46480231a1e 0x2a4210863f118a 0x1940c28779083a 0x1cc40848193104e))) (q (q (w 0x1a742a086e302f6 0x223c04086430cb6 0x1d5401088af032a 0x2442f80170022) (w 0x9601980070026 0x4a2013c253004d 0x191c373810f00f6 0x1a6434f893d0cfa)) (q (w 0x19468781090d42 0x1b7c2d440318a82 0x1a2c1b885670bde 0x36c0aa81530c32) (w 0x20243d8403581aa 0x231438386e306f6 0xd464b863f0c86 0x3c04d841b0b06)))) (q (q (q (w 0xe1c1c68b2719fe 0x118c06b8aa706d6 0x17c08482af0056 0x34142a080651a1e) (w 0x129201ac1910e62 0x5540ad837b0d76 0xde06a80db029a 0x70c28180270381)) (q (w 0x2da013c033035a 0x143c3c18581044a 0x2c9c007809b004e 0x325c32180250cb6) (w 0xd420e8421006e 0x8c0c887310062 0xac2f684630102 0x226427f88a3055e))) (q (q (w 0x1de42a08d0f17be 0x1940c28195111e 0x4c0018021115e 0x217c08480110eaa) (w 0x8e0038009002e 0x6000844117e5 0x15a42d485ff08f9 0xabc01582b5064a)) (q (w 0x15040328d0f00be 0x602012c10906f6 0x107404780431646 0x24c0008d05004a) (w 0x1a74371817b0e62 0x190c46488c50cb6 0x3d464b88490c7e 0x223c01180d301da)))))) (q (q (q (q (q (w 0x15040c28779032a 0x4c0018021115e 0x217c08480110eaa 0xcc0038009002e) (w 0x351c19e806e8003 0x6540c2888f0ef2 0x64c4138001116e 0x226400887550042)) (q (w 0x2442f801717be 0x2032000c013000e 0xcc0038001001a 0x4003880d014a) (w 0xe34a80018066 0x18c2003c0011429 0x25c0d240098002 0x66c2e980011032))) (q (q (w 0x246c5cc800e801b 0x1a4042849f0346 0x4641d3812703e2 0x6c049800114a2) (w 0xcc1f680b5024a 0x140d38852801f 0x29f4434800f10ca 0x13b40cc84ef0e4e)) (q (w 0x77443a83b90eda 0x28429f85dd0dda 0x440c800710de 0x4006819b0156) (w 0x3e019820c800b 0x4645c782030035 0xe1c0fa86d701f6 0x19458c8969096e)))) (q (q (q (w 0xc24034849f10a6 0x443784ed14a2 0x250c36940118066 0x42009c1dd10ea) (w 0xcc1f6800f018e 0x1c9c00988650156 0x1b2c00380050332 0x1be437b86470d3e)) (q (w 0x1db4050853f0bba 0x21d443788190772 0x340cd800103ba 0x1600081430ba6) (w 0x214058400d8d12 0x6643988a5703e2 0xcc0c68779001e 0x1400686c3116a))) (q (q (w 0xab2002c0050012 0xcc14940098066 0x3e01982f6801b 0x1092008c0330611) (w 0xcc54b40138066 0x860198124802f 0x672011c0330255 0xcc0ed40258066)) (q (w 0x1400082f2804f 0x22d2015c005111e 0x7ea003c019000e 0x1a00cc31d0202) (w 0x1d92001c01f0006 0x52003c77b0016 0xc600080158ba6 0xc2e88033800a))))) (q (q (q (q (w 0x209c0058464806b 0xd44388003006f 0xec001c02b0002 0xe00188af0002) (w 0xd600085891001 0x44402a40038006 0x14c401e85d31746 0x117c18e84770b0a)) (q (w 0xc0158015092e 0x562e880050002 0x2c41381ab1a29 0x22d400586048077) (w 0x10401d87788083 0x5443885d7116a 0xa00ac02b0002 0x16942d6803302fe))) (q (q (w 0x117c2e880150006 0xd7c00140158002 0x22d40058827063a 0x8fa019c0150056) (w 0x19c00d81bf0126 0x294400880211726 0x345426a800b001e 0x65c39880190ef2)) (q (w 0xcc387870b0cfa 0x22d40058827063a 0xc00a85fd0b4a 0x5443885d70056) (w 0x34004400f8002 0x174c4294009808e 0xfe44c340118002 0x7243194015807a)))) (q (q (q (w 0x1bb426e85830a4e 0x11c00680168033 0x20a438f812d0146 0x288400a8019000e) (w 0x1be437b867d0d3e 0x1c54008853d17a6 0xb4181836b0142 0x9428583f7070a)) (q (w 0xac2fe802f0002 0x3bc01180030b4a 0x1d1a003c00f09fe 0x149c1d0811f036e) (w 0x47c004400d8a4a 0x90c06040098026 0x4b4006800919e6 0xb438a8007116a))) (q (q (w 0x9428583f7070a 0xac2fe802f0002 0x3bc01180030b4a 0x434a800f09fe) (w 0x22d400588268007 0xe00f8002800f 0xc00380050062 0x18c42e880038056)) (q (w 0xeec001c0030002 0xe450a40078002 0xa40028001000e 0x21c2001c0030002) (w 0x61c44740078366 0x2e2eb80068013 0xc00085d3000d 0x22d4000800a801b))))))) (q (q (w 0x3400188b7004e 0x2c68a80368017 0x1c0028009001a 0x1c07c80010006) (w 0xe01a80030002 0x7440c4005807e 0x600280030002 0xc2e9801d104d)) (w 0x1000a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h12 h16 h28 h44 h58 h59 h64 h92 h110 h114 h123 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2611507 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4054,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u92 Z1030 92),(R u37 Z1960 37),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z286,(R Z4130 u124 124),Z286,Z286⟩,Z1225,(R (R Z2195 u44 44) u59 59),Z3613⟩,⟨(R u12 Z518 12),Z1539,(R u114 Z2573 114),Z3874⟩,⟨(R Z775 u80 80),(R u114 Z1757 114),Z2803,Z3982⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4073,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1104 85),Z2023,Z3322⟩,⟨⟨Z344,Z4155,Z344,Z344⟩,Z1305,Z2276,Z3660⟩,⟨(R Z560 u76 76),Z1563,Z2630,Z3904⟩,⟨(R u21 (R u1 Z836 1) 21),Z1808,Z2855,Z3999⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4093,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1158 85),Z2052,Z3433⟩,⟨(R u65 Z434 65),(R u92 Z1375 92),Z2392,Z3724⟩,⟨(R Z665 u69 69),Z1592,Z2666,Z3945⟩,⟨Z926,Z1855,(R Z2911 u128 128),Z4018⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4112,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1201,Z2112,Z3517⟩,⟨(R u12 Z473 12),(R u85 Z1488 85),Z2424,Z3828⟩,⟨(R Z718 u80 80),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2742 85) 101),Z3964⟩,⟨Z972,(R u101 (R Z1904 u69 69) 101),(R u121 Z3137 121),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4059,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),Z3251⟩,⟨⟨Z293,Z4135,Z293,Z293⟩,Z1230,(R Z2217 u123 123),Z3620⟩,⟨(R u12 Z522 12),Z1543,(R (R u114 Z2588 114) u122 122),Z3881⟩,⟨(R u16 (R u12 Z782 12) 16),Z1770,Z2815,Z3986⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4077,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1108 85),Z2031,Z3328⟩,⟨⟨(R Z349 u69 69),Z4159,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u92 Z1328 92),(R u101 Z2316 101),Z3666⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1572,(R Z2644 u123 123),Z3908⟩,⟨(R u85 (R u65 Z873 65) 85),Z1813,(R Z2880 u64 64),Z4006⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4098 u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1168 85),Z2056,Z3446⟩,⟨(R u65 Z443 65),(R u92 Z1425 92),Z2406,Z3756⟩,⟨(R Z670 u69 69),Z1598,(R u114 Z2676 114),Z3949⟩,⟨Z936,Z1866,(R u121 Z2942 121),Z4022⟩⟩,⟨⟨⟨Z174,Z4117,Z174,Z174⟩,Z1213,Z2152,Z3545⟩,⟨Z491,Z1500,Z2428,Z3832⟩,⟨(R (R Z723 u80 80) u110 110),(R u101 (R u65 Z1704 65) 101),Z2768,Z3968⟩,⟨Z982,(R u37 Z1910 37),(R u121 Z3150 121),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4064,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1066 85),(R u101 Z1995 101),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R Z326 u5 5),Z4139,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u121 Z1265 121),(R Z2222 u123 123),Z3641⟩,⟨Z550,Z1547,(R (R u114 Z2593 114) u122 122),Z3896⟩,⟨(R u16 (R u12 Z788 12) 16),Z1788,Z2840,Z3991⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4081,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1112 85),Z2044,Z3339⟩,⟨⟨(R Z400 u80 80),Z4163,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1358,(R Z2325 u110 110),Z3680⟩,⟨Z647,Z1583,Z2652,(R Z3915 u124 124)⟩,⟨Z895,(R Z1839 u44 44),(R Z2885 u64 64),Z4010⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4102,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1180,Z2062,Z3495⟩,⟨Z455,(R (R u92 (R Z1446 u76 76) 92) u124 124),Z2413,Z3787⟩,⟨(R u16 Z682 16),(R u16 Z1614 16),Z2683,Z3954⟩,⟨Z945,Z1870,(R u58 (R u57 Z2947 57) 58),Z4027⟩⟩,⟨⟨⟨Z183,(R Z4121 u124 124),Z183,Z183⟩,Z1217,(R Z2167 u122 122),Z3570⟩,⟨Z503,Z1527,(R (R Z2456 u44 44) u64 64),Z3860⟩,⟨Z763,(R Z1737 u50 50),(R u114 Z2791 114),Z3972⟩,⟨(R Z1010 u28 28),(R u101 Z1932 101),Z3193,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4068,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1080 21),(R u101 Z2000 101),Z3317⟩,⟨⟨Z334,(R Z4151 u124 124),Z334,Z334⟩,(R u121 Z1277 121),Z2260,Z3653⟩,⟨Z556,Z1557,(R (R Z2616 u49 49) u59 59),Z3900⟩,⟨(R u16 (R u12 Z795 12) 16),Z1798,Z2850,Z3995⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4085,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1133 21),Z2048,Z3408⟩,⟨⟨(R Z404 u80 80),Z4167,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1366 u28 28) u59 59),Z2385,Z3718⟩,⟨Z656,Z1587,Z2656,Z3941⟩,⟨Z920,(R Z1844 u44 44),(R Z2907 u128 128),Z4014⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4107,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1195,(R u121 Z2100 121),Z3510⟩,⟨(R u12 Z463 12),(R u85 Z1475 85),Z2417,Z3816⟩,⟨Z702,(R u92 Z1643 92),(R Z2698 u124 124),Z3960⟩,⟨Z962,(R u101 Z1891 101),(R u58 (R u57 Z2953 57) 58),Z4032⟩⟩,⟨⟨⟨(R Z193 u76 76),Z4126,(R Z193 u76 76),(R Z193 u76 76)⟩,Z1221,Z2188,Z3577⟩,⟨(R Z507 u76 76),Z1533,(R (R (R Z2485 u80 80) u110 110) u128 128),Z3864⟩,⟨(R Z771 u80 80),Z1753,(R u114 Z2796 114),(R Z3978 u124 124)⟩,⟨(R Z1015 u28 28),(R u101 Z1938 101),(R (R Z3209 u110 110) u122 122),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4055,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u92 Z1032 92),(R u37 Z1971 37),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z287,Z4131,Z287,Z287⟩,Z1226,Z2201,Z3614⟩,⟨(R u12 Z519 12),Z1540,(R u114 Z2580 114),Z3875⟩,⟨Z776,(R u114 Z1758 114),Z2806,Z3983⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4074,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1105 85),Z2028,Z3323⟩,⟨⟨Z345,(R Z4156 u124 124),Z345,Z345⟩,(R (R Z1309 u25 25) u28 28),(R u37 Z2278 37),Z3661⟩,⟨(R Z562 u76 76),Z1565,Z2639,Z3905⟩,⟨(R u21 (R u1 Z842 1) 21),Z1809,Z2856,Z4000⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4095,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1159 85),Z2053,Z3436⟩,⟨(R u65 Z437 65),(R Z1393 u123 123),Z2394,Z3737⟩,⟨(R Z666 u69 69),Z1595,Z2667,Z3946⟩,⟨(R u114 Z927 114),Z1856,(R u121 Z2939 121),Z4019⟩⟩,⟨⟨⟨Z160,Z4113,Z160,Z160⟩,Z1202,Z2117,Z3521⟩,⟨(R u12 Z474 12),(R u85 Z1490 85),Z2425,Z3829⟩,⟨(R (R Z719 u80 80) u110 110),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2746 85) 101),Z3965⟩,⟨Z979,Z1905,(R u121 Z3138 121),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4061,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1060 85),(R u101 Z1986 101),Z3252⟩,⟨⟨(R Z294 u69 69),Z4136,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1231,(R Z2219 u123 123),Z3632⟩,⟨Z528,Z1544,(R (R u114 Z2589 114) u122 122),Z3883⟩,⟨(R u16 (R u12 Z783 12) 16),Z1773,Z2837,Z3987⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4078,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1109 85),Z2035,Z3333⟩,⟨⟨(R Z352 u69 69),Z4160,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1331,(R u101 Z2317 101),Z3668⟩,⟨Z618,Z1573,(R Z2645 u123 123),Z3909⟩,⟨(R u85 (R u65 Z875 65) 85),Z1814,(R Z2881 u64 64),Z4007⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4099,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1169 85),Z2057,Z3470⟩,⟨(R u65 Z447 65),(R u92 Z1431 92),Z2409,Z3762⟩,⟨Z671,Z1599,(R u114 Z2677 114),Z3950⟩,⟨Z941,Z1867,(R u121 Z2943 121),Z4023⟩⟩,⟨⟨⟨Z177,Z4118,Z177,Z177⟩,Z1214,Z2158,Z3563⟩,⟨Z492,Z1501,Z2432,Z3854⟩,⟨Z724,Z1712,Z2769,Z3969⟩,⟨Z983,(R u37 Z1911 37),Z3155,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4065,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1996 101),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z331,Z4140,Z331,Z331⟩,(R u121 Z1268 121),Z2250,Z3642⟩,⟨Z551,Z1550,Z2594,Z3897⟩,⟨(R u16 (R u12 Z789 12) 16),Z1791,Z2841,Z3992⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4082,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1128,Z2045,Z3341⟩,⟨⟨(R Z401 u80 80),Z4164,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2353,Z3690⟩,⟨Z648,Z1584,Z2653,Z3916⟩,⟨Z897,(R Z1840 u44 44),Z2888,(R Z4011 u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4103,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,Z2063,Z3498⟩,⟨Z459,Z1447,Z2414,Z3789⟩,⟨(R u16 Z683 16),(R (R Z1628 u28 28) u64 64),(R u114 Z2685 114),Z3957⟩,⟨Z946,(R u37 (R Z1888 u5 5) 37),(R u58 (R u57 Z2949 57) 58),Z4028⟩⟩,⟨⟨⟨Z186,Z4122,Z186,Z186⟩,Z1218,(R (R Z2168 u110 110) u122 122),Z3572⟩,⟨Z504,Z1529,(R (R Z2482 u110 110) u128 128),Z3861⟩,⟨Z764,Z1749,(R u114 Z2792 114),Z3974⟩,⟨(R Z1011 u28 28),(R u101 Z1934 101),(R (R (R Z3205 u110 110) u122 122) u128 128),(R Z4047 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4069,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1081 21),Z2009,Z3318⟩,⟨⟨Z335,Z4152,Z335,Z335⟩,(R u121 Z1280 121),(R (R Z2273 u76 76) u124 124),Z3654⟩,⟨Z557,Z1559,(R (R Z2618 u49 49) u59 59),Z3901⟩,⟨(R u16 (R u12 Z796 12) 16),Z1799,Z2851,Z3996⟩⟩,⟨⟨⟨Z87,Z4086,Z87,Z87⟩,(R u21 Z1142 21),Z2049,Z3417⟩,⟨(R Z405 u80 80),(R u92 Z1370 92),Z2388,Z3719⟩,⟨Z657,Z1588,Z2657,Z3942⟩,⟨(R u114 Z922 114),Z1845,Z2908,Z4015⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4108,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1197,(R u121 Z2102 121),Z3512⟩,⟨(R u12 Z470 12),(R u85 Z1481 85),Z2418,Z3823⟩,⟨Z703,(R (R Z1656 u80 80) u128 128),(R u37 (R u21 Z2710 21) 37),Z3961⟩,⟨Z968,(R u101 Z1894 101),(R u58 (R u57 Z2956 57) 58),Z4033⟩⟩,⟨⟨⟨Z247,Z4127,Z247,Z247⟩,Z1222,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3578⟩,⟨Z512,Z1536,(R (R Z2486 u80 80) u128 128),Z3866⟩,⟨(R Z772 u80 80),(R u114 Z1754 114),(R u114 Z2797 114),Z3979⟩,⟨Z1018,(R u101 Z1941 101),(R (R (R Z3210 u110 110) u122 122) u128 128),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4056,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u92 Z1035 92),(R u37 Z1972 37),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z288,Z4132,Z288,Z288⟩,Z1227,Z2205,Z3616⟩,⟨(R u12 Z520 12),Z1541,(R u114 Z2583 114),Z3878⟩,⟨(R u16 (R u12 Z778 12) 16),Z1760,Z2811,Z3984⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4075,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1106 85),Z2029,Z3325⟩,⟨⟨Z346,(R Z4157 u124 124),Z346,Z346⟩,(R u92 Z1325 92),(R (R Z2299 u41 41) u61 61),Z3663⟩,⟨(R u16 (R u12 Z570 12) 16),Z1566,(R Z2641 u123 123),Z3906⟩,⟨(R u85 (R u65 Z862 65) 85),Z1810,Z2859,Z4003⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4096,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1166 85),Z2054,Z3437⟩,⟨(R u65 Z440 65),(R u92 Z1421 92),Z2399,Z3746⟩,⟨(R Z668 u69 69),Z1596,(R Z2671 u50 50),Z3947⟩,⟨(R u114 Z929 114),Z1858,(R u121 Z2940 121),Z4020⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4114,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1203,Z2135,Z3524⟩,⟨(R u12 Z475 12),(R u85 Z1493 85),Z2426,Z3830⟩,⟨(R (R Z720 u80 80) u110 110),(R u101 (R u65 Z1698 65) 101),Z2753,Z3966⟩,⟨Z980,(R u37 Z1906 37),(R u121 Z3143 121),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4062 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1062 85),(R u101 Z1987 101),Z3257⟩,⟨⟨(R Z296 u69 69),Z4137,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1233,(R Z2220 u123 123),Z3635⟩,⟨Z531,Z1545,(R (R u114 Z2591 114) u122 122),Z3885⟩,⟨(R u16 (R u12 Z784 12) 16),Z1774,Z2838,Z3988⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4079,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1110 85),Z2042,Z3335⟩,⟨⟨Z376,Z4161,Z376,Z376⟩,(R Z1339 u122 122),(R u101 Z2320 101),Z3670⟩,⟨(R Z642 u5 5),Z1580,(R Z2646 u123 123),Z3911⟩,⟨Z883,Z1817,(R Z2883 u64 64),Z4008⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4100,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1170 85),Z2058,Z3488⟩,⟨(R u65 Z449 65),(R (R u92 (R Z1444 u76 76) 92) u124 124),Z2411,Z3763⟩,⟨(R u16 Z672 16),Z1601,Z2679,Z3951⟩,⟨Z943,Z1868,(R u121 Z2944 121),Z4024⟩⟩,⟨⟨⟨Z179,Z4119,Z179,Z179⟩,Z1215,(R (R Z2164 u110 110) u122 122),Z3564⟩,⟨Z495,Z1511,Z2435,Z3858⟩,⟨(R u16 Z730 16),Z1723,(R Z2778 u50 50),Z3970⟩,⟨Z985,(R u37 Z1913 37),Z3158,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4066,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1076,(R u101 Z1997 101),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z332,Z4148,Z332,Z332⟩,(R u121 Z1271 121),Z2251,Z3645⟩,⟨Z554,Z1551,Z2613,Z3898⟩,⟨(R u16 (R u12 Z790 12) 16),Z1796,Z2842,Z3993⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4083,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1129,Z2046,Z3384⟩,⟨⟨Z402,(R Z4165 u124 124),Z402,Z402⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2354,Z3708⟩,⟨Z650,Z1585,Z2654,Z3917⟩,⟨(R Z906 u50 50),(R Z1842 u44 44),Z2897,(R Z4012 u124 124)⟩⟩,⟨⟨⟨Z139,Z4104,Z139,Z139⟩,Z1189,(R u121 Z2093 121),Z3505⟩,⟨(R u12 Z460 12),(R u21 Z1455 21),Z2415,Z3791⟩,⟨(R u16 Z684 16),(R u92 Z1633 92),(R u114 Z2686 114),(R Z3958 u124 124)⟩,⟨Z956,(R u101 Z1889 101),(R u58 (R u57 Z2950 57) 58),Z4030⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4123,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1219,(R (R Z2169 u110 110) u122 122),Z3574⟩,⟨Z505,Z1530,(R (R Z2483 u80 80) u110 110),Z3862⟩,⟨Z765,(R u114 Z1750 114),Z2793,Z3975⟩,⟨(R Z1013 u28 28),(R u101 Z1935 101),(R (R Z3206 u122 122) u128 128),Z4048⟩⟩⟩,⟨⟨⟨⟨Z35,Z4070,Z35,Z35⟩,(R u21 Z1083 21),Z2011,Z3319⟩,⟨⟨Z336,Z4153,Z336,Z336⟩,Z1282,(R (R Z2274 u76 76) u124 124),Z3656⟩,⟨Z558,Z1560,Z2626,Z3902⟩,⟨(R u16 Z801 16),Z1800,Z2852,Z3997⟩⟩,⟨⟨⟨Z88,Z4089,Z88,Z88⟩,(R u85 Z1156 85),Z2050,Z3420⟩,⟨Z406,(R u92 Z1372 92),Z2389,Z3721⟩,⟨Z660,Z1589,Z2664,Z3943⟩,⟨(R u114 Z924 114),Z1846,(R Z2909 u128 128),Z4016⟩⟩,⟨⟨⟨Z157,Z4110,Z157,Z157⟩,Z1199,(R u121 Z2106 121),Z3514⟩,⟨(R u12 Z471 12),(R u85 Z1482 85),Z2420,Z3826⟩,⟨Z705,Z1659,(R u37 (R u21 Z2716 21) 37),Z3962⟩,⟨Z969,(R u101 Z1895 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4034⟩⟩,⟨⟨⟨Z284,Z4128,Z284,Z284⟩,Z1223,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3579⟩,⟨(R u12 Z515 12),Z1537,(R (R (R Z2487 u80 80) u110 110) u128 128),Z3868⟩,⟨(R Z773 u80 80),(R u114 Z1755 114),(R u114 Z2798 114),Z3980⟩,⟨(R u92 Z1020 92),(R Z1957 u110 110),Z3211,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4058,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1038,Z1983,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z289,Z4134,Z289,Z289⟩,Z1228,Z2214,Z3619⟩,⟨(R u12 Z521 12),Z1542,(R u114 Z2586 114),Z3880⟩,⟨(R u16 Z781 16),Z1765,Z2814,Z3985⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4076 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1107 85),Z2030,Z3327⟩,⟨⟨(R Z347 u69 69),Z4158,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u92 Z1326 92),(R u101 Z2313 101),Z3665⟩,⟨(R u16 (R u12 Z576 12) 16),Z1571,(R Z2642 u123 123),Z3907⟩,⟨(R u85 (R u65 Z868 65) 85),Z1811,Z2875,Z4004⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4097 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1167 85),Z2055,Z3439⟩,⟨(R u65 Z441 65),(R u92 Z1422 92),Z2401,Z3752⟩,⟨(R Z669 u69 69),Z1597,(R u114 Z2674 114),Z3948⟩,⟨Z930,Z1865,(R u121 Z2941 121),Z4021⟩⟩,⟨⟨⟨Z173,Z4115,Z173,Z173⟩,Z1206,(R (R Z2139 u41 41) u44 44),Z3525⟩,⟨Z484,Z1496,Z2427,Z3831⟩,⟨(R (R Z721 u80 80) u110 110),(R u101 (R u65 Z1703 65) 101),Z2767,Z3967⟩,⟨Z981,(R u37 Z1907 37),(R u121 Z3144 121),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4063,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1065 85),(R u101 Z1988 101),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R Z298 u69 69),(R Z4138 u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1234,(R Z2221 u123 123),Z3639⟩,⟨Z532,Z1546,(R (R u114 Z2592 114) u122 122),Z3886⟩,⟨(R u16 Z787 16),Z1785,Z2839,Z3990⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4080,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1111 85),Z2043,Z3337⟩,⟨⟨Z395,(R Z4162 u124 124),Z395,Z395⟩,Z1341,(R u101 Z2322 101),Z3677⟩,⟨Z645,Z1582,Z2647,Z3914⟩,⟨Z894,Z1818,(R Z2884 u64 64),Z4009⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4101,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1171 85),Z2060,Z3489⟩,⟨(R u65 Z450 65),(R (R u92 (R Z1445 u76 76) 92) u124 124),Z2412,Z3784⟩,⟨(R u16 Z674 16),Z1606,Z2680,Z3952⟩,⟨Z944,Z1869,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4025⟩⟩,⟨⟨⟨Z180,Z4120,Z180,Z180⟩,Z1216,(R (R Z2166 u110 110) u122 122),Z3569⟩,⟨Z502,Z1516,(R u16 Z2439 16),Z3859⟩,⟨Z761,Z1727,(R u114 Z2790 114),Z3971⟩,⟨Z989,Z1931,(R (R Z3182 u61 61) u64 64),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4067,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1077 21),(R u101 Z1998 101),(R Z3263 u123 123)⟩,⟨⟨Z333,Z4150,Z333,Z333⟩,(R u121 Z1274 121),Z2254,Z3652⟩,⟨Z555,Z1553,(R (R Z2615 u49 49) u59 59),Z3899⟩,⟨(R u16 (R u12 Z794 12) 16),Z1797,Z2849,Z3994⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1131 21),Z2047,Z3397⟩,⟨⟨(R Z403 u80 80),(R Z4166 u124 124),(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2382,Z3716⟩,⟨Z651,Z1586,Z2655,Z3940⟩,⟨(R Z908 u50 50),(R Z1843 u44 44),(R Z2906 u128 128),Z4013⟩⟩,⟨⟨⟨Z141,Z4105,Z141,Z141⟩,Z1191,(R u121 Z2096 121),Z3508⟩,⟨(R u12 Z462 12),(R (R Z1470 u25 25) u61 61),Z2416,Z3793⟩,⟨(R u16 Z687 16),(R u92 Z1637 92),(R u114 Z2689 114),Z3959⟩,⟨Z959,(R u101 Z1890 101),(R u58 (R u57 Z2952 57) 58),(R Z4031 u124 124)⟩⟩,⟨⟨⟨(R Z192 u76 76),Z4124,(R Z192 u76 76),(R Z192 u76 76)⟩,Z1220,Z2170,Z3575⟩,⟨(R Z506 u76 76),Z1532,(R (R (R Z2484 u80 80) u110 110) u128 128),Z3863⟩,⟨Z767,(R u114 Z1752 114),Z2794,Z3977⟩,⟨(R Z1014 u28 28),(R u101 Z1937 101),(R (R (R Z3207 u110 110) u122 122) u128 128),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4072,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1103 85),Z2017,Z3321⟩,⟨⟨Z343,Z4154,Z343,Z343⟩,Z1288,(R (R Z2275 u76 76) u124 124),Z3658⟩,⟨(R Z559 u76 76),Z1562,Z2627,Z3903⟩,⟨Z830,Z1801,Z2853,Z3998⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4090,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1157 85),Z2051,Z3432⟩,⟨(R (R Z429 u25 25) u41 41),(R u92 Z1373 92),Z2390,Z3722⟩,⟨Z663,Z1591,Z2665,Z3944⟩,⟨(R u114 Z925 114),Z1853,(R Z2910 u128 128),Z4017⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4111 u124 124),(R u12 Z158 12),(R u12 Z158 12)⟩,Z1200,(R u121 Z2109 121),Z3515⟩,⟨(R u12 Z472 12),(R u85 Z1487 85),Z2421,Z3827⟩,⟨Z714,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2736 85) 101),Z3963⟩,⟨Z971,(R u101 Z1898 101),(R u121 Z3132 121),Z4035⟩⟩,⟨⟨⟨Z285,Z4129,Z285,Z285⟩,Z1224,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3591⟩,⟨(R u12 Z516 12),Z1538,(R u121 (R u114 Z2516 114) 121),Z3873⟩,⟨(R Z774 u80 80),Z1756,Z2799,Z3981⟩,⟨(R u92 Z1029 92),(R u37 Z1959 37),Z3231,Z4053⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
