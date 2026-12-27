import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2675390 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 125356405981236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3020201997) (lf 15906480325) (lf 16577781943)) (node (node (lf 112161729912964) (lf 15033262176) (lf 112161729912964) (lf 112161729912964)) (lf 3959857203) (lf 2040033) (lf 3383707)) (node (lf 118209782210711) (lf 8389107757) (lf 1612349146650951718) (lf 3244363)) (node (lf 99517413531813) (lf 97926681115943859833552900) (lf 7584210991) (lf 3359103))) (node (node (node (lf 2483200005) (lf 116561118134336) (lf 2483200005) (lf 2483200005)) (lf 4228243495) (lf 53331750395977) (lf 2072701)) (node (node (lf 6493974569610265067656) (lf 16913465468) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1387141674136010772) (lf 68725987057741) (lf 3375401)) (node (lf 4093911061) (lf 4362592303) (lf 136904835915977) (lf 3318163)) (node (lf 30239321546759) (lf 56630687883271) (lf 1657386792527724592) (lf 98966650126366))) (node (node (node (lf 4764803079) (lf 15436636262) (lf 4764803079) (lf 4764803079)) (lf 8781505959783715618958) (lf 6107603027) (lf 9445872513899808129212)) (node (lf 1220629) (lf 855784546461073558) (lf 745559) (lf 3522869)) (node (lf 4362346527) (lf 1441187619047702576) (lf 909419) (lf 3359079)) (node (lf 6715398561535624495238) (lf 1477220814650114056) (lf 811059) (lf 13423108168))) (node (node (node (lf 40133315338245) (lf 126458065109076) (lf 40133315338245) (lf 40133315338245)) (lf 132504104607919) (lf 1761367) (lf 1157563659344281824)) (node (lf 47832447049751) (lf 16845856923) (lf 59930162520101) (lf 3227973)) (node (lf 319523) (lf 565315) (lf 110016824868412175078228012) (lf 3482023)) (node (lf 792726454291169416) (lf 1794243) (lf 1728691) (lf 11274838056)))) (node (node (node (node (lf 1597573) (lf 138550545711156) (lf 1597573) (lf 1597573)) (lf 15906250925) (lf 663631) (lf 17249018089)) (node (node (lf 96216999387271) (lf 138553498501216) (lf 96216999387271) (lf 96216999387271)) (lf 12282405043) (lf 745555) (lf 3490065)) (node (lf 1237129) (lf 106115557138605) (lf 131407143297191) (lf 3375445)) (node (lf 125906229469349) (lf 125908377247941) (lf 132507192058063) (lf 3473791))) (node (node (node (lf 10000343173) (lf 12885778496) (lf 10000343173) (lf 10000343173)) (lf 7449468943) (lf 62128917192777) (lf 1711436586065690684)) (node (lf 7674638256168252850312) (lf 1098981675319574676) (lf 6241820749) (lf 3506473)) (node (lf 6241624085) (lf 106115691405495) (lf 132506789388489) (lf 3473761)) (node (lf 56628540137479) (lf 127008023060679) (lf 141303419347121) (lf 117658348077086))) (node (node (node (lf 10134560903) (lf 2031811) (lf 10134560903) (lf 10134560903)) (lf 62126769446959) (lf 14295916691) (lf 909375)) (node (lf 3556941829) (lf 1107989974220062870) (lf 6510321745) (lf 3506487)) (node (lf 6509830161) (lf 1441187618913386528) (lf 1925347) (lf 3506535)) (node (lf 22542605918217) (lf 13490512069) (lf 2056437) (lf 15033172003))) (node (node (node (lf 9731907719) (lf 16644735060) (lf 9731907719) (lf 9731907719)) (lf 132503030833321) (lf 1108003719927611542) (lf 3187075)) (node (lf 10671546515) (lf 4362575931) (lf 1603340847750348836) (lf 3211591)) (node (lf 1466531) (lf 1614019) (lf 139104396091597) (lf 3539315)) (node (lf 1044931881915941000) (lf 5436448837) (lf 16712114389) (lf 123156577386536)))) (node (node (node (node (lf 1335443) (lf 116560447045686) (lf 1335443) (lf 1335443)) (lf 12684992653) (lf 14027448519) (lf 8389615707)) (node (node (lf 113810124955783) (lf 16644866148) (lf 113810124955783) (lf 113810124955783)) (lf 12282388627) (lf 1810525) (lf 3211543)) (node (lf 87970997764232) (lf 864795044787683500) (lf 9076843046387410583718) (lf 3490133)) (node (lf 125905692565637) (lf 7822338331541218279556) (lf 1080995317913600174) (lf 10939924496))) (node (node (node (lf 11074117765) (lf 13423370312) (lf 11074117765) (lf 11074117765)) (lf 11879702671) (lf 132505178595529) (lf 141304224768237)) (node (lf 82814444134824463330082835) (lf 1499191) (lf 1135030266232520908) (lf 3309867)) (node (lf 1302559) (lf 106115691307167) (lf 136905372803273) (lf 3195235)) (node (lf 96218610196615) (lf 127008023044231) (lf 8892402629997261095088) (lf 131951999451166))) (node (node (node (lf 13355835527) (lf 123158724870216) (lf 13355835527) (lf 13355835527)) (lf 35737416572945) (lf 1744981) (lf 141304224751809)) (node (lf 12147925139) (lf 94905178124558541550665754) (lf 17248821457) (lf 3375425)) (node (lf 12953329823) (lf 141300197728433) (lf 62129722662989) (lf 3342701)) (node (lf 1333088032240467976) (lf 12175328519692063703106) (lf 2056439) (lf 1335403))) (node (node (node (lf 11342520453) (lf 126458199326806) (lf 11342520453) (lf 11342520453)) (lf 106114751733905) (lf 1761481) (lf 3260675)) (node (lf 12282224791) (lf 35738221977645) (lf 8707908163813707907236) (lf 3375433)) (node (lf 55528357437477) (lf 1613893) (lf 8855504637150434525356) (lf 3219847)) (node (lf 1532077) (lf 7315628109) (lf 16980549813) (lf 131952670539816)))) (node (node (node (node (lf 1409359877) (lf 126456051843126) (lf 1409359877) (lf 1409359877)) (lf 1433647) (lf 16040714383) (lf 16980599003)) (node (node (lf 1187857) (lf 16644882534) (lf 1187857) (lf 1187857)) (lf 1387141674136125476) (lf 8389369947) (lf 3227941)) (node (lf 120409073901723) (lf 35738356244535) (lf 136904835916005) (lf 3424599)) (node (lf 8412526040113556504708) (lf 56630151028807) (lf 62129856946225) (lf 125353990062096))) (node (node (node (lf 13221798021) (lf 14362894422) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 132506252353681) (lf 139104127525053)) (node (lf 10403111059) (lf 1396149973036711958) (lf 794711) (lf 3391797)) (node (lf 855771900802187406) (lf 864796144299262110) (lf 9150666052579048063176) (lf 3424613)) (node (lf 127004935774343) (lf 44535120453701) (lf 1007715) (lf 12215148598))) (node (node (node (lf 7305658333200028598407) (lf 16644636744) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751783081) (lf 12544200348022960848916) (lf 141303956250849)) (node (lf 117110136283269) (lf 16845873339) (lf 106993846205060452603936802) (lf 3506497)) (node (lf 12953329809) (lf 1153027620231151776) (lf 68726792429645) (lf 3375473)) (node (lf 97318121824393) (lf 1925325) (lf 2056419) (lf 2031779))) (node (node (node (lf 1155085) (lf 16644751446) (lf 1155085) (lf 1155085)) (lf 8855234388183685070992) (lf 1745097) (lf 3416479)) (node (lf 14429905047) (lf 68723839311917) (lf 1892455) (lf 3490121)) (node (lf 55528894341157) (lf 46734143692805) (lf 7584211047) (lf 3441021)) (node (lf 1053944579064430754) (lf 14832771277) (lf 16712130791) (lf 13087703092))))) (node (node (node (node (node (lf 1106053) (lf 126455917625396) (lf 1106053) (lf 1106053)) (lf 7315234853) (lf 13758931085) (lf 16577650871)) (node (node (lf 1171471) (lf 15772418144) (lf 1171471) (lf 1171471)) (lf 3557187603) (lf 2040009) (lf 3178761)) (node (lf 118209782145159) (lf 106115557187765) (lf 13208364209366475784230) (lf 3293515)) (node (lf 95119098552453) (lf 125907840344261) (lf 7449927759) (lf 3383707))) (node (node (node (lf 4630683653) (lf 117660629778496) (lf 4630683653) (lf 4630683653)) (lf 7449468967) (lf 62127843418185) (lf 68727732019293)) (node (lf 7674566190327676371080) (lf 103915996881045) (lf 6510321741) (lf 3408169)) (node (lf 6241394709) (lf 4228341815) (lf 136904835915945) (lf 3375457)) (node (lf 56628540153895) (lf 98530627489893313900199942) (lf 141303419363565) (lf 105563719991326))) (node (node (node (lf 2617434119) (lf 1597547) (lf 2617434119) (lf 2617434119)) (lf 1450033) (lf 5704933395) (lf 9335178535360133824700)) (node (lf 3556941843) (lf 1107989974220161190) (lf 712783) (lf 3359031)) (node (lf 6509830175) (lf 1441187619047702560) (lf 876643) (lf 3408231)) (node (lf 8486285992611741450374) (lf 1477224663142154248) (lf 679987) (lf 14228414548))) (node (node (node (lf 40134925950981) (lf 14227955796) (lf 40134925950981) (lf 40134925950981)) (lf 132503030849681) (lf 5839052823) (lf 1157563658807279808)) (node (lf 47832446984199) (lf 9224227824150620029082) (lf 1603340847750594628) (lf 3293509)) (node (lf 811043) (lf 581699) (lf 139104396091621) (lf 3539313)) (node (lf 1044931881915957412) (lf 1925339) (lf 9224480056518695862450) (lf 13087604776)))) (node (node (node (node (lf 1204359) (lf 105565330604086) (lf 1204359) (lf 1204359)) (lf 12684992677) (lf 647239) (lf 1153058410315284712)) (node (node (lf 96217938927759) (lf 126459138850916) (lf 96217938927759) (lf 96217938927759)) (lf 12550840499) (lf 6107586587) (lf 3522833)) (node (lf 1319061) (lf 139101174472885) (lf 9076870068535266394310) (lf 3391829)) (node (lf 125905424130181) (lf 125907840311429) (lf 132507192058031) (lf 3506559))) (node (node (node (lf 11074084997) (lf 131954281152576) (lf 11074084997) (lf 11074084997)) (lf 91277957943850287122137102) (lf 53331750363153) (lf 1711436586065559612)) (node (lf 7674638256168252833928) (lf 1098977826827436180) (lf 8389369941) (lf 3522857)) (node (lf 6241624077) (lf 106115691405471) (lf 132506789388457) (lf 3490145)) (node (lf 88858040197222780681601030) (lf 127007083520135) (lf 141303419314385) (lf 123155906297886))) (node (node (node (lf 11208302727) (lf 16913031292) (lf 11208302727) (lf 11208302727)) (lf 35737416605737) (lf 14698602707) (lf 210014909087806)) (node (lf 5704425477) (lf 9076653868811560468630) (lf 6510223393) (lf 3522871)) (node (lf 6510092321) (lf 141300197744829) (lf 2056427) (lf 3539303)) (node (lf 26940786647049) (lf 13490512009) (lf 2007267) (lf 15033720928))) (node (node (node (lf 11342520455) (lf 138552693194836) (lf 11342520455) (lf 11342520455)) (lf 106114751766673) (lf 16711868629) (lf 3195139)) (node (lf 12282159251) (lf 68723839311931) (lf 130307766132901) (lf 3227975)) (node (lf 1859747) (lf 1630403) (lf 139104396091565) (lf 3252619)) (node (lf 385069) (lf 6241787981) (lf 16712114357) (lf 125355600674856)))) (node (node (node (node (lf 1597587) (lf 117659958689846) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 16040730831) (lf 8389615675)) (node (node (lf 113811198828687) (lf 138553766936676) (lf 113811198828687) (lf 113811198828687)) (lf 6863008549520194945170) (lf 53332555817045) (lf 3277079)) (node (lf 2080595987) (lf 1135012671898730668) (lf 9076870068535266164902) (lf 3539285)) (node (lf 125906229436549) (lf 8412634141899923931268) (lf 1076488969238724782) (lf 13087408144))) (node (node (node (lf 13221601413) (lf 14227767363) (lf 13221601413) (lf 13221601413)) (lf 16040468655) (lf 132506252353743) (lf 139105067180221)) (node (lf 10134659219) (lf 30239992635415) (lf 6510305367) (lf 3326251)) (node (lf 2214846487) (lf 105015911309471) (lf 136905372803241) (lf 3309923)) (node (lf 127005338443943) (lf 7896134315035445444742) (lf 9445818464107209818288) (lf 16644292638))) (node (node (node (lf 11208417415) (lf 125357748158536) (lf 11208417415) (lf 11208417415)) (lf 62126769446953) (lf 1531274456545771588) (lf 141304224686305)) (node (lf 117110136283283) (lf 12819341499) (lf 1153045214430625952) (lf 3408193)) (node (lf 15100813471) (lf 141300197728417) (lf 62129722662957) (lf 3211631)) (node (lf 1333091880732508168) (lf 1695949) (lf 2023651) (lf 1925283))) (node (node (node (lf 110512261111941) (lf 14362173526) (lf 110512261111941) (lf 110512261111941)) (lf 132504104607913) (lf 2040023) (lf 3293443)) (node (lf 14429708439) (lf 4362575925) (lf 9003056068993060733092) (lf 3408201)) (node (lf 29139809902597) (lf 46734412161093) (lf 9298240007368015970476) (lf 3375485)) (node (lf 1532079) (lf 7315496973) (lf 16443547861) (lf 16644374568)))) (node (node (node (node (lf 2483101701) (lf 131953610063926) (lf 2483101701) (lf 2483101701)) (lf 3288719399) (lf 1712209) (lf 16980598971)) (node (node (lf 82209907429036952849072140) (lf 2031723) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1387141674136125460) (lf 53332555767885) (lf 3309861)) (node (lf 119859250970779) (lf 4362592315) (lf 128108608659625) (lf 3473751)) (node (lf 1368103) (lf 56630687899719) (lf 1657386792662171728) (lf 131951059927056))) (node (node (node (lf 7231862348606289805445) (lf 15033172035) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819226767) (lf 8855446076609906966728) (lf 9445872513900345131228)) (node (lf 14161207443) (lf 1396146124410372118) (lf 6510272543) (lf 3424565)) (node (lf 855771900802154638) (lf 860289795624386718) (lf 9150666052579047833768) (lf 3457381)) (node (lf 127005875364007) (lf 40136939708425) (lf 1007699) (lf 12886237248))) (node (node (node (lf 1122313) (lf 117661971955796) (lf 1122313) (lf 1122313)) (lf 97318524493969) (lf 1531274456545656852) (lf 141303956250817)) (node (lf 954862087049461892) (lf 12819325083) (lf 15504023779) (lf 3522881)) (node (lf 15101075617) (lf 1153027620231053472) (lf 110016824881924623630630956) (lf 3408241)) (node (lf 128104984289447) (lf 1695939) (lf 2056371) (lf 16912769148))) (node (node (node (lf 9887797121270329483268) (lf 138552827412566) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8855301943827497320592) (lf 2040021) (lf 3449251)) (node (lf 100615985488019) (lf 8389140541) (lf 1612349146651181126) (lf 3539273)) (node (lf 55528894275589) (lf 55531042086981) (lf 62129856897103) (lf 3473789)) (node (lf 1417261) (lf 15906513101) (lf 16712130775) (lf 109963242962996))))) (node (node (node (node (node (lf 1204357) (lf 131953475846196) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 15906611405) (lf 17249018103)) (node (node (lf 9961593105864873598982) (lf 131956428636256) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3959873587) (lf 1117015867253227720) (lf 3178765)) (node (lf 1237141) (lf 139101174472891) (lf 128108608413863) (lf 3342667)) (node (lf 125905692598437) (lf 125908377215173) (lf 7449927727) (lf 3408255))) (node (node (node (lf 4630814725) (lf 123158187999296) (lf 4630814725) (lf 4630814725)) (lf 4228243471) (lf 44535388905489) (lf 68726792364093)) (node (lf 7674638247921714299016) (lf 846776247694688404) (lf 8389402717) (lf 3424553)) (node (lf 6241624097) (lf 4228309039) (lf 128108608430249) (lf 3408225)) (node (lf 56627600613383) (lf 98531217821735768159698950) (lf 141303419363537) (lf 13087522846))) (node (node (node (lf 4764917767) (lf 16107724912) (lf 4764917767) (lf 4764917767)) (lf 35737416622121) (lf 6107586579) (lf 9445872510601273245884)) (node (lf 5704425491) (lf 1107989974220161174) (lf 712735) (lf 3408183)) (node (lf 53330676293663) (lf 11806208975238779502624) (lf 1941739) (lf 3424615)) (node (lf 8486322024707295297670) (lf 1477224663142137864) (lf 1666398938913718322) (lf 14362001443))) (node (node (node (lf 40134926016521) (lf 15772319828) (lf 40134926016521) (lf 40134926016521)) (lf 106114751766697) (lf 1540278906820018198) (lf 1157561459784024256)) (node (lf 10256632915856606773254) (lf 1548349) (lf 1603340847750594596) (lf 3342661)) (node (lf 1351843) (lf 680003) (lf 132507057823949) (lf 3359091)) (node (lf 1044928033423917192) (lf 1053962173398220994) (lf 16980582645) (lf 116559507521576)))) (node (node (node (node (lf 1335431) (lf 13087719478) (lf 1335431) (lf 1335431)) (lf 11611185293) (lf 7449731143) (lf 2056315)) (node (node (lf 113810124972175) (lf 15301697636) (lf 113810124972175) (lf 113810124972175)) (lf 12148170899) (lf 14832853147) (lf 3522835)) (node (lf 1220745) (lf 139101174472877) (lf 9076870068535266394278) (lf 3424597)) (node (lf 99517413499013) (lf 125908377182341) (lf 132507191861423) (lf 3539327))) (node (node (node (lf 13221568645) (lf 16644571200) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 62127843385361) (lf 14020088513050138345532)) (node (lf 1204243) (lf 9002857884217955877012) (lf 139103322218715) (lf 3162411)) (node (lf 10478164998020239933460) (lf 106115691372719) (lf 136904835899561) (lf 3514795)) (node (lf 88859811084653856798556166) (lf 127008023109831) (lf 9445818464107210014928) (lf 125354929586206))) (node (node (node (lf 13355786375) (lf 116561655005256) (lf 13355786375) (lf 13355786375)) (lf 62125695672361) (lf 14430134419) (lf 141304224751857)) (node (lf 5704687637) (lf 4228358203) (lf 1585320401323032608) (lf 3359035)) (node (lf 53330676293649) (lf 141300197744817) (lf 1941613) (lf 3178861)) (node (lf 10920688686960707141640) (lf 14027399365) (lf 2007251) (lf 15302156388))) (node (node (node (lf 9731907717) (lf 123159664394326) (lf 9731907717) (lf 9731907717)) (lf 132504104607917) (lf 1761493) (lf 3227907)) (node (lf 14429642899) (lf 4094124085) (lf 9003074085041039229124) (lf 3293511)) (node (lf 1351717) (lf 1728707) (lf 139104127590605) (lf 3449251)) (node (lf 10994736881380318609442) (lf 7315529805) (lf 16980549861) (lf 126455112319016)))) (node (node (node (node (lf 873787397950718084) (lf 123157516910646) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218125) (lf 16040714439) (lf 1007675)) (node (node (lf 927837190414786694) (lf 15435915366) (lf 927837190414786694) (lf 927837190414786694)) (lf 1482805) (lf 68725718605909) (lf 3522845)) (node (lf 102815008776339) (lf 1135011022429913260) (lf 9076870067985174806694) (lf 3359063)) (node (lf 6641602578041397330052) (lf 1630279) (lf 1974385) (lf 117657408552976))) (node (node (node (lf 11074183301) (lf 14228676692) (lf 11074183301) (lf 11074183301)) (lf 12819226791) (lf 132506252353741) (lf 139105067049149)) (node (lf 10403094675) (lf 34638307581975) (lf 794715) (lf 3359023)) (node (lf 720663361889681550) (lf 105015642808479) (lf 132506789159081) (lf 3375461)) (node (lf 100616656707719) (lf 8486430125394151096454) (lf 9445818464106941382832) (lf 11275624488))) (node (node (node (lf 13355901063) (lf 126457259802696) (lf 13355901063) (lf 13355901063)) (lf 62125695639569) (lf 1531274456545771540) (lf 141304224686273)) (node (lf 12147925125) (lf 12685107379) (lf 1859683) (lf 3440961)) (node (lf 106113677910161) (lf 869299194305052832) (lf 68727060930637) (lf 3285391)) (node (lf 1333091880732491784) (lf 1679555) (lf 2023635) (lf 16107462768))) (node (node (node (lf 11342585993) (lf 15772336214) (lf 11342585993) (lf 11342585993)) (lf 132503030800529) (lf 1843413) (lf 3326211)) (node (lf 12282159239) (lf 68723839311925) (lf 9003074083391570215076) (lf 3424585)) (node (lf 55528894308389) (lf 55530505183301) (lf 9298226494919463764140) (lf 3391869)) (node (lf 1925295) (lf 100344827939109294114897932) (lf 16443547829) (lf 100067638165556)))) (node (node (node (node (lf 4630585349) (lf 16644489270) (lf 4630585349) (lf 4630585349)) (lf 4228259887) (lf 53331750412361) (lf 16846119099)) (node (node (lf 82209907429036952849072136) (lf 2031851) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1387137825643986964) (lf 68725987057749) (lf 3227943)) (node (lf 119859250946194) (lf 35738356211759) (lf 136905372803303) (lf 3490135)) (node (lf 30239724216359) (lf 47833655336967) (lf 1657386792662171696) (lf 16644177936))) (node (node (node (lf 1105927) (lf 15033983072) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 8265082710607389065360) (lf 9445872513900345131196)) (node (lf 14161240211) (lf 1396149973036613654) (lf 794703) (lf 3473717)) (node (lf 855771350710796430) (lf 1581121) (lf 9150666052578913616040) (lf 3506533)) (node (lf 127005338427527) (lf 44535120437257) (lf 1007667) (lf 1335363))) (node (node (node (lf 40133315338247) (lf 123159530176596) (lf 40133315338247) (lf 40133315338247)) (lf 132503030849705) (lf 14832804037) (lf 141303956119745)) (node (lf 1237015) (lf 16845889723) (lf 8634112179769926238370) (lf 3547567)) (node (lf 123708011454609) (lf 1153027620096835744) (lf 110016382146554406048989228) (lf 3441009)) (node (lf 128104447402121) (lf 1794255) (lf 1859795) (lf 98967321215016))) (node (node (node (lf 95117487743109) (lf 125359358771296) (lf 95117487743109) (lf 95117487743109)) (lf 1466419) (lf 16711950537) (lf 3514795)) (node (lf 118209782145171) (lf 4094074925) (lf 1612349146651181094) (lf 3162443)) (node (lf 88253503491431971867082756) (lf 55531042021381) (lf 62129856897071) (lf 3506557)) (node (lf 4094042157) (lf 14027432077) (lf 16712130743) (lf 117659824472116))))) (node (node (node (node (node (lf 1335429) (lf 16644472884) (lf 1335429) (lf 1335429)) (lf 12685025453) (lf 15906480269) (lf 17249018101)) (node (node (lf 87420906365063) (lf 16644833376) (lf 87420906365063) (lf 87420906365063)) (lf 3691405331) (lf 761947) (lf 3326223)) (node (lf 1319063) (lf 139100906021045) (lf 127008828350631) (lf 3391821)) (node (lf 99517145063557) (lf 125907571875973) (lf 110620845065368920025317422) (lf 3441023))) (node (node (node (lf 9463472261) (lf 126456722931776) (lf 9463472261) (lf 9463472261)) (lf 7449600047) (lf 62128917192781) (lf 1711436586065690716)) (node (lf 7674638256168252850316) (lf 1098981675319574692) (lf 68725718556749) (lf 3457321)) (node (lf 4093812749) (lf 4228309023) (lf 136905372803301) (lf 3440993)) (node (lf 56628540203047) (lf 127007486189767) (lf 141303419363505) (lf 109961766567966))) (node (node (node (lf 4765048839) (lf 2031683) (lf 4765048839) (lf 4765048839)) (lf 62125695688745) (lf 14698586323) (lf 1007679)) (node (lf 46732801122323) (lf 1107986125593821334) (lf 1843297) (lf 3473719)) (node (lf 4362346513) (lf 1441187619047604256) (lf 1958123) (lf 3457383)) (node (lf 1384489) (lf 114912455614661) (lf 2023669) (lf 14362632278))) (node (node (node (lf 9740061023700435124228) (lf 131955623329876) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 97318390276241) (lf 14430036119) (lf 3162371)) (node (lf 10256777031044682629126) (lf 35738222026805) (lf 1603336999258325028) (lf 3162439)) (node (lf 1368227) (lf 811075) (lf 132507057823917) (lf 3391859)) (node (lf 1044931881915957384) (lf 1679437) (lf 16712114405) (lf 117659019165736)))) (node (node (node (node (lf 1597575) (lf 109963377180726) (lf 1597575) (lf 1597575)) (lf 15906218149) (lf 909391) (lf 1024123)) (node (node (lf 96217938911367) (lf 15772450916) (lf 96217938911367) (lf 96217938911367)) (lf 12550856883) (lf 14698569883) (lf 3162391)) (node (lf 1319049) (lf 139100905971885) (lf 8781695141208057757862) (lf 3473749)) (node (lf 125906229502117) (lf 8412670172896167502018) (lf 131407143362735) (lf 86871082516496))) (node (node (node (lf 10000375941) (lf 138551351017536) (lf 10000375941) (lf 10000375941)) (lf 12819243183) (lf 62128917192721) (lf 1711436585126035516)) (node (lf 1543675923) (lf 1098981675319459988) (lf 139103322218701) (lf 3244331)) (node (lf 10478164998020239884300) (lf 106115691372703) (lf 128108474212521) (lf 3539297)) (node (lf 100617059377319) (lf 127007486173319) (lf 9445818464107210014896) (lf 126454441230366))) (node (node (node (lf 11208351879) (lf 117661166649416) (lf 11208351879) (lf 11208351879)) (lf 62126769446957) (lf 8043744303020015894674) (lf 141304224751841)) (node (lf 46732801122309) (lf 8254906427) (lf 17248821469) (lf 3350935)) (node (lf 10805829777) (lf 106115557105825) (lf 68727060930661) (lf 3309933)) (node (lf 1333091880732508196) (lf 13490495625) (lf 2007219) (lf 15436374118))) (node (node (node (lf 92918464454789) (lf 125358687682646) (lf 92918464454789) (lf 92918464454789)) (lf 132503030833297) (lf 1843415) (lf 3252619)) (node (lf 10671546503) (lf 8389107771) (lf 9003074085041039229092) (lf 3342663)) (node (lf 29140078370853) (lf 1859779) (lf 139104127590573) (lf 3187075)) (node (lf 1433773) (lf 7315497029) (lf 16980549845) (lf 11275165736)))) (node (node (node (node (lf 1089541) (lf 125356540198966) (lf 1089541) (lf 1089541)) (lf 8707709976289488437388) (lf 13893165199) (lf 8255135803)) (node (node (lf 927837191354310790) (lf 131956831289446) (lf 927837191354310790) (lf 927837191354310790)) (lf 29140480991253) (lf 6241869909) (lf 3178789)) (node (lf 120407194820755) (lf 1564735) (lf 132506789404901) (lf 3408215)) (node (lf 8412490009117514285188) (lf 47834058006599) (lf 62129856946257) (lf 123154966773776))) (node (node (node (lf 13221666949) (lf 14362001475) (lf 13221666949) (lf 13221666949)) (lf 11745419407) (lf 123709085556881) (lf 141304224653501)) (node (lf 14161191059) (lf 1396149973036711974) (lf 6510272591) (lf 3375413)) (node (lf 855771900802187414) (lf 864796144299327662) (lf 136904835670185) (lf 3391845)) (node (lf 127005875314855) (lf 1646665) (lf 9445818463007429755056) (lf 12080930868))) (node (node (node (lf 13356032135) (lf 13422649416) (lf 13356032135) (lf 13356032135)) (lf 62126769446929) (lf 1531270608053633044) (lf 141304224555201)) (node (lf 14295670933) (lf 12685107355) (lf 6913040483) (lf 3473729)) (node (lf 123708011454623) (lf 1153027620231151792) (lf 68727060930605) (lf 3342703)) (node (lf 97318121824421) (lf 1794253) (lf 2023603) (lf 2031651))) (node (node (node (lf 7379454313395251101828) (lf 131955757547606) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132504104607889) (lf 16711852233) (lf 3350935)) (node (lf 14429642887) (lf 4362575917) (lf 9003074085041038983332) (lf 3457353)) (node (lf 55528088969221) (lf 55531042054213) (lf 1957999) (lf 3416479)) (node (lf 1532067) (lf 14027432133) (lf 16443416757) (lf 105565196386356)))) (node (node (node (node (lf 2483134469) (lf 13087801408) (lf 2483134469) (lf 2483134469)) (lf 7449485359) (lf 62127843434569) (lf 1135045110511911098)) (node (node (lf 82209907429036952849055752) (lf 16644964464) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11363464594523139899412) (lf 6510321749) (lf 3309863)) (node (lf 6241394715) (lf 4362592311) (lf 132506789404841) (lf 3539287)) (node (lf 56628003282983) (lf 56629748359175) (lf 1657386792661942320) (lf 10940039198))) (node (node (node (lf 1543577607) (lf 15302418532) (lf 1543577607) (lf 1543577607)) (lf 16040452239) (lf 5839167571) (lf 9445872513900345000124)) (node (lf 7748434236364146507923) (lf 11437260579116744491030) (lf 794655) (lf 3506485)) (node (lf 1318945) (lf 35738356260913) (lf 893035) (lf 3539301)) (node (lf 127005875298439) (lf 1477224663142154308) (lf 811091) (lf 1597603))) (node (node (node (lf 40134925950983) (lf 125358553464916) (lf 40134925950983) (lf 40134925950983)) (lf 106114751783057) (lf 9003002017000365523092) (lf 141303419248833)) (node (lf 47832446984211) (lf 12550824091) (lf 1876069) (lf 3178821)) (node (lf 303139) (lf 1597507) (lf 110016824881924623630434348) (lf 3457393)) (node (lf 128104447385737) (lf 1925327) (lf 1859763) (lf 100066832859176))) (node (node (node (lf 112161729937549) (lf 126458870415456) (lf 112161729937549) (lf 112161729937549)) (lf 3691421747) (lf 1843401) (lf 3547567)) (node (lf 100615985488007) (lf 8389107765) (lf 1612345298024710182) (lf 3195211)) (node (lf 88255274378863047984037892) (lf 97926090784102505085681668) (lf 7584211023) (lf 3539325)) (node (lf 7315267629) (lf 14832738501) (lf 16577781975) (lf 123157382692916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb0616085d70591 0xaba164c76d0e4d 0xb12152c2a50b9e 0x1ddc39b48a38512) (w 0x19142e48640914b 0x19163c187148c83 0x1e0c36148a78de2 0x22ae3bb87749153)) (q (w 0x172c27b48ad8e4a 0x67415b44f189e2 0x1abc0bf81ed064a 0x19b4334866f0d2e) (w 0x25227bc0010cce 0x177c28648af847e 0x15e432548b18bae 0x22d621f84549167))) (q (q (w 0x22de06880d50029 0x5245cc7830f01 0x119245dc0e901de 0x1d6a45ec43f01c2) (w 0x166c31388bf9156 0xa44147811c9183 0x20242b188009187 0x17c445048c5900a)) (q (w 0x193c41248c78bd6 0x197441748c98ca2 0x18ea465c8c91112 0xcc40fc48cd8ba2) (w 0x135c27d432b8656 0x120c2408850919f 0x234e23f885891a3 0x1c2246ac8d1110e)))) (q (q (q (w 0x20b246bc7150f06 0x236644387b302ae 0x1bfa46dc7770da5 0x5443d548dd8ee2) (w 0x235c22b48df82b6 0x1a043b285c491c3 0x238e0a987b28ecb 0x1c6a472c76d0d75)) (q (w 0x139a473c7470ec2 0x1ddc38548e98b7e 0x1cae396872a91d7 0x236c35c48ed8db2) (w 0x23c630182c491df 0x1c32479c0190539 0x1afc14e48f58eda 0x133247bc7110cfa))) (q (q (w 0x23e638586790e4a 0xd2247dc60f0c95 0x1e0c36848fd8da6 0x24063c1877291ff) (w 0x1b42072c69101c9 0xd1c15b89039152 0x241e2eb82a8920b 0x7e2348c69101cd)) (q (w 0x9cc1ae490984ca 0x243636182b69217 0x1d04487c7830eb1 0x17ac2f288089223) (w 0x201c06b88689227 0x245e2b18640922b 0x173c48cc5db0c79 0x17942f788689237))))) (q (q (q (q (w 0x1ac439087028bdf 0x201a48ec1ed07a2 0xb1a48fc5f10bca 0xc2c31f4921836a) (w 0x19dc35949238be2 0x6d416046b383da 0x139a493c32f124b 0x186c0fc49298b82)) (q (w 0x24b610281f89257 0x52497c7770d71 0x1afa424c7d91092 0x115a498c7110e5a) (w 0x24ce13f88f791ee 0x24d6238848310f1 0x24d442c8473109d 0x24e63b0870e926f))) (q (q (w 0x139c22b893b8e76 0x6dc3008512927b 0x25060d782c0927f 0x116247fc8ff0f01) (w 0x116a22cc29f0b86 0x1cb4388494391f2 0x251e4988456928b 0x2526436815b1045)) (q (w 0x7924a5c27303d1 0x1d024a6c16502ce 0x254639a894f8f06 0x7b24a9c5c308ad) (w 0x243c3c046b18d62 0x6040f447818c96 0x9a42db490f84ca 0x1e9400a49558ad6)))) (q (q (q (w 0x3dc076879f8f3e 0x22ec3d447a581e6 0x22ee3d287c71072 0x213a4abc603058d) (w 0xd0a1d3c3ad074e 0x1db43bc49599206 0x257618f834292b7 0xa6c35c86790da6)) (q (w 0x1294315495f84fe 0x21ec328882292c3 0x24124b1c2ff05e6 0x193443b831f04a6) (w 0x183c3bc862a920b 0x183c31549658cf6 0x25a62ba85b092cf 0x18ac15b88a90ee5))) (q (q (w 0xada4b5c60f063e 0x256415b496d863e 0x236c3ba4959863e 0x1ddc35148db8686) (w 0x1db436a496f8d72 0x10042b949718d4a 0x187630e85e292e7 0x1d4a4bac5c30535)) (q (w 0x23762c383d111ba 0x1c663c3876d0e31 0x1c9c4bbc76d0de9 0x19b24bdc3c312f3) (w 0x4357897d8ed6 0x13cc107857292ff 0x83c0f4498189da 0x7e24c1c5730412)))))) (q (q (q (q (q (w 0x1db43524985861e 0x16840e7875d130f 0x13b4279854d02da 0x261618389849313) (w 0x25f4380498b8552 0x7324bec3d10002 0x736393867b0d4a 0x1c9e26688ad0c55)) (q (w 0xa624c6c38d1301 0xa24155498f84fe 0x1c2c3bb86f29323 0x1a06340890c9327) (w 0x13ba486c56d09d9 0x170415b49958ada 0x266613f82b6932f 0x139a4cdc14b068d))) (q (q (w 0xb6c19b499d82ea 0x19d219bc13b026a 0xa3405f46758cee 0x8242d489728cef) (w 0x62427781e909e6 0x114c2df84e292e7 0x1cde33c870b0e6e 0xaa4199820b03f1)) (q (w 0x267e14488a30556 0x1c724d0c28f0bc5 0x1b2636489a38e5a 0x7e24d2c175039d) (w 0x183c31349a7851e 0x26ae18f89989353 0x26b624f80cd08a9 0x13324d7c17509d1)))) (q (q (q (w 0x170c22948ad915a 0x26ce46d862a9363 0xa6c4dac8ef0685 0x16d410485ac936f) (w 0xaea4dcc5ad0aea 0x155c31449bb8d92 0x26fe39686f8937b 0x74c1e189c18d52)) (q (w 0x18a24e1c2530852 0xddc22949c58b32 0x27262f5860a938f 0x116c4e5c8f50ef1) (w 0x13cc2a683710c4e 0x16ec22a49cd89de 0x1de438889cf8c56 0x1aec35f867b0cfa))) (q (q (w 0x19bc33680008cfb 0x19ec38684548cdb 0x18ac14d87790b86 0x179c276466f8cfa) (w 0x183c17f866e8cf7 0xfec2ba46bb893a 0x1ea21fdc5af0b6a 0x274625c8575897e)) (q (w 0x200230ec44b0c39 0x203a4e9c7fb06ee 0x189a4eac81706ee 0x269c16249d787de) (w 0xa9a4ecc1670376 0xb2435249db8512 0x1a9616e85e28593 0x1b2a355c67f0d55))))) (q (q (q (q (w 0xa3400a46cb8cfe 0x277e0d981f893bb 0x1fdc2a7865b1009 0xc5c32549e19002) (w 0x279621483c293c7 0x7b2360c67f0d81 0x63c4ed497f92fe 0x27a64bc84cc93cf)) (q (w 0x7b24f5c67d0535 0x272c22a46af8d5e 0x1c041e849ed8c4e 0x27be18181f88e03) (w 0xabc154818713b9 0x27c62dd862a93bb 0x19e4385877508a6 0x1d7e3b0875e93e7))) (q (q (w 0x13342d089f58e52 0x13344bc83be93ef 0x27ee214837713f3 0x10a44fec377077d) (w 0x280624f894293ff 0x2692501c8a50de5 0x19fc3b149a584a6 0xaa233fc6db0b42)) (q (w 0x82c1544a05806a 0x28261798958940f 0x115a505c7610ded 0x1c2c22d4a0d9326) (w 0x15bc2774a0f8cf2 0x284e24d84529423 0x199e33486670001 0x1192334c7610d4d)))) (q (q (q (w 0x1dd44b349bb9376 0x285e3698679142b 0xdc42294a1992ba 0x7e431889a09437) (w 0x287621488769343 0x59c0d9898513b9 0xa244c54a1f8bca 0x1f9a4c5c1670382)) (q (w 0xe342794a218972 0x198c0c989689447 0xaa4152828d002a 0x117a4b4c5eb0c16) (w 0x37409d44b18962 0xa6c2de862a944b 0x19e633c86b90eea 0xe9e1d68a1d074d))) (q (q (w 0x1ae622482910bc5 0x1332316c60f0c59 0x1ff2476c34711da 0x289e2398a1d8972) (w 0xc4482827d0555 0x2a4052813f0102 0x270c02d80650f2a 0x24dc3f388771026)) (q (w 0x241632684730972 0x2414514c4b91045 0x262c0f7822d0376 0xe540cd8651143e) (w 0x105c20883d307be 0x22dc24184730766 0x24161b5805702ce 0x24144c5c4b910f5))))))) (q (q (q (q (q (q (w 0x182c4898473144e 0x241648985050bf2 0x28a50fc5e51315 0x11cc4c54a2b80da) (w 0x284422789a09317 0xe4401c800509de 0x113c2f1438f871e 0x7e40ca828f000a)) (q (w 0x13b427986310ade 0x27f44e089a4800b 0x21dc1d3882310de 0x12e41ca89370fce) (w 0x1934328838f000a 0x6ec14a81671316 0xecc30383dd07a6 0x141c239805706d6))) (q (q (w 0x17e40cd8905036e 0x12e442d40058a0a 0x162398005071f 0x143058473143d) (w 0xeca002c5050bf2 0x120c00283df08e6 0x1602b836b08f6 0x2a405083fd0875)) (q (w 0x26ac4ff880e8c63 0x1d8439686c70df2 0x1a9e4d286a70d52 0x2a24d0c4b910ed) (w 0x95c3ca89a580ea 0x27fe0a583470486 0x1b444ff813f1411 0xc7c4d586c30f06)))) (q (q (q (w 0x104425c881304fe 0x15c1b583b3082e 0x182c326819b1342 0x1448285050bf2) (w 0xcc1c846c388e6 0x1e5443780a51312 0x216c02d80650d4e 0x213c1d389c308f6)) (q (w 0xe544d082530972 0x105c20883d306d6 0x1a9c32685b48d4f 0x1b0c0e08a21045a) (w 0x141c28281670336 0x104400289050a12 0x15c1b584730766 0x182c3288a28800b))) (q (q (w 0x11cc28285f9000a 0x11cc50f898b0906 0xbfc06689ea800b 0x1b0e066866e8d4f) (w 0x189a482c9b50531 0xbfc36149898a9e 0x143078005093a 0x11ec239885a8d87)) (q (w 0x1b0c4d0c4b91317 0xb8416f85e28d87 0xb86128834885bf 0x1b2615f86c908c9) (w 0x26224dac14f0151 0x1b0c51349c38efa 0xd2c4ee81c08d87 0xdac0b38235065e))))) (q (q (q (q (w 0xb7c08e49eb80ae 0x4e409d80e9089e 0x12fc3d4815113d6 0xdac02b8167116e) (w 0xc244f749eb8bd6 0x12e44f5882293df 0x105c1ee847b0a0e 0x17e436184830766)) (q (w 0x141e02b847306d6 0x25a24f5c20b0625 0x540e0818d045a 0xa94154828d0512) (w 0x25a62f5816713ba 0x27760f781f30625 0x1044283833d12d2 0x120c1d983df07a6))) (q (q (w 0x1b0c0b388b708e6 0x141428484c70c42 0x142fc836b00ae 0x269613a89a493ff) (w 0x26940e080f1133d 0x10ac3d48795029e 0x52c39284cd097e 0x59c49b8a150eee)) (q (w 0x198c25c849d0bd6 0x25a417289a113fe 0x104420b8507067a 0x120c1d983df07a6) (w 0x59c23986c3116e 0x141402b836b0bf2 0x1431084c70a12 0xe9c4fe886e8a0f)))) (q (q (q (w 0x1ddc37984b9126e 0xe54307862b0eea 0xbfc50e43a7893a 0x10444dc838f074e) (w 0x120c1d983df07a6 0x11ec30585e708e6 0x15c1b585f91392 0x1431085090a0a)) (q (w 0x100427740058a0e 0x27041e0438f89e6 0x141e2a6859c874f 0x1a9a361c9cb08a5) (w 0x1e0c39a46a78956 0x22de07882c48eeb 0x19be17f84ab0cdd 0x22d44b4c9cb0c55))) (q (q (w 0x26e617f80cd0956 0x270619380e10d91 0x13ea3c0c7810b39 0x27ba4ffc4650b7e) (w 0x28261ad835904be 0xa9a50ac4ab1169 0xa9a50ec63d09d6 0x82431e85db040a)) (q (w 0x25a64b48454943f 0x28be3078a2d8956 0x1152518c08b0151 0x1db43c34a338956) (w 0x7bc0f88338946b 0x146426d8510946f 0x264c1e24a398bf2 0x256e4ad87389477)))))) (q (q (q (q (q (w 0xc4a51ec4e90c52 0x28144ed4a3f85a6 0x1cb43a44a058512 0x290e2bc85009483) (w 0x13f431489010e81 0x1192480c4d70a9e 0x1be2522c50111ce 0xa9a37cc4ff1482)) (q (w 0x29060f8828b032e 0xb1a523c7770e85 0x1642524c05500ae 0x161448e4a4b882a) (w 0x16fc27f4a4d8b06 0x229e45383c0949f 0x1d72528c4db0a19 0x130448e4a538eda))) (q (q (w 0xfb42ab8323064a 0x167c2ce864b0812 0x1e0c3b687590f0e 0x68c28087410e8a) (w 0x24023a0c5790c1e 0x1192480c60f0af2 0x10fc1cd88b511ae 0x1cb43a484fe94ab)) (q (w 0x13ea38ec71d0b82 0x12ac22c4a578af2 0x13ea22cc0cd05fe 0x1c743644a598b72) (w 0x1db439c46c988ca 0x1ce649d84e28e3b 0x1d1252dc54d0c79 0x9b41954a35946a)))) (q (q (q (w 0x1d1a52ec35906ba 0x291c38547478ec2 0x10fc4e984568e17 0x153c3144a47876e) (w 0xddc2a78a3c94bf 0x1c3c35e8458947b 0x29863b0873a88b3 0xaac15482d313d5)) (q (w 0x1bd652986f493d7 0xcac529c22d06b5 0xcaa531c30913de 0x29961ac835d04d6) (w 0xcac12f808b0481 0x299418489ef14c6 0x298e2ed82a88483 0x115c24880c10c7e))) (q (q (w 0x296c2744a6788a6 0xabc154816d0bb6 0xcb413681f894b7 0x29a61ac835d0652) (w 0x1cb42e086bf053d 0x114c39d8711133a 0x116425580cd0ec2 0xb0a388c17506ee)) (q (w 0x293c232473b8376 0x293e19481f88ec3 0x29ae014802b0549 0x1c52536c5630c79) (w 0xddc23284e70eea 0x24b238ac4d70736 0x3045194775845e 0x29be0268510925b))))) (q (q (q (q (w 0xaa4157828b0ee9 0x22fc2d042af86ba 0xd445184a718c4e 0x172c2ef82a694e7) (w 0xf1253bc4ef14eb 0x177c1554a79885a 0x19d40004a7b8b96 0x1bdc49c84528ceb)) (q (w 0x24e603283c48def 0x29f6172831706b1 0xb1a53fc26113dd 0xcb44f74a81837e) (w 0x1b22541c35d06b6 0x3843d84a858736 0xe6c28047b19036 0x2a2626287b2950f))) (q (q (w 0xce2545c0870151 0x12ac3154a8d85a6 0x17d40c982aa951f 0x2a4e11c82c29523) (w 0xa244518235058d 0x174430d81f9152b 0x167c37a83c2952f 0x13f237ac42d0af2)) (q (w 0x180439d4a9989ae 0x2a6e30088a28e77 0x2a364518a951519 0xf02503ca070555) (w 0x9443cd4a0d941a 0xb642f1479b84a6 0x1b6e36e86da953b 0x8dc09d4a9f868a)))) (q (q (q (w 0x54c550c3350582 0x2a9611682c09547 0x2a9e1cd84d709fd 0x2a32554c60d0c85) (w 0xa241548a95133e 0xbec2558964951b 0x2912386c92d0e1a 0xd6a4b2c5790736)) (q (w 0xb0a522c1570656 0x1db43a24aab80a6 0xc3418281f88e8b 0x2ab60668a328edb) (w 0xd6a557c4db0a15 0x26e2558c32d154a 0x183c51e4ab38c1e 0x2a0c53f8a68947b))) (q (q (w 0xc24136835c94ff 0x18ec2ec84f49507 0x176c2a2863c956b 0xc2c1ac82a9055e) (w 0xc41068196855f 0x22be20c88ae956f 0xa4a55bc165156d 0x152c30f429382d2)) (q (w 0x164e2a385928a97 0x13721dac36b0769 0xdac1d944dd86de 0x113e1b6844e8767) (w 0xe4a1c8c3690721 0x59c0e0439386d2 0x7160b381c48383 0x16420e1c1670385)))))))) (q (q (q (q (q (q (q (w 0x15142b845918a8e 0x15ce2a285728ae3 0x6520cbc165032d 0x5940cc419582ca) (w 0x187e2f589da8333 0x264255cc5fd1145 0x17f44e449918bd6 0x1dd60b287749577)) (q (w 0x1582525c5471495 0x14fc2af45618a7e 0x157629f855c8abf 0x6aa2adc53f0ab5) (w 0x5840d641ab82c2 0x6b61b0838082c3 0xe921c0c3630745 0x57c0be436386c6))) (q (q (w 0xdfe1b0837e82fb 0x13621d1c5410b0d 0x57c0bf43a58a86 0x136607f892682ff) (w 0x28422c3c5ed1329 0x17f445b49278bda 0x26562f98a22916f 0x287a508c5ed1569)) (q (w 0x18044ec4a1f861e 0x260e2a2898293b3 0x2902337c0cd0cdd 0x55453241f783ee) (w 0x17ce2f9898c9447 0x9024c6c5411499 0x2a544cf424182aa 0x25ce2f58972933f)))) (q (q (q (w 0x296a520c5f114cd 0x57c27b4a4d8be2 0x13de339800082bf 0x2335c66b0001) (w 0x1a3405840018ce2 0x7b635681ec8163 0xb42115c6b50455 0x1bf41e842d18d9a)) (q (w 0x19ce37f83d08ce3 0xf42346c70307a1 0x1c1c1fa43d18e0a 0x1ab639883a487eb) (w 0x17121d2c7330749 0x1da42e246b58ece 0x8ae3c1822a8b8b 0xfd2168c78305a1))) (q (q (w 0x1ddc35a43f58eee 0x1a2639686888d6b 0x1a2a34ac6dd0d29 0x1b74058468b8dba) (w 0x1a3e3b7868e8163 0x7b2366c76f0dcd 0x1dbc33841ed8ede 0x19ae3b8866a8ce3)) (q (w 0x1ab2339c7710ce5 0x1dac34c46ad8ee2 0x1a763b5869c8d33 0x1baa36ec76b0dc1) (w 0x1d5400046e18ed6 0x1b8e39086e28003 0x13da373c7210dd9 0x1c8434644f78e42))))) (q (q (q (q (w 0x1a1e36786868d1b 0x521edc3db0029 0xda400a436d86da 0x1b3e421801486d3) (w 0x521afc35f0029 0xdbc00a436b86d6 0xf561ea801486df 0x521f0c3e10029)) (q (w 0x20fc00a46eb8fc6 0x1bf641880148ddb 0x5237fc8350029 0x212c00a4703903e) (w 0x1c1e42280148e0b 0x52390c8390029 0x210400a472d901a 0x1cce41e80148e63))) (q (q (w 0x523aac7f90029 0x4c1f240158f26 0x1d9e3df83e48027 0xf92004c00907c9) (w 0x1f4c3b3400f801e 0x13760b584dc87cb 0xd7a367c7d10d9d 0x5ac1b7435f8f7a)) (q (w 0x1d9e2f58a0486df 0x1ab21d2c1630749 0x1ed4375416382c6 0x1bae3e686ec8d5b) (w 0x1bfa376c7c10df9 0x1eec38146fd8f86 0x1c0e3ed87048dff 0x1c82382c7d50e0d)))) (q (q (q (w 0x1ee439647078f8e 0x1cb63e787308e43 0x1d52398c7cb0e65 0x1e4400a47338f6e) (w 0x1d562f88a1e802b 0x25ca3b4c9d90581 0xbfc388476b8a5a 0x3d407586fe8e23)) (q (w 0x5d449482988edf 0xa0c140897e8ee3 0x1dde150829b02e6 0xaac503802b032d) (w 0x24bc45287708f07 0x3c00988488ee3 0x21223c8c89d0012 0x14423c9c0f501d6))) (q (q (w 0x1ee60db87b58c02 0xc4a3ddc6cb0571 0xaac277828b0ace 0x6242fa8a7b054a) (w 0x8bc13d47bd8a56 0x794102819884f7 0x7fc1f7891c8333 0x1efe27284e70a7e)) (q (w 0x1f063fd839b1005 0x1f0e40285791005 0xa243e6c1870555 0x293a3e9c5f10fa3) (w 0xd741ac825f04d6 0x1f6e196835a8fab 0x1f563ea876d04be 0x183428a85770c95)))))) (q (q (q (q (q (w 0x1a1c04247e38bb2 0x8bc11d80a0810b 0x1fe601a82a68d0f 0x7e40fbc1f70516) (w 0xd741ac8755045e 0x1b7c1bf480d855e 0x110c220897c8dbf 0x20c621483c4903f)) (q (w 0x139a41ac9e90789 0x3042df82a502da 0x15c241cc45b08a6 0x229441c483d841e) (w 0x101441e483f91d6 0x18f431f82a7107b 0xa6a420c5d10bae 0x210e49788eb12a6))) (q (q (w 0x190431f82091255 0x67c0d2897e908b 0xc2c2f8880c833f 0xd41078196834b) (w 0x18fc2ed82a70552 0x7dc154480d8c82 0x97c0fc41f78516 0x68c54c484b84d6)) (q (w 0x24ae12983489253 0x254e29f85410b39 0x1f6444e884b0f39 0x1a343a7856092e7) (w 0x276614382b892fb 0xa24080832f0589 0x124c22949e98c06 0x28160d184fe8927)))) (q (q (q (w 0xada50fc4d714ad 0x153c2714a4f8b7a 0x296e309862a94af 0x153c4d44a6585de) (w 0x87410f864a9353 0x19c43a6855e94cf 0x7fc2af4ab58a7e 0x2afe14482a8957b)) (q (w 0x1cda560c5c109fd 0x296a561c55906f6 0x11427f4a5b85d6 0x87c10d8a98808b) (w 0x102c20784fa8437 0x17c41858abe958b 0x1160218044958f 0x138a564c4d709c5))) (q (q (w 0x153431d4acb87e2 0x2b3e18d8342959b 0x65a568c03906d1 0x840e84ad38ad6) (w 0x4c00786ea95ab 0x180c4514ad78012 0x2b460b28ad095b3 0x2b6e1f483ed0e6d)) (q (w 0x2b7629f854309c5 0x278a30ac6150c95 0x1d3c2ae49e38aee 0x1d5c1d14adf8d1a) (w 0x2b3e1758ace8eaf 0x2b86122824b0d61 0x2b8e2c581bb0a19 0x4c004800f0e0d))))) (q (q (q (q (w 0x25c40e94ae590ea 0xb944b34971868e 0x2ba624f886895cf 0x190a4bdc97b0999) (w 0x18643c84aeb8c36 0x256e4ad84e295db 0x135c494840d09fd 0x16243c8440d8346)) (q (w 0x2bc616c81f695df 0x18f246dc8db12cd 0x1d9c0cb4af38c36 0x2b4257ac5eb13b6) (w 0x1b2c3a54af7801e 0x129417d89b295f3 0x12f425a868c9367 0x12f425a870095f7))) (q (q (w 0x2bfe475845695fb 0x1a82249c4410925 0x8f44f746818d02 0x55451182411412) (w 0x9b413081f88483 0x5a40b282a69603 0x176c41e863c9607 0x2c1645284e2907b)) (q (w 0x2c1e36888a90571 0x144428582390381 0x13762a484dc9613 0xaa2164c2c903a5) (w 0x11341b645498ff2 0x152456982a68ff3 0x2b4e2e885d70c7a 0x138a585c4130b21)))) (q (q (q (w 0xe021bac3750ab2 0x25142294381808e 0x5b41554b0d8e7a 0x2a401380a6961f) (w 0x2c460d782c2814f 0x18a2589c20302f9 0xb742a54b1585ea 0x2c6606e82c0962f)) (q (w 0x2c6e2bc860f1181 0x4dc09a823b0129 0x183c3c0423b87ba 0x17c415747818a9e) (w 0x18ea58ec657055f 0x2c043ed4b1f8ac6 0x29a653483050eda 0xeca540c6011501))) (q (q (w 0xe6c37a4b218822 0xb5e16b811c8deb 0x29a2537c04b14dd 0x10bc4fb4a698caa) (w 0xe6427d4b2384ae 0x27d42664b258af6 0x2b4c42049f58b3e 0x22b6456862e9083)) (q (w 0x2b4e1558a07032d 0x2c9e11b86010385 0xd52594c56f0c85 0x17dc1544b2b84d6) (w 0x159c0c784ee965b 0x2cc62fc860a965f 0x2cce2fc851d0c15 0x1628580050a19))))))) (q (q (q (q (q (q (w 0x13ba59ac335116d 0x149c3054b3789b6 0x146426d867a9673 0x2a4a59ec54d1677) (w 0x6fc51c4a93847a 0x17f45558ab8967f 0x193459c4aab8512 0x2d064a78aa69673)) (q (w 0xb025a1c0530385 0x136c0024b458336 0x182a5a3c5f90a32 0x2ce25a4c5f90a32) (w 0x23362f38563119a 0x24f252bc4d714ad 0xd525a5c4d706ee 0x4f20aac1551096))) (q (q (w 0x253c4ff484b823a 0x1bc41e149ff8c8a 0xb04027813a969b 0x2d4651a864a969f) (w 0x1f525a9c73908ad 0x10fc4b2415d82ba 0x2d561bb845a8fab 0x1226243848908a9)) (q (w 0x13fa5abc27f0535 0x192a5acc6c70e8e 0x1e143b98341138a 0xbd435a87650da6) (w 0x183c1b3836504fe 0x1b0c4b349c5863e 0xa6a361c4ab05f6 0x8fc09d4b5b9262)))) (q (q (q (w 0x25760a5895c96bb 0x2d7e329843909a5 0x236e17d84ab11b5 0xa9203dc68500f5) (w 0x7bc04046858312 0x2d8e307876496c3 0x115a5b2c0cd0535 0x1b0439f4b678e12)) (q (w 0x1d9435b829a96d3 0x53c03a811096d7 0x2c1e583834296db 0xaa25b7c251068d) (w 0x158c2774b718bd6 0x2dd61c884f296e7 0x120441d45878b0e 0x2de603581e696ef))) (q (q (w 0x2c7a5bdc32b06a9 0xbec5ab4b1f8bda 0xa3422680be96fb 0xd6a05fc0ed01a2) (w 0x2bca226c1e3046a 0x8542b94af38ac6 0x2dfe26d84f2842b 0x115a536c5ed14d9)) (q (w 0xbe44de4b5b96b6 0x95c216859e937b 0x2e0e10985729703 0x211a337c60f0cdd) (w 0x20ea5bbc4c716ee 0x167a5bbcb770972 0x11cc41b4b8584a6 0xd0a5bbc84716ee))))) (q (q (q (q (w 0x52c4db4b878296 0x2ce62f38b389713 0xb2a5c5c291058d 0x12445664b8d8c06) (w 0xa5c35a4acd89c6 0x1794326860a971f 0x2e4e0db82c69723 0xaaa5cac51d1721)) (q (w 0xaaa5cbc2890bea 0x2e662fa818901a2 0x2e5a5cdc11505c5 0x4c37e4b9d8312) (w 0x2196432800f0012 0x2e7e06880d50df9 0xa9a5d0c2330b21 0x24225d1c1890516))) (q (q (w 0x9740f3490984b2 0x18041614ba58366 0xe6c0e483c0974f 0x121c1e84ba9954e) (w 0xc9448e448787e2 0xe40ca4bab8646 0x13fc11181aa975b 0x136c3dc422389f6)) (q (w 0x5340a2878e975f 0x31c0678674828b 0x2ec624e89f28f1f 0x2ece22480d30ced) (w 0x7e25dac2db0239 0x18fc31d821305a6 0xc401381e0976f 0xd401481e0804f)))) (q (q (q (w 0x2ed65da8134806b 0x2582157c651055d 0x11a24b0c60f05fe 0x281a5dcc095075a) (w 0x146c5d74bbb81aa 0x1f2624087c8975f 0x1f2423984b90f89 0x1c5621f87148f8b)) (q (w 0x7823e4c0d51521 0xcb45884a91840e 0x17dc06c87cc977b 0x1f361bb84e681b3) (w 0xa60c3802903c9 0x1f5a528c1bb14a1 0x15c431e47c58f8a 0x63c4934571895e))) (q (q (w 0x2efe0a883588faf 0x29de0c4852f14ed 0x18a25e0c4010721 0x10ac266455d8aba) (w 0x2dee0a88b7a9787 0x2f162fa83031745 0x2f1e28684150765 0x3d45e4c06b0221)) (q (w 0x9cc28f81e69797 0x2f3e0dc83b2979b 0x182a5e8c05b03a1 0x18045284bd38bfa) (w 0x2f56498845494a3 0x16bc2db84130b25 0x2f6601c839097af 0x2f6e2b484350b6d)))))) (q (q (q (q (q (w 0x58a1d2c3670749 0x101c10a416386ce 0xd9e06b8b9e842b 0x2bca002c5f90009) (w 0x19344664af38bda 0x2e7e28f8ba4919b 0x2e8a243c53f090d 0x171c4834ba38bea)) (q (w 0x2b0e2538ac2920f 0x25f253bc5f514ed 0x52c4d9497d8a7e 0x21062e388409367) (w 0x1132406c5f11019 0x195c0ae444d84b2 0x2e962ff8bb882bb 0x144a3f1c5d10fc5))) (q (q (w 0x2e62287c50f0ba6 0xfac56d4513851a 0x2b6e26b899c87d7 0x115a57bc01315ed) (w 0x1144bf4b99971e 0xa6410e82cd015e 0x266415d81cf053a 0x9fc36586ab0d82)) (q (w 0xa6210ec7c50346 0x1b0410e81cf03fa 0x7f60d1827f0d56 0x86c1138681039d) (w 0x13da10dc9290346 0xaec0118045015e 0x2294454829d09ce 0x9fc35186a1125e)))) (q (q (q (w 0x68c0ba84d716ee 0x23cc0fe40238f8a 0x7f65bb827f0d82 0xdfc30884430b89) (w 0xfbc2cc8abd09ee 0x13943df801d0776 0x1040fe873f09ce 0x1d3401181d1039e)) (q (w 0x2ddc35881ed0dc6 0x135c0d184ff081a 0x15040ba827f0436 0x171200ec7c51252) (w 0x1712011c617088a 0x1b74309837f103e 0x1f141f78701156a 0x199c22086de8437))) (q (q (w 0x86c30b80230b8a 0xfbc2cc81ff003a 0x1cfc27384e50776 0x15042068b7703fa) (w 0x74402081cf1252 0x1f1426b81a309fe 0x8e51d8452803b 0xa820fec43f06ee)) (q (w 0x124417284551262 0x209210dc63b0c7a 0x14cc5c8421d8902 0xeee3858aa686ff) (w 0x282c5308ba909cd 0x271c384870f129e 0x208a206c4d7087e 0x1004320444588e6))))) (q (q (q (q (w 0x16661ff8bd889cb 0x158c46684ed09de 0x185e25c88248b8b 0x14cc5e946818902) (w 0xa745b484e68d47 0x1b7e06a876e8dbb 0x1b8e2de85c312d1 0x22b23b7c99709f9)) (q (w 0xdb23dfc4290a9e 0x1784015878300d6 0xe6c27d48ad82ca 0x2b5a4b4c4d711e7) (w 0xc3c320488f911e 0x6d40f2497f8ad6 0xc06d499780d6 0xe6c2324a3b8016))) (q (q (w 0x2b5e2258468957b 0x2da606f82870575 0x23ac25389d708a5 0x14cc44349d79156) (w 0x6cc43f8901110a 0x24240f081e90336 0x220c43e888913de 0xb941458071000e)) (q (w 0x35c0c382a50616 0x22744f740d981b2 0x2f7644e89089773 0x1e725efc4b910f1) (w 0x8e40f04be18292 0x151e2a389ef1212 0x13d401d852b0429 0x36210ac38d132a)))) (q (q (q (w 0x11b423d821517be 0x61c1528a7b0616 0x36606b85f700e2 0xf541f083690961) (w 0x7941398538842b 0x14c02a851503c2 0x17841468547042a 0xaac53d85d702d2)) (q (w 0x2f8e181830b0bee 0x21e25f2c39308bd 0x3bc5f3c7b3098a 0x1eca5f4c47b08da) (w 0x8540748beb897e 0x59418585f717d2 0x11e423d810917c6 0x2faa5f4c0d701b2))) (q (q (w 0x2fa4224836d01de 0x36406b8be302ca 0x2f8e084847b08f2 0x8540298bdd03c1) (w 0x62415581690bc2 0x17dc0848be30a26 0xc2c23d80d901ae 0x6c45dc40538606)) (q (w 0x1ac088834f03c2 0xaac0b485e1042a 0x35c2fb85130312 0x14c185847b01b2) (w 0x151421e85b29773 0x14e44f783d907be 0x7840f481b90362 0x151c0ac834f06a6))))))))) (q (q (q (q (q (q (q (q (w 0xa3410a806b0222 0x17dc15581690bc2 0x11ec23c80d901ae 0x22721a7c3030616) (w 0x11ec5f5443d88f6 0x35c029811102a2 0xf5c2468be48a8b 0x17dc2248bb30236)) (q (w 0x17dc45682148237 0x12c210ac16501ae 0xc2c33043938726 0x151e5ae85b08963) (w 0xd6c20283f90962 0xfdc2a3866087f3 0xe4c1fc845f0802 0x46c08b832b06b6))) (q (q (w 0x1ac10a84491766 0x24242a2810f03be 0xd3c0b2843d13de 0xc2c18180531772) (w 0x36406b85f70612 0x2742029c47b08f2 0x11b40fa825916f6 0xa940c085f71606)) (q (w 0x7e206cc0d700a6 0xa2c58180d9113a 0x14c15281810552 0x14e23d85f701ae) (w 0x221a06cc15113a1 0x782029c47b00a6 0x3a4398411b8362 0x171c5c941f581de)))) (q (q (q (w 0xde440f42158b9e 0x18942aa845508b6 0x7fc4be434f8f8a 0x39a1c9c59b0b3e) (w 0x39e15c82b70086 0x1f1426084c31239 0x1dfc36d834087f3 0x10f63e28740880b)) (q (w 0x1dda224c7c51319 0x1f140cf445f8f8a 0x11e63e28666833f 0x19aa000c7c50001) (w 0x1f1440f44b18f8a 0x151e3e286748a8b 0x13da312c7c50cd9 0x1f1435844f78f8a))) (q (q (w 0x19ae3e286b28ccf 0x7b2336c7c50d5d 0x1f1448e41ed8f8a 0x1abe3e28ae08ceb) (w 0x1e3a358c7c51755 0x11b443c46b38f8a 0x6d40f3474188f6 0x1934351477780d6)) (q (w 0x13dc34f81aa8f1f 0x13fa0d5c0af008a 0x22c4163469f873e 0x6dc28d850c8f8b) (w 0x5d43f3481f89b6 0x164c2d848ad90de 0x2164214889e8b27 0x1a0a48ec52f0a56))))) (q (q (q (q (w 0x13dc34d498d88f2 0x17943c74ae182fe 0x2d76214859e8f1f 0x4c004800f0e61) (w 0x151c1e848839106 0xd2418c86ae9757 0xffc27243198686 0x2ece0ba829c89cb)) (q (w 0xae0f3802b03c5 0x143c4efc16713bd 0x175407c82c49773 0x845704bdd8bc2) (w 0x13c2570c2990536 0x12c40724be38322 0x12dc259870081cb 0xb140d789a68967))) (q (q (w 0x2d9225bc5fd0582 0xdcc5d549a785e6 0x2e4e3008b9296cb 0x5d44d78a6108b1) (w 0x207a22cc54f06ee 0x1341d949af8c02 0x2f9628d84ee809b 0x26625f4c0f9058d)) (q (w 0x12e443a4bed8346 0xf6424084731106 0x2d721ecc3e307be 0xf6444e43df8af2) (w 0xf8e30788b287b3 0x15e43c048759172 0x22762ab86748f03 0x220a5f7c5c111e5)))) (q (q (q (w 0x2d0c16248838972 0xddc2064b438586 0x220e240888297e3 0x7525f9c39b077d) (w 0x2eb4276496f92de 0x1444254bf589de 0x1c025fbc00b00aa 0x2fe631284970952)) (q (w 0x25b25fdc5c312d9 0x3c41604bfd8392 0x300614482c297ff 0x4420bec02102f9) (w 0xbc43354c0381e6 0x23bc1a04c0585ce 0x160c359848691df 0xa6c31489670352))) (q (q (w 0x24bc45589990c96 0x1b4436988a91172 0x183c18f827f0682 0x151c377448785ea) (w 0x2b6e1bb8ada8d67 0x1d82258c4b10d21 0xada348c3a101c6 0x1d86365894f1582)) (q (w 0xa9a560c0f90581 0x73a603c5c70bae 0xc5c58c4c09833e 0x12c0ec81c29633) (w 0x76c0eb84f083b3 0xae40578ae083b7 0x6a413f8bed0536 0xbd44d589bd14be)))))) (q (q (q (q (q (w 0x1e3436086cb0c1e 0xc7c1f187851156 0x2b860b681e8937b 0x287a51ec2e51479) (w 0xcfc4594c0b8736 0x1d643c48a5f0b3a 0x1d0c4a787471156 0xcfe30785790a9e)) (q (w 0x19d2606c91111e5 0x154e2a98c0f8aa2 0x189c608c9cb138d 0x30561cd843c9827) (w 0xa6260bc33f143d 0x101452f429982ea 0x23fe47f8340880b 0x115a1dac0510769))) (q (q (w 0x5b427a4c1986ee 0x139c58984e29837 0x30760cf84fe9627 0x5de0bb837d09cd) (w 0xd0260fc31b0c29 0x126c2664c2184a6 0x102420583be8937 0xc8418d86668813)) (q (w 0x15e452c88b28817 0x47608e813494b3 0x4424ebc43f13ad 0x12d455a47838f06) (w 0x30962dc84fc9847 0x1892613c14b0999 0x6a43484c2981c6 0x39c00086928d23)))) (q (q (q (w 0x66c0b681e08003 0x30ae1bb883e8d27 0x2dba474c37711d1 0x170c4d64b6f829a) (w 0x5c43334c2d934e 0x30c60928340985f 0x2a3a090c1210681 0x2b2c2294a8f85f6)) (q (w 0x11c0e8437b86f6 0x1d34309855c808f 0x2b2e2bc83928abb 0x192a619c25303a5) (w 0x2b1c4494c35863e 0x3443984c37902e 0x2eaa61dc1bf1873 0xd721cbc379072e))) (q (q (w 0x2a5a61ec30b0cae 0x6fc2884a9787b2 0xcb40b381f8987f 0xf6416282c70652) (w 0x310e0658bf89883 0xf4256ac01915a9 0x56c61e4c4586e6 0x5bc17882a0988f)) (q (w 0x934123866c9893 0x311662284529897 0xb3e15b82cf0ec9 0xe5e1b9839d072d) (w 0x742023c041008d 0x11c2328043007e 0x5a40b382c2807f 0x5bc17e82a0808f))))) (q (q (q (q (w 0x2fb43248500989b 0x17c1e04c4f8346 0x68c2804c51873a 0x2c9e0278b2698a7) (w 0x310a62ac5d909d9 0x145c2764c57818a 0x276606f89d898b3 0x316262dc56f0329)) (q (w 0xf640fc4c5989b6 0xcae1ec832a83f3 0x1da22f9c3d90be5 0xf644cf476987b2) (w 0x1dae1ec876a933f 0x26021fdc3d907f5 0xf644f7498187b2 0x29761ec8a5c93df))) (q (q (w 0x1dd253fc3d914fd 0xf64511477587b2 0x29161ec8a449447 0x26123b6c3d90ed9) (w 0xf64546498587b2 0x28261ec8a08951b 0x692004c3d90011 0xf6442241a587b2)) (q (w 0x3e1ec800e908b 0x902009c3d90025 0xf64580424187b2 0x29a61ec8a689603) (w 0x5720aac3d902a9 0xf645db415d87b2 0x24261ec8908976f 0x2bda5bdc3d916f5)))) (q (q (q (w 0xf6425b4af787b2 0x2ee61ec8bb8896f 0x1d921ecc3d913bd 0xa141674765850a) (w 0x2ddc05780e4859f 0x3962558452815f 0x29fa309c6130ec9 0x2c9c09d47658cbe)) (q (w 0x3c419782c1058a 0x3fc16049df8512 0x2c9e12985a094ff 0xa9a62ecb030349) (w 0x2e1262fc27d02da 0x13dc6174c618af2 0x2c608980b098c7 0x2912089c8eb138d))) (q (q (w 0x319632f82731506 0x27ba46bc8d71579 0x159c2774c67835e 0x712634c52b030a) (w 0x11344f74c6b80d6 0x1d7c2ce4c6d8312 0x31c6484835a98df 0x7a21f7c3ef0b35)) (q (w 0x186c2b84c73830a 0x1d544848845178a 0xc2c61e890b04b2 0xca448445718be2) (w 0x1f6a61ec35d06b2 0x30f4182876d1212 0x2445da813a8fb7 0x114111409181de))))))) (q (q (q (q (q (q (w 0x88e28d8b7e808b 0x2dfe17382f10ccd 0xaaa5dac39d08c9 0x139a61ec16902ca) (w 0x38c5da4c7589ae 0x25a63858968976b 0x31de2fa81890445 0x7e2492c0f51249)) (q (w 0x276a63cc25d04d2 0x310263dc5f50312 0x31f615289070302 0xcce19a833303f1) (w 0x52057c0cf015d 0x1d403887990a26 0xa0c058401580d6 0x1e661488b928163))) (q (q (w 0xec2b6856f00fd 0x1fe19481f88077 0x1ee263fc2891725 0x32062928b930bbe) (w 0x1144641c4c70909 0x195c2b84c8588c2 0xc2c53189228ae3 0xccc4a049238be2)) (q (w 0x31e40f34a63930a 0x3c4075879e98f3 0x241c0c081871882 0x3112643c289054a) (w 0x7a2622cc570a8e 0x6245e2852f1212 0xee61dc83929913 0x322e03580ef0221)))) (q (q (q (w 0x311606580c51889 0x4440d781b703b1 0xcbc0788bff06aa 0xd74132832a83b3) (w 0x24245224bbf977e 0x2efc1868305191b 0xcb403f4c8f8cae 0x17c4581857080ff)) (q (w 0x2d961bc8b649923 0x1cc2649cc4508ad 0x298c64ac0fb01fe 0x17c43e98abf140e) (w 0x192a3e9c2890f96 0xccc5ff4a638b02 0x276c0c08332992f 0x22ca64cc985124a))) (q (q (w 0x78264dc8f30b72 0x79264ec985045e 0x326264fc1b90a36 0xdea006c5f1001a) (w 0xdee45288eb09ae 0x18045d78a4b103d 0xf2c1478c78903f 0x14d40db8c811726)) (q (w 0x194c21984d298f3 0x326653383409903 0xd62650c5810b39 0x2e4c3e74ca38eda) (w 0x17b462a47cf82d2 0x315658f852b0ac6 0x2e744b38c111121 0x235440384ab05f6))))) (q (q (q (q (w 0x26443ec4ca58902 0x267a653c1650f6e 0x17f42f5899f81e2 0x329444387ff0f56) (w 0x3ec4244ca9994e 0x239c5534cab81fe 0x2f1c2884cad957a 0x10fc6544bc78a46)) (q (w 0x32a626284b90182 0x26123e9c7d31111 0xaa44508cab1546 0x22dc14480c1118e) (w 0x281c1558333030e 0x2a8e06088c70512 0x1eca655c481100d 0x329c6558aa30902))) (q (q (w 0x1f4c3d54aa38182 0x13146548aa30ffe 0x2af23e9c0c10972 0x3c454448e791ce) (w 0x32a625c87fe9547 0x319c6434cab9956 0x1ecc19784d917fe 0x310226cc0c1105a)) (q (w 0x321e41287ab192a 0x3ec1618c670dfd 0x3ee14480ff0666 0x281c0c38481190d) (w 0x13642fe85eb1322 0xa2406084b9098a 0x271c4e5898889b3 0x1cc425f879e9397)))) (q (q (q (w 0x319e07880f501d6 0xa245038c411519 0x61c2408c66990f 0x329c26c4c679322) (w 0x12043ff44d98182 0x32aa657c4b9192b 0x2ef44f744d989b2 0x13663e984d8977b)) (q (w 0x32945a588c7161d 0xa24263847f10b2 0x31fc44c8b9d1122 0x12e4443843f1546) (w 0x6045488c068fa7 0x2c3e1518c9c9523 0xb1c54883331511 0x21240358925036a))) (q (q (w 0xa2455180d501a2 0xbec51649258fb2 0x24943e94a2d8c1e 0x249663387d389b2) (w 0x2492548c43f1459 0xf6c4414925820a 0x35406883e107aa 0x196632c86a29107)) (q (w 0x15e41f18a350a01 0x32765b2845698cf 0x59c0da8883190d 0x17f41448925058e) (w 0x27aa3e9c7d30bd6 0x31f2441c2a9130a 0x212417180b90512 0xb0c0d781b503f2)))))) (q (q (q (q (q (w 0x17240c0818700fe 0x2b9c55f82a5120e 0x12ac51989450efa 0x1f641448ac71142) (w 0x3d406a88488173 0x10fc41680b90166 0x27bc03f8940924b 0xcbc5444ac78612)) (q (w 0x2122573c5c71146 0x7e40da82e3016a 0x1fc2e889410582 0x15244ed81811882) (w 0x2e44928ac715ce 0xa2421f87d9105a 0x3ec26287a28173 0x26441548a07030e))) (q (q (w 0x1b7c2f585fd0512 0x1fc58840fb8172 0xa245b88a0713de 0x2ef2171c5eb0bfa) (w 0x41417146df8512 0x30f207dc0b901f6 0x2e42f580fb020a 0x2614517882e81f7)) (q (w 0x7e2171c43f05ca 0x60426e80b70d4a 0x1d9c30f8c7b0dfe 0x31fc2f5888305c6) (w 0x6d40b38a951572 0xa2405c85fd058e 0x31040c0861e85c7 0xb1c0b382e30dbe)))) (q (q (q (w 0x1f4c05c85fd01f6 0x79a05cc4d90512 0x7e41348c79009a 0x1ee411e8a4b082a) (w 0x177c16085231162 0x3ee2fe82c7051e 0x287a171c8eb1939 0x1f044008a470e16)) (q (w 0x1fec291852d1006 0x196423e8bd3100a 0x1ffc48988090c9e 0x136421f84b9145a) (w 0x16ba26ec0b9100e 0x9cc299835713c6 0x153c315880505ca 0x22e43be854d13c2))) (q (q (w 0x183c384894513da 0x244c40084ab1466 0x200230fc7f70bce 0x2f4c402852d0a9e) (w 0x27b4654865d0cb2 0x196621f84ab0c1e 0x274c3fd896908ad 0x1f0c29685371002)) (q (w 0x2024328878f17a6 0x201c21f88030cb2 0x2f4c32e8ca88a6f 0x10fc30f85370a46) (w 0x2e426e87f7100e 0x148c59840b989b2 0x137645f8a5e89b3 0xbec2558c1112cd))))) (q (q (q (q (w 0x11fc21f88590a6f 0x3a407788488c3f 0x1a9625589ca8cb3 0x1b7e307843f10b2) (w 0x2364632847f113e 0x1a9230fc61f105a 0x221a352c60f087e 0x1ecc3ec84b90c3e)) (q (w 0x162c286461f898a 0x1c2e25c88868dff 0x5345e147a388fe 0x1f0e12e81e88f83) (w 0x2023e9c4c711a9 0x2a40508027086e 0xc3c045825b0366 0x6041ec4027930a))) (q (q (w 0x176c30d87e3054e 0x192c2c081608fc7 0x138c2e085b9057e 0x9c3f186430a9a) (w 0x2264380831f0d3a 0x119455e8409072a 0x22e45058a61176a 0x1c2438786cb0c8a)) (q (w 0x10fc1bb84570e26 0x58644387d9038e 0x1d45af889f11a6 0x12a424b81470f3a) (w 0x2284463813f0246 0x32b2091c491110e 0x2e7c44c87150d26 0x16d215fc25d087e)))) (q (q (q (w 0x22642c58bb91642 0xaac0b681df0e2a 0x1ac424828d01a2 0xc1c12e82bf00e2) (w 0x21643ec8461130a 0x15a46408790857f 0xafc31f86410c32 0x54c23f865312fe)) (q (w 0x23ac5da8c928d27 0x1b4436986450986 0x2b8438a47f7887e 0x1f6401388990a72) (w 0x1d43fdc85909be 0x54c12182570f3a 0x1fdc1a247ff913e 0xb943ff87f7863e))) (q (q (w 0x2e023ffc85906ee 0x1d7c04d86750452 0x1c4c387868b0986 0xbdc174812b08ae) (w 0x10b412b87f70252 0x26e24b84a9087e 0x2db415281870cb1 0x1d406081608253)) (q (w 0x1ffc04d879d0252 0x125c254885906ee 0x12440a98693113e 0x48c443847f110e) (w 0xcda091c8a1118e 0x2d8419b412b84b6 0x4ac05480a1086e 0x34406a8849010e)))))))) (q (q (q (q (q (q (q (w 0x4ae0a9807516da 0x354151811b1091 0x8ea08dc11101a2 0x77c5ed4117822e) (w 0x34408b82ab0f22 0x1c40358849051a 0x1f644c2825d0236 0x22843298153118e)) (q (w 0x18642b48790822f 0x320408b863f0c82 0x54c45088c70ca6 0x45c04d889e822f) (w 0xddc095879d028e 0x48c06e847f10b2 0xcf440e8b770922 0x75c153411b910e))) (q (q (w 0x16d428782bf0516 0x147c2c489551772 0x119455e83951132 0x21644e387090c8a) (w 0x12bc3c8843308fe 0x10fc3298693095a 0x261412d87fa8247 0x1f4c06a83b70252)) (q (w 0x1f6403a812b0cb2 0x1604607412982a6 0x168417b82e90982 0x130c3af83451702) (w 0x10b4389870f0db6 0x95c0a3843f138e 0x2ddc094879d063e 0x227c469833d103a)))) (q (q (q (w 0x2d7c08b41238246 0x16ca08bc1531142 0x261431c825d0b1a 0x35404888488253) (w 0x4a4526816181a2 0x12b425787910866 0x54c3ec8653022e 0x1f8c32141299142)) (q (w 0xb942a683951132 0xd142d083bf0af2 0x51c12b842d1702 0x2074095879d063e) (w 0x4ae44f88d3067a 0x4443ce805b14f1 0x12bc3c8816116da 0x4a444f812b095a))) (q (q (w 0x29843af812301ba 0x1c3c36d88b91416 0xddc4e387130e12 0x231c21f815311a6) (w 0x46e08d88871142 0x48e4e3842911f1 0x46a094c06b1091 0x235c4e3411b8972)) (q (w 0x46c544412b887e 0x221c0ad85708237 0x228425c882d0fb2 0x46e05c861f0236) (w 0x1e7400a825b03c1 0x234a00ac8910312 0x327c23288990736 0x2124384806b0c8a))))) (q (q (q (q (w 0x8a62608c4483af 0x191426188f5176a 0x259c3b9877911a6 0x2ddc172843f145a) (w 0x29dc42c423b903a 0x18bc44c854d14aa 0xbec035877d193e 0x3544968849128a)) (q (w 0x144c11d86850182 0x12ac4488189087e 0x1c4424423b910e 0x1c34151cc8b0222) (w 0x3843d981530a26 0x10fc443823b01ba 0x2e425c8891103a 0x2ed4622423b8236))) (q (q (w 0x1dcc3bc864511ea 0x1a141728967145e 0x2f9215fc4ab087e 0xb942a6889914ea) (w 0x30451789ed14aa 0x12ac26184c1057e 0x17d421f860f11a6 0x20745bb870b0312)) (q (w 0xafe08d88910172 0x14ac1cd8a43113d 0x7a444c88590336 0x327c4a78c8903c2) (w 0x24b4424870900d6 0x54428982a301aa 0xafc06e80e10f66 0x8ec4168bc51212)))) (q (q (q (w 0x2e43ec881d087e 0x8ee08d88910312 0x226215fc653163d 0x54013819b0faa) (w 0x54c3ec89850f3a 0xec27a401591a6 0x2640a3809b06e2 0xa8c32c8071002a)) (q (w 0xa94289815311a6 0x176c15f889f14f6 0x12440c485f50556 0x2962013ca891122) (w 0x268c44f87470f16 0x2af41cd81170e36 0x226454488d30cb2 0x354424806b193e))) (q (q (w 0x62421f8491004e 0xc7c44885131142 0x158c29584ee804f 0x2ed411484548077) (w 0x1b4c32284c311d6 0x51c12b83450da2 0xa8c32c8071002a 0x144c21f815311a6)) (q (w 0x227c15282e5063e 0x17d40c48a7b0076 0x115200aca891122 0x5406080d503ae) (w 0x22840c4843f004e 0x20745bb88910a26 0x2f144848c46802b 0x22443ec8015105a)))))) (q (q (q (q (q (w 0x4ea00ac70b1142 0x26140d8808f161e 0x784117813a804f 0x15bc0fc81b1011e) (w 0x5843c840998c86 0x45e25684af0137 0x2e8c15385db0132 0x354424806b004e)) (q (w 0x17d43ec81530546 0x286a013c1890a26 0x153439284f511d6 0x227c2178b23099a) (w 0x29ec5b6803b0f3a 0x6240a5849f0bea 0x75e49381f88133 0x13fc4c284d51746))) (q (q (w 0x24740f2819b0362 0x327c266889908c6 0x23ac035894f0e4a 0x35422a88490e12) (w 0x10fc0a580990182 0x221c24f85130fb2 0x9e0c480dd004e 0x190c27a83ff0721)) (q (w 0x176c493856f0a5e 0x29d41538b7b01aa 0xc2c5e28909054a 0x3843d98027105a) (w 0x62411d88a1002a 0x114408d88910bea 0x5605c87d9103a 0x26145d18a7503ad)))) (q (q (q (w 0x9e0f281e9045a 0x315a04ccc110c55 0x115c5da811b8986 0x1d2447589a3138e) (w 0x75e1cd8a1f0e86 0x205211dc4810029 0x14cc3e143ff8972 0x196c4c48884886f)) (q (w 0xb9446f8bbf0efa 0x271c04c8825128a 0x1f2c3d584ab0a6e 0x1314307843f0972) (w 0x14be25c88508a1f 0x143e11d80150a1e 0x143c29bc4b91111 0x196c2b9423b8476))) (q (q (w 0x84c200860b0626 0x13cc27785d70516 0x17ac3428a7b0556 0x1dca287c1890a5a) (w 0x12e443e456990ea 0x143c30fc4810ae3 0x18be5e084ee8a1f 0x29d446f835118d9)) (q (w 0x1ac4e6882503d2 0x1f2c39884ab145a 0x10fc26284b90c1e 0x35424085710a5a) (w 0x17ac28780c101a2 0x187a287c0150476 0x8ec00a850f0312 0x8ec24085368477))))) (q (q (q (q (w 0x8ee00a8483002a 0x21fc442837703ad 0x48a0ebc43f10a2 0x75a091c49f0296) (w 0x75e5bb83ff0972 0x205440581231035 0x148c0eb450f901e 0x2f1a31cc4810a66)) (q (w 0x75c0d981e500d6 0x175c24086391722 0xa9453d82ab130a 0x18e62f58461187a) (w 0xf6c1b78ba10a15 0x7a40f281b906d6 0x75c291810d129a 0x196606a80d106fe))) (q (q (w 0x4344a684371309 0x17e460381d70a66 0x10de31c84810cb2 0x187a31cc6db0ec5) (w 0x280c4fe4437886e 0x196626b839b09ce 0x143a119c23316f1 0x2064291860b0ca2)) (q (w 0x205440d84290cb2 0x17ac21f880f13aa 0x2902287c37f0902 0x2fe232cca4d1276) (w 0xf044e384090032 0x38c39e89bf128a 0x2d2c38a84e701be 0xddc21f84d70736)))) (q (q (q (w 0x1a4e58684e68813 0x8ec1bf848103ad 0x310a0ebc0b9002a 0x1cd432284c3176a) (w 0x1354056893d09ce 0x10fc2308bc70e62 0x51c3cb40ad86ee 0x79c121825b0fee)) (q (w 0x148c24b80ad00d6 0x15dc28640ad86ee 0x135445c825b8c96 0x271c34987090b72) (w 0xc1c4c283d9015a 0x5b40b2843f05ca 0xc7c1bb81870302 0x148c3058651104a))) (q (q (w 0x22c2056c4810bd6 0x7e41ec87310466 0x2b4154828b051a 0x61c0c081650bd6) (w 0x14bc25c85230902 0x2ddc240850f03ae 0x5411d843702da 0x6ac55340ad8172)) (q (w 0x139c0658735129e 0x206426b8b4b0e2a 0x6ae1bb8b77087e 0x12040ebc4b910fd) (w 0x2ddc0e381ab0812 0x542fc816d0172 0x8ec48389850432 0x12e446841ab82ca))))))) (q (q (q (q (q (q (w 0x10dc05681ab0467 0x2b605c80150476 0x1cc418f81b904b5 0x182c32884b9104a) (w 0x1c2445c81d70a46 0x24f422b85b909aa 0x14bc21f83771696 0x6ae2f584810a1e)) (q (w 0x17e421f8b4b03ad 0x34424081ab0a5e 0x61c0b680ad0182 0x2e400a823b086e) (w 0x13ba056c0150c3e 0x2e61528a7b0c6e 0x9e0c4894d004d 0x1c4035836f0b0d))) (q (q (w 0x14b40c48513004e 0x542f58451015a 0x5600a84830476 0x1eea056c4ab0131) (w 0x22ca0d5c7130b82 0x2f0211dcabd0e32 0x96e27984ef006e 0x10262e985d70556)) (q (w 0xe861d081a90d91 0xa94145818103f1 0xf3c3b544378552 0x15f40d384fc879f) (w 0x143e2aa889c834f 0x114a00ac0151955 0x6640f3452f8e72 0x25142dc89c28333)))) (q (q (q (w 0x161e2a784530a5e 0x114a30fc639068d 0x6ac2734637959a 0xe7445341ab88a6) (w 0x130c5b2439d976a 0x1ce61c889808e33 0x1dae35184811109 0x27223ddc4811029)) (q (w 0x1f0e29681890812 0xdba3f1cbcf0a19 0x9c01d807100d6 0xee0c485130a56) (w 0x14ba3e1c5eb0f85 0x2fbc15c452f86ee 0x1c7c38d86cb0e8e 0x15bc19547f7957a))) (q (q (w 0x2e623fdc63d06b2 0x2af438a871711d6 0x1ffe26b8377087e 0x1ad422b829709cd) (w 0x212214bc8eb114a 0x9a414887770056 0x1f640788c971726 0x5ec499402b836e)) (q (w 0x1dde55980148d6b 0x2282402c3211931 0x92465048098eee 0x202e14d828107f2) (w 0x202240cc1b701f5 0x2e2c42448098902 0x4445e5807103ba 0x1d76472875c83bb))))) (q (q (q (q (w 0x12da417c1b7178d 0x24bc4d344b78666 0xc7c15c86c510eb 0x16e411d488384fe) (w 0x1d1c16088f3062e 0x2af43ea871b0336 0x226211dc579087e 0x22760cd81b7154e)) (q (w 0xdaa453c4c50f55 0x202429b48d39492 0x235e49889a69013 0x71246cc27f135a) (w 0x27fc5a648e5845a 0x161a47cc5790736 0x1df44b0458786ee 0xdc459e4913928a))) (q (q (w 0x9fc46b8aac923b 0x249619a82ca91af 0x2f4a417c5fd105d 0xb1a4b4c52d0bce) (w 0xbcc5ad497f81d6 0x270e25c88d49347 0x182a19fc33f1815 0x273629689cb8bce)) (q (w 0x12ca4eac49d0b0d 0x59c0f144b38d3a 0x17e45e3469d82ca 0x1ee41e581e693c3) (w 0x120443e43cb836e 0x1dde3bb880893c7 0x190a404c0cd0029 0xd42678209040e)))) (q (q (q (w 0x7742ed829101b6 0x54c64b82151726 0x6dc30087d901e2 0xa5422885391512) (w 0x221c32984df002a 0x292c3dc41dd8eee 0x2e4c0f785df1162 0x302c44e8899192e)) (q (w 0x33422b8709129e 0xddc3ec843f01e2 0x194c0ee8a89113e 0x21643bb8015110e) (w 0x10fc4d141dd990a 0x20b4404827f06ee 0x1ddc00a88870cae 0x11440ee881d1906))) (q (q (w 0x2ffa0eec85908c2 0x16e40cd88b3062e 0x253c45c88f30a02 0x782321c5790736) (w 0x1d464b818504ce 0x15bc1088aa89407 0x4dc18b83330c96 0x17b401780db016a)) (q (w 0x90c28381da816b 0x1d1c3c480b50156 0x2db4501819b0a02 0x2e041b8879d00ea) (w 0x190c384875908ae 0x207c44c839b0af2 0x114426884cf1542 0x195c41687d9087e)))))) (q (q (q (q (q (w 0x54c0788653113e 0x1c2c5448295019a 0x6c1e040b590b2 0xb9c3658a0b02be) (w 0x2d6c389870f05e2 0x6e13f893308ae 0x37c00d84c116c9 0x15e426187f701c6)) (q (w 0x57e18f843f0736 0xf444ec8bb50a8d 0xde41b988a90c8a 0xbcc4d38b5b0d6e) (w 0x211c21f84c30982 0x2164066831f04fe 0x543bb8657105a 0x20742308451090a))) (q (q (w 0x1ddc0ee8891016a 0x220c40e40b5802a 0x77621f88d883b7 0xd0205ac7a30169) (w 0xbc40bf42118cfe 0x1ad2242c29b053a 0x195c385437d86fa 0x2262283c82d099f)) (q (w 0x119455e8395175e 0x19fe07887b28caf 0x226428f802b1511 0x115c3848645157a) (w 0x11fc21f885906ee 0x99c45781348057 0xd428a8a3b1186 0xa8c1ca84ad01b6)))) (q (q (q (w 0x177c1488465176e 0x191464b8bff0bb6 0x18040db8b93042a 0x2a8422b88990e12) (w 0x216407883770476 0x1144262847f0f66 0x227c3ec8295087e 0x543bb80b50056)) (q (w 0xa7a015c4c511c6 0x221a01ac93d0b82 0x540ed88090056 0x56c6478a888057) (w 0x325a06dc7d9105a 0x51c3d9879d04ce 0x78412183450266 0xc5c179803502da))) (q (q (w 0x22741e082c100b6 0x1b6c360894f1416 0x115c38987090e1e 0x10fc23f885906ee) (w 0x33423180dd0fb2 0x235201ac88701b6 0x207413f89a306ee 0x36c01580cd006a)) (q (w 0x1ddc00a843f110e 0xecc28a402b8972 0xc141958c70806b 0x4ce0a88bbf061a) (w 0x4d64418aa31039 0x227c40f823b1131 0x11541b8849118aa 0x1ecc4758aa108ae))))) (q (q (q (q (w 0x10fc32b84c50e2e 0x76e40e847f10b2 0x76c10ac1531511 0x1ddc0158891016a) (w 0x5440481351106 0x10d45764135910e 0xe4a0edcc81057e 0x1bc43ac83bf06e6)) (q (w 0x226211dc6430af2 0x76c44f823b103e 0x211c31084d30836 0x106409d41db9122) (w 0x10cc4aa85ad0666 0x226211dc52b0ac6 0x8ec44f881f0c86 0x12bc22a87910e12))) (q (q (w 0x2a840ed8491095a 0x130c26284c10f66 0x216444887d9087e 0x2074066821508fe) (w 0x1c620edc46301ba 0x121435f89450912 0x23541bc84f70d36 0x38c06f88091346)) (q (w 0x10fc09a81db04fe 0x2d44238015038e 0xae44387770056 0x12440668bd5134d) (w 0x221c01580da816b 0x21f2015c4b90eee 0x18241bb81e9030a 0x1d413380cd08ae)))) (q (q (q (w 0x1c243ac8b810f2e 0x214443f86430af2 0x3c42418819096e 0x543e5843f08c2) (w 0x193444286211196 0x1ddc32784c50f56 0x120c42840db8056 0x37c1798b5b16ca)) (q (w 0x10fc404888301c6 0x9fc26084c31076 0x232c06d8815002a 0xac3bb864f0c42) (w 0x17943b540db8972 0x1364240887e826b 0x19a10ac5e503b7 0xf441e083bf084a))) (q (q (w 0x11e42a386f30d06 0x2d9400d837d10ea 0x37c231827f16ee 0x130c260888301c6) (w 0x202400a81c7087e 0x1ddc09a87bb0037 0x12e446a80db0056 0xddc3218b668477)) (q (w 0x25a4240887d0f56 0x131410a87bb087e 0x202406d802b0eee 0x12e446a84b90476) (w 0x6e25c88d50036 0x18da09ac1350f75 0x1c5c30688eb114a 0xddc21f8abd0ffe)))))))))) (q (q (q (q (w 0x183431b423b89ae 0xa5e47588a5052e 0x1d0c4fe8597119d 0x135c5a982970de6) (w 0x27344f142a386ee 0xafc2fe87ba857f 0x4d421f80cd0546 0x179446a82150736)) (q (w 0x135c1bb8296826b 0x11421084b2842b 0x8543798743077e 0x36c25c8134808b) (w 0x12ec3d74135802a 0xa5e1958358842b 0x1c5c24b80b105c5 0x29541d084c30e3e))) (q (q (w 0x1eac0708327117a 0x12043e58133019a 0x2ddc00a80db087e 0x12e4468821d0736) (w 0x179406d81db026a 0x12043f440b18972 0x22a44a78c4e81b7 0x211424087ca826b)) (q (w 0x12441ae8359045e 0x179414d845505ca 0x4d435b8709019a 0x36c0d189c111be) (w 0x10fc4e1839b0972 0x23da0edc27f0162 0x21f2151c17506ee 0xb8e43f82bf9692)))) (w 0x179421f82a30902 0x12e406680db04fe 0x76e11981db0162 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51509329287318229683920250671667920900),(2,9187550532977523703905),(4,119860593524869),(6,76471310414203474404434055),(7,119860593524871),(9,119860593524883),(10,761166616981053492),(13,761166616981053505),(14,59488956659663841706005026728650768388),(17,27808430166968156451012616),(19,9335097462316812542088),(20,8560104494653659848837),(21,1116985623434682453),(26,4990062091780815740251610734182534),(29,9335151512112632078505),(31,103374078441400680801665031),(34,7068240967807987567645621786259752466201882903341392368550661102837760023),(35,135252682399907),(38,963883583378350217),(41,1008923427472842921),(61,14315015698960621871108),(63,869299743725289634),(66,15089787958356128948230),(72,8043712749231831924871),(76,309521885785499995704404811836),(77,74961444515356986720903317),(83,7674638256168252850309),(86,37783433323421443952287804),(87,25691666153878105062809606),(88,76473745330340619637923904),(90,8153843731632287555634),(92,636377653753832155583490588820),(95,118209647952019),(108,117660697501793),(109,136900472733736),(114,1531292598487629892),(115,767606847874518221259964399634),(125,616563962926232836933973983382),(137,15385039471619370270793),(139,626472621581248754311276781717),(141,32039965706045284361084934),(142,65893320078456071595901070),(144,11806208975237974073365),(145,34155881083312062117519425),(148,1116985626119446660),(149,31133566511758590756855830),(153,9445872482559229968543),(154,15237474514132307189801),(162,711647912471830561),(170,58337681405932862709162129),(174,9335065917328345809041),(175,1260136400556393587523692786761980898278023188),(176,74961444528867785603014805),(177,216060880781411),(187,13134536697925339521029),(190,10773132750418941878293),(191,10773348923201055662084),(202,810742502202318980),(203,1026915284316102788),(204,70126110063686956488917124),(207,2150190453584585897409895756611588),(210,633901773084789917900367741088),(211,13208377720165357772847),(213,59152694563605385090681321257835986966),(214,11953940565911115702276),(224,819750800968704134),(225,1035923583082487942),(226,1035927981531652230),(230,13023617511363596025864),(235,126458870415447),(236,58337607596429223751049364),(237,42540427931299505951556470868535599157),(238,3579060210200840953909),(246,1751958533056086060),(250,1008893737839919200),(251,9003038032051945513128),(252,102266259734690),(254,30528771538038851413549064),(264,34156139261156903927382064),(266,1035914782559707223),(269,42540427933790804630471768255534235668),(270,136902083346496),(273,9003051565391419875492),(276,56494339971704171210417066168866217990),(277,124825649438156246720233486),(285,42540427918892904543293898226621915158),(288,9445602259984048185489),(301,604184865318429938479321612437),(317,8855301951524280041616),(329,837769598330101906),(331,77378373745320017886707871),(332,11363649245956354228265),(337,250089580634908446401164025876),(338,103366241058964),(343,76473745438468247414636692),(351,77380440032890292242514016),(352,104465886920854),(356,1589797059492626440),(359,124833028297934009629335590),(360,124826092160020613624643610),(363,119859452272786),(367,9076897086833086128283),(368,11806208974137992675345),(369,77380440032886435764535392),(396,1000352269719158943043713048608),(405,869299742987010207),(409,860288145685758111),(411,58035154740059337426911374),(415,37783101291044112863666241),(423,3791296843711222888870519410684726025014902790),(431,80273342496835),(433,12027736550504854511622),(435,99515802632276),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(442,13134644785966536564809),(445,15385048483766427336781),(447,1139547611433148585),(448,12027664488512367419431),(455,9003056068993060806820),(456,954875284611965060),(457,61147003104704680988997221355635703874),(459,2150158273491421285300415744196626),(462,26297162171446432800768007),(464,31133049957874784706674695),(465,13503521126143398363182),(466,222108194734179),(467,1337609226201628680),(473,963883583378350214),(474,1035941177416278159),(476,4103505915361204196653999950537266941800259650),(477,12581143384562709635110),(485,70126220951334574932492457),(487,5213203265182361028333447765467305),(488,15053020595190753755202),(490,923326993851793540),(492,1040433780048076967),(493,932334193106534532),(495,13577312601639481843760),(496,986377388634980484),(497,1720443784716410942),(498,119860593524899),(501,1878056575655616589),(503,13577312605486631723077),(506,126034501605920164077404172),(508,32039744295566358048260140),(509,633901471333153050184327233708),(511,123157516836918),(514,309521886228262374873621823536),(516,611616132442295039257380036772),(517,1819512527936544812),(518,255046176864326375480163336233),(539,73751411787511295856885908),(542,20771479608898944531284343423091736617),(546,136902083264576),(548,33551491928950896100589612),(550,77379812613877415105822880),(551,981902380739747986),(556,37783101282028116576215081),(559,51177427936563469212387987541813526534),(579,309516142797443911269879291952),(585,1531277205727518788),(589,12986944723789992796192),(600,25994340227052891329839108),(615,1157564209099710551),(620,1153058410180960425),(622,13614260143428863828028),(626,1153060606586691772),(632,1062977070777794724),(635,1823994134176776196),(643,1157564209098842176),(647,2535581007852476998544656895000622),(649,125906229469331),(663,32644723813301223768604745),(667,138553498501207),(674,262468981064678267941168398340),(675,1842008532686258180),(676,1098981675319574661),(677,138555311210682),(681,2292182188181463838263381710028846),(685,13429788193594314358828),(686,7870515798429769397531877688434732),(687,13429788193594314162220),(688,13429788191944442740780),(692,1715940185089040446),(696,125359358771287),(697,1135039063399170220),(698,117658348167254),(707,37783101282031965672456265),(712,131957436039342),(713,596758434119235748101247860910),(716,995412079304810661),(738,5132066197616804108732484799856840),(759,16980549716),(761,623994323909329235074650570885),(777,15237573608719084118071),(778,210014103388219),(779,123158187925568),(782,74357940935341591244529842),(783,1661864000788758560),(786,1787965337157812228),(790,1711436585126035516),(791,4949482416688578056022604863799428),(792,4868332964281059952614886513688712),(796,3023169),(800,1153060608667254972),(802,3383639),(812,5192923313020897940780125247914052),(819,1819512527466643500),(820,3481897),(821,1842030525603495980),(822,1783483730447679532),(823,8389304373),(824,14352044320389790793794),(825,14499618272979467206722),(826,262470492037476332793191841836),(827,7748447747163028619411),(828,15385147558008749203476),(829,9187541525778134745284),(830,11400650838089163833364),(831,136351724003358),(832,136902083272768),(834,1031427680908943508),(835,7047444454062500708488),(836,3514641),(837,3547409),(838,14942340130748496445506),(839,3186967),(840,13209409044479287418887),(841,30528992921485734199197732),(842,3547421),(844,3252517),(846,127555161366691),(847,13208332681418627137543),(849,9445854496203099005097),(850,4612194980716457140297),(851,68725181423666),(853,3547433),(854,756685010740740136),(855,14905446628855839596585),(856,262470492037476332793527459884),(857,1472713363241877508),(860,75566940623001156706558099),(861,563003285439946772),(864,3547445),(865,562996688168976449),(868,255041945254946268964603609110),(869,3547447),(870,3187015),(871,80273342496875),(877,3547457),(878,30528992813381748808515604),(879,74960780076748575259418709),(880,3252551),(881,4612100396326377119764),(883,3318087),(885,1026900988382969956),(886,900800198816596040),(890,34155954825245761330094088),(891,1481734860644696132),(892,1481740908830965798),(894,954843394345042004),(895,74357830281905344559308966),(896,14610298737421724516418),(897,1134987379439861884),(898,1080944183911415920),(899,963850593599782998),(901,16644833367),(902,671105069659865153),(904,37782658488111104241606697),(906,31133566489239492302766102),(910,3449189),(912,819735405523927094),(915,37783433305410893599178784),(917,3514721),(918,1035908187637710950),(920,1008886589873487968),(921,810728206269186100),(923,15385071001765033975876),(924,41875631369449486008200261808541991044),(925,1040435979809603759),(928,1744982),(930,3449191),(931,3481959),(938,1153060604975915181),(939,15053047628335000698926),(942,3023157),(943,3481969),(944,130881457447797740938911782),(946,72846082535909922618753184),(947,1121499673590669445),(948,1040435979809554582),(950,1139516821281816738),(951,108210298332287599078989862),(952,15385039458423552778281),(954,105015844151461),(960,4612194981816908103728),(961,604183654621506695799975886996),(967,1139547611097129129),(968,136354073264332),(969,136351724003460),(972,1040432130579153043),(973,1080943079768596521),(975,711649014467035166),(978,118207634505758),(984,8855256897381701705751),(986,8560329705973257527462),(988,8560329705973257527465),(989,136901412257846),(990,76171218997795045942567060),(991,309519165702428384634585186336),(992,12986944727637813633041),(993,77380439965325850861543593),(994,74357719601440899416244374),(996,125906229543045),(998,13134536697925339783204),(999,824251651481321574),(1000,9002835366219214913669),(1001,1843272),(1002,34155954825252360077754390),(1003,9335097462319832539309),(1005,77380587377132908953485472),(1009,40878588658345834222744363837555269801),(1020,968389929234120836),(1021,42540427933790804372703798264788680863),(1026,14094753691269427855407),(1029,33617972127196917411006672028756578023121134911508),(1030,77380587534779238151790760),(1039,8855477612800871088297),(1047,616563963369094323335022846086),(1048,12101573072442572177416),(1050,29319845686892426971840520),(1052,881516073602648977986883854404),(1054,5192923329948036491539579221205157),(1055,126037453485803870320500804),(1056,77380587620352029118341288),(1057,15384967400829514850324),(1058,633901773675207329297907171490),(1060,136349240836228),(1061,65893467769502251583946894),(1074,981901280825409620),(1095,1026940575633997924),(1105,1107989974220185750),(1106,3416421),(1107,123155906297943),(1108,3383607),(1109,3416445),(1110,8412679160296561352741),(1112,1071984270166614182),(1113,1720442135448969278),(1114,1531274456680013844),(1115,1121500773102272671),(1116,3383679),(1117,83021986971678),(1119,3121521),(1120,37783433377478385121067088),(1122,8744567407048492089396),(1123,16443154556),(1124,1157564209166024768),(1125,1157562001754161216),(1126,1139547611097506012),(1128,16710893640),(1129,74356280534697629862477956),(1130,786504),(1131,4612068869480053661749),(1132,3579051201352318771253),(1133,562996687028076576),(1134,2271904730338006202848682145497134),(1135,106113677393950),(1136,1544781406935744532),(1138,1035927981732978822),(1139,13245226163519336554518),(1140,13134536690778379984932),(1141,3416405),(1142,29319845686888028522807328),(1143,1391648023146627120),(1144,968378385771675798),(1145,13208364209366475923529),(1146,3449173),(1147,25692699239112873404039188),(1148,34155954825249611298553864),(1149,210015110414398),(1150,1873533183140954144),(1151,1724914395572043824),(1152,4612194981816908087334),(1153,2629943),(1154,19647332235247982129479712),(1155,135802303979668),(1156,869296994543542434),(1157,9445818439364976648352),(1158,76473561146694288360972484),(1159,8560158544446727987336),(1160,3023207),(1161,187475121938485),(1162,136349441753140),(1163,9445872508951536042172),(1164,9445872510601272983731),(1165,1153060608666992819),(1166,1121523316177084485),(1167,16980549684),(1168,9076622340864785694855),(1169,9445872497404247711892),(1170,74355690216367624021074070),(1171,9335097462319832473764),(1172,13208364209366676987945),(1173,11806425149670160670752),(1174,1531305795311542354),(1175,3416373),(1176,2793781),(1178,1646678),(1179,704584),(1180,12101424440460393652241),(1181,2924885),(1182,30528992889958886600376340),(1183,8781695141206178586793),(1184,855784546259771542),(1185,29319845709414273399390228),(1186,3514709),(1187,1391659019605147668),(1188,963858837386477632),(1189,8892375584755768656008),(1190,127554691555464),(1191,3383655),(1192,2941285),(1193,202317723689008),(1195,968374537145335958),(1196,2398346975799809458208),(1197,1715930838434857028),(1198,1441205211435073591),(1199,2398346975800010735636),(1200,208915598680117),(1201,9482747967847440818229),(1202,34155954825250710810312726),(1203,208915598639164),(1204,1153058409173934249),(1205,37782326356633689086378022),(1206,1396151622304153638),(1207,1391638675888308232),(1208,19647332181198188725927944),(1209,1116998822943662096),(1210,1387154318989631508),(1211,3449161),(1212,2892105),(1213,29319845686892427106058248),(1214,307042076661112988414421516332),(1215,1107986125593821331),(1216,623995533130310267332200071364),(1217,76171182140357687318487176),(1218,1139514621721690274),(1219,3449129),(1220,14020088513050473963612),(1221,16710811732),(1222,1193490186344906756),(1223,1387141674270367780),(1224,1121496924677243028),(1225,2793801),(1226,8560320698775009263749),(1227,1044935730206638215),(1228,1396149973036736550),(1229,1441205211435089968),(1230,13134536697924198768681),(1231,74357940741665912989671572),(1232,16710901844),(1234,8892267485169968095374),(1235,1387155418836803634),(1236,1711436585461653596),(1237,1396151622304178214),(1238,1531277205324841013),(1239,1071983720276615337),(1240,1531274456545656883),(1241,563017030140698686),(1242,7674638255618497036424),(1243,19647332235247982129446932),(1244,563017029469773877),(1245,26297162157928486757777430),(1246,37783101291024869933637685),(1247,3514697),(1248,26297162157928486757777439),(1249,712776),(1250,4612194962023282827317),(1251,12544240884268099321929),(1252,1153058410315186357),(1253,1153058410315186405),(1254,1153058410315161769),(1255,114860497212360430753120276),(1256,14362591329),(1257,8412616116498780954676),(1258,37783101282034714451525705),(1259,15385147574503235821645),(1260,1396163717401862163),(1261,1098981675453816996),(1262,138551351550127),(1263,7121267470700773638303),(1264,616563963369094323334083297414),(1265,136904499298400),(1266,12101573072442572193800),(1267,9003042535651304448173),(1268,968380035039142047),(1269,76171329511625752231428244),(1270,37783433354950489835978772),(1271,869298644079460514),(1272,1711436584052219964),(1273,15385147558010427047996),(1274,34156213124709237045723168),(1275,34156139337732942207516704),(1276,29319845686892427106353184),(1277,279804977834523939713378205728),(1278,12101519022650443767878),(1279,15237506057473788264470),(1280,3579051200253008281620),(1282,13208332681418425950249),(1283,1098977826827509908),(1284,77378373754332164943773841),(1285,3481929),(1286,25692699261640218597556232),(1287,1878051627853185044),(1288,77380587570812985120686244),(1289,12544222866021097775172),(1290,1531292598621872148),(1291,176480005619772),(1292,4612100385331260874784),(1294,5192923331761572817436508843057330),(1296,117659019255848),(1297,9445602263832338882705),(1298,855771900802088983),(1299,136901278048308),(1300,117660629868608),(1301,7674566190327676371077),(1303,562996688168910868),(1304,62870636662092569238446216),(1306,3137895),(1307,105565935476894),(1308,1121523316177813670),(1310,57126357171771944827691044),(1311,1135012672032972972),(1313,1612350795918393382),(1314,77379554359460933129224351),(1316,1107994922022486151),(1317,131957435981998),(1319,1396183508611162150),(1320,8781695141208258961583),(1321,9445602264932722991264),(1323,13134644792563942072388),(1325,1711436584052072507),(1326,77380144655277888233537695),(1328,3481957),(1329,1720442135448633391),(1330,208915598639163),(1331,210014908588079),(1332,9335137974922383736992),(1333,103366240837765),(1334,9445872513900143747260),(1335,9076843046387410083975),(1336,37783433377477284535599152),(1337,5213094309532466471032427897823368),(1338,124807187701924),(1340,12101573059248096681992),(1342,1153027618216861757),(1343,855784545655709831),(1344,1040432131183132807),(1345,9445818439364506919072),(1346,255041945254959779763485720598),(1347,13208364209365737611302),(1348,16644292695),(1349,62870636594538024132477063),(1350,609140250887777570182977994900),(1351,1711436586065502273),(1352,562997787881906196),(1353,1108016912255041711),(1354,1107986125795221654),(1355,76473819180408546650243222),(1356,1612349146651205670),(1357,1040435979809628310),(1358,74357940935336641697374386),(1359,15975173135897138167840),(1360,824254949814952086),(1361,136351724003415),(1362,855784546394038422),(1363,13208332683068834390054),(1365,1121500773102297223),(1367,9076870068535266418886),(1368,9445602261084432236694),(1369,68725315903541),(1370,307042983687519092713074475052),(1371,125355601207437),(1373,1153058409375260853),(1374,12618036865013211799574),(1375,1098981675453816980),(1376,118210252169382),(1377,1878069770868924493),(1378,196819494387791),(1380,1603340847884836932),(1381,61147003104702565368812895754579968066),(1383,1441220604597854240),(1384,108312969494662),(1385,73752887527039391577047172),(1386,1333088032240345093),(1387,1108005919286411414),(1388,968378385771700374),(1389,107598198429891477224464425),(1390,195720251220036),(1391,2271899778577775274351287710793772),(1393,74357830281905344559374511),(1394,981902380337037398),(1396,136353669718109),(1397,9335151509363249086651),(1399,9150670559477277343948),(1400,9261364528668149719208),(1401,9445872508951535780027),(1402,75264044833085625088704680),(1403,981897982156251301),(1404,2941239),(1405,1824016129711505474),(1406,1783483733065171010),(1407,1878047779361161236),(1408,1085473625552068770),(1409,134153036538019),(1410,1878060425020194884),(1411,19647332235249081641074710),(1412,609136625549358428175966994566),(1413,131957436063918),(1417,881501563282706316697627066372),(1418,14020088513050138124341),(1419,138555311210687),(1420,100616454529047),(1421,4612194984565821636688),(1422,76472859994752709356159124),(1423,9445872513900143747292),(1426,13208377720165357969481),(1427,13577312604387119996969),(1428,76473782561666368001245357),(1429,7121298999746791473297),(1430,959370086871089300),(1431,73753367372096930460377261),(1432,1153058410180968679),(1433,1153058410181042407),(1434,1121496924476006559),(1435,9003074085041173471396),(1436,1139547611433148645),(1437,1121526065091354820),(1439,9187519006128649724039),(1440,15237474531176885067814),(1441,74357424264358147099312296),(1442,104465886789671),(1443,1121527164602982497),(1444,1153058410180960485),(1445,31133566480230643780583444),(1447,7010586994713040175239),(1448,197370525368382),(1449,32644723813297375276466196),(1450,12544240884268099248148),(1451,1387141674270367764),(1452,1400676115538296870),(1453,25692699239116721896177684),(1454,13577312605487772540976),(1457,1860055372158091314),(1458,2150158272886700121074969509773318),(1460,1396163716931960851),(1461,36875853429412795251048468),(1462,761195758267564177),(1463,11806353092076256960529),(1464,1121499673456427156),(1465,76473561187228334476247204),(1466,4949482416688578056024804088381572),(1467,67),(1469,7121289985950399873183),(1470,11363757335096324431892),(1471,14905446628856040955950),(1473,1135039063399170237),(1474,13577312605486631624745),(1475,1441205211435089980),(1476,29318849481640505531318292),(1478,7932955736241568268438),(1479,126035018141776923609833493),(1480,1139547611433148648),(1481,1040432131183288470),(1482,1139547611433148647),(1483,1031424932129833108),(1485,75564874335441879278280851),(1486,1031424932129874068),(1488,131957436039345),(1490,571993285661066193087746924678),(1491,1040435979809603750),(1492,7261914757906635710466344683380773),(1493,262470492037476332790507159556),(1494,887308094182588581),(1495,1040457421293019305),(1496,15385147560759206117436),(1497,11363649242107862130708),(1498,12617964804669790674951),(1501,1098977826827509893),(1503,77378373745318368619266207),(1506,1031430430090764457),(1508,761196308023378055),(1510,8892371081156141301896),(1512,1333140808999944228),(1513,1153058410180968631),(1515,77380144848956866029813934),(1516,954875284611965093),(1518,118211661512887),(1519,16644751457),(1520,136349106315297),(1521,8707908163811694452869),(1523,16644751518),(1524,1108003718115508390),(1525,16644292705),(1526,11437445230550093045801),(1528,31133566511758590756855849),(1529,12101528030949210136644),(1530,604186074354943536044875022504),(1531,8043676736929299423367),(1533,1396161518579933222),(1534,93694149344588813329276937),(1536,1107989974220185766),(1537,968361891486400648),(1538,15089914069593136472110),(1540,402911936794586905668454704529741002719236),(1542,13614192578988086059081),(1545,309521886043794948981476966473),(1546,20771479608898944531297854221973848105),(1547,4612194981816908169281),(1548,12544240880419607224340),(1549,9003074083391570214949),(1550,487301963791058876397327476192998517260292),(1551,210014103412795),(1552,11806425149670295044137),(1553,307042983687550617910466068524),(1554,1612356293946564646),(1555,1585320401323032641),(1556,119989097627488584571437060),(1557,126037453485803870320500809),(1558,12545173132139743944757),(1559,122105418945716624359235621),(1560,11806335077677747535905),(1561,10920981434130827100168),(1562,1720442135247331383),(1563,68915892976479219582009398),(1564,8264956578477043122272),(1565,571996004748067680566650110048),(1566,134152566628500),(1567,74357498236005667501957255),(1568,9076667379610442629270),(1570,56494339979131811446129347818260963334),(1571,1139534413736353968),(1572,11363487112520941248532),(1573,14610330271413866733609),(1574,1387137825308483604),(1576,12101455965657785245703),(1577,13208364209364596613161),(1579,32039965697034236815646726),(1580,9003096605238333579460),(1581,76473302878739515617616004),(1582,5192923329947593612037680822288544),(1583,1098981675318534181),(1584,13577312601638340927529),(1585,17614319630945720442027993338986151940),(1587,4612194981814827728934),(1588,9003096601389706879145),(1589,8486322024707429556361),(1591,1914091971422289968),(1593,8560320671284534255752),(1594,1603338098971279396),(1595,1040457421158785193),(1597,1031427681043259561),(1599,1040432131384615062),(1603,74357940741665912989597844),(1605,761196308627357831),(1606,633893309312749000191349375135),(1608,76472859994756558921998496),(1610,136901278040116),(1613,945894393044345652582124429374),(1617,77380587377136757579727008),(1619,100616253898804),(1620,123157382619188),(1623,136901277966388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675390,get4 s2675390 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675390 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ce2c78419066d 0x8a0edc1db0d01 0xcde27a832786e2 0x24e21bec06514f1) (w 0x149c44544258856 0x2a8465144798a3a 0x1eac46f80f1065e 0x1eec24087cb098a)) (q (w 0x76e34081db0972 0xb3a242c06513c9 0x20f45b842cf9152 0x17946548923054a) (w 0x12ce1bb86588913 0x11e628e84791006 0x1eb44e081a30fd5 0x9f40a884b3186e))) (q (q (w 0x32a461e8b71034a 0x10fc24484790736 0x12042f2860b0c42 0x2dc4275891888f3) (w 0x11e465485e5054a 0x11e624085e50c16 0x11e4244c30b1951 0x241c65744798902)) (q (w 0xc2c657447988f2 0x32a223cc479096f 0x287225dc5e518ba 0x1d540fc861b0516) (w 0x8bc25d8ca91606 0x1794305835906ba 0x1226240810b0912 0x274c3ee840d1005)))) (q (q (q (w 0x10361db88411002 0x25943fd80e10f41 0x231465481a302b6 0x1f743db88030fea) (w 0x12ee26f863d0c42 0x1b2210ac21505c5 0x1fc440d87b10346 0x68c070896489d7)) (q (w 0x12e440a87e90f56 0xc5c10a839b09d6 0x120408587fb06b2 0x137c53684bb1606) (w 0x10fc31f8491081a 0x17f42fc85d10bca 0x270c23c84b70912 0x2c634081db0162))) (q (q (w 0x2c605884b91191 0xa8c070c5c11279 0x328a0edc17506ee 0xd845b24047808e) (w 0xa8e1bb8b52842b 0xd8625c84811101 0x55c14b40b18162 0xd5c2b5832a852f)) (q (w 0x17942e2440d8c7a 0x122606681da88f3 0x2eb41c8830d09c9 0x145c27684ef0072) (w 0xe626d85ed0ac6 0x119432484c30771 0xee61b9843f0572 0x694403848911a9))))) (q (q (q (q (w 0x137c25c888702b6 0xac3f987d9087e 0x124419341a58162 0x211427a8065085a) (w 0x8bc2b782050f3a 0xd641ae82971446 0xe5a193c5ed0fb2 0x22d424b83b901be)) (q (w 0x282c3af89450786 0x1af435f88a90c8a 0x33414d8b5b0d6e 0x29144b98065085a) (w 0xc9c172830d060a 0x10fc262827f0f66 0x1fcc44887d90c42 0x124419b43278056))) (q (q (w 0x1fc422856f040a 0x17b41ac835d045e 0x1db45518ab0866f 0x1e74032842d066e) (w 0x227c193881d02ba 0x10fc22882950072 0x1fcc44884db0fb2 0xe61db815b0056)) (q (w 0x311c3aa82971511 0x235401c88070616 0x2ddc0d284b9110e 0x141c05888990fb2) (w 0x316c27940398162 0x13ca0aec5ed09da 0x16da0d2c3870326 0x2c041c18af70862)))) (q (q (q (w 0xa5e27784ed0c32 0x2e9a193c5ed16e5 0x24240f34337851e 0x176414b4397929a) (w 0x158c2f68a6d15e6 0xe1c0c58222852f 0x2c444d80388447 0xe1e0ad870a8073)) (q (w 0xee60a880f11561 0x10c63ec8a5d1511 0x12de3ec832b1511 0x7f41b884f11121) (w 0x19421684910046 0x81410489730c82 0x227c29d84b703e2 0xe1c1ac835d0862))) (q (q (w 0x71c1db84f9087e 0x12ee01587f28863 0x226c4e180390862 0x4d440e44318162) (w 0xf0c06e86f11562 0x227c032842d11f2 0x12dc1ad826112e6 0x12ec40383870736)) (q (w 0xc34182830b0eda 0x226c4e180390862 0x2c426780b10fb2 0x4d644d802a8073) (w 0x1bb214bc529052d 0xc160098009001e 0xe1e2d7858b0ed9 0x2432218caf31601)))))) (q (q (q (q (q (w 0xe441643838706 0x98c51840398162 0x12de30087c48163 0x2d12267cbd10221) (w 0x16da275c1cf0666 0x2fd427783cd040a 0x2fd410584ee879b 0x17b42e885d314da)) (q (w 0x141e293864d0ac6 0xf3629383cd0cf5 0x1222294c333116d 0x278c4e18489887e) (w 0x15ae25c8c950972 0x19ec27784e517b1 0x19342f28a6d0bb2 0x2f4a2cbc5270ac6))) (q (q (w 0x16be32685e50a4e 0x15ac29385071721 0x8ec26b80448a0f 0x2f4c28e87ed0736) (w 0x1fbc32685e5087e 0x36c15883770fc2 0x1f7c0ee8038808b 0x1163ee80db008a)) (q (w 0x1f7c24088d90fd1 0x1f7402287eb0b5e 0x270c01c843f0a0e 0x23ca06dc70b008b) (w 0x314444c845f0b0a 0x13d427783710a2e 0x282c62682a102da 0x1c2438786c1129e)))) (q (q (q (w 0x33417984550e26 0x176424880b50b82 0x226c21f8a6d122e 0x158c2f68039108e) (w 0x77632984891122 0x307211dc517166d 0x253c11d88990736 0x1c240b6816f02e6)) (q (w 0x170414182810436 0x124405a863508aa 0xe4423889b087e 0x122444885630bda) (w 0x67a05ac1dd0ca6 0xa0427f8a0d00c6 0xe6c3a185c10506 0xdc444c884316b6))) (q (q (w 0x7ec1058a110476 0x2d458f861b0622 0x211c44d833d087e 0x22442b185ed0072) (w 0x77417286530912 0x1fcc06d8807019a 0x1da2022c9c3008a 0x1b4c1a040b58666)) (q (w 0x77625c87e881b7 0xe210dc2190ce9 0xfb44be445f85e6 0x141e5c2859d0913) (w 0x69c0bb8c63039d 0x1b0462441a78d22 0x1d7c62485068ad7 0x94c389870f0d82))))) (q (q (q (q (w 0xccc16a88b68a0f 0x18ec31f856f0622 0x23fc45942d58bca 0x176c30688b7062e) (w 0x22d424882f305aa 0x130440a87ab0a0e 0x15e40af84c50986 0x21f412982bf10fe)) (q (w 0x221441d87cb1102 0x179419e86210972 0xafe21f803903b6 0x57216ac1bb1249) (w 0x120415f43118722 0x1b6c3248340857f 0x124612987130a0e 0x150c4a98c0d1129))) (q (q (w 0x33415f45438a82 0x16be24081dc857f 0x17c4f242bf857e 0x183625c88848b8b) (w 0x84230dc2bf0c9e 0x846346897d0816 0x5b42ce875d0541 0xdc459d84f30a9a)) (q (w 0x130c260850708ae 0x94c2f2862105e6 0x21f426d85191076 0x10fc01c81db0972) (w 0x31244be880a8c6b 0x22d4497875f0952 0xd0424886d30dae 0x15fc260864905e6)))) (q (q (q (w 0x20ec12986210c6a 0x76c32784b91102 0x1d8a31ac43f0072 0x94c2cf82110ad6) (w 0x7e414788b68423 0x18e41a0456b8666 0x7ec4be840b0b3a 0x1e5c0a78aa10ad6)) (q (w 0xbcc3468211085a 0x141c45a80f10952 0x130c26088150f56 0x21fc2bc815f098a) (w 0x20ec3e588810c6a 0x188421f81db0972 0x57e01c82530c9e 0x57a254c423077d))) (q (q (w 0x77415f861b019a 0x270c65782bf0c9e 0x23bc150415f808a 0x57c22f880683bb) (w 0xb5630082d4857f 0x2f605e848f089d 0xccc0ee856f1835 0x36a22fc5ed062e)) (q (w 0x269c5b5892f0c8e 0x1a842c0822a81b7 0x7ec0e9840b07f2 0x2d940fc819b00be) (w 0xa0c14082d50596 0x2f406d82df04fa 0x117c09d81370106 0xdc41b9868d074a))))))) (q (q (q (q (q (q (w 0x1244078815308ae 0x180426284c10f66 0x226c310846108a2 0x130c2f687d9108e) (w 0x136c27c889f04a6 0x221c21f81db1122 0xe44e182bf0972 0x57c02288070fe6)) (q (w 0xc7c477829a8107 0x25f463740bd84fe 0x7741a0816f0dae 0x25bc62440db84a6) (w 0xef406d840b02de 0x115c1b9868d0422 0x22642bc84c10922 0xafc05e881d0106))) (q (q (w 0x188421f81db0986 0x94c40388471136 0x227c3f989c30072 0x2122041c04502be) (w 0x33404140bd80d2 0xd206dc15f100e 0xd6049808f047e 0x692049c2890f91)) (q (w 0x180457141a58bea 0x76e1b2854483a7 0x1b8a0eecb03086d 0x2c04842118956) (w 0x8ae0a88bbe8123 0xf2a15fc5c70811 0x14fc28742d58a4a 0xd9629f855285bf)))) (q (q (q (w 0x11e21d0c0e30741 0x8dc01a43a58a4e 0xf2e61e8a8c806b 0x58200ec1750039) (w 0x179c1e6416187ba 0x10261858c90879b 0x24201dc5ed0075 0x5444ef409187ba)) (q (w 0x7660a881d8886f 0x2e521a7c53f069d 0x14c45c8445f8bf2 0x1c240e48b4088f3) (w 0x123e60c8b4b141a 0xe9659c85d30749 0xb3c5308b69034d 0x1b2c3558645129e))) (q (q (w 0x10fc38987090e1e 0x30620d3c4d70346 0x123a167c43f0776 0x75c1cd857106ee) (w 0xedc1d2843f0777 0x30ea247c45f08a2 0x2d41e582c71776 0x12463e5828901e2)) (q (w 0x141e01c843f0245 0x18342838491114d 0xe42fe833d0bca 0xeee21f83bb0ae2) (w 0x2cd4199898513cd 0x1f2c26287ab116e 0x179414483bb0972 0xeee24083ff091e))))) (q (q (q (q (w 0x75c0d182cf0ae1 0xedc22883a508be 0x108c0318baa83af 0xddc4fe8a0d091f) (w 0x124660c870f1416 0x118c0d58c5f0571 0xb9409284c10922 0xd041a389d9176a)) (q (w 0x1b6c365864514c2 0x306438987090e1e 0x12e4440887d06ee 0x10fc30682530986) (w 0x75c18f8b770bca 0x8520d5c0390776 0x1aac32289d9007e 0x10fc3b187590d96))) (q (q (w 0x27645da8214807f 0x75435088a90c8a 0x5b401f8b27077a 0xdc433d84f30a9a) (w 0x167a01fc253087e 0x1c3c3af859d0912 0xd1c17b812508b6 0x2bfc36943bd8682)) (q (w 0x4fc51243bd877a 0x1b6c3658347057a 0x1e5c02d89b48913 0x122437d837d0782) (w 0x104420b822d046a 0x66c02b83b30382 0x15dc285850d072a 0x1eac260803f077a)))) (q (q (q (w 0x94c26184b91102 0x137c28c84db0c1a 0x118431085f90356 0x2ddc1db85e5087e) (w 0x75c262831f0562 0x306201fc0390776 0x12e443e887f034e 0x1834129843f0a86)) (q (w 0x37c10a83bc834f 0xe842bc89650982 0x137c25c887f0346 0x94c0d384c30a86) (w 0x18840eb803f0c1a 0xeec18f8b77087e 0x17045fe403f8072 0xf441f682a309d2))) (q (q (w 0x28341df80630a8e 0x282c38986cb06ee 0x69e60c870f14c2 0xfa0d5c1a3059d) (w 0x57c4e185af0902 0x75e25c8880807f 0xb3e01c83610035 0x75e01c81d70035)) (q (w 0x314a01fc2cf007d 0xac04142cf929e 0x4d2041c03f1136 0xfc3854361807e) (w 0x20321dec47f0777 0x2a844c284b3022e 0x13143d980f102a6 0x1f6421f84df06c2)))))) (q (q (q (q (q (w 0xeec329881d0106 0x45e01f83bd10b2 0x29b4153818f152d 0x2a921b0c2890be2) (w 0x10cc2c685b30eea 0x12b41c8879109ea 0x2a5c2e98b1f095e 0x2614183830f152a)) (q (w 0x158c049879306c2 0x194c1de81171122 0x20c2f887d908a2 0x45e1dd803f103a) (w 0x12da187c42307f1 0x2d2c29e8899037e 0x2d3a1b0c85909be 0xd84448818f0666))) (q (q (w 0x5844248591001a 0xaa42a4816d01a2 0x54c5508985054e 0xef426287b301e2) (w 0x207414483bb022e 0x20c2f887d9087e 0x162c4c2400d807e 0xe4421a84e50b5a)) (q (w 0x136c11d84ed0326 0x158c32985f10a2e 0x1c4c3b08708822f 0x10e449c879c82c3) (w 0x12b404d43618836 0x261442283e7055a 0x16cc3a782190abe 0x153427b86250cda)))) (q (q (q (w 0xa8c0bb816d02e2 0x9f42e0828509ce 0x1f64423889b0c42 0xd8453086530be2) (w 0xddc60c870f1416 0x12b45778153113e 0x118c26982b9095e 0x13043d981a702a6)) (q (w 0x226c44c84c50986 0x27643298083108e 0xe418f87130d96 0x343848645176a) (w 0x30643878a0b06c2 0xeec44f8377087e 0x6ac01f83bd10b2 0xfc1de8859001a))) (q (q (w 0x26e01f889b0976 0x115c22a84970429 0x130c364816101be 0x22641cd81a30742) (w 0x224401d81170fe6 0x226c21f84510136 0x3418f80830fb2 0xeec1de88590072)) (q (w 0x8a01dc03f113e 0x8e211862500c6 0x151c50584a907a1 0x283422b80630e1e) (w 0x37c0718463042a 0x30c41a34083887e 0x22a447586d108aa 0x8c1fc409b8d8a))))) (q (q (q (q (w 0xd0409282f70cda 0x115c38986db068e 0xa140d0819d042a 0x26c4ec82b9057a) (w 0x226c21f84c10106 0x130c006831f108e 0x216401d803904a6 0xf02006c03f077a)) (q (w 0x12ea011c3bf091e 0x3601f889b001a 0x3c401dc46113a1 0x17f401c833d0796) (w 0x3c445380c10bca 0xe40af833d0796 0x17f42f2800d0182 0x2fc41d0811a807f))) (q (q (w 0x117c1d2887f10fa 0x21445bb843f08a2 0x20e01c831f1102 0x271a04dc121068d) (w 0x19144758bb518ae 0x21f404d86d10da6 0xe44408b77087e 0x53c51284648237)) (q (w 0xe54525823f047a 0x19451c850d0f2e 0x5b40e781d50336 0x136c28c82e30172) (w 0x137c2f284f90bf2 0xe6c0d18a428173 0x253c4c380b910fe 0x26c36886d50c8a)))) (q (q (q (w 0x131426187ab0236 0xc7c041888504a6 0x12e442887e9102a 0x120c01c815f007e) (w 0x1c2c00680c1087e 0x17c418381f6807f 0xa1461786928107 0x17c1ce40b98b82)) (q (w 0x315c08986d28237 0x68c54241218136 0x2ddc21f8228824b 0x69e240803e82bf) (w 0x6ae14480f10f05 0x131c46a843f0965 0x30406d803f1122 0x13a20e7c1a7001a))) (q (q (w 0xf041df81c907da 0x29844b682b908c6 0x1c4c38786cb1416 0x315c62287010172) (w 0x261410c84c30982 0xc7c3ec889b039e 0x46c27b86250072 0x17c40a981ab103a)) (q (w 0x23541bb80c101b6 0x22443f9803f098e 0x3406280cb087e 0x69c54481a7108e) (w 0xc7c08d81208173 0x6aa08dc377087e 0x46c40e8a8902a6 0x226c01f80c10986)))))))) (q (q (q (q (q (q (q (w 0x36c2f88891108e 0x69c3f98253001a 0x227c26388d50072 0x69c01f80b90ca6) (w 0xaa455089848173 0xa2404987930237 0x4860a985ed0fb2 0x130c1d081610451)) (q (w 0x48440e831f0346 0x11408b88990736 0x34060843f08a2 0x1fcc3ec88471136) (w 0x235401c83b70172 0x1160d3803f098e 0x1f6414480f10235 0x23ac5da815e822f))) (q (q (w 0x26c36886d30c8a 0x130c08b881d063e 0x11444f825301b6 0x10fc0a988d50072) (w 0xfc263800d0182 0x17b40d387f31136 0x360d38a890172 0x22ca01cc75f0d8d)) (q (w 0x75c006403f984a 0x92433540458902 0xac00640b9849e 0xe42006c0451136) (w 0xb12015c3c707ee 0x2fd2022c5d30bbe 0x36e26d823b0416 0xf3208bc23d103d)))) (q (q (q (w 0x46e26d864d0ac6 0x4860b48167058d 0x2d20afc1bb03f1 0x4ea05ac6010242) (w 0x1f3c07d408d811a 0x1ee207dc1b709f2 0x5a6291882f00aa 0x13620d3c22f03f1)) (q (w 0xdac3dc41ab8ca2 0x45c4d741c986de 0xba417b8666822f 0xbb417e8666839f) (w 0x3c009836883af 0x8a61c6838907ca 0x1aba151c0550581 0xaf61a483430636))) (q (q (w 0x676192819d1331 0x162171c0eb0f31 0x1661d785150832 0x4a213dca3704f5) (w 0x19ac3ab412980e2 0xe7603f876886c3 0xa621d7c5ed0475 0x32400e43bb91de)) (q (w 0x24bc33487471766 0x7613f86c50d8e 0x29a2064c27306ad 0x145c06d435782a2) (w 0x22c09d40db8ac6 0xf1e0c082a6877b 0x324206832b0bb6 0x19ea064c30b04e6))))) (q (q (q (q (w 0x186458f43cd88ba 0x2cec2c4845d0452 0x2d621f2c563168e 0xaee4dd82bb0b7e) (w 0x79a1f6c1a3154d 0xf4c1c8440d84ea 0x14409d415d82ba 0x10d6130876c8867)) (q (w 0x133218cc1cf0631 0xd1a21cc4210946 0xc6418e845d848a 0xc76190845c8633) (w 0x2e9a131c26303f1 0x2c0c3db445d837e 0x119606b899e88c7 0xd22244c0690221))) (q (q (w 0x1ac2247c2f70496 0x136c29d4491849a 0x5b424bc4f509e2 0x16840ea83710a9a) (w 0xedc12a80651272 0x53c04589a48947 0x12b606f8c288953 0xcda064c6550191)) (q (w 0x1402194c3970652 0xad64a789ff056a 0x15e44a788b91935 0x6dc3008c00866f) (w 0x193432a882c895f 0x12ee23d870a8967 0x134e179814b1209 0x68c1f68af91355)))) (q (q (q (w 0x12ee23a84ba87db 0x24f2272c77111f9 0x5d41bb86dd0b86 0x143e1bb8adc8a0f) (w 0x1152292c589155d 0x19341f2453192ea 0x52c2528a1887cb 0x1264380453b85f6)) (q (w 0x1efa24ccb770c4a 0x29241d9453d894a 0x1444163858908ce 0x15c0e045438a1a) (w 0x2c020e0c50d0a16 0x297452285458606 0x8d452945539506 0x21e400685ee8abf))) (q (q (w 0x16b623a88688b1b 0x57a2d7c3771591 0x57e26d851502ce 0x16ce572800d10c9) (w 0x21a22f7c00d10f1 0x11bc2f7861b8902 0x2d5a312c4750902 0xbac1fc4635819a)) (q (w 0xc34195463785f2 0x18ee19788f08c73 0x9e60f881f304f1 0x101618f860f0809) (w 0x158633587510ac1 0x217231fc0f11535 0x262c24086418972 0x191628c84f28c87)))))) (q (q (q (q (q (w 0x12da242c9770909 0x7bc0dd8769047a 0x18ac30882de8c8f 0x260a308c4a514ca) (w 0xfdc2c9402d805a 0x1c40e4459387a6 0xb8c0db81e5132e 0x194e299894a8c9f)) (q (w 0x9cc4848bc50a71 0x144232bc1e103ca 0x272a32cc16702d6 0x90c243466d8a4e) (w 0x120425c87ca890f 0x1a4623d86fc8d03 0x1f6423986810f8d 0xebe2b183ae8d03))) (q (q (w 0x9fc06380cf0001 0x6a41cf85008003 0x1abe23988488d27 0x15e41f18b1913fd) (w 0x17c423146b59172 0xe3a231c7b70616 0x2d720b5c16b02ca 0xc8c30a438f8c3e)) (q (w 0x1b2619282de8c3f 0xe0627e838109f5 0x1672231c29508c5 0x153c2bc860f09ba) (w 0x13ee366836289bb 0x144428582390b21 0xa244f78b7089fb 0x1b7604080a48d9b)))) (q (q (q (w 0x1bb61ac877506b9 0xf8418284831091 0xc1634083d507b6 0xa5436780150d21) (w 0xf541ed86af15ca 0x2d0a37dc68107c2 0x1bec58b854b03e6 0xf84357847b0b66)) (q (w 0xa242f183db07aa 0xdbc340836d0bfa 0x2cec44747018bd6 0x2bc2385c54d0a9e) (w 0x1c0427e854b0a32 0x16542fe82890bc6 0x17ac1b6836b06de 0x1abc23d85b30df6))) (q (q (w 0x1a041ed83d507c2 0x10fc2558c1286db 0x17e458485190dd6 0x1bec1b6836b06de) (w 0xda42d987030e16 0x1abc572847b0dfa 0x1a041f083d507b6 0x25140724701860a)) (q (w 0x1c042dc84e30e7a 0x2c2428c86eb06ee 0xda41b785f90e16 0x2b9421f86fb06d6) (w 0x1abc2d98703060a 0x1a041ed83d507c2 0x1bae1b6847b0dfa 0x1bf42d984ab0e05))))) (q (q (q (q (w 0xf6c1ea86af08f6 0x8a380c68107c2 0x38c06f82150dee 0x1f5426184c1087e) (w 0x1cb41cd81a30e02 0x1bf41b687210dd6 0x1b3c37d86ad08f6 0xf6c3578ae506be)) (q (w 0xc1434083e107aa 0x8c55987328047 0x1abc572800d0e06 0x1a041f083d507b6) (w 0x15e447940238d22 0x8e0118848860b 0xd7e2dd85b90a5d 0x354383436d8c4e))) (q (q (w 0x3d438343d581a2 0x35c59643e181d6 0x1ac03887068a5f 0x19f4371829e8d23) (w 0xb860a682e08cfb 0x23ac45288e908a5 0x14961d685248d5b 0x7bc102820f17ad)) (q (w 0x1b3e32d866c840b 0x159427646e38bfa 0xe3e129838e8acb 0xaee0d1839b0575) (w 0x1bae620828f03f1 0x19120d6c3e90359 0x78a1f4c5e709b6 0x2bec333464584e6)))) (q (q (q (w 0x137453e87808ccf 0xc5c2b4862889bb 0x90c1ae835b05ca 0x1376307854f09ba) (w 0x16ba2b4cb511251 0x304a37bc7790e3a 0x1de438e84e30b7e 0x19441a44e39312)) (q (w 0x1d6c2dc8b048df7 0x1c062a7859b1182 0x271a381c23d03f1 0x1b8457e470b8b86) (w 0x68c52785688dc3 0x15a6494874b0d96 0x16ec33a837308a5 0x23ac45c88b30c2a))) (q (q (w 0x93c12487250e46 0x12f425a89f5099a 0x127c127c4290af2 0x191c52584b68c2b) (w 0x1a6457e471988ce 0x1b2c3a2876e8d33 0x16d410987028e3f 0xb22dac2d30b6e)) (q (w 0x62c27784f30802 0x1e3438f8786805b 0x1b841c045b78c96 0xdb2370c94f0703) (w 0x289c40346f78dee 0x1c7e2df895a8e07 0x2d22390c3d309f9 0x1c0c64a472d8bce))))))) (q (q (q (q (q (q (w 0x1db42184703900e 0x17fc292426184c2 0x40430184688863 0x1cce4c680668a4b) (w 0x1da2130c65504c1 0xdcc509474f9656 0x10c628b84308ea3 0xefc1e2804106c5)) (q (w 0x1d7610a84528eaf 0x180c14880fd058d 0x1da6488859a8ec3 0x1b0406689751359) (w 0x1dae39288eb0e5e 0xe423b7c23d0b21 0x1a32019c0330806 0x18ac261840b07e2))) (q (q (w 0x1dfc260864b0c52 0x183c35b86c11172 0x3d407586fc8ee3 0xb4c10381a68dfb) (w 0x148c0148990834f 0x1032014c187036e 0x1ac0cc440d80ea 0x27242e589e10006)) (q (w 0x120c23985f91662 0x1d342ad41998a46 0xeac61f41ed83da 0x8f416543ab8c02) (w 0x156e30081bb14a2 0x2a6a2e5c2d3157d 0x17d405b85cb0176 0x2afc0598a9a816f)))) (q (q (q (w 0x2dc2f182d905ba 0x17d414484db0c02 0x84c06882ac816f 0x6ec0fc818f09de) (w 0x442fa828909b6 0x2cc16342d9816e 0x172e30082d90512 0x63c27782130559)) (q (w 0x1864009474d8bea 0xf244c043838706 0x178c1c1854b07ae 0x156c07e80bb0766) (w 0x172c3a681f90dfe 0xb643da850d082a 0x18040058011016e 0x462fa828909b6))) (q (q (w 0xab40fc844f1539 0xecc12d856707ba 0xc0c981a509de 0xc1c0fc40b78bea) (w 0xe2c3a682ad0ae6 0x2dc27984ef04b6 0x6fc1b58193034a 0x14342858a5102ce)) (q (w 0x17d414484db0c02 0xeac1b440b78022 0x1d34279803704b6 0x17d414484db031e) (w 0x29243da40bb8022 0xa2426d8601037e 0x168c55d884881fb 0x13f416cc4ed02cf))))) (q (q (q (q (w 0x3f41b583db06d2 0x442fa84db0c02 0x2de3408093016e 0x3a07ec5f5165d) (w 0x178c22382290aca 0xecc02a82cb05ba 0x7e42fa82890a12 0x1a0426d81d301fa)) (q (w 0x8a62c48601016e 0xb2e279899506d1 0x6fc165819302cd 0x17d400882290a22) (w 0x180405b868109b6 0x6fc1658ad109da 0x17d426d82290a22 0x180405b86810022))) (q (q (w 0xdac0c982ca82cf 0x136c286850b037e 0x2dc34080110bea 0x8c38242298c02) (w 0x17d4165819305bb 0x1542ad8a4a8597 0x136c16581bf0f6a 0x2dc34080110512)) (q (w 0xe1416c42cb8452 0xb2c0b383ab034a 0x17d426d80b70452 0x59e23680b78022) (w 0x69630083b1187d 0x2418385890ae5 0x2b441c582ad09de 0x17d426d8369006e)))) (q (q (q (w 0x13cc0c986ae806f 0x2ec0fc861d006e 0x144428586590376 0x442fa82890c02) (w 0x136c05b81a502ce 0x1bfc3198572806f 0x112c0fc85e30376 0xe2c15680090c3a)) (q (w 0x64c27984ef04b6 0xa2430080bb06d6 0x6940b380110bea 0xdc1d683a909b6) (w 0x5ac5ba4011816e 0xea4008800702ca 0x136c05b8167006e 0x25fc46940078bea))) (q (q (w 0x1a0428282890126 0x57a008c601000e 0xc0c4f780379526 0xa243008abf140e) (w 0x2de00886810bea 0x2ee2a583dd0b21 0x57e3f38c3310ed 0x17d403f89ef13cd)) (q (w 0x5ae07a8a8082cf 0x24c16e41a58512 0x6960038517034a 0xa2422e8a9302cd) (w 0x18040df85150d02 0x59a114c01109b6 0x1a043008a9b152a 0x27bc18480368597)))))) (q (q (q (q (q (w 0x2cc16e85490606 0x180405b82290596 0x145c34085f50512 0xf2a003c011000e) (w 0x1c2fa860101d6 0x3440d24007834a 0xcc27a4007800e 0x1f9400687e68023)) (q (w 0x1ff4353887a806f 0x17bc43440b790b6 0x101c2018b3a834b 0xb2e2fb84648453) (w 0xeba16cc15106a9 0xc1e2b18c590b32 0x17d40c4825b0f79 0x12221b4c51f09b6))) (q (q (w 0xa34011436b81de 0xa942fa81930552 0xd040ff86288707 0x285c1a0438585f2) (w 0x16321c5c31f05f6 0x17940d543a98bca 0xeb607c83e08357 0xaba1d7c32d1281)) (q (w 0xc241e342af88c6 0xf1e0a88c8a8763 0x10321e4c1010c75 0xcb40b343e18a66) (w 0x100e4e289bc82cf 0x36a14bc655052d 0x14fc2b040db8bda 0x10360d385b4880f)))) (q (q (q (w 0xd820f6c53f03d9 0x30f464343618a82 0x113e32f8552888f 0x1ab222ec4010b25) (w 0x18042a1446386ee 0x65bb800088cb 0x2ac0518231012d 0xa4411182dc812f)) (q (w 0x2f141ec86448447 0x8c626d80fd0312 0x16c4286822d0381 0x112431b855c845b) (w 0x12262c285410ce2 0x17d463b81890c5d 0x8c41b444ed89b6 0xda632d89c88463))) (q (q (w 0x3442f45058a66 0x108424d450990de 0x144603f82c28937 0xa9229fc4c511bd) (w 0xac116454181aa 0x17fc28581930312 0x145c62c823b09b6 0x31a40fc402b8bea)) (q (w 0x1402116c5df051e 0xf02110c221044e 0x2af20d6c3c3035a 0x30d2113c43f11c2) (w 0x16da1e1c50d0aee 0x852280c1a30af2 0x13f22a1c4c10986 0x38447b45498766))))) (q (q (q (q (w 0x2f1448481e281c3 0x196c35145538312 0x157614888b68ab7 0xb560db82d508c9) (w 0xd6a232c4811141 0x15409d456184e6 0x105401a823d0766 0xc39c40359496)) (q (w 0x136c27e8b0907a6 0x12b62568c4a8acb 0x29722c6c3b31611 0x54401a45938cb6) (w 0x119623285368b33 0x22da29bc25112e1 0x4341e545a3865e 0x34446945b18212))) (q (q (w 0xdaa2dac28901aa 0x11cc450436b829e 0x178e239887a8b97 0x110c10a45ef88ca) (w 0x17de22d84550882 0x202300c28912ad 0x172c43d408187fa 0x13dc18c45cb88ca)) (q (w 0x20d4397805f0db6 0x5dc0ed4619899a 0xca20bbc5bf06ea 0xddc37d4329836e) (w 0x53443789370856 0x98e137826286eb 0x26ca137c4ab0715 0x1564224438b8c1e)))) (q (q (q (w 0x52c17d853c8c3b 0x170c4738a048a7b 0x2c22317c2bb0b82 0x1d72026c04d14de) (w 0x1c9424d463391d6 0xe644fc46379586 0x173c1164399883a 0x10762c082de845b)) (q (w 0x122231dc5ed1651 0x160c30783850982 0x19d43588a62870b 0xed620b83b48913) (w 0x10ea322ca7313dd 0x2a405083fd0122 0x2dc2048c08700d2 0x1c1a32cc28d01a2))) (q (q (w 0xd341a586590122 0x90432d893502a2 0x21c09d46a38f8e 0x56425f87a91176) (w 0x2dc2353c00310da 0x10ea356c1550516 0x28416b83fd07ba 0x22ec08480e9014e)) (q (w 0xd4404581390276 0x12fc3d486ad13de 0x5643e38a090cb6 0x29e35383d510da) (w 0x97c34380810151 0x1a8c4e8408183de 0x3a6240886d01aa 0x282432e8483014d))))))))) (q (q (q (q (q (q (q (q (w 0x29e3e3815901d2 0x3a6185865106b1 0x196c1ac854506b5 0x9840fb8b008273) (w 0xc2c623840903ef 0x7da12fc15b0be2 0x7de139830b0be2 0x97c43680d906b9)) (q (w 0x1f1c32a830b03ee 0x216c23d887884bf 0xcf44e8894885af 0xd463e3890b0456) (w 0x8f41cb810f06b5 0x14c3e183fb0472 0x9cc24084830a66 0xc0c4f7830910f2))) (q (q (w 0x8e612f87c706a2 0x8e611c865b10f1 0xd4604983ad1145 0x1c0a0edc1db138d) (w 0x2f14381439793de 0xff6185870287f7 0xcac4f7818f0549 0x145c07e44098662)) (q (w 0x17541e540fd89b6 0x298c56f45458b9a 0x1736325840f0cea 0x92633a824915bd) (w 0x45e0db8117174d 0xbfc4d685bb0e4d 0x1274266872511d6 0x17c64e189368bab)))) (q (q (q (w 0x1a1e56980d105b9 0xd72351c46510f5 0x11520fbc30b03ee 0x8d40e246a7893a) (w 0x12c02482c0846b 0x2d413683548d5b 0x1502136c32f01e2 0x196c2c8418d831a)) (q (w 0x13bc1c485728d5f 0x146426d85e707d2 0x1c1625c88128df7 0x233237dc1950df5) (w 0x64c5fa474d860e 0x26042b9839109de 0x7bc0de83b307a6 0x136c0e0850d0a16))) (q (q (w 0x7062398704837b 0xf3c27647058f76 0xf3e28c84db18ee 0x1d32276c4731025) (w 0xf961f2811b0bce 0xaf618e8b7f0579 0x169c34e822d05a9 0x136c28c81d312d2)) (q (w 0x6fc1518b3e83a7 0x17bc33789a0845b 0x198c39642a38e06 0x3ee0b480fa8bdf) (w 0x179c2fc80bb0d71 0x1bec0f881ef09b6 0x15cc5fa40bb800e 0x104e209843a82d3))))) (q (q (q (q (w 0x3ea151c0070545 0x136c0db8baf0e32 0x6440ae443b8a32 0x2d432389270b22) (w 0x3425f87a901e2 0x120c23986430876 0x146426d8005000e 0x2d623d87050546)) (q (w 0xa8c05a878f07c9 0x165a05ac705000e 0x36e003878f01b6 0x2cfc2f980bb07b5) (w 0x136c3578a4b07a6 0x1cb432886810a32 0x28e411683b28177 0x2ec0dd858f047a))) (q (q (w 0x152205dc46b08ee 0x83c0ca83d30006 0x17e459d83e91302 0x57628c84db0bce) (w 0x232c0c8c66f10b9 0x19740038703067a 0x152c35c41958e5a 0x5a416e83dd03e2)) (q (w 0xe241c681bf0766 0x2ec0ae850d0a16 0x179c2fc819508ee 0x1b8c003851909b6) (w 0x64205dc72d0ca2 0xcf446580bb08d6 0x1cb432e80070e06 0x5762de8b148177)))) (q (q (q (w 0x17ba0b4c4811111 0x1c1405a80bb0902 0x656006886c8177 0x1204107c47b0c86) (w 0x2ee05a84730176 0x233408d83cd01b5 0x1c28c84db0ac6 0x11ec240819081b7)) (q (w 0x36c0b480070e06 0x2d605a87050176 0x10ec08b83ab0445 0x1c1405a89af03a6) (w 0x2d62f384db0a32 0x177c3dc846701f5 0x6dc2fc82c30582 0xc451540bb8a46))) (q (q (w 0xca40f381c904f6 0x3c4083810901ea 0x177c5c9864f05c6 0x292c58584190f72) (w 0x6dc340823d0ede 0x36e24180bb0a46 0x79c01880a304f5 0x41c08488d30652)) (q (w 0x1a0432782e301e2 0x104405d85f9036e 0x148c23383b3082e 0x12dc45880550906) (w 0x148c0db80db127e 0xc427683ff0063 0x12ac2c340318902 0x10fc241880f00ab)))))) (q (q (q (q (q (w 0x2d440b800d08ca 0x2042051c4ed1036 0x8a051c0a308f6 0x35406883ad1502) (w 0x57414d40bb8512 0xaa40b68a3c81b7 0x45e14485eb1322 0x3fc51b8a3f15e9)) (q (w 0x3fe1448aab1502 0x183208dc32d0e75 0x11cc43b415d8902 0x27ba0aec15d0323) (w 0x72614487670236 0xeea0e9c4b9109d 0x88e14082e70636 0x38628385bf01c1))) (q (q (w 0x8b60ba8377019a 0x8b411ec47b0c85 0xcbc53f41d383a6 0x74e23981d284f7) (w 0x2d40e984b910dd 0x28820e9c48308e6 0xc40e982a388e6 0x72405d8ad283a7)) (q (w 0x2742171c2890bd6 0xca61e582e781e2 0x17ac2fc82e30176 0x74c38186810972) (w 0x28c01880b508e6 0x35408b41d382ba 0x5ac23d86870c86 0x198c55d852110a2)))) (q (q (q (w 0xa242f5887d067a 0x5ac34341178c42 0x10fc4f642e38512 0x8c06986430956) (w 0x8e060887d0a9e 0x8c0df827b114d 0x46c36681c90c1e 0x45c41286810512)) (q (w 0x12ec42e402390da 0x21b40118889001a 0x3e405d83ca8047 0x8c23082e30392) (w 0x8e34085f90bd6 0x234443e84590fd1 0x21b2011c0230e06 0x222400680bb88e6))) (q (q (w 0x11ec42e40238046 0x28c0ae802301a7 0x74c24080b50062 0x3433784648047) (w 0x11cc436885d0063 0x3c445340a388f6 0x14342d382d4822f 0x2cc469415d836e)) (q (w 0x169c0d3893f157e 0x6fe63f84af0512 0x1241b780b313d5 0x31fc0ae81bf03ce) (w 0x1f2c0db84af0052 0x17e42f5845f0512 0xa628e8abb0cb6 0x2b4c05980ff0e61))))) (q (q (q (q (w 0x17ac22f8289016a 0xa428e8abb0cb6 0x8c40a80a30e06 0x18fc453886c8053) (w 0x2aec32d89eb08e6 0x17ac144845f0a3a 0x28c381802901aa 0x30e2014c023102a)) (q (w 0x17e41e58a8101aa 0x196c01482890bd6 0x205405187031576 0xa624080230a3a) (w 0x1263bc871d1339 0x5da051c1c10051 0x282c53083c500be 0x244c22d405f86ee))) (q (q (w 0x2d40db81988167 0x12e449b40ff8146 0x21bc385829882bb 0x1b0447a84b90fce) (w 0x12744b3877f0ef2 0x574514817785ea 0x168c5598574837f 0x1c0c05a8643037e)) (q (w 0x173c07f80a31576 0x1a8c011851d0052 0x3fe23985e50bd2 0x3861bb817501c1) (w 0x3fe01180ff1665 0x1112024c0490c55 0x196c01481bf8972 0x15d20e0c02301fe)))) (q (q (q (w 0x1c0a0e4c2c701e2 0xa2407d81d382ee 0x70405180b50bbe 0x2adc04b40fb8052) (w 0xf2c4c8810701e2 0x16c41ba879507aa 0x16242d281770e06 0x127407f865b016a)) (q (w 0x11cc0db87e70052 0x25e01185f90146 0x122083c3d50651 0x1354083870305ea) (w 0x14742fc8097000a 0x8c07f865b093a 0x1f9c1bb816b0052 0x1623980a3036e))) (q (q (w 0x6dc00285eb03a5 0x70405a85f90392 0x3ec01480a30c1e 0x11cc437884f08e6) (w 0x19342f1898b016a 0xa425c802301fe 0x14741b440058906 0x18c30c40238bf2)) (q (w 0x127c09188350886 0xa62148b770296 0x148c26d802d079d 0x30c25840498c0e) (w 0x8626989b70042 0x1dcc0cd88b90785 0x25e307896712d6 0x120c01a87210e71))))))) (q (q (q (q (q (q (w 0x179c26d8b47005a 0x26a2051c5230bf2 0x27541bb854f0e3e 0x1ea40a880a310de) (w 0x1a8c24e8937097e 0x12e42ca84510356 0x33405940a3847a 0x1b3c381886f06ee)) (q (w 0x17c425c887706d2 0x1a8c2fc849d0146 0x28e291823d0356 0x7f2059c48110d9) (w 0x82c25581e900b6 0x1034169841b03f2 0x15841ae89e30366 0x196c13986cf0332))) (q (q (w 0x17e4240853f110a 0x8f42f885230d02 0x278c35288d4816b 0x1f8a061c0b5047a) (w 0xf4c3d584fd006a 0x120c39c84c50a7e 0x30c2f384db005a 0x17e405a85950902)) (q (w 0x8f422881ab0d46 0x28e29180a30166 0x2094440801b0479 0x6e24080a310da) (w 0x9fc05b40b38972 0x188422880050e06 0x12429e886e816b 0x24dc310845110ee)))) (q (q (q (w 0x12629185f91392 0xf540c388bb16d9 0xf8413a81b903d2 0x30e3d4852300ea) (w 0x30425e821b03b9 0x12d417282f905d6 0x10ac39386371286 0xddc0618795029a)) (q (w 0x8c4437860f097e 0x24dc05a85eb0092 0x127405988731046 0x11442918b770c42) (w 0x120c00d80a3047a 0x9c28986908093 0x10447581da804f 0x1c942a8857f00c2))) (q (q (w 0x27ec4fb89f5106a 0x5341bb84290f82 0x21bc439849f04ae 0x1cca030c00d004e) (w 0x250c22180190082 0x52c09189fb106a 0x21bc1bb8061093e 0x21dc21481c7004e)) (q (w 0x258c5c44027801a 0x10c0004061819a 0x1c0c13f80608003 0x208c49b831f004e) (w 0x1794006845f09b2 0x145bb80490d46 0x6c051823d0a46 0xae400082b68037))))) (q (q (q (q (w 0x11cc00d400184fe 0xda438887028037 0x10fc3f485f90a3a 0x9c02a8884804f) (w 0x11cc436843f0036 0xd43d5402791aa 0x6f42b2853f098a 0x179c26d85190d9e)) (q (w 0x17e4241802710fa 0x188400d80050562 0x1204239886d08a2 0x9c24080d2804f) (w 0x10e0ca885c804f 0x5a423d848108e6 0x24743164027804e 0x2b7a024c8ab13e6))) (q (q (w 0x18a424a88dd03d6 0x1244eb84c3186a 0x1b4436988b91156 0x1426f8b7709f2) (w 0xc7c10e40558c1e 0x2092030c027000a 0x6f2051c02705f6 0x11ec239864b0aee)) (q (w 0x179c28c88b90906 0x1014610887d0da2 0x17e42ca82530146 0x6c3f480610562) (w 0x20943078621000a 0xd8432540a3804e 0x12414287850986 0x92c12284ab012e)))) (q (q (q (w 0x21f426d80550682 0x220403085f909f2 0x1474307801b0fd2 0x9c41280a3110a) (w 0x2174239886d000a 0x217421f80ad08f6 0x11cc46a847b10da 0x9c41282fb0c1e)) (q (w 0x2ec00680d2804f 0x9ba013c02702d2 0x153c271404984a6 0x12ac02ac60f06ee) (w 0x9e240802680c3 0x118c3794097837e 0x20e438140a3884a 0x2ce25c8026815b))) (q (q (w 0x274205ac9a1004d 0x1bcc1be87951446 0x127c1bb87c71856 0x21dc11687030616) (w 0xdc396893710de 0x1a8c328800d08be 0x9c00d80b508a2 0x1dea05dc09708e6)) (q (w 0x1c041b6840f00be 0x12742a7837713aa 0x16643d4405f8852 0x14645a38565097e) (w 0x21dc02f886f09b6 0xac42fc85eb0046 0x1f9c2418621000a 0x11cc42d88730036)))))) (q (q (q (q (q (w 0x2da011c02708f6 0x9fc23d84730c42 0x2cc00280230e06 0x8e2f880970176) (w 0x14011853b004d 0x25e5b8870280bf 0x37451c82330f59 0x16f415b82b90336)) (q (w 0x4fc36588b90c96 0x2d741c787630eb2 0x105418f833d0562 0x8c0138253097e) (w 0x9c0ae8577000a 0x6c15180268167 0x83449340b38166 0x90c3cd80a50dba))) (q (q (w 0x2cc25c81908177 0x1422059c0270b12 0x30e449847308f6 0x9c02f80b3168e) (w 0x30e02f80c28167 0x2fdc1c780a50289 0x13f443b81f3047e 0x117c2c8876f1742)) (q (w 0x8a459d884f07ee 0x16cc01b856d001a 0x17e42c6804d0d46 0xc7c02f801b0562) (w 0x136c0598023000a 0x30c5a385770a32 0x11cc05a8451004e 0x12143ca40a58906)))) (q (q (q (w 0x12e436a884f10ee 0xd40a240b3868e 0x1b7405d80b3027e 0x2e84209839500a2) (w 0x2cec3eb856309fa 0x1a8c01b83910622 0x1634026800308f6 0x131c15885f90906)) (q (w 0x1418f805f0036 0x2941eb83dd0046 0x30c5a3851909b6 0x280201ac473004e) (w 0x38442d404d8296 0x21cc0144051909e 0x21da014c377006e 0x213c4c5802908be))) (q (q (w 0x11cc23d86a3006a 0x8c002801b00be 0x120c01384b9004e 0x6e17d8822800b) (w 0x208a011c49d00a9 0x192a013c87b0a76 0x1df43c586270d92 0x251430f860f16ee)) (q (w 0x17da014c7091172 0xb439c403591d6 0x1dcc21386e0805b 0x15e42a789891182) (w 0xe0201bc60f09ae 0xdc25084c90ed2 0x15e42a784d7097a 0x3450a8464806f))))) (q (q (q (q (w 0x2961048be280bf 0x174c5fa820509dd 0x142f3866d0a4e 0x120415187e88167) (w 0xd6c21a8358816b 0x30e14687028177 0x3ee2c08a670b3d 0x3fe389877f139d)) (q (w 0x12ac07f8695025d 0x48e0c08702820f 0x1c0a0a2c2950525 0xaac381415d854e) (w 0x5de451870282d3 0x1c0a0c0c2a90e05 0xc2438141918606 0x35e06b8702832b))) (q (q (w 0x1c0a0ccc2ad0e05 0x34438141ab854a 0x35606a870281a3 0x1c0a0dec5eb0e05) (w 0x61c38141bf8bea 0x7061448702830f 0x1c0a0e4c2950629 0x62438141d38516)) (q (w 0x63e0c787028313 0x1c0a0c9c1930e05 0x243c38141db918e 0x7ae4ed870283bb) (w 0x1c0a0f9c9910e05 0x2a0c38142059576 0x86e5358702841b 0x1c0a10ec7550e05)))) (q (q (q (w 0x27ac3814229940e 0x8c64c28702845b 0x1c0a119c3cb0e05 0x29d4381423d9412) (w 0x95e41f8702847f 0x1c0a13dcad90e05 0x904381428593d2 0xa2642087028483)) (q (w 0x1c0a145c6850e05 0xabc38140bf817e 0xa4e1b38702851b 0x1c0a14cc6770e05) (w 0x2e5c38142a3973a 0xa9e2898702854b 0x1c0a154c9070e05 0x2a54381405380a6))) (q (q (w 0x24e04987028557 0x1c0a156c4470e05 0x31ec38142af886e 0xae658e87028563) (w 0x1c0a16ac7650e05 0x20c38142bf857e 0xb8e29787028107 0x1c0a175c3b10e05)) (q (w 0x195c38140c98192 0xc0e227870285f3 0x1c0a0b3c1670e05 0x141438142cb8596) (w 0x2de14a80b68613 0x1c0a185c3830e05 0xac3814007800e 0xc4630087028057)))))))) (q (q (q (q (q (q (w 0x1c0a18ac5530e05 0x1f4438143298a82 0xd062d88702865b 0x1c0a1b3c5b50e05) (w 0x7dc381435186a2 0x4e609c870283ef 0x1c0a12fc25f0e05 0x29c381436987aa)) (q (w 0x8e611c8702814f 0x1c0a1b7c6450e05 0x1024381437d8a8a 0x3a607487028703) (w 0x1c0a0c6c18d0e05 0x3f438143838cb2 0xe26615870281fb 0x2182059c2950165))) (q (q (w 0x199a14ac869000a 0x21e21c6c5790c3e 0xc5c0bb438f8902 0x94c495834705e6) (w 0x24bc45580da868f 0xadc2e08a0481b7 0x3423242b7929e 0x171c2eb81688757)) (q (w 0xece06081688763 0xeee23784bf110d 0x21e21e1c46f110d 0x14c21ddc4c50776) (w 0x78a1e5c92f11d6 0x821e6c1e918d6 0x864ac8b070352 0xf7a1e7c66f1315)))) (q (q (q (w 0xf3c43c43d384a6 0x2ec31c8a5c879f 0x1d1c61243d58caa 0x15e41edc6c70b6e) (w 0x16da1eec31f1356 0xd121f0c1a3063e 0x9c4364345942e 0x1bda013c621071e)) (q (w 0x262c1f2c54f093a 0x1443889cd10de 0xfde2a786f687d3 0x33414d893116a9) (w 0x21b424f82f304fe 0x24d41d2886f071e 0xffe43c893708a2 0x15345aa893b0b5d))) (q (q (w 0x1744154863d0182 0x106c25489d08553 0x10163e084cd0f2a 0x116c0b680c10761) (w 0x101439288eb08c6 0x127c0a582a90462 0xe94437837707fe 0xdfc3268937126a)) (q (w 0x21b400288710f8e 0x11441d48879071e 0x93e18f824e8553 0x21c441b88730296) (w 0x21dc43c8937000a 0x127c1c7886d0552 0x21ec411838f10da 0x9e43c898b004e))))) (q (q (q (q (w 0x122c2df8b251595 0x253c3af812d135a 0xddc1b9869511d6 0x1cbc39287230e52) (w 0x10a426685d51286 0x127c0028871106e 0x4b606682f30296 0x21ec0f4816d0cf9)) (q (w 0x21dc1bf853304ea 0x127c17980cd025a 0x208c1c7886d00ea 0x24dc01388130bfa) (w 0x21ea154c8791316 0x4b443b837f0baa 0xaa43ca814d0856 0x208c1c7886d1316))) (q (q (w 0x21e401388130bfa 0xeb4490412d926e 0x5360e080d506d2 0x53419683ad0465) (w 0x204c2fe812d037a 0x21b2013c879004e 0x764096c38f13a2 0xa44348414d804e)) (q (w 0xd4c1a58111058a 0xebc3b6887b07d2 0x213c1c7886d0f8e 0x9c2ad88770906) (w 0x21b4173814d10f2 0x298463a414d871e 0x173c2d1812c83b3 0x534154c879004e)))) (q (q (q (w 0x194408587da829b 0x21bc1328c7285cf 0x182401183af0dd6 0xfa44c5810d020a) (w 0x1f1c0a682e710f6 0x120c427855b10ee 0x21e41c7886d0552 0xf9401b4023804e)) (q (w 0x21dc0b68652829b 0x1c3c5308a5709ce 0x21c426b837716aa 0x1a4a154c49d000a) (w 0x1ac42fb83e3146a 0x155425a84bd0052 0x10a42bc8b1b0aae 0xaa443786cf10ee))) (q (q (w 0x262c49b810d093a 0x21c441b88730182 0x21e41c7886d000a 0xb9e0118813004e) (w 0xb942fb80010515 0x22ac3a2862b0d26 0x1e343c287870d96 0x12f401486b107c6)) (q (w 0x12fc2ab8555096a 0x127430785791636 0x21dc4c589370852 0x21b441b88730d9e) (w 0x8c4098027071e 0xb9c43c800510e2 0xb9e22683cc8517 0x2984173816d0f99)))))) (q (q (q (q (q (w 0x116c154870f021e 0x9cc32d8533019a 0xddc1f288770472 0x21b44c58937093a) (w 0x21bc26b8027071e 0x43e43c800510e2 0x2742011c0230516 0x8c43d86510266)) (q (w 0x21e41c7886d0f8e 0x4cc0964023804e 0x21e43e380270ca2 0x4ce1958574825b) (w 0x1584173810f030a 0x1f1c139865b0a66 0x9c1c7886d000a 0x21ec43c80230bfa))) (q (q (w 0x2ec43c2410f825a 0x8ac1b883e305ca 0x12d425e867b0d62 0x12fc2a685570f52) (w 0xb424e83e71182 0x10a4296847b1316 0x120c26e884f10de 0x9c41b87c710e6)) (q (w 0x17f440985d30b8e 0x21b4096887b0c1e 0x43c43b8579071e 0x21e4011800510e2) (w 0x36443c80230c0a 0x8e1c7886d004e 0x7443785630165 0x14438825f17da)))) (q (q (q (w 0x21e432880230fce 0x9e3a083a4803b 0xb61c784bf10d9 0xe7c04f8127069d) (w 0x1a2c47588ab0c22 0x1c942be857b12f6 0x27d44fb80650e5e 0x9542178937099a)) (q (w 0x5dc18b83448167 0x1e54128813f079e 0x6c01187e7029e 0x21b425281511046) (w 0x3c443c85fd071e 0x286206cc02d0f52 0x204c252801b027e 0x1ea40a8882301b2))) (q (q (w 0x3661c7886d005a 0x21e44c5849f06e9 0x208c1c7886d021f 0x1ea40a7879502a2) (w 0x4b601187e7005a 0x8e636b875f18c1 0x54441182f305c2 0x8c3f3800510e2)) (q (w 0x1ea40a787950856 0x21dc1c7886d005a 0x21ec1db812d004e 0x21c2145c87901b2) (w 0x21dc3f380050472 0x68c0f588128473 0x1f9c0ea815f02da 0xfcc112840682bf))))) (q (q (q (q (w 0x1d8c04f809d0b42 0x57c35486ab0d12 0xd2424782cd05ca 0x14438823916de) (w 0x27e43b87e704a2 0x57e42d83170c29 0x137c013828b013d 0xedc032842b025a)) (q (w 0x1f9c1c7886d10f2 0x544411813f0046 0xb43d4814f0f2a 0x24dc06c887b0752) (w 0xbc43558c08813f 0x33c06384e50e7e 0x144111837715b6 0x11ec43788ad1316))) (q (q (w 0x21c441b88731672 0x17f401187e7000a 0x14649b83b710f2 0x3c43b186db068d) (w 0x10a42bc87a9170a 0x24dc0288877005a 0xe3c436800510e2 0x21e42fe80230fce)) (q (w 0x124c24d868c80a3 0x251439582bd158a 0x1cd439e86db129e 0x135c1bb8adb0e7e) (w 0x11e4437884f1316 0x14412988771672 0xe3c436883710e6 0x21c42fe80230fce)))) (q (q (w 0x21b40a58879000a 0x30b44c54051871e 0x26ac362892f11d6 0x21c402888130346) (w 0xe3c4368879000a 0x21ea028c0230fce 0x44a028c051079e 0x2e1c4ac86d30b86)) (q (w 0x68c18f814b093e 0xa2440982e5018f 0x1f9c00288710bfa 0x14443c847b10b6) (w 0xe3c436886f0046 0x1b3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,767548819398283230912360726549),(2,2040039),(3,127008962437172),(4,119860593524869),(6,16979255381),(7,119860593524871),(8,604186074244249553108496318605),(9,119860593524883),(10,761166616981053492),(13,963875881762865213),(14,76473450385145252205281335),(16,1148620421573232170585545595513459014382125086),(17,14362681430),(19,9335174030110769086550),(20,844312889893951911843857023031),(21,4888650045273899197649841059971124),(22,14362001439),(24,5839167541),(25,116561655931021),(26,1032474032692810695355735900166),(27,2535581006945672002919285360492610),(28,3023159),(29,10603995223),(31,115465624150921100168511526),(33,1139533865390080096),(34,124807321936022),(35,633901773748872709502720655520),(36,4612194971918887477289),(38,3579051200253008551956),(40,117653516066869),(41,1008923427472744500),(42,4612194980716792684617),(44,609136323133350497794323972231),(47,186922815889428),(48,563012082606973001),(61,14315015698960621871108),(63,869299743725289634),(64,477902587829124466117000102020),(65,1139536062601035828),(66,15089787958356128948230),(70,7637807818416556523665),(72,594278926082371302175202746503),(73,125906363392052),(75,1121499673254854708),(76,309521885785499995704404811836),(77,1441187619047604245),(79,14362615894),(81,2048763558144870203021163397152785),(82,8560320682279919001733),(83,75263528346750865243815988),(86,881516073602288685068421988404),(87,25691666153878105062809606),(88,72845455265533977341075592),(89,170159960895238071020602561389911901208593),(90,16711483432),(91,9298122900023875641394),(92,15089945617330784911409),(93,77380587593311190034694304),(94,1116972981668618372),(95,118207835955252),(97,12013690932),(99,2089338282383645101427895568883753),(100,626471413245598842654305804340),(104,10000425012),(105,136904230830164),(106,10000310324),(107,14295408692),(108,633901773785923836824726872129),(109,126035128867268016761905172),(112,3726625148993387438100),(114,1531292598487629892),(115,767606847874518221259964399634),(116,9335174003719872446516),(125,14094969864054763028527),(126,1085494519158644788),(127,15938549880221713530900),(131,4612068857383210876940),(135,68916667361393857863688209),(139,1008906931979157591),(141,1040437629077045423),(142,65893320078456071595901070),(144,135252212474006),(145,95119098552372),(146,255041945254959779763485745174),(148,136350784438409),(149,31133566511758590756855830),(153,64684652652877210433888342),(154,136350783955029),(156,75264524470953386689429556),(162,837769598262722613),(166,2535581006945672002919285360599106),(170,58337681405932862709162129),(174,1098981675118133300),(175,2386468327427536206085839648588171408245792800),(176,12581143367518601535526),(177,216060880781411),(179,8449478085502699847732),(180,1098976176620339252),(181,127005875388551),(187,1107989974219931700),(190,10773132750418941878293),(191,10773348923201055662084),(192,1098981675118002228),(195,92919806599220),(196,125905424130100),(198,103365703934004),(199,125905692565556),(200,106115557187636),(201,125905155432500),(202,106115557072948),(203,1026915284316102788),(204,9002857882567748780084),(206,1396146124611772457),(207,2150190453584585897409895756611588),(210,139104865665236),(211,105016045478050),(213,103365100077108),(214,812186592452325402544458235908),(222,16712114228),(223,16443547700),(224,12282388532),(225,1035923583082487942),(226,1035927981531652230),(228,1135011022429847605),(230,13023617511363596025864),(231,1819512527936528430),(233,12550823988),(235,1819512527668027438),(236,1914086473259843620),(237,16442687540),(238,8560158540048412770356),(245,1098981675453677620),(246,37480832969673354212917292),(249,1121496923536261172),(250,1008893737839919200),(251,77380587593311188155629620),(252,102266259734690),(254,30528771538038851413549064),(258,1153058409375260724),(262,9445818439363969941556),(263,1139547609956532320),(264,562996686692442132),(266,262470492295739760873408970758),(269,103363288014900),(270,1153060604707446836),(272,1612345296145604655),(275,31133049971391631775154196),(276,1098976177224319028),(277,9445602263832808669343),(278,76171329511625752029855796),(280,1139514621251829812),(281,74357940782199408342237236),(282,1035932929870848134),(285,9003096605238333579428),(286,77378373754321719448969268),(287,124807187562548),(288,9445602249538486280244),(292,148380726276937133354443399985792811409452),(295,153825244208536712972934841870667945009184),(299,126037453125510951858634804),(301,604184865318429938479321612437),(303,9335137986467926294580),(304,9335137994714264248482),(305,1085469776657268881),(310,72846303896841556046643359),(311,562996687028019248),(316,1080966726785761424),(317,968378385771446324),(322,968380035038961716),(326,9335174003717859082292),(329,81922609545268),(330,14227914836),(331,76473450452703651844030626),(332,7748326147773932134452),(337,1031424931324395572),(338,1031424930988851252),(339,125905423982644),(341,1107986125392363572),(342,9076897063189559279668),(343,869295344672038964),(344,1031427681043161140),(346,124825649622825273462874167),(347,1022632168001088806074351689766),(348,76472859994742263861379124),(349,31133049917338539434254358),(351,74659729681894429093560372),(352,104465886920854),(356,1589797059492626440),(357,9076757451601916190772),(359,15237506057472647290921),(360,124826092160020613624643610),(362,72846082535909921343668276),(363,14362001492),(364,869299194305052831),(366,131951194325124),(367,309519165997544756919495245870),(369,117110606282804),(373,9002880400566489784372),(380,41210733318775584564911227176613904436),(385,72846082535898376337350708),(386,13208377720165358035017),(387,626471413245770012429454573768),(388,9187586566719794389044),(389,8449455543861774262324),(391,2292174754798092536481504081330220),(392,968374536339898420),(394,70126147015721899064049716),(396,122113314174702019078856736),(398,1441187618040913952),(403,9335137996365948010660),(404,103365099954228),(405,869299742987010207),(409,860288145685758111),(411,15237519568272670400574),(415,37783101291044112863666241),(416,9076897068139576107060),(424,9076829513045653504052),(427,9335137974922383736991),(431,4538385486423817625673),(432,33854018585804027250196524),(433,12027736550504854511622),(434,279807395833728110513388732462),(435,9076694401207132921908),(436,963852242866847796),(437,87421107708039),(438,114852565035852490252918857),(439,42705668583689964851082303422520688692),(445,15385048483766427336781),(446,7785390790849267400756),(448,69218124476426572079988788),(449,136901815328820),(450,4237577169921936536993761343460336182688751678),(451,42540427911505465924779328036943560866),(452,126037453125510951858675764),(453,68725986828350),(454,63472928973489367317281048306553045036),(455,15101247574),(456,954875284611965060),(457,61147003104704680988997221355635703874),(459,869298643609600052),(460,31133418937801602228584480),(462,8523265057398753345686),(464,3800421137435886804999),(465,13503521126143398363182),(467,1337609226201628680),(469,8322211925),(470,100615448461398),(473,1098976176619552789),(474,126457260597391),(476,1153027619761283231),(477,2031647),(478,7010550965916021211281),(481,16644759648),(483,869287647486574727),(484,968380035039117471),(485,15384998935372755279892),(488,15053020595190753755202),(489,111225344832630635264221225),(490,9335137974920974434463),(492,1040433780048076967),(493,11474370266435361890342),(494,4169428067157797150758),(495,13577312601639481843760),(496,4501501006573352706089),(497,1720443784716410942),(498,37783101291044113534853193),(501,1878056575655616589),(502,255046176679795873351960272937),(503,13577312605486631723077),(506,126034501605920164077404172),(507,37783101291044113199308873),(508,32039744295566358048260140),(509,1031430430090666036),(510,139101174472756),(513,4612194981814492127285),(517,1819512527936544812),(526,309519166071417308205128630330),(530,12101501001654058950673),(536,1085494519158989007),(537,7342659913237203697799),(540,1585320400316342304),(542,20771479608898944531284343423091736617),(548,33551491928950896100589612),(558,72846340956972236466946222),(561,15385039471619370197028),(579,438268556639299695916739911733),(580,519971729674304447843774417452243689594924),(583,1441187617906696224),(584,18777495598732707710884519303411277865),(587,5030641768989042602227889467621540),(588,309517049787010576661472133124),(593,33618195383758859592642659870033130873566494269457),(598,18777495591301440033581059819526348804),(601,141304224686144),(615,89466414285207456702578724),(629,6004046380725060599332743212769316),(632,1062977070777794724),(635,1823994134176776196),(637,14352026303792258015238),(640,4501514517372033490985),(647,1603340297994674249),(648,74356059173768746019111074),(658,968389381894627487),(660,9187302805307244429471),(667,19647332149671341664116744),(669,68725986828343),(671,106113677394007),(673,32039744336102603723259910),(675,1842008532686258180),(686,1121500773102117011),(687,1153027619224346784),(692,4058747622507218919465),(693,9187302803108221173919),(696,125359358771287),(698,117658348167254),(713,75264524470952287177801887),(721,1121502422369714335),(726,16644841556),(727,13134568225872584286281),(738,99136086609449551411879943),(741,2064508),(742,519971729593174812451925006650796918915116),(760,72),(763,841831266642862133021270769670),(774,131956428636247),(777,15237573608719084118071),(779,123158187925568),(781,15101231188),(782,2535576056092209226105308012036140),(783,210014103363639),(786,2072801),(791,31133049917346786107006998),(792,4868332964281059952614886513688712),(793,69288159443514898147943011749539758086),(794,1387155418501275701),(797,9335178527112722612397),(800,123159530102868),(801,16711843924),(820,3481897),(821,1842030525603495980),(823,8389304373),(824,14352044320389790793794),(825,14499618272979467206722),(826,262470492037476332793191841836),(828,15385147558008749203476),(830,37782326446705681499455508),(831,136351724003358),(832,163),(837,3547409),(838,14942340130748496445506),(839,3186967),(842,3547421),(844,1319612971446009922),(847,13208332681418627137543),(849,16913186940),(851,12544348973407935283220),(853,3547433),(854,104465886683271),(857,1472713363241877508),(858,1022593786930853520905731760198),(861,563003285439946772),(864,3547445),(865,562996688168976449),(869,3547447),(877,3547457),(879,74960780076748575259418709),(883,3318087),(885,74356059173766546995822742),(886,9445602263833949544608),(890,34155954825245761330094088),(892,1481740908830965798),(894,954863736451006548),(895,74357830281905344559308966),(899,963850593599782998),(902,671105069659865153),(906,31133566489239492302766102),(910,3449189),(915,37783433305410893599178784),(917,3514721),(920,1008886589873487968),(923,15385071001765033975876),(924,41875631369449486008200261808541991044),(928,1744982),(931,3481959),(935,571986635831251618216702820497),(936,12544222866021097775177),(939,812187196989031197201966637124),(943,3481969),(944,118209782268051),(949,1589824000480477237),(950,1139516821281816738),(952,6267574085787558647063809985314860),(969,136351724003460),(975,711649014467035166),(978,118207634505758),(992,12986944727637813633041),(998,13134536697925339783204),(1001,1843272),(1020,968389929234120836),(1026,14094753691269427855407),(1048,12101573072442572177416),(1050,29319845686892426971840520),(1060,136349240836228),(1061,65893467769502251583946894),(1106,3416421),(1107,123155906297943),(1108,3383607),(1109,3416445),(1113,1720442135448969278),(1115,1121500773102272671),(1116,3383679),(1117,83021986971678),(1119,3121521),(1128,16710893640),(1130,786504),(1131,4612068869480053661749),(1133,562996687028076576),(1135,106113677393950),(1138,1035927981732978822),(1141,3416405),(1142,29319845686888028522807328),(1146,3449173),(1149,210015110414398),(1152,4612194981816908087334),(1153,2629943),(1156,869296994543542434),(1162,136349441753140),(1163,9445872508951536042172),(1165,1153060608666992819),(1167,16980549684),(1174,1531305795311542354),(1175,3416373),(1178,1646678),(1179,704584),(1185,29319845709414273399390228),(1186,3514709),(1187,1391659019605147668),(1191,3383655),(1192,2941285),(1196,2398346975799809458208),(1198,1441205211435073591),(1199,2398346975800010735636),(1200,208915598680117),(1201,9482747967847440818229),(1203,208915598639164),(1211,3449161),(1212,2892105),(1213,29319845686892427106058248),(1219,3449129),(1221,16710811732),(1223,1387141674270367780),(1225,2793801),(1228,1396149973036736550),(1229,1441205211435089968),(1237,1396151622304178214),(1238,1531277205324841013),(1240,1531274456545656883),(1244,563017029469773877),(1247,3514697),(1256,14362591329),(1262,138551351550127),(1270,37783433354950489835978772),(1272,1711436584052219964),(1273,15385147558010427047996),(1274,34156213124709237045723168),(1278,12101519022650443767878),(1285,3481929),(1287,1878051627853185044),(1292,4612100385331260874784),(1303,562996688168910868),(1307,105565935476894),(1323,13134644792563942072388),(1325,1711436584052072507),(1326,77380144655277888233537695),(1328,3481957),(1330,208915598639163),(1332,9335137974922383736992),(1336,37783433377477284535599152),(1347,13208364209365737611302),(1348,16644292695),(1349,62870636594538024132477063),(1351,1711436586065502273),(1352,562997787881906196),(1356,1612349146651205670),(1359,15975173135897138167840),(1363,13208332683068834390054),(1370,307042983687519092713074475052),(1371,125355601207437),(1374,12618036865013211799574),(1376,118210252169382),(1380,1603340847884836932),(1383,1441220604597854240),(1386,1333088032240345093),(1387,1108005919286411414),(1396,136353669718109),(1397,9335151509363249086651),(1405,1824016129711505474),(1408,1085473625552068770),(1417,881501563282706316697627066372),(1418,14020088513050138124341),(1421,4612194984565821636688),(1445,31133566480230643780583444),(1450,12544240884268099248148),(1454,13577312605487772540976),(1457,1860055372158091314),(1462,761195758267564177),(1467,67),(1469,7121289985950399873183),(1470,11363757335096324431892),(1471,14905446628856040955950),(1473,1135039063399170237),(1475,1441205211435089980),(1478,7932955736241568268438),(1479,126035018141776923609833493),(1485,75564874335441879278280851),(1488,131957436039345),(1490,571993285661066193087746924678),(1492,7261914757906635710466344683380773),(1508,761196308023378055),(1510,8892371081156141301896),(1518,118211661512887),(1519,16644751457),(1520,136349106315297),(1523,16644751518),(1524,1108003718115508390),(1525,16644292705),(1526,11437445230550093045801),(1529,12101528030949210136644),(1533,1396161518579933222),(1537,968361891486400648),(1538,15089914069593136472110),(1546,20771479608898944531297854221973848105),(1547,4612194981816908169281),(1551,210014103412795),(1552,11806425149670295044137),(1553,307042983687550617910466068524),(1555,1585320401323032641),(1572,11363487112520941248532),(1577,13208364209364596613161),(1587,4612194981814827728934),(1594,1603338098971279396),(1606,633893309312749000191349375135),(1619,100616253898804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2675390 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d54089c16d0765 0x7aa096c8eb08c6 0x2ac0588ab70462 0x1c94266841b13a2) (w 0x204c0e08341025a 0x43c3ca8263018e 0x27c3e3814b093e 0x11ec42d81bd067a)) (q (w 0x21bc00288710fce 0xe3c43680230106 0x120c427802701b2 0x2c643c864d00a2) (w 0x2ad4205835f0c95 0x10e425a868d0892 0xba412b87250f0a 0x2c41cc82e505ee))) (q (q (w 0x20dc439814b093e 0x14438838f10da 0x216c013886f06ee 0x21ec241884f08f6) (w 0x9e43c805110ee 0x2c61c784a510d9 0x70440981a312b1 0x8c3f3805104fa)) (q (w 0x6c43c800510e2 0x21b40a58027067a 0x44c3e640c7871e 0x1c744c580d996aa) (w 0x135c4b3877911ea 0x14405881bd10de 0x43e43c800510e2 0x90c12880a10f29)))) (q (q (q (w 0x41c0278079153e 0x4341b4898b01fe 0xc5c11682c70182 0x43c0498351075a) (w 0x27c01187e70bfa 0x2c43108879037a 0x9c19e801b00a2 0x31c1c7886d0296)) (q (w 0x1e450c881280f3 0xe3c436801b0296 0x24dc01380b1067a 0xb2c0af88b68037) (w 0x7040a5802d0f52 0x20dc3e388730bfa 0xe3c436800510e2 0x24dc00d887900a2))) (q (q (w 0x20dc439824e804f 0x6c43c800510e2 0xe3c43680271026 0x21b40a5849f126e) (w 0x6e43c898b071e 0x874117827903f1 0x97c1fe80a706ba 0x1f1c146865101d2)) (q (w 0x6c411809f0046 0x2cc43b402790f2 0x1f9c0028871106e 0x9c43d80b10046) (w 0x1e540a480d710b6 0x21e41c7886d014e 0x15d2016c01b1046 0x21b43e3802d0b26))))) (q (q (q (q (w 0x208c43c809f071e 0x23c425402d8036 0x1ea445d83d70702 0x24d430484bf0e72) (w 0xc2c0c9818f03f2 0x21cc228814d10de 0x1443888370f8e 0x6ac1c1838f10da)) (q (w 0x25c0e985df037a 0x21e432d8877005a 0x9c43d801b1046 0x6ac0e982d70dda) (w 0x208c04f802d012e 0x4ca016c8790036 0x22fc2cf40518f8e 0x10bc30785790c56))) (q (q (w 0x8f443b82430f2a 0x21c4028813906b6 0x27c1c7886d000a 0x9c43d80b110f2) (w 0xb40ca87c705ca 0xe32028c01b1046 0x2c6c2ce8427049a 0xabc409861f05be)) (q (w 0x1d7c25e89d1096a 0x18ac3b9877b1172 0xe3c436883710e6 0x183c058801b1046) (w 0x1f9c2bc802710f6 0x21e400288710046 0x864028865b10ee 0x1f1c01682e5072e)))) (q (q (q (w 0x9e00d882310f2 0xb60d183db17d9 0xb945ae83cb0eb5 0x19441ad83590486) (w 0x21c42bc8451016e 0x208c04f8937000a 0xe3c436849f0036 0xb5c01380cd04fe)) (q (w 0xf7c427405190f2 0x258c1ae84830486 0x24bc3af829b05ca 0xc5c5f686c50d8e) (w 0xe3c436827f00a2 0x33400d8823013e 0x8c3f3802705ae 0x8e43c800510e2))) (q (q (w 0x2742028c32f13a1 0x27c32880470772 0x21b42fe801b1046 0x2da023c879071e) (w 0x11c43d82ff0422 0x204c02880cd08a2 0x208c01382d70046 0x8e1c7886d0036)) (q (w 0x72023c0cd0d75 0x29a405d8813062e 0x21dc32d804710f6 0x1f1c01382d70046) (w 0x208c04f838f10da 0x60200ec8790036 0x55c18140238186 0x11e0a484cc804f)))))) (q (q (q (q (q (w 0x1042a34051885e 0x11a401e87f880f3 0x13e4230839506c6 0xcc055409f8bfe) (w 0xdcc21083be8067 0x29e05a87f28143 0x110c02080cf0d65 0x28422d88310eae)) (q (w 0x28621483730ea2 0x2232058c4750349 0x6aa059c8570a1e 0x53c04840b5830e) (w 0xddc0ec870e816f 0x22e401f40bb96aa 0x29a01fc579129e 0x19429b40c78562))) (q (q (w 0xefc00c8078819f 0xf6418a4079878a 0x146c0ee851b07f6 0x13e424f829481d3) (w 0x13bc2ec863c81ff 0x43e2b185270c9a 0x29a089c14f0119 0xff40c0412d83d2)) (q (w 0x11cc4434133923e 0x145402c8ba0829b 0x6e45e6823f03c2 0x55e0c480a680b3) (w 0x74237814d0039 0x344061816882bf 0x6360ca818c83ab 0x21c048834d0275)))) (q (q (q (w 0x8460a88c0283b3 0x7620fbc65503ed 0x30c09941d982b2 0x64c194421981a2) (w 0x59e0b3827a8447 0x24419d80890101 0x2060ac800300d2 0x2d416e80f71791)) (q (w 0x14e2044c21907fa 0x48c0ee81e10372 0x6e6035868116f6 0x85a048c2710121) (w 0x15bc008c23f0022 0x1a045bd81b90246 0x21520dcc3fd123e 0x215c4298005006e))) (q (q (w 0x154448403790b2 0x2ddc01b847310d2 0x57c23884c700a6 0x11cc44f4037803a) (w 0xe5a01bc01d006e 0x1ecc0a8822b0abe 0x4a407482f9097e 0xa9c0c484730cc2)) (q (w 0x1a042638621006e 0xde00e815f08e2 0x242416e81b917d5 0xff434083fb0446) (w 0x15626380530432 0x35416e809117c1 0x4fc25f80890f66 0x22441c48725099a))))) (q (q (q (q (w 0x227c42c842900aa 0xff4239821910d2 0x131c02980370b96 0xde00e815f08e2) (w 0x131c029847315d1 0xde0af801d006e 0x187202ac5fb0611 0x2a6425a85af14ca)) (q (w 0x253c530877d1132 0x251402b80590336 0x21240f087090e1e 0x304068810d16aa) (w 0x7ec091818d0356 0x127c3ec8b7716f6 0x14c43483bb0f66 0x10ac0234059898e))) (q (q (w 0x2d540608b6d0f3a 0x18ac392877911ea 0xddc02c82e513e6 0x183c1dd87b3093e) (w 0x11e263805310d2 0x624295812903d1 0x3cc0234059854e 0x2faa023c3bb0f66)) (q (w 0x1f642e581db0192 0x23d438e80d88113 0x135c172862b0ef2 0x1ecc175889916f6) (w 0xeec2e385d70bfe 0x2244044860f008e 0x1f6442c849f00b2 0x9cc238805510d2)))) (q (q (q (w 0x131c029801d006e 0xeec3d9403782be 0x1f640fb8151008f 0x1560ec824080a7) (w 0xd8c04e80850ddd 0x15fc2bc85810d16 0x13344fa897b0e5e 0x1e7412a814900ca)) (q (w 0x1f64263849f00aa 0x10a409880f7007a 0x742388859113e 0x2124029804702be) (w 0x88c01b80a70432 0x7423688691122 0x250c1b8849680a7 0x1e74060818f0292))) (q (q (w 0x153412083810656 0x10a41dd8a710f66 0xd741ac88590486 0x12740df87d908e2) (w 0x227c307846d10d2 0x16607c816680ab 0x154042c15117d5 0x1562e584c70cc2)) (q (w 0x1f640428a5d008d 0x8e06880228113 0xcac0c785670021 0xd3423883bb0f66) (w 0x6fc23687d90112 0x5b40d181cc8023 0x5240ae8899099a 0x74c01580650856))))))) (q (q (q (q (q (q (w 0x2c042d385a90f3a 0xd5442c824304ee 0x16440e81bf08e2 0x42c1ac846d0fb2) (w 0x442368869093a 0x2c0416c804680b3 0x4402c818103a6 0x7402985cb00aa)) (q (w 0x1f6401b80a702be 0x1da008c891037e 0x21240688111077a 0x1f641958471072e) (w 0x23c09d4053832a 0x1e94195805300ab 0xe5c0ca83bb0f66 0x1c9a029c7d9010a))) (q (q (w 0x1b43ce81490856 0x1665f584a50422 0x14c49b80d50c1e 0x4417283fd0b96) (w 0x4601b815f003a 0x2162029c0f90555 0x354172847100b2 0x84402340598c1e)) (q (w 0x57c00e80590436 0x8445f5404781aa 0x11c2e583fd0436 0x11e0af801d01aa) (w 0x1661bb842b1285 0x30424f8149126e 0x11b4434815f0356 0x3dc4244077803a)))) (q (q (q (w 0xddc051408581da 0x29c03b816d126e 0x742368869093e 0x1e740af80370022) (w 0x21641bb842480ef 0x18ac3bc897708e2 0xb941fe85cb0c1e 0x127c053879d00ee)) (q (w 0x4400e846d10d2 0xef203bc15f006e 0xe5c1dd87b30656 0x2260ac87d9032a) (w 0x55413b80830cc1 0x20e120832b16f6 0x23e47a871d0159 0x2a406880871091))) (q (q (w 0x106c1e0805b0422 0x1f6444c8757013e 0x5642388859010a 0x29942244091803a) (w 0x156433986e90122 0x172c307864b06da 0x12f4379889b16ee 0x9ac0fd808f0ef2)) (q (w 0x7c40aa8317096a 0x1e143ec84c70106 0x127c042808904ae 0x11c442c837709be) (w 0x11b4434815f00ee 0x7401b8011008e 0x7dc0408848811f 0x9ac0aa808f0432))))) (q (q (q (q (w 0x131c142808303e2 0x56423880890fb2 0x11c04284df00ee 0x740af80370022) (w 0x74239815f17d6 0x221c01bc4b90023 0x17242ed8180808f 0x4401b88a680ef)) (q (w 0x20e54480108103 0x23e04080898902 0x2e6a048c0970105 0x2dec16e89090186) (w 0x48c05a83c70656 0x23c0d5816500ee 0x2244030885880ef 0x6fc23f889f10d2))) (q (q (w 0xb8c0c085cb008e 0x2242030c133012e 0x4444f88690dbe 0x59415c85cb012f) (w 0x1840e986ed0cba 0x27604781510356 0xb740fc80ef00a9 0x594111818f0702)) (q (w 0x6ac03081d30186 0x27202ac08f02a2 0x15623a805508fe 0x12e443f871510a1) (w 0x86c08880dd0ae2 0x1904002816d0446 0x11c0a8848308f6 0x440d58055011e)))) (q (q (q (w 0x1e5c12a86f4813b 0x12e4442887f10a2 0x3bc1b5811100b6 0x14241809d05ba) (w 0x1840618055008e 0x23c0a88077014e 0x164c02340558022 0x18602a81ab02ca)) (q (w 0x44030803b114d 0x5444e8853e8077 0xee00884610076 0x9c37681d30121) (w 0x15401d815b0cbe 0x90201dc1ab02ca 0x15624080830fb2 0x1aac4bb875f0945))) (q (q (w 0x1863bf87790ef6 0x22440df860f0c56 0x19444f842d03fa 0x1f6442c879d004e) (w 0x21a405382e50956 0x172c02a84750112 0x120423f803b07fa 0x6fc03040558022)) (q (w 0x227c04b8967085a 0x21a425588590f3a 0xff42e582e508ea 0x15432f80a70076) (w 0xdba030c47f0902 0x22c268813b0212 0x1a041cb834b02b6 0x1540308a890076)))))) (q (q (q (q (q (w 0x5202ac0110902 0x197423a88691136 0x3232030c0550022 0x6440ca8a890fb2) (w 0x184240803b0022 0x3054468405580aa 0x29c443800510fe 0xcac1ad82431212)) (q (w 0x205426287ab11be 0x6540088b771102 0x172c02a86810322 0x4425c803b07fa) (w 0xcac09c860c80c3 0x65400880470d02 0x54403080550076 0x1dca030c0550102))) (q (q (w 0x5431580a7059e 0x21441cd80d30956 0x221424185790c1e 0x44002865b10fe) (w 0x1841fe85cb05ca 0xec01b88151102 0x15401b888700aa 0x221c2d188a680ab)) (q (w 0xdc02a81c10022 0x1de321886880c3 0x4415182af1511 0x20602a80610902) (w 0x66c262867f0581 0x226404088911202 0x1fc16a811b113e 0xb940088ca7072e)))) (q (q (q (w 0xec1fe85cb032a 0x184240815b0382 0x9c544403b80aa 0x1a040088481113e) (w 0x1304261802880ab 0x10fc2bc881d125a 0x6942e589150956 0x44230803b01ae)) (q (w 0xabc3d9405580aa 0x245402a84c5026a 0x156240803b0022 0x1902030c3b70be1) (w 0xec06b801100aa 0x22e411085cc80ff 0x13042aa83f9129e 0x27b418082ef0e12))) (q (q (w 0x28bc02f839b07ee 0x12e444088510956 0x2ddc1d5843f0c1e 0x18402a803b0182) (w 0xcaa030c01100fe 0x1eac46f8139041a 0x1a0425c8885098a 0x1fe008806100aa)) (q (w 0x18403f865b0c19 0x154023801100aa 0x15603580a6808f 0xa2030c1c102d5) (w 0x130c4f684c1083a 0x1df4255843f14ca 0xeac307805f128a 0x2ddc5f38027113e))))) (q (q (q (q (w 0x20743ec80c108c2 0x2124023889900c2 0x221c01d80d101aa 0x35c14a8011006e) (w 0x1204008c0470076 0x9c01b887e804f 0x460088005008e 0x11cc00e40278cde)) (q (w 0x72013c0270756 0xde23980298972 0x9e23d80270c85 0x19aa01dc1e5014d) (w 0xd0c1a4831b0496 0x1eca023c31d180a 0x1e7202fc4810282 0x12c16385fd028e))) (q (q (w 0x17c07881c100d2 0x21e454888a08097 0x30406b8915034a 0x11bc02581110902) (w 0x12e02f80f1027e 0x120406a80d11091 0xc4a030c0f10222 0x22440df80230452)) (q (w 0x183c25581150132 0x228414c843f05f6 0x21240d2887911aa 0x11bc23a84c7067a) (w 0x1e7403b806d0902 0xdf423a8481028e 0x3c40258061021a 0xcf409f81c100be)))) (q (q (q (w 0x1e9c38a87ac8047 0x24c3d7864302da 0x1423d81f30906 0x4140a087b30f3e) (w 0x3ac07a80f101ba 0xab200dc0f90036 0x6c44381bd0bfa 0x2a442e5401b8046)) (q (w 0x12e42e804310da 0x6c06080d7029a 0x29a00dc14b0046 0x1a0414b40238a6a) (w 0x1864dc83aa80bf 0x1442034c5ed060d 0x544136406b8382 0x20609086ea80ff))) (q (q (w 0x2012041c2f501b5 0x7fc12440898c1e 0x16bc3118b8e811f 0x29c00a84d70256) (w 0x1c6c3a38a0b1752 0x89c1db84df0166 0x2af438b88a518ea 0x561bb83ab087e)) (q (w 0x29a048c533014d 0x99c053409784ca 0x27e13480a6813b 0x29a051c183014d) (w 0x96405340ad8246 0x2d613880a68167 0x29a064c273014d 0x14ac05340d78a5a)))))))) (q (q (q (q (q (q (q (w 0x36e28d80a681b3 0x29a074c51f014d 0x97405340ed84ea 0x1d603a80a681eb) (w 0x29a038c071014d 0x61c053406f80de 0x46e0d780a6820b 0x29a090c1b1014d)) (q (w 0x6dc05341238366 0x4ae0c280a68253 0x29a099c18b014d 0x77c053407380e6) (w 0x4e60da80a6826b 0x29a0a0c1e3014d 0x79c053414783c2 0x5560e381c2814f))) (q (q (w 0x13ca0acc1c7032d 0x1f320adc1bf02ae 0x57e26b8aa712a2 0x1c1a0b2c0d902b5) (w 0x120439884730972 0x180c5f441679092 0x27403780aa82d7 0x9c413407d80fa)) (q (w 0x3d40fc4183800a 0x8bc16040f5813e 0x240b341858236 0xb02004c013001e) (w 0x5aa007c1390206 0x3b409640138252 0x29c14780f4830f 0x4140d540a782d6)))) (q (q (q (w 0x304025418981aa 0x4b4472803a8097 0x3bc0fa81330317 0x21f406b88a701e2) (w 0x21fc06e8109002a 0x11ec42e8851000a 0x24404f812c81bb 0x56c200873881df)) (q (w 0xfdc43e80d709de 0x173c2ef81450956 0x2174428800510fe 0x3bc442800b03e2) (w 0x251c5be400b80aa 0x57427880cd06e2 0x179c09682070412 0x254452b410981ae))) (q (q (w 0x42443e8377154e 0x15407788850016 0x1443f819b038a 0x10c4288027104a) (w 0x217421f83ab08c2 0x2e40a81ef08f6 0x426048809f0281 0x51619b8773151d)) (q (w 0x2c18f8109110a 0x2094002887f102a 0xeac3078851004e 0x21f2005c47b10ba) (w 0x198c3058c1701ae 0xb1c08485cf110a 0x17f4412800510fe 0x43403081f28213))))) (q (q (q (q (w 0xc5c633888501de 0x66c09c87310aba 0x9c307800b0212 0x1443f88510736) (w 0x21741d584610086 0x2e45380dd08f6 0x30c0fc812102cd 0x1f2c025816903a6)) (q (w 0x10e0de8027104a 0x10a030c11b0ad5 0x11ec42e84610062 0x305c43e40438016) (w 0xec04880d7110a 0x6f40ea816700aa 0x21441cd8027104a 0x21741d5800510fe))) (q (q (w 0x21fa084c04308f6 0x9c41280050806 0x43623d885d0756 0x221404884870281) (w 0x1443f883b021a 0x21741d58027104a 0x426084804308f6 0x42440a83330581)) (q (w 0x3743e5800b0086 0x2bc5a5400b914e 0x59c43e803d002a 0xccc0e082910256) (w 0x20542fe82c1058e 0x10fc002887f0f96 0x2092021c16d0262 0xeac21f802711ae)))) (q (q (q (w 0x1cd41598b62815f 0x135c00a87cd02be 0x2144057815710fa 0xeac21f800510fe) (w 0x2c0b6847b10ba 0x3345a5887c802b 0x184056812b015f 0x5b400a88150086)) (q (w 0x21fc3e588a70016 0x217421f8851000a 0x2ba005c0dd08f6 0x21440b681050266) (w 0x217421f800510fe 0x2fca00ac00b08f6 0xdc421684d50df2 0x824052879709de))) (q (q (w 0xec096819b013a 0x22141cd80d70bce 0x10e002887f01de 0xea04ec33f0755) (w 0x244077806180c2 0x35c0218060814b 0x294442809d10fa 0x21fc3e584c50f56)) (q (w 0x21440138825000a 0x2c038847b10ba 0x27443e4043802a 0x62c04880d7110a) (w 0xc03880150086 0x214423d885d0016 0x9c412800510fe 0x45c11940038906)))))) (q (q (q (q (q (w 0x11842fe847b0096 0x2e0de8027104a 0x5600c83a715a9 0xe8406f821501c9) (w 0xeac21f84c3024a 0xe6c18f84c102c2 0x2c40a80d30346 0xc01388251102)) (q (w 0x1443f848310a2 0xb940b6810e8017 0x2df414d829d1112 0x6b200cc5e704fe) (w 0x1b9404d898f0396 0x2b5427b854716fe 0x1b4462985850032 0x24bc3348a0b0e8e))) (q (q (w 0x1b1c45480e301be 0xc444282bb0d8a 0xf7413f89ab10fa 0x20ec0d183ed063e) (w 0x1443f839b1102 0x10e10788888033 0x167c60f8321061d 0x1b6c3ac87891842)) (q (w 0xc143a5894f0e8e 0x20ec44282530af2 0x14a43d5404b9102 0x1f2c02581fb098a) (w 0x6440a800510fe 0xc24188510016 0x170413e8027104a 0x11ec066885c8097)))) (q (q (q (w 0xfc41c240618016 0x20c33c87890c96 0x1d1c18b86db1156 0x13fc45b874b0e86) (w 0x13140cf85950f56 0xa04025817502e6 0xa8413e85c10506 0x220441d8c490536)) (q (w 0x2054002887f0736 0xc24188510032 0x209417a860f00c2 0xb42025c00b004e) (w 0xfe42058281023e 0xbd44b383f10d1a 0x186260860f162a 0x7ec0b7824b09d5))) (q (q (w 0x160c0308ace8107 0xfc4041877107f2 0x2244b38b1501e2 0x19a4369877f0f56) (w 0x24bc36088b9098a 0xbd402586b70d7a 0x22043e5883b0c1e 0x6440a800510fe)) (q (w 0xc24188510016 0x11840218027104a 0x2e0ab82a48007 0x59a001c003110d) (w 0x154038813503aa 0xb0c0d381408033 0x12e03781868087 0x6541cb811b00d5))))) (q (q (q (q (w 0x245c02f806880c3 0x98428b8563070e 0x3a409186fe80bf 0x158c003802a80d7) (w 0x15bc09584ee8057 0x1c40b3406f8bda 0x344119408380aa 0x40c188408981d6)) (q (w 0xc43640918272 0x26e05c83d08007 0x1a9a04ec19b150d 0x127447588ab13e2) (w 0xec02b818a814b 0x4e0e0801280af 0x96c2008b830355 0x55c0df84ef09e6))) (q (q (w 0x5a2057c4db01b6 0x1ac12d81f903a6 0x136c07e8157037e 0x572035c0e90d02) (w 0xe7c2e240b983a6 0x13c11b815481a7 0x39607c817681bb 0x20a007c32f001d)) (q (w 0x3a409480a70ec2 0x1a040a883d4814f 0xd5408d876c81d7 0x3be340832f1582) (w 0x1084265804707a1 0x91c5ae4047896a 0x240c00040f18b02 0x618f84bf0686)))) (q (q (q (w 0x257a053c681014d 0x87c1b040018002 0x41623087408207 0x43624f810990d2) (w 0x43424f84611315 0x7e414782c4821b 0x21a2087c6810666 0x46c08741178e82)) (q (w 0x11602282c100de 0x434037c4730785 0x43e2198524821b 0x4ba039c0730259) (w 0x1084215867100f6 0x1c9c25a84bd0d2a 0xbfc4b0860f0efe 0x226c086885900f7))) (q (q (w 0x8c039411f908e 0x5c05181fb023e 0xa3c08d816703f2 0xcbc1e482c10522) (w 0x1a040648101001e 0x178406e8b8c802f 0x2e92011c3b50a4a 0x21a2039c13b021e)) (q (w 0x1a040fc40dd8cde 0x43e340832a8203 0x8c208fc6810ed9 0x1a045bd41298d02) (w 0x4ce34083328263 0xe7209ac68106ad 0x1a040d3415b8d02 0x57e340826282bb))))))) (q (q (q (q (q (q (w 0x3d20b7c68106cd 0x1a0402f40f58d02 0x186340806080bf 0x5fa021c6810085) (w 0xa7c09782010d32 0x12f4244412f84fe 0x110409782fd05da 0x23ac45c84550b76)) (q (w 0x1c9439186c10d2a 0x13341bc83730e5e 0x4be06684291286 0x51c09680db0469) (w 0x4c61aa81310256 0xcc4045808d0c61 0x3cc05b8131023e 0x1e743d98075016a))) (q (q (w 0x4bc09f81490286 0x211c44d810d103a 0x137c42c8887113e 0x25c0598080811b) (w 0xeec3d9815101de 0x234040c60301f2 0x13ea046c82d0212 0x19c29c868309f2)) (q (w 0x16c0b6817b025a 0x3ec1b240418082 0xa7c27485b905da 0x1e7405a80410f9a) (w 0x118402884bd096a 0x1c4c360827f108e 0x1d7c53087091172 0x10a44fe88eb0e4a)))) (q (q (q (w 0x2d543878a0b1062 0x22441bb80cd021a 0x20740468859113e 0x221c41681090102) (w 0x12f41b984908083 0x10a44a189f5096a 0x251406985f680a3 0xf2c35f84bd0de6)) (q (w 0x2202dc0cd0c6a 0x44c1f383b515ae 0x19e0798afb0276 0x123408c863b0201) (w 0xf9c2e8808b0012 0x19c09b813b0226 0x16c17281d715f6 0xc9402881490f3a))) (q (q (w 0x22642bc802d062e 0x334423889b021a 0x2662004c0f310b2 0x17dc1c981a10c92) (w 0x1d6c4a284b50142 0x1afc25e86c50de6 0x33421486350796 0x116c4c98756805b)) (q (w 0x75c33a86e706e6 0x14617682fd019a 0xe60ce803901e1 0xb425a84bd00a1) (w 0x22016c0390852 0x13e425f87b302a2 0x226c0868461005a 0x137c3108859108e))))) (q (q (q (q (w 0xc343a780728013 0xb6197815b0376 0xb4011c0230275 0x5441978bdd1582) (w 0x20741dd80f90f66 0x38444840098012 0x4240668009005b 0x10442c889f110e)) (q (w 0x41406e4009905a 0x11c400480399142 0x13343b588688013 0x52c08684610e82) (w 0x1332020c42905e6 0x10400440518ed6 0x26443889f10b2 0x52c2308001022d))) (q (q (w 0x11c4004400185e6 0x3ac5f5400988de 0x106443882d0012 0x17dc2df81a90d3d) (w 0x1d0c47a84bd135a 0xbfc4b080a50ef2 0x226c08680411142 0x21640848887019a)) (q (w 0x4f202dc899103a 0x2540808115021e 0x48c03a80830ace 0x4b421884f1007a) (w 0x22441b882150282 0x12f40b684430882 0x19f43538b5508b6 0x3cc0828869019a)))) (q (q (q (w 0x1de447a84bf0f66 0x10445082ff12c2 0x226c08680c901d2 0x106443882d0012) (w 0x1144066805f0059 0x216400484b30212 0x16c0208039105a 0x16ac025402d90b2)) (q (w 0x7243ce80a300fa 0xd541ad814902ce 0x204450800f002e 0x54406680090192) (w 0xf241478291065e 0xcbc01183bb0f66 0x21a41dd87b302a2 0x19f2007c0f9020a))) (q (q (w 0x173c11d889102ea 0x228417282130416 0x1ecc09a807f0792 0x41443480cd0776) (w 0x3e400780a702b6 0x240868887005a 0x82007c46f105a 0x211c23084bf063e)) (q (w 0x3c0a5827f05e6 0x2b2200bc8990786 0xe6453084211846 0xddc0bc870f1286) (w 0xe42010c0bb16aa 0x4b4278807108ba 0xcd4099809f0256 0x8e2b180d9008a)))))) (q (q (q (q (q (w 0x14425e86d3008d 0x3340a582f30796 0x8c0108890805b 0x21642ca88470c42) (w 0x1ea010c8691132 0x41c33e8201003e 0x1ecc01680211142 0xbcc423889b097e)) (q (w 0x216443480cd0296 0x180c07c888708da 0x240078017103a 0x44434017821a) (w 0x29c40e4001801e 0x600b80090002 0x211c086802d0211 0x221c00788591136))) (q (q (w 0x11cc238846f0002 0x253c04e86b48003 0x2fca004c39b0af2 0x253c4df875907de) (w 0x2f7a007c4230e92 0x1b405e40178002 0x21e401885ac803f 0x5e00b88870002)) (q (w 0x58422984c10429 0x20a2010c39b087e 0x9c4104023804e 0x22e415a83e2804f) (w 0x11ec00b402d8af2 0xa00bc0170c86 0xc400b40398902 0x1bba000c001003a)))) (q (q (q (w 0x21ea00bc75700f2 0x107c04d40318c4a 0x2bea020c59b0b3a 0x21b2022c14b0872) (w 0x11d400140318062 0xf82014c46d0052 0x22a415b40478af2 0x12e0d18b870da2)) (q (w 0x50401d815d0d59 0xe6c31740518272 0x74401283c080b7 0x9637886a100c6) (w 0x5a412d85dd08d1 0x4b402b80f503a6 0x1ac0df805501ee 0x11c406c8157057e))) (q (q (w 0x62a02bc0010052 0x15c02fc16700e2 0x75423882bf00d6 0x3640ab8029037e) (w 0x40202bc01d0002 0x87409081290172 0x402a812d0076 0xec091812880c7)) (q (w 0x59c02f80710312 0xee00081d500c6 0x1c8c0a3819b007d 0x52c4fa84cd0486) (w 0x15e418f8429093e 0x21a440e889f10b2 0xec06d80191132 0xa40df85cb08e2))))) (q (q (q (q (w 0x15c332801d02ae 0x6600084c7067a 0x1d7c52d808f16b9 0x1e143c484b51156) (w 0x155425e85791166 0xc7c30784291636 0x227c42c8899093a 0x2bc434889b103a)) (q (w 0xa426f80190c42 0x7402b847116ee 0x14ec40e40198002 0x11418c403b8b96) (w 0x2bac080403f8296 0x57c2d5803280af 0x246c19384f5003e 0x6fc2ef80c303a6))) (q (q (w 0x7e00085630052 0x1a343928373141d 0x12d424f8319007e 0xd436940338296) (w 0x3440b3803d0066 0x424f80c101aa 0x6fc00f8198806b 0xe7c319401f8002)) (q (w 0x12c36985c3050e 0x7c172895d12b2 0x33c3ce814f006a 0x12d425e84bf0f66) (w 0xc7c44d849f0296 0x21640d1802910d2 0xdcc21083f4803f 0x1a340f68725024e)))) (q (q (q (w 0xfc18e803305d2 0x127c4ae8319091e 0x1f02019c14b096a 0xf603282510592) (w 0x12e2c5812900ad 0x1b540a78987099d 0xd43d9879d010a 0xf40b681930066)) (q (w 0x68c00f84bd097e 0x216444d859509be 0xa4434849f0c42 0x3f4025401f8002) (w 0x7c44c80690056 0x2074238803b0ac6 0x645bb8029037e 0x266a00fc8790002))) (q (q (w 0x207418f889f04a6 0x226407f8c268057 0x1b643af872b07a6 0x10a4014802b0dae) (w 0x7c49a8859113e 0x31400b40198032 0x44416401788b6 0x6625c80010032)) (q (w 0x1b4c4ac88eb1361 0x6601b8018803f 0x2172015c3ab0039 0xce00c80290c36) (w 0x60201ac00102d1 0x40d540378002 0xf600080d08077 0x247a025c00101a9))))))))) (q (q (q (q (q (q (w 0x40df40578002 0x19600081c080c7 0x63a033c00103a5 0x40f540698002) (w 0x1b6000820480d7 0x4a2038c0010451 0x405f40738002 0x1ee000809280f3)) (q (w 0x2c4a03ec0010465 0x4003407f8002 0x2060008310800f 0xa4a041c00102dd) (w 0x40ab40858002 0x4600080108117 0x2b200dc0010035 0x4029408d8002))) (q (q (w 0x23e00081d480a7 0x2a049c001018d 0x40c4400b8002 0x2260008088812b) (w 0x5f204bc00102c9 0x4048409b8002 0x18600080608123 0x4a04ec001015d)) (q (w 0x407240138002 0xeac03780308003 0xa018c0190066 0x2a44416406f829a) (w 0x1bc240846f003a 0x3d403380350182 0x23c02f8055025a 0x13e400c80630022)))) (q (q (q (w 0xc401980d90116 0x17e00c806e806b 0x115c25380150931 0x37c0b085430042) (w 0x49444d839b01c6 0x68c24088d50986 0x6400e831f087e 0xc401a805f08de)) (q (w 0x120441640158066 0x56008805f002a 0x644428481113d 0x144434015802a) (w 0x8600a801910fe 0xeac01ac46f0039 0x25c1b886c280cf 0x184a037c4db087e))) (q (q (w 0xe8c081875302c6 0x1dcc45c88fb0986 0x9bc4b382450496 0xc7c03784ab05f6) (w 0x11bc00e843f09be 0x5444c803300ce 0x120441680210902 0x272010c0210022)) (q (w 0x1444f40338052 0x1600a8021112e 0x5640a84811039 0x17a002c019000a) (w 0x11f4434402188de 0x2352033c029109a 0x44416406f8032 0x226418f8144812f))))) (q (q (q (q (w 0x44019860f105a 0x740d288690d46 0x8400285950052 0x17c240806f076e) (w 0x44024882c8067 0xa40d288690d46 0x17e00280330042 0x12414a8047004d)) (q (w 0x14019805f0c1e 0x12b2013c0310052 0x10f401680250646 0x68c1cd805b0a02) (w 0x2ddc01381830046 0x1bc019805f003a 0x14018860f0042 0x8601e8166800b))) (q (q (w 0x1600280190029 0x219c04280d900a1 0x2c049808b0052 0x5ac00e4015800a) (w 0x1cc08d80150756 0x1404980650b96 0x1ec04781668033 0x8e002808b00c6)) (q (w 0x72012c0050122 0x5401280279522 0x64002800b0182 0x35c331806c802b) (w 0xb602880228033 0x14049808b01b2 0x1842fe889e8063 0x24c00a80311056)))) (q (q (q (w 0x6140a34015800a 0x1ec01186fd00aa 0x1408d808b0052 0x8e002809300e6) (w 0x542ca801910d1 0xa40118005067a 0xc601488688033 0xc6c00782df0081)) (q (w 0x1d6426184c10642 0x13542bc8c670a06 0x96c1cd80090336 0x35c23e80670086) (w 0x21ac00c80310bfa 0x20cc430885b0046 0x194014806310c6 0x2c049808b000e))) (q (q (w 0x260128015000a 0x3e00480250055 0x9400580c1004d 0x25c002800f0012) (w 0x2406b802c8013 0x26002808b0126 0x2faa005c02900ed 0x1cc03580690266)) (q (w 0x180c031800100a6 0x11bc4508887000a 0x418b88da801f 0x3c00586030036) (w 0x72005c473000a 0x72007c00b098a 0x27740aa40158016 0x44409986ad0582)))))) (q (q (q (q (q (w 0x54c386803700e2 0x12e400187b30f26 0x24003806500c6 0xeac007800b067a) (w 0x1403d843f001a 0xe2002c0150062 0x5400284b90016 0x11cc003c097000b)) (q (w 0x1430b80051046 0x1600880070902 0x26c073868f0d2d 0x118c2e184430406) (w 0x23ac229845b0e6e 0x1a6c03f400786ee 0x1c9436580068013 0xbc01040078e5e))) (q (q (w 0x2a40558111010e 0x1e74076814f00ea 0x1c26687c10836 0x1ecc0798891093e) (w 0xc7c25f814b000a 0x1b2c5fd400b903a 0x2bec397872506f6 0x73c00f400d808a)) (q (w 0x68c2c2800d0632 0x127c1bb831f0ad2 0x10e44bc8016801b 0x1cdc0b88ab507d6) (w 0x127c1bb88eb08c6 0x1b4c392803e801f 0x541c5800e802b 0x2ddc25a800d097a)))) (q (q (q (w 0x224440e831f1136 0x52c002889f0016 0x12fc12980068017 0x127c0a584cd11da) (w 0x11c442c800b0852 0x207418f8891022e 0x22003c005110e 0x118c39b84f709c2)) (q (w 0x32c062805d114a 0x1f0402c88350e4a 0xddc0a5849f0856 0x59c20d8a8a8013) (w 0x30401e804b009a 0x3b403a814f0222 0x1e003882c8017 0xec16d808d0201))) (q (q (w 0x2540b3803d00f2 0x42c225811c801b 0x11a402781f1146e 0x20c035816702b2) (w 0x22403e80730096 0x180c00080530102 0x227a007c00500ae 0x241f2879d0016)) (q (w 0xb4c1bb85cb0672 0x3444c885900e6 0x20b4048801308e2 0x407c8891108e) (w 0x26002860300a6 0xe2c07c800f0b95 0x180c00083170012 0x45c0038887105a))))) (q (q (w 0x74239801110f2 0x118400184b90003 0xe24080018002 0x2002c0051122) (w 0x2c40004007806a 0x2643e9400988c2 0x21a421f82fb0956 0x1430780010052)) (w 0x20b400380090b96 0x30022 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h28 h44 h47 h52 h58 h59 h63 h64 h76 h92 h108 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2675390 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4042,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1082 21),(R u101 Z1937 101),(R u121 Z3040 121)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4135,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u57 Z1242 57),(R u108 (R u76 Z2268 76) 108),Z3341⟩,⟨Z557,(R u14 Z1520 14),(R (R Z2619 u52 52) u59 59),Z3665⟩,⟨Z920,Z1737,(R u63 Z2815 63),Z3880⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4068,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1140 21),Z2022,Z3158⟩,⟨⟨Z400,(R Z4165 u60 60),Z400,Z400⟩,(R (R Z1314 u28 28) u58 58),Z2343,Z3508⟩,⟨(R u14 Z683 14),(R u63 Z1562 63),Z2681,Z3756⟩,⟨Z944,Z1785,(R (R Z2885 u52 52) u64 64),Z3964⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4090,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1180,(R u57 Z2070 57),Z3208⟩,⟨Z459,(R Z1388 u92 92),(R u63 (R u47 Z2394 47) 63),Z3570⟩,⟨(R u14 Z780 14),(R (R Z1628 u28 28) u64 64),(R u37 (R u21 Z2716 21) 37),Z3784⟩,⟨Z983,(R (R Z1842 u44 44) u52 52),(R u57 Z2927 57),Z3994⟩⟩,⟨⟨⟨Z154,Z4117,Z154,Z154⟩,Z1217,Z2170,(R Z3311 u127 127)⟩,⟨Z531,(R u85 Z1493 85),Z2548,Z3635⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1666 1) 37),Z2778,Z3830⟩,⟨(R Z1036 u92 92),(R u101 Z1898 101),(R u121 Z2944 121),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4048,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1106 85),(R u47 (R u37 Z1960 37) 47),(R u108 Z3095 108)⟩,⟨⟨Z332,Z4139,Z332,Z332⟩,(R u121 Z1265 121),(R u47 (R u37 Z2287 37) 47),Z3397⟩,⟨(R u108 (R u76 Z600 76) 108),Z1537,Z2639,Z3707⟩,⟨Z924,Z1755,Z2838,Z3884⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4073,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1145 21),Z2028,(R (R Z3180 u58 58) u64 64)⟩,⟨Z404,(R Z1337 u92 92),(R u14 Z2347 14),Z3514⟩,⟨(R u14 Z690 14),Z1580,Z2685,Z3761⟩,⟨Z956,Z1799,Z2900,Z3971⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4098 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1191,(R u121 Z2100 121),(R u63 (R u47 Z3231 47) 63)⟩,⟨(R u14 Z476 14),(R Z1392 u92 92),(R u47 Z2437 47),Z3578⟩,⟨(R u14 Z792 14),(R (R Z1632 u28 28) u64 64),(R u101 (R u85 Z2745 85) 101),Z3791⟩,⟨Z992,(R u108 Z1846 108),(R u121 Z2931 121),Z3999⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4121 u60 60),(R u76 Z172 76),(R u76 Z172 76)⟩,Z1221,(R Z2222 u111 111),Z3318⟩,⟨(R u76 Z539 76),(R u14 Z1503 14),(R (R Z2567 u52 52) u58 58),Z3644⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1692 65) 101),Z2793,Z3841⟩,⟨(R Z1041 u92 92),(R u37 Z1906 37),(R u121 Z2975 121),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4054,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1110 85),(R u101 Z1985 101),(R u57 Z3111 57)⟩,⟨⟨Z344,(R Z4145 u60 60),Z344,Z344⟩,(R u121 Z1277 121),Z2329,Z3424⟩,⟨(R (R u76 Z612 76) u92 92),(R Z1547 u78 78),Z2644,Z3713⟩,⟨Z928,Z1760,(R Z2856 u127 127),Z3899⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4080,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1158 85),Z2043,Z3186⟩,⟨Z429,Z1341,(R Z2379 u78 78),Z3524⟩,⟨Z724,Z1587,Z2690,Z3767⟩,⟨Z968,Z1811,Z2908,Z3977⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4105,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1199,Z2117,Z3303⟩,⟨(R u76 Z488 76),Z1470,(R u108 Z2478 108),Z3614⟩,⟨(R u76 Z809 76),Z1647,Z2765,Z3817⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 (R Z1888 u5 5) 37),(R u121 Z2935 121),Z4007⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4126,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1225,(R u108 (R u76 Z2258 76) 108),Z3323⟩,⟨(R u76 Z544 76),Z1511,Z2590,Z3652⟩,⟨Z896,Z1712,Z2802,Z3868⟩,⟨(R u85 Z1062 85),(R u37 Z1913 37),(R u121 Z2979 121),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4058,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1129,(R u101 Z2000 101),(R u121 Z3137 121)⟩,⟨⟨Z353,(R Z4151 u60 60),Z353,Z353⟩,(R (R Z1310 u28 28) u58 58),(R u14 Z2339 14),Z3491⟩,⟨Z660,Z1554,Z2675,Z3719⟩,⟨Z934,Z1771,Z2863,Z3910⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4084,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1168 85),Z2057,Z3204⟩,⟨(R u65 Z443 65),(R (R Z1364 u28 28) u59 59),(R u63 (R u47 Z2388 47) 63),Z3564⟩,⟨(R Z774 u111 111),(R Z1603 u127 127),Z2694,Z3778⟩,⟨Z972,Z1819,(R u57 Z2923 57),Z3986⟩⟩,⟨⟨⟨Z139,(R Z4111 u60 60),Z139,Z139⟩,Z1213,(R Z2142 u58 58),Z3307⟩,⟨Z505,(R u85 Z1482 85),Z2511,Z3618⟩,⟨(R u76 Z820 76),(R Z1655 u92 92),Z2770,Z3826⟩,⟨Z1021,(R u101 Z1892 101),(R u121 Z2939 121),(R Z4012 u60 60)⟩⟩,⟨⟨⟨Z247,(R Z4130 u60 60),Z247,Z247⟩,Z1231,(R u108 (R u76 Z2264 76) 108),Z3331⟩,⟨(R u76 Z548 76),Z1515,Z2594,Z3658⟩,⟨Z901,Z1727,(R u63 Z2811 63),Z3876⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1933 101),(R u121 Z3027 121),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4043,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1083 21),(R u101 Z1938 101),(R u121 Z3041 121)⟩,⟨⟨Z300,Z4136,Z300,Z300⟩,(R u57 Z1245 57),(R u108 (R u76 Z2269 76) 108),Z3351⟩,⟨Z558,Z1527,(R Z2620 u59 59),Z3668⟩,⟨Z921,Z1750,(R u63 Z2823 63),Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4069,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1142 21),Z2023,Z3166⟩,⟨Z401,Z1331,(R u14 Z2344 14),Z3509⟩,⟨(R u14 Z684 14),(R u63 Z1566 63),Z2682,Z3758⟩,⟨Z945,Z1787,Z2887,Z3966⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4093,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1182,(R u57 Z2074 57),Z3209⟩,⟨(R u14 Z465 14),(R Z1389 u92 92),(R u63 (R u47 Z2399 47) 63),Z3572⟩,⟨(R u14 Z781 14),(R (R Z1629 u28 28) u64 64),(R u37 (R u21 Z2719 21) 37),Z3786⟩,⟨Z985,(R (R Z1843 u44 44) u52 52),(R u57 Z2928 57),Z3996⟩⟩,⟨⟨⟨Z157,Z4118,Z157,Z157⟩,Z1218,(R u47 Z2188 47),(R Z3314 u127 127)⟩,⟨Z532,Z1496,(R (R Z2562 u52 52) u58 58),Z3639⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1672 1) 37),Z2790,Z3832⟩,⟨(R Z1037 u92 92),(R u101 Z1901 101),(R u121 Z2945 121),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4050,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1107 85),(R u47 (R u37 Z1969 37) 47),(R Z3100 u92 92)⟩,⟨⟨Z334,Z4141,Z334,Z334⟩,(R u121 Z1268 121),(R u37 Z2294 37),Z3399⟩,⟨(R u108 (R u76 Z604 76) 108),Z1539,Z2641,Z3708⟩,⟨Z925,Z1757,Z2839,Z3885⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4075,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1154,Z2029,(R (R Z3181 u58 58) u64 64)⟩,⟨Z405,(R Z1338 u92 92),(R u14 Z2348 14),Z3515⟩,⟨(R u14 Z691 14),Z1582,Z2686,Z3762⟩,⟨Z957,Z1801,Z2902,Z3972⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4100,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1193,(R u121 Z2102 121),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R u14 Z477 14),Z1393,(R u47 Z2444 47),Z3579⟩,⟨(R u14 Z793 14),Z1636,(R u101 (R u85 Z2746 85) 101),Z3792⟩,⟨Z1001,(R u108 Z1853 108),(R u121 Z2932 121),Z4000⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4122,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1222,(R u108 Z2252 108),Z3319⟩,⟨(R u76 Z541 76),Z1504,Z2580,Z3645⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1698 65) 101),Z2794,Z3854⟩,⟨(R u21 Z1044 21),(R u37 Z1907 37),(R u121 Z2976 121),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4055,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1111 85),(R u101 Z1987 101),(R u57 Z3112 57)⟩,⟨⟨Z346,Z4146,Z346,Z346⟩,Z1282,Z2330,Z3427⟩,⟨(R u14 Z619 14),(R Z1550 u78 78),Z2645,Z3715⟩,⟨Z929,Z1761,(R Z2858 u127 127),Z3905⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4081,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1159 85),Z2045,Z3193⟩,⟨(R u65 Z434 65),Z1355,(R u47 Z2383 47),Z3525⟩,⟨(R u47 Z731 47),Z1591,Z2691,Z3773⟩,⟨Z969,Z1813,Z2909,(R Z3978 u60 60)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4106,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1200,(R (R Z2138 u44 44) u58 58),Z3304⟩,⟨Z495,(R u85 Z1475 85),(R Z2485 u111 111),Z3615⟩,⟨(R u76 Z810 76),Z1648,Z2766,Z3820⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1889 101),(R u121 Z2936 121),Z4008⟩⟩,⟨⟨⟨Z183,Z4127,Z183,Z183⟩,Z1226,(R u108 (R u76 Z2259 76) 108),Z3325⟩,⟨(R u76 Z545 76),(R u14 Z1512 14),Z2591,Z3653⟩,⟨Z897,Z1723,Z2803,Z3873⟩,⟨(R u85 Z1066 85),(R u37 Z1915 37),(R u121 Z2980 121),(R Z4031 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4061,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1130 21),Z2011,(R u121 Z3138 121)⟩,⟨⟨Z377,(R Z4156 u60 60),Z377,Z377⟩,(R (R Z1311 u28 28) u58 58),Z2340,Z3495⟩,⟨(R (R Z668 u69 69) u78 78),(R u63 Z1557 63),Z2677,Z3721⟩,⟨Z936,Z1773,(R (R Z2880 u52 52) u64 64),Z3914⟩⟩,⟨⟨⟨Z87,Z4085,Z87,Z87⟩,(R u85 Z1169 85),Z2058,Z3205⟩,⟨(R u65 Z447 65),(R (R Z1365 u28 28) u59 59),(R u47 Z2389 47),Z3566⟩,⟨(R Z775 u111 111),(R Z1605 u127 127),Z2698,Z3780⟩,⟨Z980,Z1822,(R u57 Z2924 57),Z3988⟩⟩,⟨⟨⟨Z141,Z4114,Z141,Z141⟩,Z1214,(R (R Z2143 u44 44) u58 58),Z3308⟩,⟨(R Z510 u78 78),(R u85 Z1487 85),(R u121 Z2516 121),Z3619⟩,⟨(R u76 Z822 76),(R Z1657 u92 92),Z2775,Z3827⟩,⟨Z1022,(R u101 Z1894 101),(R u121 Z2941 121),Z4014⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4131,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1232,(R u108 (R u76 Z2265 76) 108),Z3333⟩,⟨Z550,(R u14 Z1516 14),(R (R Z2615 u52 52) u59 59),Z3660⟩,⟨Z903,Z1729,Z2812,Z3877⟩,⟨Z1076,(R u101 Z1934 101),(R u121 Z3028 121),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4046,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1103 85),(R u101 Z1939 101),(R u108 Z3084 108)⟩,⟨⟨(R Z326 u5 5),Z4137,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u57 Z1248 57),(R u108 Z2270 108),Z3372⟩,⟨(R u108 (R u76 Z595 76) 108),Z1530,Z2630,Z3670⟩,⟨Z922,Z1752,(R u63 Z2824 63),Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4070,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1143 21),Z2024,Z3178⟩,⟨Z402,(R Z1335 u92 92),(R u14 Z2345 14),Z3510⟩,⟨(R u14 Z687 14),(R u63 Z1571 63),Z2683,Z3759⟩,⟨Z946,Z1791,Z2893,Z3968⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4096,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1187,(R u57 Z2083 57),Z3210⟩,⟨(R u14 Z466 14),(R Z1390 u92 92),(R u63 (R u47 Z2401 47) 63),Z3574⟩,⟨Z787,(R Z1630 u64 64),(R u101 (R u85 Z2736 85) 101),Z3787⟩,⟨Z988,(R (R Z1844 u44 44) u52 52),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3997⟩⟩,⟨⟨⟨Z160,Z4119,Z160,Z160⟩,Z1219,(R (R Z2194 u44 44) u59 59),(R Z3315 u127 127)⟩,⟨(R Z533 u12 12),Z1500,(R (R Z2563 u52 52) u58 58),Z3641⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1677 1) 37),Z2791,Z3833⟩,⟨(R Z1039 u92 92),(R u101 (R Z1904 u69 69) 101),(R u121 Z2973 121),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4052,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1108 85),(R u37 Z1970 37),Z3105⟩,⟨⟨Z335,Z4142,Z335,Z335⟩,(R u121 Z1271 121),(R u101 Z2311 101),Z3410⟩,⟨(R u108 (R u76 Z606 76) 108),Z1541,Z2642,Z3710⟩,⟨Z926,Z1758,Z2842,Z3886⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4076 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1156 85),Z2030,(R Z3182 u64 64)⟩,⟨Z406,Z1339,Z2358,Z3517⟩,⟨(R u14 Z694 14),Z1584,Z2688,Z3763⟩,⟨Z959,Z1808,Z2906,Z3973⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4103,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1195,(R u121 Z2106 121),Z3301⟩,⟨(R u14 Z478 14),(R u21 Z1449 21),(R (R Z2461 u44 44) u64 64),Z3589⟩,⟨Z797,Z1641,Z2753,Z3810⟩,⟨(R Z1010 u28 28),(R u108 Z1855 108),(R u121 Z2933 121),Z4002⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4124,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1223,(R u108 (R u76 Z2253 76) 108),Z3321⟩,⟨(R u76 Z542 76),(R u14 Z1506 14),Z2588,Z3649⟩,⟨Z883,(R u101 (R u65 Z1703 65) 101),Z2796,Z3861⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1908 37),(R u121 Z2977 121),Z4027⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4056,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1112 85),(R u101 Z1996 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z349 u69 69),Z4148,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1288,Z2335,Z3458⟩,⟨Z656,(R Z1551 u78 78),Z2646,Z3716⟩,⟨Z930,Z1765,Z2859,Z3908⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4082,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1166 85),Z2051,Z3194⟩,⟨(R u65 Z437 65),Z1358,(R u63 (R u47 Z2385 47) 63),Z3536⟩,⟨(R Z772 u111 111),Z1596,Z2692,Z3775⟩,⟨Z970,Z1814,Z2910,Z3982⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4107,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1201,(R (R Z2140 u44 44) u58 58),Z3305⟩,⟨(R u76 Z499 76),(R u85 Z1478 85),Z2488,Z3616⟩,⟨Z811,(R Z1653 u92 92),Z2767,Z3823⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1890 101),(R u121 Z2937 121),Z4010⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4128,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1227,(R u108 (R u76 Z2262 76) 108),Z3327⟩,⟨(R u76 Z546 76),Z1513,Z2592,Z3654⟩,⟨Z898,Z1724,Z2804,Z3874⟩,⟨(R u85 Z1068 85),Z1931,(R u121 Z2981 121),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4062 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1131 21),Z2016,(R u121 Z3150 121)⟩,⟨⟨Z378,(R Z4157 u60 60),Z378,Z378⟩,(R (R Z1312 u28 28) u58 58),Z2341,Z3501⟩,⟨(R (R Z669 u69 69) u78 78),Z1558,Z2678,Z3722⟩,⟨Z941,Z1774,(R (R Z2881 u52 52) u64 64),(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z88,Z4086,Z88,Z88⟩,(R u85 Z1170 85),Z2059,Z3206⟩,⟨(R u65 Z450 65),(R (R Z1366 u28 28) u59 59),(R u63 (R u47 Z2390 47) 63),Z3568⟩,⟨(R Z776 u111 111),Z1606,Z2699,Z3782⟩,⟨Z981,Z1831,(R u57 Z2925 57),Z3991⟩⟩,⟨⟨⟨Z148,Z4115,Z148,Z148⟩,Z1215,(R u108 Z2154 108),Z3309⟩,⟨Z512,(R u85 Z1488 85),Z2537,Z3620⟩,⟨Z823,(R Z1658 u92 92),Z2776,Z3828⟩,⟨Z1025,(R u101 Z1895 101),(R u121 Z2942 121),Z4017⟩⟩,⟨⟨⟨Z285,Z4133,Z285,Z285⟩,Z1235,(R u108 Z2266 108),Z3337⟩,⟨Z554,(R u14 Z1517 14),(R (R Z2616 u52 52) u59 59),Z3661⟩,⟨Z904,Z1732,Z2813,Z3878⟩,⟨(R u21 Z1078 21),(R u101 Z1935 101),(R u121 Z3029 121),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4047 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1104 85),(R u101 Z1941 101),(R u108 Z3090 108)⟩,⟨⟨Z331,(R Z4138 u60 60),Z331,Z331⟩,(R u57 Z1251 57),(R u47 (R u37 Z2278 37) 47),Z3390⟩,⟨(R u108 (R u76 Z598 76) 108),Z1533,Z2636,Z3672⟩,⟨Z923,Z1754,Z2829,Z3883⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4072,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1144 21),Z2025,(R (R Z3179 u58 58) u64 64)⟩,⟨Z403,(R Z1336 u92 92),Z2346,Z3512⟩,⟨(R u14 Z688 14),(R u63 Z1572 63),Z2684,Z3760⟩,⟨Z954,Z1797,Z2894,Z3969⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4097 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1189,(R u121 Z2096 121),(R u63 (R u47 Z3227 47) 63)⟩,⟨Z469,(R Z1391 u92 92),Z2435,Z3577⟩,⟨(R u14 Z791 14),(R (R Z1631 u28 28) u64 64),(R u101 (R u85 Z2742 85) 101),Z3789⟩,⟨Z989,Z1845,(R u121 Z2930 121),Z3998⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4120,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1220,(R u108 Z2205 108),Z3317⟩,⟨(R Z534 u12 12),Z1501,(R (R Z2565 u52 52) u58 58),Z3642⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1678 1) 37),Z2792,Z3835⟩,⟨(R Z1040 u92 92),Z1905,(R u121 Z2974 121),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4053,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1109 85),(R u47 (R u37 Z1972 37) 47),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z343,Z4143,Z343,Z343⟩,(R u121 Z1274 121),(R u101 Z2320 101),Z3422⟩,⟨(R u108 (R u76 Z609 76) 108),Z1544,Z2643,Z3712⟩,⟨Z927,Z1759,Z2851,Z3897⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4077,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1157 85),Z2031,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u1 Z408 1),(R Z1340 u92 92),Z2369,Z3521⟩,⟨(R u14 Z697 14),Z1585,Z2689,Z3764⟩,⟨Z967,Z1810,Z2907,Z3974⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4104,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1197,Z2112,Z3302⟩,⟨Z479,(R u21 Z1462 21),(R u108 Z2473 108),Z3613⟩,⟨(R u76 Z808 76),Z1646,Z2764,Z3816⟩,⟨(R (R Z1011 u28 28) u52 52),(R u108 Z1859 108),(R u121 Z2934 121),Z4004⟩⟩,⟨⟨⟨Z179,Z4125,Z179,Z179⟩,Z1224,(R u108 (R u76 Z2256 76) 108),Z3322⟩,⟨(R u76 Z543 76),(R u14 Z1510 14),Z2589,Z3651⟩,⟨Z894,(R u101 (R u65 Z1704 65) 101),Z2797,Z3866⟩,⟨(R u85 Z1060 85),(R u37 Z1911 37),(R u121 Z2978 121),Z4028⟩⟩⟩,⟨⟨⟨⟨Z35,Z4057,Z35,Z35⟩,Z1128,(R u101 Z1997 101),(R u57 Z3124 57)⟩,⟨⟨(R Z352 u69 69),Z4150,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1296,(R u14 Z2336 14),Z3488⟩,⟨Z657,Z1553,Z2674,Z3718⟩,⟨Z932,Z1770,Z2862,Z3909⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4083,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1167 85),Z2052,Z3199⟩,⟨(R u65 Z441 65),(R (R Z1363 u28 28) u59 59),(R u47 Z2387 47),Z3563⟩,⟨(R Z773 u111 111),(R Z1601 u127 127),Z2693,Z3776⟩,⟨Z971,Z1818,Z2911,Z3984⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4108,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1202,(R (R Z2141 u44 44) u58 58),Z3306⟩,⟨(R u76 Z501 76),(R u85 Z1481 85),(R u57 Z2490 57),Z3617⟩,⟨Z813,(R Z1654 u92 92),Z2768,Z3825⟩,⟨Z1016,(R u101 Z1891 101),(R u121 Z2938 121),(R Z4011 u60 60)⟩⟩,⟨⟨⟨Z190,Z4129,Z190,Z190⟩,Z1228,(R u108 Z2263 108),Z3328⟩,⟨(R u76 Z547 76),(R u14 Z1514 14),Z2593,Z3656⟩,⟨Z899,Z1726,Z2806,Z3875⟩,⟨(R u85 Z1069 85),(R u101 Z1932 101),(R u121 Z2982 121),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4066,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1133 21),Z2017,(R Z3155 u127 127)⟩,⟨⟨Z379,(R Z4162 u60 60),Z379,Z379⟩,(R Z1313 u58 58),(R u14 Z2342 14),Z3505⟩,⟨(R u14 Z675 14),(R u63 Z1560 63),Z2680,Z3724⟩,⟨Z943,Z1775,(R (R Z2884 u52 52) u64 64),Z3962⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4088,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1171 85),(R u57 Z2067 57),Z3207⟩,⟨Z455,(R Z1367 u59 59),(R u63 (R u47 Z2392 47) 63),Z3569⟩,⟨Z777,Z1608,(R u37 (R u21 Z2710 21) 37),Z3783⟩,⟨Z982,(R (R Z1839 u44 44) u52 52),(R u57 Z2926 57),Z3992⟩⟩,⟨⟨⟨Z151,Z4116,Z151,Z151⟩,Z1216,Z2168,Z3310⟩,⟨Z528,(R u85 Z1490 85),Z2541,Z3632⟩,⟨(R u21 (R u1 Z836 1) 21),Z1659,Z2777,Z3829⟩,⟨Z1031,(R u101 Z1896 101),(R u121 Z2943 121),Z4018⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u78 78),Z4134,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u57 Z1239 57),(R u108 (R u76 Z2267 76) 108),Z3339⟩,⟨Z555,(R u14 Z1519 14),(R (R Z2618 u52 52) u59 59),Z3663⟩,⟨Z906,Z1734,(R u63 Z2814 63),Z3879⟩,⟨(R u21 Z1080 21),(R u101 Z1936 101),(R u121 Z3039 121),Z4041⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
