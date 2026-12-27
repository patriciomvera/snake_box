import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2751764 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 57349) (lf 57349)) (lf 8191210140627843104910) (lf 954875284410613892) (lf 128108608643271)) (node (node (lf 84122371432581) (lf 117657408552976) (lf 84122371432581) (lf 84122371432581)) (lf 10920688686960707141640) (lf 7449731143) (lf 13503516619794991923246)) (node (node (lf 29139004465157) (lf 548899) (lf 29139004465157) (lf 29139004465157)) (lf 16040452263) (lf 990909030104334484) (lf 16846282975)) (node (node (lf 7969714099905612644488) (lf 15435874371) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819341499) (lf 1008927826794610844) (lf 3309861))) (node (node (node (lf 1409359877) (lf 3539297) (lf 1409359877) (lf 1409359877)) (lf 1335331) (lf 5436399625) (lf 7584161895)) (node (node (lf 1171471) (lf 116558433779736) (lf 1171471) (lf 1171471)) (lf 8560118009301034107016) (lf 6510223439) (lf 13577312605488510795824)) (node (node (lf 117108257235077) (lf 16107044899) (lf 117108257235077) (lf 117108257235077)) (lf 91882494582086001678942224) (lf 136903762043093) (lf 3227907)) (node (node (lf 981886983952629915) (lf 136353669906516) (lf 981886983952629915) (lf 981886983952629915)) (lf 499765) (lf 15101321375) (lf 3457327))) (node (node (node (lf 1105927) (lf 3441009) (lf 1105927) (lf 1105927)) (lf 88255274378863047984037892) (lf 1794253) (lf 128108608659625)) (node (node (lf 6493974569610265067656) (lf 13087506460) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1417261) (lf 132506252353741) (lf 1859763)) (node (node (lf 47830433718279) (lf 136350717116456) (lf 47830433718279) (lf 47830433718279)) (lf 169328817643556) (lf 16846135515) (lf 3195149)) (node (node (lf 121506840682637) (lf 15772450916) (lf 121506840682637) (lf 121506840682637)) (lf 4228243487) (lf 123709890961617) (lf 3522875))) (node (node (node (lf 13356032135) (lf 3441021) (lf 13356032135) (lf 13356032135)) (lf 25841275035655) (lf 14027432133) (lf 2056427)) (node (node (lf 14161207443) (lf 13087522846) (lf 14161207443) (lf 14161207443)) (lf 15906218125) (lf 1744981) (lf 140754200232120)) (node (node (lf 963857191810515078) (lf 14362001462) (lf 963857191810515078) (lf 963857191810515078)) (lf 846777897163456660) (lf 6510321741) (lf 3408153)) (node (lf 10551960982613777399822) (lf 1630403) (lf 59930430971941) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 1106053) (lf 1106053)) (lf 88521357631633) (lf 6912860231) (lf 131407143526567)) (node (node (lf 756688309476966532) (lf 15771762704) (lf 756688309476966532) (lf 756688309476966532)) (lf 10920940892388331913224) (lf 14027448519) (lf 16175194319)) (node (node (lf 83418980732527781374738436) (lf 14227767331) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8781505959783715618958) (lf 1540282755446259734) (lf 140754267521214)) (node (node (lf 7969822190145161560200) (lf 1597547) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819325107) (lf 53332690001999) (lf 3375401))) (node (node (node (lf 4630683653) (lf 3506533) (lf 4630683653) (lf 4630683653)) (lf 1368227) (lf 1477237857751449668) (lf 7047274537)) (node (node (lf 113809185431687) (lf 126454038577176) (lf 113809185431687) (lf 113809185431687)) (lf 876603) (lf 6510223437) (lf 141303419363537)) (node (node (lf 117110136348821) (lf 98967321215016) (lf 117110136348821) (lf 117110136348821)) (lf 97318390276241) (lf 136903762043033) (lf 3318163)) (node (node (lf 51129237069845) (lf 14362173526) (lf 51129237069845) (lf 51129237069845)) (lf 4094074925) (lf 14967038159) (lf 3391797))) (node (node (node (lf 2617434119) (lf 3539313) (lf 2617434119) (lf 2617434119)) (lf 125905692598437) (lf 1925327) (lf 136905372803301)) (node (node (lf 7674638256168252850312) (lf 125354795368476) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7315267629) (lf 1080987069898670284) (lf 991319)) (node (node (lf 47832447049751) (lf 116560312827956) (lf 47832447049751) (lf 47832447049751)) (lf 1387141674136010772) (lf 14967070875) (lf 3211535)) (node (node (lf 8117414157133615939732) (lf 15772467302) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015844126878) (lf 123709890896033) (lf 3326271))) (node (node (node (lf 1677795335) (lf 3383707) (lf 1677795335) (lf 1677795335)) (lf 88859811084653856798556166) (lf 15906480325) (lf 7584194605)) (node (node (lf 1220629) (lf 125354929586206) (lf 1220629) (lf 1220629)) (lf 4228259887) (lf 186922681532436) (lf 2056379)) (node (node (lf 153933305790484) (lf 876598) (lf 153933305790484) (lf 153933305790484)) (lf 1396149973036613654) (lf 6241820701) (lf 3522841)) (node (lf 122606352326811) (lf 5704884293) (lf 1603338648727093284) (lf 3424585)))) (node (node (node (node (lf 1204359) (lf 3277151) (lf 1204359) (lf 1204359)) (lf 123705863954577) (lf 6912794631) (lf 1071984270166999206)) (node (node (lf 86321394720901) (lf 86871619387416) (lf 86321394720901) (lf 86321394720901)) (lf 101716705222821) (lf 14966972615) (lf 131407143362735)) (node (node (lf 117108257235091) (lf 15033172003) (lf 117108257235091) (lf 117108257235091)) (lf 7583703087) (lf 118211661586583) (lf 17249018097)) (node (node (lf 10404224882845128286226) (lf 16644595832) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16845856923) (lf 12913148743045081579550) (lf 3506473))) (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (lf 29140078370853) (lf 1477237857751449608) (lf 7047258153)) (node (node (lf 113810124955783) (lf 136349643374616) (lf 113810124955783) (lf 113810124955783)) (lf 1532077) (lf 7584096337) (lf 8892402629997261095088)) (node (node (lf 1237015) (lf 116559507521576) (lf 1237015) (lf 1237015)) (lf 1080961229026328744) (lf 136904298930329) (lf 3449251)) (node (node (lf 10478164998020038557708) (lf 125359358771296) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 103916332548268) (lf 8265145767599913156766) (lf 3522869))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (lf 99517413499013) (lf 1679437) (lf 1080992019110461608)) (node (node (lf 1812111379) (lf 131951865233436) (lf 1812111379) (lf 1812111379)) (lf 11879686309) (lf 1080987069898653840) (lf 712759)) (node (node (lf 118207768879251) (lf 126455917625396) (lf 118207768879251) (lf 118207768879251)) (lf 99517816152213) (lf 1810525) (lf 3227925)) (node (node (lf 1302559) (lf 16108052592) (lf 1302559) (lf 1302559)) (lf 21475344444) (lf 8302034753247350751392) (lf 3440961))) (node (node (node (lf 2751537157) (lf 9663963152) (lf 2751537157) (lf 2751537157)) (lf 127004935774343) (lf 15906480269) (lf 132507057823949)) (node (node (lf 29139004465171) (lf 131951999451166) (lf 29139004465171) (lf 29139004465171)) (lf 7449468967) (lf 119311307530437) (lf 25502253116)) (node (node (lf 101715094462613) (lf 14227767363) (lf 101715094462613) (lf 101715094462613)) (lf 136901614182553) (lf 123709890928845) (lf 3440925)) (node (lf 87421577519247) (lf 6778560517) (lf 1062977070778040516) (lf 3162443)))) (node (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (lf 123705863905425) (lf 127007486173319) (lf 1908841)) (node (node (lf 95118293049477) (lf 98966247473176) (lf 95118293049477) (lf 95118293049477)) (lf 8560118009301034123428) (lf 14966972559) (lf 62129856946281)) (node (node (lf 86321931657349) (lf 15435874339) (lf 86321931657349) (lf 86321931657349)) (lf 3288670225) (lf 972895731106496662) (lf 141303889133792)) (node (node (lf 120407194837147) (lf 126458065109076) (lf 120407194837147) (lf 120407194837147)) (lf 499771) (lf 123710025162959) (lf 3244331))) (node (node (node (lf 11074183301) (lf 3260783) (lf 11074183301) (lf 11074183301)) (lf 55528088969221) (lf 876623) (lf 8121032745)) (node (node (lf 10035244958226898321416) (lf 92369446043676) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 1925295) (lf 101553901350691461298487312) (lf 2056419)) (node (node (lf 17044108140551) (lf 126455112319016) (lf 17044108140551) (lf 17044108140551)) (lf 12550824083) (lf 1794139) (lf 3522821)) (node (node (lf 121506572230797) (lf 131956428636256) (lf 121506572230797) (lf 121506572230797)) (lf 4228341815) (lf 193520556818524) (lf 3506487))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (lf 6641602578041397330052) (lf 6241755205) (lf 909419)) (node (node (lf 12013707411) (lf 92369580261406) (lf 12013707411) (lf 12013707411)) (lf 12684992677) (lf 14698602707) (lf 141303956185273)) (node (node (lf 118208171532435) (lf 136351522422836) (lf 118208171532435) (lf 118208171532435)) (lf 846777897163571364) (lf 6241869853) (lf 3211543)) (node (lf 52228882882575) (lf 1597507) (lf 9445746396616225063072) (lf 3547567))) (node (node (node (lf 2751668233) (lf 9664118800) (lf 2751668233) (lf 2751668233)) (lf 1384489) (lf 6376005711) (lf 1080994218401956012)) (node (node (lf 46731190542357) (lf 12080021539) (lf 46731190542357) (lf 46731190542357)) (lf 12819243183) (lf 119311307415701) (lf 17249034479)) (node (node (lf 119309428007061) (lf 15033172035) (lf 119309428007061) (lf 119309428007061)) (lf 136351858360472) (lf 1008927827197329612) (lf 3490079)) (node (lf 122606218043535) (lf 117111747289221) (lf 1062977070777794724) (lf 3342667))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 286725) (lf 286725)) (lf 8191210140627843072142) (lf 1026932878448541828) (lf 131407277777095)) (node (node (lf 92918464454789) (lf 123154966773776) (lf 92918464454789) (lf 92918464454789)) (lf 10920940892388331929636) (lf 7449862223) (lf 16175194343)) (node (node (lf 46732801187861) (lf 1597475) (lf 46732801187861) (lf 46732801187861)) (lf 12819226767) (lf 990910679573102740) (lf 16846282943)) (node (node (lf 7969822190145161576596) (lf 15436636262) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12685107379) (lf 1826911) (lf 3211559))) (node (node (node (lf 4630585349) (lf 3391845) (lf 4630585349) (lf 4630585349)) (lf 303139) (lf 5436383241) (lf 62129454243881)) (node (node (lf 43433863667727) (lf 117657945423896) (lf 43433863667727) (lf 43433863667727)) (lf 385069) (lf 7583965263) (lf 13577312605488242360368)) (node (node (lf 117110136316053) (lf 16107462768) (lf 117110136316053) (lf 117110136316053)) (lf 97318524493969) (lf 119311441764505) (lf 3252619)) (node (node (lf 981886983818403986) (lf 123159664394326) (lf 981886983818403986) (lf 981886983818403986)) (lf 4094009373) (lf 14967070935) (lf 3178801))) (node (node (node (lf 1543577607) (lf 3457393) (lf 1543577607) (lf 1543577607)) (lf 88255274414894044026257412) (lf 1925325) (lf 136905372803303)) (node (node (lf 7674566190327676371080) (lf 116558702215196) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288703013) (lf 123709085556881) (lf 1728691)) (node (node (lf 47832447000599) (lf 12080037940) (lf 47832447000599) (lf 47832447000599)) (lf 169328817643540) (lf 14832853147) (lf 3244301)) (node (node (lf 121508719763613) (lf 131956697071716) (lf 121508719763613) (lf 121508719763613)) (lf 11732412989545260630046) (lf 141302345474265) (lf 3211583))) (node (node (node (lf 7305658333200028598407) (lf 3473789) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 30239321546759) (lf 14832771277) (lf 1941613)) (node (node (lf 12013756563) (lf 116558836432926) (lf 12013756563) (lf 12013756563)) (lf 8707709976289488437388) (lf 51132995510293) (lf 136904768684216)) (node (node (lf 1253401) (lf 15033172022) (lf 1253401) (lf 1253401)) (lf 34638307581975) (lf 53332555702301) (lf 3424537)) (node (lf 10551960982613777367054) (lf 1728707) (lf 59930162274341) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (lf 123705863954589) (lf 5302181895) (lf 127008828350631)) (node (node (lf 9887797121270329483268) (lf 131951059927056) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 101716168335525) (lf 14966989007) (lf 16175194287)) (node (node (lf 83418980840616371454885892) (lf 14228414548) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1450033) (lf 119311441748167) (lf 140754267390142)) (node (node (lf 1269787) (lf 16107044931) (lf 1269787) (lf 1269787)) (lf 12819325083) (lf 53332690001951) (lf 3408169))) (node (node (node (lf 78582687194285503361908741) (lf 3539301) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1466531) (lf 1477224662940811272) (lf 7584161893)) (node (node (lf 96217938927759) (lf 10201423896) (lf 96217938927759) (lf 96217938927759)) (lf 10994736881380318609442) (lf 7583965261) (lf 141303419347121)) (node (node (lf 117110136283269) (lf 11274731560) (lf 117110136283269) (lf 117110136283269)) (lf 132503030833321) (lf 136904298930389) (lf 3326211)) (node (node (lf 51131384569883) (lf 15772336214) (lf 51131384569883) (lf 51131384569883)) (lf 4094074909) (lf 122609976598687) (lf 3424565))) (node (node (node (lf 4764917767) (lf 3252619) (lf 4764917767) (lf 4764917767)) (lf 99517145063557) (lf 1794243) (lf 132506789388457)) (node (node (lf 7674638256168252833928) (lf 126454307012636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7315234853) (lf 1008921229322190992) (lf 991287)) (node (node (lf 84023517438318590189256710) (lf 117659824472116) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103916265447603) (lf 14698569883) (lf 3490065)) (node (node (lf 8117414157133615939724) (lf 131956831289446) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4228358193) (lf 141302345474209) (lf 3350935))) (node (node (node (lf 2751537159) (lf 83572547584016) (lf 2751537159) (lf 2751537159)) (lf 88859811120685952352403462) (lf 13758931085) (lf 7315693645)) (node (node (lf 15944596496403) (lf 126454441230366) (lf 15944596496403) (lf 15944596496403)) (lf 3288719375) (lf 1531274456545656852) (lf 16846119099)) (node (node (lf 1261021641035644936) (lf 1925174) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101716973658265) (lf 123709890978005) (lf 3244315)) (node (lf 88521357582479) (lf 6778626117) (lf 13134568226422339960868) (lf 3457353)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (lf 88521223381137) (lf 98531217821735768159698950) (lf 1044962122311188646)) (node (node (lf 95117487743109) (lf 10200834072) (lf 95117487743109) (lf 95117487743109)) (lf 101716168319113) (lf 16040714439) (lf 16040714415)) (node (node (lf 99516339626131) (lf 15033720928) (lf 99516339626131) (lf 99516339626131)) (lf 3288703017) (lf 122609976533143) (lf 17249018081)) (node (node (lf 10404368998033204142098) (lf 117661971955796) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9224227824150620029082) (lf 123710025195735) (lf 3522857))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (lf 55528357437477) (lf 1477237857751433224) (lf 8121098345)) (node (node (lf 113811198828687) (lf 86871887822876) (lf 113811198828687) (lf 113811198828687)) (lf 1925293) (lf 6510223377) (lf 9445818464107209818288)) (node (node (lf 17044108140563) (lf 117659019165736) (lf 17044108140563) (lf 17044108140563)) (lf 1080961229026328720) (lf 1008925627905638552) (lf 3457285)) (node (node (lf 88521223397525) (lf 126458870415456) (lf 88521223397525) (lf 88521223397525)) (lf 103916332548252) (lf 1843297) (lf 3359031))) (node (node (node (lf 11208302727) (lf 3473785) (lf 11208302727) (lf 11208302727)) (lf 125906229502117) (lf 5436448837) (lf 1117020816129425576)) (node (node (lf 1812127763) (lf 136349911810076) (lf 1812127763) (lf 1812127763)) (lf 12685025453) (lf 14430150867) (lf 2039929)) (node (node (lf 87421443301511) (lf 12080472116) (lf 87421443301511) (lf 87421443301511)) (lf 103916265447589) (lf 53332555817045) (lf 3277077)) (node (node (lf 17044242358287) (lf 16643981419) (lf 17044242358287) (lf 17044242358287)) (lf 175926021685296) (lf 9445746397716005191840) (lf 3473729))) (node (node (node (lf 22541666230281) (lf 10939924496) (lf 22541666230281) (lf 22541666230281)) (lf 127005338427527) (lf 8707854109071898083468) (lf 132507057823917)) (node (node (lf 46732801122323) (lf 136350046027806) (lf 46732801122323) (lf 46732801122323)) (lf 7449600047) (lf 119311307530389) (lf 25502122044)) (node (node (lf 101715631349911) (lf 14228676692) (lf 101715631349911) (lf 101715631349911)) (lf 101716906541208) (lf 123709890928797) (lf 3490077)) (node (lf 105014032031895) (lf 55531042021381) (lf 1062977070778040484) (lf 3195211)))) (node (node (node (node (lf 873787397950718084) (lf 3473761) (lf 873787397950718084) (lf 873787397950718084)) (lf 725166411895472272) (lf 127008023044231) (lf 62129454243941)) (node (node (lf 112710479093893) (lf 10200989720) (lf 112710479093893) (lf 112710479093893)) (lf 8560081976655523119240) (lf 16040714383) (lf 62129722695761)) (node (node (lf 99516339658901) (lf 15436374118) (lf 99516339658901) (lf 99516339658901)) (lf 7583703081) (lf 999917878962077846) (lf 3162371)) (node (node (lf 102814874558611) (lf 14227955796) (lf 102814874558611) (lf 102814874558611)) (lf 4094124085) (lf 15101321431) (lf 3260715))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (lf 55528894341157) (lf 12175328519692063703106) (lf 108807751488355205487820840)) (node (node (lf 10035389090457605750792) (lf 98966515908636) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1532067) (lf 132506252353743) (lf 2056403)) (node (node (lf 30238650343447) (lf 11275165736) (lf 30238650343447) (lf 30238650343447)) (lf 837768498751226002) (lf 6376104027) (lf 3547567)) (node (node (lf 121508719730843) (lf 136354475212896) (lf 121508719730843) (lf 121508719730843)) (lf 4228341791) (lf 1585320401457348688) (lf 3522871))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (lf 8412490009117514285188) (lf 7315497029) (lf 1941739)) (node (node (lf 14161191059) (lf 98966650126366) (lf 14161191059) (lf 14161191059)) (lf 11611185293) (lf 14430134419) (lf 141303956054201)) (node (node (lf 118208171532423) (lf 548918) (lf 118208171532423) (lf 118208171532423)) (lf 846777897163571348) (lf 53332555767885) (lf 3277079)) (node (lf 52231030431767) (lf 565315) (lf 15504023779) (lf 3227973))) (node (node (node (lf 84122371432583) (lf 9664225296) (lf 84122371432583) (lf 84122371432583)) (lf 26940786663461) (lf 7449747535) (lf 1067481769849749676)) (node (node (lf 29138736029701) (lf 12080930868) (lf 29138736029701) (lf 29138736029701)) (lf 11879702671) (lf 990910679573217476) (lf 17249034463)) (node (node (lf 119309428072601) (lf 15033983072) (lf 119309428072601) (lf 119309428072601)) (lf 4094124059) (lf 1008927827197329564) (lf 3522847)) (node (lf 7010483411371519295630) (lf 125907840311429) (lf 1892455) (lf 3359055))))) (node (node (node (node (node (lf 286739) (lf 3473749) (lf 286739) (lf 286739)) (lf 8191210140077751713934) (lf 1630279) (lf 128108608413863)) (node (node (lf 92919001325701) (lf 125353990062096) (lf 92919001325701) (lf 92919001325701)) (lf 10920940888539839889416) (lf 7449731087) (lf 132507192058063)) (node (node (lf 46732801122309) (lf 1335363) (lf 46732801122309) (lf 46732801122309)) (lf 16040583343) (lf 1761367) (lf 16846151871)) (node (node (lf 7969822186296669536392) (lf 876611) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12685107355) (lf 53332690034775) (lf 3227943))) (node (node (node (lf 2483134469) (lf 3424613) (lf 2483134469) (lf 2483134469)) (lf 319523) (lf 7046995977) (lf 8121032807)) (node (node (lf 9961593105863934074886) (lf 123155503644696) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 368675) (lf 5436465169) (lf 13577312604388730732592)) (node (node (lf 99516339626117) (lf 16643981347) (lf 99516339626117) (lf 99516339626117)) (lf 132503030849705) (lf 136904298930391) (lf 3260675)) (node (node (lf 981886983952621714) (lf 125358687682646) (lf 981886983952621714) (lf 981886983952621714)) (lf 499757) (lf 122610245099679) (lf 3211569))) (node (node (node (lf 1543626759) (lf 3482023) (lf 1543626759) (lf 1543626759)) (lf 99517413531813) (lf 1695939) (lf 132506789404841)) (node (node (lf 7674638247921714299016) (lf 117658213859356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094042157) (lf 132505178579089) (lf 137454121795762)) (node (node (lf 30238650327059) (lf 12080144436) (lf 30238650327059) (lf 30238650327059)) (lf 169328347742228) (lf 14967070931) (lf 3260685)) (node (node (lf 6936696433977169445004) (lf 136354743648356) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12819325087) (lf 123709890961569) (lf 3244351))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (lf 56628540153895) (lf 15906513101) (lf 7584194661)) (node (node (lf 14161240211) (lf 117658348077086) (lf 14161240211) (lf 14161240211)) (lf 1433647) (lf 186923151433796) (lf 1153058409375531192)) (node (node (lf 13745439023113) (lf 15301640246) (lf 13745439023113) (lf 13745439023113)) (lf 4228309031) (lf 6510321693) (lf 3473689)) (node (lf 88521357615255) (lf 1859779) (lf 1603340847951945796) (lf 3375433)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (lf 88521357598865) (lf 6912925767) (lf 131407143297191)) (node (node (lf 9887797121271134814221) (lf 136349106503696) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 101716705222823) (lf 16040730831) (lf 16040911055)) (node (node (lf 86321931657363) (lf 14362001443) (lf 86321931657363) (lf 86321931657363)) (lf 3288719401) (lf 122610110881991) (lf 140753462083774)) (node (node (lf 32437673631771) (lf 16107724912) (lf 32437673631771) (lf 32437673631771)) (lf 16845889723) (lf 53332689936415) (lf 3424553))) (node (node (node (lf 9463472261) (lf 3359079) (lf 9463472261) (lf 9463472261)) (lf 1859747) (lf 12101532530699875680264) (lf 62129454227497)) (node (node (lf 113810124972175) (lf 15771828248) (lf 113810124972175) (lf 113810124972175)) (lf 1433773) (lf 5436448785) (lf 9445818464107210014928)) (node (node (lf 6641530511650192507012) (lf 11274838056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030833297) (lf 123709622493337) (lf 3350935)) (node (node (lf 51131384569877) (lf 131955757547606) (lf 51131384569877) (lf 51131384569877)) (lf 103916399665309) (lf 14967038111) (lf 3473717))) (node (node (node (lf 4765048839) (lf 3408249) (lf 4765048839) (lf 4765048839)) (lf 125906229469349) (lf 1925339) (lf 136904835899561)) (node (node (lf 1204243) (lf 10469859356) (lf 1204243) (lf 1204243)) (lf 7315365933) (lf 1080978823360118928) (lf 843863)) (node (node (lf 84023517546408279781031942) (lf 123157382692916) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101716973740197) (lf 16846119067) (lf 3522833)) (node (node (lf 8117414155484147122316) (lf 136354877866086) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 175926021685296) (lf 141302345441441) (lf 3375425))) (node (node (node (lf 22541666164741) (lf 85771570872336) (lf 22541666164741) (lf 22541666164741)) (lf 96218610196615) (lf 15906611405) (lf 7315693613)) (node (node (lf 29138736029715) (lf 10604077086) (lf 29138736029715) (lf 29138736029715)) (lf 4228243495) (lf 1531274456545656852) (lf 7315628093)) (node (node (lf 153933305790472) (lf 16107044918) (lf 153933305790472) (lf 153933305790472)) (lf 136901614280873) (lf 123709890977949) (lf 3293467)) (node (lf 105014166282391) (lf 6778691653) (lf 128108474179749) (lf 3490121)))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (lf 123705863938201) (lf 127008023109831) (lf 1071984270166769830)) (node (node (lf 95118293082253) (lf 10939990040) (lf 95118293082253) (lf 95118293082253)) (lf 128104447385737) (lf 13893165199) (lf 8855513644349823500462)) (node (node (lf 117108525670547) (lf 15301640227) (lf 117108525670547) (lf 117108525670547)) (lf 3288702993) (lf 999917878962176198) (lf 17248952545)) (node (node (lf 87421711769747) (lf 123159530176596) (lf 87421711769747) (lf 87421711769747)) (lf 1548349) (lf 15101321435) (lf 3162411))) (node (node (node (lf 11074117765) (lf 3342701) (lf 11074117765) (lf 11074117765)) (lf 29139809902597) (lf 745549) (lf 66528037642281)) (node (node (lf 927837190414786694) (lf 10469269532) (lf 927837190414786694) (lf 927837190414786694)) (lf 1433763) (lf 7583965201) (lf 9445818464106941382832)) (node (node (lf 30238247673875) (lf 123156577386536) (lf 30238247673875) (lf 30238247673875)) (lf 12550840499) (lf 1117015867454570648) (lf 3482023)) (node (node (lf 121506840682651) (lf 15033262176) (lf 121506840682651) (lf 121506840682651)) (lf 103916332482716) (lf 53332690051153) (lf 3408183))) (node (node (node (lf 13355786375) (lf 3506553) (lf 13355786375) (lf 13355786375)) (lf 125905692565637) (lf 6241787981) (lf 1117024664621465768)) (node (node (lf 10134659219) (lf 10603487262) (lf 10134659219) (lf 10134659219)) (lf 11879686285) (lf 14698586323) (lf 25233924200)) (node (node (lf 118208171548823) (lf 15772057652) (lf 118208171548823) (lf 118208171548823)) (lf 103916265447573) (lf 6510321755) (lf 3293461)) (node (node (lf 34636696870935) (lf 16644923512) (lf 34636696870935) (lf 34636696870935)) (lf 21475344432) (lf 9445746397716005126304) (lf 3506497))) (node (node (node (lf 1677860873) (lf 92368640737296) (lf 1677860873) (lf 1677860873)) (lf 783718705347707014) (lf 1695823) (lf 132507057627309)) (node (node (lf 15944596496389) (lf 11274616867) (lf 15944596496389) (lf 15944596496389)) (lf 91277957943850287122137102) (lf 121510330785989) (lf 208914457788476)) (node (node (lf 101715094462601) (lf 14362001475) (lf 101715094462601) (lf 101715094462601)) (lf 136351858458792) (lf 123709890863261) (lf 3522845)) (node (lf 105014032031887) (lf 97926681115943859833552900) (lf 1044961022799544484) (lf 3244363)))) (node (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (lf 1008894837821505688) (lf 963883583311200390) (lf 7047274597)) (node (node (lf 112711552835717) (lf 10201096216) (lf 112711552835717) (lf 112711552835717)) (lf 8560118005452542083208) (lf 8781650092566125265038) (lf 13577312605488510992464)) (node (node (lf 117108525703317) (lf 1335403) (lf 117108525703317) (lf 117108525703317)) (lf 62125695639569) (lf 999917328870719638) (lf 3187075)) (node (node (lf 120407060603027) (lf 15772319828) (lf 120407060603027) (lf 120407060603027)) (lf 4094074925) (lf 123710025162911) (lf 3309867))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (lf 55528894275589) (lf 1695949) (lf 132506789404901)) (node (node (lf 10035389090457605734408) (lf 10469425180) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1925307) (lf 123709085573265) (lf 2056371)) (node (node (lf 47830836387863) (lf 15771959336) (lf 47830836387863) (lf 47830836387863)) (lf 1482805) (lf 1558297154291458074) (lf 3383707)) (node (node (lf 88521223348365) (lf 126459138850916) (lf 88521223348365) (lf 88521223348365)) (lf 4228309039) (lf 193520556818512) (lf 3359035))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (lf 1368103) (lf 7315628109) (lf 1958123)) (node (node (lf 10403111059) (lf 10603642910) (lf 10403111059) (lf 10403111059)) (lf 15906218149) (lf 14698569875) (lf 140754200363224)) (node (node (lf 711652314142883974) (lf 1597494) (lf 711652314142883974) (lf 711652314142883974)) (lf 828761849185206420) (lf 6510321749) (lf 3293463)) (node (lf 10551816850382935736334) (lf 581699) (lf 8634112179769926238370) (lf 3342661))) (node (node (node (lf 92918464454791) (lf 13087408144) (lf 92918464454791) (lf 92918464454791)) (lf 26940786663433) (lf 5436465167) (lf 1957999)) (node (node (lf 46730922074117) (lf 442403) (lf 46730922074117) (lf 46730922074117)) (lf 12819226791) (lf 990910679573217428) (lf 17248936159)) (node (node (lf 119309428007049) (lf 15301640259) (lf 119309428007049) (lf 119309428007049)) (lf 4228341787) (lf 1008927827197264028) (lf 3178789)) (node (lf 8191075032088930599054) (lf 125908377182341) (lf 61029808136231) (lf 3211601))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490133) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88521357631641) (lf 5839118407) (lf 131407143526599)) (node (node (lf 92919001391241) (lf 126453501706256) (lf 92919001391241) (lf 92919001391241)) (lf 10920940892388331929608) (lf 100949364644900102929432590) (lf 132507192058031)) (node (node (lf 83417800140907063963435012) (lf 1597603) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040452239) (lf 52232641372183) (lf 140754267521246)) (node (node (lf 7969822190145161576584) (lf 1925187) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16845873339) (lf 53332690034719) (lf 3309863))) (node (node (node (lf 2483200005) (lf 3457381) (lf 2483200005) (lf 2483200005)) (lf 1351843) (lf 7047094281) (lf 66527500754985)) (node (node (lf 87420906365063) (lf 125354526933016) (lf 87420906365063) (lf 87420906365063)) (lf 483373) (lf 62128917192783) (lf 141303419363565)) (node (node (lf 117108525670533) (lf 16644333688) (lf 117108525670533) (lf 117108525670533)) (lf 132503030849681) (lf 123709622509721) (lf 3293443)) (node (node (lf 1286173) (lf 126458199326806) (lf 1286173) (lf 1286173)) (lf 499741) (lf 14967070879) (lf 3375413))) (node (node (node (lf 2617368583) (lf 3506545) (lf 2617368583) (lf 2617368583)) (lf 95119098552453) (lf 1794255) (lf 136904835915945)) (node (node (lf 7674638256168252850316) (lf 123155772080156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288702989) (lf 132506252353681) (lf 991335)) (node (node (lf 30238650327047) (lf 13087703092) (lf 30238650327047) (lf 30238650327047)) (lf 1387141674136010772) (lf 16846151899) (lf 3326221)) (node (node (lf 8117288054694580748428) (lf 15435915366) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12819226783) (lf 141302345474257) (lf 3277119))) (node (node (node (lf 22541666164743) (lf 3539325) (lf 22541666164743) (lf 22541666164743)) (lf 56627600613383) (lf 14832738501) (lf 7584194637)) (node (node (lf 7748434236364146507923) (lf 123155906297886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288719399) (lf 186923151433748) (lf 2056411)) (node (node (lf 1261021641035644936) (lf 15435874358) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4228309015) (lf 6241820749) (lf 3490073)) (node (lf 105014166282395) (lf 1613893) (lf 1603340847951945764) (lf 3408201)))) (node (node (node (node (lf 1597573) (lf 3211615) (lf 1597573) (lf 1597573)) (lf 123705863954585) (lf 5839052807) (lf 1071984270166999238)) (node (node (lf 9887797121271134789636) (lf 85772107743256) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 101716168335497) (lf 14027448463) (lf 16040911023)) (node (node (lf 99516071190675) (lf 14362632278) (lf 99516071190675) (lf 99516071190675)) (lf 3288719377) (lf 119311441649815) (lf 137454927200446)) (node (node (lf 50029859676187) (lf 16643981379) (lf 50029859676187) (lf 50029859676187)) (lf 12550824091) (lf 12913153249393756520478) (lf 3457321))) (node (node (node (lf 10000343173) (lf 3342697) (lf 10000343173) (lf 10000343173)) (lf 1351717) (lf 1477237857080344584) (lf 8121032805)) (node (node (lf 96217938911367) (lf 131951596797976) (lf 96217938911367) (lf 96217938911367)) (lf 1417379) (lf 62128917192781) (lf 9445818464107210014896)) (node (node (lf 7822230218758660702340) (lf 13087604776) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 132503030800529) (lf 136903762026649) (lf 3416479)) (node (node (lf 10478164998020038606868) (lf 136353804124246) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 103915996946589) (lf 14966972575) (lf 3506485))) (node (node (node (lf 9597689991) (lf 3424633) (lf 9597689991) (lf 9597689991)) (lf 125905424130181) (lf 1053962173398220994) (lf 136905372803241)) (node (node (lf 1543675923) (lf 15771861020) (lf 1543675923) (lf 1543675923)) (lf 7315234829) (lf 1080987069898670224) (lf 843831)) (node (node (lf 87421443301523) (lf 125356405981236) (lf 87421443301523) (lf 87421443301523)) (lf 101716973740181) (lf 9224371956933029675162) (lf 3178773)) (node (node (lf 8117414157133615890572) (lf 16107044971) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 175926021685296) (lf 9445746397716005191888) (lf 3408193))) (node (node (node (lf 1677795333) (lf 86871082516496) (lf 1677795333) (lf 1677795333)) (lf 127005338443943) (lf 14832738445) (lf 110016382146554406048989228)) (node (node (lf 46730922074131) (lf 15771877406) (lf 46730922074131) (lf 46730922074131)) (lf 3154436111) (lf 121510599237843) (lf 25502253148)) (node (node (lf 153933305774088) (lf 16643981366) (lf 153933305774088) (lf 153933305774088)) (lf 136901614280857) (lf 121510733455517) (lf 3326235)) (node (lf 122606352326807) (lf 5704818693) (lf 130307497435301) (lf 3539273)))) (node (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (lf 123705863938193) (lf 118211393151111) (lf 1071983720075411622)) (node (node (lf 112710479126669) (lf 92369177608216) (lf 112710479126669) (lf 112710479126669)) (lf 6789194545579406164104) (lf 16040845519) (lf 1974385)) (node (node (lf 117110136283283) (lf 15302156388) (lf 117110136283283) (lf 117110136283283)) (lf 7583703085) (lf 999917878962176150) (lf 141303956250849)) (node (node (lf 102815008792731) (lf 125358553464916) (lf 102815008792731) (lf 102815008792731)) (lf 4094124085) (lf 123710025195679) (lf 3195179))) (node (node (node (lf 13221601413) (lf 3211631) (lf 13221601413) (lf 13221601413)) (lf 55528894308389) (lf 745551) (lf 7584161833)) (node (node (lf 927837191354310790) (lf 10940022812) (lf 927837191354310790) (lf 927837191354310790)) (lf 1532079) (lf 62128917192721) (lf 9445818463007429755056)) (node (node (lf 47830433718291) (lf 125355600674856) (lf 47830433718291) (lf 47830433718291)) (lf 12148170899) (lf 1117015867454554264) (lf 3514795)) (node (node (lf 86322065875085) (lf 15772418144) (lf 86322065875085) (lf 86322065875085)) (lf 1564735) (lf 1585320401457348688) (lf 3473719))) (node (node (node (lf 10134610055) (lf 3539321) (lf 10134610055) (lf 10134610055)) (lf 125906229436549) (lf 7315529805) (lf 893035)) (node (node (lf 10403094675) (lf 10940039198) (lf 10403094675) (lf 10403094675)) (lf 15906250925) (lf 14295916691) (lf 141303956185305)) (node (node (lf 118207768879239) (lf 131953475846196) (lf 118207768879239) (lf 118207768879239)) (lf 101716973625493) (lf 6241869909) (lf 3326229)) (node (node (lf 52228882915351) (lf 136355548954736) (lf 52228882915351) (lf 52228882915351)) (lf 21475328048) (lf 9445746397715736690848) (lf 3522881))) (node (node (node (lf 2751602697) (lf 98965710602256) (lf 2751602697) (lf 2751602697)) (lf 1035923583015338118) (lf 5436465223) (lf 130307497500845)) (node (node (lf 29139004497941) (lf 11275624488) (lf 29139004497941) (lf 29139004497941)) (lf 11879702695) (lf 121510599237829) (lf 208914457788476)) (node (node (lf 101715631349909) (lf 14362894422) (lf 101715631349909) (lf 101715631349909)) (lf 136351858458776) (lf 121510330736797) (lf 3359007)) (node (lf 105014031999119) (lf 125908377247941) (lf 1062975421309026468) (lf 3293515)))) (node (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (lf 1008894837821505680) (lf 1035941177349128326) (lf 57731273498665)) (node (node (lf 112711552966797) (lf 13087473688) (lf 112711552966797) (lf 112711552966797)) (lf 8560118009301034123400) (lf 1712209) (lf 13577312605488510992432)) (node (node (lf 99516071190661) (lf 1925283) (lf 99516071190661) (lf 99516071190661)) (lf 7583703057) (lf 123709622509781) (lf 3195139)) (node (node (lf 120409073885339) (lf 131955623329876) (lf 120409073885339) (lf 120409073885339)) (lf 4094074909) (lf 15101321423) (lf 3326251))) (node (node (node (lf 7231862348606289805445) (lf 3408241) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88253503491431971867082756) (lf 1679555) (lf 136904835916005)) (node (node (lf 97316510998665) (lf 10469531676) (lf 97316510998665) (lf 97316510998665)) (lf 1053944579064430754) (lf 132505178595473) (lf 1859795)) (node (node (lf 30238247673863) (lf 131952670539816) (lf 30238247673863) (lf 30238247673863)) (lf 33538661720085) (lf 14967087323) (lf 3178765)) (node (node (lf 103914654638221) (lf 15301697636) (lf 103914654638221) (lf 103914654638221)) (lf 4228309023) (lf 193520556802128) (lf 3391803))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (lf 30239724216359) (lf 7315496973) (lf 1925347)) (node (node (lf 12013723795) (lf 10603749406) (lf 12013723795) (lf 12013723795)) (lf 15906349229) (lf 8043744303020015894674) (lf 140754200363192)) (node (node (lf 963853893275631750) (lf 14227767350) (lf 963853893275631750) (lf 963853893275631750)) (lf 846776247694688404) (lf 53332555767837) (lf 3375385)) (node (lf 10551960982613777399830) (lf 1614019) (lf 1876069) (lf 3211591))) (node (node (node (lf 92919001325703) (lf 116557896908816) (lf 92919001325703) (lf 92919001325703)) (lf 26940786647049) (lf 6375989319) (lf 62129856897071)) (node (node (lf 46732801155093) (lf 1335350) (lf 46732801155093) (lf 46732801155093)) (lf 11745419407) (lf 972894631594852500) (lf 17248936127)) (node (node (lf 6789122479188201341064) (lf 15302418532) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1414164371881811994) (lf 995415378645057692) (lf 3227941)) (node (lf 8191210140627843104918) (lf 1026937276964839618) (lf 13208364209916567142438) (lf 3342673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20624ecc3bf07a1 0x27763b189db90a2 0x49412883af06c1 0x2786125836093bf) (w 0xb6c0e249e3824a 0x218437749e585b2 0x27a641289e78e62 0x19941f6862b0bd6)) (q (w 0x27b642f882293d7 0x1d7c39e880b0a11 0x27c62c589ef82da 0xd0a4f9c58b0a11) (w 0x16a428a49f581fe 0x27e6434880a93ef 0x1d7c4fdc8690f65 0x27fe42f885c93fb))) (q (q (w 0x280e3778a01902e 0x119c0e64a058b72 0x1b40034a0788d6 0xc1c05a4a0980ce) (w 0x283635d87069417 0x71c0e783850349 0x223418c8940941f 0x6a508c07b00fe)) (q (w 0x13ec27e803b022a 0x28560aa85169427 0x285e087811f0035 0x28660a781530035) (w 0x1bbc50dc9ff107d 0x3dc1a14a1d8d3a 0x4f44f94a1f873e 0x288609184fc93e7)))) (q (q (q (w 0x288e3d588510ee1 0x1fca512c85f0f9d 0x10ec3a48a2790b6 0x28a643488148e93) (w 0x28ae1b5836f1281 0x1e5a516c8510f55 0x16b428b4a2f90b6 0x236c4a484d31463)) (q (w 0x217c4004a339296 0x202a51bc817146b 0x207c40e4a299452 0x16f451dc7d51473) (w 0x28fe51287a8947b 0x1cbc520c7a90689 0x291642888029487 0x1dc60d884eb0ee2))) (q (q (w 0x205a523c59d0a2d 0xdc44ac4a4990be 0x18a515ca2b1252 0x27ec3e6406384e2) (w 0x293612282be9497 0x293e45d81231185 0x5fa0a5c7590295 0x48c4af4a51840e)) (q (w 0x1ca43ae4a539286 0x1dce39b87728ebb 0x10ec3ce88130fed 0x1a2c15f4a558556) (w 0xcdc1ad4a578cba 0x296e08b801a94b3 0x1e7e155872d0f3d 0x16fa52ec4d309f9))))) (q (q (q (q (w 0x16b450a4a5f902e 0x29861038180942b 0x293c08d811d1291 0x15bc2bb844e949f) (w 0x299651d83d494c7 0xdac4954a678b7a 0x217c3d44a699286 0x249c4c8801a94d7)) (q (w 0x29b640f87ae9323 0x13a41a28a6f900e 0x209c422880494e3 0x29d651b85be94e7) (w 0x29de397880109d1 0x13b253cca3f07ad 0x207c4034a7b94ea 0x29fe1b686de94fb))) (q (q (w 0x2a0610a820711cd 0x1f44427c851109d 0x2a162ce851a9507 0xaaa416c8691059) (w 0xb04394879d8f3a 0x83c2d085d68e53 0x24d41b889ba950f 0x2a2e138829e9513)) (q (w 0x2a3629f8467089d 0x67626e819d0a9d 0x2a3e0ab81510035 0x6a548c11b0311) (w 0x238a470c8d711c2 0x2a4e4b9890b1432 0x1c3a54ac2dd0d5d 0x28b44304a978712)))) (q (q (q (w 0x1bcc54cc343145b 0x3dc2b283ab1537 0x284e5318a12953b 0x1bca531c85110c1) (w 0x2a861a48a9f945a 0x1bda52dc12b14b5 0x26b42b28aa38cca 0x1eac39888610e22)) (q (w 0x15043874aa58686 0x484088801a954f 0x26941cf8aa49553 0xe408c85f5118a) (w 0x3a41b7894b0076 0x2aae51f8342954b 0x23941cf8aad93b2 0x35c08681fb118a))) (q (q (w 0x5c40bb8aa50036 0xdbc4a5896101d2 0xdc413a82fd05fe 0x1c444d641fb8452) (w 0x2692552c3d70636 0x2a7c1a04aaf8be6 0x20fc3524a9f8742 0x15443794ab18cca)) (q (w 0xfe42a0857c9567 0x2ad627f84fd1426 0x2a3627f8a8d09f9 0x17cc4cb4aa99552) (w 0x4ac55a870e956f 0xf8428981590036 0x292c1b44ab989a6 0x134c55485169497)))))) (q (q (q (q (q (w 0x2af635d870e9577 0x2a3a55fc5ad142a 0x2b062698171156a 0x2b0e44d836f1285) (w 0x2b1608c810d0035 0x198c33285f3114d 0x56455a801a958f 0x160c07485170e1e)) (q (w 0x16ec1a183b71122 0x205c3d583d113b2 0x218439787310f9e 0x12c456386f710ba) (w 0xe7c38888af0aca 0xa2c447889b1132 0x22b444b8a1306da 0x1b8c26982290b66))) (q (q (w 0x2896512885c9593 0x2b3637b8acb87a2 0x2b3e3d4885f0f15 0xc6c31683410506) (w 0x28b41a04ad1846e 0x2b4e08c8188945b 0x2b563c688510fa1 0xf5a56bc4690cf1)) (q (w 0x1bac3624ad99556 0x2b6e368889a8dd7 0x13f437980e91531 0x2b7e13c837295bb) (w 0x2b6c45184151592 0x182c306806107c2 0x2b2630286dd0dc6 0xa0c352822f158d)))) (q (q (q (w 0x2b86258831b0c6e 0x228a571c711115d 0x289c41b4ae595b6 0x134c50948378876) (w 0x18411483e1083a 0x2ba61f3842895cf 0x1cd43c6884315c1 0x1f443e98aeb8e62)) (q (w 0x1bbc2a884fa95db 0x21743f4842907ce 0x8bc3978731158e 0x2b84141883f1082) (w 0x2b8631b831b0962 0x2b1c1f3835709fd 0x21043f686a50852 0x1e343c887310e6e))) (q (q (w 0x124438786bb15c2 0x18dc18d84b1080a 0xe9c1eb4ac7915e 0x2b1c573888f15c3) (w 0x1c44457831b15da 0x225c36e88ad04ba 0x1b8c1b6827505fa 0x181456480610452)) (q (w 0x1fa2563c60b0c1a 0x2bb640c8ac990a2 0x2bc62de8aef8862 0x1c82579c07710d5) (w 0x1c3cc8af59096 0x17d416e867895ef 0xb741504af98be2 0x73257dc67905ae))))) (q (q (q (q (w 0x21443c64afd8336 0x1402580c84115ff 0x2bd43fa4b038aa2 0x1bc257ac43b000e) (w 0x280c2db4b058cc6 0x2c1e35e870e9407 0x1cbc584c85d0de5 0x2c362b283a71617)) (q (w 0x16fc587ca010de5 0x2936526835c9623 0xd02589c3fd15f1 0x21743784b158742) (w 0x14845724b178e5e 0xe843794ac7958e 0x200c398886115cb 0x139258cc3ed09ca))) (q (q (w 0x2c761f38b1b94ea 0x22842ae88ad15f2 0x200442f87e6963f 0x2c8e27284291643) (w 0x2c7c45383ed0c56 0x157438888af0962 0x107421e84051142 0x181403083e10a0a)) (q (w 0x139258fcac70c16 0xcd415f4b25946e 0x2ca611b85e8964f 0x1fc2395c72d0e55) (w 0x1cb621d873f10b2 0x17d416b86ab15ad 0xdb412685f30542 0xcec37386c48d57)))) (q (q (q (w 0x100400586790562 0x1aac2278af909b2 0xce437486c48e7f 0x2cae00d850b15af) (w 0x17d4145824f0dc6 0x1cfc33b8469057e 0x2cb6030822907c2 0x93c3718b2b057d)) (q (w 0x17cc595c28b0492 0x8a41f08711165a 0x2b8a596c8ad00c2 0x2cb659688a70c56) (w 0x2cbe397880109c9 0x1942158b318fce 0x22842ae8405165a 0x229c59585f4965b))) (q (q (w 0x2cb4595c3e707da 0x22b4030822907c2 0xf845954b2d9142 0x2c8c45680610452) (w 0x2cb4450855d080a 0x2c8c2588ae29647 0x1054305860504de 0x206a571cac71146)) (q (w 0x12c42df881915d6 0x182c302825d115e 0x1c4456388a10aba 0x2b8e58f8ae3112e) (w 0x278c00d811314b1 0x2bae11b828294b3 0x229a58fc23713d5 0x40c2734b238bea))))))) (q (q (q (q (q (q (w 0xfb45914b2b8abe 0x1ea2591c4e507ce 0x28042df4a499492 0x1392599c6ef165b) (w 0x2cd643087311006 0x18c42f44b378de6 0x200c5914b39846e 0x2c8e37988610e62)) (q (w 0x2c8a59dc6d11145 0xdb414588990742 0x2b1c450855d0c16 0x2b1e57186050dbe) (w 0xbf4386850d1675 0x184114889b04ea 0x181436e860d158e 0x28ec1e84ac795c6))) (q (q (w 0x252a591c5b915c7 0x2cfe4a18b3d8da2 0x16e25a0c3a113e9 0x1ebc5a04b43946e) (w 0x139c5a2c8070e6e 0x2d0a5a3c0ff0aba 0xe841a14b438aba 0x201c39b87af1693)) (q (w 0x3fc5a6c4e71697 0x29265248342969f 0x2d464b2866512d9 0x16cc36e850d0a65) (w 0x1bca5a9c4e10c0a 0x255c1d08b559596 0x28fc1e84b578aba 0xe845adc34316b3)))) (q (q (q (w 0x16fa5aec94f01fe 0x1cbc40b8b5f8962 0x17cc5ae4b6190ba 0x2d8437786630cca) (w 0x19d42274b5d8aba 0xf8435a86af0912 0x2d96368894296c7 0xa345b18b5d16ad)) (q (w 0x9d415f836d0516 0x1ba41db82fd0dbe 0x1c1c38686610dce 0x1814030822916a6) (w 0x2d4e563860b0c1a 0xe845abcb0f0b71 0x1ad416b86ac96bb 0x27cc51485b896cf))) (q (q (w 0x2dae28686dc96d3 0x148436e4b6d8e1a 0x198c3328ab696df 0x1f3c397885d0de2) (w 0x2dbc4a483a107a2 0xbf413a836d0516 0x8a436f8b6d076e 0x19945574b7180c2)) (q (w 0x21743788aaf8cc6 0xe841e887cf0e5e 0x9d41b6828b1296 0x124438683b705fa) (w 0xf845b886df083a 0x2d425b8c0610452 0x1bc433185f30da2 0xf443e7872f10ba))))) (q (q (q (q (w 0x2dd65b28b738742 0xbf413a836d0516 0x1074248870d076e 0x1a5c030822907c2) (w 0x2dc636f8b710a0a 0x2dc25bbc6d112bd 0x2dc6302860d0c16 0xbf41e483890d89)) (q (w 0x1ab45b3867a96f3 0x16c42a28b7896f7 0xf222a2c7070922 0x151617e85450dd2) (w 0xa345b18b7312ad 0xafc36f836d0516 0x8a413a86610dce 0x2d8c15f4b7380c2))) (q (q (w 0x2df6248841c96f3 0xf145b98b7f8e0e 0xf841db82fd0a8a 0x151628280610b66) (w 0x2dce17b828d04e9 0x15145c0cb7d0e19 0x1814282806107c2 0x2d4c5b8860b0c1a)) (q (w 0x1ba41468b788a8b 0x267c38382750dce 0x2dbc28682fd133a 0x2de6030822916da) (w 0xbdc5c1c6e9057d 0x124435a8b670e0e 0x26ac4d6841d0912 0x151436f86dd16f2)))) (q (q (q (w 0x8a41f08b5316e2 0x1516306860500c2 0xf5c5a9ca250de1 0xa341984b718742) (w 0x1e4418d828696f3 0x12c421887ed0e6e 0x2e1e03c8b858c6e 0x27c25c4c6690de1)) (q (w 0x27fc3b049f1827a 0x207c3f64b8b8dee 0x2ada5c7c791171b 0x1ea41a0822f046e) (w 0xf5c33187cf0e5e 0x1da255bc3a116e2 0x2e4e0b78b918e76 0x2e5618d866516e1))) (q (q (w 0x13925cbc13102d9 0x3e445d4b9987da 0x2e7652288609737 0x139a5cfc6ef09da) (w 0x1bcc5d0c86514fa 0x2d362ae8b4c9747 0x2e963918721000d 0x10aa5d3c3a11535)) (q (w 0x2b1a5d4c4ed1642 0x19944d24bab968e 0x19942f889a4975b 0x119433d4baf8cc6) (w 0x5ba5d8c6af0d6a 0x18c42174bb380f2 0x2ede3b0816e976b 0x2cce25886651665)))))) (q (q (q (q (q (w 0x1e43188b31085d 0x2eee33186ee9773 0x65c0ff4bbd8be6 0x2ebe5d789ac977f) (w 0x9625e0c4d90dd5 0x1e45da4bc3807a 0x2f161f6894e976b 0x25925e3c13102d1)) (q (w 0x116c3774bc987da 0x2f3607484ec9797 0x1e362df89db0f19 0x1eea3c9c73b0f25) (w 0x2bb421547bb8e76 0xcdc00d49db8b7e 0x2f461ad89e3179f 0x10c25e9c26f057d))) (q (q (w 0x1e45eac4b10c6e 0x2f6607f834497af 0xaaa3d8c73b0f61 0x11a42004af795ee) (w 0x1aac2f985f50066 0x2bb42df4bdb849a 0x12cc3c6828097bb 0x1e45c2888b0632)) (q (w 0x12c403a89da8f1b 0x3143c6893f10ea 0x1c4415f82ff05ee 0x118423586c50dd2) (w 0x22426d83370886 0x934129801b0802 0x17cc1f3803d045e 0x8a420283e10be2)))) (q (q (q (w 0x24fa5efc06104ba 0x3143c685bf0962 0x11c423282ff05ee 0x1c443748679057e) (w 0x205c32d825d0452 0x1b14377885d0e5e 0x6c04484db066e 0xf84117825304ae)) (q (w 0x198c0308229080a 0x276e25989da97c3 0x9d415687110cf1 0x2f6c5f085f508d2) (w 0x8a41f08bdf0cb6 0x3fc5204bdf80c2 0x1e45c289569483 0x2f8e1f385f497c3))) (q (q (w 0x29042768be5845e 0x2eda520c0ff1002 0x2f8407f8a410e5e 0x24a2520c55d00f2) (w 0x15743888a41169e 0xafc26d8ad69483 0x2ede12782490036 0x2f86397880109cd)) (q (w 0x2fa62df8be7902e 0xe5457e4beb8aba 0x11c437b82bf0036 0x198c16e824f08da) (w 0x2bf62f885f515f2 0x2bf45f6c3e709c9 0x2fac07480f91176 0x205c397880110ba))))) (q (q (q (q (w 0x1c444ab84b10b7e 0x8a41f08b4712aa 0x974520855d00c2 0x2f7c520826f080a) (w 0x182c302825d080a 0x15142ae84e1158e 0x2bf625884289483 0x2fa25efc7990555)) (q (w 0x2fae2ae8be98962 0x1bcc166823f0bd1 0x1c6c38e877d0dde 0x109c4b68135000e) (w 0x5a4037807900d2 0x1d84430882702de 0x201439787310e6a 0x13b453d88011006))) (q (q (w 0x270c4c5892107da 0x200a166c55d17d6 0x2e84377473593ce 0x1c4416649e78aba) (w 0x29ee31889c2859b 0x2e8603c8bd5085e 0x2b1a5f5c7f50875 0x2eac5208545059a)) (q (w 0x1bbc4ff87e6859b 0x12c433283ed0852 0x23244688bef8c56 0xeb415f4bf18aba) (w 0xdb45e88bf3875e 0xd6c1258bce97a3 0x289437b4bcf86c2 0xedc3328acc97eb)))) (q (q (q (w 0x2704388870f13a2 0x2fcc3888bf0959b 0x2b361ca855d159a 0x198435e83871499) (w 0x14345e78acd149b 0xf84137836d0dc6 0x18140308229080a 0x21144214acd8c1a)) (q (w 0x1a945f8c81b1087 0x2cc45d04bf78b7e 0x2cc638889c307da 0x2cc42588bdd17a9) (w 0x2bb42144b3180f2 0x18ac5fcc5bf1743 0x24fc5f7893697f7 0x2b342ae87111662))) (q (q (w 0x2b3607c80e9080a 0x1c444ab84b117f5 0xb34566894f178a 0x15142ae8a411756) (w 0x10a2166cac7080a 0x153a520c3ed0c56 0x2b3637385a70332 0x17ca598c3ed09d1)) (q (w 0xa2c22782bf0cee 0x1c1c13a86e70dd2 0x1b7c5b6850d05fa 0x18411483e10dba) (w 0x17d4234873e97f7 0x8a4145828f0be6 0x1004019873e851f 0x1cfe2f985f508d2)))))))) (q (q (q (q (q (q (q (w 0x92400d8ad7057d 0x1b8c285873f049e 0x217c3b0428f851e 0xf4200450b8f52) (w 0x2ff64f687e695af 0x290e0b78a430ec1 0x21225ffc9ed0f15 0x1cee3eb86a50e76)) (q (w 0xd6a600c0310111 0x208c2f44c0385b2 0x277c15f48238e5e 0x1fae42287ea980b) (w 0x3fc5cd4c078eca 0x38e071833a9737 0x24aa604c091039d 0x1f441ea4c0b970e))) (q (q (w 0x1e403a8874981b 0x30464ee85be981f 0x304e39187211411 0x2ea260ac3e709d1) (w 0x28d43b04ba981f2 0x30662ad84e4982f 0x1c6e38e871b000d 0x290a38ec36d14b1)) (q (w 0x6540ff4a43846e 0x2f865f0876094b3 0x1b1260dc7cf07ad 0x14cc37140e181c2) (w 0x1e3e422878e983b 0x1a6c2df4c1f8eca 0x1cbc3c588170506 0x139449588010636)))) (q (q (q (w 0x17cc1f3822f049a 0x15743318b510be2 0x2d843774c2192da 0x18144a1896d1842) (w 0x974368855d0c16 0x162c5b44b618e22 0x2e0e3308b8296d3 0xf5c610cb0b0f9d)) (q (w 0x139c60b81689847 0x2f661118bd8984b 0x16e25b0cb4716c1 0xdb460e4c278b06) (w 0x252c27086050b66 0xb342a28b611756 0x4d45044c1d958e 0x2eba614c16902de))) (q (q (w 0x217427686ef07ce 0x30a43b0872f1002 0xaac3cc87230e42 0xc6c61183a50732) (w 0x25d42ae8711135a 0x24cc17289a9121a 0x8a44b08c1d04ea 0x2d84305860500c2)) (q (w 0x307656382cd0a8a 0x9d2614c3a70de5 0x17c25e8c22917a2 0x2fb45d74c2b97da) (w 0x1bbc24f86630d62 0x1d8c39888190b7e 0x2824003813f02da 0xaac3cc87230e42))))) (q (q (q (q (w 0x217458483a50732 0x24344ba855d1002 0x4fc0b64b099352 0x1c845048007175f) (w 0xaac3cc8a098e46 0x1f3c55283a50732 0x24cc584872f0ec2 0x2f4417282f704de)) (q (w 0x3f407c88c512c2 0x252c60e80e901de 0x24344d489ab1756 0x1841f08b6112ea) (w 0x2b1c305860d0c0a 0x1d8a166c545059a 0x2a963e8879990a2 0x2d861ea8b0982d2))) (q (q (w 0x2eae09880e902d1 0x23725b9c22916e5 0xf8420e4bed827a 0x3ec037816e983b) (w 0x30be368896c985b 0x16fc074855109f9 0x30c63af881502d2 0x30ce4d68b871265)) (q (w 0x145a61ac25d080a 0x12c44d64c3789a6 0x1cbc3d483429873 0x1404019801a9877) (w 0xd7415086c3066e 0x296c5e7824505a6 0x92c26b801a987b 0x2c9c52d835d0d8a)))) (q (q (q (w 0x11245e8857d187a 0x148420e843d088e 0xdb45e786e3149a 0x296c305860504de) (w 0x2c9e1f0822900c2 0x1845e8c22904e9 0x24cc368892a987b 0x2c9c30286e30a42)) (q (w 0x1b444994c3f8b66 0x119c553844e9883 0x134c54684fd09fe 0x24f430683e1082a) (w 0x9d449582fd1882 0x296c2a28c3f0db6 0x2c9c1f0822900c2 0x2e1c4784aa78b66))) (q (q (w 0x70c0dd8b690402 0x1c4461a84fd0aa2 0x101435d870d0db6 0x1244563860d04ba) (w 0x2da603083e1083a 0x1c3a61ac3fd0be9 0x296c30683b516d2 0x2a9c2d98b270452)) (q (w 0xbf417f82b7055a 0x1841f0841d0922 0x1c443688c3296d3 0x9742028b690dbe) (w 0x16cc5938ac70c0a 0x30fe2028c0a96d3 0x30fc621c71112d9 0x2b1c12e8b690a8a)))))) (q (q (q (q (q (w 0xed25b4c5b3164e 0x105429084d31426 0x18411483e116d2 0x284e15c82b7055a) (w 0x1b1419b8ab902b9 0x145c233844f0a82 0x134c54684fd09fe 0x18342d984150a42)) (q (w 0x8a40308a5b0c16 0x2a3615c82fd07c2 0x124430686db0e19 0x2ae603083e1083a) (w 0xd7c5b4c03d0035 0x13f428186c309ae 0x2da42804c3f94b6 0xd6c1b086c3066e))) (q (q (w 0x18452d8c3f1572 0x284c17e83e10452 0x2c1c1ad4b69951a 0xf455e84fe987f) (w 0x3240e080c4957b 0x13fc2f786b10f1a 0x2af400d825b09ae 0x2c1c1af822f1802)) (q (w 0x15442be8c3f1572 0x181412e840516d2 0x8a452d8ac70c1a 0xab455385b3164e) (w 0x284c17b82fd05fe 0x12442448447087a 0x1841f08a8d083a 0x1e36552816c8383)))) (q (q (q (w 0x2a3603c8a1387ae 0x16cc59381c104e9 0xed20e0c0610452 0x1c444cf4387870e) (w 0x2ae62588b10954f 0x15941d38711133e 0x2af616681c10a8a 0x8a41378bf30e39)) (q (w 0x2da636889928e3b 0x9745538405170d 0x2e1e56382cd0a8a 0x2af4461871d1262) (w 0xb341f08061133a 0xb345bb41c18382 0x31161d086f0957b 0xa12623c0fb02dd))) (q (q (w 0xa3a624c2370c62 0x2674030822907c2 0x28bc407428f8e22 0x14ec24185910556) (w 0x16fc34e83bf0772 0x205c41f83d10b7a 0xc4442e872f0f9e 0xe845b886f1062e)) (q (w 0x1c444cf899b1212 0xa3c4cb86650c56 0x257c388899f0962 0x10545c3893104de) (w 0x25242a28abd1326 0x704166860b0c0a 0x4c42c18516851f 0x1bc41178aae945f))))) (q (q (q (q (w 0x18460e4aaf8682 0x80c1048878957b 0xf441eb83b7063e 0x207409887370faa) (w 0x2dc25c3c5bd0a12 0x21e4589831f16a2 0x80c0ca82090036 0x2dc64b6896b040a)) (q (w 0x1c8c3908c2d000d 0x16fc2b0843b0fea 0x1cc439b8763103a 0xedc1e887d10faa) (w 0x4c409b814116e2 0xe844b488fd12b6 0x32a390c96d0962 0x21e410480950652))) (q (q (w 0x1d8c0b6806500ea 0xf4415f87d10e62 0x1c8e4b583b7078a 0x21e403a831f1425) (w 0x57c06e82010412 0x1614390872316e2 0xf844f988dd170e 0x12c44b083a1080a)) (q (w 0x254063472192da 0x23745c182090e47 0xc7c2c5870f10f2 0xf5c2de83b70616) (w 0x1cf43e6881507a2 0x25841d087211016 0x16fa390c96d0962 0x22f407b85651492)))) (q (q (q (w 0x12c4605826f0e42 0x125424484150922 0x8a4202843d08ea 0x1834302806104ba) (w 0x1c861d0896d0c16 0x1cc655e852115cd 0x1c443908a9d117a 0x1c861478ac712d6)) (q (w 0x2c08a840309fd 0x1b14145833b0be6 0x107429084d30dc6 0x9d4030822907c2) (w 0xaf4221865b0cc2 0x18411487310572 0x26b2221c60b0c0a 0x1ea442e86d1155e))) (q (q (w 0xe841e887cf0e5e 0x1b4420a8c388e6f 0x217439788170b7e 0x1ca45c1472f8de6) (w 0x30cc21d826f0fee 0x1b444ba890d1352 0x1c3c39785610aaa 0x1cdc1db83bd0772)) (q (w 0x97411484050e22 0x2b1c305860d0c0a 0x124420a84750742 0x1c8414781c10886) (w 0x1ca636888c48887 0x28bc2de472f882a 0x1d8e26988151862 0x4ec28b85ad1165))))))) (q (q (q (q (q (q (w 0x11b427d47f58262 0xecc04e83f905c6 0x1ba45c1801b089e 0x145c38781590dce) (w 0xedc1df88b30b5a 0x1cf43d987f506d2 0xdcc137828b0ec6 0x134c37184b116e6)) (q (w 0x1cbc36888c50a42 0xf84467871111a2 0x1814030825d0452 0x1c8414781c10c1a) (w 0x2b1c54e8443158e 0xece5368342813b 0x1c860b484438ece 0x14262848a290b79))) (q (q (w 0x140a397cc0702d9 0x8bc1a0473d87fa 0x1fd603c8c488ec7 0xafc405c3c50e1d) (w 0x27459f48159706 0x15162a284150382 0x284e1f08b6f0839 0x3a4514cb931041)) (q (w 0x3a455a4a2f8b72 0x56438781690036 0x236c51985ad0262 0x1da41e889d9076e) (w 0x208440f87d90faa 0x255c25885bf103a 0x16cc11483a70e22 0x255429084d30a0a)))) (q (q (q (w 0x1cc445d89430aca 0xf8420e809d12aa 0xb340e08ac70c1a 0x181414785451426) (w 0xe9c37b409d80c2 0xc6c61141c18cca 0xb363888957051f 0x13222a2c7af0685)) (q (w 0x84c06080c9012e 0x284e51d85be8ed3 0x84c0644a3387aa 0x29b625885089493) (w 0x30a557c5290dc5 0x1dc5c24ab58102 0x2b9e29786e2958f 0x1e263d988690f11))) (q (q (w 0x157c3d9ca751655 0xeac0818a9a96e3 0x2e4e07484e6970f 0xd02605c1031699) (w 0x19943774b5996b2 0x30c61b88ae6985b 0x2aee1f084151575 0x30ce1c8838f0d89)) (q (w 0x207c259881d0b7d 0xece1d988069873 0x201e2ae858b16b9 0x26b45aec3a11571) (w 0x201e2ae8711100e 0x164421d8a27101d 0x312e0488ab4944f 0xb4c626c3850761))))) (q (q (q (q (w 0x313e06381cf038e 0x2e0c0bf833901c1 0xbdc05f8b79057e 0x9d205fc7110452) (w 0x2362070c229056e 0x7240ca88e9163e 0x32404380e10762 0x25433c85f1017e)) (q (w 0x312c00d8401189e 0x1c4419e8229158a 0x2e1445c40bf89c2 0x2052562c065010e) (w 0x32406182f705aa 0x202a16ac8b3158a 0x21400d480b8dd2 0x28640ca81fc902b))) (q (q (w 0x122424a8c4b0036 0x2dc250cc3e10922 0x84c47888b30962 0x28644784ac5841a) (w 0xf8405f4a1991a2 0x122421e844900c2 0x302c50c82d5092a 0x122424a8579158a)) (q (w 0x112421e84470922 0x1014114825d083a 0x16cc306806107c2 0x1c44403855d09c2) (w 0x2fe302860b013a 0xf5a16ac55d1571 0x16fc40e881f0faa 0xb561d082d4900f)))) (q (q (q (w 0xf9c1f685f11385 0x200437b84e50cc6 0x205c40f885f10ca 0x222c25985bf103a) (w 0x1574305860505aa 0xc641eb42d58742 0x1c4405f82d49003 0x5dc2be84fc817f)) (q (w 0x207425885bc85ab 0x2b9c4af4a19903e 0xb52562c09d0c0a 0x21e403280c90426) (w 0x10f42448ac7170a 0x1c3c35d86e7083a 0x9d449582ff05fa 0x2dcc36d895f12da))) (q (q (w 0x9743688ac506e2 0x1841f084050452 0x1c4404e85b30c1a 0x154461142d5817e) (w 0xbf438786bb09fa 0x7ec49982750636 0x26b42978ae706e2 0xf8411482d51326)) (q (w 0x1834305860500c2 0xe8405f8711013a 0x7ee5bb8992817f 0x2fa16ac3a115a1) (w 0x2fe03083e116fa 0xdc4498831b156d 0x1c444cf85290dc6 0xdc4147892a956f)))))) (q (q (q (q (q (w 0x25b42ae85290dc6 0x22cc04d81c4851f 0x217c3da8369077e 0x544547885d034a) (w 0x1bcc227813102e6 0x1c3c35d86e70a2e 0xae417e83b1157e 0xdc40708275055a)) (q (w 0x1b8c294822904ba 0xa3c54d8b8701d2 0x15741d08529067a 0xa3e2c18b5681c3) (w 0x1841f0855d01c2 0x1c3a070c3a10e22 0xbf455d8aa91582 0x134c1b882750572))) (q (q (w 0x1841f0822915ce 0x14a42d9860d0c0a 0x2ada547c415013a 0x2fc20a8a8f01c2) (w 0x274306860b0c0a 0x3861b786e2817f 0x1da445d83a71845 0x2e1417f887700ca)) (q (w 0x2dcc13a831b158e 0x255c37183711456 0x1b4c114825d0e22 0x157429480e10b66) (w 0x25223b4c061080a 0x10540708769151e 0x2fc04e86050a52 0x2b0c1b78b3c8ed3)))) (q (q (q (w 0x1da405f809d02c6 0x2fc3b48b3e951f 0xa8419b8814817f 0x194524481586ba) (w 0x267c5638b8510fe 0x9bc1da89310e22 0x97415682b705ee 0x219455189969493)) (q (w 0x207413a881f17b6 0xe5430584b10b7e 0x29245f988c30aca 0x11242028489092a) (w 0x1843b483e1083a 0x2a3c5738229017e 0x2b9c5538605013a 0x207604e8605151e))) (q (q (w 0x2f3c13a82fd187d 0x27ac4d24a498452 0x1b445e44aa3935a 0x21444018aa309ca) (w 0x95c38886f310c2 0xd74117855d0036 0x1c4457c4803942e 0x200c005840104b6)) (q (w 0xbf41378b0706ba 0xe54573860b055a 0x10f42488a49103a 0x285c3b4841d0892) (w 0x2a3c05f809d0452 0xf8403086050c1a 0xb6416988149007 0x29343878381057e))))) (q (q (q (q (w 0x1244524880304ea 0x2fc50b841d0892 0xf841148769151e 0x274306860500c2) (w 0x9d41b886de817f 0x181403082290ed3 0x1b7204ec0bf013a 0x2b5c2f948038a5e)) (q (w 0x20765b68b80902b 0x27417e8a4987c2 0x18343028061017e 0x292417e8768813b) (w 0x268a05fc0610452 0xbf440e47698da2 0x1841f0822904ea 0x1b4439b894a903b))) (q (q (w 0x1cdc5ba89608e6f 0x1074248870d076e 0x1b444d6473787c2 0x2e0c5b187369493) (w 0x18411486610dce 0x292e52583d48e6f 0x9bc145873716fd 0x182c5b9881d14fe)) (q (w 0x1841f0860d0c0a 0xda44fe81688e6f 0x265409d80ff149b 0x166c4738963129a) (w 0x2a643784a8f8b5a 0x199407f83a11533 0x25344ca89b11547 0x1b745b185251372)))) (q (q (q (w 0x19843738b8317f6 0x8a412e8a8f0e0e 0x2a3e5b683b716de 0x2294553c5250db9) (w 0x9bc39b8415151e 0x1845b9881d14fe 0x274306860b0c0a 0x207636889628e6f)) (q (w 0x2fc30287370dbd 0x17ca05fc60d0c0a 0x2a3e2fa873788d2 0x19e457c8bc30be5) (w 0xa1c5c7842e9553 0x174255bc07907da 0x2cd437b4abb8912 0x2be433c88149583))) (q (q (w 0x14a4297841d087a 0x198c2f9481587c2 0x21741a0822f0de2 0xf3c3e7885f0f52) (w 0x107455f88e7077e 0x26c440a8aa9087a 0x9744a683a105aa 0x26dc03083e10452)) (q (w 0xb564dc831b04f2 0x219c42ec7930505 0x1af41ae86f1045e 0x199461f870f072a) (w 0x107431b89b10922 0x3841b78529102a 0xab417e82d5142e 0x8a412e896304ea))))))))) (q (q (q (q (q (q (q (q (w 0x182c302806107c2 0xc6c13c89b70c1a 0x1c4c04e87111372 0x20744d142d5817e) (w 0x2fc3898415083b 0x285e55e8815813a 0x3fc46387311329 0x1cc604e89b701ee)) (q (w 0x2b62554cb0907ad 0x229418d83a10e62 0x1c444dc881505aa 0x2af604e80bf0e26) (w 0x2afe60084710189 0x12d42fa85f11106 0x10bc21883e7093e 0x26c43c8881f0fda))) (q (q (w 0x1b9c55b8287089e 0x1c3c4ca80790c6e 0xf84202850d0a42 0x1da44528279136e) (w 0xc6c306860b0c0a 0xbdc4b1881505aa 0x26e413a82fd05fe 0x8a413c825d0e22)) (q (w 0x27405f871300c2 0x17d455f85f0902b 0x134c27f4abf95f2 0xfb44ca8a5b158b) (w 0x12d44418abf1362 0x10bc21883e7093e 0xa1c3c8881f0fda 0x205450b80790c6e)))) (q (q (q (w 0x182c30283e1080a 0xb54452831b136e 0x26e413a82ff05ee 0x8a413c825d0e22) (w 0x1c4c55e894d00c2 0x2e1a16ac09d017e 0x1cd427247ed8ad2 0x205633283ed0e6b)) (q (w 0x15a433283ed173d 0x231c4d88a5b81f2 0x2c9c38e8bdb132a 0x182c302806107c2) (w 0x24d44db87111372 0x27405f871305aa 0x2af633286f08e3b 0x2af44d88bb70e7d))) (q (q (w 0x1c4c4db87111372 0x239c0988a308e7f 0x148426989d902d2 0x1841f082290e7e) (w 0x1d84430871312c6 0x1eac42f88510f9e 0xe8439883430f52 0x182c302871d129a)) (q (w 0x105416a893504de 0x27405f8713142e 0x22945448aae8c17 0x18143698a170c16) (w 0xb5405f8713013a 0x214441285e4817f 0x1bc4302c86105ab 0x1c762b48ba28c17))))) (q (q (q (q (w 0x1cc635a84650d5d 0x2da39fc5210dc5 0x307c0b747a985fe 0x1eae03c8637050e) (w 0x18dc50bc079050d 0x2a2607c88bc9463 0x1b82557c56909cd 0x2ac0644abf8a4a)) (q (w 0x6340c78a54958f 0x59e60b816695a3 0x184a56bc52b0dc1 0xafa583c63f0bb6) (w 0x2c842194b098d1e 0x20965318824963f 0x166428a4a638de2 0x13642c985149643))) (q (q (w 0xcd412d8358964f 0x8bc1b04b358562 0x2d8e2bf85ce967b 0x21025b6cbfd085d) (w 0xc41ae485190a2 0xd1a5b8c11f0312 0x1bd21a3c1030756 0x29cc2f24b73973a)) (q (w 0x2dd62ce85d694e7 0x2dde25d85990bad 0x174a5bcc5750bb1 0x185a5bec5930ada) (w 0x209437a4b7f880a 0x1eb41a348258bd6 0x2e064228826868f 0x2e1e0c3802f0305)))) (q (q (q (w 0x1fa25cfc63f0dc5 0x10cc35287e990a2 0x2e8e03b84b510a3 0x209e42288271671) (w 0xd1e11b83ed068e 0x30da1c9c1970725 0x3a459e4bb78a3e 0xbf402e8274967b)) (q (w 0x2f0e02a861284eb 0x1a925e7c12309fd 0x1c225edc6ef1436 0x1b041ac4bfb8d72) (w 0x30de25a84329817 0x2f3a61fc6c106b9 0x1cac0034c4f89a6 0x31462cd851a8e57))) (q (q (w 0xed2629c0770865 0x15a437b4c55856e 0x316612b835c98af 0x145a601cc0306b9) (w 0x240b04c5b8b36 0xc644454c5d8016 0x19945a94c5f8636 0x318e2e5818898c3)) (q (w 0x1a923ebc7d90fad 0x131c0654c65896a 0x31a601a81ce98cf 0xfa635c4b510d5) (w 0x40c5574c6d87ce 0x31c62ed860e98df 0x17ca639c03309fd 0x2fd41e94c7585ae)))))) (q (q (q (q (q (w 0x1f643bd43d38cca 0x31de54183d48ef7 0x2e0a63cc3a71179 0x31ee386870b0d16) (w 0x1c2a63ec6b90bed 0x31fe5c182bf078a 0x96a640c33702c1 0x282a641c03505b6)) (q (w 0x1643d44a0b8936 0x9d6114827480b3 0xcea3d4c2271905 0x197434a433b8456) (w 0x107e1f0841e8d2b 0xffa2eec3e50bb9 0xf8c26f43ff87be 0x10061ef840089bf))) (q (q (w 0x9da201c3df0805 0x196c33c42778452 0x19ee32d867a8cf3 0x96212dc22704b5) (w 0xe3c0714259844e 0x313e2918c4e81c7 0x9aa337c6570cdd 0x894134426b844a)) (q (w 0xfd61ed83f484d3 0x8fa209c3dd0825 0x1964340423f8446 0x90611182408d03) (w 0x312a121c2230485 0x196c57d4c4b8426 0x2cd615d8b3495f7 0x2e8a55bc631156d)))) (q (q (q (w 0x1c9c0034ba3863a 0x1c7e38f80068e4f 0xaa003c725000d 0x1ce401547258e66) (w 0x1cce3ca82aa8057 0xaaa39cc7970555 0x1e8417a42ab8f36 0x1e563de837e85eb)) (q (w 0xdfa3cbc7bf06fd 0x1fc421d437f8f82 0x1e863f9843a8f37 0x10ea3dec7f70875) (w 0x1fec243443b8ff2 0x14f6406853c890f 0x1e523bbc8690eed 0x21a4243479590d2))) (q (q (w 0x1e5e42f8796890f 0x1c9229ec85f0a79 0x211417a4725908a 0x1d2e40f874a85eb) (w 0x1de23b3c81f0ecd 0x1f643ba4779903e 0x1d363ec874c8eeb 0xdfa015c7d90055)) (q (w 0x2164399437f8fb2 0x1e6e42c879a8e67 0x1c7a3a0c85b0e81 0x216c39c471f90b6) (w 0x1e8642d87a08e73 0x1dfa3a8c84b0ea1 0x212c3c2477f9096 0x1efe42587da8f0b))))) (q (q (q (q (w 0x1d123e0c83b1071 0x20ec00347459076 0xaae41d82aa800f 0x1db23aac8130ea9) (w 0x204c3f0476d9026 0x1c9e40987268fb3 0x1f223dec8130f79 0x1f2c3b747c98f96)) (q (w 0x1d5e3e587568edf 0x6a3a3c7cb0e8d 0xf8c00d4445888a 0xf7e1ef801a87c7) (w 0x6a3e5c9030035 0xf6400d47db9312 0xf861f0801a87b3 0x6a1f2c3e50035))) (q (q (w 0x112c00d443f887e 0x1f86497801a8897 0x6a3f8c97f0035 0x263400d47f392e6) (w 0x1fe64bb801a8fef 0x6a3fdc95d0035 0x227c00d480d9306 0x207e4bd801a9027)) (q (w 0x6a41cc9470035 0x230400d483b90fa 0x6600c844e8037 0x113a422c907089d) (w 0x54227400f801e 0x113e48f8844802b 0x38a2eec22d0bb9 0x8843e540e38456)))) (q (q (q (w 0x1f2e48e87da8443 0xf921ecc90507b1 0x23dc3f043e5845a 0x1f8648b87f08fb7) (w 0x1fda3f8c90b0fe5 0x243c3fc47f39246 0x1fe647f87fa8fef 0x204a3fdc91b1019)) (q (w 0x244c40f480d912a 0x207e47d88389027 0x6a41cc8731075 0x18dc5d1401b916e) (w 0x1aae32686aa9077 0xd02422c2370689 0xc412d484b846e 0x212a42cc35d1806))) (q (q (w 0x644c8485b94d6 0x217e4ea800f002a 0x2b62434c9ed0bcd 0x1bc2439c103073e) (w 0x8dc332887d945a 0x19c426086ac913f 0x16542cf80149183 0x300c1da835a9207)) (q (w 0xd72483c6bd0dd2 0xf4248fc24d066e 0x1994632492f9506 0x18bc4b24947863e) (w 0xe841d388ba92bb 0x167c25d85ce92e7 0x25ee4ff8abc92ef 0xe7c4ec497f907e))))))) (q (q (q (q (q (q (w 0x262609d88f29307 0x14024c6ca790681 0xc0c0604a2d87ce 0xe41ac4a8385f2) (w 0xf5a59acb35066a 0x73a5d1c31b18c2 0x320e1b08c658f52 0x32162af80f909cd)) (q (w 0x10ca643c0f909d9 0x15745af4c898962 0x323660b84ec9917 0x324607c8c8f82de) (w 0x2f742194c938abe 0x178c3c9828897bb 0x2d7c5ee8bf71042 0x325625880790636))) (q (q (w 0x1b8264bc5830a39 0x2cd41ad4c998a42 0x4d45d24b35866a 0x129c257843a9937) (w 0x34e0698192993b 0xe4a64fc5870b71 0xd8c1434393866a 0xc6c1eb4ca182da)) (q (w 0x195c32c869e9947 0x8941118282994b 0x136c0ac80e6994f 0x32a60898195066e) (w 0x32863c98b911941 0x1d6e0a680070eb5 0xa1c07e80ef0092 0x329c5c8816f02da)))) (q (q (q (w 0x4fc3954cab8f26 0x5bc0b680fd01de 0x4d40778168995b 0x18d431689c4995f) (w 0x32ce2a984e49963 0x5a265ac553193d 0x16e265bc0ef0266 0x168c42f4be797ce)) (q (w 0x309609d8c249973 0x80a65dc0791941 0x1c3a94cbd814e 0x4d40758168800f) (w 0x32846098bde997f 0xf541dc8c13877a 0x329c3eb83d70746 0x32fe5c88cbf0f26))) (q (q (w 0x330608b812b07b1 0x10ca661c12909f9 0x4ac27e4cc58fd2 0xa242f186a4998f) (w 0x1e425884331993 0x33363eb83d69997 0x2952667c6d510ae 0xfb42194cd18ab6)) (q (w 0x198c34e4cd380f2 0x32f60ad8cbc99ab 0x1c9266bc4af0b7d 0x8e403680fd07e6) (w 0x19c09c816c87e7 0x88c2f389148e4b 0x336e241869c99b3 0x5b264dc13f1935))))) (q (q (q (q (w 0x3a45814cdd80f2 0x10cc0b785bf07ce 0x1792581c0790962 0x337e1ed897d0cca) (w 0x1bc2670c55d0b7d 0x19944344ce38cae 0x16f2434c223122a 0x327421d86a30906)) (q (w 0x27fc6164ce5994a 0x304a674c55d19cf 0xe641d28965195e 0x1f5c67483d707aa) (w 0x21344f68cdf1722 0x329442b8793194e 0x304e36a88531086 0x1e7c377855519c9))) (q (q (w 0xe641d284af05e6 0xf5c1ea86a50d3e 0x329460989970cca 0x1e4c3eb831b194e) (w 0x215451c89ff10ae 0x27b466f88531086 0xbce65886d5109a 0x140423580370805)) (q (w 0x332a609c129039e 0x215c3c98855171a 0x339636a88531086 0x2e4417984d31605) (w 0x215451c8b8d10ae 0x3392179ccb10daa 0x32c417989a50636 0xf541db870c85e7)))) (q (q (q (w 0x16e433e85830e32 0x1f5c4218a390d3e 0x30b4433886310ca 0x2c0e33286970b66) (w 0x2642672c57710bd 0x2c0a674c15902b6 0xc6c17989c51962 0x1e425888509607)) (q (w 0x134c094850107ce 0x15742b289a111a6 0x199418d8b030aa2 0x32c417989c5135e) (w 0x21461ed84e485e7 0xa12581c37906c1 0x2e44033816d0092 0xfb45974ceb8f26))) (q (q (w 0x33be36a884d19db 0x17aa678c7330f45 0xa40b74cf38052 0xf741ed8bb499eb) (w 0xba4173836899ef 0x33ee11c828499f3 0xa1267ec6570ddd 0x1bda67fc2250446)) (q (w 0x340e3368d01858a 0x33fa682c3990de5 0x1b2c0a64d0780f2 0x19ac3774d098002) (w 0xe9c684810a9a17 0x295406785870de6 0x1e467b816f02da 0x2e443ce87550eba)))))) (q (q (q (q (q (w 0x11e467e8b8d10ae 0x215451c85bf1a16 0x1b5442689ff1a0a 0x1e4c19e830d1a0e) (w 0x21344ff8d0310ae 0x1c085475d8daa 0x1d76677875c800f 0x16e2677c22f1605)) (q (w 0x1b5442a8a390eba 0x1b407e816e8ebb 0x33d60368cf49a07 0x1ad2683cb9110ad) (w 0x8e46794d098d06 0x343668386d499e7 0x2372687c4d30a01 0xe541e84d118b5a))) (q (q (w 0x345667a85e89a27 0x1bc268bc0790861 0x28b2162c66d058a 0x22d42f484d30252) (w 0x266a516c2231212 0x12841f3879b1a1e 0x1d3c0258431176a 0x3a4067810b000e)) (q (w 0x9fc11c816d02de 0x2e442aa8561067a 0x21344f68a2d10ae 0x1b5442a8b8d19ee) (w 0x9fe2a8855d0aca 0x16f268cc0cf000d 0xf41ef4d1b88fa 0x347e37685ea9a3b)))) (q (q (q (w 0xcf468a8d191765 0x21545c68cf71722 0x159442689ed145a 0x215c67585510aba) (w 0xeec1e84a2d8daa 0x28b466e4ceb8732 0x28b636a88571722 0x34561b186ed07a1)) (q (w 0x9fe3ae827f1459 0x77617482eb03b9 0x2592175c067175d 0xa1213fc27f0d96) (w 0x543f0475d804e 0x3402516c00f0032 0x1a0c38c4baf8592 0xa22680c70b0e1e))) (q (q (w 0xa22690c23900da 0x12468c4d2380f2 0x329c143816d02de 0x349e3b381689a4b) (w 0x34a60b78c1f0511 0x1852695cb8d10a9 0x12842094d2d8d06 0xa240748cee9a5f)) (q (w 0x208c3c54cef82de 0x134c09485009047 0x31966328b029a63 0x349268ec2271a39) (w 0x3492699cb910f26 0x2e443c98d359a42 0x2e443c98cee9a6f 0xf52677c27902c6))))) (q (q (q (q (w 0x8bc2f44d398782 0x34f632b85e49a77 0x34fe27f84670af9 0xcb41938b35057d) (w 0x7f40dc80c6966b 0x29c00a85ab097e 0x12fc0634d4182b6 0x1e46774d43815a)) (q (w 0x1b5442b8ccf072a 0x115c377427f84fe 0x1c9465b8af499df 0x2bda57acd03196a) (w 0x33ac6818725196e 0xc4c18687d71722 0x33bc23c8a549a8b 0x16fc2dc8cb51a0a))) (q (q (w 0xc346a2882110ce 0x2bda6a2c55d0626 0x1c9465b83c1074a 0xf541eb8ceb1a06) (w 0x16e441087d71722 0x27740b64af78aba 0x35261db87089a8f 0x269a13fc63904fd)) (q (w 0x1a0c3084d4b8d8e 0xc34189879c9a9b 0x354636589609a9f 0x543fb427f84fe) (w 0x354e4d58019001e 0x10ca6aac27f12dd 0x34d2576c5bd15da 0xf5c3e8879915fe)))) (q (q (q (w 0x33d4067810a9a6b 0x334c5ee816d02de 0x2e4419e81a700f2 0x1d5440c8ac91042) (w 0x205c4ff8d051a9e 0x1d5649289d30b7e 0x27fc3aa8c2911a5 0x33aa3aac5bf102e)) (q (w 0x29545138d05144a 0xf541d283c11853 0x2bd43cc87d107ae 0x1f1c1e14af5944e) (w 0x6460c8853c8f8f 0x33d61ea8ad5050d 0x8e46798d150509 0xbac0b6816f1a32))) (q (q (w 0x1f5c5c8879313da 0x1e421987ef0fce 0x26844698d3107ce 0x15442ae85650b6a) (w 0x34564c78925067a 0x2e926abc3a7161d 0x4d41b18bdf19f6 0xf44175816d0772)) (q (w 0x219c3eb8b910f26 0x30040654cfb8de6 0x2c0c2bb8d410f52 0x2c0e104812918ca) (w 0x3f407787611411 0x26841f68c8f165e 0x2f7c4698b031413 0x33ec1ca8399074e)))))))) (q (q (q (q (q (q (q (w 0x30a429c858711e6 0x1d5424f84790952 0xc34189888d00f2 0x274c492830b0632) (w 0xbcc4eb898f13aa 0x355468a816304f2 0x300613f89c5135e 0x2e443c98cbf1a49)) (q (w 0x2f7441083f107da 0x33d2632c0790b7e 0x2c0a65fc25f077a 0x161c4798a09166a) (w 0x32fc5ef8c290a72 0xe641d383a511a6 0x12cc611888d072a 0x319424f84790952))) (q (q (w 0xcf468a8c0100f2 0x27544e98925124e 0xbcc4eb89af131e 0x9e46aa8379138a) (w 0x64a179c27f02c6 0x1e640b6813b026a 0xf443e687d10f2a 0x1e720c9c3990772)) (q (w 0x353c65f8d35074a 0x1ef421d876f0326 0xf9c03c8aed0942 0x268446981291a1e) (w 0x15742b285610aaa 0x274c492833d0aa2 0x4d40c84193931e 0x12840b687bd0276)))) (q (q (q (w 0x355c685876d00f2 0x274c49287551a9e 0x34144108b91131e 0x64c2dc881713fe) (w 0x64465d83d48323 0x64c2dc88210fae 0x9fc4d789c505e6 0x1ae438741919aaa)) (q (w 0xbce31889c48327 0xefc09d87bb06d1 0xbcc0c847559042 0x1f5c1e8419184fe) (w 0xbce269851c84ff 0xf423b6caef0b7d 0x5ba3b7c7990fa2 0x4ec3974a09954a))) (q (q (w 0x1fac2194aef8866 0x2ffc1424b038eca 0xa1259ac2650bd2 0x7ac0624c0184ca) (w 0x101428d41eb8196 0x351457b4c298262 0x321651a8c8495ef 0x13f427f84670805)) (q (w 0x345600581171977 0x15f4692c2090185 0x34d622380ad097e 0x1f3a6a0c71116dd) (w 0x28241ea4d55965e 0x145402f815c9aaf 0x148468a8d598a2e 0x12a43de4d5b89a6))))) (q (q (q (q (w 0x1e745ee85870b1a 0x31ec160855d15ee 0x23f41db83bb0782 0x35764b4895b11fe) (w 0x12a43ea8a3915e9 0x2f741ea85870b1a 0x2bd62ae8d4515ee 0x35744b4895b11fa)) (q (w 0x259431888dd0e22 0x340c5d24d458322 0x3512392c725196e 0x58c6ad895f1792) (w 0x10ba6a2c19100f2 0x1fac27f8d5d87ce 0x5b41f087650256 0x1454098815b080a))) (q (q (w 0x134c2908d150a2e 0xe9433688249abf 0x13c3fc48258466 0xb4410480cb018e) (w 0xd7c43c87a904a2 0x2f74074849f0966 0xebc35e855d191e 0x32a447f8c7b0e16)) (q (w 0x31a168cc93117a 0xcb404a81c503ea 0x127c25988790412 0x31fc6478bdd01d2) (w 0xb441e3855d17e6 0x22f447f896b0e22 0x305c27242d19926 0x257c5e482d09ac3)))) (q (q (q (w 0x23fc3188d451abe 0x64403c827912ca 0x13fc2a88a2e85a3 0x5468e4a2f89f6) (w 0x3516094835f140e 0x22f463c856516ad 0x1ba40d28d451ac7 0x100a6a2c96b0d8a)) (q (w 0xd546a24d65801e 0x359423384fd069e 0x2dbc32185dd145e 0x1c442d185a91932) (w 0x148468a896b0b06 0x31e45ab435589a6 0x13ec27f85510252 0x4a423384fc9a8b))) (q (q (w 0x25ac6a28d631aca 0x13fc2338d649a8b 0x16ac6a24d6389fa 0x134c29083550b4a) (w 0x160c57b43558b06 0x34444b4895b11fa 0x644168835512be 0x246c6af42d180f2)) (q (w 0x1c341db836904ca 0x1864321841f0d12 0x56c28a871116de 0x1d7c4fd81631ab6) (w 0x148428b813102da 0x1ae4308435589a6 0x190c38886830e0e 0x3446367899895ef)))))) (q (q (q (q (q (w 0x27438386b90c1d 0x1c443218af70d06 0x359e1e38c7a9a8b 0x15946b4c3a716a9) (w 0x35b66a28d109ad7 0x32fa5a9cb5307a1 0x27f41b44cbf861a 0xd546b649fd82da)) (q (w 0x357c6ad43558322 0xb4403c83549adb 0x206468d81e286ab 0x5b43af87990eee) (w 0x20943ce4d1b8276 0x323c07780fd0e4e 0x20961f686310aba 0x16426b7cc9b02d9))) (q (q (w 0xee441245918a76 0x32cc3de4d71877a 0x334c6a784a10952 0x28d43c787eb050e) (w 0xfb431887610eca 0x35cc1758d709ae7 0xf2c6714d718772 0x20ac5c08ca110c6)) (q (w 0x351448c43cb9a7a 0x17fa59ac223166a 0x1c3441689810cfa 0x33dc3f287111a8a) (w 0xf2c59a8d7107ba 0xf2e1f68631076e 0x1574412839919f5 0xc4c2ffc631197e)))) (q (q (q (w 0x27f409f863119ea 0x20b656a83cc8fcb 0x21423f2c3cb0fc9 0x1f9c51a8b358aba) (w 0x104a6b8ccf719f7 0x32b421787e30d9e 0x20ac4148b91171a 0x18c43f284391a7a)) (q (w 0xf2c4fe813f07da 0x208c67f43cb9ae2 0x8cc14444398446 0x1f7c3ec87391a9e) (w 0x334c21784a10826 0x5b43b2878f0fd6 0xfb421c83b906c6 0x98c12f82650c62))) (q (q (w 0x209415385fe8fb3 0x17fe31883ed0872 0x10e41e5826304be 0x17a23f2c63107da) (w 0x1f5c4f683d504f6 0x1f9467b87ef0fce 0xfb421c83cb0fb2 0x2bdc4e3427b8c62)) (q (w 0xf2c12e826504f6 0x9ee31883ed0872 0xf2e3678d451379 0xf2a3f2c13b13f9) (w 0x1e41aa819104f6 0x1484517427b85a2 0x16b4471435589a6 0x22cc58687608797))))) (q (q (q (q (w 0x358c074812902de 0x16b42d185a911de 0xf2c411c52109a6 0x13f2517c3bf104b) (w 0x209257bc4d30a42 0x64451789fd0276 0xefc2d688e8904b 0x190c5b58d2c961b)) (q (w 0x232a5b5c9990e22 0x77c1e885b90356 0x1ddc3e888190252 0x27243af87991ac6) (w 0x2dbc09d864302da 0x1c442d185a91046 0x28bc29084d30b06 0x2094132825d16d6))) (q (q (w 0x9ec16880790322 0x20964f68d3c9047 0x2adc5da8d4f0fce 0x32b439387e30826) (w 0x10e41758caf1a06 0x35ca517c3ed0c62 0x10e45178761104a 0x2ee2412c3ed0c62)) (q (w 0x1f8c21d84130aa6 0xfcc3b24a2f87da 0x1d1c656872b011a 0x27f409a813f145e) (w 0x209415382a90772 0xfb431884391926 0xfce2d688ec8553 0x10e46b98d6f17bd)))) (q (q (q (w 0xaa221cc3ed0c62 0x12cc25084a90d9e 0xfb46b8863115da 0xefc3f242a98b06) (w 0x1f9651d85b88e8f 0x17fc412c5ad11bd 0xfce131825f07e6 0x2064517c55d0b71)) (q (w 0xfcc09d816d0f32 0x3342154c5830552 0x16e465a831306f6 0x20640ef83d507a2) (w 0x1e6412f87770fa2 0x346c0b689fd0ebe 0x2c342d688e90276 0xaa44df891512fa))) (q (q (w 0xb4413d88230b06 0x357c478427b80f2 0x1d943f58bd71246 0x145c202813102da) (w 0xaa626985210a2a 0x356a168c63714f5 0x307c0b6437b82c6 0xdea411c28707e7)) (q (w 0x257c154c2a903a2 0x256c655437b85a2 0x12c44b28cd30fde 0x29ee168896d0636) (w 0x2e441ea81db02d9 0x334c57687ef0fae 0x2594258831b07da 0x29ee53d82d112da))))))) (q (q (q (q (q (w 0x64413d807906f6 0xd541f38aec86f7 0xb444af896d0962 0x160c03c8a7b00f2) (w 0xd5613d819106f6 0x17fa1bdc1631ad9 0x1f646b98a7b85d6 0x24844e7898b0772)) (q (w 0x273c4c58a7a8fb3 0x98c21c4a7b997e 0x15742ff8d050002 0xc4c53d876113fe) (w 0x10e665f89cf1316 0x334c21787e31a5d 0x98c3cc8ac9195a 0xf5467a87d104ca))) (q (q (w 0x24844c587d90872 0xdec4cf8cbf07da 0xb440c889c31246 0xaa616882a886f7) (w 0x212421cc6650d49 0x210c66545ff9942 0x1f443e98aff1592 0x1f642ff83d48fb3)) (q (w 0x17fe258831b132e 0x322a53dcca107a9 0x2ade18d8ca11042 0x5bc21984e316bd) (w 0x1f543cc8ac91472 0xf52586c4b10fa2 0xc6c2ff8b0d156e 0x64415482d106f6)))) (q (q (q (w 0xaa613d835500f2 0x77c1e881ab0b71 0x1e643bb87d11032 0x4a40b688d10ebe) (w 0x23c46b183bf0276 0x160c2d685a30b52 0x267c29084d313a2 0xefc57a41ab8322)) (q (w 0x273c4c585ad11e2 0x270c0d583ed1242 0x9ec1aa82d100f2 0x1f5c53d41ab8552) (w 0xdee18d85bd1042 0xaa42c181ab0962 0x9ec1aa807905a2 0x9ee249870e8357))) (q (q (w 0x30a154c4890991 0x16e21aac1f703da 0x198438345ff8aca 0x8ac1138358956f) (w 0x2ade32e8ab695eb 0x1472586c6bd06b9 0x184a5b5c131080a 0x14625dcc51d0d7e)) (q (w 0x15745974c1f8836 0x4a4095801a9957 0x32be4f685e4995b 0x1fca65fc3a71745) (w 0x332e4e88019002a 0xf82668c6fd0c29 0x1b3c4e54cf7822e 0x346e367898099ff))))) (q (q (q (q (w 0x19a4697cbf507ad 0xe9c6974d3d874a 0x32b26adc6650aca 0xc045e84cad822e) (w 0x2722180c6130c1e 0x1e646064d5f8d9e 0x321664287ce981b 0x292a2eec65f0bb9)) (q (w 0x35be1df8d6d84ca 0x33d26b8c11709fd 0x33fc4b64d7384ca 0x259436789bc9aeb) (w 0x35e618286949aef 0x2926bdc4db07c5 0x128425485390e92 0x124421885b10966))) (q (q (w 0x160c30a81e3080a 0x1fac4d38d450d06 0x99412f82630eee 0x27f43af876504ba) (w 0x239409d83bf02da 0x1e44d489750b66 0xafc1e28708814b 0x14e619683271706)) (q (w 0xfc441085651a65 0x1e457685bd18ca 0x14e444084b30c62 0x169c6a987310616) (w 0x351434185830b5e 0x25d448789ab067a 0x1c444b080a51352 0x1a245bd40a58c62)))) (q (q (w 0x1d2604b81ce8a73 0x6ac632c6cf12c1 0x6444d280a5134e 0x58c2d9853309c2) (w 0x328442440a58356 0xf5433289610d4a 0x26b4258831b0fb2 0x18c403c80a50fb3)) (q (w 0x1f62052c1ab134a 0x1e405286dd0e22 0x6440d589a50c62 0x1a2c1e38708814b) (w 0x1f6636789a68d17 0x6443218c65134d 0x52c1ab014a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1703885830509216145507382959587332),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,130868728892618215167950853),(44,113260906135695),(49,69822771754588833749991559),(78,1121523314164293729),(82,72846193162283883971289113),(95,136904701436071),(105,10404368998033204142103),(112,1121523865061073049),(113,12081062043),(165,118477903297335521668382726),(179,1535741218305245192),(201,130857119236286),(206,9224371956933029240979),(213,68916704633190422705152025),(224,1711429987586506781),(238,10551758312384208519190),(245,62870636590030026458628232),(253,14363033684),(272,80273342496803),(287,10773132750418941878276),(288,10773348923201055662084),(289,10773348927599370608644),(300,810742502202318980),(301,1026915284316102788),(308,10847144907794660253702),(309,10847144912193109417990),(314,105014636109975),(315,126455515504774),(317,1126021966526472382),(319,29058646076),(327,122602056810556),(340,1080987069898653895),(341,14794766160564486242338),(354,208913987674157),(358,77682671199487146320101417),(360,131956697014313),(362,1896074823731028036),(373,1261038134985170951),(377,999917329072046230),(378,128452426897000134244352014),(384,8560329705973257404550),(413,102266662445202),(419,454910295165706269),(426,62871189992352237745176712),(445,2292169806060729590862042806558728),(447,1950092727538901018),(451,138001394270364),(457,75564874335441879479607453),(473,187470759501844),(485,1004420928631373854),(489,4169419074802419204144),(492,80273342496835),(495,887298196832829572),(496,896305396087570564),(497,950348591616016516),(498,124804368744580),(505,163279154626568),(506,11953940565911115702276),(511,125358554316997),(512,116561924366468),(513,125358017388676),(521,12027736550504854511622),(526,15034138720),(527,126457663250566),(540,13577312602189506150448),(541,15053020595190753755202),(543,923326993851793540),(545,154485410668564),(546,932334193106534532),(549,986377388634980484),(551,119860593524899),(579,124825649582289029129879566),(623,981902380739747986),(644,3579091736498750930966),(645,2531609),(668,633898146528867669124033667276),(670,1878052727834763290),(674,235299515310100),(712,12913148744694349021214),(750,15436906723),(767,193520556818461),(770,1715930838636208196),(773,486445941139210300),(823,13429734148748914294828),(828,131957301805228),(829,130307430383788),(832,1648378493358686254),(837,1153058959734988959),(842,1080995317645164718),(853,636376444459064147031975338120),(885,1017933926403367090),(909,14351864145614343290884),(910,46733270949908),(911,14499438098204019703812),(912,270245116378267668),(913,62870636653085369849487502),(914,983009019136208714960434618393),(915,14942159955973048942596),(916,117658213605404),(917,15089733908562725355524),(918,9924825742699498405954),(919,180871340670984),(920,9445818464106941358256),(921,14352044302795457003554),(922,59379802611780),(923,8560320698774472663204),(924,14499618255385133416482),(925,11843318661460032880688),(926,8449599696438547349637),(927,1121523864994226360),(928,3219725),(930,3285261),(931,247718872306884616),(932,66498484090639526938181777),(933,3514641),(934,3547409),(936,3252501),(938,1589800907581939737),(939,3350805),(941,1744450650320982405170890815881220),(942,89464347758918367367462917),(945,169335864131637),(947,3514649),(948,123159664394295),(950,3837359667078345834504),(951,18858098748),(952,27808430103906763598364684),(953,3514653),(954,3547421),(955,3383583),(956,3514655),(957,3547423),(959,3252517),(962,3252519),(964,2548009),(966,176473294159880),(967,3481897),(969,3547433),(970,1860020734991491098),(971,1878035133500973082),(972,3449113),(973,14352044320389790793794),(974,14905446625006743552034),(975,15089914065743839068194),(976,14499618272979467206722),(980,125355601207437),(981,4169180355983011160084),(984,3547445),(985,3579082728199984422941),(989,3547447),(990,14942340130748496445506),(991,3252549),(992,3285359),(995,14757679017633627095070),(996,3350847),(997,80273342496875),(1003,3547457),(1004,126458199195703),(1005,756685010740740136),(1008,1026900988382969956),(1010,176478126587996),(1012,3023177),(1013,3481929),(1014,5704687645),(1016,954843394345042004),(1017,1080944183911415920),(1018,10920927384338228887577),(1019,963850593599782998),(1020,80273342496822),(1021,1035908187637710950),(1024,175925887311889),(1025,1153058409375506585),(1027,436899746759016496),(1029,130856783405215),(1030,684627416702812184),(1033,1008886589873487968),(1034,62129185718357),(1038,15033172055),(1039,810728206269186100),(1041,31433842382079911780335624),(1042,122609975451678),(1043,1914085371533500457),(1046,163281637965872),(1051,13540387581146570522690),(1052,657604719426961424),(1053,508966136084504593),(1057,3481969),(1058,1387164214124421140),(1061,1387164214594281513),(1063,3449209),(1064,186923151433795),(1068,68915560935102388437680265),(1069,1878056573977665577),(1070,15975348768584749072420),(1071,1117012568181407864),(1076,1878126396523216931),(1081,46732801343517),(1086,59377654865956),(1103,508962287257034793),(1120,77380144857964065217847501),(1136,711649014467035166),(1153,1053966022829768839),(1155,1130504673687732372),(1167,8449437547607555735699),(1175,25300549692),(1187,1657386792259461137),(1198,125352446599222),(1209,12080873533),(1211,9445818456959310561487),(1213,229255758520380),(1215,202867479453756),(1217,1441182120885346333),(1220,9150296695275450998807),(1222,32988905996324),(1224,1116972980930379896),(1260,175925887426591),(1261,3579082719952841613320),(1262,2892057),(1263,828761848849604741),(1264,6936804533563372503173),(1265,6936804533563372576901),(1266,6383316631413488566420),(1267,59380138156052),(1268,23958749276),(1269,508962289404780580),(1270,3416421),(1271,3468379737509561810952),(1272,3579060201952221798408),(1273,12618009843414641926169),(1274,1387155418501259289),(1275,972895731106570438),(1276,3383639),(1277,3383607),(1278,2287643984011888607240),(1279,3416445),(1280,3121505),(1281,486442092378947664),(1282,59380138229852),(1283,7564052382712138514580),(1284,176473294143496),(1285,131401304367238),(1286,140753462083795),(1287,544759509646406076895413289100),(1288,9150274186628532469809),(1289,176478126571600),(1290,972895731106177177),(1291,10920940892388331929625),(1292,235852828254302),(1293,3121521),(1294,4169459615997977395280),(1295,169328347684889),(1296,8117540287063797440665),(1297,2531613),(1298,3121473),(1299,262472003637517751443241058334),(1300,194065480187912),(1301,833250051756556328),(1302,8634103167071704154212),(1303,193520556818517),(1304,10920981424784978264089),(1305,436899746759032880),(1306,3416405),(1307,2892117),(1308,3514721),(1309,2892097),(1310,176478126587984),(1311,2629941),(1312,12101573074642400837702),(1313,3726481016211246317576),(1314,3449173),(1315,8302007728900404404374),(1316,131955757547575),(1317,279253416688271382),(1318,2287643984011888607252),(1319,689132662241525788),(1320,55616454474037645878132872),(1321,689132662241542196),(1322,2150158270771006118241827568320546),(1323,1085498914319466658),(1324,67102393472023290916814995),(1325,508962288934559769),(1326,990910679707459732),(1327,228704928890960),(1328,65287861030954679275782280),(1329,23958749244),(1330,23689936944),(1331,436900846270660656),(1332,833250047327371304),(1333,3416373),(1334,4169401061505099153430),(1335,2793781),(1336,382843355278901268),(1337,1535786853541388356),(1338,187473242849360),(1339,229253879201812),(1340,20737130544),(1341,1072152791923878980098740920328),(1342,3514709),(1343,1153058409375244457),(1344,725165861937872926),(1345,7047444454062500708488),(1346,8302007728899599098006),(1347,9445746394416664535193),(1348,702608274738061333),(1349,70126220762169645747732615),(1350,270242368672964630),(1351,1044961022799618212),(1352,65288783476248604570755208),(1353,7822108621017824526366),(1354,77380144857964061660651685),(1355,1126030763626029235),(1356,59377654865940),(1357,50581561843732),(1358,53329870954521),(1359,6174449700),(1360,414364154623983636),(1361,508962288934756377),(1362,2629913),(1363,1153058409375604951),(1364,270242367599198228),(1365,176475643224084),(1366,270246217769017364),(1367,186922681212948),(1368,15348200033265623105584),(1369,25503178812),(1370,62870046267194771252543621),(1371,17181794526),(1372,62128917282876),(1373,68010268698602297288614048),(1374,208914793406524),(1375,1153058408905760952),(1376,486439342995701820),(1377,1121498015665127448),(1378,972895731307806868),(1379,62870636662092569238446216),(1380,3449161),(1381,25568985148),(1382,990912328638914717),(1383,2531625),(1384,17613853160286055090968586459025743899),(1385,65288783381671362859958405),(1386,2629929),(1387,1153058408905744568),(1388,32988905996308),(1389,10201260056),(1390,66498890031626622660476981),(1391,101716906410025),(1392,21475229725),(1393,23689936956),(1394,25502122037),(1395,1121523864859771033),(1396,1477288986652835910),(1397,89464348029142593159110694),(1398,3837359668177857445896),(1399,31435023095307165382156296),(1400,3837359668177857462280),(1401,684626310949175305),(1402,103366442524835),(1403,1121517267924459668),(1404,72544183298065269352136900),(1405,72544293978515964895240328),(1406,12101573076292473503812),(1407,3449129),(1408,3023145),(1409,1265568675265019912),(1410,25503309884),(1411,1121523316177813670),(1412,8818597636552047034530),(1413,27985150012),(1414,1130504673687797908),(1415,23690182716),(1416,53332488618044),(1417,594281949577750686533309530245),(1418,20669964324),(1419,27985281084),(1420,55531511914549),(1421,436899747094724676),(1422,887262459080646736),(1423,1535784652907249672),(1424,8302007728900404797638),(1425,436900847075967036),(1426,194069977014340),(1427,1013430327178879174),(1428,13134550210372348321833),(1429,1531277205324603421),(1430,209463475404880),(1431,229254349103172),(1432,186923755413524),(1433,62129185759324),(1434,186923486978115),(1435,50583239688252),(1436,1603336997244936233),(1437,117657945169944),(1438,846777897162416149),(1439,14362771508),(1440,169330495365145),(1441,187473242865749),(1442,187472437223449),(1443,53332018634777),(1444,20669964308),(1445,22884556820),(1446,53332018634772),(1447,50583239565337),(1448,131956697047094),(1449,7248265276),(1450,6174523452),(1451,53332622934076),(1452,34088887427108),(1453,34088887427092),(1454,62128917282869),(1455,193521630584924),(1456,279249566853939220),(1457,5192853998655932791576339200704668),(1458,12080308276),(1459,9445818464106941382829),(1460,117661971939383),(1461,999917328869679127),(1462,1607842246274088968),(1463,1153058409375523029),(1464,65288783476258500376731781),(1465,187473981046844),(1466,77379554463065167451390111),(1467,77380144799408473029337248),(1468,77379554463061318959366301),(1469,633898146676450631113330262220),(1470,77379554476576516559077533),(1471,1071983720075149383),(1472,3481957),(1473,138000387637410),(1474,4169401048307872350216),(1475,7969822190145161576581),(1476,208914793070637),(1477,154488632213564),(1478,3514697),(1479,2695465),(1480,3547417),(1481,186926976696405),(1482,62129185398825),(1483,153941761531912),(1484,186923755470933),(1485,810733700538114069),(1486,3121493),(1487,1121523316177961144),(1488,1589827848435712068),(1489,62129185456169),(1490,14647012050793696116740),(1491,6174449684),(1492,227806659853971122604187262984),(1493,153941762547737),(1494,1026938370368839766),(1495,208913383694381),(1496,633898146676450631113330000044),(1497,153934379556884),(1498,12101519014403300991001),(1499,1013431976379195542),(1500,70126220933327874010955926),(1501,25503309916),(1502,14020570457042058510428),(1503,67102393593621030745907350),(1504,1017933926738911410),(1505,8560329705971109666951),(1506,1026919676791791668),(1507,153941761531924),(1508,125350030385206),(1509,208913383923781),(1510,1531305793096949828),(1511,7969952822025031950489),(1512,95668787273862),(1513,70730683680981960566825122),(1514,12101573072442370629640),(1515,12101573072442370629657),(1516,1387155418031349785),(1517,4169450606598893994032),(1518,3837359667078345818120),(1519,14610298719827390726178),(1520,154487558414356),(1521,1044961022799282245),(1522,1044961022798503973),(1523,436900847076155412),(1524,508960090381525012),(1525,14610298737421724516418),(1526,711616573504430103),(1527,4169419077553211744326),(1528,3023201),(1529,8633927506343123763357),(1530,176478864769084),(1531,34156139369260889183748144),(1532,3837359667078345834564),(1533,140753462124734),(1534,2924873),(1535,2924841),(1536,89464348038150891455676424),(1537,828761849185280148),(1538,579412160225387115235467567237),(1539,2695449),(1540,66497856775238581375606917),(1541,1022420481855627428),(1542,18858098736),(1543,92368640614409),(1544,154487894016080),(1545,564567156693471044646867304605),(1546,186930197864468),(1547,2793753),(1548,1531277205324800068),(1549,27917778992),(1550,117661570228358),(1551,8523368657784918950023),(1552,21542699068),(1553,6174507056),(1554,3394583745769534332948),(1555,193529012559964),(1556,999917878961037335),(1557,102767402575407293557080149),(1558,208914793406556),(1559,16107044951),(1560,1121523864859648153),(1561,124258908332187),(1562,8560320698775009263749),(1563,12101573076290526912520),(1564,235851754471441),(1565,229252201357332),(1566,109413085282471),(1567,1022418282630906004),(1568,117659018911784),(1569,141303955193910),(1570,25502253109),(1571,1261037034399662085),(1572,10920927384338228887560),(1573,7674552683927042113669),(1574,103915929829531),(1575,968391031027835033),(1576,1013428677844189334),(1577,12101532530699741241361),(1578,103915594285212),(1579,1711427237733433373),(1580,8449437547608159715461),(1581,1013428677844287638),(1582,117658348609669),(1583,131951059410985),(1584,176479200387132),(1585,636369190424472543453699539080),(1587,72846082459336082153635976),(1588,66497856797758229383905413),(1589,684626315781480472),(1590,6051198665896525602885),(1591,186922681409565),(1592,1071984270167023814),(1593,7969952822021810364549),(1594,8560320698772593418404),(1595,25300549680),(1596,10469482550),(1597,9445818455308029493410),(1598,1130533264211607716),(1599,77379886531457549583270047),(1600,7896021713497137275014),(1601,4624934140076169162931527503552660),(1602,1445708812404367385),(1603,12544200348022021005337),(1604,12101573076292473487368),(1605,193521630584917),(1606,1265562078530797588),(1607,3394583752915957219336),(1608,3394583752916225695752),(1609,3579051193653321211912),(1610,34155991781797500624904217),(1611,968389381894357087),(1612,1153058408234655928),(1613,119988322814686348131360772),(1614,123314603042287727034376258),(1615,1585320401323122719),(1616,1072087508416986776079123554312),(1617,175929444237353),(1618,1657386792460812336),(1619,1333122667527872547),(1620,968373436358566035),(1621,229254684647492),(1622,959366236432547868),(1623,1878060425221546052),(1624,1117018059497611305),(1625,1531277205727518788),(1626,1585320401255964703),(1627,1261054626988498963),(1628,9150589481488167305336),(1629,8412688192243149996164),(1630,67103315944335515105501319),(1631,62129185300509),(1632,959366236432547907),(1633,8117540287063797440669),(1634,1661885442473623560),(1635,8117540287063797440645),(1636,61150491679154695724429164440912732168),(1637,8855419053362740494448),(1638,29058629680),(1639,66527433293872),(1640,9482671416008819392678),(1641,99135754586077220890288153),(1642,13577871053491706593360),(1643,1585329197751697485),(1644,1603406818918072355),(1645,111225344855152483168288847),(1646,153934379556886),(1647,1603406819253616707),(1648,193520556744784),(1649,25502244924),(1650,74961555258889419034435704),(1651,229255758520412),(1652,9150553421901131186296),(1653,21475319839),(1654,229254953140309),(1655,208913383956557),(1656,11252991298412252332066),(1657,107598382910851807147368453),(1658,3837202016899514548232),(1659,64382642513860942950875268),(1660,1396146124343336982),(1661,180876173025347),(1662,25502244956),(1663,131956831289399),(1664,9224489056570990903486),(1665,1261054627659587589),(1666,25502122043),(1667,3088665),(1668,9445818460808339390640),(1669,208913988026445),(1670,18858582120),(1671,990910129817288852),(1672,126458064961591),(1673,21476384830),(1674,8412688192243150266515),(1675,12101532530699875459097),(1676,1703885830509216145508482672541700),(1677,15435587639),(1678,108312969494662),(1679,107598235323384022354599972),(1680,89464348029139843910148101),(1681,10920940892388331913241),(1682,62870009391721022342922376),(1683,235846922059796),(1684,31433842382078812268691464),(1685,3088713),(1686,1085495069048881318),(1687,59379802406960),(1688,8117535783463230546077),(1690,4888615378418441827110964914389128),(1691,589386341519741986469525927488832776904712),(1692,175925082054687),(1693,1603372184033337412),(1694,62128581378093),(1695,554663938795137382185669197972),(1696,1121528813937418453),(1697,72845418376549429549342860),(1698,1121528813870366817),(1699,194065480204296),(1700,140754267521087),(1701,126458199482454),(1702,1085495069049110694),(1703,14905446625006944854050),(1704,14362288214),(1705,981902380337037398),(1706,176477790969924),(1707,279249566853922824),(1708,67103352950441140932509842),(1709,508962289740021789),(1710,1477288986652753928),(1711,15772467255),(1712,154487558414404),(1713,579424855201029313284707827860),(1714,8634103167071704154309),(1715,77380144785875131272806559),(1716,6174523421),(1717,6510067741),(1718,3800308532600855928854),(1719,3800277003554703794198),(1720,7969952822025031950483),(1721,31435871618512959398289416),(1722,16108011632),(1723,15436906596),(1724,1080995317645164735),(1725,968389929234120836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751764,get4 s2751764 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751764 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15743528d371091 0x12c403c8665197e 0x26b43188c950636 0x26944ba833d014a) (w 0x2fcc1ad40a58356 0x1b0c1af41918252 0x1c4436e4c658f52 0x34de09d88e49a67)) (q (w 0x104a6bec55d13d5 0x11fc2de4d7f8fc6 0x34e26c0c4a10852 0x19ac2f24d83861e) (w 0x21444b843eb87d6 0x361e20285149b0b 0x10cc21480690825 0x362e4ff8d0a9b13))) (q (q (w 0x363609d83bf03c5 0x10a2678ccf10641 0x31a6c7c3dd07b6 0x1ac26c8c0c9005a) (w 0xc541eb4d938d06 0x36562c685bc862b 0x2aba6cbc5a30a29 0xefc1b44aaf946a)) (q (w 0x2fc3084d998276 0x107a6cec60f1b37 0x36863018d9f8926 0x15ac06a800f07c1) (w 0x17c27d84ff0ae2 0x12442898c1c9b47 0x14a4370451380be 0x1604220857a9b4b)))) (q (q (q (w 0x160651c88548af7 0x2d26d3c4b30b79 0x2d60ff81fd0606 0x2cda181c7130dc1) (w 0x33144a34da987da 0x29f42754cc5896a 0x36ae6d0870689d7 0x10ba335c66b0de9)) (q (w 0x15420f4dad87da 0x149c0aa8a469b5f 0x2f0e0298bc2948f 0x2bc26d8c5310605) (w 0xe8455e4db3881a 0x36de30286f69b6b 0x31ba6dcc3a10cca 0x2040c44dbb946a))) (q (q (w 0x36fe38886e49b7b 0x370624986030d29 0x370e18f84b717ed 0x371628b8491083d) (w 0x61a6e3c4db0a32 0x372603d820d02a6 0x372e3518bf10b7d 0x373601e85ed04b5)) (q (w 0x373e0c180510311 0x96a596cb2d0ded 0x374e1ae8dd19806 0x17ca6eac0950195) (w 0x24fa6ebc67304a6 0x2743084dd98c66 0x162c2de4ddb8c1e 0x377e2ed85f29bbb))))) (q (q (q (q (w 0x378638886490dbd 0x378e08c808102fd 0x379631f85db0be1 0xbdc0604de78cc6) (w 0x14626f4cbd10156 0xfb46434deb89a6 0x37b625886a4990f 0x37be31f85db1bb5)) (q (w 0x29726f8c63f0dbd 0x49462c4df38a3e 0x37d61f684ec98b3 0x2d7c500ca010ded) (w 0xf5a6fbc5610cce 0x37e61d28baf975e 0x21ea6fdc53b09cd 0x37f610b816d00ea))) (q (q (w 0xf526ffc5db0d89 0x2e341b4842f04fa 0x20ac41487d70f76 0x37fc4be8b390c62) (w 0xdc428a892d083e 0xf6c1ee86cb131e 0x349c3d7427d877e 0xe7c07b87209a4f)) (q (w 0x22740ae8199117e 0x152c2a485170262 0x237c098827c8e43 0x111c390851702aa) (w 0x256c2a4854b0a9a 0x2d0213ec33d01c6 0x2d1427447218f62 0x148444e897101fe)))) (q (q (q (w 0x9f2700c3db0a52 0x152c700851701ba 0x1e4649427d8a92 0x14844bc89711c03) (w 0x37445f85170a4a 0x152c2a683db033a 0x13f2701c5430a92 0xed2702c4fb0076)) (q (w 0x15a46474e0785be 0x25c407c83db00f2 0x5740cc88bf198e 0x150c2a4854b0a2e) (w 0xdb44968e0307b2 0x9f44a2836f113a 0x5b460b88509c13 0x66446f813b0aba))) (q (q (w 0x25c403c8c93117e 0x3824292852112f2 0xdbc1b6889d125a 0x256c1ed827d128a) (w 0x38c3438c0484fb 0x25f44c58dff1bde 0x1d943f58bb517aa 0x4ec28e816d083e)) (q (w 0x6640cf88df02ba 0xf6c4c3890507ba 0x152c2a6844712b6 0x14944bc827d0a92) (w 0x227470183d900f2 0x324c45f4c058a52 0x22744b88079180a 0x1494294852112f2)))))) (q (q (q (q (q (w 0x32340b44c0587b6 0x324e07c855f191b 0x25e4701c7130ba5 0x7940cc88bf1926) (w 0x4c41ed816302ba 0x3741ec8e0512e2 0x152c2a185490a2e 0x15a41df8d6883cb)) (q (w 0x1332704c8df1ad3 0x174c2e880810e2e 0x22fc08c82150312 0x152422084471c12) (w 0x152c2a18e0512e2 0x21ec2598b1a9c13 0x4641ed81890102 0x35541ea4b1b8aba))) (q (q (w 0x84c43d8d558632 0x2c6e1ed855d1636 0xefc58d8d6b117d 0x55446f8e0912f2) (w 0x38144b881e5113a 0x301428b80dd07b2 0x150c2a4854b12b6 0x2145694b1b84fa)) (q (w 0x324c0cc88be95a7 0xf6c09880dd02ba 0x191c20f4c05913a 0x111c29485150dc6) (w 0x24b413e85490a96 0x79444e427d9636 0x28dc42841e584fa 0x262c58dc55d16be)))) (q (q (q (w 0x1524223841f1a8a 0x14844b8852512f2 0x301428e4c9383ca 0x14844bc89711926) (w 0x152c13e81e50a4a 0xefc1ea41e58a92 0x152606b83d884fb 0x794602c6d112e9)) (q (w 0x13ac2a241e592b6 0x324e33e8dee89d7 0x80a428c56910a1 0x1522704c70d060e) (w 0x14b451045498242 0x237e09d88de9443 0x1752705c39f117d 0x1b2c4c74e0d898e))) (q (q (w 0x7964ad81e51c1f 0x38461b5824d06c1 0x256a709c6830e0d 0x148c50a4e158d96) (w 0x166455d4e1789a6 0x386604d8a0e9577 0x1c3270dcd2b085d 0x387e3448e1d8b3e)) (q (w 0x388600c800f07b1 0x40c1a14e238976 0x389e2598bdc9c4b 0x388a714c2dd04b1) (w 0x49c1ec4e238982 0x1ec41a140d781ae 0x38b61ed8b289c57 0x301242ec85d1055))))) (q (q (q (q (w 0x1b440524e2f8a52 0x1fba719c89d1c63 0x1d44ed4e35999a 0x175a4edc3db07ba) (w 0x1ec44154e37897a 0x146271dc3451c73 0x145a71ec5170922 0xdbc4a24e3f8a42)) (q (w 0x390e1b7835a9c83 0x288e1a18a23035d 0xf6c275c10309d5 0xeac07b8a229c8b) (w 0x391e23384fe9447 0x134c57b85211a7d 0x391e72384fc9c93 0x301269fcd3f09f9))) (q (q (w 0x25146608e499c92 0x22fc4bc85651446 0x15247244a238316 0x30122a4ca23113a) (w 0x33064ad8a2389a6 0x8dc59c8e390681 0xdbc49689450742 0xcc4be818906e2)) (q (w 0x13f427f81b507fa 0x263c1ed852f1982 0x33061ec80d71c2a 0x32a724c8670de5) (w 0x2d7c24f898b065e 0x392e4ed887b0b7e 0x34141de866519e1 0x27fc1e883d70dee)))) (q (q (q (w 0x392c41088170fae 0xdcc13c8a9f0476 0x2614480833d0742 0x240644e89db12b6) (w 0x18c464a8d351315 0xdb41c7892d034a 0x6ec480894506be 0x347401981b50372)) (q (w 0x25f44c38e47001e 0x15444ed887b07fa 0x13fc660889d09fa 0x256c0f2854901ae) (w 0x25e41ec8e15131e 0x24b45878e4a871f 0x25141d08a9f046e 0x34744be838f06c2))) (q (q (w 0x6e40da83fd0066 0x13f427f85510376 0x330444e83d901ae 0x79470a898f0a92) (w 0xa6a0dac97912b6 0x6d20dcc22f0616 0x27da0dac95b1446 0x1484602438f882a)) (q (w 0x38544c781b51203 0x16a471f41b592b6 0x643688975130b 0x39406e89011c8e) (w 0x261c2a480d7036a 0x38544c781e512b6 0x1c445af898a81af 0xe441c5870e81bb))))))) (q (q (q (q (q (q (w 0x15261958730836b 0x262c480cd451a35 0x276e4b889791636 0x160c4bc8b431669) (w 0xf524edc97113b6 0x276c4ad4a238632 0x35e06b8e15131e 0x31ea4edc9871c45)) (q (w 0x8540d082b10716 0x24144ed85d7150e 0xe441c5870a8343 0x2a1e38986dc8723) (w 0x346a54fc59b1809 0x325636e8b438c7e 0x6844c5889f12fa 0x25141d08a9f0e26))) (q (q (w 0x14c41b8836f125a 0x38544c780d71b62 0x1b720d0c95b03ca 0x18fc36e41e58c86) (w 0x33062b88502953f 0x38544c78a8701ad 0x34d62928c0499e3 0x2bda711c6cf12b5)) (q (w 0x3dc4b888bf0ae6 0x2602725c0e901fe 0x393e31f8e4d9c46 0x38b671682371c75) (w 0x38b449686471c99 0x25d47258e4f12fa 0x34d467886190da2 0x68444e895b128a)))) (q (q (q (w 0x33c670a898f01ae 0x262c66f807916d9 0x177c1ed83dd0c86 0x24b468d8e3b8c32) (w 0x30143898abf06da 0x392c69a86dc9c97 0x149464a4e4b8e26 0x392c4be86d112ea)) (q (w 0x68444e871319e2 0x256c70a898f01ae 0x68610885d681af 0x145a64ac4d90349) (w 0x2272678c51500be 0x149429489790356 0x3fc7164e4b8a0a 0x14a4725889d128a))) (q (q (w 0xf7457e4e2d92fa 0x105c28d4e4b87b6 0x2272727c15b1c9b 0x14a44a284e901fe) (w 0x39461ed86dd14fe 0x394e269852119e1 0x39562ed862b12f9 0x184a72bc2710c25)) (q (w 0x39564c5841b1caa 0x24b272cc6fd0a35 0x262c72a82710c6e 0x396e0ad851c9cab) (w 0x397629287170db9 0x38b449682711a59 0x106c699852112e2 0x30fc4a24e5f8bb6))))) (q (q (q (q (w 0x1b6c07480ff045e 0x27b472884e90bd2 0x392c49687e7146a 0x14a44b8889d1c5a) (w 0x39464be83db0a42 0x1464678805d19a1 0x397c4c58e510dba 0x176c35f841b12f2)) (q (w 0x397e2928a869ca3 0x33ec4b84e519ca2 0x396267dc5211b1e 0x3944309860f00ba) (w 0x106c36e8d331caa 0x398602e85189cb3 0x262c72a84b119f5 0x396420d860f0d06))) (q (q (w 0x3944318897c99f7 0x9c44968cfb0bb6 0x34b472a8e5099f7 0x33ee20d8cfb0c26) (w 0x38b62908e2d12e1 0x392c3f389ed19bd 0x1864321863f1316 0xe4464a4cfb99f6)) (q (w 0x166c389815b19e2 0x33ec4bc852518a2 0x256c36789810836 0x174a06bc0d70022) (w 0x19dc12c4391842a 0x325610585d298a3 0x33ee1ed80ff09d1 0x1c2a725c07502d9)))) (q (q (q (w 0xd0a6bcc7071af2 0x35c6024e5181d2 0x28410140d792b6 0x35c7074e55876e) (w 0x105c28e40d792b6 0x398e344870c9cb3 0x3612732c6bb19e1 0x37f26c2c5510ae6)) (q (w 0x276a46fc20b11be 0x136c07349db802a 0x37f60a8810f066e 0x13f2733c59b0b9d) (w 0x547104e6989ae 0x12ec4c389da9c43 0x1ab634186ac93b7 0x39324c3c9871c41))) (q (q (w 0xb8433c4e2182ae 0x39ae2ed85f49c9b 0xf6c1d9c3b309d1 0x164c2cc89869cdb) (w 0x1654373854e9cdf 0x39161d58e449ce3 0x1b82739c36f0605 0xe945c44e7586de)) (q (w 0x15d410585d09713 0x39e63218d1a9cef 0x25f41b78e3b1139 0x38ee36789810c7e) (w 0x176273dc21506e5 0xd047058e7b1b0a 0x20ac41487b114fa 0x38ec4a28b39046e)))))) (q (q (q (q (q (w 0x1b3c4c0863f12fa 0x263c4ad83db04f2 0x191c68d4d859c2a 0x3614705c92d1a37) (w 0x38544c7895b0dc2 0x361670a898f0dba 0x1a8a0d0c5a10341 0x19e271dc31f096a)) (q (w 0x1c4c6c24e7b85be 0x22fa6c2ce15131e 0x15ac2b689711752 0x2ea61ed83dd0aa2) (w 0x214445f88df1c05 0x2e4470a898f12b6 0x10ac3f38a350fde 0xf741ed8d85093e))) (q (q (w 0x1354738485180f2 0x2ea406b885112e2 0x21466c2849f00f2 0x256a46fc4d919e1) (w 0x237c4ba8ba98da2 0x13f408883d89c07 0x39f62b584d51c0a 0x22fc3708e451c81)) (q (w 0x171e2a8856d0b8e 0x301245fc0d71ce1 0x25c42e388bf09b2 0x214444e8e031cfa) (w 0x361470a898f12b6 0x97430b8980917f 0x1fbc3c982870d9e 0x18dc18e8077085a)))) (q (q (q (w 0x1234244898b10f6 0x22fc4c389db097a 0x127c4ad83db07ba 0x2c1c66f48bf9b0a) (w 0xa1c367825d1302 0x1fbc3f3879313da 0x18dc18e8077085a 0x12f4244898b10f6)) (q (w 0xf6c1ee898713b6 0x214444e4987893e 0x153c2b589710b8e 0x35c45f86b90d7e) (w 0x38544c78d85130e 0x39bc60240d792b6 0x1b7206bc95b01ae 0x38544c785c79a36))) (q (q (w 0x35e06b892d12b6 0x35a428c6470dc5 0x35e70a898f0e26 0x260245fcb8d1b1d) (w 0x27b466f86cf1bca 0xf7403b842d0fce 0x171c496863707b6 0x127c70a898f12b6)) (q (w 0x13044c5846508c2 0x361406b84c310f6 0x35e70a898f0e26 0x263c06b8d3512b5) (w 0xdbc71940d79c2a 0x171e06b897912b6 0x171c3708e2d1809 0x256c5a1861912b6))))) (q (q (q (q (w 0x2ce445f88288b8f 0x388c4c0863f12fa 0x18641ed85c7128a 0x382c06b89790962) (w 0xc6c35145c792b6 0x26046f7867d117f 0x38b45c688470d9e 0x256c1ee863717ae)) (q (w 0x25e42588529113a 0xe84736498781ae 0x24b453f894501fe 0x25c4294889d130e) (w 0x2ea44ba8b6f0dba 0xe8437b45c78b8e 0x27b45a18cde930f 0x276e30c8d8f0fce))) (q (q (w 0x2d0e2908b1b12e1 0x2bdc70280d507b1 0x160c2a8851719e2 0x37626985bd01ba) (w 0xf5c1a0809d0371 0x251437e83a10a2a 0x26044be836d1bde 0x18843158065125a)) (q (w 0x2b24214842b17ae 0x208440c87d70f62 0x25c4269873f01ba 0x276c1ed83dd1636) (w 0x25d45a185c712b6 0x37606b89791752 0xc6c31b8e351b1d 0xe843718371125a)))) (q (q (q (w 0x37444e80e1128a 0x25d406b89791686 0x12c44ad89db1752 0x262a06ec0d712f2) (w 0x256a0dcc0dd1a66 0x171e06e898b1cf2 0x6e24edc11d15ed 0x6e64ad8e2f0b8e)) (q (w 0x171e26280970195 0x59e07f816719f5 0x1b3c4c086831bdd 0x2ea406e898b014a) (w 0x227406b897912b6 0x209448049818372 0x26044a281670276 0x3744c58b6f12e2))) (q (q (w 0x2ea44ba80d712f2 0x256c0dc889d00f2 0x39e406e898b0e22 0x59e06e898b12b6) (w 0x193c5d48d4112e9 0x3744c58167125a 0x2e4407f816e904b 0x20944b88b351012)) (q (w 0x35c4bc81b9113a 0x25143888a7e9203 0x59c496864f1202 0x17a2480c0dd1316) (w 0x15744be85bf084e 0xdb4150822f049a 0x20145c0864f07b6 0x19459a8a35102e)))))))) (q (q (q (q (q (q (q (w 0xf6e03a887b065e 0x24041ed8b411289 0x25c459a88090f62 0x22740b3892d104a) (w 0x25e406e898b0372 0x9e432940d781ae 0x59e2c585b881bb 0x29720dcc41f0a29)) (q (w 0x383a1edc1230a46 0x145a06bc95b01ae 0x168c28b442789b2 0x19c42f8465389b2) (w 0x17d471485f0904b 0xc6c666487b8d7e 0x24062c58a6c913b 0x1b7a496c52f0dc1))) (q (q (w 0x25e6321895b8e22 0x6124bec12306b9 0x39424c0c0330076 0x43c1ae498b8742) (w 0x1e141354b1b849a 0xb6e16d82588f0b 0xf425a1c4f90be9 0x1b344de4ba98742)) (q (w 0x10f425d8538980b 0x643f845398e2a 0x337e4ce8015001e 0x2fcc1c9c3c50725) (w 0xcb419382bf1706 0x43c08f87f099f7 0x145c20d8d7a9a37 0x29c0314d358a36)))) (q (q (q (w 0x14ec21d40638836 0x14ac36e4d7b88ba 0x363e01e82589b0b 0x380e07981050e55) (w 0x2032705c6330da9 0x22b400780150032 0x38561c581a29c1f 0x332e4e8800f1995)) (q (w 0x388e06c834f0675 0x1bc4013872b1af5 0x35ee1a086f30686 0x29826cbc4d91b2d) (w 0x19dc2fb4e2982a6 0xb2e16586f69c5b 0x38be183849b0d29 0x29ac1d482cb0681))) (q (q (w 0xadc1d842cb93fe 0x1b444864e33855a 0x2c561118b149c6b 0x23d2720c28111e9) (w 0xc7c18d8871010e 0x2146e382209c8b 0x23d2728c64700fe 0x1e4c43482810c9a)) (q (w 0x88c1128821102e 0x21a62ae8b5f0c32 0x1f443268aff1c81 0xe9c6ad83d7122a) (w 0x23a6adc223044a 0x212405e86a508be 0xc3c887930e96 0x36cc48c42a5854a))))) (q (q (q (q (w 0xa9414088f50c8e 0x21c43a2858b096e 0x81c109875311aa 0x21a46ad88b50212) (w 0x1400182250c32 0x391403281630446 0xe8453c8b148e8b 0x1d4e070874b91f2)) (q (w 0xf5c3a883a1020d 0x1e3c15287d30e86 0x21c447a84b70502 0x22d448682131ca2) (w 0x1d4c30c8d5b0e8a 0x1400182250306 0x1940b180e90446 0x2b3c58a40039c8a))) (q (q (w 0xdc447c88f50502 0x16111822506de 0xa963d78a390b7d 0x1fc042891f0441) (w 0x246464986a28e8b 0x18dc3c9840d1092 0x1d1447a8281170a 0x24541528b1511f2)) (q (w 0x2424258855d13d6 0xc294852f121a 0x8940328e45000a 0x1c4449080e90446) (w 0x1631b8ca68007 0xe5447c8e1111ea 0x1e4c3d883d7162a 0x27ac41089150fae)))) (q (q (q (w 0x2424258855d0b7e 0x1d2a152c2230a5e 0xa96152818506de 0x27ac47c824d1229) (w 0x242445a855d0206 0x1b5c29782130542 0x23d41b8818502fe 0xc2c18f831b10e2)) (q (w 0x1c444908003054a 0x2442001c0e90446 0x23f2001c0030e26 0x1d160aa82a59c6a) (w 0x2c523a5c6d111f9 0xda43da875194d6 0x235411288fd077e 0x23d23a9c1310e8a))) (q (q (w 0xf5418d839513c2 0x27ec49087cd07a2 0x8841df83690e22 0x8940ab815111fa) (w 0xdbc3a288d50262 0xc152875311f2 0x1494181400381d2 0x15941d38b56854b)) (q (w 0x1d4e51a8b308e8b 0x21c60b488698ec2 0x1db23b7c76f02d1 0xc646ab48b58962) (w 0x6f4062491f80e6 0x2ffc66c41bd8192 0x245418d8665194e 0x1864323863f11ea)))))) (q (q (q (q (q (w 0x29e62978bce93c3 0x245433289e919b1 0x2b3e1f685e893d3 0x5a2649c9150446) (w 0xc6c4904cd99a1a 0x356e36588fc9aaf 0x10026d9c6c306b9 0x1b3c48c4e3584ae)) (q (w 0x1b7c32389189c83 0x390447e4e458d9e 0xde613c83789c83 0x18a492cd5b1249) (w 0x181c28e406380fa 0x27fc5de46078d8a 0x205c2ed824d177b 0x15744f58b5f122a))) (q (q (w 0xdb4323873f1212 0x2464368890d0446 0x248438989110d9e 0x1a8a48ac8fd0e22) (w 0x12c451889eb9602 0x2946f7867d0c6e 0x1b3c48c86d1044a 0x248418d87131222)) (q (w 0x23f448a88f50e22 0x15741ed8908844b 0x2e7c30c89e90aa2 0x224c1b785290dc6) (w 0x1c444888921044a 0x2464368890d0e26 0x3692112c8fd0d9e 0x27ac653491586de)))) (q (q (q (w 0x248431b84b10636 0x2946f7867d0d06 0x1b3c48c836d11ea 0x243411289151126) (w 0x6aa4f4c8fd0da2 0x391436f88f50c7e 0x224c367891913d2 0x1b444868225122a)) (q (w 0x278449041ab91fa 0x244429286dd0c86 0x243448c82250356 0x6ae47e86d10d9e) (w 0xcc112c4690801 0x1c3c35d851c9233 0x4c42028c9693c3 0x27ae38986de93d3))) (q (q (w 0x139a580c36f1259 0x6ac4924c978aba 0x356e25985be8357 0x17cc2fa846915f5) (w 0x39462498c1c9c8b 0x1d4447c4e6d8c22 0x2c5447c47518356 0x1a0c6ce4b158356)) (q (w 0x39e63d88b149cdf 0x224a73ec5310dc9 0x88c5ec83450006 0x329a001c1ab11f2) (w 0x1aec28042239aae 0x355e24585d8994f 0x39ba73cce7910cd 0x39e43794e6f8c86))))) (q (q (q (q (w 0x6ac47c83a10aba 0x24343278e5d1222 0x3fc5d94e798e96 0x1d2c48685291126) (w 0x324a73fc1ab11f2 0x39fc36e86190c92 0x1eb43d78b810ece 0x390273cce7911ea)) (q (w 0x14a436e8e7f8c86 0x243473c8bd91126 0x2f660d588f90e96 0x1ec41d0855d1c91) (w 0x2f6438b80031222 0x2dba001c1ab11f2 0xc48487111cfe 0x34ca001c74b121a))) (q (q (w 0xc1114bd98c9e 0x18dc58a87ad0f1e 0x3812111c0031242 0x2d7c0ac82210aa2) (w 0x23542d68e530a2e 0x1d443e7881713b2 0x23f438989110742 0x24840d588f916de)) (q (w 0x243429084d30006 0x191c72042218e96 0x88611188f50442 0x88e3c787ad0681) (w 0xc490831b0009 0x2442002c7ad0f1e 0x224c07f8713169a 0x23e436e86e306e2)))) (q (q (q (w 0x23d411089090356 0x193464941ab800a 0x1d4611089090c32 0x6ac2928c8b1221) (w 0xc490874b121a 0x1ebc51c82211212 0x2e0400288f50ea2 0x174a001cb150f5a)) (q (w 0xc49240058b36 0x6ae2a885be8007 0x88610c84c70bad 0x39323a5c1211a7d) (w 0x134c71f475188e2 0x23560918d1a9127 0x261247ac71512ed 0x56c03148f989a6))) (q (q (w 0x23f61b58b1a80c7 0x251a484c36f15cd 0x159c6c5490d8c56 0x24860088dc69223) (w 0x334a29cc4490a71 0xc5c69e49258c62 0x25de3158cc4928f 0x133e268843d099d)) (q (w 0x3452268c33711f9 0x115468548fd89ae 0x2c562b38cee930b 0x154e2a9855b0875) (w 0xd12579c07915e5 0x2c7c272423d847a 0x383258fc3ed1637 0xcb435b4b4d8e2a))))))) (q (q (q (q (q (q (w 0x29be53783489917 0x17b601e85ed0805 0x324e25886651659 0x331636486cd1399) (w 0x28b2669c14302d5 0x149c1104a2d9382 0x4ac67b42218b36 0x33de26c851c99df)) (q (w 0x41a685c55709c9 0x41e001871b0e9e 0x90a68ac2c30485 0x47c6de42438efa) (w 0x54408781829a37 0x48c6e8897c9a7b 0x18cc31789c29b17 0x374634786149b8f))) (q (q (w 0x222a706c6f90d89 0x39062588e3f8966 0x1c3a726c6c91aa1 0x1b444d74e798d1e) (w 0x3a067268e7f92de 0x2c2630b865d1611 0x14726abcd570ba5 0x15d42ea4e838b36)) (q (w 0xbc43514e858982 0xe943794e8785ce 0x14402a851a9d13 0x130c25e800e9d17) (w 0x3a3e35f85009d1b 0x16e2748c13d02d9 0x2b42749c5bd08aa 0xc38d4ad18006)))) (q (q (q (w 0x1c7e001871e8e37 0x2e92395c0030e55 0xc3934ba58006 0x1e76001879c8e4f) (w 0x2f7a3cfc0030f3d 0xc3994bdf8006 0x1ce600187388e67 0x1d6a155c0030555)) (q (w 0xc52a475b8006 0x353e0018d4e94ab 0x1a392c0030e49 0xc68c40078006) (w 0x326e0018c9a9a33 0x380a6bdc0031af5 0x128452a40038006 0x22c429189ae9c07))) (q (q (w 0x148429788a29d2b 0x19344de4e959d2a 0x14a44504e978c8e 0x4644c84e999326) (w 0x1c9c3ce4e9b821a 0x33c06881de9d3b 0x1b4c74a8e989d3f 0x3a8607f8b5a9d33)) (q (w 0x732751c087052d 0x2c01c8035034a 0x3a9e39387809d4b 0x12c43514ea98482) (w 0x3c00a88129d57 0x10ea756c9b70032 0x7a40e74eaf8e56 0x31ac45741e9839a))))) (q (q (q (q (w 0xb8416f81ce98d7 0x2f4e1148bd29d63 0x2db42f24eb38c2a 0x3942a581a296db) (w 0x55c74581808347 0xd0c0138ea89d6b 0x106c3094ea98682 0x33c0834eb784e2)) (q (w 0x16242c28bea9d73 0x38961cf8e249d77 0x2dfa75ec12b0a01 0x197468b8a3104ba) (w 0x15460e4b7f8cbe 0x3b0631e86109d7f 0x183a761c2370511 0x197c32e861100c2))) (q (q (w 0x396e20d8e5a9d8b 0x6e2763c0ff02d5 0x2952764ce5309a6 0x21742f346698cd2) (w 0x1e4c5648b7e8bcf 0x217635288491082 0x88e11b82230511 0x17c25bfc22f0be5)) (q (w 0xf826c7c5f31b1e 0x84c0c08119021a 0x18447628bd0821b 0x3b1615c865f0cba) (w 0x2ada63bcc770da9 0x1b2c4b54ecb8b36 0x3b3e013823e9d9b 0x3b464e486cf12d5)))) (q (q (q (w 0xed2769c6cd1355 0x3b561ac835d0236 0x33d276bc2371319 0xe9452a4ed980f2) (w 0x52e38f814a9db7 0x3b7632686651381 0x1bba76fc77f17bd 0x3b2c7694ee18aae)) (q (w 0x19743308d489d97 0x255407f8c8e9a93 0x27041f680a500f2 0x3b960aa851a9dc7) (w 0x36be28c8daf0301 0x20f2730c0611cc1 0x3b4c4e4483d8f3e 0xcfe19f83d69dcf))) (q (q (w 0x26aa553caa71355 0x2d1c368899d16de 0x25541b888ad12d6 0x1b445534ee986da) (w 0x2a9e4b58ee9136e 0x25ac5538ec51abd 0x19842d0870692d7 0x25ac36f4aa78cba)) (q (w 0x30ae51a8c2a92d7 0x197c32e8ddb1da1 0x357c38989b69abf 0xedc5a9496b92d6) (w 0x2d7c65588169abf 0x3ba620184fa9d8b 0x15944ce89db119d 0x3b4a4edc5510aba)))))) (q (q (q (q (q (w 0x17941f6899d1932 0x12c42de881713da 0x270433289c90c32 0x35e42c189d10c9a) (w 0x25ac323864f0cc2 0x3b2c4db4ed38892 0x25ac32389c91da6 0x3b4e07f8c3a9d97)) (q (w 0x2ff62f28bfd0851 0xf9c27d85511405 0x16f440b89ed0bca 0x11242698ec90b06) (w 0x1126258896b0c32 0x280e1f6855d1d89 0x1b344d58449133a 0x27243898edd136e))) (q (q (w 0x274432689c10c8e 0x24f476586d70c9e 0x190c773444992d6 0x22b2762c96b13a2) (w 0x14142ae8ee31b4a 0x3b1464c899d0892 0x36964b589d10c92 0x3b146d28abf136d)) (q (w 0xf5a6d2c9d10e22 0x199442e47e58fca 0x9e430c85df0ca2 0x8bc144485d8d2e) (w 0xf9c41085f70f26 0x197c32d8aed0b7a 0x345c2fe8eaa8cb7 0x1f443e98ac91086)))) (q (q (q (w 0x1c3c1db8ed907aa 0x18fc4e4865b0b06 0x1974330885d1382 0x12c418d896b0c32) (w 0x197e22480791b4a 0xd841038ea504b5 0x15744678a4f1906 0x25541ca83a70aa2)) (q (w 0x19945ca8ba317ee 0x186422682bd0566 0x112418d827912d6 0x197c4568da50962) (w 0x84c54842b38bbe 0x22244aa88cf0dae 0x1dc1d083a70e12 0x196c1eb83b700ca))) (q (q (w 0x186432e866114ce 0x22b4224831b12d6 0x1f5c15989c10cbe 0x369425885bd1042) (w 0x4745748502889b 0x26ac4ce88cf081a 0x15444ed855d0aca 0x1f545648a390b7e)) (q (w 0xf544b586190fa2 0x2adc38786d7076e 0x1974330844d0b06 0x369425884490636) (w 0x18fc4e4865f115a 0xace4b582b31382 0x11361598303136d 0x196e1ea8aa51d21))))) (q (q (q (q (w 0xc6c5538d4911de 0x112415989b71b4a 0x25ac03c844d0dae 0x149422644498892) (w 0xacc4db84491356 0x113650483d68893 0x22b232fc713154d 0xacc4db84491b62)) (q (w 0x5545c38d348567 0x190c7684449841e 0xf2236bc96b13a2 0x3b4232fc9b70cbe) (w 0x299a42ec96b0c8e 0x217449e831b0962 0x1c241db8ab70b06 0x19844b582b30db2))) (q (q (w 0xae432f86d70cba 0xacc36c8709057a 0xace32e866112d6 0xae61eb8ad50511) (w 0x107a15eca2916bd 0x4d40b4465d80b6 0x198669584308cbf 0x346236bc0ed1d5d)) (q (w 0x101468b485d8052 0x167428f85d09113 0xb161628e9c915b 0x342a456c5731159) (w 0x1ccc41848cf87da 0x24f63938d4e91df 0xa224aacd4f07ad 0x16fa119c2330626)))) (q (q (q (w 0x25ae254843308b2 0x1bc034871f0f49 0x1e421947a58642 0x2f7c1318ba4933b) (w 0x26de18d86a49357 0x32724e0c53b0ddd 0x27262dc85bd0aaa 0x274609b81410e55)) (q (w 0xf3a4edc39b0de1 0x2152504c3a5062e 0x103c5d24a199432 0x156e2ad85be9453) (w 0x9a613487390f05 0x1b523c1c0330311 0xfb459c492f925e 0x13b2548c9ed14cf))) (q (q (w 0x15746764aa787de 0x2b5620d8616956f 0xace1598ecd13a9 0x2756033814102d5) (w 0x2ba624184790d45 0x73a576c5a11699 0x1a744e74b398aea 0xa1468a82869a17)) (q (w 0x345e32b8c449a2b 0x1d72695c3990de1 0x9c144475d8042 0x120434e4d498042) (w 0xb241444da588ee 0x18f43418c709d4b 0x159c2ab8bea9d5f 0x3b2e1cd83409d8b))))))))) (q (q (q (q (q (q (q (q (w 0x3b361dd83c117bd 0xb6a768c20f1165 0x1a0c7604035806a 0x1ac21742db8bb6) (w 0x18f42f84ec1881e 0xacc15f4edd8bb6 0x2c4e1598b12857f 0x2ec2355c2b30d55)) (q (w 0xacc5f94bb18566 0x2be61598af897e7 0x31fa5bdc2b316f5 0xacc0074c7f8566) (w 0x561598014801f 0x240a00cc2b30031 0xacc6b149038566 0x35961598d649ac7))) (q (q (w 0x368a0c8c2b30321 0xacc67d4da38566 0x3a361598e8c99f7 0x2f4a759c2b31d65) (w 0x3c40f42b38566 0x3b8e1de879c97a7 0x3b9e00780190ff1 0x3c00c80150ff5)) (q (w 0x3bb635c87069dd7 0x11fe23f84790851 0x2f4e00c801517a5 0x192c12486730be5) (w 0x8ac113835c9ddf 0x3c00c87da9de3 0x3bd61e382be9de7 0x1af419a8a570e1d)))) (q (q (q (w 0x250c07f889a94af 0x3be6048803e9def 0x1e7277dc6411cd5 0x253277ec397073a) (w 0x382277fc8a501fe 0xf1c73c4e09878e 0x3c0633e870c9cf3 0x231a781ce0918fd)) (q (w 0x21b2768ca811da2 0x24ba436c207041a 0x19942f54f058732 0x3bee1268efa8bd7) (w 0x302783c40d17f9 0x124c3834f098156 0x6400a801a9e17 0x2a2444d4f0d801e))) (q (q (w 0x3bce00a8ef29513 0x1a8a773c0151dcd 0x26c0074f0f8cfe 0x1fc0a9817e8137) (w 0x3bc07e872a9e23 0x9c4320829c9e27 0x39ae1268e6a9e2b 0x3b1278bc4bb0ba9)) (q (w 0xeac5b94f19974a 0x25425b9cc6f0ad2 0x39b43094c6f8d9a 0x22c278dc6471cdb) (w 0x60a78ec8d301f2 0x27aa78fc2150a62 0x19343714f218c9a 0x17e43a8803e9e47))))) (q (q (q (q (w 0x3c9e5f886a29e4b 0x3ca645980f91121 0x3cae1f6807512ed 0x712717ce2f0401) (w 0x191c36f4f2d8132 0xe9c2b48da88dbf 0x3cc634386109e5f 0x217a799c56d10bd)) (q (w 0xe4a79ac4bd0986 0xafa1c9c2bf1706 0x12cc53a4f378336 0x12145684a759732) (w 0x3ce62828e80890b 0x1fe279dc31f07a5 0x3c7c788814f829e 0x83c569820f0236))) (q (q (w 0x373c6404ad38a62 0x2b4c10a8f1f06ba 0x22f2569c5310236 0x14145698c819e5e) (w 0x62414a86e29e23 0x320429882150236 0x1c5c3724f119e22 0x1b447884f1f8c9e)) (q (w 0xe546d44f119e72 0x2e0469d811b06c2 0x32042ae8b99100a 0x3c442ef8bc912c6) (w 0x191c3478d9c9903 0x32063688c809a77 0x15741f386631581 0xe544b185f50be6)))) (q (q (q (w 0x9347088ad3187e 0x46c28289650c9a 0x17cc23486789583 0x1b445604ad38bea) (w 0x381a560cc811e72 0x30fc1ae85f3066a 0x381e126864d1c22 0x3c54788c6cd12cd)) (q (w 0x381c08f87f900fe 0x13464b2824d09a2 0x1342703c2250be5 0x3ce46408ac10da2) (w 0x46c5f9836089a3 0x32065d28eba9583 0x184275dc7d71091 0x28dc5cc4f158cfa))) (q (q (w 0x9bc1918298946f 0x27ac3238f109e5f 0x3c1a79ecf390da2 0x2d444b689670962) (w 0x2ff2783cbc912c6 0x272a79fc4b10cca 0x1b447834f418d9a 0x3c1c3668e969e0f)) (q (w 0x14cc371864f0c8e 0x3ce428284e11e7a 0x3c4c21d44d189a2 0x1aac48c85f29d2f) (w 0x19342ed8e6b0dbe 0xec1124919849a 0x259a01dc5f50be6 0x2464112c6cd0da2)))))) (q (q (q (q (q (w 0x134679c84d109c2 0xd8419a8245057d 0x39ae5f9891986b6 0x22f2334c6670cd1) (w 0x62783c7f90226 0x139279ec56d0aea 0xf527a1c66514e6 0x13445b24f459d76)) (q (w 0x379433e8cd489a3 0xdb479c4cd59bde 0x11ec34f44d189a2 0x101c78c4f478d4a) (w 0x3d26606816c9e33 0x1c3a7a5c31107a9 0x2c0c0b64f4d8d26 0x3d3e2008af89607))) (q (q (w 0x31fa7a8cd3b18fd 0x13445b24d679ace 0x3c7e2988f1e89a3 0x26027a9ca7d1731) (w 0x15d47994c5d98ba 0x3d5619a82be9e67 0x39ba7abcdb11371 0xacc7984f598bb6)) (q (w 0x1b444b74f5b857e 0x3d7e1f685e49ebb 0xa6a7b0c06902d5 0x3ce263ac24918ea) (w 0x54c0a74f638e26 0x3d962c58b56829f 0x15743688da912c9 0x13441d08f63103a)))) (q (q (q (w 0x3da636689b29ecf 0x2072520c7e71481 0xbdc13b4f639ec6 0x3db6150829d1ed7) (w 0x176c042824f1c89 0x259c0a7871106e2 0x1b34368889b11ba 0x3ce47b3864d1eca)) (q (w 0x3d8c5a3855d0742 0x137c6ff414f89a2 0x7fc0718199032a 0x22f40b388dd040e) (w 0x28e437e86f90dfe 0x259c4328def0fda 0x138436686d10de6 0x13441d0833d0a0a))) (q (q (w 0x2d1c0a78adb0aba 0x3d9c79c84d11ec6 0x159c2ab8a54829f 0x39161f68f4282cf) (w 0x379a477c8ef0cdd 0x210c71d4f4387ce 0x2efe1e28bbe9ec7 0x11327b2cba51d99)) (q (w 0x17627b3c075063e 0xdc478f4f6f8982 0xeca78fcf3915b6 0x259a7b8c0ff1792) (w 0x1b447b886cd1eb2 0x13441d084d11e72 0x1b344544f1f9e3e 0x3dce1f683b29ee3))))) (q (q (q (q (w 0x8927bac6051579 0xdc429886e50c8e 0x2b6e56d8f39029e 0x71a64ac5a11929) (w 0x379c4b24f778332 0x1ec44338abd0de2 0xecc1a1896d07ce 0x3ce41d086d1044a)) (q (w 0x2b6c78f84d101fe 0x2b6e07f8f728767 0x1b4444d83710dbd 0x53e79c814f044a) (w 0x13440a78b471039 0x25e44b3414f8766 0x1b7e18f83d48767 0x90239dc73b079d))) (q (q (w 0xef474e4de79dbe 0xee47714edf8772 0x333666688489dc7 0x3b9a78fc5310bad) (w 0x29c27b9c5a70b5e 0x16da7bcc23707da 0x12cc6294f7b946e 0x190c32489bc9efb)) (q (w 0x3e0672883009eff 0xafa7c1c50b02d5 0x18ac4eb40af815e 0x1743094f85938a) (w 0xacc34786109f0f 0xc9c56342b3857e 0x66404f885e958f 0x3bd27c4c1c9039e)))) (q (q (q (w 0x10145fe43c5878a 0x3bd631e8dde97fb 0xcc27c5c2e10389 0xbee06580c305f6) (w 0x3e3642d87cf079d 0x25427c7c06702d9 0x58c1b94f918d9e 0x3e560048f809f27)) (q (w 0x11327cbc37313d5 0xc4477e444d80f2 0x3e663688ac29dfb 0x2e3c6444f9b82c6) (w 0x3b325c7c0211a92 0x1e161df83c10f0a 0x30227ceca3d07ad 0x1a345064c098232))) (q (q (w 0x3942a584de9f3f 0x152e55583ce81cb 0x2642555c06b050d 0x168c67b4fa180f6) (w 0x2ca630f8b2899ef 0x2bb2110c7150441 0x82c4564aed8422 0x41e06b8106915b)) (q (w 0x3ae2764c5211d91 0x2fcc1c94eb981ae 0x39ae7788e6a8727 0x112248ccaf51231) (w 0x195c33444498b3a 0x112629384488cd3 0x334a52bc22b14ad 0x18a44e54cd380f2))))))) (q (q (q (q (q (q (w 0x10042fc4ef18c6e 0x3e961b8889a9f47 0x5ba7d3c62b029d 0xdc473e4fa980ea) (w 0x20f641e86809cfb 0x3d227d5c19903fd 0x994454407380e6 0x3eb636788a89e93)) (q (w 0x12de25b8a130dbd 0x1b7e2d783c71e99 0x36727a6c0810301 0x3ebe2ed863f0d1a) (w 0x22e27d8cced0f9d 0x22f27d9c89701f2 0x40c4654fb58206 0x253c08188c89f6f))) (q (q (w 0x3eee42c81849f73 0x3ef645480f91195 0x1e7a7dfc6cf1399 0x37627e0c3170622) (w 0x11842004dd98c72 0x8a41168d4c9f87 0x6400783e49a9b 0xe5c7544fc5802a)) (q (w 0x1e45214ea9854e 0x4dc69383449487 0x349e2028d5c868b 0x5a26aecf270b79) (w 0x4f42de8f2793ba 0xe42814fc78b16 0x3f2e1fe8c351f93 0x18e4686cd0d02dd)))) (q (q (q (w 0x3bf41ea4fcd80f2 0x3a340614efd87a2 0x80a0f8c19903e2 0xaac3e34fcf815a) (w 0x176c1278c348557 0x24410581f08f8f 0x3f46230840283e3 0xe741a482c307ad)) (q (w 0x3f4e25889b68587 0xf7a7eac64706e5 0xfdc22780150032 0xf8c2804fd787fa) (w 0x540078d650032 0x1a43934fd9889e 0x1a420789ee9fb7 0x2440ca87f0881f))) (q (q (w 0x382a4f7c1c9039e 0x5047c74a199432 0x103e0a0840e9f1f 0x1f5419fc33f0511) (w 0x5b43b287670f1e 0x67400c4fdd8636 0x1e431b8fdc833b 0x2fb60a18bec9fbb)) (q (w 0xcfe3eb8793067d 0x20845eb85070b79 0xc6c7ee833f0fde 0x3f7631b80790962) (w 0x16c621e84410b61 0x2d7a7efc0131e35 0x30a7f0ce0b0b02 0x4227f1c0370066))))) (q (q (q (q (w 0x42606b871b0e9e 0x1d3e31b8029171d 0x2e3e258831b1f39 0x3e7618d831f10e9) (w 0x17427f2c0a70185 0xdc44284fe7899a 0x3fae03a888c9fd3 0x1fe27f6c4d50d89)) (q (w 0xac41e44fef8da2 0xdc44964ff1855a 0x3fd639784309fe7 0x3fde1168e6f1235) (w 0x384a7fcce390691 0x1b2c44d4ffb8b2a 0x9cc20c86169ffb 0xedc78046918d22))) (q (q (w 0x3ffe06a812c9e03 0xa22800c2651365 0xf8a801cc5f15e6 0x3a40b55005889e) (w 0x12a4250843aa00f 0x402e3de8d4ea013 0x158e25485630b7d 0xef4806c30d07a9)) (q (w 0x4046094888ea01f 0xafa809c0770ed9 0xb4c1985015864e 0x2bd657a88fa8663) (w 0x405e18d8635199d 0xf5c1e883171dc5 0x304c63281cea033 0x5fe03d817e9827)))) (q (q (q (w 0xf5a632c06d188d 0x19521d1c3a30626 0x8bc2fb85f90bb6 0x1a9414483e70cc6) (w 0xc7618e807718a6 0x20e232ac3bd1e95 0x4c11382291d46 0x342a629c017001a)) (q (w 0x1b5232cc6570cb2 0x18cc4b645818b02 0x119423085f09a17 0x260c46c4ea38992) (w 0x2b324c1c9291172 0xe7c1e84acd89aa 0xa6014842ea037 0xa7a015c2390055))) (q (q (w 0x140280ec29b06a6 0x1ccc3d1501f87ee 0x332464450218642 0x1fac3c784b10636) (w 0xe7c76b4cc99086 0x408e2a185789daf 0x73c0e284630b82 0x12c432c50258196)) (q (w 0x85c2ea4659939e 0x40a61d08b52a04f 0x40ae269851f0a29 0x279a638c68518e1) (w 0xc6c495502d81d2 0x40be1e883d7077e 0xb32818c3bf1ad5 0xdc449483a70aca)))))) (q (q (q (q (q (w 0x1c4c4a642cd86de 0xb361b788bb059a 0x121a4d5c25f1355 0x163c14386990d36) (w 0x203c02180450096 0x2f7c39c8669174a 0xa1c34c82f4890f 0x121c0a58043008a)) (q (w 0x1e544d583690da2 0x311437985590352 0x1f344fd87d301ae 0x8c43e88aff13fe) (w 0xd0c0788341046a 0xc6c1e787cf14d6 0x17cc3318c44808b 0x11446488cb0bb6))) (q (q (w 0x1b641a08ce3045e 0x1f3c4ff8a6b1f1a 0xe8418d83cf0d9e 0x2f7a022c2cd02c6) (w 0x1e5424189ab05ea 0x8d45d282311af6 0x51c0ec81d70682 0x1564084414b828a)) (q (w 0x35c5d28beb1d8a 0x74c3ca879c83af 0x1c4c46340a38146 0x28c0d481e083a7) (w 0x1bcc333814b03ae 0x51c0a28727188a 0x1f343bb87d301ae 0x8d4118834313fe)))) (q (q (q (w 0xf3c3e78a6b0682 0x6343cb40a38636 0x28c07883691356 0x338c118823503a6) (w 0x27fc02283410686 0x1f343e789fb14d6 0x58c06b831b079e 0xda2022c2cd0742)) (q (w 0x20c44d5871b028e 0x11740d4866f0f2a 0x3c40808c450de6 0x8dc80d87cd13f6) (w 0x2d6c6718b590462 0x28e80d87cf13fe 0x11438987111371 0x1143898934808b))) (q (q (w 0x2a1c49a404586e2 0x265470b876881e3 0x2b641df88e70206 0x1c4454389b90636) (w 0x3c40e982cd0742 0xdc436d86d9008a 0x1143898962808b 0x25b4610902e808b)) (q (w 0x22f446e85650e22 0xe8461140f18742 0x3a457b87288203 0x159445983bf16b6) (w 0x40c446c41478aa2 0x51c080831b1172 0x28a080c3a106e2 0x24fc47888d1077e))))) (q (q (q (q (w 0xdc406b81010147 0x18dc75541018742 0x3c20a5c67d028f 0x1141b882cd0202) (w 0x63618d8ed68203 0x28a0d4c9ff0ded 0x40c447140a38742 0x1f3a0e9c31b10e6)) (q (w 0x74c4c189311b76 0x40bc2ae8c2083a7 0x28c0e988b31186 0xdc407883a106de) (w 0x40402282cd01ae 0x117c04540a38e22 0x40622d866e81e3 0x145c28c85ab083d))) (q (q (w 0x75e3278dbe83a7 0x205a0ecc5651925 0x78633285bd162e 0x1a7a17ac3bf0cb5) (w 0x183a22dc6650c5a 0x1a8222fc611187a 0x3aec4db44879d76 0x5b45b584308ab3)) (q (w 0x215c42a8b91171a 0x312417382888b1f 0x1aca32dc23700f2 0x1afc30b46998926) (w 0x1b3c3fd469b8a2a 0x107a39cc7f90e53 0x38da3cac489002a 0x240ae47978b32)))) (q (q (q (w 0x21ce03c8d468ff7 0x1c2c24686a90991 0x8c27646a98e1e 0x20845c880fd02de) (w 0x2b32011c817146a 0x105430749838ade 0x840b44acd8d1a 0xe9415c402182da)) (q (w 0x34145ef42b98626 0x32944e74ad99bf2 0x2ba429d8a2696d7 0x183a611c5bd0b7e) (w 0xb6a61ec5db0c7e 0x13ea652ceaf00c2 0x37ca671cfd70ae2 0xf8c28a4d478252))) (q (q (w 0x15444c34d7b87c2 0x1f3c24f89ff0b9e 0x14526ddc3cf0e76 0x1c3435d86dd1b42) (w 0x1c4c6dd83b70e16 0x36ee29286650b36 0x15943f88d310035 0x1fe26dfc5510aba)) (q (w 0x12d418e4df38d96 0x38de31f85f4863b 0xa2276bc5651645 0x20b618c8077105a) (w 0x29b280dc3a1079d 0xcc57d4a6d881a 0x40be052893295f7 0x40ce114822d0c25)))))))) (q (q (q (q (q (q (q (w 0x40d62d485a317a5 0x3b5281bc71703c9 0xaec113822b055e 0x3db404383329dab) (w 0x89c00982af0532 0x38ea199c2b50452 0x18ac1d0831f199a 0xc2c666869e9edb)) (q (w 0x18ac3328f6d18a6 0x3c8c48b4ccd8742 0x1ca2666c529199a 0x1ca65ca8917173e) (w 0x343fc8ccd0fb6 0x333629480170026 0x33343f986cf1fed 0x5c009800d0ff2))) (q (q (w 0x242c71c8ace999b 0x24b430f82371096 0x1c447fb87db0fc2 0x3400b81d71bc2) (w 0x5c394492d8026 0x242a394c013001a 0x235c4f68e171ebe 0x1cec35283bf107e)) (q (w 0x4c6dd89130962 0x36ee33286210742 0x314e185831f18a5 0x36ec199864d122d) (w 0x1ca447b8c530bf6 0x1fe41d0892d1246 0x5c2948ed5103e 0x1842199c013001a)))) (q (q (q (w 0x23dc199891b0c8e 0x19f449689230e52 0x1fe440f83a1199a 0x14a411682291daa) (w 0xcce00b8013001a 0x2e5448b863f15a5 0x248c1168227055e 0x1f6c48d8ff70e53)) (q (w 0xccc1b7881f06e2 0x1b3c00b800d0026 0x4c00680170ff2 0x24b61b78ed48667) (w 0x2b4e19986cd121d 0x249a629c9271fee 0x3f7a569c89515a6 0x1f6a666c22d0452))) (q (q (w 0x2b4c48d8ccd0e52 0xccc496881f18a6 0x3400b8895124e 0xc6c1ea43338026) (w 0x5c6f948958fb6 0x39b2496c013001a 0x2b4e11682290026 0x113e2e98463089d)) (q (w 0x314e11682270be5 0x100a666c4090851 0x126c4f04dbb9c8e 0xcca4f0c203092a) (w 0x12540fe4333925a 0x1f8205ac51b016a 0x160c6c3492d9926 0x38e6244841e9b0f))))) (q (q (q (q (w 0x2bd2736c58d0b6d 0x2a3a76ac3950742 0x1642547c22d044e 0x29544078ceb0d92) (w 0x190434a84750f42 0x23dc18b831108ba 0x210c45f8eab0d3a 0x14ec42b88530fae)) (q (w 0xad47f08a191c16 0x186433e891d120a 0x1d6a23ac9230962 0x76c0678507009a) (w 0x5bc50b8d4917ae 0x1e4c56483d502da 0x212442087d71722 0x1e418d88bf1aba))) (q (q (w 0x11d4493864d0fb6 0x2414009800d002e 0x12c419986190cfa 0x3d1475544759246) (w 0x17cc54786788a0f 0x89c157864d0d2b 0x1c64386480f845a 0xedc2c1867d151f)) (q (w 0xf9c23f8a5497af 0x314c23a85f70772 0x1c64332870d122e 0xc5c188866308ba) (w 0xedc5eb8eab0d3a 0x241411682270d2e 0x160c25885b3123a 0x2e347f08a190a76)))) (q (q (q (w 0x1b54429884310aa 0x5c00689910c66 0x336c52a44758026 0x241478285610dda) (w 0x210c29d892f123a 0xf54188831710a6 0x3f8436a88570fae 0x1bb625886331432)) (q (w 0x4c00680171fdd 0x5c1b6889497af 0xf4244ac013001a 0x2ea447d88951daa) (w 0x1bb449388210fae 0x224c5d58af6912b 0x1f443cc8bd70fee 0x154437689271752))) (q (q (w 0x1fc425885bd0b06 0xccc44a8b5f0aba 0x2eae0098017001a 0x2f5e3fc86d1121d) (w 0x2eac47d8cad15ee 0x15743f885650aa2 0x5c006889516be 0x1bb637689270026)) (q (w 0x8ac6ed8e0d16dd 0x23ea44ac4d3045a 0x18fc3ed8729014a 0x4c00680170c8e) (w 0x1a5c44a87298666 0x245a44ac5051236 0x40cc2028bef0d2a 0x225448587290aba)))))) (q (q (q (q (q (w 0x89c15786970a0a 0x1bb423a891b045a 0x16242a980068d2b 0x1d3c4e880cf0282) (w 0x2d7c2de81ad1fba 0x206c1eb816f02da 0xc6c66487d30eca 0x18fc3ed87e100f2)) (q (w 0x243c5698f1b0c32 0x3400b891b0d2a 0x241411682290026 0x11d419984b1123a) (w 0x1a5636685538dda 0x30c10081b709fd 0x20e440782090806 0x19403c807511ee))) (q (q (w 0x101471c84951fea 0x3b2428a8131087a 0x2a742d681d3116e 0x134c3fc83bf11ae) (w 0x12c45a387f10a42 0x1a543fb86210666 0x11d40098017001a 0x17ec34b86ed076e)) (q (w 0x203c49641b78aa6 0xed4094890b0aba 0xdb476a8af506ba 0xaec113822b055e) (w 0x11d40db88fb0d2e 0x4c00b800d0dda 0x21244b58c22836f 0xc6c65087ef1042)))) (q (q (q (w 0xefc0db87db00f2 0xccc258891d120a 0x3434a85530c42 0x1fe43768013002e) (w 0x6de009800d002e 0x1bba0e9c0ff1ef1 0x29ac11e42af8aaa 0x154e2cd8bb688eb)) (q (w 0x244a34ac63f150d 0x174a376c1b71cbe 0x113c5ba472988c6 0x145c1e486e703da) (w 0x166c3868a0d0e0e 0x149415d82b50e26 0x368420a81b71226 0x22da15ac0130dda))) (q (q (w 0xefc1d388d70416 0x401a15dc3d507ae 0xe545ef835f1936 0x142a886f71a0a) (w 0x8ac3fc825f0576 0x149448e8905044e 0x23ec33281b71226 0x27fc5c887d7172a)) (q (w 0x8cc6908a17107e 0x19f422d88490f26 0x4c00680170636 0x185c389833300f2) (w 0x186432387db056a 0x149434a87e10dda 0x6dc489822d0452 0x16009800d002e))))) (q (q (q (q (w 0xc6c55e8a1b08b5 0x5c0028bd6836f 0x5c39c8013001a 0x174a002c013001a) (w 0x2642113c5930ad6 0x3400282298d96 0x5c3fc8013002e 0x351a002c013001a)) (q (w 0x149428a422b8ae6 0x149c0aa8a84845b 0xaee2d6851c856b 0x113e80c83a51dc5) (w 0x1c9c3eb87cb0ff2 0x215c5c8816d00d2 0x336407780fd1c16 0x26443198e830262))) (q (q (w 0x149c40683e3045a 0x166c81587f11af6 0x1bb61ec800507c2 0xc5c188839917bd) (w 0x2e9437683d507a2 0x1f5c5c8816d00d2 0x382c07780fd10ae 0x149c319880d19b2)) (q (w 0x35ec09889910fe2 0x166c741822d2056 0xf8c1f083d90f96 0x213c70546ed800a) (w 0x3f823fbcba90fa2 0xf7c3fb881f1b7e 0x10fc22286ed1d5a 0x4223fbc0050896)))) (q (q (q (w 0x3a7c6b586f30aba 0x58c5ad8047004e 0x1fe40ae83690682 0x1f3c4ff8a6b13f6) (w 0xf443e6877703c6 0x11e09888e10742 0x46c109818b0391 0x1dec786857903be)) (q (w 0x20841ca83a7189e 0x16e459188e102ba 0x14642c185ad0262 0x4267568dbf0a2a) (w 0xc6c57c864d0fb5 0x1f5c55b83d5145a 0x1fc45af8821102e 0x10fc22283e50a42))) (q (q (w 0xf7c6df86970896 0x12dc41c8109000a 0xf8c1f083df1b7e 0x1fdc42f86ed1d5a) (w 0x1421f844b088a 0x160c2d680468213 0x1fc2023c5150a32 0x14a4290880d168e)) (q (w 0x42440f804703c7 0x1bb475683e307c2 0x112c22287f710be 0x3f6a023c005087e) (w 0x3b8c0b4816d01de 0x8c41089471722 0x1f2c29087f116be 0x11143768ead07b2))))))) (q (q (q (q (q (q (w 0x35ec098844b087e 0x16b428e8155101a 0x238400283e307c2 0x36fc1148047077e) (w 0x11143768ead07be 0x1fe4002844b087e 0x35ec0f182288213 0x1fe41df88e10b5a)) (q (w 0x10fc22286ed1d5a 0x207c02380050896 0x3f439340478212 0x147c27f410981de) (w 0x8a629084fe83c7 0x13ea1ecc0791d8d 0x166c11644b78a3e 0x1bb63e08810845b))) (q (q (w 0x14023e0c0950389 0x14062a88565195a 0x11140238fef1aa5 0x10fe002844b087e) (w 0x702225c52b0605 0xfb453941c193fe 0x12c455b8a408f97 0x20362c98cf08fef)) (q (w 0x203e0b6885d02dd 0x275a408c6e71fd9 0x3b8c1ea48398c6e 0x48c1ad485d9a9e) (w 0x22de3898c94912b 0x235e37b8a251945 0x17b427f48e1874e 0x23de1b085ed9c8e)))) (q (q (q (w 0x29e2482c2e90785 0x2a2a48bc52f1b76 0xfcc144491b80fa 0x249e2b085be923b) (w 0x1054638492d8952 0x179e13285e69437 0x302520c03d1f91 0x2092539c0cb091e)) (q (w 0x169421348258c92 0x2a161d08b5894f3 0x141e18d86370a0d 0x2a2e2598a131001) (w 0x4840188c631481 0x2dd618d901a95eb 0x1422536c58b14d9 0x8a25d5c5890942))) (q (q (w 0xe41144bd789a6 0x3f5a01ec4d3007a 0x34d428c853f0922 0x125c28a422989a6) (w 0x125c28d4bef8c1e 0x1e460044978926 0x1a4024816c9803 0x318e03c858e9847)) (q (w 0x3122638cf870601 0x3a1f9c07907e6 0x2c8264ac5770ade 0x15c47b74b21882a) (w 0x336e2a181a499b3 0x26aa690c4d71ae1 0x18e4691439b8736 0x71c62681ce9a8f))))) (q (q (q (q (w 0x114e22983f4989b 0x173a6aec593084d 0x38da6b8c4bb0e2e 0x14a40704dbb8bb6) (w 0x38de2d28fd69b7f 0x13f274fc56f09f9 0x30f2756c4d7022e 0x1e0a6cdc5db1b36)) (q (w 0x1e0e70284ff0b96 0xf7c06f85ed12f9 0x2f3c2e581831b9e 0x172c2814bcf89fa) (w 0x300c4be8dcf1b9a 0x2f3c36184d707c6 0x2bd46d987828b97 0x1c5468445cb8b96))) (q (q (w 0x2bd64b988d68f07 0x1c945ef8ecd2019 0x2e444ff8ceb1bf2 0x236c41088170fae) (w 0x25142c185ad145e 0x34e25e7c55d12a6 0x12843de8a551a9e 0x37e42df8cb50952)) (q (w 0x27fc3ea88211a0a 0x15743b087671722 0x1bbc744866e9a13 0x12c42508beb119e) (w 0x28d4419855d0952 0x3b341ea483393fe 0x20843eb8df91a73 0x34146a788330b7e)))) (q (q (q (w 0x4022419c55d13fe 0x20cc40b85bf196a 0x337409c87270e56 0x34243928cb71a06) (w 0x2f2c59248338aba 0x2c962ae8b150b7e 0x2f2e21e84470af9 0x253c4a885db1869)) (q (w 0xf430c862b0c42 0x122c2318bd29a13 0x21cc2de4ec78a7e 0xf9c52784fe9dab) (w 0x27b451c85e50bfe 0x13844db883f108e 0x13f2782c6bf0cca 0x13842a88565149e))) (q (q (w 0x3c162588f049e8b 0x20fa660c3f71981 0x21da0d4c9730352 0x12f45e94f6d9076) (w 0x1b3c4a14f6f8986 0x2a7c7e4c9511f0f 0x38627edc7130a62 0x2a1a70cc4410aea)) (q (w 0x2b242164fdd8a62 0x3f7e08c8180885b 0x2b0a183c307016d 0x3aec5114fef8d9e) (w 0x2fd45705009921a 0x22ec2b48af497eb 0x1c4c7cf500d842a 0x18643028c2c9f3f)))))) (q (q (q (q (w 0x253c3328bc51fba 0x190c7e446059fb6 0x3e667cc86e4985b 0x1c4c2988163185a) (w 0x2f147b78f6c9fbb 0x28ac332900d0bb2 0x1b4c40186e51292 0x1c4c7ed894f0a62)) (q (w 0x3e6c4a54f6d92ae 0x2f1403b89769f37 0x253c7cd8ad71292 0x3f744ab87131fb6) (w 0x3dbc2ec4f9b9296 0x13444a4500d8432 0x3e6c49444d19fe6 0x1864806887709a2))) (q (q (w 0x1c4c2988fdd1eda 0x190c63744d19296 0x31bc40a895698df 0x3e644a58fdb129e) (w 0x252c389853102c6 0x13442a885711292 0x16542cd859f17a6 0x25cc2b48bf489a3)) (q (w 0x21dc45d831f0cca 0x14c42e98219042a 0x255c2688fdb129e 0x18144a44bf59292) (w 0x18164ab8bf50aa2 0x236c4b983bf0e75 0x173c1078215093e 0x15cc57a4bf58ba6)))) (q (q (q (w 0xc6c3328bf50aa2 0x253c3698a2b0c5a 0x250c4ab84d11fb6 0x181456b85310c0a) (w 0x18160a8881e89a3 0x36c456190371f21 0x1346298816309a2 0x1342302c1570c09)) (q (w 0x15bc16644d18e26 0x31be3028b3e97eb 0x2ad443b84b32025 0x3db620284950912) (w 0x18527ccc07717b9 0x3e627cdcde90d1a 0x3e6c43b8f998966 0x18c42a8894d02c2))) (q (q (w 0x3db44fb8929129e 0xdc5e9894f0c62 0x15445fa83e707fa 0x253470284ff1c8e) (w 0x2c7f4892909a2 0x14bc36e8c6f0012 0x2fd6573817302ea 0x134c6388e511bb5)) (w 0x13444a68bf50d7e 0x31bc004852f1fd2 0x17eb 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(2,1335409),(3,207993875794555023565875363844),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,153933305790469),(17,1589821251701121029),(20,12101532525199028715525),(21,1072086601907026440054445768709),(26,98967322140813),(29,8560320698774942154901),(30,1121514519010779269),(34,9482747951909220589664),(35,968354193227153521),(44,113260906135695),(49,8523364128893101547655),(57,2287612460463764455441),(77,981897979001675909),(78,1121523314164293729),(81,9482747951909354832025),(82,8412530502476195242009),(87,6862963503626974257287),(90,4503229787093308596941964618891398),(95,136904701436071),(105,10404368998033204142103),(107,67),(110,1117020816129425449),(112,1121523865061073049),(113,12081062043),(114,117661972979867),(120,9887945740058032709636),(128,13429734148748914237484),(131,15717068780756244143063044),(132,14942245541958624911366),(134,4381493223491685054086858595696774),(163,13577312605487772336169),(165,13577880060690088460329),(167,92915712581717),(179,262471398990104467996261335084),(191,55616491349509745386070151),(198,508962286787174429),(200,64382089111547529435299997),(201,130857119236286),(206,75566055071188231870718099),(208,9445746394416664535185),(209,116010960257179),(212,1661927229016080476),(213,193528878342224),(218,130856783405211),(219,508967237810880553),(220,69521425955105635693084806),(222,62870636581021727692275848),(224,1878063173799215133),(233,454910295165706265),(235,1121528812863422633),(236,508962289740120093),(238,10551758312384208519190),(240,4169419077553345921084),(241,8302003224201265709204),(242,1153058409979633880),(244,67405731857672160349945996),(245,62870636590030026458628232),(248,557121078272726585324201902213),(253,14363033684),(272,1085491219684073617),(273,31435797822528365793714184),(274,1884247),(275,77379554476576516559511712),(276,38386103597323469354081110995491799172),(277,1013428127954018461),(278,1121520016703504582),(281,10920940921525658525704),(286,1387164214124249093),(287,10773132750418941878276),(288,10773348923201055662084),(289,14315123789751604518916),(300,810742502202318980),(301,1026915284316102788),(308,262474118076930293647676858374),(309,10847144912193109417990),(314,105014636109975),(315,126455515504774),(317,1126021966526472382),(318,175925551824927),(319,29058646076),(327,122602056810556),(338,136904298913976),(340,1080987069898653895),(341,32038858770779428822024222),(343,208914457829467),(345,70126220951326327857029282),(346,1013428126947205273),(348,468399103009914888),(349,968389381894430870),(350,4169401060401426366472),(351,102266259734690),(353,1441321209106374676),(354,63140479985285328391709244904983019524),(357,229254348841005),(358,9482747951909220589620),(360,131956697014313),(362,1896074823731028036),(365,132506655170726),(373,1261038134985170951),(377,999917329072046230),(378,3209981193195327004680),(381,594274089346039146732810502280),(384,8560329705973257404550),(385,136904298922168),(387,1076473571243581574),(394,175925887344657),(398,500950148459655933253255014664146889547793),(408,1080967826297438376),(409,1335320),(413,102266662445202),(415,130870057134768111030018056),(418,3209972179398599802899),(419,454910295165706269),(426,62871189992352237745176712),(444,136351858229289),(445,2292169806060729590862042806558728),(447,1950092727538901018),(451,138001394270364),(455,1040450275608510671),(456,77379554490089514531528857),(457,6678505075586893078685),(461,17613609734229285804612571495567343620),(465,175924880678941),(473,1121528810715267126),(482,105014904504479),(485,1004420928631373854),(489,4169419074802419204144),(492,10330559516385485201430),(493,990910129817165977),(495,887298196832829572),(496,896305396087570564),(497,950348591616016516),(498,124804368744580),(501,195720049893453),(505,3726481016212118773782),(506,11953940565911115702276),(511,125358554316997),(512,116561924366468),(513,125358017388676),(519,51682885181447),(521,12027736550504854511622),(526,15034138720),(527,126457663250566),(531,999919528296767638),(534,15532626928409852280840),(540,13577312602189506150448),(541,15053020595190753755202),(543,80273342496881),(545,154485410668564),(546,932334193106534532),(548,69823768085953089964859545),(549,136904298897592),(550,270242368672964628),(551,14906410425567597289527),(553,11953940565911451246596),(557,13577312605488040771625),(559,8781695141208057561256),(570,1878056573507633157),(575,1477237858758156356),(578,18445188565120529758305334745335291919),(579,11843318662559812943920),(587,1076479072627450006),(603,8302025743299115630788),(615,131956429430928),(616,1121520014354227252),(623,981902380739747986),(629,3394583752918306299933),(640,64383048409795003325096029),(643,508967237542461481),(644,3579091736498750930966),(645,2531609),(649,14966907031),(668,1085495068847775951),(670,1878052727834763290),(674,235299515310100),(676,77380144857964063606808745),(677,279256165802967060),(681,123709488275606),(684,11843318661460032880681),(685,1585320400853270605),(689,193520556679197),(701,123160135106716),(704,23690420328),(711,933473892937211103989964414984),(712,12913148744694349021214),(728,1008928926440464542),(739,72845344589573134576918664),(741,349848991524178991415833661029407419211924),(750,15436906723),(755,267426484357436292723076571172),(757,13134590744420476813348),(758,8597155632980245651604),(767,193520556818461),(770,7932910683750807928884),(771,619042261483807790925434208406),(773,486445941139210300),(809,120411020517526),(810,175929444196399),(812,1657456611449176161),(813,89464348029142593092001817),(814,126457663250575),(815,1261038133911388179),(816,1697914239492603912),(820,34156176199688194714189870),(821,1711423389912637500),(823,13429734148748914294828),(828,131957301805228),(829,130307430383788),(832,1648378493358686254),(837,1153058959734988959),(840,1040455772629491847),(842,1121523316178034904),(844,77380144848943670346965168),(845,71939609662750368669941926),(852,9224380965231124906174),(853,77682671420237203461447816),(854,9445818463007429943504),(875,17614096554156082120614521895129235460),(879,137452846440607),(885,1017933926403367090),(886,3006815),(909,1751936540138848260),(910,46733270949908),(911,1769950938648330244),(912,238049972101145),(913,62870636653085369849487502),(914,119996218156275477900419097),(915,1823994134176776196),(916,77379554490087315038904480),(917,1842008532686258180),(918,9924825742699498405954),(919,180871340670984),(920,9445818464106941358256),(921,1751958533056086060),(922,59379802611780),(923,8560320698774472663204),(924,126453636186244),(925,34156139369251541321482288),(926,8449599696438547349637),(927,1121523864994226360),(928,3219725),(930,6510329885),(931,247718872306884616),(932,66498484090639526938181777),(933,554663032026972182467176505477),(934,3547409),(935,4169401036213244305413),(936,16108069005),(937,229254953082900),(938,1589800907581939737),(939,3350805),(941,212945636025492529259076435972),(942,10920940888539839766533),(945,169335864131637),(947,3514649),(948,123159664394295),(950,3837359667078345834504),(951,279256163923705876),(952,27808430103906763598364684),(953,3514653),(954,3547421),(955,3383583),(956,3514655),(957,3547423),(959,3252517),(961,8892375605650248040624),(962,32040297639329678275895302),(964,2548009),(966,176473294159880),(967,3481897),(969,3547433),(970,1035947775090065607),(971,77379554463065167384281233),(972,3449113),(973,14352044320389790793794),(974,1819512527466643500),(975,1842030525603495980),(976,14499618272979467206722),(978,18610530701354691351287750754771795977),(980,125355601207437),(981,4169180355983011160084),(984,3547445),(985,3579082728199984422941),(989,3547447),(990,14942340130748496445506),(991,3252549),(992,56825896815999337094086801),(995,8560329707623531487365),(996,3350847),(997,1535786853541388373),(1003,3547457),(1004,126458199195703),(1005,756685010740740136),(1008,1026900988382969956),(1010,436900847075950640),(1012,3023177),(1013,3481929),(1014,5704687645),(1016,954843394345042004),(1017,1080944183911415920),(1018,10920927384338228887577),(1019,508962289740324934),(1020,80273342496822),(1021,711652314142883973),(1024,175925887311889),(1025,1153058409375506585),(1027,436899746759016496),(1029,130856783405215),(1030,8302021240249378291847),(1031,5679282683805473255364071801290758),(1032,124259512524978),(1033,1008886589873487968),(1034,62129185718357),(1038,15033172055),(1039,810728206269186100),(1041,31433842382079911780335624),(1042,9187564042126802657476),(1043,1914085371533500457),(1046,3837202023496584298513),(1049,32040113270980227744653337),(1051,13540387581146570522690),(1052,1117024657037140009),(1053,508966136084504593),(1054,33551602663459632861003820),(1057,3481969),(1058,1387164214124421140),(1061,1387164214594281513),(1063,3449209),(1064,1121523315305283753),(1068,68915560935102388437680265),(1069,1878056573977665577),(1070,122113314174698170788184105),(1071,1117012568181407864),(1076,154488162394132),(1078,725166961448943632),(1080,454910293286502420),(1081,194066553970710),(1085,70126147096801536703266948),(1086,59377654865956),(1092,12101960385859286278169),(1097,1121518367436087446),(1098,7859159753297432559769),(1102,238051851206697),(1103,508962287257034793),(1110,8302003224201131188381),(1114,4169432588352093732872),(1115,9187491979584290939037),(1119,13577312605488242360361),(1120,77380144857964065217847501),(1127,186923755462741),(1130,815235655193903188),(1131,508966137695273001),(1135,999919528296767623),(1136,508966137695117341),(1143,277331515939669825596911108140),(1146,1085491220020134095),(1147,576945348160505232766885339284),(1148,1121514519011123350),(1150,1026939476591943827),(1152,4169401057655667286038),(1153,123710025072775),(1154,11732412989545260654622),(1155,1130504673687732372),(1156,1121523864859746457),(1158,202317723639825),(1160,229254953082957),(1162,1153058408234393753),(1163,616563056195096241600810090628),(1164,6936804533563708219540),(1165,70126220762169645747806343),(1166,31433842382078812268707848),(1167,279245718563225617),(1168,1035946675980648595),(1170,12101519022650443505689),(1171,193520556703821),(1174,23623114829),(1175,66527433310268),(1182,262463237744567271133242507268),(1187,7584055341),(1194,14906410421716219543593),(1197,136905372795064),(1198,125352446599222),(1205,12987985065750416695304),(1209,12080873533),(1211,508962287793610760),(1212,136905372786872),(1213,229255758520380),(1214,7859141737249454194841),(1215,202867479453756),(1216,7969880750134456926341),(1217,120410818732189),(1218,208913987936333),(1219,208914457788469),(1220,9150296695275450998807),(1221,20670750773),(1222,32988905996324),(1224,1116972980930379896),(1230,12101532530699741241369),(1237,2150098843603716459575852614696964),(1243,13577312604388730732585),(1248,208914457813083),(1252,123323420617485105863835714),(1256,15089828501747556081668),(1258,10330568516986596392967),(1260,175925887426591),(1261,208914457518133),(1262,2892057),(1263,828761848849604741),(1264,67103316020913201512439958),(1265,6936804533563372576901),(1266,6383316631413488566420),(1267,59380138156052),(1268,968389374981496855),(1269,136904768757944),(1270,3416421),(1271,36558070220434978329843901458767986772),(1272,3579060201952221798408),(1273,12618009843414641926169),(1274,1387155418501259289),(1275,972895731106570438),(1276,3383639),(1277,3383607),(1278,2287643984011888607240),(1279,3416445),(1280,194071050813500),(1281,62129185759317),(1282,59380138229852),(1283,7564052382712138514580),(1284,175929444253741),(1285,131401304367238),(1286,140753462083795),(1287,544759509646406076895413289100),(1288,9150274186628532469809),(1289,176478126571600),(1290,972895731106177177),(1291,10920940892388331929625),(1292,66528037576798),(1293,8892375605650516533455),(1294,4169459615997977395280),(1295,169328347684889),(1296,8302025742199402438809),(1297,175926021529617),(1298,3121473),(1299,262472003637517751443241058334),(1300,14647106646730057334788),(1301,833250051756556328),(1302,1026940575633997924),(1303,193520556818517),(1304,10920981424784978264089),(1305,436899746759032880),(1306,3416405),(1307,194070581051477),(1308,3514721),(1309,2892097),(1310,176478126587984),(1311,2629941),(1312,990910679572848773),(1313,454892702174224404),(1314,3449173),(1315,1013428127752511641),(1316,131955757547575),(1317,279253416688271382),(1318,2287643984011888607252),(1319,689132662241525788),(1320,55616454474037645878132872),(1321,689132662241542196),(1322,262470492037476332793191841836),(1323,8892330547111032938668),(1324,67102393472023290916814995),(1325,508962288934559769),(1326,990910679707459732),(1327,228704928890960),(1328,65287861030954679275782280),(1329,23958749244),(1330,23689936944),(1331,1603336998385786921),(1332,833250047327371304),(1333,3416373),(1334,4169428084752130498582),(1335,1535760461839237140),(1336,382843355278901268),(1337,7637744768020833730696),(1338,454916894853079057),(1339,229253879201812),(1340,986407080079646870),(1341,1072152791923878980098740920328),(1342,3514709),(1343,1153058409375244457),(1344,725165861937872926),(1345,7047444454062500708488),(1346,4161183780),(1347,136904768757976),(1348,702645110458204181),(1349,436899745416683537),(1350,270242368672964630),(1351,9150666055327424430270),(1352,1878056575655387177),(1353,7822108621017824526366),(1354,77380144857964061660651685),(1355,1126030763626029235),(1356,59377654865940),(1357,50581561843732),(1358,53329870954521),(1359,1153058409308528856),(1360,414364154623983636),(1361,508962288934756377),(1362,2629913),(1363,1531274456545263621),(1364,270242367599198228),(1365,10920940892388331929607),(1366,270246217769017364),(1367,229253878882324),(1368,15348200033265623105584),(1369,25503178812),(1370,62870046267194771252543621),(1371,229254953181269),(1372,62128917282876),(1373,68010194893611054185111712),(1374,208914793406524),(1375,1153058408905760952),(1376,55617266207344130883035289),(1377,1121498015665127448),(1378,972895731307806868),(1379,72845455265533977341075592),(1380,3449161),(1381,25568985148),(1382,1044962122311327951),(1383,1603338648727232548),(1384,2150128559605231334346751075393563),(1385,127558852722851),(1386,8781690634858912858247),(1387,1153058408905744568),(1388,14611532850165340405806),(1389,454910295635566617),(1390,66498890031626622660476981),(1391,101716906410025),(1392,21475229725),(1393,23689936956),(1394,25502122037),(1395,1121523864859771033),(1396,13577312602189103489072),(1397,89464348029142593159110694),(1398,1085491220019667089),(1399,31435023095307165382156296),(1400,3837359668177857462280),(1401,83572547723273),(1402,6641530490206963859497),(1403,1121517267924459668),(1404,8855482116403384385732),(1405,594282856272002791569641250949),(1406,12101573076292473503812),(1407,3449129),(1408,1153058408100176025),(1409,3837283092686849622024),(1410,25503309884),(1411,1121523316177813670),(1412,69823804902881143901438114),(1413,27985150012),(1414,1130504673687797908),(1415,23690182716),(1416,53332488618044),(1417,72544109497576525491961989),(1418,208912914194509),(1419,27985281084),(1420,55531511914549),(1421,3837337145231918268424),(1422,887262459080646736),(1423,3837377681477190942728),(1424,8523409190731657134287),(1425,436900847075967036),(1426,208913719533645),(1427,1013430327178879174),(1428,13134545706772720951337),(1429,1531277205324603421),(1430,486442092244631612),(1431,229254349103172),(1432,186923755413524),(1433,62129185759324),(1434,186923486978115),(1435,50583239688252),(1436,68009641365157813406564492),(1437,117657945169944),(1438,846777897162416149),(1439,14362771508),(1440,169330495365145),(1441,70126147164367078200475797),(1442,187472437223449),(1443,53332018634777),(1444,20669964308),(1445,22884556820),(1446,8892344075504718184593),(1447,50583239565337),(1448,131956697047094),(1449,7248265276),(1450,6174523452),(1451,53332622934076),(1452,34088887427108),(1453,34088887427092),(1454,62128917282869),(1455,193521630584924),(1456,279249566853939220),(1457,5192853998655932791576339200704668),(1458,12080308276),(1459,9445818464106941382829),(1460,117661971939383),(1461,1657456611449176112),(1462,3984965149812545060872),(1463,1153058409375523029),(1464,65288783476258500376731781),(1465,59379332587549),(1466,1441214007326711849),(1467,77380144799408473029337248),(1468,77379554463061318959366301),(1469,77380144857964065150599372),(1470,77379554476576516559077533),(1471,1062977070778040357),(1472,3481957),(1473,138000387637410),(1474,4169401048307872350216),(1475,7969822190145161576581),(1476,25502294061),(1477,154488632213564),(1478,3514697),(1479,508960090515537961),(1480,3547417),(1481,186926976696405),(1482,62129185398825),(1483,153941761531912),(1484,186923755470933),(1485,810733700538114069),(1486,3121493),(1487,1121523316177961144),(1488,1589827848435712068),(1489,62129185456169),(1490,1787965337157812228),(1491,6174449684),(1492,21475344437),(1493,436896997912920086),(1494,1026938370368839766),(1495,1711543786435739693),(1496,77380144857964065150337196),(1497,153934379556884),(1498,12101519014403300991001),(1499,1013431976379195542),(1500,70126220933327874010955926),(1501,25503309916),(1502,15385629518496565330012),(1503,8191196629828961018006),(1504,1017933926738911410),(1505,1044962122310688903),(1506,1026919676791791668),(1507,153941761531924),(1508,125350030385206),(1509,123160135065756),(1510,1531305793096949828),(1511,552186243925348651355177558041),(1512,95668787273862),(1513,981897982156111924),(1514,12101573072442370629640),(1515,1121514519011033236),(1516,136905372663977),(1517,4169450606598893994032),(1518,3837359667078345818120),(1519,1783483730447679532),(1520,154487558414356),(1521,1044961022799282245),(1522,1044961022798503973),(1523,436900847076155412),(1524,508960090381525012),(1525,14610298737421724516418),(1526,86867257270295),(1527,574474002033400409435856822470),(1528,3023201),(1529,851279847053607069),(1530,5050894465310819558462709572993076),(1531,34156139369260889183748144),(1532,3837359667078345834564),(1533,140753462124734),(1534,7342290587277540851780),(1535,2924841),(1536,89464348038150891455676441),(1537,828761849185280148),(1538,126459138834519),(1539,2695449),(1540,66497856775238581711151237),(1541,1022420481855627428),(1542,18858098736),(1543,92368640614409),(1544,154487894016080),(1545,4624934147632103109475549521879188),(1546,186930197864468),(1547,2793753),(1548,1531277205324800068),(1549,27917778992),(1550,117661570228358),(1551,8523368657784918950023),(1552,21542699068),(1553,153934245339143),(1554,3394583745769534332948),(1555,193529012559964),(1556,999917878961037335),(1557,126039224602988905170174037),(1558,1121528814004240436),(1559,16107044951),(1560,1121523864859648153),(1561,124258908332187),(1562,8560320698775009263749),(1563,12101573076290526912520),(1564,235851754471441),(1565,229252201357332),(1566,1121527164602982598),(1567,1022418282630906004),(1568,117659018911784),(1569,141303955193910),(1570,25502253109),(1571,1261037034399662085),(1572,10920927384338228887560),(1573,7674552683927042113669),(1574,66497561681378247422673036),(1575,968391031027835033),(1576,71637304344289428509073540),(1577,129757943210147),(1578,103915594285212),(1579,1711427237733433373),(1580,8449437547608159789189),(1581,1013428677844287638),(1582,65289890352963815388422277),(1583,131951059410985),(1584,176479200387132),(1585,933473892937211103989964546073),(1586,1261037035473543173),(1587,72846082459336082153635976),(1588,66497856797758229383905413),(1589,1080947483116970008),(1590,6051198665896525602885),(1591,810732055700734004),(1592,8560329705973257404567),(1593,7969952822021810364549),(1594,70126147164342885991891080),(1595,66527433310256),(1596,10469482550),(1597,9445818455308029493410),(1598,1130533264211607716),(1599,9445732860525622345887),(1600,2150175607069896720337864199553028),(1601,4624934140076169162931527503552660),(1602,1445708812404367385),(1603,12544240884268098887705),(1604,12101573076292473487368),(1605,77380144848956864553394321),(1606,3394583752915957235732),(1607,3394583752915957219336),(1608,3394583752916225695752),(1609,508962289740382268),(1610,995412629462950021),(1611,186923486978068),(1612,1153058408234655928),(1613,14647012062339038109700),(1614,123314603042287727034376258),(1615,1585320401323122719),(1616,1072087508416986776079123554312),(1617,175929444237353),(1618,132506655170695),(1619,1130524467044843668),(1620,968373436358566035),(1621,229254684647492),(1622,959366236432547868),(1623,1878060425221546052),(1624,1117018059497611305),(1625,1531277205727518788),(1626,1585320401255964703),(1627,1261054626988498963),(1628,9150589481488167305336),(1629,8412688192243149996164),(1630,67103315944335515105501319),(1631,62129185300509),(1632,8449622214436684669076),(1633,8117540287063797440669),(1634,16644882519),(1635,8117540287063797440645),(1636,128452537766644901264826376),(1637,1080983771162443888),(1638,12101532543344930578500),(1639,66527433293872),(1640,9482671416008819392678),(1641,10330568524684251570196),(1642,7464543298107294409687738402742352),(1643,1585329197751697485),(1644,77380144799408472895103136),(1645,995397782834733202),(1646,153934379556886),(1647,981901280825409620),(1648,193520556744784),(1649,567044548113810799563835556045),(1650,74961555258889419034435704),(1651,229255758520412),(1652,9150553421901131186296),(1653,21475319839),(1654,229254953140309),(1655,7859209291242790887558),(1656,999917878962176135),(1657,107598382910851807147368453),(1658,3837202016899514548232),(1659,120410953269398),(1660,1396146124343336982),(1661,72844459150362295791755409),(1662,25502244956),(1663,131956831289399),(1664,9224489056570990903486),(1665,1261054627659587589),(1666,25502122043),(1667,3088665),(1668,616559127186047359676207407156),(1669,131949516365878),(1670,544992731194359816),(1671,990910129817288852),(1672,126458064961591),(1673,21476384830),(1674,6004316231099598000573751083728900),(1675,25502244917),(1676,207993875794555024665588318212),(1677,65288783476248604302254213),(1678,108312969494662),(1679,107598235323384022354599972),(1680,972894630655205523),(1681,10920940892388331913241),(1682,62870009391721022342922376),(1683,1477290092405784584),(1684,31433842382078812268691464),(1685,25502253115),(1686,1085495069048881318),(1687,59379802406960),(1688,8117535783463230546077),(1689,136905372795096),(1690,69823657410009289765077124),(1691,7895918079571503816727),(1692,14611262516536061296671),(1693,1121523315976298665),(1694,65289927187903518518485139),(1695,67707889651730002742575252),(1696,1121528813937418453),(1697,72845418376549429549342860),(1698,1121528813870366817),(1699,10921017453581997211673),(1700,10920940892388331790341),(1701,126458199482454),(1702,132506722295971),(1703,1819512527466668073),(1704,14362288214),(1705,981902380337037398),(1706,3394583752918440419345),(1707,9445746396616225054880),(1708,67103352950441140932509842),(1709,193520556802065),(1710,1013430327178879126),(1711,12818677820),(1712,154487558414404),(1713,68916815471344631917691028),(1714,1026940575633998021),(1715,9445818455306821451935),(1716,46732935421981),(1717,6510067741),(1718,3800308532600855928854),(1719,3800277003554703794198),(1720,75264524615086170844102863),(1721,31435871618512959398289416),(1722,16108011632),(1723,15436906596),(1724,9445858997602965242062),(1725,67103352950414751847989380),(1726,508962289740324900),(1727,15053002578593220976646),(1728,12987985065750416711748),(1729,175925014814737),(1730,1153058409375604949),(1731,972895731105652807),(1732,6653437518339196800118881595719705),(1733,564565040003244952883033219204),(1734,10551960978765486694414),(1735,71335183677961894102401192),(1736,7674638256168252850309),(1737,8892393620598915989680),(1738,1585320400517718047),(1739,120411020517574),(1740,1396146123605008409),(1741,1121527164670107877),(1742,1121527164670107874),(1743,131407076188294),(1744,131407277514886),(1745,4564077015301645584507787325751447),(1746,13577312604388730724423),(1747,193520556818449),(1748,55531511914556),(1749,9445858993754137485446),(1750,12101532542245754421256),(1751,4665489063924366846413394807013524),(1752,136904298659993),(1753,950360688592978068),(1754,208914793406517),(1755,3984965149814021455932),(1756,4169432590551116972085),(1757,1121523316177797284),(1758,65288783381669163501232261),(1759,1121523864993964185),(1760,1080995317846433966),(1761,4169450606599229636625),(1762,69521204589670402033369222),(1763,131956697145449),(1764,7969822189595405721735),(1765,34156213156237184021954608),(1766,1049447026616762533),(1767,7969822190145161560199),(1768,1044962120431952038),(1769,68915560935102388437680260),(1770,62870636653085369849487496),(1771,8892375604550803300525),(1772,131952670613609),(1773,9187550532977523703905),(1774,1585320400987488287),(1775,1062977070912282788),(1776,136905372770488),(1777,55616491367525793297211525),(1778,1121526065091354820),(1779,262473513614020486333089488900),(1780,415998331756530938785947517062),(1781,972895731307823254),(1782,13577312604388730871856),(1783,1121527164602982497),(1784,1153058409308528824),(1785,80273342496889),(1786,1531279404817883156),(1787,62128917159996),(1788,208928684867629),(1789,1531276106215890964),(1790,968373436022988947),(1791,1126026915805282482),(1792,3579051193654126551065),(1793,2150175605558518084890695901233196),(1794,990910679573217413),(1795,70126147164364328347664516),(1796,9445732861074572828822),(1797,25233924209),(1798,1157556511042060466),(1799,981897982155882520),(1800,8449455562006065258644),(1801,1153058959735447774),(1802,981889732597473426),(1803,118211795476633),(1804,557134981030346132099586736261),(1805,1697914238821498888),(1806,1153052361591742654),(1807,1153054010859184318),(1808,8191327264457945718919),(1809,102266997989525),(1810,169330495365149),(1811,3837359667077540093960),(1812,65287861030954679141466247),(1813,238048294379540),(1814,8449626711987856973988),(1815,594283460661206683532781674650),(1816,8412530502474114867225),(1817,12685050031),(1818,8449563661043385147557),(1819,69219231389185426411004063),(1820,126457864577158),(1821,1657386792662138897),(1822,972895731106570390),(1823,1080943082923106385),(1824,131951059804241),(1825,9187325324955051303060),(1826,508963939276259413),(1827,972894631594926228),(1828,28991782972),(1829,153933305790481),(1830,1753209),(1831,8191327264457945768071),(1833,1121518367436087431),(1834,8191075032088661450767),(1835,8560329705973257412743),(1836,8191322758109539254407),(1837,8523395679382683246727),(1838,1121528813937500375),(1839,136904768757975),(1840,972895731106242695),(1841,1153054010657857726),(1842,1130525566757953671),(1843,9445746396616225120464),(1844,990910679572709523),(1845,6789217066326523355284),(1846,12986944727638283509791),(1847,136905372786914),(1848,1013430877135978650),(1849,1121520016770375833),(1850,1153058408301502617),(1851,68010268680583500598075549),(1852,1126026915335233695),(1853,131957301805245),(1854,9445854489604955381913),(1855,16644751480),(1856,2031830),(1857,1013428127752831126),(1858,77380144799411770892746909),(1859,13577312602188096593959),(1860,25502122029),(1861,999917878961578119),(1862,1013429776952729733),(1863,1022438075987951764),(1864,1261055726500126728),(1865,193520556818509),(1866,977398225181523992),(1867,2150158272886700134584116373004294),(1868,1121515609998917656),(1869,9150292209824074612856),(1870,262463237744553761983627837444),(1871,8080646798916378140820),(1872,382840057213919257),(1873,72544109497576526230200526),(1874,89464532510089730620424200),(1875,1319590975911280644),(1876,762601289780520574314646487046),(1877,13577312605488242499632),(1878,990910679572979859),(1879,132506655170758),(1880,8744747577974843482260),(1881,71939646596761015184359593),(1882,67103352950413652806238343),(1883,8560329705974398263431),(1884,15717068780757343856017412),(1885,3023169),(1886,8117526774614708363397),(1887,117661570228361),(1888,12101532534548031938567),(1889,89464348029142593159110664),(1890,14610298739071461736514),(1891,1004424226965717044),(1892,9187514498681872752846),(1893,169328750534692),(1894,1783483730783207455),(1895,10773132750418941878293),(1896,725163659088871452),(1897,1878047777884643353),(1898,3579091732647842619414),(1899,436900845062684701),(1900,3837202016899514548249),(1901,262470492037476332793393266734),(1902,1085497268072390852),(1903,262463237929061735117369688068),(1904,208914457780309),(1905,1819512527802261548),(1906,8191327264457341788313),(1907,119860593524790),(1908,68916889258320926755881092),(1909,1035947774888738918),(1910,140753462124766),(1911,1085493419445690537),(1912,131956831232041),(1913,981897982156013608),(1914,1085497268072390820),(1915,810731501515096085),(1916,59243416400319521383055493),(1917,1040457421158785193),(1918,14906410425567597281333),(1919,8264952076524132671509),(1920,140752387432511),(1921,77379443584413201310408854),(1922,309012282640630406939131454801057520451625),(1923,6678392464703473762332),(1924,53199193144132843315757192),(1925,1153058958460182727),(1926,981897982155915292),(1927,111225344837137533896097839),(1928,15435751478),(1929,15089819494548301324294),(1930,1044962122310926447),(1931,77380144799411771899764896),(1932,2150165701131656988572113682087940),(1933,75264155684703894810968198),(1934,9150287705672744869909),(1935,77380439947316950446899353),(1936,1121522216397635753),(1937,1121522215793655977),(1938,594281345004011761899538546821),(1939,194065480204308),(1940,5829873772402676318229),(1941,508962288934526993),(1942,56825896815999337094086789),(1943,70126220762169095992148113),(1944,8892375605650314879142),(1945,9150598491985956544632),(1946,9150598490336890331256),(1947,6420241645857810899091),(1948,2031703),(1949,4169419074802419204113),(1950,1013431426018943123),(1951,4169432590551452532804),(1952,131956831289431),(1953,1121523316177084485),(1954,65289853518005416600772660),(1955,13577312604388730724400),(1956,8486186851289075605528),(1957,175929444253743),(1958,65287897906426778783719557),(1959,72544109497576525424853124),(1960,5192913422498196758867234268659871),(1961,235852022906965),(1962,815249950523097250),(1963,9187559513783263952992),(1964,136905372786917),(1965,596757225156504618829234905250),(1966,16643981399),(1967,1603340847951945813),(1968,1261021641035644935),(1969,1914091971422257169),(1970,262463237929012188374643032068),(1971,508939744919584785),(1972,126458870366295),(1973,126455716831366),(1975,8302016732799110881332),(1976,126454038454296),(1977,122609238007862),(1978,4169450606599497875516),(1979,66499000473372251483439244),(1980,454910295165706260),(1981,3726679203736405581904),(1982,12101532540045590077457),(1983,1121528814003601508),(1984,72241878051680067519840390),(1985,1391626030229389320),(1986,1117024664285020265),(1987,12080439348),(1988,41210530509533317509903960959219826808),(1989,71635791567149200395419796),(1990,3726521559055132393513),(1991,1261055727171215367),(1992,126455917240372),(1993,101716906541081),(1994,72241878051680067519840389),(1995,9187523507528045756568),(1996,3837359667077540290577),(1998,92368641335345),(1999,9187519003931237310671),(2000,74959046177398833338679416),(2001,71335183677954199131553924),(2002,1121498023382663192),(2003,761170466211291221),(2004,153933305774097),(2005,67103463518288104782012566),(2006,126454038192152),(2007,136904701681871),(2008,176478395007061),(2009,6198808653876867432469),(2010,702608274738290709),(2011,8486204891529061244949),(2012,8412526031313100775445),(2013,4624924235346818366299457526612116),(2014,8486204919017993052181),(2015,136354877866039),(2016,1842034377115516977),(2017,116562259910788),(2018,124809201172684),(2019,3579060207449779937300),(2020,15436513332),(2021,70126147164368727669645445),(2022,66523205148692),(2023,67103020796430335752716433),(2024,125358352932996),(2025,13577312604388730871849),(2026,9187528014426543653016),(2027,1031444175731146949),(2028,68916889267328125742186644),(2031,65287897924442826694787205),(2032,66528037576796),(2033,7674732831760427630725),(2034,62870046294216368882516103),(2035,4868335444997579851766179214655632),(2036,1121523315305160857),(2037,1116971880478351369),(2038,1126024166355148978),(2039,1121498018953461784),(2040,12819210398),(2042,3837283093786361249800),(2043,136905372229734),(2044,1607818055877165076),(2045,9445858998152788189403),(2046,10201538584),(2047,6641530511650326749316),(2048,8486511133003174191143),(2049,89469365773264254690205732),(2050,65894242622850078675615876),(2051,1261089810957910024),(2052,508962287391154193),(2053,262470492037476332793191866409),(2055,175925551816745),(2056,7859128210505706209304),(2058,8892168410377017901201),(2059,66528037273641),(2060,14906410425567597264951),(2061,175926021627952),(2062,70124671222156655263531144),(2063,8449599694789079048340),(2064,277330607474187983474303238160),(2065,1008927826794610843),(2066,36059609722020470617676920475280834696),(2067,77379554490089513994657937),(2068,7248265269),(2069,1013431976379195590),(2070,81920864821333),(2071,68916667739741308687400985),(2072,53330005188637),(2074,1004420928095289396),(2075,1121528813870391512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751764 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x312c728cdc310ed 0x12542448bcb1edb 0x154430c8009183a 0x253c33284d1129a) (w 0x3e6e32189570c7e 0x9d438784991ed9 0x1266268894d0c2e 0x126413a8ec70d51)) (q (w 0x10f45e5868d0c2e 0x394224cc55109a2 0x16c40fc81ef156a 0x253430b82750e1e) (w 0x6a434e41ef89a2 0x11bc23181ef0cfa 0x3e6c24c8bd30aee 0x1aec35f84d50cca))) (q (q (w 0x14bc7f48bd709fe 0x18fc4a7861918de 0x2fd432189570962 0x6a62a884d1129a) (w 0x3c120f7c6651439 0x9d446d86170b16 0x150429f870f06aa 0xcc1fc8d630992)) (q (w 0x21dc63784f5006e 0x19f449486651076 0xf9c2978fe903de 0x253425885510352) (w 0x253c321895709a2 0x7e65fa86190c7e 0x16bc1aaceed0c2d 0x62436c81611bd2)))) (q (q (q (w 0x2c0fc8bcb0426 0x31bc01b80330012 0x24a4332883b10ee 0x3fa44a581ef0cfa) (w 0x15440d483e70a5e 0x255c268894d0962 0x186431f894f0c86 0x312c5e5416197ea)) (q (w 0x58460e82a9092a 0x1344332883b10ee 0x242978fe91252 0x190c4ab863f129e) (w 0x6a41fc83e717ea 0x2a5c19d416198de 0x144c6b185410d8a 0x7be30084150c06))) (q (q (w 0x145429f89f71ac5 0x6a427a816103de 0x18fc637800b0a5e 0x2fc44db416197ea) (w 0x1c3c2d788db1bba 0x9d45fe86168353 0x2f4c332868d0352 0x13544a583e707f2)) (q (w 0x2bdc28186bb0d7e 0x255c258816109fa 0x186431f8643129e 0x3fa44948c6f17ea) (w 0x58629784d1129a 0xdca0d4c4951895 0x19341b941ef8a52 0x1d943f5842a83f3))))) (q (q (q (q (w 0x12cc6088fa884eb 0x10962128cd48553 0x35ea237c5291fd1 0x126669a815b02b2) (w 0x203a27ac0090259 0x5bc50b84e31846 0x251444c8079133a 0x24a418d84b10c6e)) (q (w 0x2b2442487931722 0x3f469445139082 0x164c7b742398472 0x2f4a29fc5d30bb2) (w 0x14fc2b687970aea 0x15a4470453f842e 0x1aa62688ade8c03 0x1aa449486471f91))) (q (q (w 0x1bd45ce8c868d53 0x14fc45d89730ad2 0x2dbc4a48f2b10ee 0x22644a786650d52) (w 0x7e436e453f89a2 0x39720fcc4d10a7e 0x255c26883730c9e 0x12d458141f983f2)) (q (w 0x1aa63f489b68a7f 0x1aec7328da10459 0x17d42348afa845b 0x376a37ac24f0be6) (w 0x370428a47e997f6 0x287638586bb0dba 0x2f5a54bca35119d 0x39a55ac0e907ce)))) (q (q (q (w 0x151c36240e78672 0x151e06a80d90a2e 0x150411480df0d89 0x134c2a384fd09fe) (w 0x19c476e42298bb6 0x16fa56fcfd70a8f 0x1b2c4a14afb9e4e 0x2f4e0058228973b)) (q (w 0x4b420d86050a31 0x38c2a7412d903e 0x2fd681a851697e3 0x2ff66cb88df083d) (w 0x2e92183c49b060d 0x16fa24dc06f00d2 0x148c28a45818b02 0x329460e4c1189a6))) (q (q (w 0x38bc3874c6f9d5e 0x34a650689f699ab 0x109a6d0c48d0912 0x14526e0c52902aa) (w 0x2672717c52109a6 0x203e03c8f8f101e 0x255a728c665136d 0x40d47094ec79a66)) (q (w 0xfa61f48c189ddb 0x3ada50dc63d1435 0x31ca60cc5db0c82 0x15dc4b94c738242) (w 0x134c02a85189e0b 0x10142c18af09e4f 0x25627b6c5190a2e 0x32bc41f4f6f973a)))))) (q (q (q (q (q (w 0x3e6e30e890d0cca 0x4844ac81611f91 0x161c52a4fdb8c0a 0x250c3658fda9fbb) (w 0x22ec5278a609fb7 0x4840968fc894c3 0x2fd47238111023a 0x4b629184d31fb6)) (q (w 0x394c44980d507c1 0x4427a4fdb9c5e 0x3dde2b78f7689eb 0x343a7f4c6e71af1) (w 0x11f452a4ff387fa 0x36346cc85bd05de 0x2e443bb89fb1042 0x5a41d283990ebe))) (q (q (w 0x2bdc2aa80e90ede 0x254c4a286cb12b2 0x40d422885830aa2 0x226409d859b129a) (w 0x236c4a183bf025a 0xf0476d447d8b5a 0x3b6e67583d507ae 0x14847028fdb15ed)) (q (w 0x11f47b7900d89a6 0x174223ec8fb0aa2 0x12846ca5013842e 0xa9438981f8a067) (w 0x253c599895683f3 0x2cce1b9864d0c9e 0x37bc2ed80df1c19 0x34244a78951103e)))) (q (q (q (w 0xf9c214862b0c42 0x2b240b480e917ae 0x12c441088191722 0x1b74699895716be) (w 0x11f4096889909a6 0x10a206fc1310a42 0x2e445648169156a 0x2d7c25888211032)) (q (w 0x2ccc370871112ae 0x7e44a680df0c32 0x394c44984050262 0x22644ac85211c5e) (w 0x2caa06fc47d025a 0x1c3a40cc817146a 0x3a5427e4ab58a1a 0x1a7458b883e9657))) (q (q (w 0x3862599c6650c56 0x342610a800b0232 0x386601b846b0801 0x3c5281ac6390da9) (w 0x3c56143869f04ba 0x9ee60e849104f5 0x3d9609981391ec9 0x40e609981391749)) (q (w 0x17ca26ec4dd0dd5 0x10fc3f946eb9c6a 0x18e470d90348fe7 0x144914e1b80f2) (w 0x248e092803e800b 0x38d612b83fb0bed 0x328a81dc3a70899 0x40f603c878d8f1a))))) (q (q (q (q (w 0x185a81fc6c913ad 0x94c71647018e02 0x1a3440880149c5b 0x44c09287f29023) (w 0x2bcc62f8286a083 0x41167eb85f0a087 0x264c4a587ed1189 0x376441c8940a08f)) (q (w 0x26843f688d29073 0x4126062821e9bb3 0x3f5c8228c511b75 0x3792628c63f0bb6) (w 0x14f2825c47108d6 0xe84305453d8aae 0x413e18c8ae0a09b 0x1bdc174845714a9))) (q (q (w 0x37e468283d707a2 0x1ae437482b288af 0x366e31f8d9aa0a3 0x10fa0bfc15302fd) (w 0xd8412b835b066e 0x409e2639026a0a7 0x380a5a6c2171699 0x3a4c2dc85bd0aaa)) (q (w 0x3a4e4968a549c07 0x1a43c081091661 0x1f8c78984e88f03 0x2b641888f0ea0ab) (w 0x29be53784e89e1f 0x415e2b5857110bd 0x127fbcff70009 0x19043e34d4d9a9a)))) (q (q (q (w 0x3c616780f08f8f 0x3702167c71103c9 0x84c60445a58b4a 0x203626c880c9813) (w 0x3e7a0f1c4d303c5 0x16a46d04dc18b3e 0x36b63178dac9b43 0x2fba4f0c5af13c1)) (q (w 0x16a46944bef882a 0x3c0e0028f029a53 0x2eaa48bc123122d 0x18a46004bab880e) (w 0x1ce18c80729803 0x27ba1a2c0ed0689 0x187c2f349ef8412 0x187e71e8dae8bcf))) (q (q (w 0x14fa609c1291825 0x1b411c453f80ea 0x33263188cc88473 0x1f2a56cccfd15b1) (w 0x33f422b47cb8c6e 0xc7613c831c88af 0x2c2a6d7c62512cd 0x73a271c3a109c6)) (q (w 0xd601a8c4d05b2 0x3ac63a88eb11899 0x1ac430882f708bd 0x1c543738ffa8d63) (w 0xc561d283149f3f 0x1ae45c182f70c21 0x3fee25d849c85ef 0x381a82cc00f0fe5))))))) (q (q (q (q (q (q (w 0x381e2ed8efb049a 0x1bca62ac2ad18a9 0x4fc789505b8a76 0x156a82ec16f02da) (w 0x3c4c32f455b8952 0x417403780690e56 0x2c0088088a0bb 0x4ac5eb8768a0bf)) (q (w 0x14ac45b506187fa 0x15b41c850638ae6 0x41962cd8cf08723 0x1ac2734c1151cd1) (w 0x176c12b824d1f86 0x1ac631e8edd1dea 0xe4a76ec6491cb9 0xdb44284fc38d1e))) (q (q (w 0x12f42cc85d0a0cf 0x10f473281b8a0d3 0x21cc5af506b8d76 0x10c4229842e90e7) (w 0x169c1038faa88a7 0x41be6d085d6a0db 0x175a838cff10769 0x3b0a231c5d308c6)) (q (w 0x1aa44924ec38c62 0x41d63478b82a0e7 0xda282ad0550825 0x153a3c4ca310f12) (w 0x2c2283bc1990ada 0x3074180507984f6 0x41f62a88c82a0f7 0x41fe1c982531581)))) (q (q (q (w 0x3356373819919a9 0x1fa2840c31919e9 0x1c2a3f4c7110d06 0x1caa841c6e70b4e) (w 0x9246264235846a 0x3ac46f285f31c32 0x8bc53850858bb6 0x421e19b8dfe94e3)) (q (w 0x2e7c48b86c31b15 0x13542b58a20922f 0x31cc0188db29443 0x1f5c5114d8b8246) (w 0x41f61ca907ca113 0x1ef20bfc20d02fd 0x136c62d508b8b1a 0x28ca846c52702a2))) (q (q (w 0x5ba519c31b0962 0x3b82434c07910d2 0x1f7c53e87a110ca 0x1242fe84131662) (w 0x5ac5da84ab0946 0x20fc3528a170d3e 0xc6c3b0878b0fce 0xfb431887530cca)) (q (w 0x23401545fd80f2 0x12e43fe87410e3e 0x218c55e402b930a 0x26ac50b408d9702) (w 0x12e458d47419a9e 0x34c21b84350aae 0xc6c18c816d0276 0x1ffc07c8b9107da))))) (q (q (q (q (w 0x3bc5d2876b1e26 0xf3c318807901fa 0x26a4771874106fe 0x177c0e9894b014a) (w 0x1e43c982330fae 0x42407e80ef0c62 0x2582069c96112ea 0x42406983990e82)) (q (w 0x1e4c11989a912ea 0x3f4077863100f2 0x34c175896081a7 0x2e4403c816f1722) (w 0x34c4048b3081a7 0x2e947628b9886ff 0x24945da84770096 0x3f406987ef1012))) (q (q (w 0xfb44d4897501de 0x10441f58e96886f 0x1d067898d7e8823 0x199425c83191045) (w 0xfac3d087fd0bca 0x11dc2088741009a 0x20ac4928bb5119e 0x34c05287ef1012)) (q (w 0x74c4a5837f086e 0x177c4d4897500f2 0x2f72069c3ed0c62 0x12cc1f680770c62) (w 0x34ba1f5c9a506ff 0x104618983a50cda 0x161421d8c9d124d 0x19ea21bc9c90b12)))) (q (q (q (w 0x2b82238c2e108e2 0x1946444589863e 0x140c46d83e714c2 0x293c0b0852f1bba) (w 0x211c2898ac91472 0x159425886a51082 0xc6c332862d04f2 0x252423e894b0aa2)) (q (w 0x22ec83188da82c3 0x1f5c5c88ae11d22 0x1e32336c4d11132 0x85c46d8973027a) (w 0x127c43b85d90342 0x19b442489b7121a 0x1c4c295889900f2 0x252c0b0894d09a2))) (q (q (w 0x1994316855108fa 0x2e744ac831b12a2 0xdcc18141619292 0x2564268852b04f2) (w 0x12c45ed466d9292 0x18b40b0866d129a 0x5865ce831b0cca 0x253449284d11131)) (q (w 0x20fc4208ab71592 0x19b6332862d0d4a 0x2541728f37103d 0x73c3cf80410122) (w 0xe641d28ba50392 0x1544762843b072a 0x1bc40748cf301de 0x27fc3a98b2f119e)))))) (q (q (q (q (q (w 0x254c47d8a3513da 0x726332862d128a 0x29f41cc816709c9 0xbc42f28829011a) (w 0x20fc50b823308b6 0xc6c332862d0f16 0x85c0e4408d80f2 0x226404687531736)) (q (w 0x12d44a6887709a2 0x19b425884ab0946 0x177c4a28953178a 0x98441141c98636) (w 0xbc63928d3884c3 0x2e744ac81c902c1 0x3f4a0e4c6c702c3 0x13444a6862d0cca))) (q (q (w 0x2bd2268c1c912b2 0x2522336c8bb0aca 0x177c1f6865115ce 0x25642fd869704f2) (w 0x20fc4f685e50392 0x18b4332816109a2 0x58c0e489591fde 0x69c28941c982c2)) (q (w 0xc6c33689b717ee 0x2522268c4b104f2 0x361223ec55d08fa 0x25244ac85138e26) (w 0x20ac42b8f5f1c16 0x28c413289428cdb 0x19444a6866d0f26 0x72444c831b09a2)))) (q (q (q (w 0x18b433281610bf6 0x58613c85df0d2e 0x17620e4c3f90a05 0x36ea268c4c30e26) (w 0x9741178b071a4e 0x2b2457f82871a46 0x191c543466d80f2 0x1e8619690148ed7)) (q (w 0x2d944a5852503f1 0xb3c20f8d9683f3 0x30e43ea47df888e 0xc2c19783d510ee) (w 0x253a3fec1f9129a 0x1b8c40fc7f70c9a 0x252428d8957080a 0xdc470b815503ae))) (q (q (w 0x218e2d681f9129a 0x75c371881f12ad 0x36aa0ebc1f9129a 0x2f8c272481f8db2) (w 0x205c4a78a35049e 0x34cc4ab8b5f0fee 0x1afc20281d7103e 0x253428b851b0d76)) (q (w 0x3d2a0ebc00903f2 0x126c3938ad9089e 0x5a40b680ef00d2 0x205c3eb8b9113fe) (w 0x255a227cb5f1042 0x4c422788bb97b2 0x226406f894903ae 0x25144a985ad10c6))))) (q (q (q (q (w 0x740fc894d0da6 0x226409d844e83af 0x253c32686e306e2 0x205c4a28953156e) (w 0x7e44a684b10b7e 0x2fd478289d890c7 0x4b42698e0502ba 0x20843eb88631292)) (q (w 0x2f644ab84b10b7e 0x7e44a681d711b6 0x75e00e80090016 0x11f60fc847d1299) (w 0x218e5af8ab7102d 0x75e23e81d71285 0x249e2698fdb1975 0x252e4a188511f21))) (q (q (w 0x34d44a886211e1d 0x210c22781311936 0x206c01187d713fe 0x12c45af8821102e) (w 0x11f44a2895311f6 0xdc444c894303ae 0x37c4a481f9129a 0x37e4a588bb0da6)) (q (w 0x308c17780d11d39 0x77c50481690042 0x4ec6cc8ceb1b1a 0x16b44ab88db077e) (w 0x1eec5c8877b17b2 0x160c2dc88210fae 0x252c1b8889901be 0x253423e894512a6)))) (q (q (q (w 0x28ba06fc94303f2 0xb3c7c841d7946e 0x1f5c1ea831b12ae 0x24a423e85b91042) (w 0xefc0fc894d01be 0x250c2c185ad11b6 0x21cc614876c8ef7 0x10143b648bb8962)) (q (w 0x7e44a6847d0a36 0x236a3b6c77b00ca 0x4c40aa89431ade 0x22ec44c876d1297) (w 0xc6c3bd847d00ca 0x253425880df1252 0x6123b6c95103f2 0x139c50680e90db2))) (q (q (w 0x16fc33e8817146a 0x2534258847d1b96 0x252430c876d03f2 0x25444a58517025a) (w 0xc6c0b0894f0c7e 0x1dec06f892912ae 0x226403c88ba8edb 0x24a423e89570eda)) (q (w 0x7e44a6877b01be 0x3b1a3b6cc2d0c32 0x37c494894f02c2 0x11ac06148bb8eda) (w 0x105c02d801510f6 0x21dc08682130012 0x10a47be8065093e 0x101449488fb085e)))))))) (q (q (q (q (q (q (q (w 0x25446a28956882f 0x105c31486371297 0x11f427288050fd6 0x7e44a680df1252) (w 0x1b8c36e82cd084e 0x145c28d88bb0eda 0x105e09689490ef6 0xefc213d0891041)) (q (w 0x81c25988db0b7e 0x24086818110ee 0x17d443d80310072 0xb3445d841707ce) (w 0x1afc37186dd1586 0x11f447d85170a36 0x25343bd80df1252 0x43644c876d03f2))) (q (q (w 0x17c401a846d0af1 0x105e35f84d90bea 0x1a9c2238ddb083d 0x17c42368af90af2) (w 0x10f4223857890ef 0x21de43b85db083e 0xfc2fc8d330ea1 0x105c28a8877006a)) (q (w 0x7e44a6877b01be 0x5d40ab8605025a 0xb34086817102e6 0x1db437188990dba) (w 0x15346ff841e806b 0x283c0e3844701c6 0x37fc1c1833a82eb 0x150c2a0841f038a)))) (q (q (q (w 0x14540ba8579088e 0x150e2bc8a0e82eb 0x38641fd817509b2 0x5cc0b882cd006a) (w 0x1dec0fc86e30dba 0x544302812d0eda 0x2264086815702aa 0x5847c3894a806b)) (q (w 0x37c4948035129e 0xd60fc894d0ef6 0xd40b183730dc5 0xd659f80df0eda) (w 0x76206fc6491a65 0x1594403410d874e 0x2f0c180412d874e 0x3ebc63741619d7e))) (q (q (w 0x5d613d830082e3 0x38e07280e30d89 0x39601a8529167d 0x19f445f866d1081) (w 0x18dc18d84b11bde 0xb3640b855a84f7 0x113c64d865517bd 0x20843eb89470046)) (q (w 0x2d7c40b89ff1a0a 0x39bc4ab8943089f 0x2cfc290847d1292 0x226401a894512a6) (w 0x25222a6c1f9129a 0xd4290847d10c6 0x253c59f81f9129a 0x15e6072854d0bb6))))) (q (q (q (q (w 0xedc39887fd1251 0x1a0c3f48eed179e 0x7e44a687111a8a 0x14844a4847d0c86) (w 0x255c59f86b9006a 0x39444c854d0af2 0x39648882cc806b 0x7e6250840917f1)) (q (w 0x126c20785b51fe9 0x3f22166c9d10e56 0x19cc6454035806a 0x10ec3378ee08813) (w 0x341c725447d906a 0x11dc209454d9c16 0x3c4c21784330fc6 0x19dc822441382ca))) (q (q (w 0x1474306870e8af3 0x5b409c8f128b6b 0x10ec5f5849b02de 0x32d42ad9033196e) (w 0x195608c8f4c8c0b 0x1cca3b6c4570b7d 0x4fc7b04733877a 0xdd40428fde8ef7)) (q (w 0x1ff622481550932 0x3dba403c4471fd1 0x125432e4035806a 0x234407c88ae892b) (w 0x218e3698b2a8cbb 0x152a43bc59f1e2d 0x264a081c103073e 0x18f46eb454b81a6)))) (q (q (q (w 0x147c113487b8bb6 0x2266373870a844f 0x22ee6058b4306c1 0x22b645689831d19) (w 0x236e4d286c91389 0xd247dc6d11349 0x2b8c5af4929968e 0x25162d48cb89287)) (q (w 0x307a4a4c5710391 0x241c01a494b82ae 0x374c08787f2920f 0x49c08a87f2929b) (w 0x165e2cb9076822b 0x19ea4a7c6531a7d 0x1b246a5467b88da 0x254e36488c492a3))) (q (q (w 0x230a4abc6c9134d 0x268a4acc55d0aca 0x13e401d49738d92 0x2e7c2ed86471b76) (w 0x28de2fd83b29393 0xf9c27c8a6f12bd 0x258a527c3a101d2 0x257c550855d1e42)) (q (w 0x72a530c03501d2 0x15941c188bd0412 0x21e47068c3311ba 0x376c1598fc71572) (w 0x226c4b18f670962 0x2984297852b09e6 0x379457c875108da 0xe8451b896d149e)))))) (q (q (q (q (q (w 0x23fc2ed864701d2 0x8bc6f88b9f12c2 0x272412680350492 0xba43e283c28397) (w 0x2ea41eb8d2b0936 0x1f3c43389f302de 0x29ac3d889f90ece 0xd141a487a70f5e)) (q (w 0xa2c58383a1080a 0xd5c01c8259006a 0x36ec33182dd045e 0x13e44b089631bca) (w 0x18fc0748b6f0a56 0x5e444d86db01ae 0x4bc0088f1a868b 0x176c01d80390516))) (q (q (w 0xd261a281790c7e 0xab40088f8108bd 0x176c01c8259025e 0x176c1a4803b0c7e) (w 0xd261a281790c7e 0xd241c1c3570075 0xd1431f85db0a0a 0x258c1ab89288693)) (q (w 0xd244b085250076 0x5e444d834512be 0x2cb20bcc63f0bb6 0x388c25884fd0aa2) (w 0x2d1c4af84d51bfe 0x367437c89631dce 0x11a41d08a871f5e 0x36ec2f9896d0cc6)))) (q (q (q (w 0x176c15882491dde 0xd47d28a9f0c7e 0x19e21a2cb9f06da 0x176c6dd85f307ee) (w 0x6f443c43498c7e 0x30747b384f500b6 0x11b4281900d01d2 0x23fc2f7867908ca)) (q (w 0x2d1c4af83a112da 0x15442a741bd806a 0x411426a8c331572 0xa4c1488b07037a) (w 0xe844af83490516 0x367437e8963168e 0x2a1c7d790510566 0x2a7c47f863f0bb6))) (q (q (w 0xdb401a8fa506e2 0x1c444b68345173e 0x9641a441bd953e 0x6f47c98b9e8523) (w 0x363c33188d6868b 0x3e2a279c0350742 0x13d64f285f305be 0x81c3f2858b11b9)) (q (w 0x22f407484f309ea 0x38c2ae87ed1536 0xd41d0896112be 0x13ce495896d0636) (w 0x5d227ac5791dcd 0x1354706833b0022 0x1be42ed82b109ea 0x11b47e541758dfe))))) (q (q (q (q (w 0x5d46c782910cf2 0x2a7c7d786f909e6 0x18fc2ed8ddb037a 0x1c444b183451136) (w 0x5d654f8713153e 0xd5c1a2c353039d 0x19e423684691b76 0x2a2438e44f98ea2)) (q (w 0x258a2bccc79117a 0x6f4495869504f6 0x2e7c0ba833d1586 0x5d654f871112da) (w 0x17be20d8c71183d 0x3b9c7eb8d2118a1 0x2fbc47f87f90452 0x18fc0de84d30bde))) (q (q (w 0xf461a47a78bb6 0x1e9e31f85db0f4e 0x372a3e2cb0b107d 0x2a1c4b184b10aba) (w 0x19f43d3895f0c7e 0x5d449586371b36 0x6f4495831b037a 0x25b20baca9f1886)) (q (w 0x95c6c741bd84f6 0x2be433c84010be6 0xab41398c1d087a 0x176c22f86110c1e) (w 0x85c70c834488bf 0x198c43c85f10be6 0x2b8434f8e3b117a 0xc6c33687d11082)))) (q (q (q (w 0x18dc298889b0bb6 0x117c33e892b12da 0x258c29585251eb2 0x5d46f881790c7e) (w 0x17cc1f38a70868b 0xd141b947a78be2 0x5d46f889630a62 0x30dc0658878868b)) (q (w 0x1fac1f382d70066 0x201457c86790802 0x1e9c273875108da 0x1e44af80351dee) (w 0x15444b686371136 0x15d437585f08f4f 0x2b8434f88bd0cc6 0xc6c33687d11082))) (q (q (w 0xd142e285c10f4e 0x18dc298889b0bb6 0x117c33e892b12da 0x258c29585251eb2) (w 0x80a1a2c63f02ea 0x1c4c1a2405f80be 0x1fb445e434592c6 0x72c7038035210a)) (q (w 0x1b6c2e685c30dea 0x257c292863f0bb6 0xd140ba89630a56 0x22f410b90848b83) (w 0x2a6c3f688790aa2 0xd477b83a11ece 0x17046f88a7f02f2 0x14ac4af863f12da))))))) (q (q (q (q (q (q (w 0x5d44b185311136 0xd162ed8e6f068a 0x29fc2e0c9291f49 0x17161a2863f1be2) (w 0x2cb22e6c55d1639 0xe842e68de50cc6 0x157470384b1006a 0x171436d86f5068a)) (q (w 0x25b431f85db02ea 0x381a2e2c95f1eb2 0x2d1c44d46eb8c7e 0x121e24383d68f4f) (w 0x1fe426b901f0339 0xc2c18f88791236 0x15442b288bd090e 0x38320cec7c7165a))) (q (q (w 0x411427b84f117e2 0xe840ce86630be2 0x14840e5867d006a 0x376c37c86fd1f5e) (w 0x25b4258863f0bb6 0x17141a286db12f2 0xb7c1a4419d82ea 0x67412689190be6)) (q (w 0x1b6c0e589791a76 0x1714290863f0bb6 0x3ec36b419d82ea 0x162c7e38bab081e) (w 0x3ac410488dd17da 0x155418f88bd10f2 0x2cb424385510aca 0x35c4b684b11bee)))) (q (q (q (w 0x198c01a83a112d2 0x2fb428441cb9cde 0x12c42a790830b06 0x20444b68c330712) (w 0x547ac82b320a2 0x2c1c78d84050926 0xfdc27882490516 0x72c2f885f309ee)) (q (w 0x6746f88a7f02f2 0x14bc290889b12c2 0x19f40ba88ff0b8a 0x18fc2ed83451bb6) (w 0x51c2ae87c482f3 0xe841b9880312be 0x176c6ed867d0636 0xd40bc892b0c7e))) (q (q (w 0x5d436d834512da 0x2e0c37384f4833b 0xcec7f641cb91fe 0x2414882b109ea) (w 0x5e40e5907b0022 0x376c3478faf1eb2 0x72e31f85db068a 0x226a0cecf590339)) (q (w 0xd140ba8529037a 0x1e9a148c1791256 0xa440e5895f09e6 0x3d640ce8df10df2) (w 0x18fc2ed83451bb6 0x281a0cec03502f2 0x22f407483ad032e 0x151c1f38e01191e))))) (q (q (q (q (w 0xafc19a8bc11dce 0x237434286871bae 0x257c03c88330522 0x35c29485211136) (w 0x376c0ba896911fe 0x24ac31f85db068a 0x20fa0e5c19d02f2 0x2f6c0a386631856)) (q (w 0x25b418d84b10c6e 0x5d4299836f146e 0xd146ed867d0b66 0x5e4495863f0bb6) (w 0x6760e5895f033a 0x14bc44d8e6f0379 0x176c1a28175033a 0x6f20cec1791256))) (q (q (w 0x5e449583451eb2 0x257c0ba852f1136 0x5d61a2819d0aba 0x37920bcc4dd0031) (w 0x2c4c1fe819d88da 0x6f631f85db1f96 0x328c3e98843028d 0x169c36d88988397)) (q (w 0xcee5a3899e8523 0x22ba1a2c48d0991 0x169c7d5433b8676 0xe261fd800e8693) (w 0x3d3a26ec5951131 0x20ec44144f1801e 0xab48288e7889e7 0x22f42c181291cd6)))) (q (q (q (w 0x14cc258810d0a12 0x10141b6817512ca 0x144b1896d0c8e 0x1fdc4af44f592c2) (w 0x25943238c3109ef 0x148427b450982ea 0x13dc28484f489ef 0x25944b68963080a)) (q (w 0x240446e44f582ea 0x101427b896109ea 0x5d44b2896d12c6 0x14261378dd089eb) (w 0x644735902d12bd 0x395a0c8c963000a 0x6444f18f070d82 0x140d38bf31cd6))) (q (q (w 0x43445e41918a12 0x5d44b286650322 0x191c1b6896d12c6 0x324a27ac4f50323) (w 0x5d44b2854f8742 0xc441e1458b806a 0xf0e7e38aa90ede 0x3ec0768a290599)) (q (w 0x1d844ff8d2a859b 0x1f2416681690786 0xe845d58beb0876 0x226c4b0862b0962) (w 0x15844af8c310a42 0xd42c5855d0aaa 0x25a406b864709ea 0x258c0ba89650cca)))))) (q (q (q (q (q (w 0x1f9c64442cd92da 0x1bc1f880fb08ea 0x34ac48243c38c56 0x1f5c4ff8ba907ae) (w 0x1f0c21b8821102e 0x4f41e1871f13a2 0x14844b081370282 0x25a406b8b4712be)) (q (w 0x4f601a83a10cca 0x14a44af814f12c1 0x15dc74741419862 0x1c3c79f8f7307ce) (w 0x34ec34783c720a2 0x2fb40948e6b055a 0x101427b89610a66 0x226c09e836d0322))) (q (q (w 0x18ac08688bd0282 0x5d44b28647000a 0x4f6166896312da 0x14944af8fa712c1) (w 0x5d44b2813d0a56 0xdb42e0413d92da 0x5064b1813d10a2 0x16f41f38caf102d)) (q (w 0x4034269858309f6 0x3afc02d8d24829f 0x19f430a88dd10f2 0x11841388fc71ece) (w 0x10fc0748b33087a 0x381427e840308d6 0x22f473484b109f6 0x16e4b08965021a)))) (q (q (q (w 0x1afc6ed867d1665 0x153c2a8814f00b6 0xd400286650742 0x226c09e885106da) (w 0x191c0a0895f1862 0x12c40ba89650c56 0x2f1a02dc96312da 0x2f2427441419722)) (q (w 0x4f43b541919dee 0xf9c7ba405b80b6 0x4a46098503072a 0x3a4445e88dd0416) (w 0x18b43eb8b9115c2 0xc6c03c89650cca 0x31e4226413d9256 0xf9c28180e90252))) (q (q (w 0x18b409e882b0bca 0x24ac18d89650cca 0x25842cd900c827b 0x238445e413d827a) (w 0x24ac09e85510ae6 0x203a09ec9650cca 0x26dc3b288411592 0x294258810d1992)) (q (w 0xcf403c86650c5a 0x258c295813c859b 0x259406b8f93059a 0x16c00284e11256) (w 0x25b21e1c17512da 0x16c49583f1972a 0x11361f88964886f 0x11d634684151a51))))) (q (q (q (q (w 0x5d41e1844d1585 0x17621e1c05b1256 0x10dc561444d8986 0x10de0ba896502c6) (w 0x2de2274cf2b1135 0x1e5c5be8ee70986 0x35c2fe8a89042e 0x21e44b0852512d2)) (q (w 0xd4052896309d2 0x2594495889b03a6 0x283c82f82fa89eb 0x17440e7859d075e) (w 0x85c26180970aea 0x146c35f8c7089ef 0x162e20a85991642 0x1aa227bc4f71dcd))) (q (q (w 0x10142e88bb5093e 0x13dc2b68b270b26 0x3a454482170b16 0x13d436c86650bfa) (w 0x258c29284e910f2 0x2f240e98035014a 0x24ac316896901ae 0x5d44b2896d00b6)) (q (w 0x10dc44d83c312be 0x1614502443792c2 0x3c4c033826089d3 0x13a464e8a5513a2) (w 0xe6425784a713ce 0x10445d1823917ee 0x25a406b889b0636 0x19e2ae86650c5a)))) (q (q (q (w 0x8e60b18b951585 0x2ed2130c33d06e5 0x1d4c3f3808d080e 0x25944b480d71792) (w 0x20544b244af82ea 0x18b483944e982ea 0x160c2078ba489eb 0x127c25185d51d8a)) (q (w 0x3cac43c821709ea 0x3bc27485510e26 0x180445e84af01fa 0x8e444d806712c6) (w 0xf0c4af84370cca 0x5d44b2896901ae 0x19e02d892b12da 0x85c37880e920f9))) (q (q (w 0x22f44ff8753165e 0x35c3328601011a 0x74c01a83ed12d2 0x258c251892b12ca) (w 0x5d425a88790962 0x8e433284f48473 0x16c495817512ca 0x226a11cc06712da)) (q (w 0x8e603382391b62 0x25b411c8a0312c5 0x325211cc17512ca 0x39421e1c4d3071e) (w 0x4443fc440f8c5a 0x2f5a21bc4d31976 0x307c21b89810242 0x12be269852f02ea))))))))) (q (q (q (q (q (q (q (q (w 0x103c45e81c1107d 0x10dc70285510786 0x259426984af02ae 0x12c402d892b02ea) (w 0x257c297896d12c6 0x21e20e0c0670472 0x317441d8189041a 0x13fc65d83e718e6)) (q (w 0x103e5ca8a528787 0x22545b881c31481 0xd445e891712fa 0xf0c3618b95021a) (w 0x14bc0e08665081e 0x16c495817512ca 0x8e44af896d12c6 0xb3401a41c180ce))) (q (q (w 0x24ac4b280d7172a 0xf0e0ad8c1e859b 0x258c0e082cd1135 0x8e40ba805b12da) (w 0x14ac002813c8383 0x24ac4b68b95006a 0x8e44af81c100b6 0x172a09ec17512ca)) (q (w 0xd409e889b14a6 0x14ac56b86e3172a 0x19c11c895f0382 0x5d44b2896d1256) (w 0x1e7a02dc05b000a 0x3dc7154067874a 0x219c6da413d8756 0x15a4648413d827a)))) (q (q (q (w 0x8e65f9835a8383 0xe844258f530f5d 0x219c57242cd8aba 0x10542d5851c881f) (w 0x12be08688b8886f 0x4c476a8d871fe9 0x13a625880791eda 0xd227bca03114d)) (q (w 0x162e0e98585814a 0x223a2e0c2071189 0x74c4ca45c5821a 0x15d42b6800e83a7) (w 0x39bc3418bfa8b97 0x3bdc5a581908be3 0x14c481b4191806a 0x58c0c8895e8d53))) (q (q (w 0x16c32187171b0a 0xaa0c8c17512c6 0x2ed44928137080e 0x27547d4816b0466) (w 0x2e443c987eb10ca 0x2cc4404880514fa 0xae03c81c10c62 0x2f225cc9850971)) (q (w 0x2bb443c8319094a 0x1e4c3a68233011e 0x3b142038bb50fde 0x25a406b85510ace) (w 0x1d0c03c81c10c62 0x9ac17780b8817b 0xc642568a17011e 0x2ed420384b900f2))))) (q (q (q (q (w 0x1d343f588650466 0x20244028a7d0f26 0x1d0c05e8b99163e 0x3c4c5d287870ffe) (w 0x3a4446e8f8f0212 0x1e40e086310bf6 0x259401580fd01de 0x3c62047c69701ae)) (q (w 0x1fac5cc8bb51d82 0x23c3b08765146a 0x18c401580ef01fa 0x29fc72e892b12c2) (w 0x35c34b8bc90322 0x257c0ba896512d2 0x16c32187171b0a 0x1aa444d402b92c6))) (q (q (w 0xae02d89630056 0x2584294858b1135 0x29444d408f92ca 0x2b0a05cc9611b7e) (w 0x13940b18805104e 0xb3c04785050a66 0x257c2ae83ed0766 0xac2d9805b0bf6)) (q (w 0xdca047c17512ca 0x17ec1d982cf0a5e 0x23c19e827900b6 0x2e605c8034817b) (w 0x127c3458b670725 0x23fc4f88af111ba 0xd7c54a8bb08323 0xbf476c8bf30616)))) (q (q (q (w 0x644202861504ba 0x259431888ff0252 0x6461db868300f2 0x64445e8c791dad) (w 0x160c38286c1076e 0x226c6a28e6f0fd2 0x5d404780b91602 0x16c32180bd006a)) (q (w 0x23e02d87110056 0x1ab205cca3700b5 0x198c51c85bd093e 0xedc5d48b530faa) (w 0x351438887e90b06 0xe84015805b0c86 0x24ac05c836d006a 0x20c14d402b811e))) (q (q (w 0x23e64a8e0480b7 0x2e634284150c29 0x24dc4538b470b09 0x5d6368802a817b) (w 0x29520c8c31b08b5 0x1ef442e42ef962a 0x35c2ad8df90767 0x408c0e244079a0a)) (q (w 0x12b6771878888b7 0xf4a25cc13b0a7d 0x1aaa29fc569074e 0x29fc7038efb0066) (w 0xd7a2c5c63f0bb6 0xf8a345c337022e 0xf8e0c0865500f6 0x1aa62dd83bf14c9)))))) (q (q (q (q (q (w 0x13ea355cb211ac5 0x40f2356c4d30a42 0x39ec45d46d7874e 0x176c2f98dbb07ee) (w 0xcbc7f88bb08e0b 0x1f160478cba8f87 0x7260078c950391 0x27c0e781e70399)) (q (w 0x1f545d7409f8aee 0xe943b0876713fe 0x15941d3894283cf 0x176c37a86ea8f93) (w 0x5d445146eb8c8e 0x1fde74c82ce8fcb 0x2acc57b47f982ea 0x2d6c3e780e913fe))) (q (q (w 0x12623ffc3a107a2 0xefc3ff44998b5a 0x223c04784991122 0x2284269838f0056) (w 0x21ac185805a8fff 0x219c3eb858907ae 0x2fc4538665130e 0x126428a87c7007a)) (q (w 0x159481888910b5a 0x228c74c84d30ffe 0xe8445083330056 0x191c1b887f9115e) (w 0xf60ba836d006a 0x228401e85131149 0x3a6201ec64706e2 0xf4428802b0da2)))) (q (q (q (w 0x16e0ba89a2807b 0x191c45187131cf9 0x2fe015805b0da2 0x25e41eb831f1359) (w 0xe846ad88210fae 0x26942ed86f48a27 0x25e23fcc697102a 0x17340ce47ff86e2)) (q (w 0x26942ed8f4f210a 0x411c32388150ff2 0xe8454d80e909c2 0x26b4258855d006a) (w 0x144c44087ff0426 0xdc42708035208e 0x3cbc560419d8aba 0x370c11788c51102))) (q (q (w 0x19943158d7d021a 0x13844d686eb134a 0x25e4323855d06e2 0xccc01e8175033a) (w 0x2fe3f28371017e 0xdb44bc84f7115d 0x162c8338525114a 0x2fc3238dbf09c2)) (q (w 0x157401e419d807a 0x13dc72f88a489ef 0x397a27bc0bf0c8e 0x2b2a289c0bf0c8e) (w 0x1bcc0ce80350742 0x67401a84f70742 0x19946ef88a68b9b 0xfb401e47f98cc6))))) (q (q (q (q (w 0x261c4308a4509ca 0x1ec41a0822f0ff2 0xedc3f488af081e 0x229401e83a10b9a) (w 0xd427b86470a26 0xb046f347ff833a 0x36ec2f984690cf2 0x8bc3ff88a70bb6)) (q (w 0x1fa420787b10682 0x17341db83bd0772 0x2a6c0828513114a 0xf432382790742) (w 0x22ac015819d006a 0xf605f846f09ee 0x22ba05fc1570fe5 0xefc448419d9746))) (q (q (w 0x223c1d3819c881f 0x229c5ca80350252 0x225c2959037115e 0x1184707446f807a) (w 0x17aa27bcd570bb2 0x8bc10b900317fe 0xe541d3835f111e 0x13541f384f7033a)) (q (w 0x11bc27e85030d86 0x229c5ca80350c5a 0x225c2959037115e 0x2384447419d807a) (w 0x225c0ce85510ae6 0x22bc4538665007a 0x1a54389852b206e 0x2ce47a7419d8a56)))) (q (q (q (w 0x17cc70c825706ae 0x11be31f85db1bca 0x11ba27bc5251675 0x27ac10583930cee) (w 0x19dc27c45138c7e 0x3d8c3e9446f88de 0x11bc10b83d510d6 0x3d3c2898891077e)) (q (w 0x1a3c7c086370012 0x366c72f89eb0cfa 0xe841d38035111e 0x674199802b072a) (w 0x1a5c31f85db114a 0x11be01e88970636 0x1cec27cc22f0ff1 0x31ac44883bf105a))) (q (q (w 0xac10b820b10d6 0x225c31b831b0d2e 0x13e478a45cd807a 0x18fc2ed8af32006) (w 0x225c31b831b0d2e 0x210c3e88aff007a 0x19417d44f98fa6 0x386420084610512)) (q (w 0x3794117825704a6 0x1a5c31f86630ff2 0xf444b86370636 0x1bc427c87d115fe) (w 0x144a144c7cf13fe 0x137434784f117e6 0x366c4488faf0e26 0xa241e783b7077e))))))) (q (q (q (q (q (q (w 0x176c0ce83330056 0xf444b831b0d2e 0xf47cb863f0b9a 0x3d0c37b42898c7e) (w 0x306c17dc9ff165e 0x2284144888f0ad2 0xf444b831b033a 0x1f92144c8a508de)) (q (w 0xa24457863f1cba 0x13dc81b4289914a 0xaa237c8a50056 0x19f40db44f789ee) (w 0x68444841b78e1a 0x26dc1df886b093e 0x1f3c41f83cf121a 0xac38984f7162e))) (q (q (w 0x22bc31686650636 0x20f21e7c03d112e 0x1f2c59844f7877a 0xda4038806b1d72) (w 0x17ec41e825f050e 0x18b433288ab0056 0x2e5423d803d112e 0x13dc3c587b5074e)) (q (w 0x199431689b708f6 0xe941cc883f0322 0x228414488a7079e 0x17ec01588ab033a) (w 0x225c23788af0636 0x3d7a1e7c8a5007a 0x199431683cf13da 0xa24453846f115e)))) (q (q (q (w 0x674450803d112e 0x1ca478f419d914a 0x1a3470e42898a62 0x162475d890c879f) (w 0x23645ca88f088df 0x23c223dc5a111d2 0x6de47488d9036e 0x332c7798b951459)) (q (w 0xe840db820f0512 0xefc73a803508f6 0x13741678a9f079e 0xedc01585310e26) (w 0x26c45ca8034836f 0xb3c54f8e751372 0x14a43b4447b926a 0x6dc015847b09bb))) (q (q (w 0x16a23dc03d033a 0xf40ce81b70a52 0x47407181fe89ef 0x58483d8e2902a6) (w 0x2432a8a0a81c7 0x54e0aa84990406 0x1bf437c8a8101c6 0x2e7c7d78d9b008a)) (q (w 0x227c4d885db0c7e 0x239c49a833d0742 0x2532022c7111372 0x220a071c813066e) (w 0x239c768820d08de 0x1b0419a907882c3 0x216412e89df0d7a 0x62414380e302aa))))) (q (q (q (q (w 0x46c3c98dcf0306 0x11bc48688c71092 0x24d44dc831b00ee 0x3724071446f9362) (w 0x58423788831a36 0x3845cf86191362 0x13dc022803506de 0x239c23d87111372)) (q (w 0xac1db81b7077e 0x1160ce8333007a 0x373c08d853f118d 0x346c48b80e3132a) (w 0xd418d90091106 0x26e45cf89b1172a 0x2c5a071c935059e 0x220c10988c7074e))) (q (q (w 0x38c1ea90090f9e 0xc6c5cf89b10cca 0x38e49a82cf1372 0xb3c4dc8b951361) (w 0x38c1b78035126a 0x198c31b869e82c3 0x210c1a0822f0be6 0xe843e787d314d6)) (q (w 0x18fc6cd867d2036 0xdbc01a81610bb6 0xb3c4dc831b01c6 0x1140ce84dd126a) (w 0x3eea071c02b007a 0x5863618d35023e 0x6de10c8c5f0799 0xf364cb8e251191)))) (q (q (q (w 0xd56346848906a9 0x2b3c6658227133d 0x3c7c14482d11b42 0x14c436889ad0b36) (w 0x1f3c0db89c30e26 0x212c3d68a6b1702 0xb3c1d089c3046e 0x38c298802b008a)) (q (w 0x14c43898a9f033a 0x24fa0dbc19d01c6 0x38c29881b7059e 0x34d20dbc03d033a) (w 0x40dc7ab40bf817e 0x14c40db803506de 0x40a20dbc19d01c6 0xd454f89370cca))) (q (q (w 0xa2629887131cea 0x40342e982150799 0x154436889a50b36 0x1f3c53589ff0de6) (w 0xe841448b75113e 0x1c4c54f8e75006a 0x114199802b036e 0x6740718531007a)) (q (w 0x4444a583de808b 0x134c57b86ad1c0a 0x35c1d4839a81c7 0x13248248188833b) (w 0xcc40048037016e 0xe3c3e28c7318aa 0x23dc48b8e1708ce 0xf407184d30246)))))) (q (q (q (q (q (w 0x2e7c19980450b66 0x54469a41b79b7e 0x280c47140bf817e 0x159480888628513) (w 0xcc645184d30aa2 0xe6e20a85ab1c5d 0x38321d4c4d51d3d 0x137c1efc68f1eaa)) (q (w 0x9641b78df115ce 0x18fc2ed8333007a 0x96622080451bde 0x3672237c7371b75) (w 0x169c6a2447b9f02 0x17cc535876289bb 0x1a841eb86630f9e 0x26b227bcf9d0962))) (q (q (w 0x24cc1df85071cde 0x19f42ed802b007a 0x1140ba89a51bde 0x17cc12c840089f3) (w 0x37c443d86a71bca 0x3e04004801115ce 0x1146f7803d06de 0x231212cc5db0c7e)) (q (w 0x12c4347812d20fe 0x239412c89ad0636 0x1f94199836f09f2 0x26946f7803d1266) (w 0x72a12cc04502ea 0x1144d28def0cfa 0xc6c12c80350742 0xf40ba8933135a)))) (q (q (q (w 0x5d44d285db1cde 0x1f4c4218dec8397 0xc6c316866507aa 0xefc01e89330396) (w 0x25e212cc0450056 0x8dc54244f986de 0x26b427c80350a27 0x72c3f283bf04b2)) (q (w 0x966015803d1266 0x1cc435a848b1aa5 0x1c446a284dd0d06 0x72c0228f8d0616) (w 0x964472803d1266 0x1fa227cc3a10c86 0x14fe3218045076e 0x11401e8f811bb5))) (q (q (w 0x2ac54183088b13 0x37a45f98687064e 0x30fc42c8e430f52 0x46c0bf85890d82) (w 0x22046b5820d118a 0x38474c855d07d6 0x14fc27c803506de 0x1f9402283330c86)) (q (w 0xf449981cb0bbe 0x1702184c25911ca 0x362c4bd8189074e 0x26dc48b8123107e) (w 0x280c25889931d32 0x18b4332803506de 0x239418489ad172a 0x11401e893304b2))))) (q (q (q (q (w 0xac36881cb0fca 0x346c6e780468397 0x14a41b78d3d0236 0x14a4199849884b3) (w 0x1fe437743098396 0x51c41f89ff0c7e 0x225c18d8def0cfa 0x114450855d007a)) (q (w 0x106c0ad8bb8864f 0x95c141804704ba 0x16dc2c18327045e 0x12c431f88a10aba) (w 0x28e442487930c6e 0x37bc33e8147108e 0x225c0e580450636 0x6f424c4047807a))) (q (q (w 0xccc36980471d2a 0x20fa023c1cb0a0a 0x22844db833119ce 0x21b431f8416828f) (w 0x270c468838901d2 0x1fb420a8a9b1516 0x267c28d855d059a 0x385c50a85ad0932)) (q (w 0xccc2d980350742 0x5542d28529008a 0xb3601e893f0396 0x2e7c50a85ad02c1) (w 0x14a4199803d06de 0x265a0b0c1cb02aa 0xedc5ad83d31f72 0x81c3878f9d12b2)))) (q (q (q (w 0x1b8c5c38603041a 0xd41d08045007a 0x146c50a86bb1c2e 0x72c0aa85290b5a) (w 0x199453583cc87a7 0x12c41eb84870f9e 0xe8410682071f3a 0x6bc65188b8879b)) (q (w 0x151453587730f9e 0x2040c080e90686 0x7fc50589590316 0x1bfc1e6820302a6) (w 0xccc36c8d9d0cfa 0xe840aa8045007a 0x1afc2d68e170012 0x54e0e58529142a))) (q (q (w 0xf4c0a9881f0db9 0x285435d8009006a 0x55429485ad0a36 0x210c27b41538396) (w 0xd040c087ad041a 0x36ec11780390062 0x18fc6f783890cfa 0x1afc28d841502a6)) (q (w 0x11401e8a150b5a 0x72c0aa85a50a52 0xb3418480350742 0x210c0a5403182c2) (w 0x23a401cc7d31bde 0x1141d08b951946 0x52e01e88d90636 0xa240a9c1b7189d)))))))) (q (q (q (q (q (w 0xd41b78b9f11d2 0x14a401888f10296 0x51a018c1cb008a 0x12c428286651406) (w 0xe9c44e41478c6e 0x32a445f888f1092 0x229c6f780470cfa 0x11425881cb028e)) (q (w 0x225c45788910c6e 0x229a023c03d0062 0xe845ca8ca30072 0x22bc18d8047006a) (w 0x11401e8031112e 0x18fc39f83268063 0xdcc18d8f8d114e 0xe840e5803d112e))) (q (q (w 0x241834039806a 0x3a8c27b80bf1896 0x2a7c33e86fd0146 0x18fc6f78b9f1f5e) (w 0x74419985b30bb6 0xe841e887d31086 0x2a1411780390a52 0xefc022803d006a)) (q (w 0x11e0e5802b0062 0x15442ae80e3132d 0x14a402386f3157a 0x8bc3e789ff0072) (w 0xd41d08a8507a2 0xac1df81cb0666 0x265a01cc0450062 0xdbc0718047973e)))) (q (q (q (w 0x157419888a08147 0x12c42ac83d48297 0x24c433281618636 0x36fc07180a30c32) (w 0x15442ae8e990296 0x72c282803d0666 0x28e022802b077e 0x38e0e5836f02a5)) (q (w 0x54e6f7867d0a0d 0x141401e8897017a 0x11401583bf0396 0x2e7c5198936817b) (w 0xf405e852906de 0x11401583bf0396 0x280c02240a38146 0x51c44b40bd8146))) (q (q (w 0x18640b08930828f 0x14a46df80e3017a 0xac1df8665028e 0x72c01c80450062) (w 0x38c02340bd807a 0x2f40518e9906de 0x72c28280310072 0x225c0a988a68073)) (q (w 0xefc01e80bd0072 0xe602280310056 0x27fc331855d0ded 0x6f43e785f3133e) (w 0x2a1405f83d1045e 0x36fc01a86fd0742 0x176c31f8def153e 0xc401583bf0666))))) (q (q (q (q (w 0xe44578529008a 0x32d480540478396 0x205c67583d51b02 0x39465587cf0fce) (w 0x38c30c899f07da 0x270c28980351b7e 0x273c49f8529008e 0xc41df8039115e)) (q (w 0x114015803d01ae 0x309c6a240318396 0x36fc0a58039902e 0x72c28280310c86) (w 0x36fc0a58ced008a 0x72c28280310c86 0x72c28287f7008a 0x7bc4bc40458062))) (q (q (w 0xc40e5803d059e 0x14a4453403d808a 0xc401e8f59059e 0x237c40f40318396) (w 0x1f1201ecd970b46 0x11e2698045871e 0x24c2051c2731611 0x96401a40bd87da)) (q (w 0xf1c10040e38426 0x2fcc3e041478156 0x44c0ca81470726 0x71404a83928297) (w 0x50c69b4153828e 0x62e007900482c3 0x24ca0dbc66511c1 0x314c05241cb82ea)))) (q (q (q (w 0x2b4c30885050d4e 0xf8404e864303ca 0x204c3ed83e50fe6 0x376a04ed0670062) (w 0x12442498769103e 0x1afc2698db3183a 0x331c0958a410d76 0x276756802b013a)) (q (w 0x1c2430b82fd17a1 0x38c462041e58d1a 0x1b640f2800e83df 0x140c6d9830107f2) (w 0x290435d86bf09aa 0x2748338cc70256 0x1fcc321830083cb 0x419c04e81e507ca))) (q (q (w 0x50c36b409d9d5a 0x268c4dc88c703cb 0x12bc49f4201926a 0x9ce7188259926e) (w 0xa267178e610e01 0x1b1414482730401 0xac65d834f0252 0x27400490670062)) (w 0xa26370863f0c86 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15089819494550180372486),(2,1966243),(3,207993875794555023565875363844),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,153933305790469),(17,1589821251701121029),(20,12101532525199028715525),(21,16711999542),(24,16711999512),(26,1474612),(28,15348812598140216287324),(29,8560320698774942154901),(30,75567051253922154973683897),(34,571997214891525551740847104148),(35,69823878770938177702305940),(44,113260906135695),(45,1121523315842400352),(47,67102725648525156399825031),(49,8523364128893101547655),(51,1842030525804920878),(57,279245718563242001),(70,69122147955574654871499571528632442905),(71,7969952822025702842501),(77,981897979001675909),(78,616563963295334377436055249030),(79,527424421231330254857652379796),(81,571996609764402332490251124871),(82,8412530502476195242009),(87,6862963503626974257287),(90,4503229787093308596941964618891398),(92,8892375605649576943782),(94,954855486757838888),(95,594281042514392541241344729220),(105,7895661374394757095449),(107,67),(110,1117020816129425449),(111,136905372770520),(112,1121523865061073049),(113,75263565078111625101058100),(114,55531847458893),(115,7748474768760792842387),(120,1207024624592855044),(128,13429734148748914237484),(129,382840056744116253),(131,15717068780756244143063044),(132,14942245541958624911366),(134,62129185759261),(138,1080981019094589574),(150,53331683049501),(158,508962286787076121),(160,238054401056788),(163,8191142586633432547473),(165,549700087313512147269352317073),(167,338957795604671647782956614791838336557136),(169,36889890424220163607796662250887086225),(176,963857185367072791),(179,262471398990104467996261335084),(184,1121528813870424278),(186,16711999575),(188,8338856175002692501651),(191,6789117975588439728263),(197,8043730788922128744582),(198,508962286787174429),(200,1657386792662114345),(201,130857119236286),(206,262461726476630302804435681284),(208,9445746394416664535185),(209,116010960257179),(212,62871780468309880617443461),(213,193528878342224),(218,130856783405211),(219,508962289404420125),(220,69521425955105635693084806),(222,75264487748623469211459717),(224,382843353668198408),(228,65894427121817113412665477),(229,1121523315170934824),(233,67707667772822829113090073),(235,454916894987354197),(236,508962289740120093),(238,10551758312384208519190),(240,4169419077553345921084),(241,1013428127954141332),(242,4169356004065261363225),(243,18858344493),(244,67405731857672160349945996),(245,62870636590030026458628232),(247,68916667739741308687147033),(248,557121078272726585324201902213),(252,3837386691425694507076),(253,14363033684),(256,594278926598844105238799376409),(272,1085491219684073617),(273,31435797822528365793714184),(274,1884247),(275,9445746396066402181280),(276,4685803661178187157829537433280644),(277,1013428127954018461),(278,621521164172125038321786880215),(281,10920940921525658525704),(282,123615100264526885496700934),(284,55617266225364026950656148),(286,1387164214124249093),(287,10773132750418941878276),(288,10773348923201055662084),(289,14315123789751604518916),(300,8855464068465071759400),(301,1026915284316102788),(304,101716101103669),(308,262474118076930293647676858374),(309,10847144912193109417990),(313,594280134307178611003210784793),(314,1265555480454397960),(315,126455515504774),(317,75264155698159163523014681),(318,175925551824927),(319,29058646076),(324,2854834345367824190296905514629895311601483957),(327,122602056810556),(328,9187464956335514656927),(338,136904298913976),(340,436899743067701265),(341,32038858770779428822024222),(343,208914457829467),(345,70126220951326327857029282),(346,1013428126947205273),(348,468399103009914888),(349,968389381894430870),(350,4169401060401426366472),(351,102266259734690),(353,1441321209106374676),(354,63140479985285328391709244904983019524),(357,229254348841005),(359,136905372786904),(360,131956697014313),(362,1896074823731028036),(365,132506655170726),(373,1261038134985170951),(375,63140479958056390773754891123416219692),(376,53174799168554637821224831493932834841),(377,999917329072046230),(378,3209981193195327004680),(379,75868876875959185482023074),(381,126039704213831212998500412),(385,136904298922168),(387,131402243891334),(394,21475205137),(398,61151141169391593414703951045070233617),(409,1335320),(413,8855392002071988019253),(415,130870057134768111030018056),(418,1080995317242536140),(419,454910295165706269),(420,8080529676185585819798),(426,9445773419313031143590),(444,136351858229289),(445,2292169806060729590862042806558728),(447,3726679202636423831569),(449,70126147164364327542497429),(451,138001394270364),(452,1031444175261311109),(455,1040450275608510671),(456,77379554490088964775714969),(457,6678505075586893078685),(461,9187518998433075159199),(465,175924880678941),(468,986407079945412756),(473,53171269989667405922270524239386083369),(481,8523368657784919023751),(482,105014904504479),(485,1004420928631373854),(487,1153048513301045438),(492,10330559516385485201430),(493,990910129817165977),(495,636373422033821126421806153890),(496,896305396087570564),(497,35893435875760034625076810092987433105),(498,124804368744580),(500,186923486978125),(504,1080919439530434601),(505,3726481016212118773782),(506,11953940565911115702276),(511,125358554316997),(512,116561924366468),(513,125358017388676),(515,517287690242274546539445939023360029024297),(516,77380144830940816776470673),(519,711652308236558360),(520,55531511586857),(521,446467747433235198921705424348381125451782),(526,15034138720),(527,126457663250566),(530,61149538698094955804161949145833709577),(531,194067963387921),(534,15532626928409852280840),(539,8523364151436311257238),(540,13577312602189506150448),(541,15053020595190753755202),(543,80273342496881),(545,154485410668564),(546,932334193106534532),(548,69823768085953089964859545),(549,136904298897592),(550,77379554481080115515359377),(551,279806488991798457999376703513),(553,812186592599971418775486529540),(555,940931147317064457321787703356),(557,4543806984795933870967810870640780),(559,594283158503579310011073593512),(561,9445746397715736666272),(567,75264192600718290529656996),(568,15906668685),(570,1153048512697131215),(573,75264192600716640456605830),(574,67798335378010706176731892876610912300),(575,1477237858758156356),(578,18445188565120529758305334745335291919),(579,4169459615996366520368),(586,15436669071),(587,1076479072627450006),(588,8523368657781697798276),(589,1787965337627672585),(598,67128305961883377050006094015579234326),(603,8302025743299115630788),(604,34155991633155619083722769),(615,131956429430928),(616,75263934296754514459623569),(622,9187564043225844146273),(623,981902380739747986),(625,1878047778488623125),(628,534855084482230039971581206553),(629,3394583752918306299933),(632,594281345004146899579469152460),(633,67705159069678600098185257),(634,34156139355743492426244121),(640,64383048409795003325096029),(643,508967237542461481),(644,1044962120431952041),(645,2531609),(649,55529498386473),(668,1085495068847775951),(670,1878052727767605274),(673,37222805972219478282930359483545829516),(674,235299515310100),(675,1085494519158907076),(676,77380144857964063606808745),(677,7896161282199799537689),(678,544997678996701201),(679,508962289740382261),(681,123709488275606),(685,193520556744781),(689,193520556679197),(700,85772108210230),(701,123160135106716),(704,544992736026787920),(706,8412152194057900466201),(709,9187519006129589231785),(711,933473892937211103989964414984),(712,12913148744694349021214),(715,9224385467181551575197),(728,1008928926440464542),(730,619039843300095640392799936662),(738,5756068760269926178840),(739,72845344589573134576918664),(741,1013431426018943109),(750,15436906723),(755,32644797613767974040444964),(757,13134590744420476813348),(758,8597155632980245651604),(759,574474002033400409435856502919),(760,1153058409979633854),(766,2292174759029517426616637675741204),(767,193520556818461),(768,508966137225355293),(770,871594416375427377095166386201),(771,619042261483807790925434208406),(773,486445941139210300),(783,569517707998579912017085382804),(809,120411020517526),(810,65287897924442826694860933),(812,1657456611449176161),(813,89464348029142593092001817),(814,8855139800492855173141),(815,1261038133911388179),(816,1697914239492603912),(820,34156176199688194714189870),(821,1711423389912637500),(822,1042420777233988345677494951961),(823,13429734148748914294828),(828,131957301805228),(829,130307430523052),(832,1648378493358686254),(837,959370086870974611),(840,1040455772629491847),(842,1121523316178034904),(844,77380144848943670346965168),(845,71939609662750368669941926),(852,29319919527915764756906015),(853,4685801187111571107971928797364372),(854,1121517267924459716),(856,72846562344937014544728245),(875,508929299827597334),(879,137452846440607),(885,616566683636723457579308982441),(886,3006815),(890,72544109497576523545518213),(898,41377089721584385089118118468019200164),(909,1751936540138848260),(910,46733270949908),(911,1769950938648330244),(912,238049972101145),(913,62870636653085369849487502),(914,119996218156275477900419097),(915,1823994134176776196),(917,1842008532686258180),(918,9924825742699498405954),(919,180871340670984),(920,9445818464106941358256),(921,14352044305545041469484),(922,59379802611780),(924,126453636186244),(926,8449599696438547349637),(927,1121523864994226360),(928,2069018730951779147328130038013958),(930,6510329885),(931,247718872306884616),(932,66498484090639526938181777),(933,554663032026972182467176505477),(934,3547409),(935,4169401036213244305413),(936,16108069005),(937,229254953082900),(938,1589800907581939737),(939,3350805),(941,212945636025492529259076435972),(942,10920940888539839766533),(947,3514649),(948,123159664394295),(949,1121523315909525673),(950,7708187255892936320714767078015036),(951,279256163923705876),(952,27808430103906763598364684),(953,3514653),(954,3547421),(955,3383583),(956,3514655),(957,1261038133911388167),(959,3252517),(960,102769504914180969685262345),(961,8892375605650248040624),(962,32040297639329678275895302),(964,279793189258058012312113192982),(966,4169234399177667166216),(967,3481897),(969,3547433),(970,1035947775090065607),(971,77379554463065167384281233),(972,3449113),(973,14352044320389790793794),(974,1819512527466643500),(975,1842030525603495980),(976,1085469776657268881),(978,18610530701354691351287750754771795977),(979,684600475378958389),(981,4169180355983011160084),(984,3547445),(985,3579082728199984422941),(989,3547447),(990,14942340130748496445506),(991,3252549),(993,5192893617573409765069364577681553),(994,68916741670855888661094548),(995,1040457422299537541),(996,62128917037085),(1003,3547457),(1004,126458199195703),(1007,9187564036628573511814),(1008,1026900988382969956),(1012,9187564043776405520481),(1013,3481929),(1014,5704687645),(1016,954843394345042004),(1017,131951194325124),(1018,10920927384338228887577),(1021,711652314142883973),(1022,2765606862913872827928522195845456361975685273),(1024,175925887311889),(1027,1153053461439037659),(1029,130856783405215),(1030,1013430327178879111),(1032,72241841135666774467297415),(1033,1008886589873487968),(1034,62129185718357),(1036,1589824000480419869),(1038,15033172055),(1039,75567051253923803100029062),(1041,31433842382079911780335624),(1042,9187564042126802657476),(1049,32040113270980227744653337),(1051,13540387581146570522690),(1052,136355549347945),(1057,3481969),(1058,1387164214124421140),(1063,3449209),(1069,1878056573977665577),(1070,122113314174698170788184105),(1071,1117012568181407864),(1076,454910294360268820),(1080,454910293286502420),(1081,4169401060402500149270),(1083,9445818456959310487712),(1085,1085494519158710445),(1086,59377654865956),(1092,12101960385859286278169),(1097,1121518367436087446),(1098,7859159753297432559769),(1100,140752388317374),(1110,68010010412628728526020741),(1114,4169432588352093732872),(1115,9187491979584290939037),(1119,13577312605488242360361),(1120,77380144857964065217847501),(1127,186923755462741),(1130,815235655193903188),(1133,136354744418404),(1136,508966137695117341),(1143,277331515939669825596911108140),(1146,1085491220020134095),(1148,1121514519011123350),(1149,125358687682615),(1150,1026939476591943827),(1153,123710025072775),(1155,1130504672009945140),(1156,1121523864859746457),(1158,202317723639825),(1160,229254953082957),(1162,1153058408234393753),(1166,31433842382078812268707848),(1167,279245718563225617),(1168,1035946675980648595),(1169,59244043621148172366184581),(1170,12101519022650443505689),(1171,616563056527164675221070561412),(1174,23623114829),(1175,66527433310268),(1182,262463237744567271133242507268),(1186,1117015317564457080),(1187,7584055341),(1188,8302007727800557142149),(1189,8523368657784918974599),(1191,554662427527168887005170024596),(1192,15436791929),(1193,117658214146076),(1194,14906410421716219543593),(1195,126458199482470),(1196,116558702321757),(1197,136905372795064),(1198,125352446599222),(1205,12987985065750416695304),(1209,123159664599136),(1211,508962287793610760),(1212,136905372786872),(1213,229255758520380),(1215,202867479453756),(1216,7969880750134456926341),(1217,120410818732189),(1219,208914457788469),(1220,9150296695275450998807),(1221,20670750773),(1222,32988905996324),(1224,1116972980930379896),(1230,12101532530699741241369),(1237,2150098843603716459575852614696964),(1243,13577312604388730732585),(1248,208914457813083),(1260,175925887426591),(1261,208914457518133),(1262,2892057),(1263,828761848849604741),(1264,7933032301282316247190),(1268,968389374981496855),(1269,136904768757944),(1270,3416421),(1271,4462655056205404788154478449705044),(1274,1387155418501259289),(1275,972895731106570438),(1277,3383607),(1278,2287643984011888607240),(1279,3416445),(1280,194071050813500),(1281,62129185759317),(1284,175929444253741),(1286,140753462083795),(1287,544759509646406076895413289100),(1288,9150274186628532469809),(1289,176478126571600),(1290,972895731106177177),(1291,10920940892388331929625),(1292,66528037576798),(1293,1085494519158989007),(1294,5192913425218759468370258703138990),(1295,169328347684889),(1296,1013430326977274009),(1297,175926021529617),(1298,3121473),(1299,262472003637517751443241058334),(1301,833250051756556328),(1302,1026940575633997924),(1303,193520556818517),(1304,10920981424784978264089),(1306,3416405),(1308,3514721),(1309,2892097),(1310,176478126587984),(1311,2629941),(1312,990910679572848773),(1313,454892702174224404),(1314,3449173),(1315,1013428127752511641),(1316,131955757547575),(1317,279253416688271382),(1318,2287643984011888607252),(1320,55616454474037645878132872),(1321,689132662241542196),(1322,262470492037476332793191841836),(1323,8892330547111032938668),(1324,67102393472023290916814995),(1325,508962288934559769),(1326,990910679707459732),(1327,228704928890960),(1329,23958749244),(1331,1603336998385786921),(1332,833250047327371304),(1333,3416373),(1334,4169428084752130498582),(1337,7637744768020833730696),(1338,454916894853079057),(1339,229253879201812),(1340,986407080079646870),(1341,1072152791923878980098740920328),(1342,3514709),(1343,1153058409375244457),(1345,7047444454062500708488),(1346,4161183780),(1347,136904768757976),(1348,702645110458204181),(1349,436899745416683537),(1350,270242368672964630),(1351,9150666055327424430270),(1352,1878056575655387177),(1353,7822108621017824526366),(1355,229254953132117),(1356,59377654865940),(1357,50581561843732),(1358,53329870954521),(1359,1153058409308528856),(1361,508962288934756377),(1362,2629913),(1363,1531274456545263621),(1365,10920940892388331929607),(1366,270246217769017364),(1367,229253878882324),(1368,15348200033265623105584),(1370,9224444012877531635902),(1371,229254953181269),(1373,68010194893611054185111712),(1374,208914793406524),(1375,1153058408905760952),(1376,55617266207344130883035289),(1377,1121498015665127448),(1378,972895731307806868),(1379,72845455265533977341075592),(1380,3449161),(1382,1044962122311327951),(1384,2150128559605231334346751075393563),(1385,127558852722851),(1386,8781690634858912858247),(1387,1153058408905744568),(1388,1783634381123584046),(1389,454910295635566617),(1390,66498890031626622660476981),(1391,72846304058987637320040653),(1392,21475229725),(1395,1121523864859771033),(1396,13577312602189103489072),(1397,89464348029142593159110694),(1399,31435023095307165382156296),(1401,83572547723273),(1403,1121517267924459668),(1404,8855482116403384385732),(1405,3579082725447514112020),(1406,12101573076292473503812),(1407,3449129),(1409,3837283092686849622024),(1410,25503309884),(1411,1121523316177813670),(1412,69823804902881143901438114),(1413,27985150012),(1414,1130504673687797908),(1415,23690182716),(1416,53332488618044),(1418,208912914194509),(1420,55531511914549),(1423,3837377681477190942728),(1424,8523409190731657134287),(1425,436900847075967036),(1426,208913719533645),(1427,1013430327178879174),(1428,13134545706772720951337),(1429,66498779337617298539855896),(1430,486442092244631612),(1431,229254349103172),(1432,186923755413524),(1433,508967237811044412),(1434,186923486978115),(1435,50583239688252),(1438,846777897162416149),(1440,169330495365145),(1442,187472437223449),(1443,53332018634777),(1444,20669964308),(1446,8892344075504718160017),(1447,50583239565337),(1448,131956697047094),(1449,7248265276),(1450,6174523452),(1451,53332622934076),(1452,34088887427108),(1453,34088887427092),(1454,62128917282869),(1455,193521630584924),(1456,279249566853939220),(1457,5192853998655932791576339200704668),(1459,9445818464106941382829),(1460,117661971939383),(1461,1657456611449176112),(1462,3984965149812545060872),(1463,1153058409375523029),(1465,59379332587549),(1466,1441214007326711849),(1467,77380144799408473029337248),(1469,77380144857964065150599372),(1470,77379554476576516559077533),(1471,1062977070778040357),(1472,3481957),(1473,138000387637410),(1474,4169401048307872350216),(1475,7969822190145161576581),(1476,25502294061),(1477,154488632213564),(1478,3514697),(1479,508960090515537961),(1480,3547417),(1481,186926976696405),(1482,62129185398825),(1483,153941761531912),(1484,186923755470933),(1487,1121523316177961144),(1488,1589827848435712068),(1490,1787965337157812228),(1491,6174449684),(1492,21475344437),(1494,1026938370368839766),(1497,153934379556884),(1498,12101519014403300991001),(1499,1013431976379195542),(1501,25503309916),(1502,15385629518496565330012),(1503,8191196629828961018006),(1504,1017933926738911410),(1508,125350030385206),(1509,123160135065756),(1510,1531305793096949828),(1512,95668787273862),(1513,571997517233665424539738456211),(1514,12101573072442370629640),(1515,1121514519011033236),(1518,3837359667078345818120),(1519,1783483730447679532),(1520,154487558414356),(1522,1044961022798503973),(1523,436900847076155412),(1524,508960090381525012),(1525,14610298737421724516418),(1527,70126220951342823417462991),(1529,851279847053607069),(1531,34156139369260889183748144),(1534,8486502193434690511054),(1536,10920936392636995239961),(1537,828761849185280148),(1538,126459138834519),(1539,2695449),(1540,8117414155484079988869),(1542,18858098736),(1543,92368640614409),(1544,999917329072046233),(1545,564567156693371961605902041245),(1546,186930197864468),(1547,2793753),(1548,1040457422433755271),(1552,21542699068),(1553,153934245339143),(1554,3394583745769534332948),(1559,16107044951),(1562,8560320698775009263749),(1565,229252201357332),(1566,1121527164602982598),(1567,1022418282630906004),(1568,117659018911784),(1570,25502253109),(1571,1261037034399662085),(1572,10920927384338228887560),(1574,66497561681378247422673036),(1575,968391031027835033),(1577,129757943210147),(1578,12685009052),(1579,1711427237733433373),(1580,8449437547608159789189),(1581,1013428677844287638),(1583,131951059410985),(1584,176479200387132),(1585,933473892937211103989964546073),(1586,1261037035473543173),(1587,72846082459336082153635976),(1588,66497856797758229383905413),(1590,6051198665896525602885),(1591,1085494519158980814),(1592,8560329705973257404567),(1593,7969952822022145908869),(1594,70126147164342885991891080),(1595,66527433310256),(1596,10469482550),(1597,9445818455308029493410),(1598,1130533264211607716),(1599,9445732860525622345887),(1600,2150175607069896720337864199553028),(1601,4624934140076169162931527503552660),(1602,1445708812404367385),(1603,12544240884268098887705),(1606,3394583752915957235732),(1607,3394583752915957219336),(1610,995412629462950021),(1611,186923486978068),(1612,1153058408234655928),(1613,14647012062339038109700),(1615,1585320401323122719),(1616,1072087508416986776079123554312),(1617,175929444237353),(1618,132506655170695),(1619,1130524467044843668),(1620,968373436358566035),(1621,229254684647492),(1622,959366236432547868),(1624,1117018059497611305),(1625,1531277205727518788),(1626,1585320401255964703),(1629,8412688192243149996164),(1630,67103315944335515105501319),(1631,62129185300509),(1632,8449622214436684669076),(1633,8117540287063797440669),(1634,16644882519),(1635,8117540287063797440645),(1636,15680241424942858838024),(1638,12101532543344930578500),(1639,66527433293872),(1640,9482671416008819392678),(1641,10330568524684251570196),(1642,594280740282951134638903648413),(1643,1585329197751697485),(1644,77380144799408472895103136),(1645,995397782834733202),(1646,153934379556886),(1647,981901280825409620),(1648,193520556744784),(1649,567044548113810799563835556045),(1650,74961555258889419034435704),(1651,229255758520412),(1652,9150553421901131186296),(1653,21475319839),(1654,229254953140309),(1655,7859209291242790887558),(1656,999917878962176135),(1658,3837202016899514548232),(1659,120410953269398),(1660,1396146124343336982),(1661,72844459150362295791755409),(1662,25502244956),(1663,131956831289399),(1664,9224489056570990903486),(1665,1261054627659587589),(1666,25502122043),(1668,8301958157964865118341),(1669,131949516365878),(1670,544992731194359816),(1671,990910129817288852),(1672,126458064961591),(1673,21476384830),(1674,6004316231099598000573751083728900),(1675,25502244917),(1676,207993875794555024665588318212),(1677,65288783476248604302254213),(1678,108312969494662),(1679,107598235323384022354599972),(1681,10920940892388331913241),(1685,25502253115),(1686,1085495069048881318),(1688,8117535783463230546077),(1690,69823657410009289765077124),(1694,65289927187903518518485139),(1695,67707889651730002742575252),(1696,1121528813937418453),(1697,72845418376549429549342860),(1698,1121528813870366817),(1699,10921017453581997211673),(1700,10920940892388331790341),(1702,15571148963),(1703,1819512527466668073),(1704,14362288214),(1705,981902380337037398),(1706,3394583752918440419345),(1708,67103352950441140932509842),(1709,193520556802065),(1710,1013430327178879126),(1711,12818677820),(1712,154487558414404),(1713,68916815471344631917691028),(1714,1026940575633998021),(1715,9445818455306821451935),(1716,46732935421981),(1717,6510067741),(1718,3800308532600855928854),(1720,75264524615086170844102863),(1721,31435871618512959398289416),(1722,16108011632),(1723,15436906596),(1724,9445858997602965242062),(1725,67103352950414751847989380),(1728,12987985065750416711748),(1729,175925014814737),(1730,1153058409375604949),(1732,6653437518339196800118881595719705),(1733,65289853400927223210385541),(1734,10551960978765486694414),(1736,7674638256168252850309),(1737,8892393620598915989680),(1738,1585320400517718047),(1739,120411020517574),(1740,1396146123605008409),(1741,136905171460325),(1742,1121527164670107874),(1743,131407076188294),(1744,1153040266292764879),(1745,4564077015301645584507787325751447),(1746,13577312604388730724423),(1747,193520556818449),(1748,55531511914556),(1750,12101609103439419719688),(1751,126451958226998),(1752,136904298659993),(1753,950360688592978068),(1755,3984965149814021455932),(1756,4169432590551116972085),(1757,1121523316177797284),(1758,65288783381669163501232261),(1759,1121523864993964185),(1760,1121523315909484751),(1761,4169450606599229636625),(1762,69521204589670402033369222),(1763,131956697145449),(1765,34156213156237184021954608),(1766,1049447026616762533),(1767,7969822190145161560199),(1769,68915560935102388437680260),(1770,62870636653085369849487496),(1771,8892375604550803300525),(1772,1117009266290393141),(1773,9187550532977523703905),(1776,136905372770488),(1777,55616491367525793297211525),(1781,972895731307823254),(1783,1121527164602982497),(1784,1153058409308528824),(1785,80273342496889),(1786,1531279404817883156),(1788,208928684867629),(1789,1531276106215890964),(1790,968373436022988947),(1791,1126026915805282482),(1793,871541827770219226154515415084),(1794,990910679573217413),(1796,9445732861074572828822),(1797,25233924209),(1798,1157556511042060466),(1800,8449455562006065258644),(1801,1153058959735447774),(1802,981889732597473426),(1803,118211795476633),(1804,14228693133),(1805,544974042382540825),(1807,1153054010859184318),(1808,8191327264457945718919),(1810,169330495365149),(1811,3837359667077540093960),(1814,8449626711987857039533),(1815,1121518367436087494),(1816,8412530502474114867225),(1817,12685050031),(1818,8707894651364148945029),(1819,69219231389185426411004063),(1820,126457864577158),(1821,1657386792662138897),(1822,972895731106570390),(1823,1080943082923106385),(1824,131951059804241),(1826,508963939276259413),(1827,972894631594926228),(1828,28991782972),(1829,153933305790481),(1830,1753209),(1831,8191327264457945768071),(1832,13577312602189506150441),(1833,1121518367436087431),(1834,8191075032088661450767),(1836,8191322758109539254407),(1837,8523395679382683246727),(1838,1121528813937500375),(1839,136904768757975),(1840,972895731106242695),(1841,1153054010657857726),(1842,1130525566757953671),(1843,9445746396616225120464),(1844,990910679572783251),(1845,6789217066326523355284),(1846,12986944727638283509791),(1847,136905372786914),(1848,1013430877135978650),(1849,1121520016770375833),(1850,1153058408301502617),(1851,68010268680583500598075549),(1852,1126026915335233695),(1853,131957301805245),(1855,16644751480),(1856,2031830),(1857,1013428127752831126),(1858,77380144799411770892746909),(1859,13577312602188096593959),(1860,25502122029),(1861,999917878961578119),(1863,1022438075987951764),(1865,7139670653093488380752794984235052),(1866,977398225181523992),(1868,1121515609998917656),(1869,9150292209824074612856),(1872,382840057213919257),(1873,72544109497576526230200526),(1874,89464532510089730620424200),(1875,1319590975911280644),(1876,762601289780520574314646487046),(1877,13577312605488242499632),(1878,990910679572979859),(1879,132506655170758),(1881,71939646596761015184359593),(1882,67103352950413652806238343),(1883,8560329705974398263431),(1884,15717068780757343856017412),(1886,8117526774614708363397),(1889,10920927384338698674184),(1890,14610298739071461736514),(1892,9187514498681872752846),(1893,169328750534692),(1894,1783483730783207455),(1895,10773132750418941878293),(1897,1878047777884643353),(1898,3579091732647842619414),(1900,3837202016899514548249),(1901,792313664997628419433094840351),(1902,1121528813736173783),(1903,262463237929061735117369688068),(1904,208914457780309),(1905,1819512527802261548),(1906,8191327264457341788313),(1908,68916889258320926755881092),(1909,1035947774888738918),(1911,1085493419445690537),(1912,131956831232041),(1913,981897982156013608),(1914,1085497268072390820),(1916,59243416400319521383055493),(1918,14906410425567597281333),(1919,8264952076524132671509),(1920,140752387432511),(1921,77380107892385333780930710),(1924,53199193144132843315757192),(1925,1153058958460182727),(1926,981897982155915292),(1928,15435751478),(1929,15089819494548301324294),(1934,9150287705672744869909),(1937,1121522215793655977),(1938,594281345004011761899538546821),(1939,7969961830870466764935),(1940,5829873772402676318229),(1941,508962288934526993),(1942,56825896815999337094086789),(1943,70126220762169095992148113),(1944,8892375605650314879142),(1945,9150598491985956544632),(1946,9150598490336890331256),(1948,2031703),(1949,4169419074802419204113),(1950,1013431426018943123),(1951,4169432590551452532804),(1952,131956831289431),(1954,65289853518005416600772660),(1955,13577312604388730724400),(1956,8486186851289075605528),(1958,65287897906426778783719557),(1959,72544109497576525424853124),(1960,5192913422498196758867234268659871),(1963,9187559513783263952992),(1964,136905372786917),(1965,596757225156504618829234905250),(1966,16643981399),(1967,1603340847951945813),(1970,262463237929012188375112933380),(1971,508939744919584785),(1972,126458870366295),(1973,126455716831366),(1976,126454038454296),(1979,66196547657539709675143308),(1980,454910295165706260),(1981,3726679203736405581904),(1983,1121528814003601508),(1984,72241878051680067519840390),(1985,1391626030229389320),(1986,1117024664285020265),(1988,41210530509533317509903960959219826808),(1990,3726521559055132393513),(1991,1261055727171215367),(1994,72241878051680067519840389),(1996,3837359667077540290577),(1997,508963389520248849),(1999,132506655138011),(2000,74959046177398833338679416),(2001,71335183677954199131553924),(2004,153933305774097),(2006,126454038192152),(2007,136904701681871),(2008,176478395007061),(2009,6198808653876867432469),(2010,702608274738290709),(2011,8486204891529061244949),(2014,8486204919017993052181),(2015,136354877866039),(2016,1842034377115516977),(2017,72241840932982248428527773),(2018,124809201172684),(2022,66523205148692),(2023,67103020796430335752716433),(2024,125358352932996),(2026,9187528014426543653016),(2027,1031444175731146949),(2028,68916889267328125742186644),(2029,75263823593770421912248452),(2030,17614238573113873849913672600012554271),(2032,66528037576796),(2033,7674732831760427630725),(2034,62870046294216368882516103),(2035,4868335444997579851766179214655632),(2037,1116971880478351369),(2040,12819210398),(2041,8449599695888791535749),(2043,16711442534),(2044,1607818055877165076),(2045,72846562295392469364818062),(2046,10201538584),(2047,6641530511650326749316),(2048,8486511133003174191143),(2051,1261089810957910024),(2052,508962287391154193),(2054,9187478468785342161058),(2055,175925551816745),(2057,68010268698602297355378833),(2059,66528037273641),(2060,14906410425567597264951),(2061,175926021627952),(2062,70124671222156655263531144),(2064,277330607474187983474303238160),(2066,36059609722020470617676920475280834696),(2067,77380144799411771899355281),(2069,1013431976379195590),(2071,68916667739741308687400985),(2072,53330005188637),(2073,193520556695583),(2074,25233924137),(2075,1121528813870391512),(2076,14647012049144898576388),(2077,216195324048515092),(2079,136355548889175),(2080,1080963426908545158),(2081,89469365773264254690205734),(2082,71335183677961896652873934),(2085,1121523316177870989),(2086,486445941139210293),(2087,175924612145169),(2089,69217939977471082215030897),(2090,56494258839589876377559129294215782406),(2091,9150598491986426708088),(2092,8855419053362740609158),(2093,208913585365052),(2094,15090697706923750776857),(2096,616563358832393025677253410871),(2098,1013428677844287623),(2099,1121523315305259177),(2100,68010194893611054184792209),(2101,9261301474976778084557),(2102,8080529675635695755414),(2103,77379554490087315441574048),(2104,860291445160132764),(2106,1130534913613070498),(2112,3837202013051022352392),(2114,2776769486841604363470162349659390681810182292),(2115,9224412494276874117267),(2117,1002763471934474052088797610015),(2118,123709487784083)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751764 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c0cb82d31611 0x3f940e380c71826 0x25dc44180a70412 0xf9c201846108d6) (w 0x231c47381290a06 0x50c18d86d705ea 0x268c4d889b900f2 0x419c018802b126a)) (q (w 0x190c04e80090026 0xb3614484d30c7e 0x2fcc1d783ad0145 0x7a438540a38026) (w 0x373415881a5013e 0x11ac05181cd06be 0x3ab409485030806 0x135416682730012))) (q (q (w 0xac14486bb0d86 0x190c04e90670062 0x1bf430b40a38c7e 0x6962698e2f1cc2) (w 0x419c01882730055 0x374a0f4c63f0c86 0x802144ccbb0d86 0x190c018802b03d2)) (q (w 0xa2409481e9a0ce 0x419c05186d9034a 0x28e31f809d0012 0x239c44183bf2011) (w 0x69649a89b11372 0x30c0d280a504b1 0xf0c0288057043a 0xac0f485050a32)))) (q (q (q (w 0x190c833803102c6 0x11ac2308cbb0252 0x28c35f84fb0806 0x15e31f809d0012) (w 0x419c01582cf04e5 0x7bc02d40a38062 0x419c0d2c0310056 0x38bc7308cd083d3)) (q (w 0x1b7404e81e909a6 0xd3c70641e980ae 0x176c37186dd09fa 0x140c1ab8dba8403) (w 0x8741fb8810843b 0x176c61e82010d86 0x27402b86e303d2 0x2e7c7eb821c80af))) (q (q (w 0x8760f7876883d3 0x106c20c84d503d2 0xac8338057013a 0x301c5da41e98062) (w 0x24d44d189b119a6 0x419c018802b0146 0x27402b841b080a 0x4a407484fb07ce)) (q (w 0x1842051c1e909fa 0x28c2ed863f0402 0x27402b806103d2 0x185204ec69500af) (w 0x381477440a38836 0x27402b843d1b82 0x8062cd892683d3 0x8cc0c884851189))))) (q (q (q (q (w 0x210c10b8d8d03be 0x1f4c268877715fe 0x220412f87cd0fa2 0xefc8048cf507aa) (w 0x26a40b088e500f2 0x240c2cd85a108a2 0xc401580d70b06 0x2b8446241618636)) (q (w 0x140c42481290fae 0x173c24f8fd10d4a 0x5844d24191924e 0x2eb40c841618b36) (w 0x1418d8161124e 0x2a1c30c8713013a 0x15c81b8ead0fe6 0x8048338933135a))) (q (q (w 0x15c81b8005013a 0x35920b0c02b0da2 0x4ac26a85031292 0x15c0f48161198e) (w 0x36ca02bc035013a 0x276663812b1482 0x86a0b0c3a71189 0x175c24e80a90162)) (q (w 0x1740fe83c88153 0x17241aa848f0d22 0x2a41c68e150d72 0x106448183cf0e0e) (w 0x176346803102c6 0x1af41af839516a9 0xf3c38385ed076e 0x4ac34686dd1b82)))) (q (q (q (w 0x40dc54f88fd0fe6 0x15ac2a8805d0b3e 0x2a7c47e85730ae2 0x5482c405d8e26) (w 0x2a7c47e805d0153 0x15c42b590370e26 0x2c681789a280bb 0x6464d881b7118d)) (q (w 0x644052814310e5 0x6de5cf802b0062 0xac0db8e311371 0x15c02e85510062) (w 0xd43718643173e 0x77e12c8934836f 0x15c02e9067036e 0xd43718643173e))) (q (q (w 0x38c40c889b8836f 0x15440ef80310056 0x36720c8d06700ba 0x17bc40983371c1a) (w 0x268a0efd06709a6 0x231c83081df03ca 0xac018805d1372 0x64454f863f0bb6)) (q (w 0x1354236904483bf 0x94c1a683df1022 0x9ec01841e58bb6 0x50c5c5816c83d3) (w 0x23444d68079074e 0x198c018802b03d2 0x15447c081e50be6 0x37bc31f85db000a)))))) (q (q (q (q (q (w 0x134c84387f283cb 0x1bf437c81e51ca6 0x2f2c83381df1bde 0x64454f81bd00ba) (w 0x236424c8c4083bf 0x24fc45c87c9077e 0x6440de81df126a 0xac833805d000a)) (q (w 0xd402b81b7059e 0x2be47d78fd68323 0xd7a0dbc5db0c7e 0x1c1c50686bd0bda) (w 0x32ec2d587fa83bf 0x134c20a8e3d1c5e 0x6dc47e80a9034a 0x4a42b78577059e))) (q (q (w 0x58c02b805d0322 0x15e01a90670062 0x24c449b8a03127d 0x21a202ec505014a) (w 0x29449b419181f2 0x104c0b641a59362 0x20145c887eb05d6 0x35c6478b991012)) (q (w 0x6de03c83ed0a0a 0x2ed413184a30e81 0x1fac0b58a17124a 0x20244028b910f26) (w 0xc6c03c83ed01ae 0xc403c872e83cb 0x208c131905483fb 0x7f44928bb50946)))) (q (q (q (w 0xfb430c80d70bf6 0x694015831b00f2 0xc4833863f0a0a 0x39e440f823883fb) (w 0x146c28b86bb0d86 0x12642d68009024a 0xac098813b11ce 0x7940fe421b8062)) (q (w 0x26e40c888c70436 0x142fd80a5132a 0x18fc28281a50c32 0x7f601890670056) (w 0x15c0fe805d1269 0x18fc01a90670062 0x419c018802b043a 0x1d020fec63f006a))) (q (q (w 0x10c40b788bf0902 0x98c56487991086 0xf5467a87d10fa6 0x86e18d807901ae) (w 0x876386868f1439 0x1f4c4cb88431ca1 0x173c24f83d50436 0x2384461421b8636)) (q (w 0x265c66f86650aea 0x3e481d42338aa2 0x205451685751192 0x8ce2a8831b0466) (w 0x86c11985410079 0x1864018802b0bf6 0x1c4c23a83030c7e 0x15b4054403d8b36))))) (q (q (q (q (w 0x23c210dc5751e7a 0x173c45b849f15de 0xfb40c888d10436 0xedc01e899f1386) (w 0xac23a859b043a 0xc403c863f0c32 0x152c4d2403d8e26 0x2a600c80a88323)) (q (w 0x2a2119c2170899 0x85c1198b7d0f2e 0x8e626190128467 0x18fc018803d0321) (w 0xe540748c82807b 0x5ba12cc97b0ea6 0x1f9c0b682eb0826 0x9ce03c80d70ec2))) (q (q (w 0x7f402b81750079 0x24dc05e8a76807b 0x419c01e89310c7e 0x2362144c057006a) (w 0x5a443a813b0422 0x3ecc14487611f52 0x24c40fe802b02c6 0x419c02b8031007a)) (q (w 0x12e446c4211806a 0x84410b820b10ea 0xc40fe86190056 0x24dc02b80bd127e) (w 0xd4833863f007a 0xc479589308423 0xf449b8057127e 0xb3601a90670c7e)))) (q (q (q (w 0x154411986d904b1 0x24fc49881fd19ce 0x84431f893700ae 0xd483382cd10ea) (w 0x369421441fd807a 0x84641f87e70946 0x12ac21d85571029 0x1f9c33282111b12)) (q (w 0x9663b0905d0fc6 0xac06b85fb03fa 0xc4498893b0c32 0x24dc02b80bd127e) (w 0xd4833863f007a 0xa2412c41fd8a0a 0x35c2fd81fd1f66 0x24ec30c802b02c6))) (q (q (w 0x2f449f80311262 0x18fc01e893700ae 0x3104282803520ce 0xac01a9067007a) (w 0x117c7ca8f4e807b 0x157422740bd8bb6 0x2c413d89a283fb 0x419c0e5803102ea)) (q (w 0x2a1c0158a49006a 0x31c428d41cb807a 0x95c1c48dba84b3 0x9ee7d786531a6a) (w 0x1d943f58e410855 0x13cc4dc428982da 0x7ac6078289126a 0x1d4416b83e70066))))))) (q (q (q (q (q (q (w 0x36ec6bd815d0cc6 0x383412983370be6 0x106c098851107be 0x1bf412c827b080a) (w 0x1c4c7d78d9d1d46 0x419c018800502c6 0x12b20f5c5db0dba 0x3c4c4ff82631712)) (q (w 0x128c21d87bd011a 0xc6c27a88cf0956 0x18b433281e50bfa 0x26d449a89b907da) (w 0x35c2fd89b1132a 0x24fc3158936811b 0x3b140db41e585a2 0x13d407e84a3174a))) (q (q (w 0x26d428280d70bfa 0x24d409f81350cca 0x26c44ca89b9011a 0x7ac02e81e50e26) (w 0x419c01880570bf6 0xd401e86dd0056 0xf616781cb0a0a 0x11ba02bc13b02d9)) (q (w 0x37fa02ec63f0bb6 0x174129834d20ea 0x2b4c05e844109be 0x176c1b68f810022) (w 0x27ac01a8d9b0c7e 0xc40b185331eb2 0x239a008c63f007a 0x1e443b380571f86)))) (q (q (q (w 0x17cc11782531a46 0x2b8434f88c70cc6 0xc6c33687d11082 0xd401589b90c6e) (w 0x1e4489863f0bb6 0x39bc33e8031126a 0xd42c585db1b36 0x46008803d0a4a)) (q (w 0x1abc12e830b1db1 0x179428686630c2a 0x17c435c83b70e0e 0xc43888e6f0d06) (w 0x9cc4f686310c86 0x14142fd89350c62 0xf429289b107da 0x25e205ec0310056))) (q (q (w 0xd405e81b786da 0x39ac1258f2e817b 0x32a403190410fe6 0x10140328b6c80c7) (w 0x9bc2848323053e 0x3a443841cb8c8e 0x239c09d81cb1cd6 0xd4323836d00c6)) (q (w 0x1994315802b07da 0xc44dc8f2b1106 0x2052031c03d0a4a 0x3f42518ba51d8a) (w 0x17f427a8135027e 0x231c0318935011a 0x2f44dc866514b6 0x14944ca89b51362))))) (q (q (q (q (w 0xc401580d70a0a 0x16c031c011007a 0x17ac1ca8b3c80b7 0xfb44f6897b0ea6) (w 0xdb44f5408d8c56 0x5d406989330c8e 0x16c47d80350062 0x4603180110056)) (q (w 0x2da202dc3b70be1 0x4601580630022 0x14ac01585210ed1 0xd2008c03d0022) (w 0x2d7c71f4063836e 0x35c0fe40bd8b7e 0x24fc290893101a7 0x4401e89331276))) (q (q (w 0x13c20dbc02b0062 0xec02e83610522 0x20cc478839304a6 0x273c4d68521133e) (w 0x3ebc3478bf303d2 0x2942ed863f1bde 0xf401a80d7036e 0x3fdc01881750022)) (q (w 0xbec3b041cb8bf6 0x72c32187e883cb 0x9c405141cb8022 0x28e3238ddb07ca) (w 0x440e586470fd1 0x410475b853283d7 0x1a3c73541fd8252 0x23c20fec1fd04b3)))) (q (q (q (w 0xefc47188ed01a6 0x14414f830b16c2 0x1bf4303813102b6 0x3a409490410a66) (w 0x1b0435f860904b2 0x58c01581fd0d72 0x29fc1b685b3007a 0x7ac0e58647006a)) (q (w 0x14ca12cc0310022 0x4a409281130146 0xf401a803102c6 0x782051c0110b66) (w 0x26b44d285830962 0x3acc1ca8ab50e1e 0x39ac601835b056e 0x376c35c86c10146))) (q (q (w 0x5d4008803d04b2 0x72c323803506da 0x7f46f7411383d6 0xf401881630bb6) (w 0xd41b680110b66 0x44c0f581cb0c8e 0x23a44bd88f08227 0x1f441e3879900ae)) (q (w 0x40741e880650f9e 0xd6c13782f9072a 0x376c05186c11cd6 0x29fc03186ff1bde) (w 0xc4015864706da 0x44c1db8011006a 0x141405281b68147 0xf401a81630a66)))))) (q (q (q (q (q (w 0xc405180110b66 0x72c29081ee8397 0xf401a8def0397 0xac01880a30022) (w 0x260c04f80a883c3 0xf20f5c005078a 0xc405180110396 0x7320f7c0350056)) (q (w 0x37fc40884ef2096 0x7ac1e483350716 0xf4290812908f6 0xd41828bf30146) (w 0x1a340f785db000a 0x7360f081130e06 0x82444584270179 0x13c41708199038a))) (q (q (w 0xf14129805d0be6 0x267c2ae883311e2 0x35c0db8507139e 0x2fcc33e80a3076e) (w 0xe0c3468005060a 0x44c37f8df10bb6 0x141401a81e103de 0xc40b181cd0a66)) (q (w 0x2f600885b3007a 0xd405e863f0395 0xc40518011007a 0xc2c52540bd8056) (w 0x236412e87310276 0x16a42d68d2d1de6 0x1b44058850d0b46 0xedc2d9803d006a)))) (q (q (q (w 0xac01880a30226 0x1a0c7ac87110c86 0x38c405e80111a8a 0xc400880351eb2) (w 0x62a051c0bd0056 0x5c44d640b1802a 0x5d4817893303d2 0x2f600880350062)) (q (w 0x15741d381e502dd 0x3d644cf88d10cba 0xc403c80a302c6 0xf4290801103d2) (w 0xc405e8505014a 0xe2052c011006a 0x3d640d28c87146a 0x141401885b3006a))) (q (q (w 0x4405188b90abe 0x2f429080a51262 0xf9c2124039807a 0x5bc6fa84ed034a) (w 0x206c5c88a351086 0x12c45af8821102e 0x16cc01a8039127e 0x3e4008855f0a0a)) (q (w 0x24c401880a31172 0xf405e8521014a 0x1baa031c0630073 0xdb401e824d0e0a) (w 0x2692052c647006a 0x2f646289ad021a 0x4344df80d3132d 0x37e4045877081f3))))) (q (q (q (q (w 0x29f43e7874310ca 0x32ac09a806f0936 0x323464782a91bea 0x157c1f683a701ca) (w 0x3e44e1899f0cba 0x14840b1802b01ae 0xc40ba80a5017a 0x4405180630072)) (q (w 0x2334069408b807a 0xac04588c311a2 0x5d405280bd0a42 0x28c03180390062) (w 0x8f2008c03d0022 0x3ec0378c470a16 0x4fc13183f28073 0x18e7c18844807b))) (q (q (w 0x22e7ad833902f1 0x18a051c5610cd5 0x42036c0fb00da 0x5ba052c031153a) (w 0x287c3d7876701ee 0x4205ec0310022 0x1dac49840f98fda 0x26544c9852500f2)) (q (w 0xc405280bd01f2 0x15c47eb8d64817b 0x2edc8068da30ad6 0x2c8481b80052056) (w 0xc0a07cc59b09a6 0xcf40b18a871faa 0x42089c0310022 0x239a09ec031027a)))) (q (q (q (w 0x26c40de849913b2 0xeac16789b9027a 0x4450f8a6b0f9e 0x268c48980310056) (w 0x268a089c0bd0226 0x2f4089852b0a42 0xe6c0ae40a5814a 0x2c004808f1c7a)) (q (w 0x134c290803102c6 0x44e19c8e0c817b 0x18346cb868d0711 0xcc353867918ea) (w 0x93c6dd805d0be6 0x445a38030827b 0x39a42bb801882eb 0x1a0c3f941798452))) (q (q (w 0x1a9c629417982f2 0x11b4356418b800a 0x8a47eb8f0d208a 0x2fbc0c581790036) (w 0x148426987c716de 0x6e60c863f0bb6 0x19dc70683390565 0x62e2ed86a71e9e)) (q (w 0x17cc1248113057d 0x30643f884db0316 0x176c31f868f1216 0x176c54f813d0227) (w 0x1a9c37a413d8c7e 0x62e12785f30db6 0x21fc4f783070189 0xb5c596831f0aa2)))))))) (q (q (q (q (q (q (q (w 0x19e473d84b1090e 0x19f42d9899f068a 0x16c5a941a58cc6 0xcc331818b034a) (w 0x36ec02e85f31c32 0x441d0824f0076 0x16e6f7863f0bb6 0x286c77786710115)) (q (w 0x824183408b8bb6 0xa4c43f80cb018a 0x174232830b063e 0x3d3c3a884b1090e) (w 0x176c331808b133e 0x242c6f7867d0c7e 0x238a045cc190fe2 0x2c1c1df850d1ea2))) (q (q (w 0x8bc124828b16b2 0x44c6f8808b0be6 0x242c461813d00b6 0x5d40158c190036) (w 0x18fc2ed80110742 0x39bc19d405b9bde 0xdcc39f893103d2 0x58c2ed863f00b6)) (q (w 0x5d40188011067a 0xae476f405b814a 0x8dc289803d01da 0x35c03c86311486) (w 0xe8443e403d8072 0x5b4076849a8117 0x219c5c88169018b 0x8ec5ef8c9b157a)))) (q (q (q (w 0x1fa44cf86650116 0x35c1db83b9077a 0x444cd80390742 0xda2089c02b0062) (w 0x2fac3958c9b1846 0x178c2aa8d810876 0x35c5a980a30de6 0x3b454280391336)) (q (w 0x27ec01583a116b6 0x2b243e789ff0f9a 0x1f5451c87d10f32 0x28e00880311752) (w 0x2a1405185e116a5 0x44a051c0110742 0xf449880a30c8e 0xc4015899b132e))) (q (q (w 0x2f424c40a38022 0x3fdc46888f10227 0x4f629082cf0bf6 0x19942a78551029d) (w 0x3fdc29080110c56 0x23220a7c4b10bf6 0x3fdc29088e90226 0xefc09e814f0bf6)) (q (w 0x1f7c46841138056 0x1bdc4648d3f0cca 0x32ec2a88009017a 0x1f3c07489ff15ee) (w 0x134c0898ba916b6 0xe8402d80a30a42 0x4405285b302ea 0x18e03c806280b7))))) (q (q (q (q (w 0x18c1f980ed0339 0x33743b0885b0276 0x3e2031c13b00da 0xb3c468406d8a4a) (w 0x232403688c31546 0x1b629280110062 0x267c43f88431219 0xf4475087d3132e)) (q (w 0x87411983b70742 0x166c23a82cf0436 0x149401880110e26 0x1b629280f900da) (w 0xe844d88adb0061 0x2ab447340a38022 0x2f465d849901d2 0x28c4ca852109a6))) (q (q (w 0x1b448988c70742 0x5e2036c0110056 0x134c05e801b0bde 0x6e31f85db0a42) (w 0xcf4842824f0075 0x28e31f85db0022 0xf6431b8363142d 0x1eb43c78b750636)) (q (w 0x29ac3e787af0ece 0x31fa05ec3a113ea 0x36c06c82491c1a 0x421405187f30076) (w 0x16b405e89351832 0x15444ec88e70412 0x3d9c54d87cf1106 0x265407f89f514d6)))) (q (q (q (w 0x36744dc868f0036 0xac19e8faf1cde 0x1b431f85db0062 0x441d088c71226) (w 0x6c31f8e5e8037 0x6e052805b00da 0xac73780bd1359 0x16e00d80110062)) (q (w 0x1c4c2d082491e05 0x421401d812f01aa 0x27642a888e50146 0x1f3c19e8163169e) (w 0x3ea4440821714d6 0xe844fa87af0ece 0xc400880ff0056 0x24cc31f80a5118a))) (q (q (w 0x6c4c985db00b6 0x269202dc01b02e2 0x1ebc53e805b1662 0xc44c980ff13ea) (w 0x16e00d80110742 0x445ca876b1265 0x16c2959037135a 0x1a544d2406d8036)) (q (w 0x6c02d852b00da 0x2a143318b7e80b7 0x21f2036c3a116a6 0x411402e8663045e) (w 0xefc47289831aa6 0x176c05288c500da 0x2d1c4c983a10c7e 0x6c02d89a31f5e)))))) (q (q (q (q (q (w 0x17601580310022 0x24cc24587c30995 0x23942d8806316f6 0xc44d480110056) (w 0x3514341805d134a 0x6c02d89a30fd2 0x3f12031c7110c86 0x16bc1e283730a92)) (q (w 0x1fa4388806309ba 0x39bc4bc86831a8a 0x4419e803102c6 0x6c02d89a3121e) (w 0x126c0b6405b8c86 0x3b45c88bdf00c7 0x219c1de83b906ce 0x31145a98a990476))) (q (q (w 0x26b433283a10116 0x26a402e89a500b6 0xac00880d70036 0x4601586d10062) (w 0x258200dc4c30ba9 0x1b3c44d402b844a 0x3c2c6bc40319152 0x1c2c116870c80b7)) (q (w 0x1762cd85250e26 0x1c1c21e848d16c5 0xd2045c8071af2 0x8542bf40a386da) (w 0x111c21e85cf0bae 0x2f630d8db8814b 0x35626d81590a2d 0x24e206cc3b90e65)))) (q (q (q (w 0x13ea06dc0110d9e 0x165440340f99fae 0x2eec35941138022 0x4f62808034825f) (w 0x38e20a7c5af1f9d 0x25439180c100aa 0x3ddc7ec4171892a 0x2446878ff307f2)) (q (w 0x115a0bac209192a 0x8ac01a4179a0b6 0x36c36589408317 0x4a6094803481b7) (w 0x359a0cec5991ae1 0x36c49541a58b5a 0x6de24d8c4681b7 0xd20dec3a10885))) (q (q (w 0x28d464b411b8236 0x8140d982028397 0x73651a83e88367 0x2ff20f0c20d1e99) (w 0x2e820f2c4470b46 0xcdc01a41e98962 0x6f60de816e83d7 0x25220f7c55516ad)) (q (w 0x1c9a0fec52d0242 0x6c409f8135003e 0x1dd480c816902de 0x392200fc7d71722) (w 0xaaa10ec569074e 0x5a4188837d03aa 0x251c00f8ae107a2 0x1dd40d78b910fae))))) (q (q (q (q (w 0x1dd40d8401f874e 0xd20eac5691c92 0x94401a4229875e 0x8b612280348457) (w 0xd2119c3590069 0x277c01a423b86ba 0x9161ad8034847b 0xd2091c1230069)) (q (w 0xd8401a425186be 0x496092803484b3 0xd2087c10f0069 0x47c01a4117822e) (w 0x4ae0958034823f 0xd2139c36b0069 0xd2c01a424b8496 0xa261a6803484f7))) (q (q (w 0xd2148c3510069 0xeb401a4293866a 0x93612680348567 0xd2129c2530069) (w 0xcf41bb425784ae 0xb3619e8374856f 0xd2167c33d0761 0x2fcc01a42d186a6)) (q (w 0x386070803485a7 0xd217acc4f0069 0x30fc01a42f99806 0xc06654803485f7) (w 0xd2181cd310069 0x32b401a430591fa 0xc9e70880348613 0xd2198cdfd0069)))) (q (q (q (w 0x245401a433598b2 0xce646a8034866f 0xd21a2c33d1c65 0x33ec01a434b87b6) (w 0xd3e4848034869b 0xd21a8cd3d0069 0x33bc01a43539a36 0xd5e75e803486ab)) (q (w 0xd21acc33d1dfd 0xe4c01a435b94ae 0xd7e560803486bb 0xd21b0c33d1ffd) (w 0x225401a43639b7e 0xdae19e8c4c86cf 0xd21b6c9230069 0x38b401a436f9c6a))) (q (q (w 0xdd66eb803486e7 0xd21bbd0410069 0x288401a437da0a6 0xe3635880348707) (w 0xd21c9cb0d0069 0xcf43fe439b9b16 0xeb63458034867b 0xd21d7c87b0069)) (q (w 0x52c01a43b19cea 0x54e0a980348297 0xd204ec09d0069 0x23401a41df83be) (w 0xf0e6618034811b 0x32a01ace730069 0x444cc43cd898a 0x149c0f243cf9342))))))) (q (q (q (q (q (q (w 0xf6608c8ef887a7 0xf6e2b785770151 0x19c435b84610bf1 0xfae00887d887bf) (w 0x1b121f9c31b1ad9 0x25ba201c6e90526 0x1f5c10e44138d9e 0xa4c1598250843b)) (q (w 0x147c26980f88567 0x19e1cc806681f3 0xb4a20bc5ad1dc9 0xf520a9c153028e) (w 0x2d3220cc0bb1caa 0x1cf2212c5950ada 0x29ac5a444278242 0xd8670283608887))) (q (q (w 0xcf2226c20b1d09 0xcf629380110b3a 0x41ba227c21906a5 0x254c46944578b36) (w 0x11861188ea488bf 0xfb44f68d1f19d9 0x11b622e866e88d7 0x16e425485870f79)) (q (w 0xfac4b0446f8b7e 0x12164bf890c88f7 0x3912243c47b135d 0x135c65d448b8c42) (w 0x123e2ae848a891b 0x353a248cb810bd1 0x138c65544a988de 0xec2255c55d174e)))) (q (q (q (w 0x393424344ad8e22 0x12e60f58244895f 0x11b2262c11b0311 0xa9c76589db046e) (w 0x21344ff88570f62 0x17dc170803e854f 0xeac61d42e184aa 0x132e36388a888db)) (q (w 0x17e2268c6c712cd 0x26ca26ac67304a6 0x1b244b044d78d9e 0x137e38a8e1e89bb) (w 0x8ae114822b04a1 0x350a271c25304a1 0x3112277c34d0122 0xb261d083d70592))) (q (q (w 0x3ea2278c13105e5 0xe8476944f381fe 0x13de390885689eb 0x1494593880d083d) (w 0x173c835879489f3 0x13e2280c6bb0a2a 0x392227cc011088e 0x119c22d401f803e)) (q (w 0x5e222dc57b1c32 0x9420bcc4790742 0x3a41284467979a 0x10cc23b8dac8a0f) (w 0x166c38a85d28867 0x2aaa23bc2150a4e 0x2c3fd45098c72 0x217c0088eea8a1b))))) (q (q (q (q (w 0x14b62c9885e8a23 0x3a0229fc6cf079d 0x20121f5c6d107d6 0x37d41f6861d0922) (w 0x150675b80da8923 0x36c041807d1321 0x5d609381748a93 0x13322a5c3a11945)) (q (w 0x25ea220c4470882 0x40cc7ee44478742 0x1dc840454f9c06 0x15b630e8f5e8ab3) (w 0x1c6a2bdc6cb1161 0x257a2c4c135027e 0xc417458b8aba 0x17ec2ae83ce8b2b))) (q (q (w 0x1696365895e8b43 0x1db2026c04d085d 0x21344ff88570fae 0x36a217c8551472) (w 0x1b0412242a18542 0x93612680da8b63 0x8ea2dbc6c30489 0x12e22e0c10f03d6)) (q (w 0x55c4c844b9821e 0x16dc28c45cd82a2 0x14660ab818500aa 0x23cc2dbc4b30d51) (w 0x284444684170b06 0x25bc03d80551d16 0x28ac18c85b680ab 0x2c8a2dbc8f312de)))) (q (q (q (w 0x84c46945d3874e 0xefc2db85d3111a 0x105c2c1896f11e6 0x1540c085190a36) (w 0xe9c545405582ae 0x834103888d11a6 0x175620d8fbe8b6f 0x223202ac96f00aa)) (q (w 0x234c3eb82131446 0xefc51785d31042 0x15602a84868bb3 0x134c72389450a2d) (w 0x166c69a8fbe8bcb 0x55c00481630666 0x157402a45e992de 0x17944d085e91376))) (q (q (w 0x9f202ac48702ae 0x275c18d84b1147a 0x28442e3888c8bcb 0x1f5c13e8a230616) (w 0x28bc2e9882111a6 0xefc2f2855d0bb2 0x23cc4a2858312de 0x15740eb45d38b5a)) (q (w 0x174c06d8327138a 0x33b44e241d78b06 0x104c4e64327864e 0x33b44e28ca50ba7) (w 0x176651788170aba 0x91436185d50a39 0x1f3420345d582ae 0x1ee44fd89ff1472)))))) (q (q (q (q (q (w 0xa022f2c55d0f6a 0x5145d28071004e 0x10444e2407186d2 0x97c4e6879d194a) (w 0x1f4457f807104ca 0x11bc2038beb1a9e 0x139c2f283bf0ab6 0x341402089d3146a)) (q (w 0x1ef2038c55d13fe 0x1f5c13e8d4f07d2 0x27fc68280711042 0x274c2ae80d7146a) (w 0x33ac254827c80e3 0x28ac03887cf102e 0x17642c685870baa 0x15744b789d301ae))) (q (q (w 0x20841d3827e80e3 0x127c04a85bf11a6 0x80c06480c1078a 0xc2c18c888d014e) (w 0x156c51385b8828b 0x34140e683b284ff 0x205c3eb89ff1bf2 0x274c06b827f1042)) (q (w 0xfbc08341cd8aba 0x28d429e8cb301a2 0x16e43a28be7102e 0x97c52541078aba) (w 0xe9c75c830d077a 0x341474483ef11de 0x32cc467905b1382 0x157451a89ff09ce)))) (q (q (q (w 0xf12083c107086a 0x29c10180c9065a 0x16fc6ad849f111a 0x274c08381cc84bf) (w 0xf52020c6970082 0x1dc05d4107828a 0x284053888d0632 0x128408383b70406)) (q (w 0x205c3eb874d0082 0x58c199825f1042 0x23cc2ae848702ae 0x26ec0bd817d1456) (w 0x25bc29189a10a4e 0x1dc20c4041890e 0xc9c06d85b70632 0x208440b87d70e9a))) (q (q (w 0x5fc44684b31ab6 0x157403888f30082 0x148c4d081d702ae 0x121c02a85271376) (w 0x3aac78083d48083 0x210c06d88390636 0x205c40d87d7064e 0x275c25885bf1042)) (q (w 0x26840eb855d0e32 0x149c29180411376 0xd72020c48700aa 0x156563834d1baa) (w 0x258a038cf2301b5 0x1fc06d40a18d96 0x440a8892080ff 0x28042dd40bb8a52))))) (q (q (q (q (w 0x5166718510820f 0x36a0bdc6cf12c5 0x2d341bb41cd853a 0x25cc4dd41cf839e) (w 0x2204364888c83af 0x168c2d480a884bf 0x25bc2c58fe084ff 0xa7638a8e668503)) (q (w 0x1ce20f7d05b03dd 0x55415d43278022 0x2c600c80b08577 0x393a089c7130225) (w 0x4476443338b56 0xfa610986548767 0x21da1f7c2131bc5 0x49c0e444078e2a))) (q (q (w 0x72621e8ade824f 0xd211cc5750471 0x2041ec40358a62 0x10660088d7887b3) (w 0x2fa21ac6310cb5 0x4468040bf800a 0xf761ee874088df 0x2a3a0a5c0170295)) (q (w 0x169c66a44a98022 0x14c63158f3e89cf 0x54a1f1c21307c5 0x3427741538412) (w 0x10ce317843289df 0x36a275c3ab09d5 0x14f6372837186e2 0x36a2dbc64f01b5)))) (q (q (q (w 0xcac06d43298652 0x91e12380da8657 0x36a116c22d01b5 0x192c06d45d58c9a) (w 0x179632080da8bb3 0x36a2f4c64501b5 0xc9406d432f865e 0xc8e19180da864b)) (q (w 0x36a146c28d01b5 0x21406d4087810e 0x20e04180da810b 0x36a03ec07d01b5) (w 0x9b406d424b8496 0x9be13780da84db 0x36a138c27101b5 0x93c06d42498492))) (q (q (w 0xa2e14580da849f 0x36a14ac29501b5 0x28c06d427384e6 0xa6614c80da8147) (w 0x36a14bc29701b5 0xa6c06d429f853e 0xa6e13c8bd081b7 0x194212dc27904b5)) (q (w 0x9e404445eb84f2 0x98613c82608113 0xc7213cc2790599 0x8bc28342cd8d2e) (w 0x141e2aa8c9e863b 0x17d22f7c5ad05e5 0xdc437145f1849a 0xbf414d45f78a52))))))))) (q (q (q (q (q (q (q (q (w 0x180e035893c85fb 0x2642303c5d90be1 0x18266f98327864e 0x1a0c6a683e10c1d) (w 0x35021f0c3e50fe6 0x124162460d8b6e 0x1fd421a8ec31d96 0xf82162c079046e)) (q (w 0x2b5a1f0c7f30bd2 0x28c4ad44358e2e 0x36b43f0460f8b6e 0x2edc202863d0fe2) (w 0xf943f986170c22 0x416c21743e5864e 0x16fc23c884d13fe 0x319a217c8551472))) (q (q (w 0x20c0654615842e 0xf3230bc0930652 0xe9c00f43cd865e 0x1af4092822a803f) (w 0xf1c34784a88457 0x7cc1148f2c8c5f 0x7ce09281ed078a 0x8f41c986df06b9)) (q (w 0x444e3463f824a 0x11544ce464193a6 0x263c4e98a5508b2 0xcac19282be88ab) (w 0x31243018aea88b3 0x26ac4b746038c62 0xe5c1ce878b0c06 0x3de408289d301e6)))) (q (q (q (w 0x1ac0268284872f 0x299a026c7e70f16 0x8dc1a087ad1702 0x1ae54880d7072e) (w 0xa162b483ed1b6d 0xc9a1cbc5990a59 0x13e400c8015001e 0x1c5c369846316ee)) (q (w 0x14940ce439d8a4a 0x209431089ac833b 0x14ac4d384fb0d7e 0xfdc2b889af0022) (w 0x12de26984b689f7 0x18cc4d38c6f1359 0x12dc21e84fb0c4a 0x39fa21ec57107ee))) (q (q (w 0xfdc2958571096e 0x32c02780c6896f 0xbe0178088809f 0x902044c07f0c11) (w 0x15ac05440c7804e 0x39e0cd80e68483 0x135a0cdcc6d1f35 0x17542fb44fb8022)) (q (w 0x5ee0bd89b28a57 0xc6c6b9452d8022 0x26ea2fbc62100f2 0x447b446038a5a) (w 0x15dc1fb85028c4b 0x17542b689b08c87 0x16dc388853c8adb 0x191619782a08a7b))))) (q (q (q (q (w 0x30d2323cdc51bd5 0x192e2f285db049e 0xbd2326c3fd1589 0x92c12c464f87fa) (w 0x134c3234651823e 0x19560288f268c8f 0xc140f5824d0475 0x2140c4465b84e6)) (q (w 0xa847b581cc8cbb 0xcae19582a08cd7 0x6540cb80af064d 0x10ea057c1ff0406) (w 0x19a43338ecb046a 0x7fe3df83f4832f 0x21414a85c10c11 0x16dc4ad423580fe))) (q (q (w 0xfd60418644852b 0x1a62322c0ed0685 0x8b415044898912 0x14e1368053057e) (w 0x9b67eb85771a1d 0x199e3448da10d69 0x19b62f4826f1e61 0x3c00a80190c11)) (q (w 0x9439680f0801f 0x560d781b1031e 0x17e200cc4bb0149 0x6e2012c5d9049a) (w 0x92052c59b20ca 0x11d2012cfd70ce2 0x18f446040f18a3e 0x1e0c5b382f6831f)))) (q (q (q (w 0xfec63e41b18d06 0x2920dcc67704aa 0x147c815870d0926 0x90212ac59b09a6) (w 0x9061aa84fd1c8e 0xa6217bca0d1d05 0x12ec007405380a6 0x34009860887f7)) (q (w 0x3364007400d802e 0x4e28f8b77044e 0x5e12486731de9 0x1fc113c0850c11) (w 0xb5c16e82a088eb 0x258c140896c85bb 0x3f0421d42818da6 0xa5a343cedb0cdf))) (q (q (w 0x5c41e2468b8652 0x39946cf851482e3 0x1456385870d0d76 0x3a348c6cb09a1) (w 0x32aa1a4c9e10692 0x89c150469587ce 0xd7c159832500a6 0x9cc2e085d90236)) (q (w 0x12847364053849a 0x3ad411381888d33 0x9cc293811b042a 0xc5c0378f64844f) (w 0x854231800e862f 0x1c5429383d30032 0x2b400740198b36 0x4be344812e815b)))))) (q (q (q (q (q (w 0xf4e37384d90b2d 0x3652231c6731f45 0x53c00744a7894e 0xc820a7c20d20da) (w 0x8b419543218f46 0x31e462b88bc8657 0x3d1c17786a48b2f 0x1b0423342ef9dc2)) (q (w 0x119e2fc85f307ce 0x315a350c6cb12d9 0x586369845f02c2 0x19aa22fc2150989) (w 0x1322030c1cd00c2 0x32c53982e308ca 0x12ac42644c5812a 0x1a9e4b689631c16))) (q (q (w 0x1844309841b060d 0x1b2c353405980b2 0x131619484c4860f 0x184e32983890be9) (w 0x127c3318fe30bf1 0x38ec351869f10f2 0x36c33e81730616 0x17942ed8611039a)) (q (w 0x386406041cd849e 0x3c940078441051a 0x46468485d10312 0x1fb445e82150436) (w 0x1b544298843039a 0x55402c908d08ea 0x166c05f824f0c26 0x17942ed8acd0a4e)))) (q (q (q (w 0xc1c7fe86cb0d22 0x4663658d0a80b3 0x259202cc6a100b2 0x1b2c36a884d088e) (w 0x16602c86a11b8e 0x16408c84f70da9 0x139202cc6d31d02 0x1ec4522834117ca)) (q (w 0x162c379886710c2 0x17a436583a112c6 0x73634880590bb6 0x258c5e4858b166d) (w 0x7360e683a10d96 0x3a146c7a712c5 0x1ae40d88acd0982 0x3e7c38a859b1c26))) (q (q (w 0x17a40e68e4d060f 0x166006869100b2 0xec2348e7b04b1 0x179412685f30bea) (w 0xf9c39a41cd8bb6 0x9342f985f50cc6 0xa4c11d44478bb6 0x934336803b057e)) (q (w 0x17a400685db075e 0x1b54655884c89cb 0x162c223895d1792 0x1a4414085e912c6) (w 0x20dc340428180b2 0x25419480ca888f 0x1ae473c40cb8412 0x9bc14f44f78cda))))) (q (q (q (q (w 0xa02192c5e9064a 0x39e41ae42818d96 0x16d21c9c23d0726 0x15e41e983c90a1a) (w 0x1b9c26c80db14d2 0xab415882d705ba 0x19e420080330712 0x17cc2fa8acd08d2)) (q (w 0x166c2ed85e5049a 0xab634880590502 0x89e2cd908d044d 0x1df43c084330f35) (w 0x1d4c5c68027047e 0x21541d2846b146a 0x226c36a860b109a 0x165c3778567044e))) (q (q (w 0x259416a88611dc2 0x25a406b8bc916a2 0xa0402c82ad1b8e 0x3a02013ce4d0d96) (w 0x1b4c01385e9060e 0x9e1408691001a 0x14ec2c685610cdd 0x28642c08ccf0776)) (q (w 0x1662588633125e 0x31a013c0270b49 0x1dfc1a08343157a 0xe84164892f1d9a) (w 0x215c3d887d70c66 0x31e705884d13fe 0x120c34086ed0b21 0x149c22780be844f)))) (q (q (q (w 0x11a473d423f84e6 0x99e13385088503 0x405a156c2130e91 0xac635080270742) (w 0x19a216ac403057d 0x37ea16eccb50782 0xaac1768283063a 0x1bbc36582dd144e)) (q (w 0x160c23c870b0d7a 0x16e42c08395076e 0x251c5928ca307aa 0x1e4c3eb831b0a0a) (w 0x2cd442a8a3910ae 0x27fc6828cfd146a 0x157431a86d5109a 0x9c15886d30e32))) (q (q (w 0x494634825085bb 0xb7616e80a0824b 0x6d218ecc791945 0x7142e58cdb0d1a) (w 0x244004859b039e 0x1b9c590800e836b 0x2a0c38741c58d76 0x2440da82d30d1e)) (q (w 0x47c846859b0102 0x6d62938d09038a 0xe9417782cd16a1 0x210c6c1880119d6) (w 0x1f5c3c989ff171a 0x215c426885510a6 0x35c31a86d30daa 0x21e4013831b12d2))))))) (q (q (q (q (q (q (w 0x744158800d036a 0x149c2cd8691017e 0x87418e41b585ba 0x8540da421d917a) (w 0x6d616e8027043a 0x19470584b50cc1 0x46c1f1818110f2 0x1fcc0408878843b)) (q (w 0x1f5c75a8181209e 0x1b5438e885701d2 0x101410e8c79117a 0xad4523820f02aa) (w 0x18d400681b511ba 0x149c846859b004e 0x6d636582b105ba 0x328c1ea83a51d99))) (q (q (w 0x132c10ec31b0e4a 0x215c5c887d712d2 0x138a177c6350daa 0x35c17743418452) (w 0x226a1e4c1b5004e 0x105417b421d843a 0x87217bc59b0d1a 0x1b5442b87d71722)) (q (w 0x6d4013863501ae 0xb4c0e7440192d2 0x80c04b80ab014e 0xf92053c59b0692) (w 0xf1437f823d15aa 0x29e180859b014e 0x56c80383930c11 0x146a0e7c3010262)))) (q (q (q (w 0x29c2e1821b082a 0x6c00740a78b36 0x73c05382f70436 0x8bc2ed82cd10f2) (w 0x285c6a3896504ba 0x1b4c1bc831b011a 0x1e4c5c8884d0b36 0x210c42a8b8d10ae)) (q (w 0x1a4431a86d510a6 0x23741e9800d0562 0x9c03c82dd0802 0x6d42bc81b51136) (w 0xa4c5e0401b8d96 0x22441df821c814f 0xf541d3888f0416 0x35c455831b1946))) (q (q (w 0x1b5442b8b910fae 0xbbc0a641cf8c6a 0x1d6453d80d70a0a 0x5bc06780490e3e) (w 0x410c62f8af302da 0x1e4c3eb80d7042e 0x215c5c881cf1a06 0x99a10ec6350daa)) (q (w 0x3ef4077875b0636 0x35c03c8fcd02da 0x215c5c88d030f26 0x1b2c1e486350daa) (w 0x6c0e78505043a 0x87601382dd036a 0x5341ea82a30f09 0x1242fd850504d6))))) (q (q (q (q (w 0x1c7c3c3875914f6 0x5bc06780490212 0x317c5798b6b02da 0x1e4c3eb82172086) (w 0xc72024cb911a06 0x18d436a88570fae 0x73c10e80490d96 0x210c42b80d70036)) (q (w 0x18d40da86d510a6 0x78200dc02705ba 0x6c350404982aa 0x6e36586c912c2) (w 0x111a0a6cd49154d 0x26dc7a3869f162a 0x120445f41b58636 0x73e03c84a30862))) (q (q (w 0x335a0f0c92d0a9d 0x6c4af421d8ac2 0x5943be8d148037 0x6a0b2c75d0b12) (w 0xc6c13e401b8d96 0x169c0cc815284cf 0x156c81987bc8333 0x8c44c6426b996a)) (q (w 0x28bc283908a8547 0x28e43ce8b35164a 0x21541d28a3513fe 0x18e436a8ccf109a) (w 0x25a401383bb0782 0xa1c2118cb28563 0xaac23c82ed144e 0x16046fc8b250b72)))) (q (q (q (w 0x27fc51c8b351a0a 0x21543eb8793146a 0x9c36a8857109a 0xac428289690aba) (w 0x258c26e80270c72 0x36606c8242850f 0x27fc65581010ded 0x1b2c14341018aba)) (q (w 0x1c3434184d08487 0x6c12187150b36 0x1b2c3648961076e 0x329417e424398ee) (w 0x1b9c007428785b6 0x166c38a84df0e16 0x9c31c82428563 0x16fc250847c8487))) (q (q (w 0x1574682879f164a 0x2adc4ff8a35166a 0x2134189830d12d2 0xb3636a88551472) (w 0x35c39381090cbd 0x1b9c2a3800e8213 0x1a5c166802685bb 0xb3636582430036)) (q (w 0x3c37385a308dd 0x286c143838d0ce2 0xb3405042ed8d06 0x3a166c0270c72) (w 0x10942ba8551025e 0x8842638579204e 0x27fc2cd871510f2 0x9c18c86d5109a)))))) (q (q (q (q (q (w 0x6c16682430616 0x4be36580270c72 0x19421942ef92a2 0x185448883ed14aa) (w 0x26940b08ee11a56 0x1acc31e866308e2 0x2e3417786830f06 0x1b54426885513fe)) (q (w 0xc4c18687150616 0x131c36489751352 0xc64369812f04be 0x6c1668243004e) (w 0x189c3c1895682c3 0x97c26381610c32 0x9c3698319025e 0xb34121830b0036))) (q (q (w 0x4be1dd854e804f 0x9e365802712bd 0x1c547cf818f001d 0x56c72c41618d06) (w 0x10845cb82f2831f 0x1d43d24243880a 0x36041f3830280eb 0x1f404187f284bf)) (q (w 0x289c12f88b2859b 0x2e34282892d0aca 0x97e29d85511472 0xf14169822d0989) (w 0x2bf2002c005078e 0x1a1a177cd0f07ce 0x65430442f399d6 0x25c03e8083038e)))) (q (q (q (w 0x1f619785c70aee 0xe9c2ff8565085d 0x1d20cac8551472 0x215c3d8858f0c8a) (w 0x90c01441c78942 0x5b4686858f1a32 0x2e4401384d309c2 0xa642a8b8d10ae)) (q (w 0x17e24a805f083d 0x34202835505dd 0xbde50f88bc85df 0x25a446e83a100b1) (w 0x28435086cb01ae 0xc360138e1700b3 0xaac3228abd1d51 0xb242c7831100d2))) (q (q (w 0x31c5d483a1199e 0x35c269896d0962 0x3ff442b87b10fae 0x21344ff8d17004e) (w 0x284365830d0daa 0x148c05f41198232 0x2d448268964861b 0x15ac28183e70d96)) (q (w 0x7f4090864b0152 0x134c28f8b21017e 0xc7601381190d22 0x237424c88ad05ed) (w 0x4c42a680c710f2 0x9c28f89690aa6 0x382c42b87b1001a 0x464348896d1136))))) (q (q (q (q (w 0x1822063c6cb063a 0x10f432580a917a6 0x419459080c71b8e 0x134c28281190a3e) (w 0x31e00680270d22 0x89a08cc2c903c1 0x12c4352869d0622 0xbca113cb5f1432)) (q (w 0x14ec12f84a7043a 0x35c0138b5f1432 0x215451c88570fae 0x28432c86a10daa) (w 0x87636a88531086 0x5641f3835707c1 0xbbc513851d08fe 0x89c2a8853b08ba))) (q (q (w 0x17ec2828b5f1432 0x215451c8b8d018e 0x19642698e5b03a2 0x1a4436a88531086) (w 0xfe40544227804e 0x260c1ed830307c2 0x89c050425f8602 0x89e063821d01ae)) (q (w 0x89c46881951371 0x134c10e8e5b04be 0x1b5406b80c70d22 0xca40604227804e) (w 0x133c04180930183 0xf140ac849d07c2 0x1a340c781ed03ee 0x56600684150a3a)))) (q (q (q (w 0x12a40ac80c70439 0x134c34882270d1a 0x2c84120418f804e 0x134c28f90652056) (w 0x15041f041f7801a 0x3f5c3738dff03d6 0x9342ed8acd0bea 0x63c30c8dc70c96)) (q (w 0x134c34880c703ee 0x25c1e640c7804e 0x27fc51c8118831f 0x21541dd83c10fae) (w 0x1b544978857109a 0x35c4b488dd0742 0x28410ec6cb0233 0x1e6c6d38320844f))) (q (q (w 0x24b417481c7144e 0xe845d48ccf03de 0x1a5c26985051136 0x28e442b87d701ae) (w 0x21344ff8d1710aa 0x1b2c01380c70daa 0xb040138e1703a2 0x13dc341880b057e)) (q (w 0x3434880c7044e 0x19b45c141c78142 0x34341846f0326 0x39c2878cba8327) (w 0xa2c696841b0c12 0xacc6ff82450496 0xb945c182bf0526 0xedc1e8839500ce)))))))) (q (q (q (q (q (q (w 0x4a42f484d30326 0x1af423741d1801a 0x8b47f8822904a2 0x24b4094843b03a2) (w 0x28e445e90330a0e 0x215c42a81950fae 0x35c4b488dd0daa 0x9c34880c7038e)) (q (w 0x3a0e8c0a10d96 0x1b042378acd013e 0xb4c30482510456 0x22f418483011306) (w 0x396c06b86d5032a 0x1b2c006802709a6 0x1a0c40582bf045a 0x1a442f481d109ee))) (q (q (w 0x28400680c7038e 0x71e365895c813f 0x11bc3738fd705b9 0x176c50d806d076e) (w 0x31c04f861912ba 0x1b636580270d22 0x176c1d7826f05a9 0x1b40e3800d05b6)) (q (w 0x31c269809f0d22 0x3fc433d406d804e 0x116433384890bb2 0x23d40f687070dd2) (w 0x134c05282550d12 0x4c815851f0aa6 0xc1a04fc00d0e2a 0x27c0e8c00d0bd2)))) (q (q (q (w 0x1b601380c700da 0x1b470b86390439 0x7fa04fcffd004e 0x128470d8beb058a) (w 0x90c49681ef01da 0x33747e68c6518c6 0x9c26984e10742 0x1ec43c98b910c72)) (q (w 0x28e442689ff10ae 0x345c036903510aa 0x1b481a884d13fe 0x27e050809f01ae) (w 0x3c2ed837305a9 0x278424a80ab1fae 0x34269851d0406 0x23c24f81a8818f))) (q (q (w 0x544304842910f2 0x10141f38d5b117a 0x3d140ca851719e2 0x226c2918c1105ea) (w 0x28e45c680d709a6 0x13bc0ba408f90aa 0x1b2c04741518412 0x18e404f80270daa)) (q (w 0x1d5c3ee408f80da 0x90c00084530216 0x318c66e8029019e 0x134c27081951f9a) (w 0x177c03c80d7004e 0x215c5c885050b0a 0x18e436a8855171a 0x604f808f00da))))) (q (q (q (q (w 0x56c28e8171018d 0x8240a886091cb6 0x260c18084d3069a 0xf040334029801a) (w 0x1ef46a78ccf07aa 0x141c67590330876 0x24b442b87d70c72 0x19e81a88551472)) (q (w 0xfc2000c0010141 0x2594590800f1f3e 0x7f4090864d0d22 0x419444d908d0c12) (w 0x9c000851f09a6 0x78a047c6cb00da 0x215c5c8816b01d2 0x386c03c83e7206a))) (q (q (w 0x154c098806d011e 0x9c000902b080a 0x3c590869080db 0xd5427e856b1c8e) (w 0x134c28f902b20ca 0x34013800100da 0x1b650c896c8003 0x162047cfd71a1d)) (q (w 0x166000859b0b5a 0x4644ae81c91b5d 0x9c02c86cb12c6 0x168c00785ad0b36) (w 0x258a02cc0010b52 0x42cd858300da 0x148c0918e4680db 0x1b2c036409f89a6)))) (q (q (q (w 0x13442f48d9280db 0x22f4197830308d2 0x168c00786cb10f2 0x127c2ff80270b52) (w 0x28e42dc85510b7a 0x42c186d510aa 0x1b5442a8a391b4e 0x402c806d0b06)) (q (w 0x3c01281c6818f 0x9c00085a90b46 0x28402c806d018e 0x23c2012c0010b36) (w 0x196406b8a1900ce 0x18e436a88531086 0x9400085ad0b06 0xe846a78cce80b3))) (q (q (w 0x1e6c3de8831054e 0x16434b84511a2e 0x35c2d485a3001e 0x16f4250884d13fe) (w 0x215451c85b90aaa 0x160c01286390daa 0x35c03340598002 0x27c44880251156)) (q (w 0x168c00780590b5a 0x19e01380010b52 0x3a42a8808f0b09 0x28e47e685b900b2) (w 0x141403386d510aa 0x168c2d48583004e 0x28401286390002 0x322000c0010b36)))))) (q (q (q (q (w 0x9610485c7015a 0x171c01284bf001d 0x17e2033c32f00b3 0x28e4302406d849e) (w 0x2863e887d50f32 0x24404a83c5015d 0x4467f4095801a 0x1f5c3d882c2815b)) (q (w 0x1941048066818f 0x3267d4816f111a 0x16f2085c3bf12dd 0x37aa08cc4b103d2) (w 0x16f420288210282 0xc9a08cc4b10232 0x44626981111296 0x506458811d1655))) (q (q (w 0x134c46981518a0a 0x142c064415b9342 0x3143b7416b9692 0x4cc0db9038818b) (w 0x28e48198beb018a 0x2ea43e887d50f32 0x274c08580c58742 0x178c6c0410b931e)) (q (w 0x326c5a98beb0bc2 0x28e414c825d06d2 0x1f5411789fb1592 0x2ea454287cd0fa2) (w 0x5b2099c0390742 0x128420583e704ea 0x1c9c6538c9b0936 0x3b8c2378bdf14aa)))) (q (q (q (w 0x4cc1db83bd0772 0x5ac01c80e901da 0x274c2d9896f056e 0x260c2f48163131e) (w 0xafc1608017138a 0x16b440584f708b2 0x174c341810b11e6 0x15542b0855102b6)) (q (w 0x1594469855d1342 0x134c0a84017801a 0x42e4d0810b0073 0x1a340478b331389) (w 0x19ba099c70d0cfa 0x10e42de869d0906 0x210c51c866513b6 0x1f544e28f8513fe))) (q (q (w 0x2ea404787cf0fa6 0x45409983b702b2 0x263c4e985b31cb6 0x275c25884d30742) (w 0x25bc7df85ad1306 0x4ce2f285f2811f 0x2684085808f11e5 0x155446980170e32)) (w 0x15442ae85650ac2 0x178b66 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761401),(1,15089819494550180372486),(2,39881383606240152067860786476006932520),(3,207993875794555023565875363844),(6,163),(7,14631420108),(8,2040039),(9,9445818456958974992544),(10,25942869597531857995722190438660580716985209487376),(11,74961333456543991778943016),(12,72846267147483442056503449),(13,16107864185),(15,34156065528224352158556180),(16,153933305790469),(17,1589821251701121029),(18,596752993067360545410701729928),(19,1736825),(20,4888627758121361324254948003815476),(21,15436791862),(23,684629066171596841),(24,15436283928),(26,136904298405940),(28,74961518351890469444583448),(29,8560320698774942154901),(30,3911164637428916232217),(32,614075084644440797446239076404),(34,571997214891525551740847104148),(35,69823878770938177702305940),(36,65289927075298133866061957),(38,15348159481073740578823),(39,7674638256168252833927),(41,72846229970236628315570216),(42,4888575746503794659020376374313012),(43,1261038134314082312),(44,596752991886696867099252498568),(45,9445858997602965242055),(46,1121524415421145278),(47,69521425910060841983803551),(48,70126183936239890450153512),(49,14647975838706609340434),(51,596752991296396552040602468392),(53,9150125548046263951401),(54,8707908163811694125096),(56,1121522215793655848),(57,279245718563242001),(58,2271793298505211346592743012057097),(62,4888588138900140073680389195046952),(63,84121834545192),(65,79723788017704),(66,84121834528808),(67,84122371432488),(68,689131016531509288),(69,5192915901098506011251579213742236),(70,15385413281934387879988),(74,549693740342265190276438007928),(77,981897979001675909),(78,8117540287062052216884),(79,968391031631585332),(80,97020208170713515223670809),(81,136901613223976),(82,8486515702584238031054),(83,1017933926738911284),(84,131956026753228),(86,136905304703031),(87,36889930966756450204000665196936855672),(88,119860929085644),(90,4503229787093308596941964618891398),(92,8892375605649576943782),(93,136903627317395),(94,4169428086951489601589),(95,72544072572557683256926340),(96,52291945309536319553208360),(98,2150175605558333572411763173089305),(99,238047824551956),(100,46528010486806752425392422374047162388),(101,62870525909568882736169000),(105,4169441595550878588953),(106,999917878961758355),(107,67),(108,262473513798528463865146286084),(109,8560081975006121230376),(110,1117020816129425449),(111,136905372770520),(112,1121523865060843572),(113,75263565078111625101058100),(114,55531847458893),(115,7748474770410060284051),(120,9445773420962701287631),(124,69219305198682468769243342),(128,1032552009146113166326463168556),(129,382840056744116253),(131,3984933620768339263548),(132,122414069795498687861932036),(134,62129185759261),(135,84122639949876),(136,571993588077164179517206462584),(137,136905305628891),(138,1080981019094589574),(139,117107988783156),(140,35893517131654126404879717844859953172),(141,86321931657268),(143,84122639835188),(145,117108257234996),(146,66497856856305024539598900),(147,8043753310768690602117),(148,117108525670452),(149,117107988668468),(150,53331683049501),(151,7139670653092971817873885515579423),(153,8707903660214080274472),(158,64383048409769162318782516),(160,614084758264886238596307795992),(162,4645228938148338070026940874424422),(163,8191142586633432547473),(165,67101286662874168533590068),(166,841888691062047214720103292933),(167,61662227279252760223203473),(169,549694344805174999790249975860),(176,1085494519159070926),(178,402911604426740729721984663035303086448661),(179,262471398990104467996261335084),(186,64987622045090663359455365),(188,114859759207489493281554485),(189,15436873824),(191,6789117975588439728263),(197,1013428127953821748),(198,508962286787174429),(199,72845344517513890466168872),(200,8412679184485817065497),(201,72846304036471836662661160),(203,3434468586316445828822235464749584988288204806),(204,66194666085139491557875764),(205,3326681647567924222029669224718353),(206,9187564039927376830671),(208,9445746394416664535185),(209,116010960257179),(210,9445818451458530754719),(213,193528878342224),(216,633901169101671124379312455842),(217,67102393467518591308046478),(218,4237642502142462221483859807749149652584611881),(220,1130529414310109317),(222,29138736021512),(224,382843353668198408),(226,9261305980225672896716),(228,8892371100950639321293),(229,229254684647444),(230,72544072604080679544061992),(231,111233276977622175338274841),(232,1085494518890553384),(233,67707667772822829113090073),(234,382838955621646348),(235,136354475982944),(236,508962289740120093),(238,10551758312384208519190),(239,5192886188421647789356854897967156),(240,871541827770093120966097207327),(242,126458535805143),(243,18858344493),(245,12013690932),(247,208913719582780),(248,557121078272726585324201902213),(249,57732185347837087536160820),(251,72544072586071780674412596),(252,3837386691425694507076),(253,14363033684),(256,616563056637845139663327871108),(264,15348200035464847679556),(269,1080987620459790493),(272,1085491219684073617),(273,31435797822528365793714184),(274,1884247),(276,103915459944500),(277,1130498624762978356),(278,95118829191208),(281,846777896962129972),(282,8597011484801921089576),(284,8302034751047588880529),(285,828760198978109492),(286,828757449729155124),(287,4868350301184819423484004077568040),(290,846777896961998900),(291,95118829854760),(292,125905692565544),(293,90718635196456),(294,125905154768936),(296,846774597487591476),(297,125905692565556),(298,9445768917363073917118),(299,125905155432500),(300,846777896022474804),(301,1026915284114505769),(304,101715026550825),(307,1441214006856851487),(308,262474118076930293647676858374),(309,122416726221243987983351839),(310,567042432382932494873013756052),(312,127004801294376),(313,101715093651496),(315,126455515504774),(316,136351857418281),(317,103916265431092),(318,175925551824927),(319,131956362371276),(320,131957301747901),(322,3984965149813551628317),(323,1085494519158792233),(324,101716839407668),(326,1008889885119397941),(327,122602056810556),(328,98417364869172),(329,12550823988),(330,136905372401704),(331,6789194543930004275240),(333,95668719894569),(334,8892344074404938571984),(335,8560118009300832550952),(336,8560118009300698333224),(337,270245117921959977),(338,136904298913976),(340,436899743067701265),(341,32038858770779428822024222),(342,66498484090637877402304657),(343,208914457829467),(344,1085491219684491454),(346,1013428126947205273),(348,468399103009914888),(349,968389381894430873),(350,4169401060401426366472),(351,102266259734690),(357,229254348841005),(358,1080944184649654312),(359,103916332482613),(360,103916265316404),(361,851275997957562420),(365,132506655170726),(368,69219341984059481622904965),(373,1261038134985170951),(374,596756922851253747623450279977),(376,53174799168554637821224831493932834841),(378,968391031027605556),(380,828760199582089268),(381,1022418281489924148),(382,105014568730665),(384,968361341596360756),(385,8117535783463230349364),(386,1026939476591665204),(387,8892375605650248097954),(390,72544072572557133366894724),(394,21475205137),(395,2292174748450567792612412645105673),(401,97318524297256),(402,8892371076208741384232),(403,80273342496888),(404,97318390079528),(405,72846340749789057327202344),(407,132503030603816),(408,968358592548855860),(409,972895730904850567),(410,8449437545957482864692),(411,1153058408234164276),(412,689132665597231156),(413,8855392002071988019253),(414,4685793756446954559085081779183669),(415,130870057134768111030018056),(416,8449410521610939695156),(418,12685008949),(419,454910295165706269),(421,990910129816936500),(422,72844311508854062303027252),(423,1121523864859516980),(424,65289927187891973176582196),(425,65288783381669163299807284),(426,7859209280796557885492),(428,8264825944947502260245),(429,8892330547110898663476),(430,6420241645857945133108),(431,55617007907890002828402740),(432,4462664967283387007182228157538357),(433,1121523864993734708),(435,7859159753297231028276),(437,66497266479428222669914165),(438,59243416400315122732539956),(439,8707894651364148551732),(440,136901614051368),(442,8892375604550803234868),(443,1080950232232017972),(444,136351858229289),(445,2292169806060729590862042806558728),(446,69217939977452939333476404),(447,3726679202636423831569),(449,1013430326977044532),(451,138001394270364),(452,1031444175261311109),(455,1040450275608510671),(456,77379554490088964775714969),(459,9150598493086072537208),(461,65289853400911828973822004),(462,9187564039927511048352),(465,175924880678941),(468,986407079945412756),(470,959370085729984564),(471,1085494519158644788),(472,1153058408301273140),(473,1121518367436087502),(481,8117540287063797243956),(482,105014904504479),(485,1004420928631373854),(487,116556286443604),(489,1013430327111311517),(492,7231862353554964619397),(494,252565763055637102942576877574),(495,77380144830940816575168676),(497,4381522934052627903213456376086673),(500,7969700589106730508421),(501,1753143),(503,6789108968389319204997),(505,4169428065508529610774),(506,72846340749784110129520680),(509,1085491219885859020),(511,125358554316997),(515,1085491220020060320),(516,77380144830940816776470673),(519,711652308236558360),(520,55531511586857),(521,16643981415),(523,972895730300870809),(524,9445859002551438655694),(526,15034138720),(531,8449599696438547390597),(534,15532626928409852280840),(538,1121528813467639992),(539,8523364151436311257238),(540,13577312602189506150448),(541,15053020595190753755202),(543,80273342496881),(544,131956093886608),(545,27984830484),(546,932334193106534532),(548,69823768085953089964859545),(549,136904298897592),(550,77380144799411770892738717),(554,3657659792607537303824182347581469875851567129),(555,9445746394417134690464),(556,1085469776657268776),(557,67708000314171248921018516),(559,68010047175511386971242548),(560,89464532510094128935411720),(561,596757225082654602035285229700),(563,6896603643066257636832965005320244),(565,15385052987366054535204),(566,229251731398676),(567,1126026915469836478),(570,84122438541352),(571,8892344074404870987929),(573,16711860310),(574,67798335378010706176731892876610912300),(578,62129185456145),(579,14362280022),(581,508963389520445525),(582,8412688192238989238404),(583,508963389520486485),(584,3800484193329771479060),(586,15436669071),(587,1076479072627450006),(588,8523368657781697798276),(589,1787965337627672585),(597,229254684647477),(598,1121528812863168564),(599,1753174),(603,8449622214986440482936),(604,846777895284269108),(618,8892375604548789968948),(619,126458870366263),(622,14362288182),(623,132506252337342),(626,72846304058984336837738536),(627,72544035665544439613612189),(628,534855084482230039971581206553),(629,414377899526103069),(632,999917329072046103),(633,1261054628464893969),(634,229253879078937),(635,8892371097099462500392),(636,136904298946775),(637,136904230830135),(640,5192918373956085552022920720220375),(643,193520556793887),(646,86871620378757),(648,981897982155620454),(649,55529498386473),(650,9445768915713873600702),(652,534855083670893083243362443316),(661,1121522215726293032),(662,16711942240),(664,508962289740202052),(668,1085495068847775951),(670,1121528812863168552),(671,116556286296119),(673,37222805972219478282930359483545829516),(674,235299515310100),(676,9150242665829321605160),(677,175929444180009),(681,123709488275606),(684,468408448858767377),(685,193520556744781),(689,193520556679197),(694,7221154383467752410644683575435304),(701,136349642842136),(706,8412152194057900466201),(709,116554742865974),(714,13318932063474063417350),(720,1040448070208987229),(728,1022420481855356980),(730,619039843300095640392799936662),(731,136905372803112),(736,828752501658509364),(738,5756068760269926178840),(742,9150553418602596302968),(745,16644882552),(746,136904835899432),(748,132506789388328),(750,15436906723),(754,128108608659496),(755,32644797613767974040444964),(756,132506789404712),(757,1080992019110461481),(758,8597155632980245651604),(759,968391031161872534),(760,8560320698773867495464),(763,4169428065508529610777),(766,2292174759029517426616637675741204),(767,193520556818461),(768,508966137225355293),(769,15033368672),(770,871594416375427377095166386201),(771,8892362092100639424552),(772,9798992004),(774,1121528812796551208),(775,136905371320360),(779,7674624745369370665000),(783,569517707998579912017085382804),(786,136904230830167),(791,8855477610054709272735),(799,512562792903111433488352452660),(800,8053940326),(801,8449581680390233628820),(803,8486475169637701173382),(805,1040457422299242536),(806,8449581681490282053765),(807,8449577176787116400692),(808,6936804518167793008680),(809,120411020517526),(810,972895731307323527),(813,65289853261297492416692264),(814,65288783381669163501133864),(821,70126183868674899044253736),(822,1085494518957334568),(823,279806488733480985624857493553),(828,131957301805228),(837,55616971023410153370222632),(840,1884281),(842,229261395632213),(844,1585320401323024415),(845,71939609662750368669941926),(853,4685801187111571107971928797364372),(854,1121517267924459716),(915,1823994134176776196),(927,1121523864994226360),(931,247718872306884616),(933,554663032026972182467176505477),(935,4169401036213244305413),(937,229254953082900),(938,1589800907581939737),(947,3514649),(948,123159664394295),(953,3514653),(954,3547421),(956,3514655),(957,1261038133911388167),(964,279793189258058012312113192982),(966,4169234399177667166216),(967,3481897),(969,3547433),(972,3449113),(976,1085469776657268881),(981,4169180355983011160084),(984,3547445),(985,3579082728199984422941),(989,3547447),(994,68916741670855888661094548),(1003,3547457),(1013,3481929),(1024,175925887311889),(1029,130856783405215),(1030,1013430327178879111),(1034,62129185718357),(1036,1589824000480419869),(1038,15033172055),(1041,31433842382079911780335624),(1049,32040113270980227744653337),(1057,3481969),(1063,3449209),(1069,1878056573977665577),(1070,122113314174698170788184105),(1071,1117012568181407864),(1092,12101960385859286278169),(1097,1121518367436087446),(1100,140752388317374),(1114,4169432588352093732872),(1133,136354744418404),(1146,1085491220020134095),(1148,1121514519011123350),(1155,1130504672009945140),(1158,202317723639825),(1166,31433842382078812268707848),(1167,279245718563225617),(1170,12101519022650443505689),(1174,23623114829),(1186,1117015317564457080),(1187,7584055341),(1189,8523368657784918974599),(1191,554662427527168887005170024596),(1194,14906410421716219543593),(1196,116558702321757),(1205,12987985065750416695304),(1211,508962287793610760),(1213,229255758520380),(1216,7969880750134456926341),(1217,120410818732189),(1219,208914457788469),(1220,9150296695275450998807),(1221,20670750773),(1224,1116972980930379896),(1237,2150098843603716459575852614696964),(1260,175925887426591),(1262,2892057),(1268,968389374981496855),(1269,136904768757944),(1275,972895731106570438),(1277,3383607),(1278,2287643984011888607240),(1279,3416445),(1281,62129185759317),(1284,175929444253741),(1286,140753462083795),(1287,544759509646406076895413289100),(1289,176478126571600),(1290,972895731106177177),(1291,10920940892388331929625),(1293,1085494519158989007),(1297,175926021529617),(1298,3121473),(1299,262472003637517751443241058334),(1303,193520556818517),(1304,10920981424784978264089),(1306,3416405),(1308,3514721),(1309,2892097),(1311,2629941),(1318,2287643984011888607252),(1320,55616454474037645878132872),(1321,689132662241542196),(1322,262470492037476332793191841836),(1324,67102393472023290916814995),(1325,508962288934559769),(1326,990910679707459732),(1327,228704928890960),(1329,23958749244),(1331,1603336998385786921),(1333,3416373),(1334,4169428084752130498582),(1337,7637744768020833730696),(1338,454916894853079057),(1340,986407080079646870),(1342,3514709),(1347,136904768757976),(1348,702645110458204181),(1349,436899745416683537),(1350,270242368672964630),(1353,7822108621017824526366),(1355,229254953132117),(1357,50581561843732),(1361,508962288934756377),(1362,2629913),(1366,270246217769017364),(1367,229253878882324),(1368,15348200033265623105584),(1370,9224444012877531635902),(1371,229254953181269),(1373,68010194893611054185111712),(1374,208914793406524),(1375,1153058408905760952),(1377,1121498015665127448),(1380,3449161),(1382,1044962122311327951),(1384,2150128559605231334346751075393563),(1388,1783634381123584046),(1390,66498890031626622660476981),(1392,21475229725),(1395,1121523864859771033),(1396,13577312602189103489072),(1403,1121517267924459668),(1405,3579082725447514112020),(1407,3449129),(1409,3837283092686849622024),(1410,25503309884),(1413,27985150012),(1415,23690182716),(1416,53332488618044),(1420,55531511914549),(1423,3837377681477190942728),(1424,8523409190731657134287),(1427,1013430327178879174),(1428,13134545706772720951337),(1431,229254349103172),(1440,169330495365145),(1442,187472437223449),(1443,53332018634777),(1444,20669964308),(1446,8892344075504718160017),(1447,50583239565337),(1448,131956697047094),(1450,6174523452),(1454,62128917282869),(1455,193521630584924),(1465,59379332587549),(1466,1441214007326711849),(1474,4169401048307872350216),(1475,7969822190145161576581),(1478,3514697),(1479,508960090515537961),(1480,3547417),(1481,186926976696405),(1491,6174449684),(1492,21475344437),(1497,153934379556884),(1498,12101519014403300991001),(1499,1013431976379195542),(1501,25503309916),(1502,15385629518496565330012),(1503,8191196629828961018006),(1508,125350030385206),(1509,123160135065756),(1513,571997517233665424539738456211),(1514,12101573072442370629640),(1515,1121514519011033236),(1518,3837359667078345818120),(1519,1783483730447679532),(1520,154487558414356),(1524,508960090381525012),(1525,14610298737421724516418),(1531,34156139369260889183748144),(1536,10920936392636995239961),(1538,126459138834519),(1540,8117414155484079988869),(1542,18858098736),(1546,186930197864468),(1547,2793753),(1552,21542699068),(1553,153934245339143),(1554,3394583745769534332948),(1559,16107044951),(1565,229252201357332),(1578,12685009052),(1581,1013428677844287638),(1584,176479200387132),(1586,1261037035473543173),(1593,7969952822022145908869),(1597,9445818455308029493410),(1600,2150175607069896720337864199553028),(1602,1445708812404367385),(1607,3394583752915957219336),(1612,1153058408234655928),(1613,14647012062339038109700),(1616,1072087508416986776079123554312),(1617,175929444237353),(1621,229254684647492),(1624,1117018059497611305),(1625,1531277205727518788),(1626,1585320401255964703),(1629,8412688192243149996164),(1630,67103315944335515105501319),(1631,62129185300509),(1632,8449622214436684669076),(1634,16644882519),(1636,15680241424942858838024),(1638,12101532543344930578500),(1646,153934379556886),(1648,193520556744784),(1650,74961555258889419034435704),(1652,9150553421901131186296),(1653,21475319839),(1654,229254953140309),(1658,3837202016899514548232),(1659,120410953269398),(1660,1396146124343336982),(1662,25502244956),(1663,131956831289399),(1666,25502122043),(1668,8301958157964865118341),(1670,544992731194359816),(1672,126458064961591),(1673,21476384830),(1678,108312969494662),(1685,25502253115),(1686,1085495069048881318),(1695,67707889651730002742575252),(1696,1121528813937418453),(1697,72845418376549429549342860),(1704,14362288214),(1706,3394583752918440419345),(1708,67103352950441140932509842),(1709,193520556802065),(1710,1013430327178879126),(1711,12818677820),(1712,154487558414404),(1713,68916815471344631917691028),(1716,46732935421981),(1717,6510067741),(1722,16108011632),(1723,15436906596),(1729,175925014814737),(1730,1153058409375604949),(1736,7674638256168252850309),(1740,1396146123605008409),(1744,1153040266292764879),(1747,193520556818449),(1748,55531511914556),(1752,136904298659993),(1758,65288783381669163501232261),(1761,4169450606599229636625),(1765,34156213156237184021954608),(1767,7969822190145161560199),(1772,1117009266290393141),(1776,136905372770488),(1786,1531279404817883156),(1788,208928684867629),(1789,1531276106215890964),(1796,9445732861074572828822),(1797,25233924209),(1801,1153058959735447774),(1803,118211795476633),(1808,8191327264457945718919),(1810,169330495365149),(1811,3837359667077540093960),(1815,1121518367436087494),(1819,69219231389185426411004063),(1820,126457864577158),(1822,972895731106570390),(1824,131951059804241),(1828,28991782972),(1829,153933305790481),(1830,1753209),(1833,1121518367436087431),(1837,8523395679382683246727),(1838,1121528813937500375),(1839,136904768757975),(1840,972895731106242695),(1841,1153054010657857726),(1842,1130525566757953671),(1848,1013430877135978650),(1851,68010268680583500598075549),(1852,1126026915335233695),(1855,16644751480),(1856,2031830),(1859,13577312602188096593959),(1863,1022438075987951764),(1865,7139670653093488380752794984235052),(1866,977398225181523992),(1868,1121515609998917656),(1869,9150292209824074612856),(1875,1319590975911280644),(1879,132506655170758),(1882,67103352950413652806238343),(1895,10773132750418941878293),(1898,3579091732647842619414),(1900,3837202016899514548249),(1902,1121528813736173783),(1905,1819512527802261548),(1912,131956831232041),(1918,14906410425567597281333),(1921,77380107892385333780930710),(1924,53199193144132843315757192),(1928,15435751478),(1929,15089819494548301324294),(1934,9150287705672744869909),(1940,5829873772402676318229),(1941,508962288934526993),(1945,9150598491985956544632),(1946,9150598490336890331256),(1948,2031703),(1949,4169419074802419204113),(1952,131956831289431),(1954,65289853518005416600772660),(1956,8486186851289075605528),(1959,72544109497576525424853124),(1963,9187559513783263952992),(1966,16643981399),(1970,262463237929012188375112933380),(1971,508939744919584785),(1976,126454038454296),(1980,454910295165706260),(1981,3726679203736405581904),(1983,1121528814003601508),(1986,1117024664285020265),(1988,41210530509533317509903960959219826808),(1990,3726521559055132393513),(1991,1261055727171215367),(1996,3837359667077540290577),(1999,132506655138011),(2000,74959046177398833338679416),(2006,126454038192152),(2008,176478395007061),(2010,702608274738290709),(2011,8486204891529061244949),(2014,8486204919017993052181),(2015,136354877866039),(2027,1031444175731146949),(2029,75263823593770421912248452),(2035,4868335444997579851766179214655632),(2037,1116971880478351369),(2040,12819210398),(2044,1607818055877165076),(2045,72846562295392469364818062),(2046,10201538584),(2048,8486511133003174191143),(2052,508962287391154193),(2054,9187478468785342161058),(2055,175925551816745),(2061,175926021627952),(2064,277330607474187983474303238160),(2066,36059609722020470617676920475280834696),(2067,77380144799411771899355281),(2072,53330005188637),(2073,193520556695583),(2074,25233924137),(2079,136355548889175),(2087,175924612145169),(2091,9150598491986426708088),(2094,15090697706923750776857),(2098,1013428677844287623),(2100,68010194893611054184792209),(2104,860291445160132764),(2118,123709487784083)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751764 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x259c4b2861b0231 0x7942d48fd712da 0xf9c2c185210022 0x2bdc07486ad201a) (w 0x2bdc08e889b001a 0x23ac3108118811f 0x44556889111e2 0x160c04783a10a42)) (q (w 0x3a435683e7201a 0x16b40068af7023a 0x22f2047c00d201a 0x23c2d688b3155a) (w 0xe8457b80e9201a 0x23e2a88565001a 0xf3c085c6cf0b15 0x5c047855d0233))) (q (q (w 0xf3c306810a811f 0x157400b808f0c1a 0x3a1c0768196802f 0x5bc3528ae90096) (w 0x1e644218bd5142e 0x1f4c5358ac915fe 0x328c5c787cf0fa2 0x18dc18d84b10f1a)) (q (w 0x3d92025c0790742 0x16345c88ed518ca 0x4bc52a88210942 0x23e06283bb0782) (w 0xe8404783130545 0x217a085c98f13a6 0xae2097ca1b0392 0x4bc7df41518462)))) (q (q (q (w 0x260c4b7803d138a 0x12c4eb810b11e6 0x14140a089d3131e 0x42e4d088d309a6) (w 0x50611b8ff91651 0x2bdc07480790379 0x1e40a8808e82b3 0x266c4b888e30c52)) (q (w 0x4032047c159079e 0x265a0a8c00d0b5a 0x162c130803d1bc2 0x266c4b8804b0676) (w 0x15540a881630aba 0x1554085808f0aa2 0x5c2ae85650ac2 0x474454404b8aa2))) (q (q (w 0x474464408f9196 0x37c13f4151914e 0x56e2d58e3682b3 0x5040a883f702b1) (w 0x2bdc1f380e9011e 0x441d0900d0d5a 0x12c74c8119001a 0x15942b085550216)) (q (w 0x5c2a885050aba 0x12e19f8820802f 0xa72047c5ad0c5d 0x67427c800f0982) (w 0x140420c410b8a4a 0x44c2cd85cf1b42 0x2ac0d941198e26 0x2efc1b582bf078a))))) (q (q (q (q (w 0x14b2055c00d0412 0x130c0074141802e 0x4408c4151897a 0x504085c10b0a4a) (w 0x45427e41198aa2 0x13040e28e12822b 0x23d414e8715014a 0x15442cd9065022a)) (q (w 0x26ec4d0851f09a6 0x3a08ac0170232 0x82c2038715089a 0x115423081b48283) (w 0x274c03c8637039e 0x1e3c2ab85fb131e 0x219c3d688430fd6 0x2dd41de83b90f62))) (q (q (w 0x275c5a08a6b0f9e 0xf4c0a085d312de 0x166c45881150aa2 0x56608c80171376) (w 0x33a41c48b0508e5 0x30542fc416b801e 0x5ac05582490cee 0x1ebc3d88a7d10ce)) (q (w 0x2b3400780971682 0x22342f285db1e6a 0xe8407f85d31ece 0x5044eb8aa3138a) (w 0x564458859b07a6 0x4644dd81150aa2 0x13d43b04097802e 0x166c5a6888d09e6)))) (q (q (q (w 0x5060e885d28157 0x5ba055c0ab1161 0xf441eb8169062e 0x274c22187cf0ec2) (w 0xe8445880ff131e 0x25c47980ab13ae 0x5c4dd8551022a 0x28fc80d40978232)) (q (w 0x3ad41db80e91692 0xc7c19e8e3900be 0x3c44684c113ae 0x174455d8d5d1e6a) (w 0x149c2ce82b502aa 0x63a02fc00d042a 0x11dc04b40ab810e 0x4642a880171376))) (q (q (w 0x5c2cd89ba822b 0x9e46de41598232 0x79440680bf1d36 0x149c10a85d11e6a) (w 0xb42208a0e82d7 0x3a44e68189017e 0x9e44b78b490d9e 0x223440087cf14d6)) (q (w 0x17c84683a102d6 0x8540ac85d1022a 0x4644dd80970a4e 0x302016c551002e) (w 0x2441a282cf016e 0x20340cf80bf1812 0x3cd426c8e7103ca 0x149c10a85d120d2)))))) (q (q (q (q (q (w 0x133205bd08d08ea 0x27142f285db159a 0x34243678abd139a 0x3a44ff8eb5064e) (w 0xc7c1ea8aad0f9e 0x42341d080b7111a 0x1744016896f077e 0x23cc08a89d702b2)) (q (w 0x25c293821500be 0x5c08c89bb0aa2 0x154c1b084fc805b 0x15a44d084d30a3e) (w 0x234c00b89bb0aa2 0x79204bc119005a 0x23d4260800f1f3e 0x31844e240c1853a))) (q (q (w 0x109c1df8ba9022b 0x385c2e688f312de 0x275c2b489a10aa6 0xe7c04b85270182) (w 0x4644dd802d11a6 0x30a00bc551002e 0x3c22016c4951c72 0x15744cf40978646)) (q (w 0x126c64d816c8187 0x164c2cc80f88233 0x56604285cc81f3 0x5ae2bb856f001d) (w 0x1bc3938ee31df9 0x31c0b7877b026a 0x2e443eb84b115f6 0x2d72063cb5f1042)))) (q (q (q (w 0x26ec4eb8171802e 0xe7c00b8a9a831f 0x65645888d301ee 0x26820cbc46d0ec1) (w 0x260c064419d968e 0x30ec556876111e6 0x5e42df40c98742 0x27fc3ea88210b72)) (q (w 0x5e63b087671722 0x3c67480951a85 0x824012807d0106 0x312012c32f1306) (w 0x9447983bf0b0e 0x24b44468583093e 0x5c6ad85b90b7e 0x3a4587898f13a6))) (q (q (w 0x26ec00b83a10192 0x18a012c9bb033a 0x141c0628beb03b6 0x5e42dc892d0d32) (w 0x654012896e80c7 0xaf2012c8b1031e 0x18dc025407d80f2 0xc6c03e807916be)) (q (w 0x22c44dd802513ae 0x65c0b7404b802e 0x22c407b802500f2 0x5e40b7407d91a6) (w 0x22c44c7801700f2 0x3a041c0251376 0xf46a189c504da 0x2545df896f0f42))))) (q (q (q (q (w 0x223410489830b5a 0xe8466e8a8b0262 0x263c4e9801702f2 0x33ac4aa403d801a) (w 0x4e43eb8727018b 0xe840318cdd1042 0x5c01e88f302f2 0x3ec076898f13a6)) (q (w 0x22c403e808301d2 0xf602580251376 0x268407f8be11765 0x944588017007a) (w 0xf62d48e62804b 0xb4a025c00d057d 0x3463d4063801a 0x20e006844480fb))) (q (q (w 0xd52064c00d0699 0x3422440ed801a 0x3ee006835c81ef 0x2f4a0bcc00d06bd) (w 0x347ed4197801a 0x67e00683c4833b 0x12620d4c00d2019 0x341f141b3801a)) (q (w 0x6de0068200836b 0x54a0d2c00d0349 0x3419e4153801a 0x1560068054837b) (w 0x14a057c00d015d 0x3422c4053801a 0x6c600681b0838f 0x18fa0e4c00d060d)))) (q (q (q (w 0x340f941cf801a 0x36006819883b7 0x2b720cccb4f1341 0x147c26983a1002e) (w 0x5c0cc80250ae6 0xc9a012c1951162 0x1d2c2e64195832e 0x3a54269864703ca)) (q (w 0x253a0cbc50502c6 0x65c32585cd0222 0x14140b18e9509a6 0x65e090864c8223) (w 0x3a542df88191341 0x940b180170a0a 0x45608a89d88333 0x385c4a588f30222))) (q (q (w 0x6643d989a109a6 0x234c1cf8025002e 0x174c4dd89d70962 0x6344e2411192de) (w 0x16ec2c1830d032e 0x1ecc3ea89a11472 0x44418d83d70332 0x9400b84b10ba6)) (q (w 0x26ec469839f13ae 0x33041cb80be8223 0xd0c4d080e9032e 0xeac01285271c4a) (w 0x192c08a88f2831b 0x179403641159c2e 0xf9c1f68663138a 0x4544d084eb16e6))))))) (q (q (q (q (q (q (w 0x275c00b859b017e 0x25bc1cf80250a4e 0x1b646981110ba6 0x1f3c4e28a6b0319) (w 0x23cc1df89d91f1a 0x25bc13c8fbf01ee 0x1b418d839f004a 0x1b64eb88d30222)) (q (w 0x252c09781970329 0x134c28281631d2a 0xe8c2508ad081ef 0x1f3c1e081af0b76) (w 0x11b46b587731472 0x3332088c39f0a8a 0x40c447941158942 0x234c4dd80251c2e))) (q (q (w 0x5040c6c96f1bb2 0x88c4e2419580da 0x186431e80770632 0x174c11081c9111a) (w 0x941cf818d032a 0x6d2036c06d11a6 0x2c420c6c61f09b6 0x26420cac3a10966)) (q (w 0x3120bfc17f07de 0x3161d08b0b0f9e 0x11d40c080e9174d 0x81c0aa85ad01aa) (w 0x65e0368025002e 0x10ac31d80430b29 0x1ed43f383690852 0xf9c1ff86950bbe)))) (q (q (q (w 0xb6c2fc840504ba 0x33dc16f82d9093e 0x19c81280cb138a 0x53c1db8b19010e) (w 0x65444680ab012a 0x71c0258ba701d2 0x81c2d68bbf09ee 0x17ec036898f002e)) (q (w 0x25bc4dd85e90d2e 0x148c4d085d3031e 0x1f3c5d44043804a 0x10c47983bf0956) (w 0x25bc4dd85231342 0xefc5aa4043804a 0x65c033c8f30742 0x10e4b780170086))) (q (q (w 0x25bc021815500cd 0x152a021c025002e 0x12c42df88210fae 0xe471e8ce480cf) (w 0x10a01cca7909a6 0x148c01c406b80d6 0x296201cc15502c6 0x9e40bf85ad050e)) (q (w 0x55403682070ba6 0x2714074888d004a 0x26840358ba71516 0x9400b83a10072) (w 0x63c02189bb00da 0x134c07b80448073 0x1b4012811d0a46 0x9aa022c18f0ba6))))) (q (q (q (q (w 0x263c06284ab102e 0x5c02289a113a6 0xe447980431376 0x10e20a8f328073) (w 0x26842b9811d14b9 0x9401c806d0a4e 0x342405b8fe6808b 0x166c56680bf1e66)) (q (w 0x6f44e285db0bca 0x1b410a85d30a4e 0x5c40a8039004a 0xad2035c04513ae) (w 0x1b4012805f0086 0x28945ba40438ba6 0x34144d5405f8de6 0x27ec4ff82cb06d2))) (q (q (w 0x60c3e687cf0262 0x25bc1df827916ea 0x414079804311e6 0x1140358ba701d2) (w 0x149c4e9898f002e 0x940368039042a 0xbf434d404393ae 0x149c34684150e1e)) (q (w 0x50402140458b36 0xbfc14d406b8072 0x16647108ffb0d36 0x11dc7998685082a) (w 0xe4293804300d6 0x962e9806d004a 0x257a01cc3e717b9 0x267c4cd8971018e)))) (q (q (q (w 0x25b2021c01717d2 0x1484021806b815a 0x67c0574043804a 0x3fc5ae899e80db) (w 0x9429080170086 0x2ae00880308087 0x14b2021c043004a 0x10e01280430a4a)) (q (w 0x26f205bc5d50db9 0x1aa062c6210c56 0x3eb2063c02502e2 0x1ec44c540f38022) (w 0x20e199808281ef 0x4164ca83591be9 0x6da0a0c4fb0049 0x14542ea81ed0a1a))) (q (q (w 0x166c543871308ae 0x440a08553014a 0x357a0a0c02509a6 0x14542ea83a116a2) (w 0x180c2cd8a870e26 0x10c06380110282 0x2d3c4cc4141804a 0x2a1c5a78994829f)) (q (w 0x2a8c4af41718baa 0x5c40a786cf12ca 0xfb405e414f8022 0x228438980b7114e) (w 0x440a788a9114a 0xfb45a284ec816f 0x267c0b880ff1386 0x5c0a080b7115e)))))) (q (q (q (q (q (w 0x10e0638043004a 0x166407c8571001d 0x31e0638602816f 0x1c4c07cc261157d) (w 0x10e0128043018e 0x224c2c183a1020d 0x259c1df8ba8818f 0x199437b88670fae)) (q (w 0x444de88eb0742 0x41e29586cf01ff 0x55c27f8121087d 0x2d4405e80c707ce) (w 0x134c295852912ca 0x14ac25880ff020e 0x446ba8e170176 0x266450189bc818f))) (q (q (w 0x2594501895e81ff 0x14ac00880ff0d9e 0x2f5a063c0c700d6 0xf9c4ca886701ee) (w 0x199405e848b130e 0x31c4d989b91362 0x942958011002e 0x941b88db10086)) (q (w 0x19c4d940bd8086 0x258a063c0110d9e 0x17a033c0c700ce 0x1c4c28a83b70742) (w 0x14a400880670b36 0x10c00880171aea 0x26c2021c0bd004a 0x143447c405f83a6)))) (q (q (q (w 0x7942698cbb1ac6 0x257a033c0110a42 0x38f46b140bd851a 0x326413085b6818f) (w 0x266207bc7111a82 0x1b3c05e40ff968e 0x3dc00880ff0b66 0x5ea05ec0250086)) (q (w 0x41207fc0111dba 0x39744ca89b1168a 0x41607f80f70b6e 0x3fc08280f900bd) (w 0x1c4400b80f7017a 0x9405580250086 0x5cc0bb80c680bf 0x3b7438b8013086a))) (q (q (w 0x2ae269852909f2 0x23ac4de83bf0a25 0x44445e40bd92ce 0x160c22880e9023a) (w 0xf428a800f1ac6 0x216c3e783d1076e 0x25a446e89650742 0x35042db80bd0d9e)) (q (w 0x1c4406b84d31c2e 0x4429481e501be 0x6340aa80bc807b 0x221c0748fb70426) (w 0x26644de837f1ef2 0x14f406f803d0022 0x31e36780bd8a52 0x182422880910a85))))) (q (q (q (q (w 0x32cc0aa81570876 0x29f4001818d022a 0x20a402682130fce 0x3a47da887919da) (w 0x2f243148a67046e 0x35c4b28f7906fe 0x16cc00881e50176 0x2f4294853d01be)) (q (w 0xf4063895f12d2 0x44055817a8007 0x641a388ca807b 0xf44d98999137a) (w 0x14a429e801101be 0xc641db8102809b 0x6444285151192 0x265c4d882210b36))) (q (q (w 0x37c29e8711007a 0x22f2048c0110a52 0x257c4b183470032 0xf402680910d9e) (w 0x14a4008853d0006 0x5c012804300be 0x51425b885e8007 0x660018e80802f)) (q (w 0x369a012c5db0265 0x3e8201ece4b13ba 0xfe426440438102 0x24c1238a73007e) (w 0x118a01fc3290c2e 0x89423d404d87be 0xe00c80110006 0x89200cc6cd090d)))) (q (q (q (w 0x447a0405f8022 0x246366847a8103 0x16ea049c0111ee1 0x123430440ab9476) (w 0x31e0008e4c817b 0x46a840038006 0x3e672d860881ef 0x3a07fc00112c1)) (q (w 0x44d141038b26 0x41e26083fa820b 0x26b2088c0011349 0x6c470941158002) (w 0x1c540b084bb0b3e 0x2c620a80b0823b 0x29a03dc07b0c11 0x181c7eb804b0006))) (q (q (w 0x176c1d78a1b0cda 0x56c07c40a78006 0x1c207cc4d307fa 0x1484038c0030146) (w 0x4ce095864c8243 0xdec5c289e91045 0x18dc18d807904ca 0x13c448e41418962)) (q (w 0x9641be822f0836 0x23c4c441458006 0xa042fa408f951a 0xc12685e5004a) (w 0x25142e68516829f 0x3a54269809f0c9e 0x1b2c3688003090e 0x524536415b8af6)))))))) (q (q (q (q (q (q (q (w 0x7ac08b823a8293 0x4ce001813282c3 0x275c36580a71f7d 0x3efa0b8c6cb014f) (w 0x3fc444c41738d96 0x3f5c13f867901f2 0x53c2f88469075a 0x176c2f28025159a)) (q (w 0x1c640b98003049a 0x26ba012c1710d2e 0x3efa053c6cb014e 0x26bc012859b03ee) (w 0xc05386970d96 0xc0b040258da2 0x2edc6ae80b6814f 0x222428e40f98a3e))) (q (q (w 0x3b6465081310fde 0x223425983191046 0x1d1c47985ad0052 0x9403c82650c52) (w 0x56c0c589bb09a6 0xea2014c0030d96 0x1a0c14386e7156a 0xa44e6812f1d5e)) (q (w 0xc09486cb004a 0x18a014c6cb11a6 0x27340a28395011e 0xdec1bc85830282) (w 0x134c03c81630636 0x9431b815b0252 0x26ec01489d70962 0xc36588d30316)))) (q (q (q (w 0x20840d583028053 0x5b45818b9107ce 0x1c3a047c0030276 0x1a0c14386e70b46) (w 0x17bc479412f825e 0x2e440b680570262 0x2d7c45a8821080a 0x273409789d70c6e)) (q (w 0x9403c85650d9e 0x1b2c4d7802902b6 0x8bc1bc80a68053 0xda43db878f1802) (w 0x9940b184df076e 0x275c1df85f6814f 0x33a40ae88f3014e 0x154c83280a50262))) (q (q (w 0x940ad81630bf6 0x26ec28f813309a6 0x9636589af0052 0x13f440680ed164d) (w 0x27345909057002e 0xa44dd851f004a 0xc36589af09a6 0x1b2407f80178da2)) (q (w 0x394a00bc01712de 0x2ec04f860904fe 0xc0420740258006 0x394c098860907e6) (w 0x190c0b5827f11f2 0x48426981290786 0x5c0998025115e 0x2ac65140298006))))) (q (q (q (q (w 0x6741d385650b06 0xa42698d3f111e 0x22a445288af0962 0x440f280251136) (w 0x5c06f81210266 0x22441df83f2804b 0x35444d88a9115e 0x4c472986090176)) (q (w 0x9427c80f9016e 0x121c099812101be 0x1b4c00884e11d32 0x20c0b54025802e) (w 0xc26983c30602 0x5c29080de8053 0xa40ce8d3e8107 0x1d1c0f288f10b5a))) (q (q (w 0x148426980110282 0x1b4c301807904ca 0x272c27489b28053 0x13a44b640a59de2) (w 0x134c052802912c6 0xa60088ef10a42 0x16c7f8838703bd 0x148438982550dba)) (q (w 0x38bc24980110316 0x182406a80030766 0x13e405b8e53033a 0x48409980830052) (w 0x9423d80170a42 0x127c5ee4025802e 0x135419683e70d6e 0x180a014c0030ce6)))) (q (q (q (w 0x9202dc0030316 0x5e00b8011044a 0x9cc012cffd1161 0xa3c28e40838006) (w 0x8ec1ca803b0d7e 0x1840e382930466 0x256403f81570542 0x14c2ec824d09ca)) (q (w 0x19aa01dc003002e 0x139401d8609010a 0x176412680170b82 0x12bc04180250006) (w 0x6c0e68fbe804b 0x6c4b78003002e 0x960128083002e 0x9c4b782ed1f7d))) (q (q (w 0xc01285b3002e 0xec72689ae8077 0xb8422d8f888077 0xaec304817d0926) (w 0x1b0c0208707142a 0x8a40bc86bd0d82 0x3c0c70482530682 0x16b40aa8301040e)) (q (w 0xc08d89af002e 0x23cc509827c80a7 0x157409688d300a6 0x268445885b30e32) (w 0xc6c4eb84b1002e 0xec063896f13ae 0x2682012cf39004a 0x119a01dc0170aba)))))) (q (q (q (q (q (w 0xc51a89ff1776 0xc104805480a7 0x27ec67c8a5480ab 0xf543af81e719d6) (w 0xefc30280a1196a 0x16e467084790276 0x52c2a44061925a 0x18447980550412)) (q (w 0x127c2c18d5b111a 0x5c4d08ce10b72 0xc4eb803b13a6 0x4041ca80528107) (w 0x27fc6fc905d106a 0x208440b87d71722 0x176412685df0106 0x5c4d089d70076))) (q (q (w 0x37e442e40538006 0x27fc17581091a0a 0x205c01187d71722 0x25402740239042) (w 0xd6a027c20900a2 0x364419a823d03ea 0x13c017860902a6 0x32402a82090296)) (q (w 0x20cc6ad88f3111a 0x33842dc849f0b06 0x274c00b89a10046 0x14c0b183790076) (w 0x31c4b789d701ae 0x1d2017c003004a 0xef416381351766 0xf44570816902de)))) (q (q (q (w 0x72c0ea87cf0ec2 0x3c7400b89a1074e 0x58c06b802f11a6 0x25bc00b89a1004a) (w 0x274c4b780d3018e 0x5c01280c71342 0xbe1128486804b 0x441b18225095d)) (q (w 0xc400180250c92 0x182201dc0250022 0x46c1098dcf06a6 0xec6ba404f8006) (w 0x183a01dc0250022 0x2471c40518006 0x4c402686b70a3a 0xedc76c89fd0616))) (q (q (w 0xdd435c86bf0e16 0x1c440d282530ce6 0x264c3a388e30796 0x1b44314807904ca) (w 0x1b4c00883cf00a2 0x13600180170c92 0x14e0b78c171bf5 0x20cc3a382650c81)) (q (w 0x27fc23e405580f2 0x5941898f130f16 0xedc4fe8cf5027e 0x289c204805300fa) (w 0x127c250858310de 0x33845178d5b0ab6 0x23ac01182650c52 0x1e42ef855d11da))))) (q (q (q (q (w 0x344c12840238006 0x32ac07483b70f9e 0x1ae43608c8f0e16 0x94c26a837507ce) (w 0x15401181a50b5a 0x37c38885330a0a 0x1342ae805100f2 0x58c36980110b66)) (q (w 0x35c00180170c92 0x92011c0250076 0x21e2026c0030c1e 0x135401483e71c4e) (w 0x37c3888533034a 0x1e4314883311ba 0x25a44b3858b009a 0x5c324802312be))) (q (q (w 0x9400885b301ae 0x8e001803b02c6 0x8e011806b0049 0x9436980170a7d) (w 0x72c07482fa8053 0x12c42df8817177a 0x93405185d50077 0xc2ae8023004a)) (q (w 0x3641b28282809b 0x1e4c51a83d5029a 0x208440b86570fae 0xc6c25885bf17ee) (w 0x3bc4001855d128e 0x13400885df0d2e 0xa60148023004a 0x16b41998e650831)))) (q (q (q (w 0xe5428c837c809b 0x205c51a8b931622 0x2b0c4af858b0b7e 0x9429484b1002e) (w 0xc01480231136 0x943698011005e 0x14e05089d880a3 0xf541788d050555)) (q (w 0x19fc3eb8b9113fe 0x33846e58821102e 0x15744a386230636 0x17542c5803a80ab) (w 0x8c012824d0146 0xc014801712be 0x25a44b384b100aa 0x35c00b802912be))) (q (q (w 0x14401180250022 0x9601389a08047 0x8ca014c0030451 0xc11d403b8006) (w 0x156001823c80a3 0x94203ac0030489 0xc12c407d8006 0x29600181288107)) (q (w 0x45a053c003021d 0xc08f40ab8006 0x366001812a816f 0xa2206fc00304f5) (w 0xc14840ed8006 0x406001829281f3 0x95a084c00304a5 0xc168410f8006))))))) (q (q (q (q (q (q (w 0x47e0018a52822f 0x18a090c0031585 0xc07040638006 0x4a600182f481c3) (w 0xc02095c00305f1 0xc483412f8006 0x4d600183048267 0x1612003c003000d)) (q (w 0xc198413f8006 0x51600183348283 0xd2a0a5c003066d 0xc064414d8006) (w 0x53e001834e8193 0xd6a0a9c00306a1 0xc07d415b8006 0x586001818a81f7))) (q (q (w 0xd9a0b2c00306c5 0xc7a241718006 0x4f6001813c82ef 0xdba0bcc00306d9) (w 0xc1cd417d8006 0x62e001838282ff 0x38a0c6c0030671 0xc1d840e38006)) (q (w 0xd60018034831f 0x48a08dc0030235 0xc04e41238006 0x6560018376813b) (w 0x28a046c0030119 0xc12640a38006 0x6660018272832f 0x16c20d5c0030971)))) (q (q (q (w 0xc12541af8006 0x10600180408363 0x12b20dac0030459 0xc11a41b78006) (w 0x7260018650837b 0xcaa0e5c00308bd 0xc76741d38006 0x78e001865a83bf)) (q (w 0x76a0e7c003039d 0xc11541db8006 0x73600181cc83cf 0x7da002c0030009) (w 0xc11f41e98006 0x496001812483d7 0x27a006c0030019 0xfa403d40038006))) (q (q (w 0x26ea03dc11b0302 0x5c4d98011004e 0x47204fc6cf0046 0xfac76e89cd0c7a) (w 0x476063809f0d9e 0x30241568103017d 0x40e834811b0a4e 0x60600b81990399)) (q (w 0x272c008802713ad 0x47600b86cf023a 0x23ca0e6c74711cd 0x149403841f38e8e) (w 0x6543618e5a80e3 0x258201dc0830076 0x3b7401541958d9a 0x258c013896f0022))))) (q (q (q (q (w 0x8c00b811d12da 0x7d608289ba823b 0x60a0fbc027135d 0x46c10a81cb02b2) (w 0x3efa0acc1990a4e 0x47434b88b10302 0x25c07d4181818e 0xb340a880950196)) (q (w 0x7c40a340958416 0x2540658ce901f6 0x4bc2cd82cd02a2 0x36a04ac3d30416) (w 0xb5c7f8815d0b6a 0xcc1e984d90dce 0x2a433c800b0012 0x17d456684691e9e))) (q (q (w 0x3efc2ed85e50be6 0x166c0cb811d0d2e 0x5c0c08163135e 0x2e01180c703ea) (w 0x47406b8569003d 0x9478e88d313a6 0x2c00fc163002e 0x2e36880c70302)) (q (w 0x28c4f5802309f6 0x7d2005c00b0baa 0x149c0814033903a 0x17ec7df40978432) (w 0x13c06f80968153 0x13642e886c5099a 0x71402285110436 0x149c05f8009211a)))) (q (q (q (w 0x39da04bc2150b36 0x25c684817d08ca 0x166c29380bf0bb6 0x1f41c281a2812f) (w 0x83c02486c3016a 0x35a44798a1502aa 0x2dc087809711a6 0x2a44e680bf0012)) (q (w 0x1a5c29380c70b36 0xcc00b8025023a 0x22c2024c00b0046 0x1240fb4097804e) (w 0x1263688017012e 0x1b6084810f00d9 0x15a04bc01b1375 0x474054c267154a))) (q (q (w 0x31c479800b00f2 0x1af40a240b58092 0xa41e38e79015e 0x1b401d402980c6) (w 0x39e407d40298052 0x33a40a280550d7a 0x82c0b983790052 0x166c02481630016)) (q (w 0x47434b8097018e 0x7c05a80170046 0x7e1f580c70092 0x7c04f803501e5) (w 0x15fc0dc86088053 0x13406a819f0116 0x1b3c05488ea8077 0x86c03c84570416)))))) (q (q (q (q (q (w 0x1a5c38985250022 0x4ec3c440498216 0x1361e788e304ca 0xc6c3d587471e51) (w 0x23aa036c07902c6 0x1b41328fbd184a 0x58c3698011009a 0x12418d810b0aa2)) (q (w 0xa472f805d076e 0x474005801f013e 0x5c024803b002e 0xa429280110016) (w 0x47434b81130e26 0x397c02e859b0216 0x2e1f5801f013e 0x25ba00fc0790151))) (q (q (w 0x258c00b8071004e 0x25ba014c0230016 0x5c44d801b006a 0x2c4b1811d0d2e) (w 0x125c506401b8046 0x2a24098821b18b6 0x166c0b1816f02da 0x145418d83b7181a)) (q (w 0x25bc29287130216 0x141434b80ff0b36 0x5c4af802312c6 0xa40058079023a) (w 0x3fa00bc5fb0036 0x259c008896f0a0a 0xaa00bc00b002e 0x5c26e896f0022)))) (q (q (q (w 0x17c4b7400b8016 0x7240e18188802f 0x48c2698cbb02fe 0x6e005814d0a46) (w 0x148c0aa89811975 0x2c26981230252 0x2ac06c86088047 0x3640d880508053)) (q (w 0xee0cc801a8057 0x12a024c55f14e9 0x504041838b036a 0x1360e48609014e) (w 0x270a02ec3a71b51 0x2c4df899701a6 0x6a45e583b280db 0x22e09f8fac80e3))) (q (q (w 0x32ea04bc12b04b5 0x2c46d409f8d86 0x48c0c586aa814f 0x2a6005852709a6) (w 0x2260c38b870111 0x664107815502a6 0x4d46ac40ab8a4e 0x15a057c00b09a6)) (q (w 0xfb464740b59ac2 0x10ec2528924817f 0x1f4409c8f131592 0x22345118073123e) (w 0x15442ab8567204e 0xfb46aa4073931e 0x3c742b480be8197 0x2fe46981631342))))) (q (q (q (q (w 0x25e005809700a1 0x1972069c00b1aed 0x54c04485cd016e 0x28c0cc88b0816f) (w 0x37e2fd869081ab 0x6640b881c9013d 0x37c20940ff8016 0x5340f2857c81bf)) (q (w 0x40e74a80030076 0x4261cc83b907a1 0x5d401f869301f5 0x1465e870d0c12) (w 0x16b405282cd0412 0x17ec6624005825e 0x43e0008e80807f 0x19b426d80e70095))) (q (q (w 0x6bc2e68609036a 0x26bc02081c90106 0x106458811b01aa 0x205c0438d5b1119) (w 0x1040318b2f064a 0x6c1e785a107da 0xcc45880d5138a 0x37c4e689af03a2)) (q (w 0xfd410f401b8016 0x32ec4a580b71a3a 0x3a54094812303c6 0x17a406a802309a6) (w 0x2c45889af03a2 0x9c41c0804c8083 0x74c14f804b0326 0x160c043832f064a)))) (q (q (q (w 0x205c6ad85b9111a 0x1041e783ed165e 0xcc00d88d30aca 0x27344e285e903a2) (w 0x22c406a89af01be 0x404838401b8016 0x2514099802b08de 0xc09180ff1976)) (q (w 0x8c01d84d31d2a 0x2c45880d5135e 0x168455b8a5e8007 0xf3c4eb84b1138a) (w 0x2c06f89cd0036 0x37c4e685b30006 0xe9c79d4003821e 0x23cc2b4888d077e))) (q (q (w 0x2ac1e788d303d6 0x7d405481590b36 0x22c400d89d70006 0x37c4e6896f138a) (w 0xe005810f135e 0x360c08483151d25 0x1d9c5c887d51042 0xf472585870b1a)) (q (w 0x344003401b8276 0x1de4037806903ba 0xb9c3dc81f3149a 0x9f41d2902119f2) (w 0xefc09d83d10212 0x274c4b788f30036 0x3472011c0d7021e 0x5ac747841b019a))))))))) (q (q (q (q (q (q (q (w 0x184469680db000e 0x97461180650172 0xda40b480570042 0x1f343e889fb0f32) (w 0x6c446832f0046 0x35c479813b077e 0x17a434b896f13a6 0x2940d384e10d06)) (q (w 0x27344d781d103ea 0x8600180df021e 0x1b0433a8acd001d 0x6c404c807d05c6) (w 0x182407d8063038e 0x4bc72d84f71016 0x29401085ad1306 0x37c4e686830bd2))) (q (q (w 0x8608789af09a6 0x2e444ff811915b1 0x208440b830f0fae 0x356c09680f501d6) (w 0x8e2b284b30552 0x4241eb83bd2041 0x289a015c3a707a2 0x17fc2b185bf0942)) (q (w 0x1f544ff8a3903de 0xb04011802b0f9e 0x16b427b880b0096 0x15941d3903111e6) (w 0x274c06b802111a6 0x1a0c001869712de 0x27344d781d103ea 0x4082010c0df021e)))) (q (q (q (w 0x208413e87bb19f2 0x28400d8399074a 0x6e09d805300c2 0x146c28b86530161) (w 0x11bc17181db0cea 0x3ec0e381e70132 0x13dc40581b100c6 0x6c47985ad0366)) (q (w 0x25bc4e980d70a6e 0xc1e7869702c6 0x7440fa80210b42 0x26bc06f89cd0d06) (w 0xb1c015401b821e 0x321401181d507ae 0x6c4698f1d074e 0x7440fa8021079e))) (q (q (w 0x25bc4e980d70d2e 0x43c4d780df139a 0x1d5200dc00302c6 0x282418881e104d2) (w 0x861df810904fa 0x10e449690330cdd 0x210c51c8d2b055e 0x1f3c3e987d513fe)) (q (w 0x12c404780690042 0xf9c09e40218cca 0x22347f58dc312ee 0x23cc2d68e5b000a) (w 0x3e1438c86650042 0x35c269816103ea 0x27344b789c513a6 0x275c00189af01be))))) (q (q (q (q (w 0x16005810f0036 0x6c4eb8a031389 0x37c0878005079e 0x59c40a40218016) (w 0x3bc24d40238622 0x128c1088b030ea6 0x28241888bdf0046 0xfb4332810904fa)) (q (w 0x3a9a011c3bf0276 0x3f407781df1846 0x11ac3cc8d99074a 0x1f444fd897b0ea6) (w 0x23cc01187cd0f9e 0x3e14795888d012a 0x141e7802103ea 0x25bc4e289d301ae))) (q (q (w 0x275c00189af01be 0x16005810f0036 0x234c1d381d91389 0x296c1e740218016) (w 0x840fa859b03d2 0x6c4eb800511a6 0x27344e289af0006 0x1b4400580df021e)) (q (w 0x2942001c10f12de 0x187458f40058236 0x861d382848037 0x47a011c52f0309) (w 0x3a640c281031a22 0x36c43698011090e 0x230a015c0030146 0x52408688e3000a)))) (q (q (q (w 0x257c4cc899f132e 0x140918022800b 0xa54008802b0c4a 0x2c00180a31b62) (w 0x440818486800b 0x17c0518db10da6 0x66c43f40238006 0x444cc80e3037e)) (q (w 0x1a2a015c00b132e 0x315410f83b504ee 0x62402881010056 0x18240c681c90362) (w 0x3a6405d815702aa 0x36c43698011090e 0xa540028023133e 0x297a015c0030146))) (q (q (w 0x2324258855d155e 0xee00589c31362 0x1dd4106801511e1 0xe9c1428e491116) (w 0x39402481f90922 0x3d5c4e780c311a2 0x561f680030146 0x19945018021118d)) (q (w 0x59430c80d7002a 0x121c074811b0076 0x28c14a8db10da6 0x280c4d940158006) (w 0x46c01d80151396 0x2ec044818501d2 0x1b4c00884870a52 0xc0518db1052a)))))) (q (q (q (q (q (w 0x301200ac0050046 0x280c7a040218016 0x1400a86250042 0x28c6d882950022) (w 0x73c04d40058006 0x5e40ed820709ce 0x14c408683e71186 0x29b44718a930362)) (q (w 0x267c4ca8997081a 0xa54008802b1332 0x8c00180a31b62 0x5600580050262) (w 0x15b2010c06b0005 0x280c33289b314c6 0x7241ca802101a6 0x59405d81570c12))) (q (q (w 0x28c6d882950022 0xbc00a80050006 0x1600186d30022 0x267c4cb848510fd) (w 0x6c4e540158016 0x22d200dc00b1386 0x280c06289bd081a 0x390400a855d0036)) (q (w 0x6ac243841d072a 0x6f4304816515ce 0x194042807f010e 0x1b4c0088db1000a) (w 0x2c00180a3052a 0x34fc0e78d62800b 0x79403385ed1976 0x3a6400ac4d30e7e)))) (q (q (q (w 0x22843698011090e 0x4445486cd0016 0x6e00180a3000a 0x229400d80a50b89) (w 0x28c14a88af1142 0x2c00288a70006 0xc05188a10896 0xa9400c401b800a)) (q (w 0x22bc00d848f114a 0xa5400288a9114e 0xc05186d30022 0x148400a40058016) (w 0x344200ac00b0022 0x23a200cc95f0022 0x5a4185813b0872 0x3e45c88843052e))) (q (q (w 0x16f436288211036 0x19542c185ad0df6 0xa406c819d1cc2 0x3264290801501d2) (w 0x16cc0b185dd09a6 0x2b42588011018a 0xc0518005052a 0x65200dc3eb0016)) (q (w 0x43445e80a5002a 0x6c4b2896712da 0x140b180110b66 0x2c00180a3052a) (w 0x4422584d6802b 0x28c00a844b12c6 0x5600180190006 0x13840368a0319fd))))) (q (q (q (q (w 0x2594501896c8033 0x28c00882950032 0x2c00a80050006 0x4415284d6800b) (w 0xfac00180050146 0x258c1528194802b 0x44002801512ce 0x4fa001c0030146)) (q (w 0x1600580030da2 0x16200ac6c9027d 0xa00cc2090192 0x5dc01c401ba01e) (w 0x121c74a84d30252 0x8600184b300ee 0x82011c52f036d 0xcc44689cd007e))) (q (q (w 0xc01189c50c62 0x3a5402340218016 0x25bc01086d1090e 0x8600580a50046) (w 0xefc2ac80111e91 0x2244458886b0c62 0xc01088a71136 0xe3c01640218016)) (q (w 0x31cc01b815713ee 0x4d403d8cbb0f8a 0x121c74a84d30252 0x8c109896f0da2) (w 0x860058021014a 0x226c458806707d5 0x8600580a50042 0x25bc479903111a5)))) (q (q (q (w 0x8601080230066 0xae44d80f31161 0x385c73f40218042 0x16b403840238046) (w 0x84011802a805b 0x27c04b4021818e 0x812011c0030016 0x3ec03a80b30376)) (q (w 0x57c2d7819f02b6 0x2404e812700aa 0x4d405283a90046 0x3e3c64040098016) (w 0x4fc4b58cfd0b72 0x28e45c6884d13fe 0x18e468680cf10aa 0x40d442b8b9102da))) (q (q (w 0xae005800300f2 0xac4b181430209 0x8c00e809d0aa2 0x2e44686816d01d2) (w 0x40d429a837910ae 0x58c36980010c72 0x600180d700f2 0x2c0018f5d027d)) (q (w 0x440028f10803b 0xc005813f003a 0x7340089000800b 0x1e400289631376) (w 0xde400440058006 0x141402f80030a6a 0x2c0018163027e 0x8400080050c06))))))) (q (q (q (q (q (q (w 0x8400080048013 0xc79c813e800b 0x2c09f805f0016 0xb43b4401d8006) (w 0x1400e89631376 0x601080010012 0x164af80270a7d 0x442f540018002)) (q (w 0x45474a89d701c2 0x30bc001800b115e 0x26e44cf80150013 0x5600580030002) (w 0x4fc00a808113ad 0x44dc899f0012 0x372000c00b0006 0x3c429c850d031e))) (q (q (w 0x2f4158800f03da 0x41942b8856b0052 0x134c2a980c10026 0x1c5407b84871d2a) (w 0x2282004c00b0006 0x393200ac025006a 0x3a0200ec0090a0a 0x22c2010c505006a)) (q (w 0x2400e80210126 0xac2004c001002a 0x4c057857103da 0x154c28f859b0182) (w 0x4e0b184af0e2a 0x31c00986d1002d 0x260008009000a 0x4438985eb1b09)))) (q (q (q (w 0x452009c0030016 0x267c00989d7207e 0x26f2000c0010012 0x32c431686230022) (w 0x2712004c00b0006 0x7d200bc00b0222 0x76001800b027e 0x1d3c0d6898f000d)) (q (w 0x5bc5af86c9026e 0x206c6518f8f02da 0xc6c66487d30eca 0x75c00180790002) (w 0x1e00e8505014e 0x26bc13e8e1711e5 0x213c70588b112de 0x10e442488410fae))) (q (q (w 0x12c418d8009002e 0x479c80030066 0x17ac0a780308013 0x434b80090022) (w 0x1c004c00b0006 0xc112813e800f 0x16c46340218016 0x258c3688cbf1346)) (q (w 0x1b4c00880211362 0x24003800b0006 0x234a002c0050002 0x31c4d78161197e) (w 0x479c8003002e 0x52003c025000a 0x1400086970026 0x1a5c0094009800e))))) (q (q (q (q (w 0x1472f8190802b 0x1a5c00380110bd6 0x2c00180090002 0x1c0028001002a) (w 0x141400981fa8013 0x1a5c00280070012 0x1627080018002 0x78452a8a97102d)) (q (w 0x15742088ceb0036 0xa003c0030002 0x12847bd40099f32 0x407280070b1a) (w 0x274c0b985a11f62 0x401389c5131e 0x62003c00b000a 0x46c013800d0086))) (q (q (w 0x24446400d800a 0x23cc097855d001a 0x271431883ed000e 0x1400080271162) (w 0x172003c0030016 0x25bc00388d30abe 0x2c0008027138a 0x2adc5584007800a)) (q (w 0xc00084b10c62 0x271400389d70636 0x140018027135e 0x9c4dd801d0016) (w 0x9c4b786d1000a 0x41c2eb4007800a 0x2629382150722 0x274c1df80730169)))) (q (q (q (w 0x403c89c507da 0x372006c00b0006 0x14e46748a0d086e 0x113400780550d12) (w 0x3447983d3034a 0x166c00488b106f2 0x9c4b780070e2a 0x26002800b0006)) (q (w 0x8844588079017d 0x15a4610904f111a 0x271400488d3074e 0xc0028007004e) (w 0x112004c00b0002 0x4944e6821b038a 0x8bc07681170bce 0x3ad41ff85cd07b2))) (q (q (w 0x46c027823900f6 0x19942cd908d0a4e 0x85c01389c513ae 0x36002800b0006) (w 0x2234006801f1161 0xc6c4e283bf2012 0x14001802713ae 0x10b4420400f8016)) (q (w 0x101403b890d096a 0x149c0068417111a 0xc6c4e2863107da 0x14001802713ae) (w 0xf72006c0010016 0x28c45da826304ca 0x234108878b0fce 0x3445883790bfa)))))) (q (q (q (q (w 0x274c4b7800f11e6 0x141431883ed131e 0x275c00386650636 0x401389c50012) (w 0x1e002800b0006 0x275c4e286650c01 0x9c00388d30012 0x2c00280030002)) (q (w 0x4fc0bd40059d02 0x1c440a580110062 0x1400580030a0a 0x442f58164800f) (w 0x2c0018007000a 0x1414008808a800f 0x4426b800b0006 0x258c09f889a8013))) (q (q (w 0x12006c0030016 0x1414003800d0012 0x1d1c0d088e8800f 0x99403c8559110a) (w 0xd44b288a71efe 0xc00586190e26 0x85c06588868013 0xfb403c81c11196)) (q (w 0xc00080111152 0x85c0658878801b 0x2f2403c81c1117a 0x2400686cf0242) (w 0xa9472f8551006a 0xedc085839d0b92 0x1c4c2cd80110a2a 0x2c00180010a4a)))) (q (q (w 0x442f58005000e 0xc00280071cbe 0xe1f580018016 0x259c00280010121) (w 0x280110006 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h16 h28 h32 h36 h44 h58 h59 h62 h64 h91 h100 h122 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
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
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751764 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R u1 Z3 1),(R u1 Z3 1)⟩,Z774,(R Z1760 u100 100),Z2623⟩,⟨⟨Z178,Z3908,Z178,Z178⟩,(R Z1010 u28 28),(R u37 Z1970 37),(R Z2832 u63 63)⟩,⟨⟨Z476,Z3989,Z476,Z476⟩,(R u85 Z1168 85),(R Z2168 u122 122),(R u127 Z3251 127)⟩,⟨⟨Z613,Z4089,Z613,Z613⟩,(R u85 Z1475 85),(R Z2381 u126 126),Z3495⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,(R u1 Z37 1),(R u1 Z37 1)⟩,Z830,(R u36 Z1825 36),(R u36 Z2653 36)⟩,⟨⟨Z300,Z3929,Z300,Z300⟩,Z1041,(R u36 Z2016 36),(R Z2883 u64 64)⟩,⟨⟨Z500,Z4009,Z500,Z500⟩,Z1205,Z2252,Z3321⟩,⟨⟨(R Z668 u69 69),Z4121,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u62 (R u32 Z1513 32) 62),(R u127 Z2418 127),Z3540⟩⟩,⟨⟨⟨Z88,Z3828,Z88,Z88⟩,Z906,(R u101 Z1891 101),Z2677⟩,⟨⟨Z400,Z3948,Z400,Z400⟩,Z1076,Z2051,(R u121 Z2943 121)⟩,⟨⟨Z521,Z4031,Z521,Z521⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u101 Z2310 101),Z3373⟩,⟨⟨Z712,Z4143,Z712,Z712⟩,(R u32 Z1561 32),Z2472,Z3596⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R u65 Z130 65),(R u65 Z130 65)⟩,Z942,(R u101 Z1932 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z447 65),Z3968,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1112 85),Z2117,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z564 u91 91),(R Z4055 u91 91),(R Z564 u91 91),(R Z564 u91 91)⟩,(R Z1340 u122 122),(R u62 Z2343 62),Z3433⟩,⟨(R Z748 u16 16),(R u101 (R u65 Z1698 65) 101),Z2554,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R u65 Z19 65),(R u65 Z19 65)⟩,Z805,(R u36 Z1771 36),Z2633⟩,⟨⟨(R Z191 u100 100),Z3913,(R Z191 u100 100),(R Z191 u100 100)⟩,(R Z1015 u28 28),(R u101 Z1985 101),(R u127 Z2840 127)⟩,⟨⟨Z481,Z3995,Z481,Z481⟩,Z1180,(R (R Z2192 u41 41) u44 44),(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨Z617,Z4093,Z617,Z617⟩,(R u85 Z1484 85),Z2387,Z3508⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3782,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R u65 Z868 65) 85),(R (R u36 Z1839 36) u44 44),(R u36 Z2657 36)⟩,⟨⟨Z333,Z3933,Z333,Z333⟩,(R u21 Z1057 21),(R u36 Z2022 36),Z2893⟩,⟨⟨Z504,Z4017,Z504,Z504⟩,Z1220,Z2259,Z3326⟩,⟨⟨Z678,Z4127,Z678,Z678⟩,(R u62 Z1518 62),(R u127 Z2425 127),Z3564⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3832,(R u1 Z102 1),(R u1 Z102 1)⟩,Z922,(R u101 Z1896 101),Z2684⟩,⟨⟨Z404,Z3953,Z404,Z404⟩,(R u21 Z1080 21),(R Z2058 u100 100),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z531,Z4039,Z531,Z531⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2317 101),Z3384⟩,⟨⟨Z720,Z4149,Z720,Z720⟩,(R (R Z1600 u91 91) u96 96),Z2476,Z3612⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3881,(R u36 Z150 36),(R u36 Z150 36)⟩,Z959,(R u101 Z1937 101),(R u62 Z2768 62)⟩,⟨⟨Z459,Z3973,Z459,Z459⟩,(R u21 Z1131 21),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z4059 u91 91),(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R (R Z1362 u25 25) u28 28),(R u62 Z2348 62),Z3439⟩,⟨Z754,(R u36 Z1723 36),(R (R Z2565 u49 49) u58 58),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3754,(R u65 Z25 65),(R u65 Z25 65)⟩,Z812,(R u36 Z1775 36),(R Z2642 u123 123)⟩,⟨⟨Z284,Z3919,Z284,Z284⟩,Z1026,(R u101 Z1995 101),Z2851⟩,⟨⟨Z489,Z3999,Z489,Z489⟩,(R u32 Z1191 32),Z2211,(R u127 Z3295 127)⟩,⟨⟨(R Z639 u5 5),Z4098,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u85 Z1493 85),(R Z2408 u63 63),Z3514⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,Z894,(R (R u36 Z1843 36) u44 44),(R u36 Z2663 36)⟩,⟨⟨Z344,Z3937,Z344,Z344⟩,(R u85 Z1062 85),(R u36 Z2028 36),Z2908⟩,⟨⟨Z512,Z4023,Z512,Z512⟩,(R Z1230 u96 96),Z2268,Z3333⟩,⟨⟨(R Z697 u16 16),Z4133,(R Z697 u16 16),(R Z697 u16 16)⟩,(R (R Z1548 u96 96) u126 126),Z2430,Z3570⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,Z926,Z1905,(R Z2696 u100 100)⟩,⟨⟨(R u1 Z411 1),Z3957,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1103 85),(R Z2063 u100 100),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z542,Z4043,Z542,Z542⟩,Z1322,Z2329,Z3415⟩,⟨⟨Z724,Z4155,Z724,Z724⟩,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2483,Z3616⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3898,(R u36 Z157 36),(R u36 Z157 36)⟩,Z972,(R u101 Z1941 101),Z2791⟩,⟨⟨Z465,Z3977,Z465,Z465⟩,(R u21 Z1142 21),Z2145,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z594,Z4081,Z594,Z594⟩,Z1440,Z2366,Z3454⟩,⟨Z761,(R u36 Z1728 36),(R Z2588 u122 122),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,Z821,Z1810,Z2647⟩,⟨⟨Z290,Z3923,Z290,Z290⟩,Z1037,(R u101 Z1999 101),Z2860⟩,⟨⟨Z496,Z4003,Z496,Z496⟩,(R u32 Z1199 32),(R Z2220 u123 123),(R (R Z3316 u96 96) u126 126)⟩,⟨⟨Z648,Z4117,Z648,Z648⟩,(R u62 (R u32 Z1504 32) 62),Z2413,Z3521⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3822,(R u65 Z69 65),(R u65 Z69 65)⟩,Z899,(R u37 Z1880 37),(R u36 Z2667 36)⟩,⟨⟨(R Z374 u16 16),Z3943,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u85 Z1068 85),Z2035,(R u121 Z2939 121)⟩,⟨⟨Z517,Z4027,Z517,Z517⟩,(R u121 Z1280 121),Z2276,Z3338⟩,⟨⟨Z706,Z4137,Z706,Z706⟩,(R u32 Z1554 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3578⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,Z930,(R u37 Z1910 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z440 65),Z3963,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1107 85),(R u121 Z2102 121),Z3096⟩,⟨⟨Z551,Z4047,Z551,Z551⟩,(R Z1336 u122 122),(R u62 Z2339 62),Z3424⟩,⟨Z742,Z1659,Z2487,Z3620⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z3902 u91 91),(R u36 Z161 36),(R u36 Z161 36)⟩,Z989,(R u37 Z1960 37),(R Z2803 u126 126)⟩,⟨⟨Z472,Z3983,Z472,Z472⟩,(R u85 Z1157 85),Z2158,(R u127 Z3239 127)⟩,⟨⟨Z607,Z4085,Z607,Z607⟩,(R (R Z1445 u91 91) u96 96),(R Z2376 u126 126),Z3465⟩,⟨Z768,Z1756,(R Z2593 u122 122),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,(R u1 Z6 1),(R u1 Z6 1)⟩,Z775,(R Z1761 u100 100),Z2626⟩,⟨⟨Z179,Z3909,Z179,Z179⟩,(R Z1011 u28 28),(R u37 Z1972 37),(R u127 Z2837 127)⟩,⟨⟨Z478,Z3990,Z478,Z478⟩,(R u85 Z1169 85),(R Z2169 u122 122),(R u127 Z3252 127)⟩,⟨⟨Z614,Z4090,Z614,Z614⟩,(R u85 Z1478 85),Z2382,Z3500⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R u1 Z836 1) 21),(R u36 Z1831 36),Z2654⟩,⟨⟨Z320,Z3930,Z320,Z320⟩,(R u21 Z1044 21),(R u36 Z2017 36),(R Z2884 u64 64)⟩,⟨⟨Z501,Z4010,Z501,Z501⟩,Z1214,Z2253,Z3322⟩,⟨⟨(R Z669 u69 69),Z4124,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u32 Z1514 32),(R u127 Z2420 127),Z3545⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3829,(R u1 Z90 1),(R u1 Z90 1)⟩,Z908,(R u101 Z1892 101),Z2678⟩,⟨⟨Z401,Z3950,Z401,Z401⟩,(R u21 Z1077 21),Z2052,(R u121 Z2944 121)⟩,⟨⟨Z522,(R Z4034 u91 91),Z522,Z522⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u101 Z2311 101),Z3375⟩,⟨⟨Z713,Z4144,Z713,Z713⟩,(R Z1579 u63 63),Z2473,Z3608⟩⟩,⟨⟨⟨Z139,Z3877,Z139,Z139⟩,Z944,(R u101 Z1933 101),Z2753⟩,⟨⟨(R u65 Z449 65),Z3970,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1128,Z2135,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z565,(R Z4056 u91 91),Z565,Z565⟩,Z1358,Z2344,Z3434⟩,⟨(R Z749 u16 16),(R u101 (R u65 Z1703 65) 101),Z2560,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,Z807,(R u36 Z1772 36),Z2636⟩,⟨⟨(R Z270 u5 5),Z3914,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1017,(R u101 Z1986 101),(R u127 Z2841 127)⟩,⟨⟨Z484,Z3996,Z484,Z484⟩,Z1182,Z2198,(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨Z618,Z4095,Z618,Z618⟩,(R u85 Z1487 85),Z2389,Z3509⟩⟩,⟨⟨⟨Z61,Z3783,Z61,Z61⟩,(R u85 (R u65 Z873 65) 85),(R (R u36 Z1840 36) u44 44),(R u36 Z2659 36)⟩,⟨⟨Z334,Z3934,Z334,Z334⟩,(R u21 (R Z1059 u5 5) 21),(R u36 Z2023 36),Z2900⟩,⟨⟨Z505,(R Z4018 u91 91),Z505,Z505⟩,Z1221,Z2261,Z3327⟩,⟨⟨Z681,Z4128,Z681,Z681⟩,(R u62 Z1519 62),Z2426,Z3566⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R u1 Z103 1),(R u1 Z103 1)⟩,Z923,(R u101 Z1898 101),Z2686⟩,⟨⟨Z405,Z3954,Z405,Z405⟩,(R u21 Z1083 21),(R Z2059 u100 100),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z534,Z4040,Z534,Z534⟩,Z1315,(R u101 Z2320 101),Z3397⟩,⟨⟨Z721,Z4150,Z721,Z721⟩,(R u32 Z1608 32),Z2477,Z3613⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3895,(R u36 Z151 36),(R u36 Z151 36)⟩,Z962,(R u101 Z1938 101),(R u62 Z2770 62)⟩,⟨⟨Z460,Z3974,Z460,Z460⟩,(R u21 Z1132 21),(R (R Z2142 u41 41) u58 58),(R u121 Z3150 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4060 u91 91),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1434,Z2356,Z3445⟩,⟨Z755,(R u36 Z1724 36),(R Z2567 u58 58),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,Z814,Z1791,(R Z2644 u123 123)⟩,⟨⟨Z285,Z3920,Z285,Z285⟩,Z1029,(R u101 Z1996 101),(R u127 Z2852 127)⟩,⟨⟨Z491,Z4000,Z491,Z491⟩,(R u32 Z1193 32),Z2214,(R u127 Z3296 127)⟩,⟨⟨(R Z640 u5 5),Z4114,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1496,Z2409,Z3515⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,Z896,(R (R u36 Z1844 36) u44 44),(R u36 Z2664 36)⟩,⟨⟨Z346,Z3940,Z346,Z346⟩,(R u85 Z1064 85),(R u36 Z2029 36),Z2909⟩,⟨⟨Z513,Z4024,Z513,Z513⟩,(R Z1232 u96 96),(R Z2271 u100 100),Z3334⟩,⟨⟨Z698,Z4134,Z698,Z698⟩,(R (R Z1549 u96 96) u126 126),Z2435,Z3572⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3862,(R u65 Z117 65),(R u65 Z117 65)⟩,Z927,(R u37 Z1906 37),(R Z2697 u100 100)⟩,⟨⟨(R u1 Z417 1),Z3958,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1104 85),(R u121 Z2093 121),Z3052⟩,⟨⟨Z543,Z4044,Z543,Z543⟩,Z1325,Z2330,Z3417⟩,⟨⟨Z735,Z4156,Z735,Z735⟩,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2484,Z3617⟩⟩,⟨⟨⟨Z158,Z3899,Z158,Z158⟩,Z981,Z1957,Z2792⟩,⟨⟨Z469,Z3978,Z469,Z469⟩,(R u21 Z1144 21),Z2147,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z597,Z4082,Z597,Z597⟩,(R (R Z1441 u91 91) u96 96),Z2368,Z3456⟩,⟨Z762,Z1732,(R Z2589 u122 122),Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3761,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z824 u96 96),Z1811,Z2648⟩,⟨⟨Z291,(R Z3924 u91 91),Z291,Z291⟩,Z1038,(R u101 Z2000 101),Z2871⟩,⟨⟨Z497,Z4004,Z497,Z497⟩,(R u32 Z1200 32),(R Z2221 u123 123),Z3317⟩,⟨⟨Z650,Z4118,Z650,Z650⟩,(R u62 Z1507 62),(R u127 Z2414 127),Z3522⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,Z901,(R u37 (R Z1888 u5 5) 37),Z2669⟩,⟨⟨(R Z378 u16 16),Z3944,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1069 85),Z2045,(R u121 Z2940 121)⟩,⟨⟨Z518,Z4028,Z518,Z518⟩,(R Z1282 u91 91),(R u37 Z2278 37),Z3339⟩,⟨⟨Z707,Z4138,Z707,Z707⟩,(R u32 Z1556 32),(R (R Z2459 u16 16) u64 64),Z3579⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,Z932,(R u37 Z1911 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z441 65),Z3964,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1108 85),(R u121 Z2106 121),Z3097⟩,⟨⟨Z556,(R Z4051 u91 91),Z556,Z556⟩,(R Z1337 u122 122),Z2340,Z3427⟩,⟨Z743,(R u37 (R u1 Z1666 1) 37),(R u121 Z2516 121),Z3635⟩⟩,⟨⟨⟨Z172,Z3904,Z172,Z172⟩,Z990,(R u37 Z1961 37),(R Z2804 u126 126)⟩,⟨⟨Z473,Z3984,Z473,Z473⟩,(R u85 Z1158 85),(R Z2164 u122 122),(R u127 Z3240 127)⟩,⟨⟨Z610,Z4086,Z610,Z610⟩,(R u21 Z1455 21),(R Z2378 u126 126),Z3467⟩,⟨Z771,Z1757,Z2594,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3712,(R u1 Z15 1),(R u1 Z15 1)⟩,Z776,Z1765,Z2630⟩,⟨⟨Z181,Z3910,Z181,Z181⟩,(R Z1013 u28 28),(R u37 Z1974 37),Z2838⟩,⟨⟨Z479,Z3991,Z479,Z479⟩,(R u85 Z1170 85),Z2170,(R u127 Z3253 127)⟩,⟨⟨Z615,Z4091,Z615,Z615⟩,(R u85 Z1481 85),Z2383,Z3501⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 (R u1 Z842 1) 21),(R u36 Z1834 36),(R u36 Z2655 36)⟩,⟨⟨(R Z323 u5 5),Z3931,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1045 21),(R u36 Z2018 36),(R Z2885 u64 64)⟩,⟨⟨Z502,Z4011,Z502,Z502⟩,Z1215,Z2255,Z3323⟩,⟨⟨(R Z670 u69 69),Z4125,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u62 (R u32 Z1515 32) 62),Z2421,Z3546⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3830,(R u1 Z99 1),(R u1 Z99 1)⟩,Z920,(R u101 Z1894 101),Z2680⟩,⟨⟨Z402,Z3951,Z402,Z402⟩,(R u21 Z1078 21),Z2053,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z524,Z4036,Z524,Z524⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u101 Z2313 101),Z3376⟩,⟨⟨Z718,Z4145,Z718,Z718⟩,(R u127 Z1595 127),Z2474,Z3609⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,Z945,(R u101 Z1934 101),(R u62 Z2764 62)⟩,⟨⟨(R u65 Z450 65),Z3971,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1129,(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z3103 u123 123)⟩,⟨⟨Z567,(R Z4057 u91 91),Z567,Z567⟩,(R u59 Z1359 59),(R u62 Z2345 62),Z3436⟩,⟨Z751,(R u101 (R u65 Z1704 65) 101),(R (R Z2562 u49 49) u58 58),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,Z808,(R u36 Z1773 36),Z2639⟩,⟨⟨(R Z271 u5 5),Z3915,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1020,(R u101 Z1987 101),(R u127 Z2849 127)⟩,⟨⟨Z486,Z3997,Z486,Z486⟩,(R u32 Z1187 32),Z2201,(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z621,Z4096,Z621,Z621⟩,(R u85 Z1488 85),Z2391,Z3510⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3784,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R u65 Z875 65) 85),(R u36 Z1841 36),Z2660⟩,⟨⟨Z335,Z3935,Z335,Z335⟩,(R u85 Z1060 85),(R u36 Z2024 36),Z2906⟩,⟨⟨Z506,Z4020,Z506,Z506⟩,Z1224,Z2262,Z3328⟩,⟨⟨Z690,Z4129,Z690,Z690⟩,Z1532,(R u127 Z2427 127),Z3568⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3859,(R u1 Z104 1),(R u1 Z104 1)⟩,Z924,(R u101 Z1901 101),Z2688⟩,⟨⟨Z406,Z3955,Z406,Z406⟩,(R u21 Z1085 21),(R Z2060 u100 100),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z538,Z4041,Z538,Z538⟩,Z1316,(R u101 Z2322 101),Z3399⟩,⟨⟨Z722,Z4151,Z722,Z722⟩,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2480,Z3614⟩⟩,⟨⟨⟨Z155,Z3896,Z155,Z155⟩,Z968,(R u101 Z1939 101),(R u62 Z2771 62)⟩,⟨⟨Z462,Z3975,Z462,Z462⟩,(R u21 Z1140 21),(R (R Z2143 u44 44) u58 58),(R u62 Z3178 62)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z4061 u91 91),(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1435,Z2359,Z3447⟩,⟨Z756,(R u36 Z1726 36),Z2583,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,Z816,Z1808,(R Z2645 u123 123)⟩,⟨⟨Z287,Z3921,Z287,Z287⟩,Z1031,(R u101 Z1997 101),Z2855⟩,⟨⟨Z492,Z4001,Z492,Z492⟩,(R u32 Z1196 32),(R Z2217 u123 123),(R u127 Z3298 127)⟩,⟨⟨Z645,Z4115,Z645,Z645⟩,Z1500,(R u127 Z2411 127),Z3517⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3817,(R u65 Z67 65),(R u65 Z67 65)⟩,Z897,(R u37 Z1875 37),Z2665⟩,⟨⟨(R Z349 u69 69),Z3941,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1065 85),(R u36 Z2030 36),Z2910⟩,⟨⟨Z515,Z4025,Z515,Z515⟩,(R u121 Z1268 121),(R Z2274 u100 100),Z3335⟩,⟨⟨Z701,Z4135,Z701,Z701⟩,(R (R Z1550 u96 96) u126 126),Z2437,Z3574⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3863,(R u65 Z118 65),(R u65 Z118 65)⟩,Z928,(R u37 Z1907 37),(R Z2698 u100 100)⟩,⟨⟨(R u65 Z434 65),Z3961,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1105 85),(R u121 Z2096 121),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z545,Z4045,Z545,Z545⟩,Z1326,(R u62 Z2332 62),Z3418⟩,⟨⟨Z736,Z4157,Z736,Z736⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2485,Z3618⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3900,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z983 u91 91),Z1958,Z2795⟩,⟨⟨Z470,Z3981,Z470,Z470⟩,Z1154,Z2148,(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨Z599,Z4083,Z599,Z599⟩,(R (R Z1442 u91 91) u96 96),Z2370,Z3458⟩,⟨Z764,Z1737,(R Z2591 u122 122),Z3665⟩⟩⟩,⟨⟨⟨⟨Z35,Z3762,Z35,Z35⟩,(R Z826 u96 96),(R Z1813 u100 100),(R u36 Z2650 36)⟩,⟨⟨Z292,Z3926,Z292,Z292⟩,Z1039,Z2009,(R Z2880 u64 64)⟩,⟨⟨Z498,Z4007,Z498,Z498⟩,Z1201,(R Z2222 u123 123),Z3318⟩,⟨⟨Z651,Z4119,Z651,Z651⟩,(R u32 Z1511 32),Z2415,Z3524⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,Z903,(R u101 Z1889 101),Z2674⟩,⟨⟨(R Z379 u16 16),(R Z3945 u91 91),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u85 Z1073 85),Z2046,(R u121 Z2941 121)⟩,⟨⟨Z519,Z4029,Z519,Z519⟩,Z1288,(R (R Z2299 u41 41) u61 61),Z3341⟩,⟨⟨Z708,Z4141,Z708,Z708⟩,(R u32 Z1558 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3589⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,Z936,(R u37 Z1913 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z443 65),(R Z3965 u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1109 85),(R u121 Z2109 121),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z559 u91 91),(R Z4052 u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,(R Z1338 u122 122),(R u62 Z2341 62),Z3428⟩,⟨(R Z745 u16 16),(R u37 (R u1 Z1672 1) 37),Z2537,Z3641⟩⟩,⟨⟨⟨Z173,Z3905,Z173,Z173⟩,Z995,(R u37 Z1962 37),Z2806⟩,⟨⟨Z474,(R Z3985 u91 91),Z474,Z474⟩,(R u85 Z1166 85),(R Z2166 u122 122),(R u127 Z3245 127)⟩,⟨⟨Z611,Z4087,Z611,Z611⟩,(R u21 Z1461 21),(R Z2379 u126 126),Z3488⟩,⟨Z772,Z1758,Z2613,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3713,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z804,(R u36 Z1770 36),Z2632⟩,⟨⟨Z184,Z3911,Z184,Z184⟩,(R Z1014 u28 28),Z1983,Z2839⟩,⟨⟨Z480,Z3992,Z480,Z480⟩,(R u85 Z1171 85),Z2188,(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨Z616,Z4092,Z616,Z616⟩,(R u85 Z1482 85),Z2386,Z3505⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3780,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R u65 Z862 65) 85),(R u36 Z1837 36),Z2656⟩,⟨⟨Z331,Z3932,Z331,Z331⟩,(R u21 Z1046 21),Z2019,Z2887⟩,⟨⟨Z503,Z4012,Z503,Z503⟩,Z1218,Z2256,Z3325⟩,⟨⟨Z671,Z4126,Z671,Z671⟩,(R u62 (R u32 Z1516 32) 62),(R u127 Z2424 127),Z3563⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3831,(R u1 Z100 1),(R u1 Z100 1)⟩,Z921,(R u101 Z1895 101),Z2682⟩,⟨⟨Z403,Z3952,Z403,Z403⟩,(R u21 Z1079 21),Z2057,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z529,Z4037,Z529,Z529⟩,(R (R Z1313 u25 25) u58 58),(R u101 Z2316 101),Z3380⟩,⟨⟨Z719,Z4148,Z719,Z719⟩,(R u127 Z1599 127),Z2475,Z3610⟩⟩,⟨⟨⟨Z149,Z3879,Z149,Z149⟩,Z946,(R u101 Z1936 101),(R u62 Z2767 62)⟩,⟨⟨Z455,Z3972,Z455,Z455⟩,(R u21 Z1130 21),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4058 u91 91),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R u59 Z1360 59),(R u62 Z2346 62),Z3437⟩,⟨Z753,Z1712,(R (R Z2563 u49 49) u58 58),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3752,(R u65 Z23 65),(R u65 Z23 65)⟩,Z810,(R u36 Z1774 36),(R Z2641 u123 123)⟩,⟨⟨(R Z272 u5 5),Z3918,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1023,(R u101 Z1988 101),(R u127 Z2850 127)⟩,⟨⟨Z488,Z3998,Z488,Z488⟩,(R u32 Z1190 32),Z2205,(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z622,Z4097,Z622,Z622⟩,(R u85 Z1490 85),(R Z2405 u63 63),Z3512⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R u65 Z63 65),(R u65 Z63 65)⟩,Z883,(R (R u36 Z1842 36) u44 44),(R u36 Z2661 36)⟩,⟨⟨Z343,Z3936,Z343,Z343⟩,(R u85 Z1061 85),Z2025,Z2907⟩,⟨⟨Z509,Z4021,Z509,Z509⟩,Z1227,Z2265,Z3331⟩,⟨⟨(R Z694 u16 16),Z4130,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1543,(R u127 Z2428 127),Z3569⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,(R u65 Z115 65),(R u65 Z115 65)⟩,Z925,(R u101 (R Z1904 u69 69) 101),Z2691⟩,⟨⟨(R u1 Z408 1),Z3956,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1086 21),(R Z2062 u100 100),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z539,Z4042,Z539,Z539⟩,Z1317,Z2325,Z3412⟩,⟨⟨Z723,Z4154,Z723,Z723⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2482,Z3615⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3897,(R u36 Z156 36),(R u36 Z156 36)⟩,Z969,(R u101 Z1940 101),Z2776⟩,⟨⟨Z463,Z3976,Z463,Z463⟩,(R u21 Z1141 21),Z2144,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z4062 u91 91),(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1436,Z2362,Z3449⟩,⟨Z757,(R u36 Z1727 36),Z2586,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,Z818,Z1809,(R Z2646 u123 123)⟩,⟨⟨Z288,Z3922,Z288,Z288⟩,Z1036,(R u101 Z1998 101),Z2859⟩,⟨⟨Z495,Z4002,Z495,Z495⟩,(R u32 Z1197 32),(R Z2219 u123 123),Z3307⟩,⟨⟨Z647,Z4116,Z647,Z647⟩,(R u32 Z1501 32),Z2412,Z3519⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3820,(R u65 Z68 65),(R u65 Z68 65)⟩,Z898,(R u37 Z1879 37),(R u36 Z2666 36)⟩,⟨⟨(R Z352 u69 69),Z3942,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1066 85),Z2031,Z2911⟩,⟨⟨Z516,Z4026,Z516,Z516⟩,(R u121 Z1271 121),(R Z2275 u100 100),Z3337⟩,⟨⟨Z702,Z4136,Z702,Z702⟩,Z1553,(R (R Z2456 u44 44) u64 64),Z3577⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3864,(R u65 Z125 65),(R u65 Z125 65)⟩,Z929,(R u37 Z1908 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z437 65),Z3962,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1106 85),(R u121 Z2100 121),Z3095⟩,⟨⟨Z547,Z4046,Z547,Z547⟩,Z1328,(R u62 Z2335 62),Z3420⟩,⟨⟨Z737,Z4162,Z737,Z737⟩,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2486,Z3619⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3901,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z988 u91 91),(R u37 Z1959 37),Z2798⟩,⟨⟨Z471,Z3982,Z471,Z471⟩,(R u85 Z1156 85),Z2154,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z603,Z4084,Z603,Z603⟩,(R (R Z1443 u91 91) u96 96),Z2373,Z3460⟩,⟨Z767,Z1755,(R Z2592 u122 122),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z827 u96 96),(R Z1814 u100 100),Z2651⟩,⟨⟨Z293,Z3927,Z293,Z293⟩,Z1040,Z2011,(R Z2881 u64 64)⟩,⟨⟨Z499,Z4008,Z499,Z499⟩,(R u32 Z1202 32),Z2250,Z3319⟩,⟨⟨Z654,Z4120,Z654,Z654⟩,(R u32 Z1512 32),(R u127 Z2416 127),Z3525⟩⟩,⟨⟨⟨Z87,Z3827,Z87,Z87⟩,Z904,(R u101 Z1890 101),Z2675⟩,⟨⟨Z391,Z3947,Z391,Z391⟩,(R u85 (R Z1075 u69 69) 85),Z2047,(R u121 Z2942 121)⟩,⟨⟨Z520,Z4030,Z520,Z520⟩,Z1305,(R u101 Z2304 101),Z3372⟩,⟨⟨Z711,Z4142,Z711,Z711⟩,(R u32 Z1559 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3591⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,Z941,(R u37 Z1915 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z446 65),Z3967,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1111 85),Z2112,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z562 u91 91),(R Z4054 u91 91),(R Z562 u91 91),(R Z562 u91 91)⟩,(R Z1339 u122 122),Z2342,Z3432⟩,⟨(R Z747 u16 16),(R u101 (R u65 Z1692 65) 101),Z2541,Z3644⟩⟩,⟨⟨⟨Z175,Z3907,Z175,Z175⟩,Z1001,(R u37 Z1969 37),Z2813⟩,⟨⟨Z475,(R Z3986 u91 91),Z475,Z475⟩,(R u85 Z1167 85),(R Z2167 u122 122),(R u127 Z3246 127)⟩,⟨⟨Z612,Z4088,Z612,Z612⟩,(R (R Z1470 u25 25) u61 61),(R Z2380 u126 126),Z3491⟩,⟨Z773,(R Z1759 u100 100),(R Z2617 u49 49),Z3696⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
