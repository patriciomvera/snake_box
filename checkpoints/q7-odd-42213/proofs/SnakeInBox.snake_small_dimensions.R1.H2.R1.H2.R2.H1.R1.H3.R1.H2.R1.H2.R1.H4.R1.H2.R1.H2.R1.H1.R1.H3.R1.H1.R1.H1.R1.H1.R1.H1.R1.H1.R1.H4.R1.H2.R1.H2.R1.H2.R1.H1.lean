import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2728370 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (lf 8560118009301034123400) (lf 1613893) (lf 9076870068535266164902)) (node (node (lf 86321394720901) (lf 10469859356) (lf 86321394720901) (lf 86321394720901)) (lf 106114751783057) (lf 7315628109) (lf 140203773452463)) (node (node (lf 47832446984211) (lf 136351656640566) (lf 47832446984211) (lf 47832446984211)) (lf 9076653868811560468630) (lf 52232641470535) (lf 17114833147)) (node (node (lf 99517145063557) (lf 126459138850916) (lf 99517145063557) (lf 99517145063557)) (lf 9298023808194401697948) (lf 8523620447) (lf 9482761497348356702400))) (node (node (node (lf 2483101701) (lf 3277139) (lf 2483101701) (lf 2483101701)) (lf 128655344124076) (lf 12027736546106338197510) (lf 15638257833)) (node (node (lf 360314359609671688) (lf 15435874339) (lf 360314359609671688) (lf 360314359609671688)) (lf 3691421747) (lf 7449731143) (lf 8892402629997261095088)) (node (node (lf 10404369013426366930962) (lf 1736771) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4094124059) (lf 2040033) (lf 563017030879117372)) (node (node (lf 56628540153895) (lf 16644923512) (lf 56628540153895) (lf 56628540153895)) (lf 8523341883) (lf 1843297) (lf 3260685))) (node (node (node (lf 1006706695) (lf 3309935) (lf 1006706695) (lf 1006706695)) (lf 8707709976289488437388) (lf 15637995657) (lf 1925347)) (node (node (lf 14161207443) (lf 11275165736) (lf 14161207443) (lf 14161207443)) (lf 522450545680990244) (lf 53331750395921) (lf 2023635)) (node (node (lf 8117414157133615890572) (lf 16644595832) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723839311931) (lf 53332555816989) (lf 69826371108926)) (node (lf 127005338427527) (lf 1581121) (lf 4280131071041755430980) (lf 3162407))) (node (node (node (lf 13356032135) (lf 16107307024) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 1695949) (lf 139104127590573)) (node (node (lf 117110136348821) (lf 15772057652) (lf 117110136348821) (lf 117110136348821)) (lf 34088551858214) (lf 5839151123) (lf 16712130791)) (node (node (lf 417827) (lf 125358687682646) (lf 417827) (lf 417827)) (lf 106115557187741) (lf 139103322218653) (lf 141304358969537)) (node (lf 97318121824421) (lf 141300197695665) (lf 61029808365639) (lf 3326257)))) (node (node (node (node (lf 548871) (lf 3162443) (lf 548871) (lf 548871)) (lf 483373) (lf 13758931077) (lf 57731273498665)) (node (node (lf 918828891648401540) (lf 138548935098396) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318390276241) (lf 14832738501) (lf 132507192107241)) (node (node (lf 47832446984199) (lf 13087801408) (lf 47832446984199) (lf 47832446984199)) (lf 106115288719529) (lf 47834259308566) (lf 17114816699)) (node (node (lf 125906229502117) (lf 136354743648356) (lf 125906229502117) (lf 125906229502117)) (lf 1564735) (lf 6376054863) (lf 3227907))) (node (node (node (lf 4630683653) (lf 3293533) (lf 4630683653) (lf 4630683653)) (lf 7315267629) (lf 15503909063) (lf 136904835899561)) (node (node (lf 7674638256168252833928) (lf 16643981347) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405331) (lf 4058707078566841466894) (lf 1007733)) (node (node (lf 1286173) (lf 15033172035) (lf 1286173) (lf 1286173)) (lf 12819341499) (lf 6241869907) (lf 141304224653501)) (node (node (lf 56628540137479) (lf 17047576702) (lf 56628540137479) (lf 56628540137479)) (lf 8523341871) (lf 6510329948) (lf 3293455))) (node (node (node (lf 1543626759) (lf 3219847) (lf 1543626759) (lf 1543626759)) (lf 3288719375) (lf 1908945) (lf 68726792429613)) (node (node (lf 1946329107) (lf 138549740404776) (lf 1946329107) (lf 1946329107)) (lf 99517816152213) (lf 14027448465) (lf 2056371)) (node (node (lf 51681207468054) (lf 17047249022) (lf 51681207468054) (lf 51681207468054)) (lf 35738221977645) (lf 68725987057693) (lf 140203773386943)) (node (lf 1035923583082487942) (lf 4362584124) (lf 130307497681093) (lf 3326247))) (node (node (node (lf 1140924421) (lf 10469269532) (lf 1140924421) (lf 1140924421)) (lf 35737416622121) (lf 1695939) (lf 1957999)) (node (node (lf 1237015) (lf 139650057355316) (lf 1237015) (lf 1237015)) (lf 101717107957927) (lf 14295916691) (lf 17114783927)) (node (node (lf 55528357437477) (lf 16107880534) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021021) (lf 139103053652125) (lf 141304224751857)) (node (lf 128104984289447) (lf 9445602264933595545760) (lf 495453140528414758) (lf 3178813)))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 1204357) (lf 1204357)) (lf 876591) (lf 125908377247941) (lf 136904835916005)) (node (node (lf 113809185431687) (lf 12214255651) (lf 113809185431687) (lf 113809185431687)) (lf 132503030833297) (lf 15906480269) (lf 141303419363505)) (node (node (lf 1543675913) (lf 125357211287616) (lf 1543675913) (lf 1543675913)) (lf 136902151184565) (lf 15101255893) (lf 68727732019293)) (node (node (lf 1026919682631073957) (lf 15772467302) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 35738356211759) (lf 140202833862863) (lf 3293443))) (node (node (node (lf 10000375941) (lf 3195245) (lf 10000375941) (lf 10000375941)) (lf 11879686309) (lf 127008023044231) (lf 16175145129)) (node (node (lf 3422724115) (lf 100066832859176) (lf 3422724115) (lf 3422724115)) (lf 12550840499) (lf 14966972615) (lf 1007699)) (node (node (lf 121506840682651) (lf 15435874371) (lf 121506840682651) (lf 121506840682651)) (lf 12819325083) (lf 4501428942933745877018) (lf 1153060609606779068)) (node (node (lf 100617059377319) (lf 138555109113976) (lf 100617059377319) (lf 100617059377319)) (lf 106115691372719) (lf 15101304993) (lf 3293461))) (node (node (node (lf 9597689991) (lf 100065222246416) (lf 9597689991) (lf 9597689991)) (lf 7449600047) (lf 647245) (lf 13429788191944845393964)) (node (node (lf 3556941829) (lf 12080144436) (lf 3556941829) (lf 3556941829)) (lf 103915996881045) (lf 132506252353741) (lf 1126035161941164210)) (node (node (lf 123705863938193) (lf 15436775526) (lf 123705863938193) (lf 123705863938193)) (lf 68723839311917) (lf 139103322218715) (lf 9445881521099197104318)) (node (lf 26940786663461) (lf 106115691421857) (lf 1062977070778040516) (lf 3260715))) (node (node (node (lf 92918464454791) (lf 105563585773596) (lf 92918464454791) (lf 92918464454791)) (lf 26941055115281) (lf 1925339) (lf 13503584176538449985582)) (node (node (lf 188423) (lf 14228570166) (lf 188423) (lf 188423)) (lf 105015642742935) (lf 8043744303020015894674) (lf 2039929)) (node (node (lf 55528894341157) (lf 125359358771296) (lf 55528894341157) (lf 55528894341157)) (lf 106115557073053) (lf 53332690034775) (lf 141304224686273)) (node (lf 128104984289445) (lf 565315) (lf 128108608413863) (lf 3244351)))) (node (node (node (node (lf 1597587) (lf 3244369) (lf 1597587) (lf 1597587)) (lf 1532077) (lf 1630279) (lf 16175145191)) (node (node (lf 1187857) (lf 1736739) (lf 1187857) (lf 1187857)) (lf 132504104607889) (lf 6376005711) (lf 132507057660081)) (node (node (lf 180232) (lf 16107700288) (lf 180232) (lf 180232)) (lf 1116994424628740264) (lf 2040023) (lf 68726792364093)) (node (node (lf 1368103) (lf 139653412798566) (lf 1368103) (lf 1368103)) (lf 69823350956079) (lf 1144037465621479638) (lf 3211529))) (node (node (node (lf 13221666949) (lf 3162479) (lf 13221666949) (lf 13221666949)) (lf 11611185293) (lf 13356277897) (lf 876643)) (node (node (lf 12013707411) (lf 117659019165736) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 16040714383) (lf 679987)) (node (node (lf 6936696433977169445004) (lf 1925315) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9224227824150620029082) (lf 14967070875) (lf 69826438225983)) (node (lf 127005875314855) (lf 140200551833775) (lf 15504023779) (lf 3178789))) (node (node (node (lf 11208351879) (lf 14228258832) (lf 11208351879) (lf 11208351879)) (lf 12819226791) (lf 745551) (lf 139104396091597)) (node (node (lf 117108525670547) (lf 123157382692916) (lf 117108525670547) (lf 117108525670547)) (lf 846776247694688404) (lf 16174948497) (lf 8389566565)) (node (node (lf 123158188531868) (lf 16644735096) (lf 123158188531868) (lf 123158188531868)) (lf 68723570810909) (lf 139103322218709) (lf 141304359002353)) (node (lf 468400752277372964) (lf 141300197744801) (lf 1062977070777794724) (lf 3211569))) (node (node (node (lf 11342520453) (lf 117658213859356) (lf 11342520453) (lf 11342520453)) (lf 11215841098488869093392) (lf 6241787981) (lf 140203907735759)) (node (node (lf 5838659591) (lf 126456051843126) (lf 5838659591) (lf 5838659591)) (lf 9076653869361651925158) (lf 117112149942421) (lf 8389615707)) (node (node (lf 88255274414894044026257412) (lf 16107962464) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100905971885) (lf 69825498701911) (lf 141303419248833)) (node (lf 6789194545579406164104) (lf 1614019) (lf 9076870068535266394310) (lf 3195205))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 286725) (lf 286725)) (lf 8560118009301034107016) (lf 1459208065340948484) (lf 9076870067985174806694)) (node (node (lf 95118293082253) (lf 15771861020) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607919) (lf 14832771277) (lf 140203773255855)) (node (node (lf 3691175943) (lf 138550679928886) (lf 3691175943) (lf 3691175943)) (lf 106115288719541) (lf 52232641372183) (lf 16980599003)) (node (node (lf 125906229469349) (lf 15301697636) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401632412) (lf 69825364451415) (lf 3162371))) (node (node (node (lf 4630585349) (lf 3178845) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 14430101703) (lf 136905372803301)) (node (node (lf 6493974569610265067656) (lf 876579) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959857203) (lf 5302181903) (lf 9445818464107209818288)) (node (node (lf 120409073885339) (lf 1736899) (lf 120409073885339) (lf 120409073885339)) (lf 8254890043) (lf 136354475983060) (lf 4612235521360850026556)) (node (node (lf 56627600613383) (lf 16912449643) (lf 56627600613383) (lf 56627600613383)) (lf 4228309039) (lf 53332690051153) (lf 3162383))) (node (node (node (lf 1543577607) (lf 3342703) (lf 1543577607) (lf 1543577607)) (lf 1433647) (lf 1712325) (lf 2056427)) (node (node (lf 14161240211) (lf 15771959336) (lf 14161240211) (lf 14161240211)) (lf 522450545680990228) (lf 1513254010252525584) (lf 2023603)) (node (node (lf 6375858199) (lf 16912449603) (lf 6375858199) (lf 6375858199)) (lf 33539064504349) (lf 68725718605853) (lf 141304358887615)) (node (lf 127005875298439) (lf 35738356260913) (lf 4280131071041755430948) (lf 3211559))) (node (node (node (lf 1122313) (lf 136349106503696) (lf 1122313) (lf 1122313)) (lf 16040452239) (lf 1679555) (lf 8855504637150434525356)) (node (node (lf 117110136283269) (lf 16107601972) (lf 117110136283269) (lf 117110136283269)) (lf 34088551858198) (lf 12470404365078690807826) (lf 16712130743)) (node (node (lf 811043) (lf 126458199326806) (lf 811043) (lf 811043)) (lf 139101174472891) (lf 139103053717709) (lf 141304358904033)) (node (lf 101716168335525) (lf 141300197695649) (lf 56631493189671) (lf 3162419)))) (node (node (node (node (lf 548883) (lf 3195211) (lf 548883) (lf 548883)) (lf 876589) (lf 15369674949) (lf 66527500754985)) (node (node (lf 918828892453707908) (lf 139648446742556) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030833321) (lf 15906480325) (lf 141303419363565)) (node (node (lf 118209782145171) (lf 14228652096) (lf 118209782145171) (lf 118209782145171)) (lf 136902151184567) (lf 51682885550102) (lf 16846119099)) (node (node (lf 125905692565637) (lf 138553766936676) (lf 125905692565637) (lf 125905692565637)) (lf 35738356244535) (lf 8523604055) (lf 3252619))) (node (node (node (lf 4630814725) (lf 3342685) (lf 4630814725) (lf 4630814725)) (lf 4094009381) (lf 14430036103) (lf 15638241449)) (node (node (lf 1204243) (lf 16912449571) (lf 1204243) (lf 1204243)) (lf 3959840787) (lf 14027448519) (lf 958547)) (node (node (lf 51131384569877) (lf 15033983072) (lf 51131384569877) (lf 51131384569877)) (lf 12685107379) (lf 8255152219) (lf 139104127525053)) (node (node (lf 88858040197222780681601030) (lf 16644964472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 96114251527134608856891438) (lf 6510329936) (lf 3178773))) (node (node (node (lf 2617434119) (lf 85771570872336) (lf 2617434119) (lf 2617434119)) (lf 7449485359) (lf 1712265) (lf 59930162339885)) (node (node (lf 3556941843) (lf 139649252048936) (lf 3556941843) (lf 3556941843)) (lf 103916265447589) (lf 132506252353743) (lf 1859795)) (node (node (lf 51681207468046) (lf 14363033686) (lf 51681207468046) (lf 51681207468046)) (lf 35738221977629) (lf 68725718491165) (lf 9445881521099734106334)) (node (lf 1035927981128999046) (lf 4362584112) (lf 130307497681061) (lf 3162411))) (node (node (node (lf 2751537157) (lf 92369446043676) (lf 2751537157) (lf 2751537157)) (lf 26941189333009) (lf 1794255) (lf 69826438291535)) (node (node (lf 188435) (lf 105565330604086) (lf 188435) (lf 188435)) (lf 105015777091751) (lf 14698602707) (lf 16577781975)) (node (node (lf 29139809902597) (lf 136353804124246) (lf 29139809902597) (lf 29139809902597)) (lf 106115557138605) (lf 8265136760400524181660) (lf 141304224751841)) (node (lf 101716168335497) (lf 9445602264933595480224) (lf 4058752127208773959718) (lf 3195197)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (lf 876603) (lf 125907840311429) (lf 15638257893)) (node (node (lf 113811198713999) (lf 12885426211) (lf 113811198713999) (lf 113811198713999)) (lf 106114751733905) (lf 8707854109071898083468) (lf 141303419347177)) (node (node (lf 1476558856) (lf 126456722931776) (lf 1476558856) (lf 1476558856)) (lf 136901614280873) (lf 1761493) (lf 68727732019261)) (node (node (lf 1026915284316102788) (lf 16108011622) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 4362592311) (lf 140202699612375) (lf 3326211))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (lf 12685025453) (lf 8486466157489704943750) (lf 1925227)) (node (node (lf 5570207763) (lf 105564391079976) (lf 5570207763) (lf 5570207763)) (lf 12148170899) (lf 16040714439) (lf 1007667)) (node (node (lf 103914654638229) (lf 876611) (lf 103914654638229) (lf 103914654638229)) (lf 16845889723) (lf 14967087323) (lf 1139548160517701820)) (node (node (lf 96218610196615) (lf 139654620758136) (lf 96218610196615) (lf 96218610196615)) (lf 140200686117047) (lf 9445746397716005126304) (lf 3244315))) (node (node (node (lf 10134560903) (lf 105562780467216) (lf 10134560903) (lf 10134560903)) (lf 11879702695) (lf 630851) (lf 139104396091621)) (node (node (lf 29139004465157) (lf 13087703092) (lf 29139004465157) (lf 29139004465157)) (lf 846777897163571364) (lf 132505178579089) (lf 8389599349)) (node (node (lf 123708011454621) (lf 1736811) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311901) (lf 139103053766869) (lf 9445881518900173848766)) (node (lf 22542605918217) (lf 106115691389105) (lf 1062977070778040484) (lf 3309867))) (node (node (node (lf 9731907719) (lf 10469531676) (lf 9731907719) (lf 9731907719)) (lf 35737416605713) (lf 1053962173398220994) (lf 140203907735783)) (node (node (lf 450583) (lf 117659958689846) (lf 450583) (lf 450583)) (lf 135802505322647) (lf 14832804051) (lf 1153058410315186360)) (node (node (lf 55528894275589) (lf 126458870415456) (lf 55528894275589) (lf 55528894275589)) (lf 139101174472877) (lf 69825498701915) (lf 141304224555201)) (node (lf 101716168319113) (lf 581699) (lf 127008828350631) (lf 3277119)))) (node (node (node (node (lf 106662426886276) (lf 3293521) (lf 106662426886276) (lf 106662426886276)) (lf 1925293) (lf 56630687948871) (lf 132506789404841)) (node (node (lf 26939175854089) (lf 14362001443) (lf 26939175854089) (lf 26939175854089)) (lf 7084346957107568115856) (lf 7449747535) (lf 141303419314353)) (node (node (lf 163848) (lf 136352327729216) (lf 163848) (lf 163848)) (lf 1116998273120780456) (lf 1843413) (lf 563017031416119388)) (node (node (lf 30239724216359) (lf 1966187) (lf 30239724216359) (lf 30239724216359)) (lf 8523358271) (lf 1144037465621479630) (lf 3227913))) (node (node (node (lf 13221798021) (lf 3211631) (lf 13221798021) (lf 13221798021)) (lf 15906218149) (lf 1712327) (lf 1007723)) (node (node (lf 14161191059) (lf 123156577386536) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 8781650092566125265038) (lf 549502932790951986)) (node (node (lf 8117288054694580748428) (lf 1966147) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1548349) (lf 14698569883) (lf 69827176546398)) (node (lf 127004935774343) (lf 864796144299327662) (lf 1053968771944571074) (lf 3195173))) (node (node (node (lf 13355835527) (lf 117657408552976) (lf 13355835527) (lf 13355835527)) (lf 11745419407) (lf 876623) (lf 139104396091565)) (node (node (lf 117110136283283) (lf 125356405981236) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163456660) (lf 132506252353681) (lf 8389566517)) (node (node (lf 123158188531856) (lf 16913170556) (lf 123158188531856) (lf 123158188531856)) (lf 95507501207548606221221916) (lf 123709890928797) (lf 141304359002337)) (node (lf 468396903785332744) (lf 106115557171377) (lf 1892455) (lf 3244337))) (node (node (node (lf 11342585993) (lf 123155772080156) (lf 11342585993) (lf 11342585993)) (lf 11215908654132681342992) (lf 7315529805) (lf 140203907735727)) (node (node (lf 5838921751) (lf 12214689846) (lf 5838921751) (lf 5838921751)) (lf 9076653869361651925142) (lf 14832803989) (lf 8389615675)) (node (node (lf 99517413531813) (lf 136354475212896) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971869) (lf 6510338135) (lf 9482770506747171700960)) (node (lf 8560118009301034123428) (lf 1630403) (lf 9076870068535266394278) (lf 3227973))))) (node (node (node (node (node (lf 155655) (lf 3293511) (lf 155655) (lf 155655)) (lf 385069) (lf 14295867589) (lf 1908841)) (node (node (lf 112710479126669) (lf 16107405340) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849681) (lf 15906513101) (lf 9372026984762365821102)) (node (node (lf 5838659591) (lf 139650191573046) (lf 5838659591) (lf 5838659591)) (lf 101717107974313) (lf 51682885648454) (lf 16980598971)) (node (node (lf 125905424130181) (lf 15772450916) (lf 125905424130181) (lf 125905424130181)) (lf 9298010295745849426076) (lf 6376087639) (lf 3187075))) (node (node (node (lf 1409392645) (lf 3244381) (lf 1409392645) (lf 1409392645)) (lf 3288703013) (lf 15503843527) (lf 16175145189)) (node (node (lf 7674638247921714299016) (lf 1925155) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3557187603) (lf 7449862223) (lf 9445818464106941382832)) (node (node (lf 119857237680274) (lf 14362001475) (lf 119857237680274) (lf 119857237680274)) (lf 4228341811) (lf 1794139) (lf 563013732344234044)) (node (node (lf 30239724199943) (lf 16913358972) (lf 30239724199943) (lf 30239724199943)) (lf 69823216672815) (lf 53332622934096) (lf 3244303))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (lf 3288719399) (lf 1908933) (lf 1941613)) (node (node (lf 7748434236364146507923) (lf 16107503656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 522446697188851732) (lf 15101206735) (lf 2056419)) (node (node (lf 34086605471758) (lf 16913031292) (lf 34086605471758) (lf 34086605471758)) (lf 68723570860085) (lf 68725987057741) (lf 141304358756543)) (node (lf 819750800968704134) (lf 35738289143856) (lf 4280113054993776934948) (lf 3227943))) (node (node (node (lf 1140924423) (lf 138548129792016) (lf 1140924423) (lf 1140924423)) (lf 8781505959783715618958) (lf 1794253) (lf 9298240007368015970476)) (node (node (lf 810733704834072708) (lf 136351522422836) (lf 810733704834072708) (lf 810733704834072708)) (lf 30239925518358) (lf 14430150867) (lf 17114783975)) (node (node (lf 1351717) (lf 14362173526) (lf 1351717) (lf 1351717)) (lf 103916399665309) (lf 121510330736797) (lf 141304358904001)) (node (lf 101716705222823) (lf 7121298999747529801888) (lf 61029808136231) (lf 3227955)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 385059) (lf 14295801989) (lf 66527500738601)) (node (node (lf 5301739535) (lf 11274616867) (lf 5301739535) (lf 5301739535)) (lf 106114751766673) (lf 13758931085) (lf 132507192107217)) (node (node (lf 118209782145159) (lf 117660629778496) (lf 118209782145159) (lf 118209782145159)) (lf 136901614297257) (lf 122609976533143) (lf 9372081034554964132026)) (node (node (lf 125906229436549) (lf 139653278580836) (lf 125906229436549) (lf 125906229436549)) (lf 4362592315) (lf 140202833862875) (lf 3260675))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (lf 7315234853) (lf 15503777927) (lf 16712081641)) (node (node (lf 1543675923) (lf 17046683683) (lf 1543675923) (lf 1543675923)) (lf 92484965266054652776169490) (lf 14966989007) (lf 958515)) (node (node (lf 414347110381682700) (lf 15301640259) (lf 414347110381682700) (lf 414347110381682700)) (lf 12685107355) (lf 8255168603) (lf 1153060609606910172)) (node (node (lf 88859811084653856798556166) (lf 16913399932) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691405495) (lf 6510313552) (lf 3195157))) (node (node (node (lf 4764917767) (lf 9663963152) (lf 4764917767) (lf 4764917767)) (lf 4228243495) (lf 1908873) (lf 68726792233005)) (node (node (lf 1946329093) (lf 100067638165556) (lf 1946329093) (lf 1946329093)) (lf 103916265447573) (lf 132505178595473) (lf 1859763)) (node (node (lf 51681207435278) (lf 15034122336) (lf 51681207435278) (lf 51681207435278)) (lf 68723839311925) (lf 12839366271999406604316) (lf 9445881521099734106302)) (node (lf 1035927981531652230) (lf 4362567728) (lf 130307766132901) (lf 3195179))) (node (node (node (lf 2751602697) (lf 98966515908636) (lf 2751602697) (lf 2751602697)) (lf 35737416622097) (lf 1925327) (lf 69826438291503)) (node (node (lf 3691175955) (lf 12214362166) (lf 3691175955) (lf 3691175955)) (lf 105015777091735) (lf 14430134419) (lf 16577781943)) (node (node (lf 55528894308389) (lf 138552827412566) (lf 55528894308389) (lf 55528894308389)) (lf 106115557138589) (lf 9298167940976811278492) (lf 141304224751809)) (node (lf 101716705222821) (lf 9445602264933327044768) (lf 468430992672604198) (lf 3277117)))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (lf 10994736881380318609442) (lf 125908377182341) (lf 128108608659625)) (node (node (lf 113259362508934) (lf 548899) (lf 113259362508934) (lf 113259362508934)) (lf 132504104607913) (lf 1695823) (lf 141303419347153)) (node (node (lf 180244) (lf 12885778496) (lf 180244) (lf 180244)) (lf 136902151184553) (lf 16711868629) (lf 68727731888189)) (node (node (lf 1026919682362613892) (lf 136354877866086) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 69823350956087) (lf 140202699579599) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (lf 15906250925) (lf 14027382981) (lf 893035)) (node (node (lf 10134659219) (lf 11274838056) (lf 10134659219) (lf 10134659219)) (lf 12550856883) (lf 16040845519) (lf 811091)) (node (node (lf 121506840682645) (lf 1925187) (lf 121506840682645) (lf 121506840682645)) (lf 12550824091) (lf 16846135515) (lf 1153060608667254972)) (node (node (lf 127005338443943) (lf 139654889193596) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117039) (lf 1859683) (lf 3277083))) (node (node (node (lf 11208302727) (lf 9664225296) (lf 11208302727) (lf 11208302727)) (lf 12819243183) (lf 745549) (lf 132507057823949)) (node (node (lf 10182836931262867980292) (lf 14228553780) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 846777897163571348) (lf 16175079633) (lf 8121131109)) (node (node (lf 123708011454609) (lf 1925332) (lf 123708011454609) (lf 123708011454609)) (lf 33538661785629) (lf 121510733455517) (lf 9408965512754617893054)) (node (lf 26940786663433) (lf 141300197744825) (lf 1044961022799544484) (lf 3326251))) (node (node (node (lf 11342520455) (lf 13087506460) (lf 11342520455) (lf 11342520455)) (lf 35737416572945) (lf 1679437) (lf 132507192058063)) (node (node (lf 712727) (lf 123157516910646) (lf 712727) (lf 712727)) (lf 135801968320663) (lf 14295916693) (lf 2056315)) (node (node (lf 88253503491431971867082756) (lf 15033262176) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472861) (lf 6510338139) (lf 141303956250849)) (node (lf 128105521160357) (lf 680003) (lf 131407143297191) (lf 3350935)))) (node (node (node (node (lf 1089541) (lf 3342673) (lf 1089541) (lf 1089541)) (lf 1532079) (lf 56630687883271) (lf 16712016103)) (node (node (lf 44531361898505) (lf 15033172003) (lf 44531361898505) (lf 44531361898505)) (lf 8855301943827497320616) (lf 5436465167) (lf 9445818464107210014928)) (node (node (lf 1269787) (lf 138551351017536) (lf 1269787) (lf 1269787)) (lf 1116998273120764072) (lf 16711950549) (lf 563017031416119356)) (node (node (lf 56628003282983) (lf 1966315) (lf 56628003282983) (lf 56628003282983)) (lf 4228341815) (lf 1144037465621446862) (lf 3326217))) (node (node (node (lf 7231862348606289805445) (lf 3244399) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906349229) (lf 14027382921) (lf 1941739)) (node (node (lf 10403111059) (lf 125355600674856) (lf 10403111059) (lf 10403111059)) (lf 33538661720085) (lf 1712209) (lf 2056439)) (node (node (lf 8117414157133615939732) (lf 1966275) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026805) (lf 1810525) (lf 69827176546366)) (node (lf 100617059360903) (lf 1144019871287689390) (lf 1876069) (lf 3227941))) (node (node (node (lf 11208417415) (lf 123154966773776) (lf 11208417415) (lf 11208417415)) (lf 16040452263) (lf 745539) (lf 132507057627309)) (node (node (lf 99516339626117) (lf 126455917625396) (lf 99516339626117) (lf 99516339626117)) (lf 1499191) (lf 1728595) (lf 7852564533)) (node (node (lf 303139) (lf 17047388286) (lf 303139) (lf 303139)) (lf 95509714816837451367415836) (lf 139103322218701) (lf 141304359002305)) (node (lf 468400752277372936) (lf 106115557105825) (lf 61029942616135) (lf 3260721))) (node (node (node (lf 9887797121270329483268) (lf 125354795368476) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751783081) (lf 6241755205) (lf 132507191861423)) (node (node (lf 3691175955) (lf 15772074038) (lf 3691175955) (lf 3691175955)) (lf 9076626847213796245654) (lf 990909030104334484) (lf 8523833435)) (node (node (lf 95119098552453) (lf 138553498501216) (lf 95119098552453) (lf 95119098552453)) (lf 139100905906333) (lf 69825498701903) (lf 9482770506747171569856)) (node (lf 8560081976655523119240) (lf 1728707) (lf 8781695141208057757862) (lf 3293509))))) (node (node (node (node (node (lf 286727) (lf 3342663) (lf 286727) (lf 286727)) (lf 368675) (lf 15369609413) (lf 66527500755045)) (node (node (lf 112710479093893) (lf 136349911810076) (lf 112710479093893) (lf 112710479093893)) (lf 106114751766697) (lf 14027432077) (lf 9372022478413690945710)) (node (node (lf 5838921751) (lf 12885450816) (lf 5838921751) (lf 5838921751)) (lf 136901614297269) (lf 51682885648406) (lf 17114816731)) (node (node (lf 99517413499013) (lf 16107995236) (lf 99517413499013) (lf 99517413499013)) (lf 9298023808193998979228) (lf 69825364418639) (lf 3195139))) (node (node (node (lf 2483200005) (lf 3277149) (lf 2483200005) (lf 2483200005)) (lf 4094042157) (lf 13893165191) (lf 132506789388457)) (node (node (lf 7674638256168252850312) (lf 1966115) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3959873587) (lf 7449731087) (lf 9445818463007429755056)) (node (node (lf 119859250946194) (lf 14362894422) (lf 119859250946194) (lf 119859250946194)) (lf 8254906427) (lf 6376104027) (lf 141304224653533)) (node (node (lf 56628540203047) (lf 17046683755) (lf 56628540203047) (lf 56628540203047)) (lf 8523341879) (lf 53332622934096) (lf 3260687))) (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (lf 4228259887) (lf 1613961) (lf 68726792429645)) (node (node (lf 1220629) (lf 136350717116456) (lf 1220629) (lf 1220629)) (lf 522450545680875540) (lf 16174948559) (lf 2056403)) (node (node (lf 51678791516174) (lf 17046683715) (lf 51678791516174) (lf 51678791516174)) (lf 68723570860061) (lf 53332555702301) (lf 140204578824383)) (node (lf 1035927981531660455) (lf 35738289143856) (lf 4280131071041755185188) (lf 3309863))) (node (node (node (lf 2751537159) (lf 139647641436176) (lf 2751537159) (lf 2751537159)) (lf 1450033) (lf 1925325) (lf 9298226494919463764140)) (node (node (lf 954848892909928580) (lf 138550545711156) (lf 954848892909928580) (lf 954848892909928580)) (lf 34088551759894) (lf 14698586323) (lf 17114783959)) (node (node (lf 29140078370853) (lf 15772336214) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021045) (lf 139103053717661) (lf 141304358772929)) (node (lf 97318121824393) (lf 9445602264933595545776) (lf 495453140528414790) (lf 3309875)))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 1106053) (lf 1106053)) (lf 483375) (lf 15369543813) (lf 132506789404901)) (node (node (lf 9961593105863934074886) (lf 12080021539) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 132504104607917) (lf 15906611405) (lf 132507192107185)) (node (node (lf 117657878806662) (lf 123158187999296) (lf 117657878806662) (lf 117657878806662)) (lf 106115288703145) (lf 9076798001593970114710) (lf 2072701)) (node (node (lf 810742502202318980) (lf 15435915366) (lf 810742502202318980) (lf 810742502202318980)) (lf 69823350956091) (lf 140202833862871) (lf 3285391))) (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (lf 7315365933) (lf 127008023109831) (lf 136905372803241)) (node (node (lf 1812111379) (lf 98967321215016) (lf 1812111379) (lf 1812111379)) (lf 12282405043) (lf 16040730831) (lf 1007715)) (node (node (lf 88521223397525) (lf 15302418532) (lf 88521223397525) (lf 88521223397525)) (lf 16845873339) (lf 6376087579) (lf 1153060609606910140)) (node (node (lf 88859811120685952352403462) (lf 17047617662) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200686117051) (lf 15101321377) (lf 3277077))) (node (node (node (lf 4765048839) (lf 98965710602256) (lf 4765048839) (lf 4765048839)) (lf 7449468967) (lf 1044949476048404616) (lf 13429720636300764741676)) (node (node (lf 3557007381) (lf 105565196386356) (lf 3557007381) (lf 3557007381)) (lf 101716973625493) (lf 16174948557) (lf 1728691)) (node (node (lf 106113677893777) (lf 15302557796) (lf 106113677893777) (lf 106113677893777)) (lf 35738221912093) (lf 12839492372788972978204) (lf 9445881521099733975230)) (node (lf 1384489) (lf 106115691421873) (lf 130307497435301) (lf 3244331))) (node (node (node (lf 9740061023700435124228) (lf 100066027552796) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 35737416605737) (lf 1794243) (lf 13503516619794991923246)) (node (node (lf 5838659603) (lf 13087719478) (lf 5838659603) (lf 5838659603)) (lf 101717107859607) (lf 14698569875) (lf 16577650871)) (node (node (lf 55528088969221) (lf 139652339056726) (lf 55528088969221) (lf 55528088969221)) (lf 139101174472885) (lf 1826911) (lf 141304224686305)) (node (lf 97318121808009) (lf 9445602263833815416992) (lf 495453140528185382) (lf 3211583)))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (lf 1433773) (lf 8412670172895966150788) (lf 136905372803303)) (node (node (lf 113261375774854) (lf 1597475) (lf 113261375774854) (lf 113261375774854)) (lf 132503030800529) (lf 5436465223) (lf 141303419347121)) (node (node (lf 1476558856) (lf 15772155968) (lf 1476558856) (lf 1476558856)) (lf 1116998273120780468) (lf 1843415) (lf 68727329366109)) (node (node (lf 1026919682631049348) (lf 138553901154406) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 4362592303) (lf 1008928926708973774) (lf 3178761))) (node (node (node (lf 11074183301) (lf 3342701) (lf 11074183301) (lf 11074183301)) (lf 12684992677) (lf 1630405) (lf 909419)) (node (node (lf 10403094675) (lf 14228455464) (lf 10403094675) (lf 10403094675)) (lf 12282388627) (lf 14966972559) (lf 811059)) (node (node (lf 121506840682637) (lf 1597547) (lf 121506840682637) (lf 121506840682637)) (lf 16845856923) (lf 14832853147) (lf 2089087)) (node (lf 100616656707719) (lf 140200551866551) (lf 6913040483) (lf 3293467))) (node (node (node (lf 10134610055) (lf 13087408144) (lf 10134610055) (lf 10134610055)) (lf 16040468655) (lf 876621) (lf 132507057823917)) (node (node (lf 99516339626131) (lf 117659824472116) (lf 99516339626131) (lf 99516339626131)) (lf 828761849185206420) (lf 15101206673) (lf 8121131061)) (node (node (lf 123156108116112) (lf 1966292) (lf 123156108116112) (lf 123156108116112)) (lf 68723570810925) (lf 139103053766813) (lf 141304359002361)) (node (lf 26940786647049) (lf 141300197744817) (lf 1062975421309026468) (lf 3178801))) (node (node (node (lf 9731907717) (lf 14228357148) (lf 9731907717) (lf 9731907717)) (lf 11215908654132681343016) (lf 5436448837) (lf 132507192058031)) (node (node (lf 3691175943) (lf 125356540198966) (lf 3691175943) (lf 3691175943)) (lf 7010591510958326464662) (lf 121510330785941) (lf 8523849851)) (node (node (lf 88255274378863047984037892) (lf 15772418144) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103915996946589) (lf 53332690001999) (lf 141303956250817)) (node (lf 101716705222793) (lf 811075) (lf 135805189808295) (lf 3178821)))) (node (node (node (node (lf 1409359877) (lf 3162451) (lf 1409359877) (lf 1409359877)) (lf 1925295) (lf 12027664488512300269574) (lf 136904835915945)) (node (node (lf 360297316978098184) (lf 15301640227) (lf 360297316978098184) (lf 360297316978098184)) (lf 1466419) (lf 6375989319) (lf 9445818464107210014896)) (node (node (lf 50029725442067) (lf 139650862661696) (lf 50029725442067) (lf 50029725442067)) (lf 4228358203) (lf 2040021) (lf 563017031415988284)) (node (node (lf 30239321546759) (lf 16643981419) (lf 30239321546759) (lf 30239321546759)) (lf 69823216705591) (lf 1144036915530088654) (lf 3195149))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (lf 15906218125) (lf 1630345) (lf 1958123)) (node (node (lf 12013723795) (lf 126455112319016) (lf 12013723795) (lf 12013723795)) (lf 270245118056103956) (lf 53331750412305) (lf 2023651)) (node (node (lf 8117414155484147122316) (lf 16643981379) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738222026781) (lf 68725987057755) (lf 69827176415294)) (node (lf 127005875364007) (lf 1144019321196298414) (lf 59930162520101) (lf 3309861))) (node (node (node (lf 13355901063) (lf 15771762704) (lf 13355901063) (lf 13355901063)) (lf 12819226767) (lf 12175328519692063703106) (lf 139104127590605)) (node (node (lf 117108525670533) (lf 12080472116) (lf 117108525670533) (lf 117108525670533)) (lf 34638307581975) (lf 6107619411) (lf 17114800375)) (node (node (lf 319523) (lf 123159664394326) (lf 319523) (lf 319523)) (lf 106115557187765) (lf 123709890863261) (lf 141304358969585)) (node (lf 468400752277356552) (lf 141300197728433) (lf 57731273252903) (lf 3309873))) (node (node (node (lf 9887797121271134789636) (lf 126454307012636) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 132503030849705) (lf 7315497029) (lf 140203773452495)) (node (node (lf 5838659603) (lf 16107618358) (lf 5838659603) (lf 5838659603)) (lf 9076653869361651826838) (lf 1761367) (lf 8523833403)) (node (node (lf 125905692598437) (lf 139653010145376) (lf 125905692598437) (lf 125905692598437)) (lf 7084401006900703232156) (lf 6510338127) (lf 9482770504547611443392)) (node (lf 8560118005452542083208) (lf 1859779) (lf 9076843046387410583718) (lf 3342661))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbfa4dbc3930791 0xbea17bc2f70d86 0x60416d42ff855e 0x1bdc39f49b981ba) (w 0x4e24dec3a71377 0x8824dfc2370472 0x1cfa4e0c3af076a 0x123404449c38d62)) (q (w 0x271e2bd850a938b 0x27262f686b705c9 0x16a24dec5811379 0x1ac00649cb8a8a) (w 0x1b342fd49cd80ce 0x24405249cf8d86 0x1d2a048c4730116 0x49a4e8c6c10d8e))) (q (q (w 0xcb609d8141065a 0x141a4e9c6b305c5 0xa8417149d58d72 0x1cb24ecc10713af) (w 0x1bdc38f49db8e02 0x277e06782c293bb 0x236a4e3c0f5138d 0x278647188e70ca6)) (q (w 0x255c4ad8653129d 0x27962db85e693c7 0x23944f3c51f11a9 0x27ae28f890a93d3) (w 0x1d7439849ed9236 0x194c4ed49ef8e02 0x247448f89191222 0x27ce424880a93e3)))) (q (q (q (w 0x27ba4fac7010e61 0x194c2e849f786de 0x1ac439d49f98816 0x1cba4fec50513f7) (w 0xe5439f49ff8e02 0x1e3e3c787a69403 0x25c23d3c75b13e9 0x5ec1104a038c0e)) (q (w 0x281e36182d4940b 0x2572504c2870441 0xfba505c9551382 0xa841624a0d852a) (w 0xb1c35682be941f 0xb1e3298734857f 0x117c3e9882d1021 0x19ec1104a11842a))) (q (q (w 0xbf250ac63f1427 0xacc16a4a17836e 0x129c4fe4a1981b6 0xa541f344a78946) (w 0x286e1b7873093fb 0x1f5250ec33b0e61 0xbea3eac2150f2a 0x270c2824a1f8dd2)) (q (w 0x5ec4e083e69443 0x1adc2e24a2386de 0x289e1bd8730944b 0xedc1dc865b0441) (w 0x28ae38282209453 0x283a516c3890795 0x8c41104a2f8dae 0x25064a0801a9463))))) (q (q (q (q (w 0x15a4519c6590e69 0x28de2bc85aa946b 0x180251cc2b70035 0xbda51dc1b90dda) (w 0xedc1104a3d8362 0xb6436784fc947f 0x1bca520c1830816 0x80a521c6df0eae)) (q (w 0x191439a4a45852a 0x292637e873e948f 0x8023e9c7d30429 0x1a1a525c6210376) (w 0x28e417e4a4d8966 0x28e60dc86ed085a 0x1a9a527c29507d9 0x141a528c65b0516))) (q (q (w 0x1bbc17e4a539386 0x80c11d869e94ab 0xa541004a578c62 0xe541704a598c62) (w 0x242c3bb895694b7 0x25743af895694bb 0x29863b4895694bf 0x1b42531c40b0ba9)) (q (w 0x27cc41d4a658e16 0x7624f9c66f08be 0x1acc5004a6782ca 0x15e452dca5b14d3) (w 0x29b61cd83ca94d7 0x1e22537c7010e95 0x343e78a71908a 0x175411d866494e7)))) (q (q (q (w 0xde41104a758ba2 0x29c44064a7786ce 0x1c72538c45f001a 0x281416b4a798c8a) (w 0x29ee15082c0940b 0x170a53ec8451019 0x15e42824a7f8d5e 0x2a0e32f85d09503)) (q (w 0x882542c2a105c1 0x17121b4c36906fa 0x1e543c94a8782da 0x1e5615980c48f27) (w 0x1b42544c0d70035 0x5b40ec4a8b856a 0x2a3e15a8220951b 0x1b42548c3951509))) (q (q (w 0xeb41f44a938e06 0x12ac32e8472952b 0x12ae1fd86a50d3e 0x2a5e35282350d39) (w 0x199a54cc34d0791 0x255a54dc69d152e 0x2a7628f843b0d4a 0x252a54fc7090441)) (q (w 0xd341e64aa18a3e 0x15e407d850a9547 0x2a9e1298a9c954b 0x1841858aa9838a) (w 0x2aa60308aa89557 0xf32556c0f50231 0x27a41a68a9d04ce 0x27ac2fa85f10de2)))))) (q (q (q (q (q (w 0x17d45558aa9060e 0x147c4ae49e98be2 0x2a760f28a9c9553 0x27a62f885f513d2) (w 0x462555c0c7027d 0x27a43794aaf81d2 0x16b24f4c5f10dc2 0x1e240064ab1897a)) (q (w 0x94c1f34ab38f16 0x12143334ab584b2 0x1a9255bc69f0d4a 0x1b408c4ab9897a) (w 0x2af62758a649577 0x45255fc7d51085 0x11fc38d4ac181d2 0x2b1615782d29587))) (q (q (w 0x882563c2af11c1 0x29cc10a4ac9836a 0x2b2e322871a94e7 0x1d523e7c7cf0429) (w 0x1abc2e04acd8712 0x2036406845e959f 0x882568c35f0441 0x2812569c37706ca)) (q (w 0x281632186c9065e 0x8840e287051515 0x1a9454b825303ca 0x2b5e11b82d495ab) (w 0x2b1256cc29f05b1 0x1e244e64adb860e 0xc1c17f47898f16 0x273633085d28f17)))) (q (q (q (w 0x1cfa56ec0f305cd 0x1e0c0064adf8d66 0xdc54447838f0a 0xc1c5698adb05aa) (w 0x3043684785855e 0x2b861d9874c9513 0x2a7a571c0e90a15 0x15bc2d44a9f8c86)) (q (w 0x2b9e036885a95cb 0x4623c2c1bf0f09 0xad419c4ae981ee 0x2bb6063811495d7) (w 0x1d32577c39305cd 0xe241734af18e02 0x2bd62148aa095e7 0x2a9e2f885f5154d))) (q (q (w 0x944337838f157d 0x221255fc73b0e7e 0x13745404af7819e 0x25544ae895715aa) (w 0x17cc20c851f0876 0x2a9c0e282eb15e2 0x17d42f886f300c2 0x1bcc2fa8a9d0dc2)) (q (w 0x17c657a85f10dc2 0x17c22f9c2a105c9 0xb922f8c51f14c2 0x175254ec5090d72) (w 0x15e42d44aa7882a 0x255c3af895d15ab 0x10a44a54af58a92 0x256c4f48af515f3))))) (q (q (q (q (w 0x2be257ac5f10a3e 0x6643af895d14d6 0x23c42f8895b13d2 0x255457a88770f0a) (w 0x255c28f83fb00c2 0x256c4f48a5d0a3e 0x297a3c2c5f10a3e 0x34408d4a5d954a)) (q (w 0x2afc24d85aa94bf 0x176c39d8aa304de 0x1ddc48589531132 0x255c3af895d0dee) (w 0x255c3af895d0af2 0x297447881b9116e 0x27a43c288d50832 0x17c657c85f112b6))) (q (q (w 0xbea3c2c6b30e3d 0x15e446549e9853e 0xadc3684a5d9172 0x147c2f84a6b89d2) (w 0x2bd63b486a48be3 0x130a57cc3931509 0x210457dc82d1036 0xcdc19a86d095fb)) (q (w 0x7141db8754866b 0xf3219bc21d0e12 0x1ac42824aff84ea 0x2b461b58ad09603) (w 0x13c2581c2370705 0x8641c34b058182 0x14844a643818702 0x17c4583c51f070f)))) (q (q (q (w 0x2c2e18386f29613 0x1cfa586c3530799 0x170a587c58b0736 0x2c4e1628b118d6e) (w 0x2c5635284850d3d 0x1b4258bc25b012d 0x11c43208939160a 0x1ad42f34b058c86)) (q (w 0xa045684b198a12 0xb4a140c3ed07d2 0x8d439786c90462 0x85c10c83bc9637) (w 0x2c7e2dc85fe963b 0x43a590c6e10c22 0x2b42591c011001e 0x882592c36f134a))) (q (q (w 0x1fe2593c36106e2 0x2ca640b87f99092 0x864158819305a5 0x2cb625986849657) (w 0x2cbe335866d1421 0xfb2598c5b90bf5 0xec45934b338506 0x2a5259ac3ed07de)) (q (w 0xa3c1418221164e 0x18b44ce4a95966a 0x2ce63168956966f 0x26d259dc4190c05) (w 0x3a417e4b3d8b16 0xca45814b3f8332 0xfba581c2d705aa 0xed44e08ad1051a))))))) (q (q (q (q (q (q (w 0xb52140c1550502 0xa3c110428d8d92 0xfa41f783ad0762 0x2d0e0df82f89683) (w 0x8825a2c6d313b9 0xecc17c4b47875a 0x10042e24b498dd2 0x2d36369895a9697)) (q (w 0x1cba5a7c05d0389 0x9545184b518ca6 0xb5416d82b11463 0x1b143a64b5387de) (w 0x2d5e36682d696ab 0x2d6631284d50d49 0x325adc4910115 0x1bac2ff47938f26))) (q (q (w 0x2b425aec5b90c1e 0x18344c34b5f8506 0x2d8e0e182fc96c3 0xfbc1f683b115a1) (w 0xef619483bc96cb 0xbe433d86730391 0x28fa5b3c6e90e9a 0x63416b4a3f8772)) (q (w 0x2dae12e82f896d3 0x1ba438083b90e9a 0xbfc12c82fc96db 0x1c141108b6f855e) (w 0x16dc2f44b718d7a 0x2d0e3768b4296e7 0xef25bac6ed05fd 0xb5a1dec2ff16de)))) (q (q (q (w 0x9d44304ad795ae 0x2dde51f82fe90c3 0x1cca5bcc5b70bd9 0x1bdc5874b7b8dea) (w 0xabc1de82d496fb 0x2dfe13a8862877b 0xbfa5bbc6e916ed 0x29da5c0c3b30dd2)) (q (w 0x1d325c1c2af16da 0x146c4ac4b85953e 0x2e2602e82f8970f 0x2e2e32a84070ba1) (w 0x2e361b983630441 0xe1610b821d0709 0x17e25c7c6c90e99 0x1bdc39e4b918b72))) (q (q (w 0x1d3c33d8a9e9727 0x29f43fd4b958ea6 0x2d7c5a04a7d88be 0xa3c1f74b5f96ca) (w 0x1b142eb4b6586d6 0x18f43974b978e5a 0xfa416a8b530d92 0x1af43a94b5386de)) (q (w 0x162c4dd47518ea2 0xcc11c81928ea7 0xd601a89c49733 0x1c3202cc059162d) (w 0x18fc343470d8c86 0x10ce1fd84328d0f 0x13c22ddc3ff0b75 0xfe420b44f187fa))))) (q (q (q (q (w 0x1a1631f8684882f 0x1992331c63d0cc5 0x18f433346658c7a 0x271631f8a4c8ccf) (w 0x2c2a3c5c6e30f15 0xc0c5c04a4d8dc6 0x2c5e31f8b2c9617 0x193a328c6350ca1)) (q (w 0x57c0d5464f8c6a 0x6be0af81ae8357 0xab20d6c15f0359 0xfd427142ad82c2) (w 0x107e1f9841e89c7 0x5d2210c3f30841 0x18dc338417582ba 0x100e1f884028ce3))) (q (q (w 0x5da337c6370cdd 0x5740bc417782ba 0x292e03a8a4a82f3 0x2c6a577c10715dd) (w 0xa2c52b4b1b86f2 0x12ae10d84aa94af 0x28e2140c7670501 0x161c2534a3987f6)) (q (w 0x2cb62a485a8894f 0x242597c637165d 0x1e440064091802e 0x1e1e3c3800c8f23) (w 0x852006c78d0019 0x1f3410a478d8f96 0x8563e882148f97 0xab23e6c7e50559)))) (q (q (q (w 0x1f8c15647d18fce 0x1f8e404845e855b 0x117a3f2c80b08bd 0x204422f47e7901e) (w 0x117e409845e9013 0x138a405c82109c5 0x211c3d144e3903e 0x1f0642387c08f47)) (q (w 0x20e2400c8471001 0x211c3c6480f908e 0xab642382ac8f1b 0x138a3f1c8470fc5) (w 0x21243cf44e3908e 0x1eb642487ac8f3f 0x1faa3ddc8490f75 0x212441847eb9092))) (q (q (w 0x1e1e42487869023 0x1f923e5c8490f95 0x21143cd47e59092 0x1ef642287bc8f37) (w 0x1fea3e2c8450f89 0x211440147fb908a 0x1f3642287cc9007 0x1f723d0c83f0f41)) (q (w 0x20fc00647dd907e 0x85641f8214801b 0x1ea23f3c83f0fcd 0x20b43d847a9905a) (w 0x1ede41687b68f63 0x20123fec82d0ff9 0x20b440d4805905a 0x206e41688289027)))))) (q (q (q (q (q (w 0x20223c8c82d0f21 0x1fd43e44809905a 0x1e763fa879c8f93 0x6a3f0c7f50fc1) (w 0x11a400d47f59272 0xff61fe801a88d3 0x6a1fcc3f90035 0x24dc00d481f912e)) (q (w 0xfee1fd801a9043 0x6a1ffc3ff0035 0x11bc00d446388c6 0x20a6497801a88df) (w 0x6a416c9230035 0x251400d48319212 0x20fe4a4801a9073 0x6a422c93d0035))) (q (q (w 0x23bc00d4847924e 0x225e495801a9093 0x6a469c8d30035 0x21d400d485790ae) (w 0x6600c84728037 0x11ca009c01308e5 0xc3c5114017802e 0x246007809088e7)) (q (w 0x276243ac16d1625 0x5b42e348ef8726 0x5b451282c09213 0xd2c1a688889247) (w 0xa941518a72924f 0xafc161816b1257 0x248e36e8922925f 0x4c00b80191281)))) (q (q (q (w 0x41c17149379342 0x17fa49ec3931273 0x25260dc89458dda 0x288e32a84d10d39) (w 0x198c512c23d0e61 0x7fc11881969627 0x2e060dd86211496 0xb525cdc3a713b1)) (q (w 0x1b243848ad70706 0x2e7615082c28707 0xf225cfca3f143d 0xd2c1e64ba18736) (w 0x2e961a58ba09747 0x28425d3c6d5129d 0x171431a822908fe 0x19cc34f4ba98b86))) (q (q (w 0x9841dd4bab8c36 0xeee3808a6f0e9e 0x16262c485851011 0x264a5d6c18105ad) (w 0xd4c4364baf8c0e 0x2c4c3964bb1869a 0x1b4c36a898a9627 0x1b5436b88da9767)) (q (w 0x19cc30d89ce976b 0x2ee620085c0976f 0xfb25ddc1b90bf5 0x100427e4bbd8762) (w 0x95412f80a2977f 0x2f0e01b82d29783 0x884595cb2b0562 0xfbc1f48b1b04aa))))) (q (q (q (q (w 0x8ec3314b1b96a6 0x1cbc39882d3091e 0x28aa5a9c6bd0d86 0x28ae39a8731046a) (w 0x2f160ce81a314e5 0x2c6a5e3c7010e9d 0x8ec0c94b1b86de 0x1b2416982d5006e)) (q (w 0xb525e4c7350e62 0x2aca595c2b11656 0xe241f24bcb81da 0x29262b98a48979b) (w 0x46a5e7c0d71059 0x6845b94bd1819a 0x2f562ba85a897a7 0x2f5e08c82df03b9))) (q (q (w 0x1d2a5ecc0ed14e1 0x7625edc6690ade 0x21ba5eec15f02ba 0x1e4a428c851029e) (w 0xaa41714bdf81ee 0x16a25f1c0ed17c3 0x2cfc08a4be58ae6 0x1b9c5e34b3f83b2)) (q (w 0x222c0a7886697cf 0x2fae075811497d3 0x24da5f6c3031589 0x1ae41714bef8b26) (w 0x2fce382873097e3 0x1fb61ae82150fd9 0x2f925fac00d0f5d 0x5bc2014be58a82)))) (q (q (q (w 0x2fde36a85c10b86 0xb540b280c7167d 0x1bbc1578303158a 0x4b6064812c967f) (w 0x2fe607680c90229 0xe445eb87890f9d 0xf341a783cb0716 0x1fb23c4cbf917ba)) (q (w 0x123c3984bd7845e 0x2ff6064879097f7 0x4c00b80191061 0x300635982e097ff) (w 0x20fa601c19f05c9 0x30164d48013002e 0x20604080770151 0x2a2603c75d178d))) (q (q (w 0xc0c17d44c98992 0x302e1d0873e9813 0x303603380f10231 0x5740b185c3113d) (w 0x2f2e07b8bca981f 0x2f7a608c0f305c5 0x46c5fc8119019a 0x304e0ea811897bf)) (q (w 0x18d431d871d1345 0x305e2db81ae982b 0x100a60cc63b0e35 0x77c2e38c1b80d6) (w 0x307e37d871e983b 0x144c4b54347868e 0x91c125873c9843 0x91c12587409847)))))))) (q (q (q (q (q (q (q (w 0x309e3ae89fe984b 0x9ea614c6690d45 0x29c2105c20b0422 0x27045f34a7181e2) (w 0x30ae3b88c270cb6 0xb6c16c82af0635 0x46402581da985b 0x20443ec4c2f80ce)) (q (w 0x8a423d827b0ca2 0x1f8c41786509863 0x18d4114847b1867 0x30de03581da986b) (w 0x242a619c6351865 0x144c43b4c398a26 0x30f61148c329877 0x91c1228c011845))) (q (q (w 0x30fe337873a9803 0x2ea4620c6af0b6e 0x20ec13d8209044a 0x1f5a621c7e50fb2) (w 0x171a622c27b0f1a 0x1f8c40a4c478052 0x266c49d8c498986 0x1f941fb8bf69897)) (q (w 0x313626188170ff2 0x313440e87e10415 0x8a4328420b8986 0x313e28989568fc3) (w 0x82a628c51312b9 0x205c40887e10aea 0x82e1e084990986 0x314e28980f311e1)))) (q (q (q (w 0x46406382d9055e 0x171c0b281d70236 0x1b54105847708f6 0x144c478420b86de) (w 0x100c3c987fe98ab 0x31661f8802918af 0x316e157830305a9 0x46c08c80c718a6)) (q (w 0x16a41b7820b00da 0x18e45fb420b8b5a 0x20443f08c4d18a7 0x317626188170ff2) (w 0x29ba62fc2751871 0x1bac3398c618eb2 0x318e47f88f9120a 0x319624c857518b9))) (q (q (w 0xcec48581430791 0xabc06382d90a26 0x75c631811b0232 0x17042e385b702ca) (w 0x1b54632847708f6 0x7541724c658ade 0xa408d4c678232 0x5bc03585c718d3)) (q (w 0x319c07680f70f0e 0x1f846078bf70d6e 0x205c22e87f91022 0x117636a84c318ba) (w 0x170435b80f318cd 0x319422e847708f6 0x160462f84990daa 0x82e2d485ad0416))))) (q (q (q (q (w 0x241447e8c2b11fd 0x2b660b28ad89857 0x16ea62ec6390b85 0x29bc15786d10ce6) (w 0x139438086e70eb2 0x31ae3ac8be698cb 0x245c4758c65123d 0x1f3a632c90b1232)) (q (w 0x244a636c3250f9a 0x29bc334867317a6 0x246448f87590dce 0x31c6337873c98df) (w 0x2e52639c51312b5 0xc0c1d983e706d6 0x1adc2f64c758eca 0x434085883898ef))) (q (q (w 0x82e1058c7298f3 0x31ee123824505cd 0x1aea60cc6351831 0x76a63ec66f0b6e) (w 0x1c9263fc15f02ba 0x320e3248c81844e 0x130a642c341183d 0x1bec409871b0c8e)) (q (w 0x306413d8c450fbe 0x16b424c86d51906 0x1f4096835a990f 0x205c3cf87eb0f0e) (w 0x1f603580670986 0x24c432286730d45 0x251c2f585c10eca 0xfc41fb893b120e)))) (q (q (q (w 0x15d4624412d87e6 0x12f409684991832 0x1c6a1adc6d50b5a 0x17ae3238477159e) (w 0x321c125824506b5 0x1b542d685eb04ce 0x100c3fe87de86b7 0x58c10685c504f6)) (q (w 0x320c1ad800302ba 0xd6e36a85ad0bd6 0x126460c8afb0fa5 0x1b5464285ad0bd6) (w 0x1fae59484c28f3f 0x5740b185c50806 0xd6c134879f0006 0x16b42f584991906))) (q (q (w 0x16fc35d435b8daa 0x2b3e5fa80d48b7f 0x5bc0ed8c170b89 0x31fc4048a710f8e) (w 0x251c58588ec9653 0x3c462c8b2917eb 0x2b462f857501e6 0x46c08c8c7f01d2)) (q (w 0x17ac1ad806d04d6 0x30642d684990b02 0x30b2105c6d50416 0x82c2d4435b82ca) (w 0x2ca663189028417 0x2dca60bc04d0bd9 0x170a125c24b048a 0x318e36a8c5f8b6e)))))) (q (q (q (q (q (w 0x321e1818b2505b5 0x129624f84a50bcd 0x1e4a634c06b18d1 0x5bc08d8119015a) (w 0x319448e4c8983ae 0xdbc1b6888898cb 0x32361b78c5a9917 0x170a60bc04b182d)) (q (w 0x31ec0eb86b71862 0x100a647c11918ce 0x11ec3f04c9188ee 0x1ffc64885c71927) (w 0x20ce55987931066 0x32561068c31181d 0x170264bc6730d49 0x4840a54c998b6e))) (q (q (w 0x311e0b78c469937 0x20dc3c18c89186d 0x29dc16c4c37905e 0xabc643891d122e) (w 0x32763fc8c90990f 0x327e181836f1589 0x321a650c9a3122a 0x26d2651c11b018e)) (q (w 0x9ea652cc9f1616 0x12740474ca78fb2 0x9ec10483ab029a 0x1e963f887a50fb6) (w 0x1fcc13d82090755 0x23c3d1878f0fae 0x2bc0a48147093a 0x45403587a51566)))) (q (q (q (w 0x130a3c7cc0d0232 0x2bc222ac45908aa 0x246448f867b0772 0x1e8e6438ca5123a) (w 0x4c00b80191091 0x30ac299848f0b2a 0x23f41b789ef13fe 0x1e9648188eb120a)) (q (w 0x245c48f8a2913fd 0xc0c165891d1232 0x1fc6157830105fa 0x323a3f9c3b307cd) (w 0x1dc447f484980da 0x30ca514c90311d6 0x2ea42e182090902 0x11f424085c69857))) (q (q (w 0x32a6064854e990f 0x20343f38ab3104e 0x24ec3b889069957 0x2cc2714cad9286) (w 0x126c63e4caf8a52 0x32bc39f873b18da 0x1f5c37f80ad101e 0x9ec62281190236)) (q (w 0x59411281d71942 0x20ea63ecc250576 0x1cec24d866f193a 0x170c2e386af18d2) (w 0x30c464a8c7d18c6 0x31f62d58c250daa 0x328c5b783031871 0x1b408c80e90dde))))) (q (q (q (q (w 0x1cfc3578c2a993b 0x66418083891492 0x3a464e816503b6 0x1b425f811918fe) (w 0x160461285ab18fa 0x1b5451486ef055e 0x1e1a650ccad0416 0x4643ec80f701da)) (q (w 0x8940eb816f04f6 0x2f646334ca382ba 0x171c35b863918d2 0x321c61e8c0f0b86) (w 0x126c3374bd9985e 0x31a4559873b107a 0x171c61780ed0d5e 0x328c6478c630b86))) (q (q (w 0x300436a8c31192a 0x324c6208bf69863 0x322461b87ff1086 0x2922620c47903a2) (w 0x31040ed8bd905be 0x31fc07b80ed17b3 0x30c403684bf0232 0x328460085810b56)) (q (w 0x310610586d5195a 0xfac621854110a1 0x1cfc39d83890936 0x23ec1b787310dea) (w 0x30c463e890311d6 0x14f436a8267192a 0x21462d58479184a 0x30c616c86c90e61)))) (q (q (q (w 0x240c4758c4386de 0x1b408d80c7193a 0x20ce623883298fb 0x20bc52483a10f19) (w 0x20cc31a8c93186a 0x14f463e8165185e 0x2b463f84bf04e2 0x9c603681190236)) (q (w 0x2b413880f717b1 0x12fc08c811b18fe 0x30942d5885100da 0x310410586d50b02) (w 0x17041b78a4684e3 0xfdc4a189071067 0x1b54620827107e2 0x30f2138c20b0a7a))) (q (q (w 0x20ec63848518902 0x18e450887e5071e 0x321c2e18c630d5e 0x1f5441b4bd98daa) (w 0x1cea61ac6350fc2 0x352620c63b0c6e 0x1abc39d4c7d8a82 0x31f4508849b17ee)) (q (w 0x8543ea87af0ffe 0xcec1e4838f186a 0x46c06380ad185a 0x5740eb816f0232) (w 0xf040e782bb02ca 0x16ac23c826f04d2 0xe3c52442159882 0x2afa63fcc3510a2))))))) (q (q (q (q (q (q (w 0x31fc2e18c630d5e 0x170a63fcc410daa 0x1cec1c786af186a 0x1b5463f849b0e82) (w 0x1ff42014c7f88f2 0x303c2e287e1106a 0x85463f800302c6 0x1b542c085ab08f2)) (q (w 0x9c413782690416 0x19bc2db8bf69913 0x1fec1c786ff0e7a 0x1f944068a111076) (w 0xe3c37f873e97ef 0x170461a8581191f 0x22541f883f708a6 0x9c4134826f1912))) (q (q (w 0x27dc4d342718daa 0x2462229c9a3122a 0x26ba644c7590eba 0x324e644891f0ee2) (w 0x151c64ac0f1159d 0x311c5384c9d815a 0x3286056852710a2 0x117c6558beb0f25)) (q (w 0x1d944da4ca38a4e 0x32be64989ad123a 0x1c0439882cd1705 0x329448e8917123e) (w 0x32bc3d286ef0f46 0x117c2a38ace8f47 0x1e4c00687af18fa 0x46408d80ed01ee)))) (q (q (q (w 0x14f455787a29963 0x32d633987509967 0x32cc65bc0f30231 0x316a659c16503ae) (w 0x32e62a08c391916 0x3243fd88250a9d 0x30e2412cc590806 0x4540638c73191a)) (q (w 0xfba65dccaf0f4a 0xb3c5f4cb0b17d2 0x150465c8c391916 0x322c1818be89973) (w 0x32e422f85471872 0x76c035806d0f26 0x3034075853d08a6 0x1364052445381d2))) (q (q (w 0x214e48c885317d3 0x2c2c4d78be910cd 0x76c031806d10a6 0x99c229849500b2) (w 0x14f43d187f10332 0x32bc3d280e90dde 0x32ec07487a31732 0x166659853d039e)) (q (w 0x1adc1548c590b89 0x321c6178c67022a 0x1643d1c0f308a7 0x82c13886d51966) (w 0x22b44fb889280b3 0x27dc4a347f19156 0x1fc402c8943120e 0x166138820b0a7a))))) (q (q (q (q (w 0x18e42e08c0d18b1 0x46c0568ca110a2 0x17e23f8c5270232 0x19cc30c88518852) (w 0x2fa62db8c1690a7 0x82c36a857f0fe1 0x314c3f247f183ae 0x1fe44088c7d0fc2)) (q (w 0x1eb626188170f5a 0x1eb2629c4e509f9 0x2b40b782750576 0x1eb60eb81190236) (w 0xe341e483210295 0x319e6068ab30f9e 0x16ac3d6845b093a 0x9bc134820b0fe2))) (q (q (w 0x46408d80ad02de 0x46c64e805903ae 0xaec0eb816f0232 0x18e461547ad8416) (w 0x1fc664385271946 0x204420187e10b8d 0x30ae26188170ff2 0x321c61787f10b56)) (q (w 0x31f608c806b0daa 0x20d461b881b1951 0x116441285c70fc2 0x45403581d518fa) (w 0x1b546438c2f0232 0x16ac6438c2a904b 0xcec1e447f18fe2 0x30de39883891857)))) (q (q (q (w 0x127463ec0eb18cd 0x1fc422d857f0b56 0x209436a8c2f04de 0x6ba3f8c27504d2) (w 0x1f842db882f0f82 0x31a40ed85c70b8a 0x30bc64387f100d6 0x9a410586d50f5a)) (q (w 0x75c65b47ad80b2 0x1f8462b85c68fe3 0x32766438793106e 0x1164293845d0b55) (w 0x1f8441a881b0a9e 0x31a408d85c7019a 0x20940768c9d00d6 0x1eb43f88c2f190e))) (q (q (w 0x9a413a820b0daa 0x1914396405980b2 0x303c22cc7590e02 0x117645588ad114e) (w 0x24ec4a384590b81 0x1641f883f71286 0x14f436a827108ba 0x12fc61f40598416)) (q (w 0x1fc13d809f0b46 0x1ebc40787a10fba 0x3540248be90f56 0x46408d80ad159e) (w 0x151411281d702de 0x12637b8c230a92 0x1f2c2be83a11375 0x16dc0d787c30fca)))))) (q (q (q (q (q (w 0x311c2e286350452 0x46c0568acf18d2 0x308c36a81db0232 0x171a03fcc2f0dee) (w 0x1fdc13d84030c92 0x126c39d42718fae 0x317222cc57d0b56 0x89c38e445d8c6a)) (q (w 0xb7c63845a38c92 0x76c08c807f0342 0x1f5c41d827b00da 0x117422c87e30fca) (w 0x14fc2a282bb0092 0x1bdc2d18c230a92 0xab435d40498daa 0x138c3f182130c72))) (q (q (w 0x2b3c06a80f70f56 0x5bc08c811b015a 0xe3c1e4407f83ae 0x2f645088719055b) (w 0x12422c807f08ba 0x152429f85450576 0x1b5437b85a31846 0x1fe28989208093)) (q (w 0x138e27280e1177d 0x58c44c88690b8a 0x1c442df44e582ba 0x1c461578c088b7f) (w 0x32523d0c1bf15a5 0x5bc08c811b015a 0x1b5427282bb03ae 0x1eb629e854900fe)))) (q (q (q (w 0x16aa3d7c0ad159d 0x15fc63387dd893a 0x25423f0c79308be 0xec1fc47f18a26) (w 0x151407587e0904b 0x1524272807f0a7e 0x30bc36a845d0a7a 0x1f0c1c687ca8fc3)) (q (w 0x16dc38c81af0792 0x31a40ed85c50b8e 0x13943f0845d00d6 0x30bc36a853d0a92) (w 0xd041c683c88fc3 0x16ac24e814697b3 0x51e5ec8a110afe 0x4540358acf015e))) (q (q (w 0x151415d87e10232 0x1524272807f0a7e 0x30bc36a845d0a7a 0x1adc1c582e08fc3) (w 0x46c2e287d303aa 0x11743d78c570f22 0x3026076826f04d2 0x171c16f87190791)) (q (w 0x30240358c6903b6 0x9bc61787e108a6 0x13942a282bb04d2 0x14f42a4807f0daa) (w 0xb7e10580590f5a 0x91c3f0c2491935 0x117c138857f041e 0x343c987830f6a))))) (q (q (q (q (w 0x3622e84e501d6 0x6bc13d87c50fb5 0x171c12285b70452 0x1ac63481db0b8a) (w 0x23404f400d801a 0x6bc3e187e5097e 0x9463485c50b6e 0x76c08d80ad159e)) (q (w 0xaec006806d04d6 0x16aa006c45d09ca 0x9c43f1857f0f1e 0x464036806b08ba) (w 0x91c1248144804b 0x1ac56780af004a 0x30bc0068119022a 0x1e8a006c4e50576))) (q (q (w 0x9629e854909ca 0x2363248a7f0b45 0x1eb416f80250019 0x152403f84e50092) (w 0x14f402c85450a7e 0x253a006c6d50416 0x3600680258a26 0x64a024c1bf0601)) (q (w 0x19c57440598cb6 0x82e37a8458813f 0x20a2107c02703b5 0x9260098019002e) (w 0x31f2138c2291901 0x16ac24e8c1d02de 0x28443c687f70286 0xf2c18f8bdd0daa)))) (q (q (q (w 0x19cc3c0427b879a 0x9ea16fc74f0eaa 0x51a13dc3cb072e 0x19c56780af072e) (w 0x9ec08c811500d6 0xd441e58bdd0576 0x138c2e04147879a 0x51c31c89531102)) (q (w 0x151429f85490e32 0x51e1e6853d0daa 0x30740d787c90ffd 0x1ac0ef427b98c6) (w 0x1fc0a344e382de 0xd740648bea828f 0x1e343e987e90f22 0x764643827a86bb))) (q (q (w 0x30341ae8169045e 0xf2c18f8bdd0daa 0x254a13dc4e3079a 0xe5c1e5435d8a26) (w 0x139403f827a89cb 0xe4c15d814706ba 0x1eba0a3c00d0796 0x77408c811b0096)) (q (w 0x59416b45a397ba 0x66408a81d9018e 0xabc38882f901d2 0x16044dd478f8606) (w 0x1e3c1c483b318a2 0x1e3e61c8c550dde 0x31543d1c6ef0e21 0x103462947ad9872))))))))) (q (q (q (q (q (q (q (q (w 0x42c64688311216 0x1ed662a8c73021a 0x1ed23e4c0e31071 0x1eb63d680e915da) (w 0x1ed63c7853d0712 0x1eb41d88b25167d 0x1eb63c7853d1872 0x1cc437a85810e7d)) (q (w 0x28a448187a506de 0x1e3c3da87ad11d6 0x1e3e0a3853d001a 0x204227848d082d) (w 0xa6430c84290282 0x21644a8814f09b2 0xb940d0851312ae 0x4540638acf0552))) (q (q (w 0x3cc1b6809f0576 0x1b40318bdd1876 0x138c03f85a31872 0x20629e807f8576) (w 0x202246c76507d5 0x32b441940818a92 0x1eb61f883f71286 0x27bc398820b12b9)) (q (w 0x256c406877106de 0x2acc289895312ae 0x151c5fc8c390f5a 0x138c040807f0a82) (w 0x343c7809f17ba 0x1fe0a3853d0daa 0x46c0ef80c706b5 0x51e1c4873e8103)))) (q (q (q (w 0x2ffa040c1cf0101 0x5942e3420b922e 0x2acc2ba880c86b7 0x16a424c809f17f2) (w 0x20c4e0478f8b5a 0x13943cf47ad87d6 0x31343f18649120e 0x1b426188150aea)) (q (w 0x16a424c800d17ba 0x1fc2d685eb1832 0xf2c48347b58daa 0x2b42ba814314e2) (w 0x138c5ee81190236 0x17ac60c85a90932 0x1ed43edc6d50b5a 0x1faa3dac07f001a))) (q (q (w 0x2f5a3f4cc9108ee 0x76422e85c7049a 0x6ba3f5c31f17ba 0xfdc2db87c50f12) (w 0x11742e2824d0f9e 0x8bc1e58bdd03b2 0x30b40b285c70fd6 0x45403680c70fd2)) (q (w 0xe3419d81430102 0x73c15d83cd0796 0x303424c84e30daa 0x24746378c648103) (w 0x16b400685810102 0x1ed403f85a90ade 0x74c614812c8103 0x251c2e282990eca))))) (q (q (q (q (w 0x19143f283f710aa 0x130c6268c4b102e 0x12f436a806d0fd2 0x2fd4538412d8782) (w 0x46407480eb01e6 0x17ac2c08575025a 0x138c5ee86d51832 0x1e262d685a90932)) (q (w 0x1ed631a86390b81 0x31ca3f5c0f305c9 0x74c3f58b29193e 0x171c35b85b702ca) (w 0x1ed4096847b0b82 0x1fa636a806d0fd2 0x3cc0b28ca50f49 0x1fa408c81df01d2))) (q (q (w 0x1e242c08575195e 0x16a424c856f09c6 0x3404083c10b5a 0x2b643f5400d80fe) (w 0x19e4537407f83b2 0x1e2632d89fe8103 0x1d644fa47a586f2 0x205e00c83fa8fd3)) (q (w 0x193a006c00d0049 0x19ba419c809106a 0x183401248559086 0x2ee427e400d801a) (w 0x1e324fac6cb0b6a 0x1abc3fb871d0682 0x75c2e385c30806 0x2b66137826900d6)))) (q (q (q (w 0x3dc61687a111e5 0x76c62387af02ca 0x66456c81190236 0x1a8432289f50bf6) (w 0x73c15d86190ce6 0x2594492889b12ce 0x1364133887901c2 0x3de486827510b6)) (q (w 0x1ebc62c816f0b89 0x46408d8c17015a 0x128453e47a18b6e 0x17145bc8b730806) (w 0x1e8403581d703aa 0xaec07b89630b6e 0x1b544b289251136 0x19cc2fd40f78c1a))) (q (q (w 0x7644b181990c32 0x30b44fa816518c6 0x3dc1e6833b0e32 0x151429f887901c2) (w 0x243436a81cf0a92 0xe2457840f78c1a 0x29dc19d867b0792 0x3dc4b687e90eb2)) (q (w 0xf2a07bc90d12ce 0x20f4338826904a2 0x2de4250841f1006 0x23cc04f81a117a6) (w 0x183437286e912c6 0x19ec53b47a18e6e 0x27d63f4875914de 0x9d4134826f0f3d)))))) (q (q (q (q (q (w 0x30b253ec60d0b52 0x1e7c070824d14ce 0xcec1a8806d10f2 0xf341e587db161a) (w 0x27d44b6879f94fa 0x1e8407b85a90ade 0x226c4b38969039e 0xab207bc60d121a)) (q (w 0x9bc3e942ad8682 0xe6450847db84d2 0x1f6c1e683cb06a2 0x14fc22c8809055a) (w 0x31fa4fac6f70a8a 0x9a430685ab042a 0x30f45fb421584de 0x299e13782690c1a))) (q (q (w 0x29f6070837b1859 0x151c643887902ca 0x149c2be8a6695b3 0x9ea10ac9f5042a) (w 0x8541e583950732 0xaec4fa896d15b2 0x2594492889b039e 0x856306890d0daa)) (q (w 0x16a213dc3990795 0x6fc2fd49f58b02 0x8544fa4a678cee 0x344b080f712de) (w 0x1e7a07bc00d1296 0x24342d4889b039e 0x2f4c4b142158c1a 0x19a433988f30f3f)))) (q (q (q (w 0x259c5e38a6f147e 0x1e8456cc7590c1a 0x8544b687590f4a 0x14f42d4856f12d2) (w 0x344b0890d01ee 0x1e863ac87a4842b 0x85600682151295 0x25bc574c53d13e9)) (q (w 0x3de00680f7042a 0x3cc08c81d708a5 0x1eb40a042159136 0x1b442d8299029e) (w 0x23cc10a84e30b46 0x21e41b680e118b6 0x27dc4a5896d0a92 0x24944b382bb0a7a))) (q (q (w 0x8563b286d50c1a 0x3cc08c806b0259 0x38462d88f30aea 0x126439b896506da) (w 0x8542d685eb0b52 0x252c30686d512d2 0x14bc03e871e88a7 0x1ac036812d0df2)) (q (w 0x1b542f584990782 0x9ac22a407d8c1a 0x2f7c559881d0f9e 0x2c2c53888f3013e) (w 0x46c07480ad019a 0x21e41a3807d0232 0x249444d82bb08a6 0x16a424c873712ca))))) (q (q (q (q (w 0x85464185ad0bd6 0x258436a860d12d2 0x4b6229887880fb 0xecc63a828f1729) (w 0x4b2135c7650dd2 0x2594492889b0f1e 0x138c36a85ad0bd6 0x16a42b7826b11e6)) (q (w 0x1f44b482150c1a 0x19a43cf407d92c2 0x183456c87510dca 0x4c00b8846825b) (w 0x462229c9670032 0x15bc2d380f31092 0xf9c18188f3025a 0xf0436a860d04ce))) (q (q (w 0x1d943d289c1042a 0x25b41b7896712d2 0x9ac09688f2842b 0x259c3b287a51382) (w 0x454063807e825b 0x258c47981a101e6 0x19e43a686e50dd2 0x854096853308a6)) (q (w 0x1e9461389c1091e 0x25b41b789f70e02 0x259c4b4876500fa 0x23ca03ec9610c1a) (w 0xdb40708c5b137a 0x25bc2a4894b10f2 0x1f44b789f500fa 0xf9a03fc00d01ee)))) (q (q (q (w 0x856181812d8762 0x183408d8c471961 0xc4621452f8daa 0x2940a78b990116) (w 0x216c2638093014e 0x23cc297806300da 0x88422c8283042a 0x1bd4382870308a6)) (q (w 0x1cc432286590cb6 0x73c15d853d0e6a 0x2594492889b12ce 0x27d43b8836f12c2) (w 0x1f44b7807f12da 0x36006896901ee 0x25ac018c51312b1 0x1d52006c00d00fb))) (q (q (w 0x28fc3a7407f8d8a 0x24e38087590f4a 0x1cca07bcc8f1421 0x29a4171452f8e0a) (w 0x1d944e08b948aeb 0xa0c4e08b848b47 0x316a3c7c765051e 0x19ba3cfc36d01c2)) (q (w 0x19cc58a47ad9082 0x1d94339878f0c32 0x29a6334873a9093 0x1cba538c807083d) (w 0x133c49b4ad98d1e 0x1c143974b29898e 0x15042a38c48967f 0x2ee633b8600970b))))))) (q (q (q (q (q (q (w 0x88453b865b0e5d 0x2f7e00b882497af 0x2fae2be85731019 0x2fd633a84250c01) (w 0x2fde4d480191809 0x27fa5fcc39315b9 0x14f42d44bff8eae 0x302626085ac980b)) (q (w 0x303614782830441 0x17fa60ec7a51381 0x6a614c50f0d96 0xfba617c0e101c6) (w 0x10ac40b4c398532 0x5c422442b8846 0xfea40bc99d0032 0x36c6174c3b81b6))) (q (q (w 0x15d61ca8574985f 0xf2a2ddc6410b75 0x2f0c16a4c3f872a 0x31365fd8bfe9787) (w 0x32629c6f70e75 0x19e454d4c558a32 0x315e33d874c9537 0x317632c856313b5)) (q (w 0x31960708ad305a9 0x315662a8aa10019 0xf9c1b58ae50b45 0x2f0c02c82d298cf) (w 0x16635e86c30e5e 0xf2a634c26d09c9 0xe4c1714c6f8496 0x2bc0904c7181e6)))) (q (q (q (w 0x129625285aa98eb 0x7f263ec04f083d 0x69c1704c7f80c6 0x6a417242e18722) (w 0x1f4c3e787911796 0x126c24b85e69903 0x802252c4a51907 0xee417c4c9584ce)) (q (w 0x9cc1e64c9b8362 0x32760d882f884e7 0x214a650c22d02e9 0x19a42f448538dce) (w 0x17e458485fa9947 0xd3438e4b098dbe 0x32a62058192994b 0x2bc2658c4b10865))) (q (q (w 0x15bc2824cb38dd2 0x32e6329872c996f 0xd8c5c68c0d1779 0x1bb45b14b419682) (w 0x1b94339878e96c7 0x32f632285d89977 0x231265fc6550d4d 0x16045964cc18ee2)) (q (w 0x9742fa81c89987 0x1d7457845f580c2 0x2d063b88b40998b 0x331e5b289c107d1) (w 0x32a202cc05916a5 0x2d5c2ea4ca9881a 0x332625e844e96af 0x332e16b8ad70325))))) (q (q (q (q (w 0x174a666c4e709f9 0x1bca667c6570312 0x185c3794cd18dc2 0x17ea66ac6e119a7) (w 0x16aa2f8c5f90be2 0x16e42e94cd78af6 0x336e31186f299b3 0x16e42e84cdd8ebe)) (q (w 0x2daa670c61119bf 0x70c5904b6b84c2 0x1b8c5c4878a99c7 0x12f4351478b855e) (w 0x339e02e81c899cb 0x33a61ba856713dd 0x1b8430885b90be1 0x129e25384a899d7))) (q (q (w 0x28c2254c057021d 0x94c0e44ced875a 0x33b66768ac499df 0x16a2678c4d50d4d) (w 0xf32679c53f0ae2 0x1422138c35104e2 0xfd41f98cf581f6 0xf9c10a8b4699ef)) (q (w 0x28361878a0c842b 0x20925a3c5b90da1 0x33e616d82d50566 0x13f267dc0cf0229) (w 0x19ec3a84cf999f2 0x33fe2bd85a899fb 0x340649085131249 0x136c2d94d0399ee)))) (q (q (q (w 0x341e21285f89a0b 0x1712684c6e50cfe 0x19cc3a54d0b8c1a 0xfcc5404d0d8dca) (w 0x1bac4284d0f87ea 0x19e42c8875090a3 0xfc40b68d0a9a23 0x63a1fbc6d707ee)) (q (w 0xdd439a4d0b8476 0x34561ba87309a27 0x1cca68bc5cf09f9 0xdcc3974d198ace) (w 0x298a68dc6610e02 0x102c2ec4d1d8b72 0xfd41f985089a3f 0x348e1508c109a43))) (q (q (w 0xf2a692c09d0231 0x19a42f34d2784ea 0x34ae37b8a009a53 0xf2a696c3a71a45) (w 0x194c2e94d2f8726 0x34ce20585d09a63 0xb0a695c5791a55 0x1a9a69ac2a10db6)) (q (w 0x194c59f4d37852a 0x34e612a86a2967f 0x1d4269dc395078d 0x180269ec4ad095e) (w 0xb0269fc6eb0852 0x2140544d41869a 0x351618886f29a87 0x351e380837b16a1)))))) (q (q (q (q (q (w 0x1a92476cd0311d9 0x12bc34f4d03898e 0xa8436b89de9a93 0x337e2058cde9a97) (w 0x1a8a6a6c56f0b55 0x342c2e84d4f9a7a 0x7fa685c6cb0baa 0x1bbc1804d518372)) (q (w 0x194c3ac872c9aa7 0x93c3384d558e02 0xfcc2bd85049aaf 0x1da43794d5987ea) (w 0x15643ad89da9ab7 0x357e0dc82fc9abb 0x35861c48267078d 0x2026b1c2af05ad))) (q (q (w 0x1f140d740818b22 0x359e11c818e9acb 0x14226b4c30505a9 0xfd41f9892501ea) (w 0x60c6b14d6b8a26 0x35ac4904d6d860a 0x188403c81fe9ad7 0x11842658a9a9adf)) (q (w 0x27541724a9b8ec6 0x4c00c882c9ae3 0x4ea6b9c955002e 0xb4a042c55f010a) (w 0x35d60c1813b8562 0x1a7a504c27d1411 0x1cd41b4867704fe 0x6d413f82009aef)))) (q (q (q (w 0x35ee37682f89af3 0x117a6bec6e50bf1 0x2a2a6bfc4810a4e 0x1b943004d818dda) (w 0xe945084d838ce6 0xec0c74d85873e 0x17b412781aa9b0f 0x16e44a44d898bce)) (q (w 0x363635682e29b17 0x363e1ba87710e69 0x14be11083690a5d 0xb8a659ca3f1965) (w 0x364e07d8d9193aa 0x1cb411e83290441 0x4c40b4d958e62 0x24ac1614817933a))) (q (q (w 0x264c2148b1e9257 0x2c7e3028b610c16 0x1cba6c5c6151b15 0x1c926cbc6c506ea) (w 0x36661ab82c1045a 0x294a6cdc4970841 0x22626cec3950af2 0x5846a04d9f8a3e)) (q (w 0x294a6d0c6db02ba 0x227a6d1c58b0736 0x182c303888d1ada 0xb5405a881e9b4b) (w 0x36a606d88989b4f 0x3272544c5bb1511 0x18944534dab8762 0x13f429e8b449b5b))))) (q (q (q (q (w 0x1f8c26f841e9b5f 0x22842f485ed0cd6 0x229c3fb86191002 0x303c2e286470806) (w 0x57c6d686bb113e 0x574003800302c2 0x1814451889502c6 0x22a46d8c6f70da6)) (q (w 0x38c5d64db39b3e 0x285e0868a16975b 0x106c3fb880f0ce1 0x191c5bc8b730806) (w 0x227c60788a10b8a 0x57c45386250c32 0x8340b1815d0006 0x226a407c6d30c0a))) (q (q (w 0x367c454880f0a26 0x319a407c8991b66 0x2f0c6d34c678eca 0x229c3b882149b4f) (w 0xdbc64f817b03e2 0xc1440788ab114a 0x85631888a683e3 0x22826d9c33b1741)) (q (w 0x18643d28cb31946 0x22940af88a70eb2 0x203c455860502c6 0x204c25284c28f4b) (w 0x194430c88351142 0x81c0b185ab114e 0x5740af81db00da 0x14f45bd4db58c0a)))) (q (q (q (w 0x15e423f8db496f7 0x3436a85c50b86 0x1e944568dad113e 0x58c0ae8215111a) (w 0x203c3028d9f1152 0x36b42ac8bc8801b 0xdbc3b981f11132 0x227440788ab0606)) (q (w 0x328c35141f1801a 0x170c30c86451142 0x57c6d6889f0daa 0x136c302816302ba) (w 0x2f741338275109a 0x18146cf88a90ede 0x3444e880f1156 0x3645381f11126))) (q (q (w 0x3600682151119 0x207c0f8cbad1131 0xbf40db8da9042b 0x7fa3d2c305055e) (w 0x22b2407c181005a 0x33b451f88931b46 0x7fc10082d102f6 0x207c08680531136)) (q (w 0x3445282f1101e 0x328e05a80e9060a 0x328c17c805d0429 0xc1415787a5016a) (w 0x224c14a88a68f4b 0x207c02982011b46 0x3a405a82f5101e 0x1ba44568305001a)))))))) (q (q (q (q (q (q (q (w 0x203e3d286ef1136 0x12f426a8a371139 0x19a445382950d42 0x57c60785e90c8a) (w 0x227c30386d502c6 0x367c45481831947 0x226c37488ad001a 0x1e9437688a10dde)) (q (w 0x2b441d88a3c99db 0xabc4528ced05a6 0x7ea407c80f060a 0x3d46d14ced84aa) (w 0x203c6d6c8931b53 0x1ba437788ad1136 0x146c44c47a58f4a 0x43a6dac89d101f))) (q (q (w 0xbe402e81b91512 0x28141e48389143e 0x35b418282af0676 0x22b437484ff0f4a) (w 0x2f40874a059b52 0x2a2617c8339036e 0xc141578a0505a9 0x22b43748c9b0f4a)) (q (w 0x281618282af1b52 0x95440f818103f5 0x6c45b782f90216 0x1bbc1828a17001a) (w 0x42c10a4c9b855e 0xabc3778305142e 0x7c210aca051136 0x8820f8c305055e)))) (q (q (q (w 0x13b4062833115ae 0x85417f81f1103e 0x226c3778a171936 0xc1415788a5140a) (w 0x2b4416a40c58f4a 0x1e9418282af114a 0x22b20f8c0c51126 0x2d2444d88a11946)) (q (w 0xec40d88c9b1af6 0x35b4062889303e2 0x22a415783050f4a 0x13f2062c00d1b3e) (w 0x22645a2853d1952 0x3140f8cc8d1156 0x1ba445682d70d82 0x22a415782d50676))) (q (q (w 0x22b410b8dad1b3e 0x856377889b0dd2 0x1a8422785cf1731 0x229c42684d9014a) (w 0x17b413a80630832 0x5740af8bdd03b6 0x224a198c88d02c6 0x314006833103e2)) (q (w 0x367c4548da50676 0x22b42c58a5283e3 0x141a3d2c3890772 0x145c44e4a058ade) (w 0x42c40f8b6918aa 0x8545b7889b021a 0x2e66062888d055e 0xcc2598c1bf1661))))) (q (q (q (q (w 0xcc264dc25504be 0x326c17c825b04a6 0x32344498b311142 0x1b5416b88ab113e) (w 0x8541578b6b0da6 0x367c454800d018a 0x2dac19888929937 0x8545ee8267001a)) (q (w 0xabc16b80c5111a 0x152463388a68663 0x99c4528281113a 0x7c426e86ba8503) (w 0x21a414088ad0dee 0xcc4646836d1156 0x85c0b082d505ae 0x2f7413382af16d6))) (q (q (w 0x5740ed806d109a 0x3144468c9b02c6 0x96c12c815f042a 0xa063d282f883e3) (w 0xa040df81f11141 0x8545b780e9055e 0x2cc444f41f19732 0x7c4305860d1142)) (q (w 0x22a4157821516d6 0x314446800d1b3e 0x22b46d98da683e3 0xec41dc805f1126) (w 0x2dac5b782f90c02 0x3415786ed037e 0x31c5608b6e842b 0x12a4132428183e2)))) (q (q (q (w 0x2f742f482670cd2 0x58c0af82f3016a 0x854450860b03e2 0xa0437780c5111a) (w 0x36b210acd9f1152 0x22b410a82f70762 0xa04377889b0dd2 0x38c06d881e842b)) (q (w 0x7c410a81bd1132 0xee4560830083e3 0x6f46d488ad0dd2 0xabc07180db103e) (w 0x7c406383031126 0x1b542e142159132 0x2cc4350889f0c8a 0x229c426867709b2))) (q (q (w 0x5745ee826704ea 0x2cc2140c6ed02c6 0x1834453889f0cee 0xcc645086ed0502) (w 0x2c7c44f842916b9 0x6fc14084a98c1a 0x22340068d9f1152 0x7c41818893018a)) (q (w 0x20f2140c89b0dde 0x1284338841f1006 0x57c39b85ed0bd2 0x182c1068163000e) (w 0x3144468d9f1152 0x1df43298416800f 0x144c28b80390916 0x136435086a5089e)))))) (q (q (q (q (q (w 0x18c20c8669109a 0x17b42f4826704ea 0x5740af8bdd03b6 0x22a4305889302c6) (w 0x367c181800d000e 0x226c45380c5111a 0x7c410a82811142 0x227c2058898800f)) (q (w 0x1a84227864518c6 0x19a4453884d09b2 0x99c13a80630832 0x2f740ed85ed0bd2) (w 0x22a40b1815d02be 0x22340068da5042b 0xc0c4498007018a 0xcc46cf88a903e2))) (q (q (w 0x22a40f883031126 0x314446800d1b3e 0x22ac4fc8898800f 0x62140c6d303e3) (w 0x209420384ed1526 0xcc632985d30ba2 0x1cec28b85811139 0x19d419888ab0dee)) (q (w 0x70c2fc88ad0cd2 0x2294254842910a6 0x183444f85b90dda 0xcc6453860b1142) (w 0x105e2e8853d1595 0x1bdc39d85791b69 0x12a63348673115a 0x207c110870b0031)))) (q (q (q (w 0x17440c681890caa 0x229444c840b14c6 0x17ec0e188a7000e 0x227c2dc85f9084a) (w 0x2284376800d0c1a 0x22346cf88a90c16 0x15ec44e47a5818a 0x15bc45689d10ec6)) (q (w 0x137435d85050dee 0x17e420c87a50da2 0x1bb40b181610952 0x182c45085b90502) (w 0x227c198889b114e 0x34062888d0c1a 0x7c41578d9f1152 0x183444f85b9001a))) (q (q (w 0x2234453860b1142 0x7c66cf88a9018a 0x316a140c653113d 0x2b44074833195da) (w 0x141a3d2c007114a 0x36a445649f993f6 0x228426c86a10ce6 0x1e944498215114e)) (q (w 0x21345ee8267001a 0x5740af81db00da 0x367c062888d03e2 0x1cec5bd85a893f7) (w 0x22743be857914ee 0x19a43538007114a 0x13643508673115a 0x57c0ed806d109a))))) (q (q (q (q (w 0x2f74453826702ba 0x7c444982151142 0x367c00680c5111a 0x2e144344b1f901e) (w 0x228425285ab0b52 0xbfc1f286ed029e 0x22540b1873f0712 0x21345ee82671146)) (q (w 0x5740af81db00da 0xc0c062888d03e2 0x22b400388a515a2 0x30143994b5d9616) (w 0x2d7437a86f71156 0x22b4407889d0af2 0x27ec58f8ad11616 0x16aa4fdc007114a))) (q (q (w 0x2fb420c85cf1992 0x1aa43588c0f1502 0x203c44e857916ba 0x2b443d28b0b115a) (w 0x18c003800d114a 0x7c40ae815f03b6 0x27ec32280c5111a 0x116457e866e8f4b)) (q (w 0x16ac2d484790e76 0xa044554afd8af2 0x1df2140c6d30daa 0x137440786d1153e) (w 0x15bc19b88ac963f 0x2c7c35d85050dee 0x17e42fd8419085a 0x88445584a90d4a)))) (q (q (q (w 0x303c32b86530b72 0x228426c86ed0502 0x1e944498215114e 0x22940b089fb0c8a) (w 0x1c00682af02c6 0x1b44268bdd04ce 0x57c6cf88a903b6 0x31444681f102ba)) (q (w 0x362dc8852800f 0x226c062c5131131 0x46a003c00703e3 0x57c172421580da) (w 0x6440f428182c2 0xb9219bc013002e 0x6244e644a981f6 0x19cc3728af08f4b))) (q (q (w 0xa0607d8280903f 0x229a405c7e71015 0x15bc3a849fb8eb2 0x1bca5aec669163f) (w 0x15e439d4b6f8ebe 0x1d846a24b7b8dee 0x2e160da8bb88ec3 0x226c00382811121)) (q (w 0x19cc55b4007818a 0xd7c6ba40c58eca 0x27045994281861e 0x226e6638b6515a2) (w 0x17142e186470805 0x1b6c0b1815d0006 0x293a001c007111e 0x36844474a4f8766))))))) (q (q (q (q (q (q (w 0x99c5ee4b33800e 0x18c43b2888d07ce 0x36c445683b3114e 0xcec59988930c0a) (w 0x1c44786db0582 0x17b25b2c16102ba 0x16e42d288a10a02 0x191432785d108f6)) (q (w 0x146c29e889d0e36 0xc44f840b09fa 0x81c0af87f91022 0x58c35d84dd1132) (w 0x5740b082c5018e 0x1fe6003888f0db6 0x22842f685010b51 0x1c6c32285d10b72))) (q (q (w 0x13f428d853d113a 0x13740b1815f0816 0x2046003888f0db6 0x22942b28555066d) (w 0x22742bb85a8866f 0x1c643fb87e30a36 0x227c60786470006 0x137c45188951022)) (q (w 0xb0406381630d76 0x5740b086db058a 0x22a45b28007111e 0x2962001c8990a3e) (w 0x228444681b9088e 0x102c44f86070c1a 0x6e45fa481189fa 0x181c30688a1111a)))) (q (q (q (w 0x19a45bd88ac914b 0xa5435386a10eca 0x16e4450860b111a 0x229444f840b0ba2) (w 0x2274263871b0c8a 0x204429e855b066e 0x58c35d84dd0006 0x21a40638b331126)) (q (w 0x58436d82c5019e 0x2d94003888f02ba 0xcde44c851f1152 0x229a452c40b09f9) (w 0x102c20b4337866e 0x181c453889f1022 0x1bb44508b650006 0xb1406383370d7e))) (q (q (w 0x22640ae851f1152 0x223c36d86bb09ba 0x224c0b08163000e 0x16e420b40039666) (w 0x228444f840b114a 0x1b6c302860b0c1a 0x329a19bc007111e 0x2f7410682070ff2)) (q (w 0x31c19b81db00da 0x137418588a9058a 0x1c44786db0d76 0x57c44c816102c6) (w 0xc184888d02ba 0x1232103cb331126 0x36c445688a70766 0x1b4426814f040e))))) (q (q (q (q (w 0xcdc5ee81db04ce 0x31c067833b10d2 0xb14160888d1152 0x57c00183090616) (w 0x1aec26e889902ba 0x58c003888f0db6 0xe599889302c2 0x57c00184a91121)) (q (w 0x1c5467f400382c2 0x58428d889d0582 0x1c44786db02ba 0x81e33c8d0282bf) (w 0xe44c815f0005 0xbe20afc6731611 0xcec523420d856a 0x124411f8662866f))) (q (q (w 0x5740b082c4891b 0x1cc23fcc007111e 0x1b1c27e48118ac2 0x223633d8b8c909b) (w 0x58426f86fd0d75 0x367c45486d702c6 0x153a0b1c007111e 0x2b5444e489188f2)) (q (w 0x1ac4540480f901e 0x1f8c449c459092e 0x16ac44884791046 0x15e43fc80cf02c6) (w 0x1b5c00188a3112a 0x367c4548007111e 0x1bb45984163901e 0x58e0b18db48ff3)))) (q (q (q (w 0x1cc2407c4bd0b55 0xcec434856713f6 0x1c0416282c1019e 0x5740b08163115a) (w 0x1b5c00188ab1132 0x1c4478d9f1152 0x1e3af8cd28007 0x1a1a0aec61702bd)) (q (w 0x57e34f86a7095e 0x28d20b0c65b0e69 0xc0f8416386ea 0x7c6183878a8007) (w 0x207a3c5c75d1a35 0x1b7c3b0481f8eb2 0x1e37280068ec3 0x2de20b1c77102c5))) (q (q (w 0x181c5b948698c0e 0x22563038be8911f 0x285a2f8c6e10be1 0x1d646a348998dde) (w 0x227e30d8d78913b 0x35fa042c1510109 0x186c5c248a18c6a 0x229e36e89089147)) (q (w 0x318a1c1c7010705 0x1c0462648a98c0e 0x22b62368a9a9157 0x11ca484ccaf13e1) (w 0xc0c5af44738eba 0x27ee0078b8093e3 0x2122049c6e90125 0x1d9444d48498dca)))))) (q (q (q (w 0x285e3b28c1c9137 0x17aa43ac6dd10e9 0x89404645eb8db2 0x16fe38b85be811b) (w 0x35da16fc6e505bd 0x11ac2ce47178c36 0x1afc30045998b32 0x1b7c66e459d8bfa)) (q (w 0x18063048bd28bfb 0x27ea455c7571155 0x1b5c5ce49fb80ea 0x21262338848948f) (w 0x2322f5c4790bd5 0x18344c0408d8db2 0x1d44a04a9b8c16 0x5b45174b09918e))) (q (q (w 0x2cce0bd8c9e9663 0x16dc0b686dd0b89 0xc0668bfc96bf 0x30c43638d1696cb) (w 0xdec2b387310e6a 0x645ef4b7981c2 0x110c352867d1703 0x64c33181f503da)) (q (w 0xb54110803b0916 0x1c14381823b09fa 0x1cd432186c70d92 0x3841bd8a271862) (w 0xa278ace 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,35),(3,1148554810352263352),(6,1148550411634647255),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(18,15302582372),(24,16644759672),(26,108313439240333),(36,74357461157846294518423702),(44,633901773785923822537653264552),(62,16643981398),(63,9408947493957323702462),(64,77380661434359820882550991),(66,8301958157414907936913),(70,563007134804353069),(72,38884340957047103400135936313234882695),(73,77078356138430074877042869),(79,3691323399),(98,42374254129622143326086140134291800236),(123,172881056573550245101896349177195809570850),(150,77378373745326616365891759),(157,846779546632364196),(163,105011884277854),(174,1148554810352263394),(175,633902075796053850299794063534),(176,9445872508950931800237),(177,1139543210634780829),(186,10773132750418941878276),(187,10773348923201055662084),(188,10773348927599370608644),(213,10846928735012546469894),(214,10847144907794660253702),(215,10847144912193109417990),(248,1121500773102297223),(259,9445881516150992003248),(261,981897982156210240),(262,9076653871010986516646),(263,3837107435808439205893),(266,2751627281),(292,8634103167071704154212),(293,468430992873758767),(309,9408924967160811806901),(312,563013731270271021),(313,35738154803217),(317,69823350833199),(320,1031430430090764457),(326,1130506872912519316),(342,69827377504315),(351,32988905898004),(355,9445872508951536042172),(367,5172638446277990141194655717916862),(368,463906499438460975),(379,855785096552431766),(383,9076653869361651949718),(406,66498963579883003948712076),(408,869298094457921558),(410,1108009767241474203),(411,1153060607592603709),(419,563013731270221853),(429,6087948021261535060036),(430,1761387),(436,1139539361270186141),(448,1135012671898681500),(449,77078282130749907755303060),(450,1135011022027219100),(451,16711843936),(477,633902378470275642222282490038),(478,628947895979257966596365402260),(507,544991084745760809),(508,108311694327940),(509,109411205955716),(510,116008275722372),(511,124804368744580),(513,178125984538628),(523,574473397570513109668340908148),(527,1468220762757849094),(528,1468229558850871302),(533,8634058129426028748932),(537,1035945575865442438),(553,981902380337037398),(554,184724061036560),(556,69827176439887),(558,522476387627212836),(559,15053020595190753755202),(561,112709740839044),(564,113809252466820),(567,120406322233476),(569,631425893227580086235621040293),(582,131957302001805),(594,468430992672825423),(595,38387453479846891496267846),(596,47832447205414),(597,633898146676441616215547707565),(612,7637744768020833730696),(625,468429889805295621),(626,4362469423),(632,981902380739747986),(663,76473266007791356970631325),(698,572008834085085206),(708,14942340133497879494722),(716,139653010940118),(718,1071984270166769830),(721,77078097884013042943402156),(733,15436906723),(735,37782953708079925550268453),(757,563007134804615245),(760,9187550532977523703905),(761,30240126844950),(762,131404995559591),(766,1148554810352246968),(768,495452590638030889),(807,1639370194458083372),(808,1639378441399271468),(817,1080994217999302828),(818,1135039063399170220),(819,1135037413527748780),(823,1648378493358686254),(824,1648386740299874350),(834,1144046262788145326),(835,1144045712428351662),(902,1144052860663316666),(904,9076667383459068944534),(907,5192923329041194579903115133526173),(936,1153061708313116862),(937,69827377684542),(944,1148554809747972277),(961,14351864145614343290884),(962,563013731270230067),(963,14499438098204019703812),(964,9445881522748665594029),(965,1148557008569901229),(966,14352044302795457003554),(967,77078097884015242771964081),(968,14942159955973048942596),(969,15089733908562725355524),(970,7748447747163028619411),(973,3252489),(974,3350793),(975,959372835784401053),(976,1148557009375109293),(977,7932969250889076744342),(978,9335097462319832539309),(979,1148557008301686972),(980,3318031),(982,1819515279198765102),(983,163423802475829896913564516356),(984,3318037),(986,522476387627212868),(987,3318043),(989,3219749),(990,3252517),(992,3186983),(994,3252519),(996,76170185763930494244798588),(997,14499618255385133416482),(998,14646976032994075500562),(999,14610298719827390726178),(1000,14905230450026009223186),(1001,14905446625006743552034),(1002,15089914065743839068194),(1005,122105418783587037975224354),(1006,53332622827535),(1008,5719872268160275309874821890015250),(1009,14352044320389790793794),(1010,14499618272979467206722),(1011,14794766178158820032578),(1012,1148557009375428796),(1013,3691397158),(1014,2515281252579394438835855339831324),(1016,15436800102),(1017,77380661164111953577566384),(1018,129202415255684),(1020,8781695141208258961583),(1021,3252549),(1022,3318085),(1024,3187015),(1025,3252551),(1026,3318087),(1028,14942340130748496445506),(1029,262470492332655769768214151186),(1030,14610298737421724516418),(1031,14026547294),(1032,9445872513899069669533),(1033,3318097),(1035,131956026753228),(1037,3318109),(1039,1148557009375518910),(1040,80273342496875),(1042,108312969494662),(1044,1026900988382969956),(1046,116558031536260),(1048,864771401797632064),(1049,269902968788186869195566759980),(1052,1134987379439861884),(1055,1143994578694602878),(1058,131951194325124),(1059,963850593599782998),(1060,1148550411634450625),(1062,1130524467044843668),(1064,1071984270166999255),(1065,1148550411634622679),(1066,1837529677708247086),(1067,657604719426961424),(1072,1080943079768596521),(1076,544992186539229222),(1082,3984965149811403989012),(1094,77078356138432824461500605),(1095,544996034964398118),(1096,12839492372788973019164),(1097,572010484829134927),(1098,544992186538844167),(1099,1008886589873487968),(1100,7932928714643804070023),(1101,77077913385024565917687968),(1102,9408979020804116619421),(1103,8892371076208741654664),(1104,15053034108739421585474),(1105,9076883578782177681577),(1106,1031445275242807444),(1107,3984965149812410720297),(1108,544994935452770340),(1109,1148557009912176828),(1110,77078319244940828349309135),(1129,810728206269186100),(1142,1491011),(1143,47833118335029),(1156,8117432152838212714560),(1169,3837377668281373466665),(1171,1134992872366907445),(1173,157908631861047199848010695431090132271108),(1175,157908631861047199848010695434939362607110),(1179,1117012568181407864),(1180,47832917008434),(1182,47833118335026),(1184,1116972980930379896),(1186,8560329705973257527462),(1188,8560329705973257527465),(1243,4362567735),(1244,6936804533563372576901),(1245,69827377741886),(1246,69827377766455),(1247,6383316631413488566420),(1248,1148546560793501868),(1249,69825297276990),(1250,1144045712428294318),(1251,6510272582),(1252,3837386676579804168214),(1253,68725987065933),(1254,9335097462319832473764),(1255,1071984270166614182),(1256,1153061708313116883),(1257,67624126308374),(1258,51682885394454),(1259,34088551882774),(1260,47832917008437),(1261,1153061709319864540),(1262,572025879938170940),(1263,522450545680990237),(1264,1067452076055625780),(1265,130306355986532),(1266,495453140528439366),(1267,16711581748),(1268,9076653869361651695667),(1269,16711680064),(1270,12885884992),(1271,1148557007965921468),(1272,77380144839928223144255648),(1273,274854729019115366590001463342),(1274,8523620444),(1275,1148557007965921461),(1276,572017632124526614),(1277,8523422683936004055175),(1278,77380144655278989490192553),(1279,1153061709319864508),(1280,572024229194113079),(1281,8412724170455587283040),(1282,122601385639958),(1283,1112492474403037332),(1284,1053948428160475305),(1285,954869236693827710),(1286,77380144655277889508679840),(1287,522447796901806100),(1288,2150158270771006118241827568320546),(1289,9408924976509412130988),(1290,1148550412171165868),(1291,77078356138430072930951349),(1292,959370087072440467),(1293,9445872513898734166197),(1294,1153060609606778941),(1295,9408695262688423854230),(1296,572008835561603134),(1297,77380144857964065217847501),(1298,9445872513899875238061),(1299,9445872501803636400285),(1300,1157525168114368566),(1301,77380587561800835915980974),(1302,12818325552),(1303,544965795038658580),(1304,1053947328648847525),(1305,9445872508950931939516),(1306,9445872508949925167261),(1307,69825498636368),(1308,69822808715649119333564548),(1309,8781695141206178586793),(1310,7010591510958125162646),(1311,1148546560659218604),(1312,69219120699700039325655188),(1313,1148557009912398008),(1314,72846340790327503502999688),(1315,544968543952085012),(1316,69825498669118),(1317,1040432680804884615),(1318,1153058409375260853),(1319,633902378027315072781677568160),(1320,77380587593332631719485609),(1321,572008835561537558),(1322,7932928714643804045462),(1323,77380144857937673180225672),(1324,8892199939422498898056),(1325,572008834085085222),(1326,9371909852130196578344),(1327,3556835333),(1328,141304224751828),(1329,1044961022799683748),(1330,9076816018191502762162),(1331,74357830281905344559374511),(1332,131400163344478),(1333,9224480046622218576019),(1334,8523358256),(1335,9445881522749001547998),(1336,1837515932202229766),(1337,2150098843603384418178676142686212),(1338,623994323983129723818510745796),(1339,1139539361270243502),(1340,1067421839351775292),(1341,522450545815232548),(1342,626472621138396292153590710429),(1343,4538421519069932724260),(1344,572010484829143110),(1345,9335097462319832735940),(1346,34088551882790),(1347,35062686146509020651233321),(1348,340323245022714978849265747662132554834071),(1349,9224480046622017282231),(1350,3837377660034230853670),(1351,1053942930132549804),(1352,571992890495377446),(1353,9335160511064878760114),(1354,633898146528692004547632300189),(1355,9445818464106941382829),(1356,68723839320117),(1357,1035953266741813289),(1358,391851654179504150),(1359,140204578291884),(1360,16711860310),(1361,68723839246384),(1362,572010484829044791),(1363,8560320698775009263749),(1364,17047691390),(1365,8117414155484147056661),(1366,712712),(1367,1237000),(1368,14026547292),(1369,14647012050793696116740),(1370,9445602263833815408807),(1371,5192920853161189796119410466226348),(1372,9445818464106941120593),(1373,2751643665),(1374,9076816018191838306482),(1375,2576168109073645555588336466624546),(1376,1237012),(1377,4612235521359776161861),(1378,846777897297813668),(1379,129204898652212),(1380,8634116660276118233255),(1381,1067421839351775324),(1382,9408965512754617892927),(1383,163423802475829895813851561988),(1384,1053948428361834670),(1385,1053946228801650845),(1386,69825498677335),(1387,828761849185280148),(1388,77380587633869978248642737),(1389,1121499673590669476),(1390,4161200166),(1391,69825297104947),(1392,77380661420849021798850743),(1393,83019436843078),(1394,14966071388),(1395,963849490866184201),(1396,14832099425),(1397,9224227824150620070042),(1398,1220630),(1399,47833118335014),(1400,9445881522749001547966),(1401,105007051751446),(1402,76473745654672370307825840),(1403,131951864750101),(1404,35737819324454),(1405,1824002384541089808),(1406,38387896237738955572101136),(1407,35738154770449),(1408,67626274054214),(1409,623979815286658158755778363540),(1410,9076856547839504171159),(1411,2039904),(1412,9150242661430939549736),(1413,1148524020133961878),(1414,68723839205405),(1415,69827176357953),(1416,4280131071041755045924),(1417,77380587633869427754893516),(1418,9445818464106941358256),(1419,1144046262788087982),(1420,4058752127208035762198),(1421,5192923326925279062998908862267552),(1422,139650863194285),(1423,1153061708312854623),(1424,1121523316177813670),(1425,14362534021),(1426,869298644079460476),(1427,1053948428361777309),(1428,1117025213370474616),(1429,8412562077158187901096),(1430,68725987065885),(1431,2576140873485644109582156943425570),(1432,4464566959640202780692),(1433,9334921796642577686697),(1434,633896029395834131955521421469),(1435,16712032489),(1436,16712016084),(1437,9076870067985174544455),(1438,1144052852139483223),(1439,9445872508951535780027),(1440,76473450475217251330351264),(1441,8523251547150365376687),(1442,572025880273715260),(1443,9224480049372071608498),(1444,9408708773487305965734),(1445,7268539639779721756708),(1446,138552693170293),(1447,819750800968704151),(1448,9445872513900143747260),(1449,633901773785977887723682726069),(1450,9445881518900173889726),(1451,70126147029240945290018964),(1452,9445818464106740195504),(1453,1067447680156934276),(1454,1153061705090981983),(1455,3837386693623106936873),(1456,1080989263015518249),(1457,8523224525002509566087),(1458,1823994134915096582),(1459,42540468498609103542793362293713600646),(1460,8449437547608159715461),(1461,9076874545743393079471),(1462,77380661434325732129390767),(1463,9408961009155191931064),(1464,626473528607488226524638052502),(1465,495453140528439334),(1466,8523251547150365401238),(1467,77077654905422054855901334),(1468,9445872502353392214173),(1469,572025879535558743),(1470,69827377684545),(1471,9150233644881339097129),(1472,8634058124478226407589),(1473,633902378470221580884275290293),(1475,16644841592),(1476,74355948497810652570771591),(1477,1085495068914893005),(1478,1139539361538744494),(1479,9445881518900173586611),(1480,9076870068535266418886),(1481,69827377872958),(1482,77380661402831873436532908),(1483,77380587570812985120686244),(1485,69824827285557),(1487,77077654905422054654574742),(1488,8523358268),(1489,35737685065757),(1490,69823350874141),(1491,125358553636981),(1492,1293584795762906598388376742844795749507825698),(1493,77380661380311127124476073),(1494,7859141737249454235781),(1495,1080990362527146085),(1496,810733703222796349),(1497,138553766912117),(1498,125356406153333),(1499,9408924972107674493094),(1501,74357719601440902302064809),(1502,77378373727311667630825632),(1503,990909030103941189),(1504,7047444454062500708488),(1505,846777897163571333),(1506,17614360195764927671581866039235985412),(1507,9445881522749001416894),(1508,633901773084911518939671339176),(1509,14647012062339642089476),(1510,7121289990348714803263),(1511,7822234725107067043972),(1512,1946222597),(1514,6510313563),(1515,633901773896662859063968047278),(1516,8389140539),(1517,9445881521099733065823),(1520,34088551628819),(1521,4161200147),(1522,69825498669085),(1523,9445881522747390746814),(1525,119688342092277903713206338),(1526,869298094457921700),(1527,77078171589914098054824056),(1528,45633893752854),(1529,1153060607593251003),(1530,9076883579334148350118),(1531,1144034165945630846),(1532,4362526758),(1533,9445872513899875115196),(1535,1148557009912430780),(1536,69822679752751),(1537,247725470047715335),(1538,14831853662),(1539,9408979023552426025150),(1540,53332488593425),(1541,69827176415291),(1542,1085496166010273969),(1544,4161200178),(1545,26940786663446),(1546,138546250604604),(1547,468430992672219143),(1548,68727262240860),(1549,1459208065340743689),(1551,563013731270230075),(1552,136353737015382),(1553,69827176046639),(1554,69825296998447),(1555,1148557009039663292),(1556,609136625549340423124380074134),(1557,12684107838),(1558,74960485212607560323203220),(1559,959366236432547868),(1560,77380587498732848476881044),(1561,37480722203628425615786028),(1562,307042075775525141743355133986),(1563,9445872513898734149697),(1564,77380144655277889709932689),(1565,7859209291241918349444),(1566,37480722203628425615786033),(1567,69823350890544),(1568,8523702366),(1569,77380587498735597255950484),(1570,262462633281657466569179283472),(1571,35062833733974056664997893),(1572,32039854998555396720312336),(1573,8854842523882504159248),(1575,1966295),(1576,17047412862),(1577,69827377872990),(1578,1026920227353051177),(1579,77380661420849022000152751),(1580,2804215866271247515654),(1581,869298094457921684),(1582,9445881522748665798861),(1583,4280131071041889673252),(1584,9408979023553701462238),(1586,70730019589193056174588061),(1588,4362461201),(1589,9408979020803647135934),(1590,2150091414754444278743078294274066),(1591,3837386693622905684015),(1592,4362526770),(1593,16913195132),(1594,10404369013426366930965),(1595,468430990793400358),(1596,9298127387684947132540),(1597,30239858483222),(1598,1468220762757849127),(1599,8560081976655523119113),(1600,144296838723706290810476723457674218455044),(1601,468430992672694351),(1602,563013731270271035),(1603,4280113054993441464356),(1604,141304359002176),(1605,869298644079050780),(1606,1139516820879220884),(1607,69825297129531),(1608,178126320082948),(1609,141304223744064),(1610,8560118005452541853745),(1611,77380661380308928101482672),(1612,4280131071041889673284),(1614,74355948497810652570968233),(1615,1139516820879220900),(1616,10773389459995748507652),(1618,4612235521360849805365),(1620,959375034069352613),(1621,168797668150216573936684183447023231483908),(1622,141295566217280),(1623,141295700901952),(1624,1035950524204638342),(1625,77380661434355422365933740),(1626,9445881516150925017278),(1627,122601385640006),(1628,9445872513900143747292),(1629,9408924973760431792305),(1630,1044961020786016365),(1631,77380144830940816776732848),(1632,1157564205408518184),(1633,69827377766429),(1634,9408979023553499766974),(1637,68915560935102388437680260),(1638,990912328840544404),(1639,8892375604550803300525),(1640,1153058409375654072),(1642,1153058409979633848),(1643,6510272592),(1644,1062977070912282788),(1645,9445854497302611009720),(1647,1062977070912282837),(1648,1121526065091354820),(1649,9187519006128649724039),(1650,9445818464107209556049),(1651,1035923583082487959),(1652,1148557007496159389),(1653,1121527164602982497),(1654,70124745022643199228035236),(1655,1035925232349929606),(1656,9445818463007429894320),(1657,68725987041367),(1658,47834259308599),(1659,5839020087),(1660,544758000333941088814342766726),(1661,3557007382),(1662,9445881516150320775343),(1663,6510313559),(1664,704579),(1666,77380144799411771899379857),(1667,9076870068535266394319),(1668,1148545463832297679),(1669,70126147096801536703266948),(1670,9445881521099398504670),(1671,69825498636355),(1672,9445881516150522241214),(1673,9445872506202152771741),(1674,9445872513898734166173),(1676,9335178530960543547549),(1678,1044962122512638116),(1679,1062977070777933988),(1680,5839020054),(1681,4161200181),(1682,44531697459215),(1683,35738288988177),(1684,1076417492459208774),(1685,4686035998007800373303),(1686,8523276341),(1687,4362526768),(1688,9335137996365948010660),(1689,1062977070778040533),(1690,562982942461566996),(1691,77380144848956864553558185),(1692,77380144857966262831538351),(1693,571992890830938160),(1694,1153061706366836926),(1695,1071984270166909094),(1696,4612208471721847963684),(1697,62871706577752443885592712),(1698,9445854497302006735029),(1700,77380144848956864620781744),(1701,544968543952085021),(1702,14966071376),(1703,633902378027517763353822347440),(1704,70126220762173494038659208),(1705,7932955736241568268438),(1706,1148557009375502556),(1707,1648386740299874343),(1708,6510272579),(1709,9335174032860353724600),(1710,1148557009039925461),(1711,74357461130824696754151574),(1712,105015239254076),(1713,828762948898160788),(1714,14647174191377277050886),(1715,810740302977540228),(1716,6936800029964349284500),(1717,67),(1718,1031424932129874068),(1719,8523224517305122979973),(1720,423386197419933718),(1721,119860996194508),(1725,8523251547150365376678),(1726,9408911461862038323398),(1728,9224412492627606724791),(1729,9408924972660920205478),(1730,21103644591356310488466181658901839906),(1731,887308094182588581),(1732,727940178971584252433408524294),(1733,1040457421293019305),(1734,64325591425046),(1735,9335137998564367016093),(1736,423386197889835030),(1737,51682885484599),(1738,77380587633866128682901678),(1739,9445872506202622533789),(1740,4612208486565254938669),(1741,1468229559052197894),(1742,4685909891719199383574),(1745,69824827367446),(1748,8523538497),(1749,74356059178275094828277929),(1751,527425932572892044605072023612),(1753,12684615745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728370,get4 s2728370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5025c2c60716bd 0xb0a246c735091a 0x305c5394b998dae 0xb04123831f015a) (w 0x2a1417281d9058a 0x29ce00181a10542 0x29cc0ec82270581 0xb12539c1a10542)) (q (w 0x23b41508a73003e 0x11fc2014a7385ba 0x1fec2014b9d8046 0xb125e9c80d1773) (w 0x19c0ed4bdd82e6 0x1d6c5374bdf8346 0x2ff63b18d0497d3 0x303e371830d0de5))) (q (q (w 0x305e32d82910d4d 0x356a60ec1a105c9 0x122c39a4c4d8c5e 0x1384077850898c7) (w 0x326e3178c0e98cf 0x45a651c4d50b65 0x26141244ca781f6 0x331e37486d08493)) (q (w 0xde439a4cc98e02 0x1140d54cd38cb6 0x4640568c5899bb 0x141a681c0030236) (w 0x18344654d0581de 0x30ee0718c3a9a2f 0x346e61d843709f9 0x351e37384eb0a1d)))) (q (q (q (w 0x35d608082a905c9 0x26726bbc0fb1ae1 0x28265048d79852a 0x35fe2c0857b12dd) (w 0x21926cfc6810b39 0x16a26d0c84b0a92 0xe9c5294da59afe 0x1942529c1070b16)) (q (w 0x1aac2e285c1045a 0x6442b4da78d6a 0x215e42f80170026 0x36b6268855f0b65) (w 0x1cea6b4c2af1ad1 0x27e26d8c6fd0b06 0x141a6dac0f50b16 0x1cf22c2c0f50b0a))) (q (q (w 0x201c2104db793a6 0x160c2c38a109b73 0x1b2c27e4dbb8006 0x16ac23c85a89b7b) (w 0x2afe0018abe9b7f 0x24ba597c003165d 0xc5e2492f8006 0x2ea60018ba8978b)) (q (w 0x1e1a3c1c0030f05 0xc3c947878006 0x2ace0018ab28f27 0x1f4a3c8c0030f21) (w 0xc3ea47d38006 0x1f3e00187ce8fab 0x1f2a3c6c0030f19 0xc07b47cb8006))))) (q (q (q (q (w 0x28460018a1081ef 0x1f6a636c00318d9 0xc62247db8006 0x1fb600187ec988b) (w 0x32aa62cc00318b1 0xc5674cab8006 0x1ebe00187ae959f 0x2f2a61ac0031869)) (q (w 0xc6404bcb8006 0x36160018d849903 0x165a001c0031255 0x6dc100492b8a66) (w 0x2986530895a9b83 0x2cba6e1c7691935 0x1f1c0d64dc582e2 0x1f9c4134dc78f22))) (q (q (w 0x258a413c8910fcf 0x1f4a68ec9611a3a 0x2bc0a44dc98f22 0x2acc41e4dcb815a) (w 0x41608285069b9b 0x373e4b0816d1171 0x8e435084b90149 0x11fc3284dd18cb6)) (q (w 0x1b742db8b5f0b86 0x6c41104dd382da 0x1af4364870505fa 0x8ec11886a09bab) (w 0x1bc3c187969baf 0x1f4c3d987e08f2f 0x6aa3d9c7911566 0x1d020d5c7cf0f8a)))) (q (q (q (w 0x5c44b47e18af2 0x37664bb80190026 0x376e32c84cf0d39 0x1f6a6eec79308bd) (w 0x377e1e483cd0716 0x17a26f0c14f07d5 0x318a6f1c2e50d6e 0x1c0c2b544898912)) (q (w 0xb12631c72f0e6a 0x22346624de582da 0x80401781fa911b 0x37a606788769bcf) (w 0x37ae3f188230a99 0x2b126f6c18b0bb1 0x15c44064def860a 0x6c45474df18aee))) (q (q (w 0x1d52547c2f7173e 0x1bb46af4df3947e 0x37d61828bac9abf 0x2cea6fbc0e309f9) (w 0x3d42834b3b8332 0x25526fdc58b1bf3 0x6e43014dfd8a3e 0x267414a88c29bff)) (q (w 0x1a72701c60d1c03 0x381631e863f09aa 0x190431e86131a65 0x38266bf89ba9c0f) (w 0x13fc1c483b31352 0x38362bc89ba9c17 0xe2470589d911f9 0x217c14c899c9c17)))))) (q (q (q (q (q (w 0x382c28984529c1f 0x119c2368dd912aa 0x190c3974e0b88e2 0x382c4d24e118c7a) (w 0x382e1eb83cf1c22 0x382c4ce86191c09 0x381c4c24e0b87ae 0x110c2e84e139c06)) (q (w 0x380c4c2899d0d3a 0x190431e863f0c0a 0x5b42ec89849c2b 0x66421b81d902ca) (w 0x18f431f85fb0bf2 0x1e343fb4e178c82 0x386e30c899c9c33 0x17ea5ddc6ed1775))) (q (q (w 0x18644e74e1d8c1e 0x7740b2819905a6 0x230c036863f03be 0x99c14c829510ae) (w 0xf4c238846d08ce 0x38541e78e0b11c2 0x26741eb8dfd1342 0x17ec03085f89c17)) (q (w 0x108270ac6410c7e 0x2f0a70fc80d1006 0x6845424e218d86 0x2b760d08adc9c47) (w 0x3842712c06d1c1d 0x38021e7c3cf07ae 0xe241d988fd15ba 0x25da700ce0b1322)))) (q (q (q (w 0x1d4c2c084530a2e 0xe2470089a91376 0x2694233846d08e2 0x18f469943cf879e) (w 0x38144ce4d338c82 0x38160d081dc9c03 0x255259bcb370de5 0x23f2705c6251a66)) (q (w 0x38460cc81a105f2 0x382e4c28e0b1339 0x23f4713c1a11aed 0x1b9c374856f12ce) (w 0xf3c461874d0ea2 0xbe2714c6430c7e 0x1d944ce4e2b8392 0x32c62c4e299c52))) (q (q (w 0x38be71288c29c5b 0x384637782af1c21 0x23847088e0511f9 0x18240ef81dd02da) (w 0x230c1e782671c5e 0x119c236847108a6 0xc0c4704e119c16 0x38140ef88fd02da)) (q (w 0x230c30482671c5e 0x38940ef4e2f9c16 0x38467178e109c63 0xbea717c1a11519) (w 0x2672719c2f919ce 0xabc7154e358eee 0x772715c6e303e2 0x38de0d0860900da))))) (q (q (q (q (w 0x23f44ce829910ae 0x119c10f82671c56 0x176c1e7847108da 0x38c242bce0b1186) (w 0x230c705860904ce 0x255428d89769c57 0x2d1444185491c73 0x594169833b06da)) (q (w 0x1c4467382f89c77 0x327c4d24ce7855e 0x38ee15781651c76 0x38aa710ce210325) (w 0x268471489a91c76 0x1ce4173485790ae 0x389c07d86011c57 0x230c42b88fd0342))) (q (q (w 0x382c7088e291352 0xb142708c5890af 0x3a42c589d50a0e 0x7640cc81a305ee) (w 0x99c5c288a908fe 0x38a44d48609079e 0x382c0b686dd1c22 0x384642b88e11186)) (q (w 0x26843718e35166d 0x6840ec4b379c22 0x23840b68b3711fa 0x382c304826710ae) (w 0x5b471848579186 0x382c461860904ce 0x23f471b8e0e966f 0x215c59b88e10606)))) (q (q (q (w 0x35e413388c31c16 0x5b45638d7a90af 0x2b1e0ee81df0332 0x18742f8852112ed) (w 0x215c4c886410c7e 0x382e372874c966f 0x23847098a8d0491 0x3a44aa87111c0e)) (q (w 0x6e420c88c30a16 0x1bb42fd85f90332 0x11c4236846704ce 0x26a42bc8b371342) (w 0x259c32183cf1c16 0x264431f864110a2 0x10642ce4e0f90ae 0x35c428581991c23))) (q (q (w 0x15e470788fd01f6 0x21444b38e011bb2 0x119c23684710c82 0x215c4c88e0b1352) (w 0x3806321863f079e 0x2382707c51b12a9 0x1e4c6dc4e1398aa 0x38a637b871a9b73)) (q (w 0x386e42b8e1b1321 0x10645714e019c02 0x1bb43018ae38602 0x269468c88829c63) (w 0x38de34d899c9c6b 0x15e44bb87791339 0x23f44d480fb0a16 0x167437686e50832))))))) (q (q (q (q (q (q (w 0x21444b38e010bf6 0x264431f86411c36 0x5b44704e3b90ae 0x64c70182d303b2) (w 0x268410d82670492 0x119c2368471166e 0x66470083e107be 0x1bb40e2800f0d86)) (q (w 0x38ec10f88571322 0x381c4aa43df9186 0x215c4c883df1c7b 0x380c7128ac687bf) (w 0x38540e28e3d0492 0x99c4618e3b07be 0xf3c70083e1043e 0x268442b89911c36))) (q (q (w 0x119c2368471166e 0xf7e07d8a9c879f 0x6640dc841911fa 0x21444b385fb0bf2) (w 0xf3a233c63f0c82 0x361c2e843cf9af2 0x40428348578ba6 0x2cde3728cc4958f)) (q (w 0x86c30c86210539 0x1a726bcc3cf043e 0x17c44bb877509b6 0x3806320863d0c7e) (w 0x190432184dd0da1 0x270c1cc8afc9c07 0x259c2bc8a810d62 0xabc7014afd8832)))) (q (q (q (w 0x26143068e1711c2 0x259c28289551c0e 0x15ec31f864110a2 0x38540e2885112ce) (w 0x99c320863f0bf6 0xa7470089a11186 0xf3c10f821b0536 0x380620c8e0f12ee)) (q (w 0x1b943758afd1351 0xa6c04c85db1c02 0xf3c48b821f0436 0x23f257ece0f12ee) (w 0x1bb44d48c3f987e 0x190431f85f91afa 0x2bf41e7891704ce 0x144c4b34afd9af2))) (q (q (w 0x18f4321872c9c03 0x190431f8bba9c07 0x35e44d48c3f1777 0x2bf41e7891704ce) (w 0x1b945168754987f 0x99c31f8643187e 0x33d261fc3cf122e 0x28825f8c0fb17e2)) (q (w 0x288637289a9072a 0x190431f86ed1bfd 0x18fc6bc859c9bff 0x35f452d89a89c0f) (w 0x23f4703819903d2 0x245c320863f1bfe 0x30fc2b78afd079e 0x35e42fb846694b7))))) (q (q (q (q (w 0x17ea2fbcafd14b6 0x259c47e85f71442 0x10646bc84291776 0x2bf461f856f14b6) (w 0xf3c48b86410c7e 0x288613383ca8bef 0x2b5252dc3cf122e 0xe6c52d4afd8a7a)) (q (w 0xb6252dc3cf122e 0x45406382d503da 0x13f25ddc33b01f6 0xe4c47e4b4b9696) (w 0x245c52d89a90dd2 0x245c13383cb079e 0xd3471a4c3f879e 0x18f4321833b0696))) (q (q (w 0xf3c48b89551af3 0xf3c48b8267079a 0x381e3b1899c9bff 0x165a3fac1810fe9) (w 0x190c3a687551c0e 0x30fc238846d0c7e 0x11b41c483c688db 0x11b61e7891704ce)) (q (w 0x11c61e78d61122d 0xc146b0c2af05f1 0x26a42388d3b11fa 0xf3c48b826708da) (w 0x11b66ff88e1187e 0xbf436884f51609 0x190c18282af1ad2 0xa7c49e44718c82)))) (q (q (q (w 0xcec23888fd1776 0x30fc6ff88e108da 0x11b64b383cf122e 0x11c6115822f0b85) (w 0xf3c48b82671a5d 0x22643fa81fe960b 0xbf40858305055e 0x2c1447e8305055e)) (q (w 0x11b46ff88e1187e 0xabc55782fc88db 0x1fd469788fc8feb 0x2384236806303ee) (w 0x245c1338c3f1bfe 0x34cc4c241f7879e 0x944508446d8c0e 0x2abe6fe89a08feb))) (q (q (w 0x2f125ddc6091c5d 0x1a725e2c2a3054a 0x21a44c24c3f89b2 0xe2407483009a77) (w 0x28b61338a2c9bff 0x1a72703c3cf122e 0x18f431f84db0ec6 0x34cc20d8d3a9c2b)) (q (w 0x36fc4aa853f1892 0x24d431985a90b56 0x255269dc5f71322 0x15bc69d8e019c02) (w 0x23f43748e070eaa 0x269404c8643160a 0x18f426c869d0eb2 0x26a470a89770c7e)))))) (q (q (q (q (q (w 0x7dc14d829d14b6 0x34ee1e7821f0436 0x34cc64185b71309 0x36fc4aa853f1892) (w 0x24d431985ab0b52 0x15bc70bc5f71322 0x23f43748e070eaa 0x1d644d28d3b0342)) (q (w 0x190c30584d90d3a 0x17dc4c8863d0c7e 0x38544bb80991186 0xa6c14e8a5b1352) (w 0x87c10d83cf03ee 0x26843af8c3e9a77 0xa7452d89a91a76 0x18fc10d81f70536))) (q (q (w 0x7de1e7863d043e 0x2c163748b0511f9 0x190c5828e070e99 0x7de0fb8e370c7e) (w 0x5d4582c7bd0f9d 0x34ee36182d2987f 0x26a270ac1a105cd 0x7220fbc1f714b6)) (q (w 0x26920f3c05503ce 0x1d343ac869b1c2e 0x18fc321857b1c0e 0x26a428d89770dd2) (w 0x182c0e3829d14b6 0xa6c04c89911186 0x144c4b3821b079e 0x26610f85f703ee)))) (q (q (q (w 0xb4c47e829f0951 0xcec6bc88e11bde 0x99c2898967079a 0x245c0f081e50332) (w 0x2660fb8099079e 0x71e0f481e10bb1 0x266557809912a9 0x2cba0f4c6f70e39)) (q (w 0x59415f41f78a7e 0xa762a488828537 0xf3e0b686dd0581 0x18fc3b286190d3d) (w 0x2b82254c0990c7a 0x17de31f86430dd2 0x1a7a321cb1f0b55 0x26431e863f0c62))) (q (q (w 0x3ec709469b8eca 0x1b40ed811902da 0x189426c898510be 0x26434f86a30c0a) (w 0x230c0d0863d0c7e 0x1d942fb88fd0d36 0x25da254c4a91322 0x1d9435184a909aa)) (q (w 0x12a604c863d0c7e 0x32022fbc38913b1 0x1a7a34dc0d10196 0x18f431f86a30892) (w 0x220e4ce84498132 0x63a52dcbcb0f9d 0x15e47004aaf806e 0x26435084bd0b56))))) (q (q (q (q (w 0x12a44d4863d0c7e 0x2c7e1818ce695c3 0x245c3bc8ae112ed 0xa745a24ae1933a) (w 0x37f44d0833b06da 0x35e615182c0853b 0x15f62be866b0e75 0x381e16280d10805)) (q (w 0x2acc70bc06b14bd 0x24d43fd8e07054a 0x14fc2d44e0782da 0x381c5f5880d1c37) (w 0x2e144548bdf0c8e 0x15f449a863302da 0x37f44d086f70da6 0x267448b84a91352))) (q (q (w 0x339c7108d3a9c0f 0x26ec47e83890606 0xa7462a85791c4e 0x230c4c88e0711c2) (w 0x18943188619130a 0x25dc4d28ae10c0a 0x26a444187790ee2 0x87c10d89170952)) (q (w 0xa43d7421b933a 0xa7644a8790843f 0x77a254c78d105d 0x36223d7c16904de) (w 0x16dc44a850301f6 0x17040658ca09107 0x19420187930b8a 0x220c08c8115003e)))) (q (q (q (w 0x1f1c3fd851312ce 0x202422f880d0f7e 0x34cc4c285b7094a 0x14fc2a2895508da) (w 0x24d431985ad0b56 0x11b66fe89a10da6 0x11b44c886e508cd 0x13644bb877d10be)) (q (w 0x18c435084bd09aa 0x26431e863f039e 0x119e6fe870f0782 0x25542898cd712cd) (w 0x22546818b8488db 0x31523fdc1190f7f 0x26843fd88e1155a 0x384a3fdc9851bfa))) (q (q (w 0x16a438f8571069a 0x1b462486f90a7e 0x16dc2f584a50ff6 0x12f43508625130a) (w 0x18cc31f860b08da 0x267404c89350c7a 0x11b66fe89a10da6 0x1a844b384bd19ad)) (q (w 0x11b44c8861910a6 0x18f431f85a10efa 0x1c3c1e080990c82 0x267423388c31bfa) (w 0x68c20e886888cf 0x86c2338e388347 0x3802224c99d0892 0x86c3ac89a91b52)))))))) (q (q (q (q (q (q (q (w 0x86e4ce8449134a 0x25dc2d6853d1c05 0x86c35184bd1c1e 0x267404c863d0c7e) (w 0x1f5204cc449134a 0x66417c421b849e 0x1f3c0cf8ab28893 0x3bc07c879288cf)) (q (w 0x1bec1a2871c88db 0x11c0228a9c8c67 0x1f0a31fc0fb0c7b 0xe241e446418f96) (w 0x190632081ac8ff7 0x217e1cc838f0fa5 0x220e3b985611a25 0x10e622084390bb1))) (q (q (w 0x1a8a220c19905cd 0x126c50848c389b6 0x41c4ea893c91c3 0x15c450848fd8af6) (w 0x24d62a28c08922f 0x25561e381d11509 0x259e12682510bd1 0xf1c54281d10581)) (q (w 0x16dc53981da83a3 0x65c0fe497782da 0x19c07c8116930b 0x11c02781dc9323) (w 0xd3c42f41dd8842 0x268607a8114933b 0x11b43c9841d0a11 0x21a42508670934b)))) (q (q (q (w 0x29ce29586ba9353 0x772570c4a118a5 0x1c720eec509093e 0x9140d74c098c92) (w 0x39a122c1db03be 0x39e6468c9f006e 0x1232650c04f03b5 0x54c3b985611946)) (q (w 0x1bee37d871c9947 0xbf437686e91331 0x34ee1a582be9a67 0x328a3e8c7910fa1) (w 0x4c0444ca386ea 0x197c38184c509ae 0x1cc42d98141047e 0x1dcc2b0888306ea))) (q (q (w 0xafa262c09902a6 0x30222d9c34902e2 0x1894353465f86a2 0xd0437d4c098ca6) (w 0x37f66b287ce8df7 0x38064da8b0b1205 0x17fa5b8c09916e1 0x51c17d4e038386)) (q (w 0x882703c6bd0dea 0x26417d83ad0762 0x30c4322835a9c1f 0x7c107435b8e6a) (w 0x7c01381de841f 0x18ec31c86ba9863 0x384e30c8d828c73 0x302a3dac7b51305))))) (q (q (q (q (w 0x19dc3014c0b8dfe 0x389624b85aa9c43 0x183c33985b91af9 0x38d637483009c5f) (w 0x38de437837511d5 0x28fa659c0991965 0x38e671a8a3f8132 0x38ee32986250bb1)) (q (w 0x1f3a6bcc3451af1 0x175a71ec38d072e 0x1acc38d4e3f8e56 0x390e70989969c83) (w 0x39163ad875912f1 0x2e5a723c2a30fb5 0x194c163833b0536 0x29bc1948a129c93))) (q (q (w 0x174411b86bf172a 0x2d4432986251c76 0x3282509c0990e02 0x10c0ed4ca1808e) (w 0x328665085090096 0x392e3b78771121d 0x301a6b3c0331acd 0xafa603c6e90766)) (q (w 0x17ba726c16706aa 0x19cc70e45ef833a 0x1d3a70ec6e50b72 0x1742727c6e90766) (w 0x1afc2e84e518d8a 0x395630785d09ca7 0x1082080c10117c1 0x16e472a4be18342)))) (q (q (q (w 0x270604c89c09cab 0x242110c0990441 0x26423940918132 0x2ade04c8ab688e7) (w 0x2b4a1b4c09906d1 0x26453a4ad38132 0x2b4604c8ad094eb 0x2cd2593c099164d)) (q (w 0x2644f84b358132 0x28c604c8a3093e3 0x29da5c6c0991719 0x2645c14a778132) (w 0x2dde04c8b769707 0x4a5cfc099173d 0x26458d40138132 0x28ae04c8a2a9637))) (q (q (w 0x6200bc099002d 0x26404940198132 0x1e3e04c878e8127 0x168a5ebc09917ad) (w 0x26463245a38132 0x303604c8c0c98cb 0x285a44dc0991135 0x26465d4a178132)) (q (w 0x2d0604c8b409977 0x10aa54ac0991529 0x2646ca442b8132 0x1c5e04c87169b2b) (w 0x2e02297c0990a5d 0x2640624b818132 0x37ce04c8df2818b 0x2232564c0991591)))))) (q (q (q (q (q (w 0x264547488d8132 0x26604c8dd4951f 0x27c26eacc191345 0xe443e94e578ef2) (w 0x396e00c88389cb3 0x1d9e3b3876512f1 0x135431886690d49 0x60c3138b569cbb)) (q (w 0x397e0d88ad096af 0x189c0bf86570ba5 0x5fc32b85d89cc3 0x28fc5ca4e638c4e) (w 0xac45044b958dd2 0xdbc16d82d508e6 0x1d7450b89fc88e7 0xeb45044e6586de))) (q (q (w 0x2ef2733c3ef07d2 0x399c1b18b8d1412 0x39a65c18d68977b 0xeee36182b10775) (w 0x2a3c11082b51511 0xd343924a898dd2 0x39b635982c09cd7 0x396e00980171cb5)) (q (w 0x39be19e83490fa5 0x1712738ce6d0e3d 0x1d645094e738b6e 0x39d63188cf09427) (w 0xa5e14b86310401 0x327273bc3410791 0x19408c4c9d947e 0x39ee1c68a109cf3)))) (q (q (q (w 0x39f613f828b0441 0x33ea73fc63103fa 0x1ee40bb4e8181ea 0x3a160c18dee9d07) (w 0xf9c13e82871511 0x12cc3a54a898766 0x165a743c4330962 0x3a265e38af1096a)) (q (w 0x29da547ca3f151d 0x376c39786a704ae 0x1a8a12bc659099e 0x5c00d4e8b8cf6) (w 0x25c200dc0130032 0x1a92746c8d91ada 0xf9a747c4d50c62 0x5c41604e91971a))) (q (q (w 0x391465c4e938692 0x1a7a74ac70112f2 0x3a5e30d86730516 0x357a74cc3ad0441) (w 0x1b344a44e9b855e 0x6b26afc6211abe 0x19142e14e9d849a 0x3a860dc8d7a9d3f)) (q (w 0x286a751c07514b1 0x80a146c36f051a 0x60c140862b1412 0x3a661d88e989d4b) (w 0x3a9e53b825503f1 0xb02746ce8d11e9 0x1de454a4ea9845a 0x3aae61183c6952b))))) (q (q (q (q (w 0x32e431386531ca1 0x379c0cb81fa9ca3 0x28e651c8d5e9d5b 0x328a6afc4c70d0d) (w 0x30341f544c5898a 0x2cd413e8b269947 0xee46ca4e679cce 0x3ac66bf897e9d5f)) (q (w 0xef2759c0f90f21 0x3ad61578ad71c1e 0x3a9a75bcdab15a1 0x3a6451e4ea785a2) (w 0x3ade1578eb69d73 0x113a3b5c76b1021 0x5fc4e648118866 0xa5e03d8296939b))) (q (q (w 0x80275dc6770bf5 0x45275ec27f0366 0x19f43514ebf81f6 0x3b0653b872b04fe) (w 0x3b0e32986270ba5 0x37c2762c6610441 0x19a42fd4ec79566 0x20d43284ec98e7a)) (q (w 0x227c21f88a2906b 0xac40bd82209147 0x142a765c2d505b6 0x19e449b4ecd8836) (w 0x106c2c385049d9f 0x3b4e0a98e669da3 0x2fa276ac1b71281 0x17625f4c67f0dca)))) (q (q (q (w 0x343276bc655080e 0x19ec55b4ed98ade 0x2ab276dcb2706e2 0xe647554edd80c6) (w 0x3b7e20c85049d57 0x3b32770c6690b39 0x103c2ec4ecd8b0e 0x1752771c62b030a)) (q (w 0x6142078ee58d7e 0x354630a8d509dcf 0x193a5e6c33b1799 0xf5c10644a98952) (w 0x2acc71e43d79412 0x3bae26786a69dd3 0x113a769c3091da5 0x303a776c0630832))) (q (q (w 0x10fc10046298c52 0x3772777c1b91292 0x37226eec41d0836 0x10647704ef18352) (w 0x2c1658281769dc3 0x3962779c26d0795 0x18ac7734e598716 0x3bd60348a5e9dcf)) (q (w 0xf9a77bc021057d 0xc2414a865b1d32 0xc243808a889df3 0x3bee1b487309513) (w 0x1daa77ec2551455 0x99c0ef476b86ea 0x1cd432288a69dff 0x3c0e0b685c29e03))))))) (q (q (q (q (q (q (w 0x1e2c4e04f058b6e 0x3c261ba89ee9e0f 0x1c043a684b5178d 0x2c6c2d88bc89e17) (w 0xcec15f45b186de 0x3c3e726892e9e1b 0xcde15f833710e9 0x2702788c6750b39)) (q (w 0x196c51f4f138cb6 0x8dc0c74f15903e 0x3c6633a86a49e2f 0x19cc40f8f130d3d) (w 0x6342ea4f139976 0x131c3534f1b881e 0x1c0c60684071702 0x25c278ec5d30ba2))) (q (q (w 0x231278fc8bb0c1a 0xad46bd4b6196c2 0x3c8e50482009e43 0x2d4459f86c51e39) (w 0x345c4c64f1d8ca6 0x2cde3408b369a2f 0x27bc5e385331d11 0x17ea5e3c6e51e0e)) (q (w 0x3a644804f078d02 0x3c4e30c8f129e4b 0x6e45998e991af5 0x2cda793c30f055e) (w 0x2cde5c683731382 0xb9278ec6251e39 0x2db46734f298d5a 0xc0c15786e90766)))) (q (q (q (w 0x339e5998e9896db 0x25c2604c4d51811 0x3ab2795c9791e3a 0x3032756c3090362) (w 0x10947884b3f967e 0x3a5e32d8e969e23 0x1b941108ac91e0d 0x2a0e2038a829593)) (q (w 0x262783c4c71e31 0x1cc204cc6c5139a 0x19d45fb49cd8aae 0x196c1104f198ce6) (w 0x1c1453387351e5b 0x384a797c7310d8a 0x3cc654b82eb0876 0x1a7a683c6751a0d))) (q (q (w 0x19ec6594f3384a6 0x317a79ac36906fa 0x9747994c5f8c12 0x1a263448cb29e67) (w 0x174c22182310d4d 0x188e31185d110ae 0x3cde38185570e65 0x1a22770c1991dc1)) (q (w 0xe3c59746898cb6 0x88279cc73f0e76 0x3cee362870514ce 0xda266cc60f19b1) (w 0x32ca79eccb30d02 0xdf479e4f3f8d02 0x3d0625f85aa9e7b 0x3b127a1c7911cdd))))) (q (q (q (q (w 0x1b1442b4ec58e0a 0x19c08c4f458e5a 0x1cc476287349e8f 0x1bd450e4ec586d2) (w 0x3d2634087f8943b 0xe4c1cb8d651c79 0x59e0b382c09acb 0xce4061853b09e1)) (q (w 0x79a061c2b51b02 0x164c6a341e784a6 0x14ee1578df489e3 0x3b5a6a3c3051d35) (w 0x18647884df58c4a 0x3b5e23e8c589d37 0x2d7a040c75b0101 0x1b4c7144b5f8c12))) (q (q (w 0x11ce18784729c53 0x3022732c30f1cc9 0x1bb45334c098ede 0x341e30c8d0694cf) (w 0x161261ac2291869 0x1b745ee458589be 0x38163058e0497bb 0x30a26f9c6e91be5)) (q (w 0xfcc6dc4c298dd6 0x3a4e36e8e929b73 0x3a9275bc30f1d6d 0x54c54a4ea5861e) (w 0x293e3b28a4e952b 0x3292733c3091ccd 0x1b6c7354ca58db6 0x2ef61848bbc9cd7)))) (q (q (q (w 0x1a22788c7591e69 0x1b6c6cc46898d26 0x387e1f98e1e9b33 0x39a21ddc2af0775) (w 0xf841eb4e69860a 0x3bbe3108eee87af 0x3be26eec3f31bb9 0x1b4c38f4ef98ee2)) (q (w 0x374e3048dd29e6b 0x37427a5c6091519 0x1b247034dd18522 0x3a9e1668ea69c0f) (w 0x2a222d8c7730b61 0x1d9476d4a898eba 0x2afe6208abe9db7 0x111c2228ebd0cc5))) (q (q (w 0x64c15882210916 0x173c67c800f0476 0x1b2439986cf09fa 0x38416d856705aa) (w 0x2de45134cf986f6 0x293e1848a4e944f 0x3b6a5bcc4cd1ba1 0x1c147964dd186ea)) (q (w 0xda475ec7310e6a 0x131c33e86a49db7 0x3d36213844e9e5b 0x1cca761c1831d85) (w 0x6245b84f4f8d8a 0x3d461578b5105a6 0xb125fdcbfb13fd 0x154227416b82d6)))))) (q (q (q (q (q (w 0x464031844e9ea7 0x95429987509eab 0x189412b869f0ad6 0x19ec44e8cb90ca6) (w 0x1d643808b5114ee 0x39f40d8820084af 0x22766b4836714ee 0x5027abca771d95)) (q (w 0x181c45f4035806a 0x25ca54dca9b117a 0x23127acc8bb0c16 0x28fc40f4f5b8c16) (w 0x182c4cc4f5d8f42 0x19ec34e4f5f9196 0x95c5a884d514ee 0x95e32987010eb2))) (q (q (w 0xbea7b0cedf0bfd 0x28fa7b1c6bf0d9a 0x3a5e3ac881f1d2e 0x3d964c686071331) (w 0x3d9e46d860711b9 0x1d02501ca0312e5 0x1b3433483010712 0x106407485ff0b3a)) (q (w 0x15e43768a810a0e 0x17762ee85049ed3 0x3dae4cc8f1110fd 0x8827b6c60710f9) (w 0xffa5f9ca7717e6 0x3dbe00b80190026 0x1cc27b8cbaf130d 0xad45644f738d8a)))) (q (q (q (w 0x28fc6bd8f758d9a 0x33b417c4f778372 0x1ca43958bf30362 0xabc0c185d91dca) (w 0x33b67428379060a 0x37e27bccaa91365 0x147c4a64f7b8af2 0x3dfe6cd85aa9efb)) (q (w 0x31227c0c16d057d 0x1b44314f83892e 0x3e1e1518c349f0b 0x26aa19bc16d066d) (w 0xa941624f898a3e 0x2afe22c8abe9f17 0x4527c6c0ef0229 0x5cc0014f8f81f2))) (q (q (w 0x16ce36e85b3057e 0x20246cd85290a09 0x14a40824f91900a 0x25627c9c8091f22) (w 0x1140d74f95870e 0x1da43298622835f 0x147c4ab4f978b72 0x1db41858cd09f33)) (q (w 0x23623b6c8f11216 0x344a668c8d50a3a 0x53c59a4d138ace 0x3e6e59b89ee966b) (w 0x25ea7cec4d90d49 0x3e864ac8f9f8a36 0x3cbe37686191e5d 0x276a703c5791c0d))))) (q (q (q (q (w 0x1f6a512c701144a 0xe244f44fa3867a 0x32ba4f4c3c90586 0x3e9e2d48fa58af2) (w 0x36e27d4c8930b55 0x33044594fab8942 0x270c25087f49983 0x141c28589f909be)) (q (w 0x1fd62bc8c8f1b7e 0x25fa7d6c26904f5 0x1d644bf4faf8a36 0x146c3bf4fb18ede) (w 0x3ed628d890e9f67 0x3ede46a851b11b1 0x19147dcc60d10e9 0x3ef624f8db89f77))) (q (q (w 0x35ca7dfc51b11e9 0x298a2a8c5510aba 0x36e27e0c5b90c26 0x3bf41f74fc3808e) (w 0x187c6074efd87d2 0x379c11d81968c3f 0x158c49b4c0f83f6 0x1fec1804de78aa6)) (q (w 0x3f1e12a82209f8b 0x1a9a7e4c51f11e1 0x6a77cc2951df2 0x222a7e5c5530ac6) (w 0x14f42b3887b15aa 0x4546ff83c89f9b 0x31fa6ffc2c3053e 0x3f3e1e6811b04ce)))) (q (q (q (w 0x3f3a7e8c53d19fd 0xd2c6ff429b8536 0x8ec11a81fc9bff 0x16744e78ae29f9f) (w 0x270c39d83890cd2 0x1bb42bc8f690d62 0x15642b08876939f 0x3da628d895c95c7)) (q (w 0x25261ff83fb1291 0x23527e9c2370441 0xd3c3e94fd58a36 0x1bf42984fd7867e) (w 0xa298c58309be 0x17127ecc2bf02e2 0x146c4784fdb8046 0x3f7e15182c29fbb))) (q (q (w 0xe2430186cd1af5 0x27e44e184190cd2 0x3f8637685070a16 0x36dc3348e1117e1) (w 0x110607d844101f6 0x1f2a708c4e11b8d 0x371c3e184e10c72 0x18fc115831f035a)) (q (w 0x329c523824d0042 0x28bc36b89d905ca 0x3ec16e88ed0542 0xc7e77089f8835b) (w 0x3842770caa51ae2 0x364c6b88507074a 0x384607d82dd11da 0xd2415f82250799))))))))) (q (q (q (q (q (q (q (q (w 0x15e407d8ee09fc7 0x379636e8de49dc3 0x142a7f2c51f116d 0x4241728fe7809e) (w 0x3bee2b38efa9fd3 0x6e40da8edb10dd 0x1b1437a8ec89fd7 0x10dc6de4ec98d7a)) (q (w 0x1bd45348e309fdb 0x1bd40a386c50d92 0x188426e8f60828f 0x2c4c24584fd1b7a) (w 0xfe2534c5670e5a 0x105420880170032 0x10560df8eda8823 0x3d46d488eb1fc2))) (q (q (w 0x3d866d4890e9c63 0x36a44854fef8a36 0x29a27f7cfef1fe3 0x6e40a389cf0c2a) (w 0x221447f85790dda 0x3fce0dc89ce94d3 0x3fac329827f181d 0xc5c2b387171db6)) (q (w 0x186c7f9861b10de 0x268406780c714d2 0x36a448c47179fde 0x1f6c75987f494d3) (w 0x3cbc19d83cd04de 0x21c44398fcd191e 0x168439b886f10d6 0x38c23fac5791882)))) (q (q (q (w 0x1fd62bc87f50ace 0x29a2439c0f51fc1 0x33c38b831d0fea 0x3fbc4d080cb01a2) (w 0x1fd630d8ff28e2f 0x3eca38bc7171fe1 0x29a64ab87170e6e 0x29a4718cda91c95)) (q (w 0x12847e147178e2e 0x344088850b13f2 0x2a02534c5790196 0x20ac6cd889109be) (w 0x29a45564d9b900e 0x19c6dc4eb38bb6 0x142c4fc84a10232 0x268475987169f67))) (q (q (w 0x3d42c58fe08e2f 0x3ace7df81b90612 0x3bf27e6c51b12f1 0x38dc18c856702a6) (w 0x21ea71bc86f11ea 0x159c7974efd8a36 0x1c5c7e68efd06ea 0x3acc71b89a1019e)) (q (w 0x1c5c1e089a1019e 0x3ace21b85f89c6f 0x13f439d8669088a 0x3dcc39886c70dea) (w 0x1bb457b83750ace 0x38dc47f8579018e 0x2e327f5c9a10e2e 0x186479789cf037e))))) (q (q (q (q (w 0x3aca797c86f1fa2 0x13f439d86690c32 0x1cc435e86c70dea 0x3cbc1ba85671ee6) (w 0x31c71b85791fd6 0x38de38b89a1019e 0x17e468386130919 0x12446b984b1096a)) (q (w 0x3dcc09e81410a72 0x2b8c0a98883098a 0x21ca09ec87706ea 0x3eaa246c1b90612) (w 0x1ad439d8a811942 0x5b430685c30d5e 0x1b5c387864513c6 0x3f446c744c58af2))) (q (q (w 0x123445b8957098a 0x1bb409e894d0af2 0x176c71b88f110ee 0x32c06880cf018e) (w 0x26aa09ec7171342 0x13f424489371a0e 0x3dcc39886c70e06 0x221c37683750ace)) (q (w 0x31c09e890112b2 0x4f638b89a1019e 0x4f43b8877312f1 0x366c2d544898e2e) (w 0x46407c846d1f4e 0x176c387893b14d2 0x1dc41e080d1019e 0x1374283448d8af2)))) (q (q (q (w 0x26842468488898b 0x238c09ec717027a 0x123607c8f468913 0x137c624471796ca) (w 0x2aec28389f90942 0x233a439c5790a16 0x23624f1c13d1b52 0x1fd646a851b0fea)) (q (w 0x32406680f51f65 0x176c2bd87f5115e 0x1cc420a81468feb 0x1fd443683750ace) (w 0x1dc47ea88d90af6 0x235446689e30912 0x367209ec9a1027a 0x3f9c708414781f6))) (q (q (w 0x4f220ac0fb1ae2 0x122628f813d94a6 0x1db23fac2850d49 0xe6c4e1461d8c3a) (w 0x18747ca85791ef6 0x187609e86f10912 0x3e523b6c48912ad 0x12243b686171dc2)) (q (w 0x4f630e813d0de2 0xf341e4838f0fb5 0x289479f8efa8913 0x255a30ec7010ace) (w 0x163400d476d9f9a 0x357468680810cb2 0x222c43d87010dca 0xa84638401b9f62)))))) (q (q (q (q (q (w 0x33a447a890f13c7 0x6c28d897f0c3a 0x1db47d889a1019e 0x3c4451a401b827a) (w 0x364c6b988f114d3 0x2041c4856f0b1a 0x1c04372881f1a1a 0x6c4ae8877129a)) (q (w 0x33c09e876d1f62 0x4f44d7401b9342 0x357631f8dc695c7 0x141c28485771f85) (w 0x34647e786629b37 0x10dc2028d9f06d2 0x159c38084fd114a 0x159c27e84470c42))) (q (q (w 0x38d43a185fa9b3b 0x18846ce86cf0d96 0x18740dc86e501d2 0x36742bd84c48c3b) (w 0x312a30ec1b90c3a 0x271c55d8dbf092e 0x3d42bd8cd70b0a 0x2bdc063861d118a)) (q (w 0x187657189a10036 0x261a625c24d1b8d 0x22945b088c5150e 0x137435a84fd0802) (w 0x1b5c2b381191b36 0x367e20284fc950f 0x36740cc82e511fd 0x4646cd86b909ba)))) (q (q (q (w 0x3d454380f50bb6 0x34406385db0c3a 0x268400d8af70196 0x18764ab89ab15c6) (w 0x11c543c4971955 0x33fc08c85ab1b7e 0x35fc07a89c70b0a 0x2b8e27f89a7128e)) (q (w 0x2bde1dc8fd11b29 0x2b8c3808759103e 0x2684068813d0e1e 0x23aa6cec61d0036) (w 0x159c67487311856 0x207c1c489d910de 0x367457187010eb2 0x344067813d0e1e))) (q (q (w 0x6e30e801b1342 0x46419080410f65 0x88c48583c90796 0x3d40a4814d0b0a) (w 0x364c4788a3f0766 0x207c68683890ade 0x254c4ae87010eb2 0x4f430e801b1242)) (q (w 0x268406580d1019e 0x165a0a4c51f0037 0x255a190c46108ca 0x155c7448a3f0cb6) (w 0x168479e8bff0e62 0x1c0437084ff070e 0x268406788770eae 0x52400d813d12ba))))) (q (q (q (q (w 0x1dac477890a870f 0x155c7cd461d8e02 0x24f41c4890b1d12 0x187415084ff13b2) (w 0x21dc3ab838711e2 0x33c09e814912ba 0x6e00d86e11342 0x6c47141499faa)) (q (w 0x1cc461588ce870f 0xe243ac87011f36 0x6c4748387103e 0x52446c8fd1027a) (w 0x137c28341498036 0x2b1a30ec583070f 0x424601476b89c2 0x1ece5d2886a8213))) (q (q (w 0xf3a49ec33b1245 0x1914563c16d1622 0x2c4665c872d12e2 0x248c5d2c0c7177d) (w 0x1f5442a4c03866e 0x30ae15083ce90ab 0x2f726cec19305b1 0x154c58940d381a6)) (q (w 0x301c1d983211d12 0x3162603c7010dd2 0xb04708c2bf054a 0x191423f8c270676) (w 0x2e140b688a90346 0x33c75f4e378dae 0x33a474088849d67 0xaf408a4f2f9232)))) (q (q (q (w 0x309c43e86451152 0x3cf6380833b16a2 0x189c7e586790d3d 0x320279fcd550ca6) (w 0xb044b3839d02e2 0x21f430385b71b26 0x45406880cb1e7e 0x3a04440857b1e7a)) (q (w 0x33a447682a10dae 0x3cf614a82dd01ea 0x21aa79fce8110fd 0x33a479f8e811e7a) (w 0xa840d087ea9e7b 0x3cf66748f3d1e7e 0x21ba79fc2a11839 0x223416186e9019e))) (q (q (w 0x3a044374f478676 0x3d1c07a89d49ef7 0x3dea7a3c3731382 0x196c4e08e890dd2) (w 0x3d1c4f78c270aa6 0x15ec67486d709fe 0x353c2cb4f478b42 0x353e3a885530e56)) (q (w 0xbe27bdc16d1151 0x28f27cac6c10d9e 0x3e47874fa79582 0x1b5c0678115019e) (w 0x55c03d82009f67 0x3cf47a34fc38362 0x3cf66748e81110a 0x301c1c489d911fd))))))) (q (q (q (q (q (q (w 0x2cdc2a98bc71d12 0x3cf43728f131f36 0x3cfa59bc5a109fe 0x2e944534bc781f6) (w 0x137435a8b4a974b 0x159c45289109697 0x21c426e80c7079e 0x3a04283811513aa)) (q (w 0xcec2bd88b301ea 0x82c2218ccc980f 0x9fc33d8f2d0d4a 0x21c406385671db6) (w 0x18c407a8e81022a 0x301e48c8c5d180e 0x1cc42b38e8110e1 0x1a92603c701180e))) (q (q (w 0x3cf631884fd0886 0x389c08a88af018e 0x1ba46a788cd020e 0x15ec446867b0d82) (w 0x23744e08c0d0442 0x16841b7837306c6 0x72a7a3c4ff1e26 0x18c422682650122)) (q (w 0x165c26c8f2d096e 0x19ec1f5875102ae 0x18c463f41cb8506 0xb644578119052a) (w 0x113671388a902ca 0x309c32d8e651b39 0x12dc22689e0896f 0x4940088015039a)))) (q (q (q (w 0x3d40e582210672 0x1c3c4e08e890d86 0x1c045a884ff1e26 0xb74613865b0c8a) (w 0x49419c444d8b42 0x12dc0e580110442 0x1b0c789844d11ba 0x2d444e08e890dd2)) (q (w 0x1684613865b0e02 0x594454401189fe 0x233447c88f705b2 0x15ec00841258d86) (w 0x270474486e9024a 0x154c27d86450cb6 0x3d1c4f78c2716a2 0x317467487010b42))) (q (q (w 0xf9a008c4ff1e26 0x3882092c295061e 0x334c7b98bf30d7a 0x364a0e5c36f1436) (w 0x232c092844d8712 0x2fda25bc36f1c4e 0x72c2a985631d36 0x35c428581990832)) (q (w 0x41c25b899911d2 0x2bb427e41cb91d2 0x1b0431886a50886 0x41c27f8af11a9e) (w 0x389c459827f0cf6 0xe246c844b794ee 0x15ec2d084b713c3 0x12de48c88cf020e))))) (q (q (q (q (w 0x207a613c6250d39 0x12dc63fc91313c2 0x12de083857b1232 0x22a40b28aed05b1) (w 0x278457846c38d86 0x27fc32281070d86 0x19e43808b511222 0x233c3f485530416)) (q (w 0x41c25b8c7f18ba 0x2aea25bc57b1232 0x5ec16946c381f6 0x1c404849e1861e) (w 0x85c10c83be80e3 0xdcc4e0888c8123 0x223627386d0877f 0x16ec1bf832b0da1))) (q (q (w 0x154c2738d55144a 0xdfe380881f1d12 0x31fe32d82330d45 0x19ec3988efb06fd) (w 0x1c047448af10aa6 0x31fe2568c7e86ff 0x2a026a7c64518bd 0x159c68a4d9d8d72)) (q (w 0x394438184109a2b 0x3dec4b94e219972 0x3d1e45d89711df7 0x2c427b9c8d912f6) (w 0x229a588cc030d8e 0x1b1c32284fd0802 0x2c4419d87310e6a 0xafa453c337018e)))) (q (q (q (w 0x8c6814b11819e 0x20bc298811f0f06 0x374c0d1847f1866 0x24a44b98f73170a) (w 0x25c40b68b1106aa 0x47e46c897b1176 0x14c633e84c70d45 0xdcc32986251e89)) (q (w 0x158c2988dd89867 0x2e346068c330aa6 0x16f4795865306c6 0x13f40638e488a63) (w 0x374e25a86a29867 0x2abe2eb8aaf09f9 0x132c351867d1719 0xdfa724c363181a))) (q (q (w 0x23d27a2c6e9147e 0x13fc5128f4514f6 0x29ba7b9c8d902da 0x19e43748cb318fe) (w 0x3dee2c68d0c98ff 0x19e43a8856f1c4d 0x2db44b98dd911ea 0x27dc50b8f130aa6)) (q (w 0x21725b6cc5d1176 0x110c03684450fea 0x45406384fd0232 0x19ec65988f501f6) (w 0x15bc22644438f42 0x1b044e88af10feb 0x19ec65988f50886 0x2bba221c7a114ee)))))) (q (q (q (q (q (w 0x1a7430c89730342 0x154c3958dd9098e 0x19ec65988f50886 0x110e3d08c5d14ee) (w 0x16457887f514dd 0x19e465988f50636 0x110c3f485531bb2 0x31743d08b6d121e)) (q (w 0x2f0c0c940599176 0xdbc1578c9f0606 0x110e06389a08637 0xdbc7954b6d991a) (w 0x2efc1ad4f2b8b7a 0xd6e50d86c706de 0x26125dfcb8d1d79 0x111c222825d081a))) (q (q (w 0x261610b84fd1e7a 0x3af65cc82a111e9 0x1b1c68a8e8110f5 0x23645df8295130a) (w 0xcec6598ebc930b 0x2efc10b89ef0cf6 0xc2474c8fa69d7b 0x2efc10b8b9b11ea)) (q (w 0x2e6e46c8ebd12fe 0x2e6a75eca5311e9 0x26164bd8985018e 0x37642668071112d) (w 0x55c32c80db01c6 0x283439a828d0e06 0x289c1b7830f1436 0xa545df8217130a)))) (q (q (q (w 0x3d1463f878880e3 0x23d44f188d8851b 0x1336512890f1e8a 0x3cf426e8a0513a1) (w 0x23d407d8115018e 0x2fcc13f867b1966 0x133627f8a25099a 0xa340678ebf11e9)) (q (w 0x1f4a4c2c4ff11b2 0x1adc1538ba9044a 0xe4c6388585078a 0x25d449482431fae) (w 0x12b468649e3892a 0x7b445486a512e6 0x191416c816503ea 0x3d5c5eb89ff0562))) (q (q (w 0x18fc5b289e314ee 0x24a408a80c70232 0x23d407d87010daa 0x7d633c87a11966) (w 0x278e2a985631bb1 0x2b1c4c34a059c42 0x6841ef4ac7918a 0x2f5e05a80e49737)) (q (w 0x3dca638c1b11719 0x1cc419d88d90dba 0x1a1c3514f3d8e02 0x1fce18487f29ee7) (w 0x1fca5f4c59117d1 0x3e6e3748295077e 0x142a7d3ccd317e5 0x6844bb4fcb8ade))))) (q (q (q (q (w 0x3f3e02c88d892ef 0x1e425aec38916b9 0xa9401487db1942 0x248c15f86b90546) (w 0x18340b6845d079e 0x35fc0e540298dae 0x3f4466941cb89fe 0x72c482831b8636)) (q (w 0x22ca0e5c91f11d2 0xc6e45788b10636 0x16b222ecfd71bbd 0x9a41e54cd38a8e) (w 0x117622e83911bbf 0x26761e5899d0799 0x3f9e5f288090fb6 0x3f9a7f5c0cd08d9))) (q (q (w 0x427f7c5ab1126 0x22cc4658ff1966e 0x312403487929feb 0x3e347c78ff788be) (w 0x36fc5f280cf0236 0x37127c7c5790b56 0x22a439d8c0b0b0a 0x344c68a86450dea)) (q (w 0x16dc2528f8f10d6 0x36fc0a48a9b117e 0x22bc2bc88c1116a 0xc6a459c8b31fea) (w 0x3fd445982bb14a6 0x316429e8f008637 0x24f2459cdbf0b52 0x328405688b318b2)))) (q (q (q (w 0xcdc0638b4b0a0e 0x18346df85a90a7a 0x15ec459c16d0daa 0x72c00888ce927b) (w 0x12da5a5c31b127a 0x3e9a25bc2bb0022 0x32cc785867b1256 0x23ac3748093147e)) (q (w 0x72c3d08011096e 0x4627f8b4b0576 0x31040e5c0f510e5 0x16ac6df8d0f0af2) (w 0x3fac10a44b78af2 0xc6e25b831a9257 0x72e6df81cb0b55 0x2632008c31b0021))) (q (q (w 0x72a18dc9111fe2 0x22f42bc892d1306 0x25ca008c0110636 0x1bc47898fcf1c6e) (w 0x47a18dc9711176 0x159c4f1887b092a 0xaec45381490a7a 0x3c7c45d86f10e1e)) (q (w 0xc6c4bf89710daa 0x3af208fc011121e 0x25fc08f88d916da 0x46008890f0636) (w 0xf0427f8af706fd 0x232c45886e90e02 0xaec477893d023f 0x2bcc3a8431b8022)))))))) (q (q (q (q (q (q (q (w 0x22364468e88896f 0xabc7ae8a3f0b76 0x47c38087a10dd2 0x47e27f88cb1162) (w 0x1292453cf451199 0x23ec47c8c490b6e 0x1ba4157888c927b 0x150449e488d8e02)) (q (w 0x207c2dd888d10de 0x16a46df838904ea 0x15ec66b83c9079a 0x289c30684ff1ab2) (w 0x2894398833b114e 0x3f4438083c109fe 0x26840668ae2914f 0x229c4748a271116))) (q (q (w 0xc6c47e811f0e1e 0x259c7eb411f8022 0x312413a8d27079a 0x159c50e431b9012) (w 0x22cc3d98ba1161e 0xd3c13947b38af2 0x229e4498c491422 0x36fc29e8fa70486)) (q (w 0x21ac5f285ab0b52 0x310468788af144e 0x1eba459c579191e 0x1bf458747af80d6) (w 0x224c7f3893d904e 0x1c3c2d585a91b7e 0x15e46478c411a1e 0x4408f87b31166)))) (q (q (q (w 0xf341348fb2823f 0x22f449689830696 0x23da3d9c011023e 0x159c3988f1111de) (w 0x1c0408f87b310fa 0x23f447b47b38022 0x3e9c33d88b39966 0x19e44594a1d8f42)) (q (w 0x1e8450e85530492 0x47c62e87b311b6 0x9d462442498022 0x24f41a58be5079a) (w 0x16a42d58dbf1126 0x22f449689830e1e 0x2f9445347a18af2 0x15e464785ab1b7e))) (q (q (w 0x260c7d382430f67 0x236c513887d125a 0x26342bc8c050f42 0x47e008811f0492) (w 0x278c477828d11e9 0x13fc02c8fcf1e7a 0x25c445d83c10de2 0x37da02cc011023e)) (q (w 0x36a40084249881a 0x4608f805912fe 0x2aba02cc6191e0d 0x1b1c1b9836f0816) (w 0x242465c82c70d8a 0x3f4432985bd0e1e 0xa3659b8c06823f 0x32e4363840b1865))))) (q (q (q (q (w 0x16ac25e8c268f43 0x32e437a873b0cd2 0x301408f85790ca6 0x215a08fc11f0af2) (w 0xb1c362837306de 0x42453c6531972 0xb4427e411f823e 0x194c474840b172e)) (q (w 0xb1c65c86c71aaa 0x242640786a29167 0x1bd43d08b0f1165 0x4408f8fd11972) (w 0x447958530823f 0xcec4db4531823e 0x27fc4f18c7f11ea 0x243c00886531d2a))) (q (q (w 0x8823d0c11f0a62 0x36cc4874285850a 0x47c3d0897f0a62 0x2d4437a8b0e9167) (w 0x243c3d0897f1166 0x46008811f0a62 0x19145b0833b158d 0x261a08fcbb511c6)) (q (w 0x238c5b0833b1806 0x47c39686c7118a 0x47c1b78918823f 0x2b943a8411f8022) (w 0x1a0e34187508a63 0xcda08fcfd1023d 0x3afc48247a1974a 0xd6c5e480c70606)))) (q (q (q (w 0x1b1c36a87a111d2 0x1cd4398898d0c8a 0x2d844628fd113de 0x1e84471435b9232) (w 0x1b1c39a8645130e 0x32a2459c73116c2 0x110c62184fd0476 0x1cd439886c71166)) (q (w 0x2bf4008811f118a 0x2464008811f06b6 0xa4471411f8022 0x2314014c93b130e) (w 0x3b74054435b879a 0x276c589849102b2 0x231443089af0e02 0x99c1e085ab097a))) (q (q (w 0xcec1ad8a27079a 0x5662bd8011023e 0x26bc40b868314ed 0xe242b788c50052) (w 0xcec1e683c90b52 0x56429e85530ac6 0x22120acc011023e 0xa47f3835b944e)) (q (w 0x16ac6df8893118a 0x323c6208d0f079a 0x47c19d81590af2 0x3f4439840298022) (w 0x26bc341c70102b3 0x3f9c1ad88e2902f 0x1b1c5b089870f42 0x224c39a87310c8a)))))) (q (q (q (q (q (w 0x16a42d58dbf0a7a 0x323c6208d0f118a 0x47c01488170af2 0x3cbc47140298022) (w 0x4448c89af06de 0xd6e06388a4823f 0x1e861f983f50a09 0x104400c83ff1c7d)) (q (w 0x158c2a980170026 0x26bc08f86828ac7 0x15e40e5411f8022 0x21120e5c99b1276) (w 0x3a6406d82f90386 0x72c46246838dda 0x174208fc011023e 0x18c77f41cb8c8a))) (q (q (w 0x22ce7ad899290c3 0x14944e38497104d 0x36fc1c486e91d12 0x23fc7d985a90b56) (w 0xf345e382690792 0x1c3c47181491326 0x23144cd893b09fe 0x35c460983cc927b)) (q (w 0x172427e49ef81f6 0x3a24166888d09ce 0x23fc3748a3f1706 0x28944ed893d13de) (w 0xcec4d788c509fe 0x30140088029023e 0xb360d08de28053 0x2bea014c57b0051)))) (q (q (q (w 0x16ac6df885f1126 0xf3413782750792 0x23144cd833b0af2 0xa608f80110052) (w 0x3a4513831d1c0d 0x23fc3d98873110a 0x14f439886f51402 0x3eb42d48dbf0b56)) (q (w 0x266c49d83c10de2 0xa440b8579118a 0x444bc811f0022 0xa62d08cc10023) (w 0x1ecc1cc8c250795 0x13fc3ac88cb14ba 0x287a08fc8c1116a 0x23122e4c29f01d2))) (q (q (w 0xa42d08011023e 0x1e4477a8454902f 0x29241cc8e6f1026 0x204e26f850701de) (w 0x64c454801d1b71 0x30b4111822b045e 0x204c45787ed01c2 0x230445a86f10676)) (q (w 0x224c647886b0782 0x13452483990b56 0x137c28380ef1502 0x340c64c4813917a) (w 0x16cc09e8111117e 0x4f646088b50576 0x22a468180231b71 0x38461681650b8e))))) (q (q (q (q (w 0x30d409e88af06f6 0x1b543788813079a 0xe64647886b0782 0x3bc540804d1492) (w 0x224c41384df0a0e 0x205c4608dbf0b56 0x22d4465802915aa 0x443ac8a5d0e1e)) (q (w 0x4f645e84ff0b42 0x4f43038f910f59 0x2a042838399009a 0x209c26f8a491b62) (w 0x2b546df85ab1126 0x1c3c3ac88cb14ba 0x22d42d0801109fe 0x205c01488bd1182))) (q (q (w 0x1f9c2a7404d918a 0x31223f3cc87027b 0x224c22f88731256 0x15e45f28dbf0b56) (w 0x224c2c2813c9027 0x15e46df85a90b56 0x32b465789151026 0x443b8804d0e1e)) (q (w 0x384449148178b42 0x32ba439c16d079e 0x1ac236488d9026 0x22364cd888c9127) (w 0x45408c80671955 0x1ac5e8492b88da 0x1c3c3d0888c927b 0x22342bc8c92911b)))) (q (q (q (w 0x16846498010911b 0x27be09e85a893b7 0x3e1c5464a018f42 0x16dc45485e50d76) (w 0x524471899302da 0x94407d88ff0f3e 0x29246d88a810a0e 0x36fc50084df0dfa)) (q (w 0x223438788851f52 0x168400886d5009a 0x205c5b089db1882 0x205c4c388171232) (w 0x1684008870f1f4a 0x276e6478fee902f 0x269a4f7c70f13dd 0x24ac22f4a1d9882))) (q (q (w 0x20dc6488da69257 0x1414285846d0ffe 0x24f44958a1f892e 0x16a42d58a1d0a82) (w 0x2abe30687a11b7e 0x11b42d68abb0985 0x1f8c22f892b102a 0x1d646bf8aae8fc7)) (q (w 0x168400884ff0e1e 0x287c3f14815809a 0x36fc3d0860d127a 0x1c3c2d485ab0a82) (w 0x13440a857b1336 0x28743d089ef102b 0x24ae2d080110eb2 0x24aa3d6cf930f59))))))) (q (q (q (q (q (q (w 0x125c4e3492b8b0a 0x24ac50fc5ab13df 0x30f4623492b9b7e 0x1f8c03584e30236) (w 0x23a23f1c60d0daa 0x2abe0b2816d14fa 0x16b423d84770b8d 0x1f8c55787e708ef)) (q (w 0x15c44a389a71116 0x1d6449585790aee 0x168400886f10e1e 0x183436a88170782) (w 0x28023f3c815009a 0x266c40a870f0b0a 0x24ae50f8dbf0fce 0x1c3c4cd893b0fc5))) (q (q (w 0x15c42bb87e7009a 0x29f447147e39256 0x11da495c16502da 0xf04442892b190e) (w 0x183440a87e70fc6 0x205c02686f10daa 0x11de2bc89da809b 0x205a3f1c5791f51)) (q (w 0x443ac898d1b52 0xf323f3c04d0b42 0x36fa1a7c34f04de 0x1f9c4c348158af2) (w 0x594430404d809a 0x189471d86a1089e 0x141433484190816 0x204c41384df1b62)))) (q (q (q (w 0x3ea42d485ab097a 0x32b465789150af2 0x4438787710ca6 0x1f9e014804d0b42) (w 0x204e39d82510cdd 0x3ea441384df1bf1 0x16a42d58c931882 0x1f9c446870f0f42)) (q (w 0x3e942d080110052 0x1f9e2d080110e1e 0x1c3c3f38fa51b7d 0x244a3f3c5a10022) (w 0x205e3b8865319be 0x316c15783030d05 0x1a0c77088fe8d07 0x5241b78f1b0f4a))) (q (q (w 0x205c48c89930b72 0x1f9c302860b195e 0x1684008870f0052 0x391c1604029809a) (w 0x15c42a085a88d07 0x11c6ee8db88fcf 0x271c55680c9092e 0x266c49e87e71342)) (q (w 0x205e6df85ab118a 0x16e44cc84a50635 0x28742e884770b6a 0x1d643298625023e) (w 0x36fc3d0840b102e 0x1342d080110b56 0x3d5218dc0290fce 0xc6a281c4190a06))))) (q (q (q (q (w 0x79c180431b8af6 0x113c35f86cd0b72 0x102c31285d10d42 0xe2433480e90832) (w 0x29246d885070a0a 0x51c41388b109be 0x1d6432988cb0fc6 0x4438788c1118a)) (q (w 0x1e84014804d0b42 0x1ac12241e7897a 0x3ec2368165094a 0x102c71d86b501f2) (w 0x125c3e085050a16 0x224409e88231056 0x1e846df85ab0e1e 0x31c08d4245943a))) (q (q (w 0x113c6de806308db 0x106420586250ba2 0x194c12284df0a0a 0x12f42d4853d0eb2) (w 0x161441342458b56 0x79c122899b13de 0x1342d080110e1e 0x16a43d08dbf0636)) (q (w 0x21aa0f3c57b0b56 0x16840088029023e 0x91640a8476823f 0x3d7c498887f131e) (w 0x181420585d10b72 0x79c014811f0c16 0x194c2d080110eb2 0xdf40c7411f809a)))) (q (q (q (w 0x36f468c80df01c2 0x102c71d85d10d8a 0x134329811f0ace 0x229208fc1e70c0a) (w 0xff2164c6d10592 0x13a4273831b802e 0x342478d87270592 0x3f040a48a830ba2)) (q (w 0x102c38085b90dca 0x47c7ad877f1326 0x1342d080110de2 0x79c30280290782) (w 0x1af45c48b708053 0xea43a0404d855e 0x79e3b88d36823f 0x38841bec53d0b59))) (q (q (w 0x79c34f84bd095e 0x194c3138771052a 0x1c3c657828c88ef 0x32c3c9428d8e6e) (w 0x11cc46f44af81a2 0x150465547c1922a 0x16a46df850b092e 0x130466948158b56)) (q (w 0x1bc40a8df1102f 0x32455987870f32 0x33a44364799803e 0x3224513447388e6) (w 0x1e642398871119e 0x464063863f0f82 0x23b40e7870f022a 0xa414680fb05ba)))))) (w 0x47391fa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,19275956037725488262696618093675855876),(3,1148554810352263352),(6,1148550411634647255),(8,77380587516760990008942679),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,1139537711398051893),(18,15302582372),(20,9335011860384760733783),(24,16644759672),(26,544753163818933820264635596944),(36,74357461157846294518423702),(38,626473526984174748038197510279),(44,1153054011261837488),(56,2854839792378200246456834864150491233277182039),(62,16643981398),(63,9408947493957323702462),(64,9408979023553701355727),(66,8301958157414907936913),(70,563007134804353069),(72,139650796011693),(73,9408979020803646873781),(76,626473528533903912762921525398),(79,3691323399),(97,5071174397523272421231499501068471),(98,5172638443557316751253578446143660),(105,454892702778236933),(115,76472380379407893694480530),(123,21103644601263457654040081686669410348),(128,47832917008403),(130,51682885648391),(132,391843407506776071),(143,69826371108911),(146,77380144655278989490167977),(150,77378373745326616365891759),(157,846779546632364196),(158,307041169708493860410606764060),(163,572010484829003831),(164,139103724535895),(172,9445872513896585896023),(174,1148554810352263394),(175,633902075796053850299794063534),(176,9445872508950931800237),(177,1139543210634780829),(179,4279914870218672152617),(181,4279883343371408932869),(186,10773132750418941878276),(187,10773348923201055662084),(188,10773348927599370608644),(209,4464575992130506661895),(213,262460819745340580137078677510),(214,36573769570976976991485972),(215,10847144912193109417993),(227,8707894634869595381927),(229,1044961022799544429),(232,287221736446443472858439368745),(238,6612323053149729590709282486427670),(243,76473450484245892672528553),(244,572025879938302012),(248,1121500773102297223),(250,1569466270613122298662671570164394042783975075666064842781),(251,21104030009139818081447655068085469228),(259,9445881516150992003248),(261,981897982156210240),(262,9076653871010986516646),(263,468396903785209861),(266,2751627281),(269,15089936610131060293671),(271,20856405592772658254225414),(272,12483674284),(290,314468810091766577252987641885),(292,990909030104211589),(293,468430992873758767),(299,77078356138428975835414709),(309,9408924967160811806901),(312,563013731270271021),(313,35738154803217),(317,69823350833199),(320,1031430430090764457),(322,1085469776657350801),(326,631425892452492529781187280949),(331,1085468676608802961),(333,70123933284778682259775508),(334,1002768005627685544232784904196),(342,69827377504315),(351,32988905898004),(355,9445872508951536042172),(356,5071211536631588105249930264092837),(358,4058752127205888040982),(367,5172638446277990141194655717916862),(368,463906499438460975),(379,855785096552431766),(383,9076653869361651949718),(397,8043730788922128744580),(399,574473998380395573308752715798),(400,123160269340877),(406,66498963579883003948712076),(408,869298094457921558),(410,1108009767241474203),(411,633901772789241148365995319316),(419,563013731270221853),(423,35737148137501),(429,1031445275242807317),(430,1761387),(436,139100905914525),(446,14831853648),(447,348491518001465399849191168227942816268468),(448,1135012671898681500),(449,77078282130749907755303060),(450,1135011022027219100),(451,51683154124822),(477,77380661434346623454322867),(478,628947895979257966596365402260),(479,9408979023553701093565),(487,454896551270432809),(491,77682560577619534850367654),(495,47833453879334),(507,544991084745760809),(508,108311694327940),(509,109411205955716),(510,116008275722372),(511,124804368744580),(513,178125984538628),(520,1031444175731146949),(522,38387158331941710465400836),(523,574473397570513109668340908148),(527,1468220762757849094),(528,1468229558850871302),(533,981902929958592644),(537,1035945575865442438),(540,1062975419496824969),(544,8560329651539981877303),(545,1220695),(548,9076653869361651925031),(550,105009669398583),(553,981902380337037398),(554,184724061036560),(556,69827176439887),(558,14905446628855638204445),(559,15053020595190753755202),(561,112709740839044),(563,17613609726801645310645872814238875652),(564,113809252466820),(566,1220616),(567,120406322233476),(568,4280113054993776877613),(569,77078356012267154514305079),(571,76473450452710248913641569),(580,14905541226988472598569),(582,5838807047),(594,468430992672825423),(595,38387453479846891496267846),(596,32947139744644019507281964),(597,633898146676441616215547707565),(599,1842008535035191302),(603,77380661366792619848679446),(610,116004785676310),(612,7637744768020833730696),(614,348491518001453015310716002595284112375895),(625,468429889805295621),(626,4362469423),(632,1148538315932745878),(641,8560226106682240589895),(663,9335115471767049961629),(664,9445881514498905088092),(669,959367338091946117),(680,1139534415615656142),(689,76473007694823683738017956),(698,572008834085085206),(702,572024229798355023),(706,745559),(708,14942340133497879494722),(716,139653010940118),(718,1071984270166769830),(721,9408947495606255362220),(728,76472970819338938235658408),(729,2150185501824687082370019671310342),(733,15436906723),(735,37782953708079925550268453),(740,9408695262688422813719),(750,4095650118955552137298),(757,563007134804615245),(759,4058752127206894723113),(760,9187550532977523703905),(761,30240126844950),(762,131404995559591),(763,105009199374389),(766,1148554810352246968),(768,495452590638030889),(782,69825095983126),(783,1153058409308151977),(785,633900564638779330363789836456),(788,1153058409173934249),(793,563013732343963701),(796,63778855731250),(798,391843405627465735),(799,47832446869511),(800,262474118076930293647676858374),(801,9445881514498905088080),(807,1639370194458083372),(808,1639378441399271468),(815,4612235521360380043309),(817,1080994217999302828),(818,1135039063399170220),(819,1135037413527748780),(823,1648378493358686254),(824,1648386740299874350),(833,8194380714003321626260839476830244),(834,1144046262788145326),(835,1144045712428351662),(836,9408979020804653916343),(845,17614360195764928077464284904494039061),(865,47832447131665),(893,563013732344012859),(902,1144052860663316666),(904,9076667383459068944534),(907,14942254549158953459733),(936,1153061708313116862),(937,69827377684542),(944,1148554809747972277),(947,141304358510688),(949,51682885427219),(950,1966176),(961,1751936540138848260),(962,563013731270230067),(963,1769950938648330244),(964,9445881522748665594029),(965,1148557008569901229),(966,1751958533056086060),(967,9408947495607329104049),(968,1823994134176776196),(969,1842008532686258180),(970,7748447747163028619411),(971,19948751844240868136501252),(972,168797668231338781082949361804184947597318),(973,3252489),(974,3350793),(975,959372835784401053),(976,6308945987),(977,7932969250889076744342),(978,9335097462319832539309),(979,1148557008301686972),(980,3318031),(982,151102985252879368323645740220964112187438),(983,3837377666631099293701),(984,3318037),(985,314468810091766577252987682845),(986,1026884493896384580),(987,3318043),(989,3219749),(990,3252517),(991,299612623073501708827656118280),(994,3252519),(996,76170185763930494244798588),(997,1769972931565568044),(998,14646976032994075500562),(999,1783483730447679532),(1000,163425616602537183589726994436),(1001,1819512527466643500),(1002,1842030525603495980),(1005,14905446628855839596585),(1006,53332622827535),(1008,572017632325853246),(1009,69825498636367),(1010,14499618272979467206722),(1011,53332421566493),(1012,1148557009375428796),(1013,3691397158),(1014,307041168527758110209454997532),(1016,15436800102),(1017,77380661164111953510400169),(1018,122608365002807),(1020,8781695141208258961583),(1021,12818325564),(1022,3318085),(1024,3187015),(1025,3252551),(1026,3318087),(1028,14942340130748496445506),(1029,262470492332655769768214151186),(1030,14610298737421724516418),(1031,14026547294),(1032,574473699359187614263772512390),(1033,110621398517228527652814911),(1035,53331481567249),(1037,3318109),(1039,1148557009375518910),(1040,80273342496875),(1042,108312969494662),(1043,2515281262251981717995589676318748),(1044,1026900988382969956),(1046,116558031536260),(1048,864771401797632064),(1049,269902968788186869195566759980),(1050,1819522426494091308),(1052,1134987379439861884),(1055,1143994578694602878),(1058,131951194325124),(1059,963850593599782998),(1060,1148550411634450625),(1062,1130524467044843668),(1064,1071984270166999255),(1065,1148550411634622679),(1066,33551602663459632861003820),(1067,71335183677961894102401192),(1071,14905541226988472623148),(1076,544992186539229222),(1081,31435797894589808457883654),(1082,3984965149811403989012),(1089,1139540463197888669),(1095,544996034964398118),(1097,15089828501748629823497),(1098,544992186538844167),(1099,1008886589873487968),(1100,7932928714643804070023),(1101,9408924951217289207968),(1102,5132046386947294934277022154915976),(1103,8892371076208741654664),(1104,15053034108739421585474),(1105,9076883578781238157481),(1106,1031445275242807444),(1107,633901773564580930594052513960),(1108,544994935452770340),(1109,1148557009912176828),(1110,77078319244940828349309135),(1113,1080990365681393769),(1121,77380144857966263972266129),(1129,810728206269186100),(1136,2251609936497483573855380341899308),(1142,1491011),(1143,47833118335029),(1150,53332152950839),(1156,77380144857966260683284574),(1163,17614238573116594006839822205619388460),(1169,3837377668281373466665),(1171,1134992872366907445),(1175,19275956037725488262696618095085256710),(1178,68725986926609),(1179,1117012568181407864),(1180,47832917008434),(1182,2751700997),(1184,1116972980930379896),(1186,8560329705973257527462),(1188,70126220757662196286144644),(1194,19647332235249081842475045),(1203,468430992672546863),(1211,287234129485814705071961055273),(1218,2854842515467903101423269651715319010326929437),(1224,47831507435527),(1230,14905541226988472500253),(1232,712724),(1234,123616465476733269268643844),(1236,906210194384828244073138995238),(1243,4362567735),(1244,6936804533563372576901),(1245,69827377741886),(1246,69827377766455),(1247,6383316631413488566420),(1248,140200686117036),(1249,69825297276990),(1250,1144045712428294318),(1251,6510272582),(1252,3837386676579804168214),(1253,68725987065933),(1254,9445872513898667016349),(1255,70126220757660545743331415),(1256,1153061708313116883),(1257,67624126308374),(1258,51682885394454),(1259,34088551882774),(1260,47832917008437),(1262,572025879938170940),(1263,522450545680990237),(1264,7121289988699581685929),(1265,9335061429123894853728),(1266,495453140528439366),(1267,16711581748),(1268,4989928379746658737276879232213012),(1269,16711680064),(1270,12885884992),(1272,9445818439364641202336),(1273,274854729019115366590001463342),(1274,8523620444),(1275,1148557007965921461),(1276,572017632124526614),(1277,8523422683936004055175),(1278,77380144655278989490192553),(1279,1153061709319864508),(1281,8486529217774857560160),(1282,5192923329040936280440190381924448),(1283,1112492474403037332),(1284,106115355779241),(1285,954869236693827710),(1286,77380144655277889508679840),(1287,522447796901806100),(1288,262470492037476332793191841836),(1289,9408979020804116955332),(1290,1148550412171165868),(1291,9408979020801700782261),(1292,959370087072440467),(1293,9445872513898734166197),(1294,17046528094),(1295,53332622893135),(1296,11878801470),(1297,77380144857964065217847501),(1298,1153061709319733421),(1299,1153060607123431581),(1300,1157525168114368566),(1301,9445872497403912134830),(1302,12819243073),(1303,544965795038658580),(1304,105015844151461),(1305,9445872508950931939516),(1306,9445872508949925167261),(1307,69825498636368),(1308,8523224525001905586308),(1309,8781695141206178586793),(1310,7010591510958125162646),(1311,140200551833772),(1312,69219120699700039325655188),(1313,1148557009912398008),(1314,72846340790327503502999688),(1315,544968543952085012),(1316,69825498669118),(1317,1040432680804884615),(1318,1153058409375260853),(1319,9408924951217222000800),(1320,77380587593332631719485609),(1321,8523538487),(1322,7932928714643804045462),(1323,77380144857937673180225672),(1324,8892199939422498898056),(1325,262463237744594295481530769412),(1326,9371909852130196578344),(1327,3556835333),(1328,141303956013180),(1329,1044961022799683748),(1330,9076816018191502762162),(1331,8892375605650314944687),(1332,77380661434357069687218333),(1333,9224480046622218576019),(1334,8523358256),(1335,9445881522749001547998),(1336,1837515932202229766),(1337,4280086028997496553522),(1338,76171182117838041390874820),(1339,139100905971886),(1340,1067421839351775292),(1341,522450545815232548),(1343,4538421519069932724260),(1344,572010484829143110),(1345,1139538264443338957),(1346,34088551882790),(1347,168797668150216574843378570693585435410436),(1348,77078356016810342667968681),(1349,9224480046622017282231),(1350,3837377660034230853670),(1351,9408668240540165546134),(1352,571992890495377446),(1353,9335160511064878760114),(1354,8892344059559383851165),(1355,9445818464106941382829),(1356,68723839320117),(1357,1035953269896061033),(1358,391851654179504150),(1359,140204578291884),(1360,16711860310),(1361,68723839246384),(1362,572010484829044791),(1363,8560320698775009263749),(1364,17047691390),(1365,8117414155484147056661),(1366,712712),(1368,14026547292),(1369,1787965337157812228),(1370,9445602263833815408807),(1371,633901471333153050184327233708),(1372,9445818464106941120593),(1373,2751643665),(1374,9076816018191838306482),(1375,38387896237738956042018860),(1376,1237012),(1377,4612235521359776161861),(1378,846777897297813668),(1380,77077581330138582339649705),(1381,1067421839351775324),(1382,9408965512754617892927),(1383,19949194611137382822494212),(1384,106115557138606),(1385,103915996954781),(1386,69825498677335),(1387,828761849185280148),(1388,77380587633869978248642737),(1389,1121499673590669476),(1390,56629010030633),(1391,69825297104947),(1392,572025878461669447),(1394,14966071388),(1395,963849490866184201),(1396,14832099425),(1397,9224227824150620070042),(1398,1220630),(1399,47833118335014),(1400,9445881522749001547966),(1402,76473745654672370307825840),(1404,35737819324454),(1406,121504558489687),(1407,35738154770449),(1408,67626274054214),(1409,623979815286658158755778363540),(1410,262473513614020486333089488900),(1411,2039904),(1412,9150242661430939549736),(1413,1148524020133961878),(1414,68723839205405),(1416,32988905898013),(1418,9445818464106941358256),(1419,1144046262788087982),(1420,4058752127208035762198),(1421,633901773084789919550507647136),(1422,139650863194285),(1423,609136019684333933426464112808),(1424,1121523316177813670),(1425,14362534021),(1426,869298644079460476),(1427,106115557081245),(1428,1117025213370474616),(1429,8412562077158187901096),(1430,68725987065885),(1431,314470321470415540720478142508),(1432,4464566959640202780692),(1433,9334921796642577686697),(1434,77378373727311667630678161),(1436,16712016084),(1437,9076870067985173766183),(1438,1144052852139483223),(1439,77380587593330981445533873),(1440,9335137974922451017888),(1441,8523251547150365376687),(1442,572025880273715260),(1443,9224480049372071608498),(1444,9408708773487305965734),(1446,138552693170293),(1447,819750800968704151),(1448,9445872513900143747260),(1449,633901773785977887723682726069),(1450,9445881518900173889726),(1451,72846230123373860933148820),(1452,9445818464106740195504),(1453,1067447680156934276),(1454,1153061699789250623),(1455,463926291520200745),(1457,8523224525002509566087),(1458,1823994134915096582),(1459,42540468498609103542793362293713600646),(1460,8449437547608159715461),(1461,9076874545743393079471),(1463,9408961009155191931064),(1464,76473819184913246393303190),(1465,495453140528439334),(1466,8523251547150365401238),(1467,9408668240540769550486),(1468,626470506219255790949660500104),(1469,572025879535558743),(1470,69827377684545),(1471,9150233644881339097129),(1472,981897982156251301),(1473,77380661434328480975610037),(1474,4464575992129231691817),(1475,16644841592),(1477,1085495068914893005),(1478,139101174472878),(1479,9445881518900173586611),(1480,9076870068535266418886),(1481,69827377872958),(1482,9445881516150320717996),(1484,544968543817842708),(1485,463918595073040425),(1486,178128199131145),(1487,9408668240540568223894),(1488,8523358268),(1489,35737685065757),(1491,125358553636981),(1492,157908300264026684373581145366796356141092),(1493,77380661380311127124476073),(1494,7859141737249454235781),(1495,1080990362527146085),(1496,810733703222796349),(1497,138553766912117),(1498,125356406153333),(1499,9408924972107674493094),(1500,218258158952452),(1501,3800484172986658979881),(1502,9445872482560169549984),(1503,9445872508950931841198),(1504,7047444454062500708488),(1505,846777897163571333),(1506,2150190453584401461496005454520324),(1507,463918594066391081),(1508,633901773084911518939671339176),(1509,1787965339640979460),(1510,7121271971551084273725),(1511,7822234725107067043972),(1513,32039854985043497856811012),(1514,6510313563),(1515,810733704968315012),(1516,8389140539),(1517,9445881521099733065823),(1518,454892702778163205),(1519,468430988847120391),(1520,98530332310453589293457414),(1521,4161200147),(1522,69825498669085),(1523,9445881522747390746814),(1524,1148557008704381135),(1525,119688342092277903713206338),(1526,869298094457921700),(1527,77078171589914098054824056),(1528,47833453936695),(1529,9445872497403442348204),(1530,9076883579334148350118),(1531,1144034165945630846),(1532,4362526758),(1533,9445881522749269713084),(1534,77077913344508114605703313),(1535,1148557009912430780),(1536,69822679752751),(1538,14831853662),(1540,1139543212245655728),(1541,8523595835),(1542,132504104681649),(1543,586853704731351957705168593062),(1544,4161200178),(1546,138546250604604),(1547,77380587593332631719485585),(1548,68727262240860),(1549,1459208065340743689),(1550,463901001544704022),(1551,563013731270230075),(1552,136353737015382),(1553,69827176046639),(1554,69825296998447),(1556,70126220933327874010955926),(1557,454896551404675113),(1558,74960485212607560323203220),(1559,959366236432547868),(1560,468400752277233669),(1562,4575283464424686755886),(1563,9445872513898734149697),(1564,77380144655277889709932689),(1565,959376134184804486),(1567,262460819671553603842240454660),(1568,8523702366),(1570,32038895664264827462058000),(1571,35062833733974056664997893),(1572,32039854998555396720312336),(1573,252559717614711136174987067396),(1574,9335174032860353331369),(1575,1966295),(1576,17047412862),(1577,69827377872990),(1578,1026920227353051177),(1579,77380661420849022000152751),(1580,342311506240749574),(1581,869298094457921684),(1582,9445881522748665798861),(1583,4280131070491999150116),(1584,9408979023553701462238),(1585,633901773380077451713015414940),(1586,7859141737249454276765),(1587,5839044627),(1588,4362461201),(1589,9408979020803647135934),(1590,262462330902642123870004674578),(1591,3837386693622905684015),(1592,9334921799941246754983),(1593,16913195132),(1594,10404369013426366930965),(1595,468430990793400358),(1596,9298127387684947132540),(1597,30239858483222),(1598,1468220762757849127),(1599,77380661434357069821485239),(1600,17614360195764928077450771906454241284),(1601,468430992672694351),(1602,563013731270271035),(1603,4280113054993441464356),(1604,141304359002176),(1605,869298644079050780),(1606,1139516820879220884),(1607,69825297129531),(1610,8560118005452541853745),(1611,77380661380308928101482672),(1612,4280131071041889673284),(1613,1153058409979240617),(1614,631423775762676315618001911977),(1615,1139516820879220900),(1616,3837314625581896466439),(1617,77380144655278989490208928),(1618,563017030878896181),(1619,47832446959624),(1620,959375034069352613),(1623,141295700901952),(1624,1035950524204638342),(1625,9445881522748464226476),(1626,9445881516150925017278),(1627,122601385640006),(1628,9445872513900143747292),(1629,1148550411634352305),(1630,1044961020786016365),(1631,77380144830940816776732848),(1633,69827377766429),(1634,9408979023553499766974),(1635,9408965501757622247602),(1636,9408979012556504359090),(1637,68915560935102388437680260),(1638,990912328840544404),(1639,8892375604550803300525),(1640,136901278040116),(1642,1153058409979633848),(1643,6510272592),(1644,1085497268072390820),(1645,9445854497302611009720),(1646,10846928735012546469897),(1648,1121526065091354820),(1649,9187519006128649724039),(1650,9445818464107209556049),(1651,9334921801040758481065),(1652,1148557007496159389),(1653,1121527164602982497),(1654,76473118411307575621886121),(1655,1035925232349929606),(1656,9445818463007429894320),(1657,68725987041367),(1658,47834259308599),(1659,5839020087),(1660,1139527816062607517),(1661,3557007382),(1662,9445881516150320775343),(1663,6510313559),(1664,704579),(1665,41786072432646),(1666,51682885648403),(1667,1108018014988288207),(1668,1148545463832297679),(1669,70126147096801536703266948),(1670,9445881521099398504670),(1671,69825498636355),(1672,9445881516150522241214),(1675,9371972902526926135401),(1676,9335178530960543547549),(1677,8117526774614909689990),(1678,70125593703468927250366550),(1679,1062977070777933988),(1680,5839020054),(1681,4161200181),(1682,44531697459215),(1683,35738288988177),(1684,1076417492459208774),(1685,4686035998007800373303),(1686,8523276341),(1687,4362526768),(1688,9335137996365948010660),(1689,55617340012335922936791142),(1690,562982942461566996),(1692,77380144857966262831538351),(1693,292763115253374996),(1694,1153061706366836926),(1695,1071984270166909094),(1696,4612208471721847963684),(1697,62871706577752443885592712),(1698,9445854497302006735029),(1699,1040432131384615062),(1700,77380144848956864620781744),(1701,544968543952085021),(1702,14966071376),(1703,8744279165126729605156),(1704,69823915520293541906776200),(1705,7932955736241568268438),(1706,1148557009375502556),(1707,1648386740299874343),(1708,6510272579),(1709,9335174032860353724600),(1710,16949421679317904687820941075331227652),(1711,9372031488361724780718),(1712,9076653869361651949734),(1713,828762948898160788),(1714,32040297648347323226710022),(1715,98967322140813),(1716,846777347407683732),(1717,67),(1718,1031424932129874068),(1719,8523224517305122979973),(1720,423386197419933718),(1721,119860996194508),(1722,47832447107091),(1723,51682885427238),(1724,563013729055580196),(1725,8523251547150365376678),(1726,9408911461862038323398),(1727,139652338819167),(1728,9224412492627606724791),(1729,9408924972660920205478),(1730,2576128490155799620174094440783916),(1731,887308094182588581),(1732,727940178971584252433408524294),(1733,1040457421293019305),(1734,64325591425046),(1735,9335137998564367016093),(1736,423386197889835030),(1737,51682885484599),(1738,9445872513898734149806),(1739,9445872506202622533789),(1740,563000534513369133),(1741,252569087675446006927650267140),(1742,572010484829044787),(1743,990909030104408212),(1744,9297861653862831333392),(1745,69824827367446),(1746,139652338819164),(1748,8523538497),(1749,74356059178275094828277929),(1750,77380144799411770892746909),(1751,527425932572892044605072023612),(1752,69826371084375),(1754,8523726935),(1755,572017629976780822),(1756,3763487110841554223108),(1757,2576128491667288936085707345477676),(1758,1022438075987951764),(1759,6510329933),(1760,70124486763723117422510215),(1761,1139547611097129129),(1763,252559716987521837668862312452),(1764,262463237744553761983627837444),(1765,51681207427091),(1766,1652857348336697348),(1767,8412679160296561352741),(1768,631422266376491898638158921885),(1769,77380144848951916751347888),(1770,138546250604636),(1771,8892402627796626940069),(1772,1008926177124515936),(1773,9445872508952140120269),(1774,262474421489161483201370275844),(1775,35738289037353),(1776,77378373754336014173970577),(1777,4058752127205888016406),(1778,454892702778335252),(1779,9335169515514951745656),(1780,116558701961237),(1781,262472305979671133941301526556),(1782,8707908163811694452869),(1783,846777347407683748),(1784,119687567288493311217205314),(1785,9408965508355497320620),(1786,132506520756388),(1787,8117526774614708363397),(1789,8523538514),(1790,262474118076966323544475885574),(1791,609121813809495950301142949908),(1792,76169447894168094276288566),(1793,74357498236005667501957255),(1794,4464575966839121977352),(1796,9371909829592087273534),(1797,9445881521099197178046),(1798,572025878663061566),(1799,74356059178275094828253334),(1801,1148550411634393254),(1802,463904850170945558),(1803,3557105669),(1804,1463728156904374316),(1805,68725987065947),(1806,1148550411634647206),(1807,32040297760945562395926534),(1809,463904850171043881),(1810,53332622827591),(1811,463922444504588329),(1812,572025880273846364),(1813,4685972946511357853718),(1814,342311508388257798),(1815,1148550411634647238),(1816,9482765997092109025367),(1817,609136019573626447386241253544),(1818,9408695262138332397718),(1820,9408663734191759081622),(1821,1139543212245418148),(1822,1783483730917580844),(1824,563013732344234035),(1825,77078319244922132490059878),(1826,141304359002208),(1828,633901773564598942792666325181),(1829,1157564208629153856),(1830,238715522013962260),(1831,9445881521098123124919),(1832,77380587593330983257538729),(1833,1112518865903722692),(1834,1085497268072390852),(1835,8892344059559316725920),(1836,14905446628856175190060),(1837,1135026966690889852),(1838,9445818456956357386351),(1839,7121294493398921978023),(1840,1085493419445690537),(1841,1085493417432424617),(1842,9408979020801700700329),(1843,9445602261084029583517),(1844,77380661434325182239285396),(1845,563009333223759925),(1846,554006529867948068),(1847,14905446628856040955950),(1848,4612208486565724725284),(1849,4280113056093489889316),(1850,9445818463006959730857),(1851,68723839320123),(1852,1476534279),(1853,2150158270771006118245676999884844),(1854,132503634845865),(1855,8892168405978568753288),(1856,5838905373),(1857,14315123785353289572356),(1858,1031427681043259561),(1859,633902378359595182179548192902),(1861,77380661380311125580972207),(1862,67706081564503874487107636),(1863,9445818464106471358633),(1864,77380587377136758250930350),(1865,454899300049502253),(1866,9408979014206711627872),(1867,9408979020804250853545),(1868,106115691372716),(1869,132506654990502),(1870,10847144917140509089798),(1871,8744279165676485885988),(1872,8523251547150365376681),(1873,8892199939422498898055),(1874,1031430429688012936),(1875,626455393059973521956687487112),(1876,4280135550448905371693),(1877,572024227247915055),(1878,4706083587042524787242653369860265),(1879,77380661434362018496241847),(1880,1144037465016746079),(1881,47832447229981),(1882,76775866172376166591283348),(1883,9076667382909313130665),(1884,58337460022479933414908054),(1885,74357830281905344559308966),(1887,5838921748),(1888,5192923329040641060474117315535017),(1889,9335137994716478873769),(1890,9445872502353861918877),(1891,2150175607069896720337864199553028),(1892,9261310487120478986302),(1893,6936804533563708219540),(1894,572013783364001814),(1895,77078171670992086292332664),(1896,572013783364026447),(1897,9445746381770603176093),(1898,74960153085638142573183096),(1899,418872699906048006),(1900,9445881521099398504543),(1901,9445872508950931685533),(1902,1122391),(1903,109407715909714),(1904,8560329651540653170743),(1905,129757741392005),(1906,1112516666678870180),(1907,135805055344773),(1908,262463238002884740209226858500),(1909,9445818463007429730480),(1910,1044949475913162761),(1911,8523413676736950698153),(1912,17614360195764928077432756408097587204),(1913,35738289037329),(1915,270245116042616837),(1916,5192923329041046888836042277183657),(1917,569520122381771855816628281385),(1918,117108458127388),(1921,35062833733974060490465321),(1922,35062833733975160203419689),(1924,1148557007965921437),(1925,9445881522749001294014),(1926,103907405889556),(1927,19275956037725488262696616445012508678),(1928,9408979020801432281245),(1930,9408979020804653899959),(1931,851279296895164548),(1932,8892407130847169839230),(1933,1044961022799421573),(1934,9445872508951535820988),(1935,8412724196295184293984),(1936,8523251548799699968166),(1937,70124818818631641123307656),(1938,9150454360302924267574),(1939,9335092938926110187689),(1940,64325121523734),(1942,9445818460806728515759),(1944,42540468476325277691029982146253480109),(1945,9445818463007429484711),(1946,563017031751532604),(1947,1139540462795194525),(1948,2576168108166656024956687278940204),(1949,626473529050466816413817823404),(1951,463901001746030614),(1952,53332622827537),(1953,2150098845719558045365482201071620),(1955,569521335107890976603534786613),(1956,9408884439714383716527),(1957,3800484171886811750438),(1958,8560226112736332939399),(1959,1139540463332327612),(1960,5192923329040936118294659334578326),(1961,8560226107788530868359),(1962,1044949476048404502),(1963,9334881263145949929620),(1964,8486511172590022500448),(1966,9408979020804250853557),(1967,9371981909726180876393),(1968,1008911878170869847),(1969,1022421581367271574),(1970,9371981942711529709673),(1971,8486529193585601749044),(1972,17047494782),(1973,626470506145387755356470165532),(1974,8412417925680926089244),(1975,124809201172684),(1976,1080990369707925609),(1977,5192925804921273132636621099106478),(1978,77077581330114942369890473),(1979,77077581330115492394139817),(1980,17046683768),(1981,77380661420846272550281435),(1982,16711942240),(1983,12027736556553242206214),(1984,454896551270359060),(1985,32039854998554296873140240),(1986,1116971880478482441),(1988,16107872376),(1989,522446696249196563),(1990,5838635027),(1991,314468810091766583850124615709),(1993,67294317474597534345284946113369571394),(1994,950363987329343654),(1995,76473745654668521815572648),(1996,2040048),(1997,77380661434357068881911977),(1998,9445818464106941120657),(1999,136353737015392),(2000,16643981408),(2001,122105418783588687511167017),(2003,9445872508950931742894),(2004,572010485298946127),(2005,4095636590559383044100),(2006,69823350825001),(2007,139652271947872),(2008,1157564208629399648),(2010,117110874046528),(2011,12080382004),(2012,4464598510126361813012),(2013,8744301682022133604372),(2014,3763563672035219521540),(2015,117110202957878),(2016,127008962683044),(2017,4706073680802127392052589865738396),(2018,74355690216362675144237116),(2019,105015844151468),(2020,16711598134),(2021,122601385541654),(2022,16107872352),(2024,14831853655),(2025,103916332499109),(2026,15100969012),(2027,14905446628856040898589),(2028,19275956124383104659688602609213554692),(2029,35062686146509018503389189),(2030,15100985398),(2031,522450546083667988),(2032,571983915489803958286568579094),(2033,35737685041172),(2034,16711483432),(2036,423386197420032007),(2038,1022438075987976340),(2040,5192928284428313553112349809582167),(2041,70126220757662195010773079),(2043,2150158271677774314969486728437766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16a46df84df150d 0x287428585070b56 0x46431f801f1afe 0x13fc38780fb022a) (w 0x11ce23982dd11da 0x3ab23e0c8050f8d 0xa543188bbf14a2 0x113a23bc4770ee2)) (q (w 0x29da40ac62b0816 0xabc1828379193a 0x3a46d148238dd2 0x21b61828cf890c3) (w 0x233c3ae8f9b11c5 0x11cc014828d119a 0x271c20d8826851b 0x36fc446ce810b0a))) (q (q (w 0x224650e85ab0b52 0xa3638787a1051a 0x16a425e853d08ed 0x11cc46680290b56) (w 0xa3614688cf11c6 0x23e401484771225 0x14f42d584bd08e6 0x264c14681490b52)) (q (w 0x2232146c149051a 0x11de239870f11f6 0xdfa18dc0130635 0x1fa419d83c90712) (w 0xf042d084ff0eb2 0x266c446437f8dd2 0x36fc3d0847706fe 0xa342d585a90a7a)))) (q (q (q (w 0x138456744778e1e 0x142c00f80470f32 0x1e8408c81150a0e 0x23341bf88e28f33) (w 0x16a429e847308ee 0x5cc7ed4477851a 0x1e84448488d94be 0x30944ce48918e1e)) (q (w 0x1e843f387b31012 0x11523d9c7e31b7e 0x31b440c847104e6 0x115636a86bb0f9a) (w 0x11dc4488da911d1 0xdfc4c94477851a 0x23e414685a90a7a 0xdfe0a4847708e6))) (q (q (w 0x29246d883990cdd 0x3e4c7c78841104e 0x23741bf89990fc6 0x16a46df8477131e) (w 0x1c3c14687a10b56 0x23fa146c57b0292 0x33221bfc8eb1cca 0x3a1439884f70b76)) (q (w 0xc14157882305aa 0xdfe3808c8906fe 0x73c38780f50f31 0x11de014828d0576) (w 0x266c337c8230fd1 0x16a429e847711f6 0x206614684730052 0xc3c5df8ab5052d))))) (q (q (q (q (w 0x289c0ab8c0506de 0x23fc514836f141a 0xa42d0870f11d6 0x49214bc28d08e6) (w 0x22461b78ce70ee2 0x377403180cd0225 0x1384318850b0402 0x39f40d888b18a0e)) (q (w 0x3d4182836714ee 0x1c1434b8732918b 0x22c413f8e7d1456 0x35a406d8831036e) (w 0x21c45f280f5118a 0x14ec1828891123e 0x36fc014828d10da 0x1cca418c5a90a7a))) (q (q (w 0x1b542db804d1d3e 0x36c0b28987108a 0x2ccc6738c9f1d0a 0x20c448c836f191a) (w 0x14ec18285a90a7a 0x206414682970052 0x23ec448899a809b 0x11cc014804d122a)) (q (w 0x115447b404d851a 0x290428283990bc2 0x137c2958a491b62 0x21bc41380e106f6) (w 0x24143f18c8f0f66 0x14f46df85ab08e6 0x28743cc80ef0b52 0xa3415d8819009a)))) (q (q (q (w 0xa5e3878029039e 0xf241c48a3d14ed 0x20a222ac3050676 0x22a410081b71d0a) (w 0x1dfc32286930d2e 0x46c398873300c6 0x36c0b2817b16e2 0x11546b48ac5018e)) (q (w 0x168437883050a76 0x14f407482970782 0x13450e85a90f32 0xa40e7870f1032) (w 0x298a026c28d0576 0x15ec02642978c56 0x5ec5608b9e809b 0x208c6b48ac5018e))) (q (q (w 0x13222ac305055e 0xac2e0404d9ab2 0x11cc47d84768a57 0x3d7448c44778af6) (w 0xdfe411837f1512 0x170648988911325 0x6e47938fe1123d 0x13fc1bf80f50b82)) (q (w 0xa4182804d08e6 0x3a43cc437f851a 0x73c4c9899b1a8e 0x1ecc4cc44738576) (w 0x1e640748d4710fe 0x1c3c239866f143a 0x16a429e82bb039e 0x11dc436804d06fe)))))) (q (q (q (q (q (w 0x35fa026c029051a 0x13fc23b804d08aa 0x2962026c28d0052 0x1d747f8428d9e66) (w 0x1a943348db086ff 0x36fc7c784bd027a 0x3ea450e85ab0b52 0x357408c44558af2)) (q (w 0x19e42568a6e88e7 0x2d442b186bf1d82 0x1c040c18ec31aaa 0x1fd468644ad8eb2) (w 0x177c2854563903e 0x181c48845c19ae2 0x1e8422a45e19226 0xdfc7b38f650af2))) (q (q (w 0x178444882950ee2 0x13430280290e1e 0x31c478e437f88ee 0xc243b88e9905f2) (w 0x17867e88d5488ab 0x177626f85dd1b61 0x16a46df8f8f0279 0x1774337c5791f52)) (q (w 0x233c2f0891f0af2 0x115448389151226 0x33b42e886bf0d9a 0xdfc329840b1cc6) (w 0x13430280290e1e 0x3fcc48f437f88ee 0x13430281491122 0xa423b837f1d2e)))) (q (q (q (w 0x139c00983fc86ff 0xba40f28cc9040e 0x1ba43808a6b036e 0x37fa0f2c75918ba) (w 0x3db47b542e9819e 0x11dc0ac87371e22 0x5663ac8701009a 0x4540f280e913d1)) (q (w 0x564067834b05d2 0x11dc30280290dd2 0x1345da8f670b76 0xe643d6415986fe) (w 0x19bc5248db10bba 0x343c56a85ab1b7e 0x3d942bc87e31882 0x1343878f6702b2))) (q (q (w 0x13dc398415986fe 0x1d644118cc91cd2 0x3d920f2c2af0e02 0x16ec0ac81e51b52) (w 0xdfc23b804d0052 0x6400b83fe82b3 0x27fc62e855318fe 0x79632987591aaa)) (q (w 0xba647480cf1a75 0x1afc7b181e30601 0x36a417444558d9a 0x31c14d42e982ca) (w 0x34646de81b10676 0x23a444585670a5e 0x31c786429b8d8a 0x13de3628dbd0e66))))) (q (q (q (q (w 0x7941748da90535 0x3b8c7318e3b0ba2 0x11dc02686050816 0xa40ac865306fe) (w 0x39f40d881fa83cb 0x60c742836714ee 0xa40ac81e5060a 0x56623b804d0c0a)) (q (w 0x1a4456c41e58292 0x80444e8ea71e76 0x17c0298b1d0b3a 0x351c74b86ed1292) (w 0x6e418282af1af6 0x36c4518f568537 0x14ec18286ed0536 0x13430281e50537))) (q (q (w 0x11dc0ac837f0782 0x3a467d41598052 0x33a43c58a8f110a 0x3dc42058ced11c6) (w 0x22120f2c3090c0a 0x2c8c70742e999f6 0x3b8c14b86610d9a 0xc247b88ee7030a)) (q (w 0x229405b80e486ff 0x383c19c87270d82 0x8840f082b507ce 0xbdc04c8297171a) (w 0x4540748f63147a 0x102c6768129019e 0x2de3308e990612 0xce4360812f1149)))) (q (q (q (w 0x78415a83e51c1e 0xbdc04c82970442 0x3a641848f63147a 0x141a04cc3750ace) (w 0x4be45284dd1afe 0x3a457680e909fe 0x2dc44285670132 0x238c1bf81e50cc2)) (q (w 0x18147b8840b19da 0xa4026847702b2 0x159c174409989fe 0x5fc70784f701d2) (w 0x176435f86cd02ca 0x102c67688e30ba2 0x26418486051ee2 0xa40ac804d08ee))) (q (q (w 0x1e0c499878c8133 0xa9407c81770f72 0x3f8c15f82470546 0xf341e482c3022a) (w 0x2de36b834b019e 0x22142b380df1b79 0x740c28297016e 0x33b44718baf039e)) (q (w 0x181423b8f710816 0x1340ac80991232 0x3bdc08d41e58052 0xd2c06780b705d3) (w 0x1b3c1ad82c4816f 0x15ec283435b853e 0x38d426e80e906ff 0x1c043748a3f0da2))))))) (q (q (q (q (q (q (w 0x1b1c61b83008a5f 0x110c452453b8d82 0x4ba29dc35b0a76 0x14ec0748115018e) (w 0x78c1ad852f0efe 0x1684378829702ca 0x2dc44285670dae 0x33b447180991232)) (q (w 0x13fc30284770816 0x198401481cf175e 0x4be0ac804d1ee2 0x6dc1808a2d03f9) (w 0x46c1ff80e900c6 0x36f406380d9022a 0x177635f86cd0b96 0x1dfc76281b10a75))) (q (q (w 0x19842d086f1151e 0x177414b8165025e 0x2ebc05b88850ace 0x26448c81e5039e) (w 0x102c67688e30dae 0x1347b8860508ee 0x35fa097c02902b2 0xff428381b70a5e)) (q (w 0x31c45284dd09d2 0xd6c09780e9022a 0x19842ee829702ca 0x22142b381e50dae) (w 0x238c04c8919016e 0x11dc7b8840b19da 0x73c5d784ff0c0a 0x4be02681590052)))) (q (q (q (w 0x17640f2c16509ed 0x22142b3812f0ba2 0x238c04c8919016e 0x3dc45d7840b19da) (w 0x1343028029039e 0x3c8204cc15908ee 0x2462097cf23075a 0x11dc01481491e4e)) (q (w 0x29da1adc1590132 0xc146f781fb04aa 0x3ddc6d489ae84ab 0xabc6bd825502f6) (w 0x18141ad8149060a 0x2640dc8159009a 0x3ec2014c02908ee 0x146c01480111c62))) (q (q (w 0x2660148978809b 0x2d947eb404d809a 0x13628d804c82b3 0x399447a8a5312fd) (w 0x3be447a42559122 0x131c353872b1d7e 0x95446c80cf0c62 0x1c42b389e310f6)) (q (w 0x134378890f052a 0x26428d80291c96 0xf2212ac51b00e3 0x7d44c2435b8696) (w 0x13342b389e310f6 0x25c41e08fb112fe 0x32c7c641f58052 0x131c267801288ef))))) (q (q (q (q (w 0x146c6d481f4899b 0x280a12ac255009a 0x95601482550a36 0x14be07c841d0a15) (w 0x26229dc4e11a09 0x281212ac2550a36 0x392c14a81e71a92 0x25e448786270ca6)) (q (w 0x159c74a45dd8052 0x17742de80b710f6 0x25fa330c029039e 0xa4330866f9b52) (w 0x12b44bc46618bba 0x19bc014866111b2 0x12b628d80290bba 0x2fc458c87390a15))) (q (q (w 0x12b412a45dd81f6 0x146c4b9404d809a 0x12b61d68aea84ab 0xa40088e4512fd) (w 0x198619f83c88023 0x460388da90021 0x4403881f512f1 0x460388da90052)) (q (w 0x25fc7d887010ac5 0x7d41ca844083eb 0x1c41e0829b11ea 0x181478f89790292) (w 0x4602680290022 0x6e418286ed1ac1 0x4628d80108053 0x102c2e886530131)))) (q (q (q (w 0x4402685b90c26 0x1dc448d40118a36 0xe7c39f404d8ed2 0x12ac11040718dfe) (w 0x1c1c3848a670bf2 0x19cc65d8e0b0d8a 0x259204cc3b30eca 0x1d242ce41f586ba)) (q (w 0x38c5b4429b9852 0x8ec344866286bb 0x2b6c5ff88ab0b9a 0x2452220ca4d1706) (w 0x2e42255c8df194a 0x50c08a45638cea 0x133c3438dd68287 0x119a2e6c21708c2))) (q (q (w 0x191465244678336 0x19be28d895a8cc7 0x1840e2468992fa 0x45237fc5fb0bf2) (w 0x44486472781e6 0x3c43c9472b9216 0x1ce652f845f01d6 0x252a3aeccb912ad)) (q (w 0xc2451e477f8a2e 0x1e6628d894a8f17 0x8823d0c0610601 0x1cd2024ce990092) (w 0x21da3d6c65b06e6 0x4446a87b39d02 0x20662c68e4e8feb 0x33c322888310ed)))))) (q (q (q (q (q (w 0x25440b683371152 0x1dcc50d814911aa 0x1fd2411c0110c1a 0xc0c58d48278576) (w 0x444724829977a 0x2562418c8d519a2 0x1584413486d8a42 0x22dc4a7886d1046)) (q (w 0x168441488310a36 0x3922411c773177a 0x255c3b98b510ca6 0x208c3ae88230aa2) (w 0x30223aec51b0ee6 0x1c1428d8957181a 0x220c413475d8eba 0x21b40b688a90c8a))) (q (q (w 0x2ef445b894f12a2 0x1d7441488310292 0x1d7628d85a10ee6 0x22445998b531c1d) (w 0x16c4157836f0606 0x32340738303016a 0x146c3ae81530ee6 0x16c467d88308b63)) (q (w 0x3d40a988770b42 0x21b22d8c51b0eba 0x146c3ae81530fea 0x2d47a889569047) (w 0x3234073830306de 0x54c28d85b11046 0x146c3bf87730eba 0x25ac306896081cf)))) (q (q (q (w 0x1ab472045b19172 0x1c8435487248ebb 0x102c31585d88d53 0x19fc2178d7c8e43) (w 0x1dfe1ac8d4a8cff 0x208e08c801f0229 0xf7e0d4841d07bd 0x364c2bb893508bd)) (q (w 0xd441a0826d0faa 0x9b667983c90796 0x209e1388c850f9d 0x20a620586250a05) (w 0x20c626c82910151 0x3872441c155014d 0x59a44ece2f00c2 0x36fc7c1416786ae))) (q (q (w 0x15ec2c289c719ae 0x22ae29f845e9147 0x46402280470bd9 0x31ec1e54895912a) (w 0xa9c0228dc89163 0xb8c17388230232 0x3afa462cbe31162 0x1ddc4f84907818e)) (q (w 0x24c630885d49257 0x25724a4c34d1741 0x2f6c28549858bfa 0x2d4087499d9632) (w 0x1acc33185d893b7 0xd3415f82c302ca 0x27be008894c93d3 0x2912500c6d31a81))))) (q (q (q (q (w 0x2b447654a058c5e 0x315445c4a0d861e 0x235c00888d4943b 0x317c11481d89453) (w 0xd4c1e44a2b82d2 0x291629e86a89483 0x2946380875916a1 0x179e2f48c7d0bcd)) (q (w 0x1e4426f85830209 0x34406780cb0a9a 0x14f479a41059036 0x17e412e86848a9b) (w 0x30bc27e45838bfe 0x331a40dc53d0a92 0x1acc79a4a7d855e 0x46410f811a950f))) (q (q (w 0x2c2c02e8b48843f 0x1e1a544c2af0606 0x92c1e24aaf8196 0x2b3a1e2c5b712ce) (w 0xb74476810113b2 0x75c1128c3e8203 0xf341e483271752 0x16dc000800b078a)) (q (w 0x19c45b9400b8daa 0x210c3dc817503a6 0x1fb43ea878d0dee 0x31ba0bac3230002) (w 0x170a193c5b712ce 0xc9c3f681750e26 0x14b4005832308e2 0x32c05886bb0c72)))) (q (q (q (w 0x1b542db8119022a 0x5d63c283ce8017 0xc8e2db86090949 0x375a296c42f0ac5) (w 0x158e5c08f19098e 0x1b8c185877719b5 0x1e160658dc68e27 0x1fb670782b50441)) (q (w 0x3d9436a8e731331 0x8a41e64967931a 0x6dc41f422f845e 0x3adc17c8ab59432) (w 0x18c52c4ac7855e 0xbd44d78ad98232 0x5ec0c08e99158e 0x332a563c30301d2))) (q (q (w 0xabc59189a1018e 0x31444b78ac70606 0x36944bf4ac792ba 0x2b6e452851b0a7a) (w 0x1b0456d4ae389d2 0x2b8c41f805d05f2 0x63474c89a1018e 0xc0c1578ac70312)) (q (w 0x2b1e4ae8c5112de 0x14f456dccff12fd 0x13a44528ae38a36 0x3a8405f883e95e7) (w 0xc246c58e9900be 0x2f409c40bf82fe 0x15c0514139816a 0x53c09c883f00a6)))))))) (q (q (q (q (q (q (q (w 0x2aec118823910ce 0x222c05f88cb031e 0x28e47480e91d02 0x2bde0678359057d) (w 0x1b042ad803509f9 0x78414a83d70ef6 0x3a6473383e50526 0x37744e340358612)) (q (w 0x25fc43389350527 0x266401a8153029e 0x269c0cb818f0146 0x26d457b888b0de2) (w 0x23a42c281650022 0x16ac24b880c806b 0x35fc49a89c71566 0x4644bf886700ca))) (q (q (w 0x251c4d38153029e 0x49a051c96f0b0a 0x26fc09c81410a6e 0xd410c82390146) (w 0x26d457b888b01d2 0x31c0b2896f0022 0x23a456080d10196 0x107476b40359646)) (q (w 0x3a844cc89671ce2 0xa7c15f81850612 0x1b4c0b282c1054a 0x39c4450871c8147) (w 0x232c6508793024f 0x2754284849f0146 0xb0435986b9054a 0x26d43698165128e)))) (q (q (q (w 0x23a4074896f0022 0xd411b8e990676 0x744ae8f79158e 0x26944cc40a398a2) (w 0x49c4d78a67054a 0x36f45938509093e 0x222c35986b913aa 0x39c457b82c10a7a)) (q (w 0xec01b80a30c0a 0x1b4c0b28947003a 0x3a44b78011136a 0x2b1c01a833b11d2) (w 0x28e4ae8f7918a2 0x14244d2849f024d 0x1ae415289d501a2 0x1b4c16082bf0d66))) (q (q (w 0x63c05f8999024f 0xcec11b80a3032e 0x3a456388e9006a 0x444da8165128e) (w 0x3de44ae8c5112de 0x16ac692814c806b 0x35fc1c4886701ea 0xa544b783e7166a)) (q (w 0x28e1848a9512fe 0x6e44118ddd1331 0x16144e3853b1b7e 0xf646bf82f701ea) (w 0x2fe184896f134e 0x53424b809d1891 0x271c08c85ab1b7e 0xe2407a85850af6))))) (q (q (q (q (w 0x25fc05180bf07ca 0x251c4d38295152a 0x222c4d7830912de 0x444da88e915ee) (w 0x2c9a051c16512de 0xc2405182371d72 0x26d44748af71116 0x28e0b2896f0022)) (q (w 0x26640ed8111024d 0xc0402486050332 0x13f432286c10ba2 0x1acc0638dbd0e3a) (w 0x6446c3853d053e 0x39c416082bf1d32 0x251c19d823706c2 0x23a457b888b0da6))) (q (q (w 0x232c0b28011136a 0x219c07a8aba8093 0x156c56d40bf829e 0xdc0c8c1410a7a) (w 0x6421ebcd67031e 0x26d457b888b017e 0x232a0c8c1650022 0x135c05443d9842a)) (q (w 0x45c6bf806312fe 0xf6443380f513aa 0x8c40c880c7058a 0x359c02480bf07ae) (w 0x2bdc44580a31196 0x26d4369816511d2 0x13f2024c96f0022 0x1b0465480a395c6)))) (q (q (q (w 0x4540638eb515ae 0x25bc18182af01ea 0x2b4455a40bf8092 0x60474c8a3d05ee) (w 0x12418180bf02f6 0x31447bc895d006a 0x6cc5768eca806b 0x3a8c4d74049861e)) (q (w 0x31444b780fb0092 0x286441f8035120a 0x1260c0895d061e 0x22a405fc47f18b1) (w 0x18fc44f899912ce 0x45408c80c900c6 0x25bc4c680fb02ca 0xc3c4d78f7918a2))) (q (q (w 0x124568836d1116 0x12601a89050306 0x64633b843f0b39 0xb941ebc24d08e5) (w 0x251c51780cb13b2 0x32040e782a101f6 0x32c0688357068a 0xb945178a7b049a)) (q (w 0x1b4c4a389a713b2 0xa8407d8011136a 0x257402488e902ca 0xd44828c5112de) (w 0xd1423340499ef2 0x59c06580d107b3 0x1b4c1728a2f14f6 0x269c47484d78542)))))) (q (q (q (q (q (w 0x444da8165128e 0x113a3bdc8cb01f6 0x2bca450c42d00e6 0x1364450883f120e) (w 0x6342058abb10ce 0x18147af8d17135e 0x241e3bd88cb01f6 0x259e4b780db15e5)) (q (w 0x31ec0358dcd0ce1 0x35d40ec81db1bc6 0x3ec5cd81a10836 0x228626c88a0934b) (w 0x22844dfcabb10cd 0xfc4d28999156b 0x18942058967107e 0x3ec0b28947031a))) (q (q (w 0x186455a496792de 0x142424f8e1e956b 0x191c2928ac78a0e 0x17142e385630d6a) (w 0x64c55a8401080a 0x5944d3800f007e 0x18642ed898d1196 0x14940848ac6807f)) (q (w 0x158c35b86b50c8e 0x32a420285c50b8e 0x18642ed81650802 0x13a406d80a28803) (w 0x142a051c187107e 0x113c20c851b1d62 0x2aec4b7886709b2 0x10040518193005e)))) (q (q (q (w 0x1b4c4d38619007e 0x263407d8011136a 0x25bc3bd890712ce 0x68c4d2403f9196) (w 0x259c4c6803f1332 0x1dec4658165128e 0x1244d7896f120e 0x31444ae8035120a)) (q (w 0x23f448f40359ef2 0x3ebc628896f006a 0xcec522403f92ba 0xa845004049914a) (w 0x31941a9888a8147 0x61e133827f079a 0x12f40d1cd7f0b55 0x25fc3be81870d4e))) (q (q (w 0x26d437886310a36 0xc1448f896f0022 0x100614f818791d2 0x1f6407c8e7904f1) (w 0x91c3e987cb0f22 0x344202c3cd0792 0xd3415282a3057e 0x251c4d388cb0802)) (q (w 0x25bc00889b502ca 0x21ca200c9af123e 0x3862292c60d069a 0x138c201824d064a) (w 0x1e0a1e3c1d9078e 0x100c3fb878d0556 0x463683c88557 0xfc4a389a70556))))) (q (q (q (q (w 0x594628896f1942 0x9a435c8035123e 0x1adc2e289a7078e 0x1ae43068ca10a4a) (w 0x26d401a891f0da6 0x31444b7895d0022 0x306a000c1651ef2 0x87e3ed821f0ffa)) (q (w 0x3bc29d880103b9 0xaac3e887f7033a 0x87c0ec84e30806 0x1494000834106a6) (w 0x100430685c51942 0x251c4d386490c8e 0x444da86d302ca 0x247c628896f12ba))) (q (q (w 0xfc4828f79006a 0x632286b90d6e 0x1e44058c0b11341 0xf2c192824d0fa6) (w 0x32840ef81d900d6 0x1ae40b28947134e 0x26bc2058e5483bb 0xf2210fc1cf1ebe)) (q (w 0x20bc3c68341064a 0x444da89a70c9e 0x247c628896f12ba 0xc960008f79006a) (w 0x3bc29d85030a11 0x1f3420584d90c4a 0x321479a87cf069a 0x219c4d783250902)))) (q (q (q (w 0x269c0ee827504d2 0x25bc00889b50da6 0xfc01a891f18a2 0x263410f86b90d66) (w 0x25747bc86450002 0xc9601a891f045e 0x1e4407c858913a9 0xf341e482470fa6)) (q (w 0x39c40688481045e 0xd3415282a3057e 0xc94465818311d2 0x251c4d38001131a) (w 0x444da86d302ca 0x247c628896f12ba 0x1f32000cf79006a 0x2c613487cf0162))) (q (q (w 0x341c32a8ccd17ed 0x16e410f840b064b 0x3d7c68b89af0dda 0x35a446580b103ba) (w 0xd4c474888b01c2 0x14f419d83510682 0x43ae871d194a 0x26d436989a70d66)) (q (w 0x31444b7895d0022 0x24147bc8035123e 0x173c1924001807e 0x26bc10f86ed0b72) (w 0x271a058c8cb1ebe 0x137435d8d650bc6 0xf2c28d88a512fe 0x2c40ef81d900ce))))))) (q (q (q (q (q (q (w 0x232c1a886d3134e 0xd4c44580e11ad2 0x280447489050676 0x2c600889b502ca) (w 0xf2c3fb824d0f19 0x321c0ec85c70806 0x2c44c68d1709c6 0x1b4c4d3871b0a7a)) (q (w 0x35a4465834106a2 0xcec1a9888b01c2 0x2804474803f120a 0x444da81650002) (w 0x31444b78035123e 0x3eba058c95d1ef2 0x26d4058871519fe 0x3de4628896f0022))) (q (q (w 0xd448f83cd12ba 0x232c10f8d168163 0x25fc38c8cfe83bb 0x444da851b079a) (w 0x247c4ae80b112de 0x2c67bc8c51006a 0x2c32385851c3d 0x1424414849f131a)) (q (w 0x454567853b09c2 0x2ab4033806b01ea 0x77443389af09b2 0x251c4d381cf04ea) (w 0x2c40b280011402 0x257400889b50c8a 0x247c7bc8c5112de 0x26ba0eec129006a)))) (q (q (q (w 0xabc0ee88cb030e 0x5940008a0111d2 0x247c4ae8011136a 0x3de4628896f006a) (w 0x61e322803f120a 0x232c13a88a31f5d 0x247c4ae8947134e 0x2c4628896f006a)) (q (w 0x2664031889e83bb 0x319445489af155a 0x7740c18305131a 0x280447482af030e) (w 0x444da81650002 0x25bc01a891f12ba 0xfc4828f7918a2 0x3d940468404830f))) (q (q (w 0x73c0c18029131a 0xf241c48947134e 0x2d943ed4029936a 0x32401488cb00ce) (w 0x2ab45ec89a11046 0xd4c4a389a701ea 0x2c40c3888b136a 0x24140008a0111d2)) (q (w 0x59401a891f007e 0x31444b78011136a 0x24c2000cf7912ba 0xa540fd40298b72) (w 0x89415f4035861e 0x2e41fd403f844e 0x1d8c64b408d806e 0x2e632e8eea8163))))) (q (q (q (q (w 0x61e230846b0ad9 0x77621584230025 0x235204bc263012d 0x984110421f8ab6) (w 0xf1e00780e4864b 0xc92200c14f1871 0xca435386a5047a 0x1b7c5aa85f0864b)) (q (w 0x10ae59383ea8847 0x2ada153c2a708cd 0x138e59383710cee 0x2cfa292c4cf197d) (w 0x14b22adc283171a 0x195472a452d8dd6 0x25e25c80968ac7 0x168a25cc185052d))) (q (q (w 0x1d9468645898dd2 0x173e32b8e548b8f 0xe9c07989d30e7d 0x1dc45c68f1c874f) (w 0x1ccc34587308d77 0x16041cd87408e2b 0x1d7628988d48e33 0x1dee4f388e51452)) (q (w 0x16aa2adc7710ab5 0x16041d347838b02 0x10240438492874f 0x1f463738c608f9b) (w 0x1f423fbc2991bc1 0x14b2400c6790b2a 0x204c39f452d8c1e 0x1a9c3b286869027)))) (q (q (q (w 0x1b9c2d148298d42 0xadc08582fc9147 0x109c40a49078dde 0x36427e481580ea) (w 0x230a498c40b09d2 0xf1a461c2990ef2 0xe541e44015802a 0xf1c11383ca878f)) (q (w 0x7a21e3c395118a 0x1d9465a41e98da6 0x26963ac8c5c92cf 0x1d3c6ca826114dd) (w 0x29163ac89d38e02 0x1a1250aca151be5 0x22546e4468584c2 0x2aba55ac5b70496))) (q (q (w 0x8cc7e34aaf81a2 0x8451742338652 0x21e252fca5f01a2 0x2b6e46b8ac7819e) (w 0x3ba2571c0230805 0x2aca579c0eb01e2 0x1e3257dc0eb01e2 0x2482587c397071a)) (q (w 0x380a589c9430022 0x396a58cc6ed085a 0x123c33285351a0e 0x29ac2e8818909fa) (w 0x102c7e084e901b6 0x2c6478d88390dda 0x123e309895b0b72 0x17ea532c4ef14c9)))))) (q (q (q (q (q (w 0xb541758a3f0d0a 0x2c6e15786ed0186 0xabc16a82ef0f29 0x1fe4130830085df) (w 0x2c6a3cac6ed037e 0x12cc19480191716 0x16e437689450602 0x13a43638219055e)) (q (w 0x13bc06080bb09da 0xca417582d49637 0x341c00c42eb855e 0x17542e9848b0cca) (w 0x2dd41b382cb163b 0x8642dc86ed0186 0x30427684e90d8e 0x2c6c2fd40c389de))) (q (q (w 0x1bb405d80c305d6 0x2e2c00c40c38b72 0x25142fd84b3162e 0x30c3688a9f0e16) (w 0x87437685b9055e 0xb3c58e42cb8432 0xb2c17780b516ea 0x1c14197870b0666)) (q (w 0x86406186d1066a 0x30e15785b90dda 0xb2e2358d090e19 0xbae485835310ed) (w 0x6438384370b05 0xb6405d86d10596 0x174c245823d0cae 0x8840c487a50baa)))) (q (q (q (w 0xabc2dc86ed037e 0x195c34242cb8186 0x88416787470ba6 0x1e5418082fd0da2) (w 0x30c15780b50176 0xb2c2fd89450966 0xb6205dc6ed0b72 0x8f60c485d3047a)) (q (w 0xbbe54187030031 0x1c34232843714e9 0x1e5406086d105de 0x8f41108f491d76) (w 0x25142fd84b30176 0x16e437680c30596 0x2c641fc40bb855e 0x62411e85d50072))) (q (q (w 0x30e05d82af0b72 0x2ec41685b91631 0xfe2165c5b91e36 0x634177c5d5154e) (w 0x17ec2fc81c307f6 0x1bb416580bb0b72 0xbbc0c68844865f 0x8f427c85d485df)) (q (w 0x1d1c51f86d10312 0x17c3ca8301162e 0x16e417781c3128a 0x1bb416580bb055e) (w 0x2dec44b423d865e 0x1744329848f0a36 0x102c7e08001108e 0x8f43398b191e36))))) (q (q (q (q (w 0x16e4165832f0cd2 0xb2e289823d8176 0xbbe37684311c05 0x4c1b386750cc9) (w 0x209420982d90ba6 0xe62dc83f90072 0xe42ea818d1059 0x6fc0618221157a)) (q (w 0xabc37685ff0bf2 0x8f417782cb0176 0xe611e84290b72 0xe205dc4eb1525) (w 0x6245f640398c26 0x2d8a061ce9915a2 0x2e7c1de423d821a 0x1742165c2af15ae))) (q (q (w 0x359c249432f8822 0xcd60a4894a8667 0x2c321b3c2b51461 0x102c2e743bd84ea) (w 0x91c23d8a108823 0x32141e683c90e4a 0x1f0474e441384e2 0x33c08d44318842)) (q (w 0x24f42468ab288d7 0x1b143848ac8891f 0x21a46ab89e48927 0x5460a88bfc89d7) (w 0xb9c411804f0201 0x40607d8bf11d7e 0x1d52276c3091b55 0x13be37a86af1a52)))) (q (q (q (w 0x13e64dd825118a5 0x278a2a8c5590aa1 0xec43c545598ab2 0x173e1b589e08b07) (w 0x2062332c7590f11 0x1b6c31946858e0e 0x1c2618a8a048c67 0x2282292c6250a49)) (q (w 0xec4061470d8c32 0x1d1e3b88f1c8187 0x31fa3c4c771177d 0x1d5c220478b8eb2) (w 0x26637480988883 0xc920b3c6db02cd 0x13c21843258466 0x1d5e31b88548863))) (q (q (w 0x3ab23cac6bd1e75 0x189412b47a5842e 0x1f063b888a684af 0x39c240cc6091455) (w 0x32c7c548258db6 0x22863b88ef890ab 0x364a453c3911161 0x1b640ba48b18af6)) (q (w 0x25de304897682eb 0x2232155c3f10555 0x3064413488d8dba 0x22563038894904f) (w 0x2ad2209cc190825 0x181c4c549e18c0e 0xc2475049e3932e 0xccc6fa4a059d32))))))))) (q (q (q (q (q (q (q (q (w 0x48c25643338caa 0x12aa091c70b164e 0x101c2b144ab8c6a 0x17ec12986fe8ac7) (w 0x1c1c7bd4a2b8d42 0xd444624a318ec6 0x83651f820c94eb 0x2322541c35104e5)) (q (w 0x2c2549c98b0c1a 0x94c2fd4aa79976 0x94e37286c5153e 0xd5c0f4822d14f5) (w 0x149c38f4ab58da6 0x8942e145278df2 0xc0c74c82f8957b 0x1b6c1ac89de9593))) (q (q (w 0x184c20785d493bf 0x60c21a8a2a8bab 0x33642dc86eb0bf2 0x254221ac60f1caa) (w 0x14744ca46eb8022 0x145c4b186eb12a2 0x28ae24f8ae08a3b 0x126e24d849918a5)) (q (w 0x28f4570ce610441 0x4346a94a3d9ec6 0x1b3415a8ae0962f 0xbec15a8a3c95c3) (w 0x4543b58ace947b 0x15ec08c863d1046 0x4445b463d8a92 0x147c4ad4b199192)))) (q (q (q (w 0x182c0d089c89637 0x2c7650481fa9393 0x1a2c3c08281061e 0x15e44da874f0eaa) (w 0x363428383890ade 0x1c8414b8ee50d8a 0x68446481830c56 0x239c2058f290332)) (q (w 0x25f435586d71766 0x2c7214bc95b0de2 0x1c8618781830502 0x27e23c0c0630231) (w 0x17742bc8b1d8bca 0x22944c545dd81f6 0x13042d3853d190e 0x208c06387971bba))) (q (q (w 0x137426f81150232 0x15ec3b585070a16 0x3ec4ad89431346 0x168414b44c187be) (w 0x2fc739429781f6 0xa5e14b84c0817f 0x23141e582270791 0x268c48e83930983)) (q (w 0x2b622d3c0fb1286 0x231618482f701d2 0x28fa56cc1850405 0x108a599c6731e62) (w 0x722211c75f0ce6 0x325a2fac5f51ea6 0x3b844da4b378eca 0x240c4b6897d1c5e))))) (q (q (q (q (w 0xe4289851b087e 0x3f043028077031e 0x265c4d68a930822 0x26d221fc8c90c16) (w 0xacc5a386e5154a 0x333448188390a6a 0x16e401c8f1b1876 0x2cfe27384190816)) (q (w 0x22942aa8e811111 0x2cfc473818f006e 0x10944b68e5b09ce 0x10fc344844f0a26) (w 0x102c20885630e1a 0x265c54986051f82 0x23244d684d90c16 0x139c5a3443f92b6))) (q (q (w 0x88472d82b50e16 0x16e43768a671a0e 0x2192386c5630822 0x1c34481843f0d86) (w 0x2324305899712b6 0x10fe30289ad1526 0x10fc549cc7312d9 0x2d1e386895a887f)) (q (w 0x256c28d8ee112f9 0x2d1c4818c7312da 0x22925a5ce2f136a 0xdc4448b518aaa) (w 0x2cfc473818f19f6 0x3ec28d84e712fa 0x1c342b189031cb6 0x25b44ad8fc10822)))) (q (q (q (w 0x2d2c2148425085a 0xabc52a470d935a 0x4be0dc812e94ab 0x224e08a88930235) (w 0x2cfe13783510799 0x2d2e11f84910ccd 0x2d4e324847103d1 0x210a27cc57909f1)) (q (w 0x1ffc571421b8436 0x123462c8d031126 0x2d565b58e3295c7 0x298a142c2910509) (w 0x2d863658d0b005e 0x2b3a5b1c6d90cbd 0x5f46b74b6998ce 0x2dd611781e896db))) (q (q (w 0x21042bc86f71025 0x234446f84591012 0x151429f86f70bb6 0x15e42d4814911ce) (w 0x2ec41e4484191d2 0x21047db48e9919e 0x2e063ae88d69083 0xe244dd48419082)) (q (w 0x34cc5db88e29707 0x6e442085db0e6e 0x354411a84389713 0x18547bb817f03f6) (w 0x325211ac1b91b16 0xe2408c83cb00c6 0xadc5a48ea1119e 0x27ec7bb8b6d11a6)))))) (q (q (q (q (q (w 0x2e2407482350c42 0x236211ac1b91082 0x4fc29e8cff043e 0x2ec4202421f91ae) (w 0x7f411c8237043e 0x18840e788d111be 0x2f6408c80630446 0x233c3bd88e71046)) (q (w 0x194559443991ae 0xa241e5884f1c7a 0x464411843904ce 0x3a408580b5017a) (w 0x233c0dc88d111be 0x2ac11182350612 0x26c02087968513 0x31c10f811d028a))) (q (q (w 0x208c08a8239046e 0x18c13381fd11d2 0x235c07a81190796 0x239c31081cf11a2) (w 0x10646783890ef6 0x38d402084290535 0x210405582b70512 0x188411a83090372)) (q (w 0x10b470988e28083 0x238a04dc8410372 0x234c0be80791cfe 0x6e410c80410136) (w 0x106428588d68083 0x37cc51d856f0a1a 0x3dd471a80e90926 0x10451f81b90c42)))) (q (q (q (w 0x238c42086731082 0x4544118ace8083 0x236429d8b2d091a 0x1d5407a87630ade) (w 0x70c36286cd16ce 0x19cc4688e131afa 0x235c30c83c1063a 0x279c4728a2911ce)) (q (w 0x22bc47186ed1082 0x2b3c4d0409b8082 0x1bea08ec8d711a2 0x1f6c26c86a10c8a) (w 0xef4586884f04ce 0x234446f8791023a 0x239c36986190ce6 0x21044f388e51452))) (q (q (w 0x47602088af11c6 0x234c0ed82b70891 0x47400e806b02de 0x10642168c67091a) (w 0xf04376831d0136 0x239446b88af0c1a 0x1d5204dc04113ce 0x47636384dd196e)) (q (w 0x233c0b7c6190131 0x26e42088e30136 0x360210cc5490b59 0x104410fc221153e) (w 0x38bc3fc8419023a 0x210437686730c1e 0x236c46a88d70b72 0x26e3ae88e30136))))) (q (q (q (q (w 0x5340a580ff0241 0x14fc3db8c49093a 0x335c5968dbf0fa6 0x9d41348bd90b52) (w 0x3f5446c857b0796 0x144c46b8a2911ce 0x88c46888df11aa 0x233c4f388e5115e)) (q (w 0x26c1c483b3147e 0x16b2020c8410082 0x208c6ee409b8826 0x169423d871a81ff) (w 0x14ec07f41218a8a 0x8d62bd89c701ea 0x237c67f85450a7e 0x28a4473804111ba))) (q (q (w 0x2e044f388e509fe 0xa263b88ca28083 0xa6e2c18ae105f5 0x3eda209c07915b1) (w 0x3d428540418082 0x11261c8878c8873 0x8e011802b03bd 0x36144f981a11031)) (q (w 0x17042ee8d70893b 0x18f467f88d88a1b 0x10446688d101f6 0x239427f8a2911ce) (w 0x1065c088d913ce 0x2cda2d2c23f16b5 0x1022eec2950c36 0x29d2020c8d50a36)))) (q (q (q (w 0x73230ac9b701e6 0x5fc0fd820300aa 0x35da37dc28b0c4e 0x22a3aec0fb1c56) (w 0x97c5e080a7090e 0x22e568836b0466 0xdbc2ad8b2b1819 0xb1c5e4425f852a)) (q (w 0x16ac11388e0858f 0x30945248c0b1b7e 0xe6c1e58ba10e32 0x121e1c48c10844f) (w 0x19cc2dc860f0dfd 0x2b9c702455b8dca 0x10237fc2670532 0x2b744b1471995a2))) (q (q (w 0x1dee47988b90ab6 0x1e3626a8619154d 0x102140c2810081 0x11f456147f986de) (w 0x10456d8d349083 0x213e19d8ad1164e 0x22be2c6859108a5 0x20e2466c62b0e41)) (q (w 0x2eb459280db0366 0xb9414f82d305ae 0x4407d88cd0332 0x1f22466c183061e) (w 0xc3c5688a0d1432 0x227c0da8190919f 0x26b414a8a4b119e 0x646187860513c6))))))) (q (q (q (q (q (q (w 0x9f45048ad10275 0xa5c3c0816503f2 0x2334337819112fa 0xc3c00881cf01f6) (w 0x173c74c88c48277 0x4ec48189ad055e 0x25f209dc011132e 0x4459e41918af6)) (q (w 0x227e2218a0c852f 0x173e15785cf1409 0x1dac02788231b8d 0x73c4a1850b1aee) (w 0x124a027c0fb0bb6 0xed434087550c42 0x13c2b782970dca 0x240c44f82170486))) (q (q (w 0x642027c0110b9e 0x440cc8d770cde 0x233a0c8c04f0276 0x64448181b1036e) (w 0x13e008804f0276 0x240c568844318b5 0x22a45ef80be8277 0x229205fc98b1766)) (q (w 0x59405f868915d2 0x268406380c905ae 0x2d2456489b50d82 0x1e7c44482af0606) (w 0x33fc4be41919206 0x229428d82978a7a 0x2c8c0878ccb09d2 0x6440de8e0109fe)))) (q (q (q (w 0x85c1d88b43132e 0xabc063843f0276 0x124e46489030606 0x146c27e8afd12f9) (w 0x2fc1ae883909d2 0xb5c0b28ca90926 0x1e7c44480c70192 0x2d0c4cb8191037a)) (q (w 0x240c1d88303055e 0x4ec464843f042e 0x4ee06d87c8817f 0x26c205fc0bf1341) (w 0x2fe05f81918a3e 0x124e62a851112f9 0x25b41578c7906ba 0x1e8c06184928b9f))) (q (q (w 0xc0c05f896d0b9e 0x25b205fc8c91206 0x124e06385131d7e 0x22a2e7c51712f9) (w 0x21940318bc10066 0x2c941b68abb0232 0xb5416b80f307a2 0x2fc24980bf1192)) (q (w 0x144c49c896c8067 0x2fc019829f0712 0x22e14b896c8067 0x146c045840d09f9) (w 0x1b3c15988390a26 0x3b4640408b8276 0x170c23f8ae2852f 0x16dc6cd43d18b8a))))) (q (q (q (q (w 0x32408c83d10d6a 0x25b44be80fb1d7e 0x262c5d985130a36 0x322c4a1801d06ba) (w 0x22c16b816505aa 0x3ec1bf44938276 0x13f6309870c86ff 0x2e6c6bb850106fd)) (q (w 0x13f44cb837f8342 0x146c289897d12da 0x22c2498ccb1192 0x4ec46480bf087e) (w 0x124e1bf897c8117 0x1ad417281d307a1 0x332c6cd829f0a03 0x45403580c70192))) (q (q (w 0x13f44c58bb30232 0x250c4be8493132e 0x146c07d843f1192 0x22c007851312da) (w 0x30344d6408b817e 0x2aec43243e587ca 0xb5415883e5029e 0x22c645888901c2)) (q (w 0xcc289896d01f6 0x2aea019c0bf1192 0x22e0a7886501e6 0x3ec1f2c51312d9) (w 0x2b3a309c8651576 0x11442014681841e 0x1e4c6dc85c50ffe 0x1dac28581d30d6a)))) (q (q (q (w 0x3ec6bb8e270a0e 0x311a367c06b00ce 0x127456787570c96 0x66c26f8ca70942) (w 0x1b3c4fc8071033e 0x389c6c885070ed6 0x3ec55285791aee 0xaec4c58bb318aa)) (q (w 0x1672038c9431346 0x68433489970c1e 0x35dc4fc84190332 0x32bc1f280fb154a) (w 0x15e41f2449d9192 0xfac6578071093a 0xf0430989ad0532 0x22244be808b1916))) (q (q (w 0x1c646480bf087e 0x26d2045c38915b9 0x333a1f2c9c1074e 0x315224ec5b90c1e) (w 0x265c1f2849d1162 0x1c44d683890116 0x146c46480bf12fa 0x25b4337849280e3)) (q (w 0x366c35c85008117 0x46408a806b0192 0x25f427e898b1766 0x22c07d89970a36) (w 0x10fc464894312da 0x6442898071017e 0x22e008894e80e3 0x2fba0c8c0e913ad)))))) (q (q (q (q (q (w 0xe0c02043e58b2a 0xa9e15482a68707 0x10fe28f892b12ad 0x124e4a689bd12b5) (w 0x13f61b7825f07dd 0x13f444d849312b9 0x147c47883110eee 0x10421f8f990a42)) (q (w 0x1c2412c8fd28623 0xca4192844b14b2 0xc5414a83ed07de 0x1eca192c62d0eee) (w 0x282c4dd895b06ea 0xe244e08d7f1296 0x10fe2bc894a8653 0xca41b887b31295))) (q (q (w 0x1ddc28f83ed07de 0x364c47843298a32 0xeb41d7894b1afe 0x15e459643af8712) (w 0x252c249c87707df 0x25445dd88f08a03 0x17f4003894f1c66 0x14044ae88b70dbe)) (q (w 0xd8c1b0832b12b6 0xa0c60683af07d2 0x147c192832904ce 0x2542194c5190eee) (w 0x3ec6b88ee10342 0x2542195c94b0af2 0x17dc07d8423183a 0xa8419288b70c5a)))) (q (q (q (w 0x22dc478832b12ba 0xc2c192862d1296 0xfc62243258652 0x3e6428f8324807f) (w 0x9846af43118622 0xc961e9869f0d4e 0x138a188c5190621 0xc44583432987b6)) (q (w 0xcae55d88588623 0x4540678877029e 0x146445b894b01ea 0x23c21b0c51f0622) (w 0xebe4a5836394a6 0x199a1e9c3890ea5 0x133c225868d14ae 0x147c64d83ae89c7))) (q (q (w 0x1c221d7c7770a32 0x14060078075032e 0x17de0b28b1110ed 0x1a9c0af844b0519) (w 0xebc1b0428d852a 0x184e521895c875f 0x1fcc325cb2702ad 0x148403d8075039a)) (q (w 0x32c4245844e8cdf 0x8ec2d186670a02 0x1a9412e866f0e12 0x18b414a84e3181e) (w 0x17f436f87770a32 0xf9a245c315000e 0x138e26c89c10c96 0x2534478857b1aed))))) (q (q (q (q (w 0x138c11b87f31296 0x19ec52c87090332 0x122c353869f0896 0x14641d786131552) (w 0x148418a82950a3e 0x1ddc188862d06c2 0x26f44a643118576 0x18b4526852111e2)) (q (w 0x25743bb851f12b6 0xd8631687610a3e 0x14f44ae8ad51299 0x351435e83611436) (w 0x18b428f85210ec2 0xc4618880410eee 0xc441b0c5191541 0x25a21d7cf990623))) (q (q (w 0x144c4b4448b989e 0x144c008896889c7 0x444ab450192ae 0x192e28d89568c27) (w 0x1ac426f81210469 0x15ec07d86d70a0e 0x26b462789690eda 0x26ac4cd89930a02)) (q (w 0x15ec7f4466f875e 0x32c06886cf9b8e 0x3ec172824d035a 0x261a384c9d90542) (w 0x135c0b2816d1f82 0x266c07d89570e12 0x122c4d685db1276 0x135c00d848a89af)))) (q (q (q (w 0x19bc1d789ab0576 0x934778448b8eda 0x135e15089d705ca 0x24ec07d863d19fd) (w 0x25a430989ad0916 0xebc4d5864b12f2 0x2a7c19c448b989e 0x221219cc2211382)) (q (w 0x26b44ab879f165a 0x313c4b486130af6 0x397c390463d9356 0x2b441ee8fc28cdf) (w 0x2a1a384c30306da 0x1c364ef83590a92 0x125c02382351b71 0x33cc4e385ab1b7e))) (q (q (w 0x1c8641181190af6 0x4544ab80cb09c6 0x138a3b0c9ad1336 0x25e44ab876101ea) (w 0x14061d789ab0a02 0x122c47f83af0c79 0x122e4bc85010082 0x3d02280c6131359)) (q (w 0x102309c45f1be2 0x1884097463d8606 0x192c24547618612 0x1dae2c78b948c97) (w 0x21d23b6c35903d1 0x222c465898d019e 0x1f2657b88768f67 0x216243acde90081)))))))) (q (q (q (q (q (q (w 0xa3c05c488580da 0x1f260b287c8913f 0x22dc4a783591f01 0x22c615d887510ee) (w 0x1f2645887c91be9 0x25440a086190651 0x5b47dc88a9018e 0x54c3bc88b7129e)) (q (w 0x1f3419986450653 0xc243e4855f010e 0x39c4ad840909aa 0x1d8440840878576) (w 0x1184007863100f2 0x2a543e444098812 0x256c26a8409010e 0x22da043c0e70a2e))) (q (q (w 0x252c195c0f50656 0x10472b876182aa 0x145c26a8409010e 0x344400940878a36) (w 0x10263bc83b30d0a 0x25c4618b591695 0xa6403b80a9014e 0x3c26a877902aa)) (q (w 0x1f263348db4812f 0x1de419582951d1e 0x39c04b88119296 0x21c204851b12ba) (w 0x252a043c64b0a2e 0x204204bc8751342 0x257404b8e5702aa 0x10263128cf0812f)))) (q (q (q (w 0x230c5ac83710ccd 0x36d41c4866907d6 0x252c19582990ea6 0x257404b81531da6) (w 0x2046073895b0ef2 0xecc3428d111ae5 0xbda342c7791022 0x1a12408c05500a6)) (q (w 0x1a1628b864b0a36 0xec4606865d1ee5 0x21d623083ad1d32 0x25a461c10b08c5) (w 0x216a3b0c7611b5a 0xcae19588b91576 0x2962441c2991105 0x220c19588c58612))) (q (q (w 0x135402e805700a6 0x293c04b488381d2 0x10204bc7791da6 0x2144f885251162) (w 0x1de419581550532 0x2572042c0e712b6 0xf9c2c4833b03d2 0x227c3228e990b5e)) (q (w 0xa5431880971cea 0x2f405a80850612 0x3a43bc888308c6 0x216073851b12b6) (w 0x3a3c44f8a8f0d0d 0xa543188a390b06 0x25e23087790612 0x1a8c3228b4b0651))))) (q (q (q (q (w 0x2a541f58b270cf6 0x10445881530abe 0x256c26a83b31616 0xca63bc852501ce) (w 0x11843bc859f0ec1 0x6647a5446588ca 0x37d471a88b912c2 0xcac0c782b501ea)) (q (w 0x99c14c828f181a 0x1041d989510652 0x21404b84651616 0x21404b84651092) (w 0x25e3348c52810b 0x1a1428b851b0109 0x2842042c64b010e 0xe842a5854316a6))) (q (q (w 0x15ec59640879d9a 0xcae3cf80408653 0xb1a232c8910081 0x1dc4181889106de) (w 0x157e18489fc858f 0x7a4116c22d057d 0x19bc742459f86ae 0x45405985068b5f)) (q (w 0x254c059c0f50e42 0xe24388466f8b02 0x2264416810b1376 0xc0c62a88b71372) (w 0x252c377836d055e 0x3a43d146858f3e 0x252c34280c30662 0x1e7c1b685810cde)))) (q (q (q (w 0x13a40878eb48663 0x6c452c410f8d82 0x43c40d84471952 0x2b5c16a82d715a2) (w 0x144c1578303185e 0x29640c9410f8a92 0xbdc7ca8053114a 0xb5c74c8ad1037a)) (q (w 0xabc1818ad705aa 0x3e34390466f801e 0x43c33780c701ea 0x220443b851310f2) (w 0x27d429e85490662 0x43e39b80410c96 0x25b44ad804f0065 0x13b4467895a8067))) (q (q (w 0xcc37782af1132 0x2fc4ad404f8606 0x10408782dd009e 0x26ec5e68b44809f) (w 0x43e2a48876817f 0x3adc0c9854d1149 0x2d450c82d70676 0x17418188970182)) (q (w 0x1712060c2af1592 0x150c2db8ecd17a6 0x2d140b289730a96 0x3c7c16b89711686) (w 0x38c1ae833b15a2 0x30400e8bc3175a 0x13fc291879f10f6 0x1b4c4ba89290606)))))) (q (q (q (w 0xabc74c80e90dee 0xcc6289894c8183 0x306060835d92be 0xabc18180b505a9) (w 0x257c1e982f88a9b 0xc0c44b810d00ba 0xdac2a68bc3055e 0x30615783030182)) (q (w 0x257c1818443140d 0x25c13243d38dde 0x14f4452409780ae 0x15366658b450887) (w 0x16dc05f80871375 0x16bc74687091406 0x225c05a854d0c62 0xc0c16e858b012e))) (q (q (w 0x1b4c4ba8929055e 0xd7c606897301d2 0x21ec4a68ad10486 0x21e19d804106da) (w 0x21c20680e31b5d 0x257c1e9833b129a 0x1bbc37682f305ea 0x21e02080c10d82)) (q (w 0x9242a680db112d 0x6f479a894d0a7a 0x3a642c186c105ee 0xcec1b58ad11c1e) (w 0x25e37b82af0606 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17047003262),(1,19275956037725488262696618093675855876),(3,1148554810352263352),(5,164713947643017702001692593162894172143635),(6,1148550411634647255),(8,139102516093015),(9,119860593524869),(10,98966516703367),(11,119860593524871),(12,119860593524883),(13,1139537711398051893),(17,468412297619251205),(18,15302582372),(20,1121523316177797284),(24,16644759672),(25,76170222711481080994562169),(26,72846340790325854235574436),(28,127008962437301),(31,262462633281675482617090310160),(32,1474612),(36,69218862431772756050681964),(38,1157564208629350464),(39,76169447903162648811544628),(44,1153054011261837488),(56,9298118385985264091260),(62,16643981398),(63,9408947493957323702462),(64,9408979023553701355727),(66,123708011634809),(67,337600155522681627733404905615725662306356),(69,1139536058171293783),(70,896314743211597958),(72,139650796011693),(73,9408979020803646873781),(75,37222298855027799098216497158300835936),(76,9408924972660920164535),(77,2535588431865418743148354898239548),(79,3691323399),(81,4612230989720119058468),(88,77077913376038260135559344),(89,563008234047914071),(91,36573695784006179711418397),(92,9445818460806594298029),(93,9335160511064878801074),(97,1031430430359216309),(98,5172638443557316751253578446143660),(105,454892702778236933),(115,139103321989303),(123,21103644601263457654040081686669410348),(127,262474421489161483201370308626),(128,47832917008412),(130,8214690355266556165292224770646037),(132,391843407506776071),(135,954848891298914397),(142,77078097870489597529219142),(143,69826371108911),(144,4612235521360111845453),(145,8080543201829485658269),(146,77380144655278989490167977),(147,2535600813079015750836023021830166),(150,77378373745326616365891759),(151,70126220802706441380372616),(156,6936696433976968110220),(157,9298118379386046562428),(158,307041169708493860410606764060),(161,6375858196),(163,572010484829003831),(164,139103724535895),(168,77077913344508114605678737),(172,262463238002875734110222065670),(174,1148554810352263394),(175,633902075796053850299794063534),(176,9445872508950931800237),(177,1139543210634780829),(179,562979093835259945),(181,4279883343371408932869),(183,1148550411634352311),(186,4612140932571314167849),(187,10773348923201055662084),(188,10773348927599370608644),(195,1135030266232430748),(200,83017289097269),(209,139652338819152),(213,262460819745340580137078677510),(214,36573769570976976991485972),(215,10847144912193109417993),(227,8707894634869595381927),(229,1044961022799544429),(232,287221736446443472858439368745),(238,119861197504711),(242,626468994877572400713565511733),(243,76473450484245892672528553),(244,572025880273846332),(248,1121500773102297223),(250,876630),(251,21104030009139818081447655068085469228),(259,9445881516150992003248),(261,981897982156210240),(262,77078097640791172657283238),(263,468396903785209861),(266,2751627281),(268,68725986951197),(269,13540410107939457957927),(271,77077544414123640489361580),(272,12483674284),(275,4685950429615350104129),(278,490925348289355796),(279,7315398701),(281,12819341489),(282,3911173667720398561356),(286,8523364137141049639047),(290,314468810091766577252987641885),(292,990909030104211589),(293,468430992873758767),(297,77078282337941882249027756),(298,126458132217952),(299,9408979020804116873397),(303,9335137974922451001521),(309,9408924967160811806901),(310,2535563673064448460008581669249041),(312,563013731270271021),(313,35738154803217),(317,69823350833199),(320,1031430430090666036),(322,132503634845841),(324,76473450290568017609179296),(326,5192925804921273141655914109403305),(329,262474421747429417079835607044),(331,17614360195764928077450771906454282244),(333,4990069518815370949518593885544598),(334,1002768005627685544232784904196),(339,262463237633895815541051154436),(341,262466260464953687277568049156),(342,69827377504315),(351,32988905898004),(355,9335137989766461972661),(356,5071211536631588105249930264092837),(357,74356022284786947610296468),(358,4058752127205888040982),(367,5172638446277990141194655717916862),(368,463906499438460975),(372,32988905766917),(373,954868684588818493),(375,8560329705974398378119),(379,855785096552431766),(383,9076653869361651949718),(392,16712081601),(397,981900731069595794),(399,574473998380395573308752715798),(400,123160269340877),(401,463926293466570793),(402,5192925804921273141655914109460665),(403,468430992873889839),(404,68725987008541),(405,959372835784204340),(406,66498963579883003948712076),(407,71335183677961896652873934),(408,15034146912),(409,596756318056230483889422237864),(410,1139537713680777396),(411,633901772789241148365995319316),(412,77076142290419659933319322),(419,563013731270221853),(423,35737148137501),(429,35738289086493),(430,15033172054),(432,2039894),(433,116560447397975),(435,860288146155643045),(436,139100905914525),(446,14831853648),(447,463924093772029993),(448,1135012671898681500),(449,77078282130749906077515828),(450,1135011022027219100),(451,51683154124822),(467,8523620407),(471,2040001),(477,77380661434346623454322867),(478,562985690300915729),(479,9408979023553701093565),(482,3837386693622905667631),(483,4685950412570973626390),(487,454896551270432809),(488,2353017036080758027232348117172242),(489,74659434371846467875151968),(491,16949421679320322871501563660721078276),(492,170158797070203461017491916287379673071620),(495,56630687752199),(498,9408956492909435781240),(503,572025878663061533),(507,544991084745760809),(508,108311694327940),(509,109411205955716),(510,116008275722372),(511,124804368744580),(512,77380144655277889709908113),(513,178125984538628),(514,17614035677213385455411782785823817732),(516,9445818463007228567728),(520,1085494519158972589),(521,8560320675682782093445),(522,38387158331941710465400836),(523,574473397570513109668340908148),(527,1468220762757849094),(528,1468229558850871302),(529,77078208564476386293039201),(533,77378373754329416970010781),(536,3763487110844574400551),(537,1035945575865442438),(538,596759038729724023150615118005),(540,6308945990),(543,963886877013450847),(544,9408979025199143248053),(545,1031441426750275677),(548,117571946960034927953240108),(550,105009669398583),(553,981902380337037398),(554,8375677594009993519254),(556,69827176439887),(558,14905446628855638204445),(559,15053020595190753755202),(561,112709740839044),(562,9335137974922383794228),(563,2150098843603716459575852614696964),(564,113809252466820),(565,3557007368),(566,1220616),(567,120406322233476),(568,4280113054993776877613),(569,16949421679317904687820941075599736836),(571,5838905363),(579,12818243634),(580,14905541226988472598569),(581,16107962561),(582,5838807047),(583,14647106643979600633874),(585,7822122118622097449047),(589,69827377635407),(590,1085494519158710445),(594,468430992672825423),(595,38387453479846891496267846),(596,32947139744644019507281964),(597,864790092891242603),(598,9224241334949502181530),(599,1842008535035191302),(603,77380661366792619848679446),(604,1031448573777354885),(608,3911007016940120498198),(610,116004785676310),(612,7637744768020833730696),(614,132505782591621),(619,17614360195764928077464281604348329988),(625,16107872342),(626,4362469423),(629,906210194384796718875747663942),(630,9076667379610442653865),(631,631423777164660360175984369734),(632,1148538315932745878),(635,626468994877572400713564594212),(636,572025878663061551),(638,77380587593311189632196768),(640,131949717823575),(641,8560226106682240589895),(646,38387195238944507204919318),(654,139103657795686),(658,1153054011127603376),(659,563013731471810620),(661,35062833733974060490334213),(662,1085494519158989007),(663,56631157776391),(664,9445881514498905088092),(669,6308945939),(680,139103322218702),(684,1139532216055480416),(685,77077913371533558110601384),(687,77380144655278989490184361),(689,132506655170765),(698,572008834085085206),(702,572024229798355023),(706,745559),(708,9408924967160811806892),(716,139653010940118),(718,1071984270166769830),(719,4686036011199658041364),(721,9408947495606255362220),(722,130302598029444),(723,1135012667535843383),(728,9150611998933997396054),(729,2150185501824687082370019671310342),(733,15436906723),(735,37782953708079925550268453),(736,3874280177923510427670),(739,9408965510005369061569),(740,9408695262688422813719),(742,76775681921134051743604901),(743,138552894521440),(746,1040457423171911813),(750,9408924972109620846761),(752,9408979020804115931223),(755,98531513050719486512644174),(757,563007134804615245),(759,4058752127206894723113),(760,9187550532977523703905),(761,30240126844950),(762,591805464962388550286618984615),(763,954853841181311029),(766,1148554810352246968),(768,495452590638030889),(777,8276203598841108847657971733774353),(778,4612163436276135477303),(782,69825095983126),(783,1153058409308151977),(785,633900564638779330363789836456),(788,1153058409173934249),(793,68726724976693),(796,63778855731250),(798,106115288719412),(799,47832446869511),(800,262474118076930293647676858374),(801,9445881514498905088080),(805,1966273),(807,1639370194458083372),(808,1639378441399271468),(815,4612235521360380043309),(816,35738289135645),(817,1067421839351357493),(818,1148557009375166637),(819,1135037413527748780),(824,1648386740299874350),(831,9408884439714182652111),(832,2109534022582507853443204684857350),(833,8194380714003321626260839476830244),(835,1144045712428351662),(836,16912449632),(845,17614360195764928077464284904494039061),(852,68726725247036),(861,1139543212245393582),(865,47832447131665),(871,138851324357924845425471696868562692096004),(885,1139537157682937943),(893,596756620619618681836570779817),(895,4888590611154068203729080778416169),(902,563016480384786461),(904,9076667383459068944534),(905,1121528813735911607),(906,9335178533711067709628),(907,14942254549158953459733),(908,106115557081140),(915,450580),(917,1139528366354800704),(924,262470492037476332792856109064),(931,1139543212245393596),(936,1153061708313116862),(937,69827377684542),(939,4095636594410358423596),(942,572018181410316326),(947,141304358510688),(949,77380661380305078736838828),(950,4686036011203349094429),(957,5172611205249010710550919363870782),(959,563016477566214173),(960,1122326),(961,8523620432),(962,2068969203677620443952951140073476),(963,1769950938648330244),(964,1139543211641413806),(965,9408979020802640289975),(966,1148550411634614465),(967,9408947495607329104049),(968,1823994134176776196),(969,1842008532686258180),(970,76473819441645366543835308),(971,19948751844240868136501252),(972,15101247574),(973,3252489),(974,3350793),(976,74356280566225577106915463),(978,574473094121401951567706710185),(979,1148557008301686972),(980,3318031),(982,9445872508950931841197),(983,3837377666631099293701),(984,3318037),(985,628942454927499853096473657397),(986,1026884493896384580),(987,3318043),(989,3219749),(990,3252517),(991,299612623073501708827656118280),(992,76473450466229845700911272),(994,3252519),(996,16040058967),(997,1769972931565568044),(998,8707854109071897763973),(999,1783483730447679532),(1000,9408979020804720935127),(1001,1819512527466643500),(1002,1842030525603495980),(1005,14905446628855839596585),(1006,53332622827535),(1008,572017632325853246),(1009,69825498636367),(1010,14499618272979467206722),(1011,53332421566493),(1012,1148557009375428796),(1013,3691397158),(1014,74356059178275094559817878),(1016,15436800102),(1017,77380661164111953510400169),(1018,1139509672241209431),(1019,77380144655278989489971345),(1020,139101174472756),(1021,12818325564),(1022,3318085),(1024,1148557009375387855),(1025,3252551),(1026,3318087),(1028,14942340130748496445506),(1029,262470492332655769768214151186),(1030,14610298737421724516418),(1031,14026547294),(1032,855785096552194183),(1033,13503588686185123004494),(1034,8449568166842706763911),(1035,53331481567249),(1036,4280108551390592573478),(1037,527425932573040667241065750621),(1039,1148557009375518910),(1040,80273342496875),(1041,180229),(1042,563000534983155748),(1043,14610384320109235150894),(1044,4888645092304779248445423617441966),(1046,116558031536260),(1048,8892109854234201129096),(1049,269902968788186869195566759980),(1050,1819522426494091308),(1052,1134987379439861884),(1055,1143994578694602878),(1056,563017031415865413),(1058,131951194325124),(1059,963850593599782998),(1060,1148550411634450625),(1062,1130524467044843668),(1063,64684652643871108207657015),(1064,1071984270166999255),(1065,1148550411634622679),(1066,63775231475731),(1067,71335183677961894102401192),(1071,14905541226988472623148),(1072,83021651435585),(1076,544992186539229222),(1078,15101231224),(1081,31435797894589808457883654),(1082,5192925804921051672626894642602167),(1090,116557896556553),(1094,468429893160837125),(1095,544996034964398118),(1096,9335137974922383892649),(1097,1842020080779862036),(1098,544992186539458567),(1099,1008886589873487968),(1101,9408924951217289207968),(1102,1148550411634647175),(1103,9445818460806594437293),(1104,626470506219260305545947963561),(1105,9408924967162288283820),(1106,1031445275242807444),(1107,35737819275286),(1108,544994935452770340),(1109,1010196854899879905402200621122),(1110,77078319244940828349309135),(1111,9408852910117939150934),(1113,1080990365681393769),(1121,7933023290234166624388),(1122,8892199938872743084168),(1142,1491011),(1143,47833118335029),(1150,53332152950839),(1155,968375087236694163),(1156,77380144857966260683284574),(1163,17614238573116594006839822205619388460),(1169,3837377668281373466665),(1171,1134992872366907445),(1175,19275956037725488262696618095085256710),(1176,1031445275242373267),(1178,68725986926609),(1179,1117012568181407864),(1182,2751700997),(1184,1116972980930379896),(1186,8560329705973257527462),(1188,69827377504309),(1194,19647332235249081842475045),(1203,9408924972110560370878),(1211,35062759942494163139207209),(1218,9187564042125862961278),(1224,47831507435527),(1230,5192928283521803164900275335512086),(1232,712724),(1234,1148557009375371469),(1236,906210194384828244073138995238),(1245,69827377741886),(1246,69827377766455),(1247,1143993478645358614),(1248,140200686117036),(1249,69825297276990),(1250,1144045712428294318),(1251,6510272582),(1252,4464575975085928947734),(1253,68725987065933),(1254,9445872513898667016349),(1255,70126220757660545743331415),(1256,1153061708313116883),(1257,9445881522749001416924),(1258,51682885394454),(1259,34088551882774),(1260,47832917008437),(1261,117657878831238),(1262,572025879938170940),(1263,68723033915421),(1264,20106723626711015559700079660293570564),(1266,495453140528439366),(1268,574473396463276075697048035348),(1269,16711680064),(1270,12885884992),(1271,1139533859148005463),(1273,274854729019115366590001463342),(1274,8523620444),(1275,1148557007965921461),(1276,572017632124526614),(1279,1153061709319864508),(1280,4612230989719984816164),(1281,8486529217774857560160),(1287,522447796901806100),(1288,262470492037476332793191841836),(1289,9408979020804116955332),(1290,77078245457959033134047404),(1291,9408979020801700782261),(1292,959370087072440467),(1294,8412679167448890220630),(1295,53332622893135),(1296,11878801470),(1297,77380144857964065217847501),(1298,1153061709319733421),(1299,1153060607123431581),(1301,69827377619015),(1302,12819243073),(1303,544965795038658580),(1304,1148550411634614491),(1305,9445872508950931939516),(1306,9445872508949925167261),(1307,69825498636368),(1310,609139345558503447513672261782),(1311,140200551833772),(1312,68723839320093),(1314,9408979023553701331164),(1315,544968543952085012),(1316,69825498669118),(1318,1153058409375260853),(1320,1148557009375502524),(1321,8523538487),(1322,7932928714644005372054),(1324,8892199939422498898056),(1325,262463237744594295481530769412),(1326,9371909852130196578344),(1327,66524144902149),(1328,141303956013180),(1329,1044961022799683748),(1330,9076816018189959184531),(1331,8892375605650314944687),(1332,77380661434357069687218333),(1333,9224480046622218576019),(1334,8523358256),(1335,9445881522749001547998),(1336,1837515932202229766),(1337,4280086028997496553522),(1339,139100905971886),(1340,1067421839351775292),(1341,522450545815232548),(1342,9408965501757622247605),(1343,4538421519069932724260),(1344,572010484829143110),(1345,68723839180817),(1346,34088551882790),(1348,1148524020133961863),(1349,9224480046622017282231),(1350,3837377660034230853670),(1352,571992890495377446),(1353,16912449622),(1355,9445818464106941382829),(1356,68723839320117),(1357,1035953269896061033),(1358,391851654179504150),(1360,16711860310),(1361,68723839246384),(1362,572010484829044791),(1364,17047691390),(1365,8117414155484147056661),(1366,712712),(1367,1769950940997263366),(1368,14026547292),(1369,1787965337157812228),(1370,4686036011199792324653),(1371,633901471333153050184327233708),(1372,9445818464106941120593),(1373,2751643665),(1374,35062833733974060490432557),(1375,38387896237738956042018860),(1376,1237012),(1378,846777897297813668),(1379,963856087936049173),(1380,74356059173770395689255078),(1381,1067421839351775324),(1382,9408965512754617892927),(1383,19949194611137382822494212),(1384,106115557138606),(1385,103915996954781),(1386,69825498677335),(1387,828761849185280148),(1389,963869286773473301),(1391,69825297104947),(1394,14966071388),(1396,14832099425),(1397,9224227824150620070042),(1398,1220630),(1399,47833118335014),(1400,9445881522749001547966),(1401,32038969482774016138862596),(1402,76473745654672370307825840),(1403,68723033800733),(1404,35737819324454),(1405,218257487486980),(1407,35738154770449),(1408,67626274054214),(1409,623979815286658158755778363540),(1410,262473513614020486333089488900),(1411,2039904),(1412,9150242661430939549736),(1413,1148524020133961878),(1414,68723839205405),(1415,1751958533525987372),(1417,68177841807427),(1418,9445818464106941358256),(1419,7932955736241568268423),(1420,756672915240050728),(1421,16913473660),(1422,38387195225429858958237718),(1423,609136019684333933426464112808),(1424,1121523316177813670),(1425,14362534021),(1427,106115557081245),(1428,1117025213370474616),(1430,68725987065885),(1431,314470321470415540720478142508),(1432,4464566959640202780692),(1433,633902378027490739006205272247),(1434,77378373727311667630678161),(1435,77077913376038258994585776),(1436,16712016084),(1437,9076870067985173766183),(1439,68723839180841),(1440,9335137974922451017888),(1441,8523251547150365376687),(1442,572025880273715260),(1443,76171219011327288522760316),(1444,9408708773487305965734),(1445,138554371768461),(1446,138552693170293),(1447,819750800968704151),(1448,8449595191189451284628),(1449,314474553374984087561957031981),(1450,609138741132487128346504085672),(1451,72846230123373860933148820),(1452,9445818464106740195504),(1454,1153061699789250623),(1455,463926291520200745),(1456,574473397090852727759310225545),(1457,563017030409134125),(1458,1823994134915096582),(1460,215422725472703844147861176324),(1461,9076874545743393079471),(1463,9408961009155191931064),(1464,76473819184913246393303190),(1465,495453140528439334),(1466,4686036011200463470637),(1467,9408668240540769550486),(1468,626470506219255790949660500104),(1469,572025879535558743),(1470,69827377684545),(1471,9150233644881339097129),(1473,105011884302430),(1474,4464575992129231691817),(1475,16644841592),(1478,139101174472878),(1479,9445881518900173586611),(1481,69827377872958),(1482,9445881516150320717996),(1484,544968543817842708),(1486,178128199131145),(1488,8523358268),(1489,35737685065757),(1491,125358553636981),(1493,77380661380311127124476073),(1497,138553766912117),(1500,218258158952452),(1502,9445872482560169549984),(1505,846777897163571333),(1506,2150190453584401461496005454520324),(1507,463918594066391081),(1509,1787965339640979460),(1511,7822234725107067043972),(1513,32039854985043497856811012),(1514,6510313563),(1515,810733704968315012),(1516,8389140539),(1518,454892702778163205),(1519,468430988847120391),(1520,98530332310453589293457414),(1521,4161200147),(1522,69825498669085),(1523,9445881522747390746814),(1524,1148557008704381135),(1525,119688342092277903713206338),(1526,869298094457921700),(1528,47833453936695),(1529,9445872497403442348204),(1530,9076883579334148350118),(1532,4362526758),(1533,9445881522749269713084),(1536,69822679752751),(1538,14831853662),(1541,8523595835),(1542,132504104681649),(1546,138546250604604),(1547,77380587593332631719485585),(1551,563013731270230075),(1552,136353737015382),(1553,69827176046639),(1557,454896551404675113),(1558,74960485212607560323203220),(1559,959366236432547868),(1560,468400752277233669),(1562,4575283464424686755886),(1568,8523702366),(1572,32039854998555396720312336),(1573,252559717614711136174987067396),(1574,9335174032860353331369),(1576,17047412862),(1577,69827377872990),(1578,1026920227353051177),(1579,77380661420849022000152751),(1580,342311506240749574),(1583,4280131070491999150116),(1585,633901773380077451713015414940),(1586,7859141737249454276765),(1587,5839044627),(1588,4362461201),(1589,9408979020803647135934),(1590,262462330902642123870004674578),(1593,16913195132),(1594,10404369013426366930965),(1595,468430990793400358),(1600,17614360195764928077450771906454241284),(1601,468430992672694351),(1603,4280113054993441464356),(1606,1139516820879220884),(1607,69825297129531),(1612,4280131071041889673284),(1615,1139516820879220900),(1616,3837314625581896466439),(1618,563017030878896181),(1619,47832446959624),(1623,141295700901952),(1624,1035950524204638342),(1625,9445881522748464226476),(1629,1148550411634352305),(1630,1044961020786016365),(1633,69827377766429),(1634,9408979023553499766974),(1638,990912328840544404),(1642,1153058409979633848),(1643,6510272592),(1646,10846928735012546469897),(1648,1121526065091354820),(1649,9187519006128649724039),(1650,9445818464107209556049),(1652,1148557007496159389),(1653,1121527164602982497),(1655,1035925232349929606),(1657,68725987041367),(1658,47834259308599),(1659,5839020087),(1661,3557007382),(1662,9445881516150320775343),(1663,6510313559),(1664,704579),(1667,1108018014988288207),(1668,1148545463832297679),(1669,70126147096801536703266948),(1670,9445881521099398504670),(1671,69825498636355),(1672,9445881516150522241214),(1676,9335178530960543547549),(1677,8117526774614909689990),(1678,70125593703468927250366550),(1679,1062977070777933988),(1680,5839020054),(1681,4161200181),(1683,35738288988177),(1685,4686035998007800373303),(1686,8523276341),(1687,4362526768),(1688,9335137996365948010660),(1689,55617340012335922936791142),(1690,562982942461566996),(1692,77380144857966262831538351),(1693,292763115253374996),(1694,1153061706366836926),(1695,1071984270166909094),(1697,62871706577752443885592712),(1702,14966071376),(1703,8744279165126729605156),(1705,7932955736241568268438),(1706,1148557009375502556),(1708,6510272579),(1709,9335174032860353724600),(1713,828762948898160788),(1715,98967322140813),(1717,67),(1718,1031424932129874068),(1720,423386197419933718),(1721,119860996194508),(1722,47832447107091),(1723,51682885427238),(1724,563013729055580196),(1725,8523251547150365376678),(1726,9408911461862038323398),(1727,139652338819167),(1729,9408924972660920205478),(1732,727940178971584252433408524294),(1735,9335137998564367016093),(1736,423386197889835030),(1739,9445872506202622533789),(1740,563000534513369133),(1742,572010484829044787),(1743,990909030104408212),(1744,9297861653862831333392),(1746,139652338819164),(1748,8523538497),(1752,69826371084375),(1754,8523726935),(1755,572017629976780822),(1757,2576128491667288936085707345477676),(1758,1022438075987951764),(1759,6510329933),(1760,70124486763723117422510215),(1761,1139547611097129129),(1763,252559716987521837668862312452),(1765,51681207427091),(1767,8412679160296561352741),(1768,631422266376491898638158921885),(1769,77380144848951916751347888),(1770,138546250604636),(1771,8892402627796626940069),(1772,1008926177124515936),(1773,9445872508952140120269),(1774,262474421489161483201370275844),(1775,35738289037353),(1777,4058752127205888016406),(1778,454892702778335252),(1779,9335169515514951745656),(1780,116558701961237),(1781,262472305979671133941301526556),(1782,8707908163811694452869),(1784,119687567288493311217205314),(1785,9408965508355497320620),(1786,132506520756388),(1787,8117526774614708363397),(1789,8523538514),(1790,262474118076966323544475885574),(1796,9371909829592087273534),(1797,9445881521099197178046),(1798,572025878663061566),(1801,1148550411634393254),(1802,463904850170945558),(1803,3557105669),(1805,68725987065947),(1806,1148550411634647206),(1809,463904850171043881),(1810,53332622827591),(1811,463922444504588329),(1812,572025880273846364),(1814,342311508388257798),(1815,1148550411634647238),(1817,609136019573626447386241253544),(1820,9408663734191759081622),(1821,1139543212245418148),(1822,1783483730917580844),(1825,77078319244922132490059878),(1830,238715522013962260),(1831,9445881521098123124919),(1832,77380587593330983257538729),(1833,1112518865903722692),(1834,1085497268072390852),(1836,14905446628856175190060),(1837,1135026966690889852),(1838,9445818456956357386351),(1841,1085493417432424617),(1842,9408979020801700700329),(1845,563009333223759925),(1846,554006529867948068),(1847,14905446628856040955950),(1849,4280113056093489889316),(1851,68723839320123),(1852,1476534279),(1853,2150158270771006118245676999884844),(1856,5838905373),(1857,14315123785353289572356),(1858,1031427681043259561),(1859,633902378359595182179548192902),(1861,77380661380311125580972207),(1862,67706081564503874487107636),(1864,77380587377136758250930350),(1865,454899300049502253),(1868,106115691372716),(1869,132506654990502),(1874,1031430429688012936),(1876,4280135550448905371693),(1877,572024227247915055),(1879,77380661434362018496241847),(1881,47832447229981),(1883,9076667382909313130665),(1885,74357830281905344559308966),(1887,5838921748),(1891,2150175607069896720337864199553028),(1892,9261310487120478986302),(1894,572013783364001814),(1895,77078171670992086292332664),(1896,572013783364026447),(1898,74960153085638142573183096),(1900,9445881521099398504543),(1901,9445872508950931685533),(1902,1122391),(1903,109407715909714),(1904,8560329651540653170743),(1906,1112516666678870180),(1910,1044949475913162761),(1911,8523413676736950698153),(1913,35738289037329),(1917,569520122381771855816628281385),(1918,117108458127388),(1921,35062833733974060490465321),(1922,35062833733975160203419689),(1924,1148557007965921437),(1925,9445881522749001294014),(1927,19275956037725488262696616445012508678),(1928,9408979020801432281245),(1930,9408979020804653899959),(1931,851279296895164548),(1933,1044961022799421573),(1938,9150454360302924267574),(1942,9445818460806728515759),(1945,9445818463007429484711),(1947,1139540462795194525),(1948,2576168108166656024956687278940204),(1951,463901001746030614),(1953,2150098845719558045365482201071620),(1955,569521335107890976603534786613),(1956,9408884439714383716527),(1958,8560226112736332939399),(1959,1139540463332327612),(1962,1044949476048404502),(1964,8486511172590022500448),(1966,9408979020804250853557),(1967,9371981909726180876393),(1968,1008911878170869847),(1969,1022421581367271574),(1972,17047494782),(1975,124809201172684),(1982,16711942240),(1983,12027736556553242206214),(1986,1116971880478482441),(1988,16107872376),(1990,5838635027),(1994,950363987329343654),(1995,76473745654668521815572648),(1996,2040048),(1998,9445818464106941120657),(1999,136353737015392),(2000,16643981408),(2001,122105418783588687511167017),(2003,9445872508950931742894),(2005,4095636590559383044100),(2006,69823350825001),(2007,139652271947872),(2010,117110874046528),(2012,4464598510126361813012),(2013,8744301682022133604372),(2014,3763563672035219521540),(2015,117110202957878),(2016,127008962683044),(2018,74355690216362675144237116),(2020,16711598134),(2021,122601385541654),(2022,16107872352),(2024,14831853655),(2028,19275956124383104659688602609213554692),(2030,15100985398),(2031,522450546083667988),(2033,35737685041172),(2034,16711483432),(2036,423386197420032007),(2038,1022438075987976340),(2043,2150158271677774314969486728437766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728370 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe244dd858b06b9 0x21c04b83d30e22 0x192c1d7804f12fa 0x33ba027c041010a) (w 0x21e1f381251976 0xc8403b810b112d 0x18945a58667014a 0x55c26c86a50d46)) (q (w 0x2b441ee867b04b6 0x2d24043836d06d6 0x226c1358b0b1512 0xc0c4bf83b30ece) (w 0x1dc4614097855e 0x2d2c33380a50642 0x136435286a30c4a 0x226c1358b0b02ae))) (q (q (w 0xdac1b683030eca 0x96c0de835f181a 0x1f2a03bcad104ba 0x19c441d87e50c9a) (w 0x1be42f485ed0942 0x1aa438f83470d5e 0x222c4cc86d30a92 0x269c4a38f5f136a)) (q (w 0x90c5a181b100ee 0xc0c0cc8ad11d32 0xdb419d8097055e 0x33fc4b7407786d6) (w 0x2b242a486ef017f 0x1dc5a489b51116 0xabc181836d06d6 0x45f64077812e)))) (q (q (q (w 0x25e325808500ee 0x1d9454480871691 0x13c03b80970766 0xabc18180850c96) (w 0x186443a404f8082 0x1de1d984cf0172 0x196c03b84fb18c5 0x1d1c1f381350326)) (q (w 0x13f412f82c71786 0x22441b78c9f191a 0xc0c157804f0ee2 0x13e042864b0082) (w 0x144c043cda512bd 0x196c39a853d0022 0x374a04bc7711d32 0x143a05cc59b098e))) (q (q (w 0x36944f740c183ba 0x30617680c1010e 0x3a439e89bf1195 0x16433481c905fa) (w 0x3c26680130d46 0x2cd409b8241032a 0x318c05c80c11682 0x1b2437a8703012e)) (q (w 0xe2439786bd0d8e 0x303403b83b10d76 0x196c39a853d075a 0x257203bc7711d32) (w 0x1da04bc94d13ea 0x192c02782bb010a 0x25146cb815680ef 0x136409781b9087a))))) (q (q (q (q (w 0x18c45de88a102be 0x303432d80770612 0x192c3b880851d32 0xec45c683b1075a) (w 0x2e629e878880ef 0x16a2060c9f50c96 0x21419885810172 0x1ff441a40b98c96)) (q (w 0x2234439840308e2 0x16dc454847f112a 0x26344cc8b8502da 0x1c3c36b80b91196) (w 0x1dc2af8a9b009e 0x2e632587470ee2 0x1614097cdbf0279 0x15ec740832319fe))) (q (q (w 0x232c4c6896f1332 0x1c3c4bf89a7128e 0x4f63758962826b 0x257a060c0c10269) (w 0x2e4060813593de 0x1dc2af804f010a 0x2e632587470ee2 0x854060c47f1c59)) (q (w 0x216c5af8bdf18be 0x1b5c45c89611b9e 0x5b442a83d082bf 0x22c58c8b130b6e) (w 0x1c3c36b813d02be 0x21444a541bd9536 0xaec0a486190d1e 0x253c3068f0283bb)))) (q (q (q (w 0xfac0ee85b5116e 0x1d1c36b856b0262 0x191429b87710abe 0x11ac43b41318cb2) (w 0x144c098872e83bb 0x2b6c7dd41318ee2 0x25844a585670e5e 0x12b43c481311172)) (q (w 0x5243b8855f0e8e 0x4c0ca41318576 0x55c09b85570482 0x227c39a86a709b2) (w 0xa2411080590cb6 0x1d1c15d8131181a 0x4c630c87710abe 0x14f43538ab11bb1))) (q (q (w 0x341c606865b113e 0x1c1438187950f12 0x186437681310d8a 0x1dc02780850172) (w 0x25205cc64b0ee2 0x1a94180805709b2 0x6fc02c86cd04ca 0x18643768a670cee)) (q (w 0x258456d8fb880af 0x25ca04ac2bb1172 0x27d445d89711e0a 0x4c654d86d70f66) (w 0x4de02780850a7a 0x3934162847f0555 0x2e140678895127a 0x266444585b702da)))))) (q (q (q (q (q (w 0x1b5c4fa88cb131a 0x15644a6419583ea 0x1914351867d032a 0x13643fb87f5026e) (w 0x90c02782bb010a 0x1dc2af828300ae 0x4de29e864b0ee2 0x14f40ab8567012d)) (q (w 0x8741448085026e 0x192c3a380770172 0x19140428130812f 0x1d1c02b80970e6a) (w 0x1dc2af80b90506 0x4c6027864b0ee2 0x150401584a517a5 0x22a42db8c990a8e))) (q (q (w 0x22d445f88bd10d6 0x21fa015ca9b1182 0x5b419b88a9019e 0x22c0128094826f) (w 0x1b5c098802b026e 0xa0c02b8a9b009e 0x1d1c03b855f0172 0x1dc404b87350c8a)) (q (w 0x157c0428f470c96 0x2e41418057009e 0x1cd4322874700ee 0xae3258771012e) (w 0x11f46058bb90f9d 0x5c446589f50b02 0x22a464c888d02da 0x1b5c54d81f50b6e)))) (q (q (q (w 0x22ea098c4ff0fe2 0x6f401281311df6 0x1cd4322802b0fee 0x90c1418057012e) (w 0x2142af87470172 0x1dc3258771009e 0x46c0218f0e804b 0x22f443e80cf19f6)) (q (w 0xae36b892d1306 0x21fc23f8bdf18b1 0x1adc15280cf0b86 0x5b41e78923057e) (w 0x22544468fd8812f 0x22fc43585b7019e 0x1b5c04b88c1116a 0xdd419d8a9b0056))) (q (q (w 0x252015cb8d0486 0x1a7c2ce86450852 0x186433b81bf0292 0xdd43b882bb0056) (w 0x2582015cb8d0506 0xac012408b8116 0x22da015c04f0c96 0x25600881dd110a)) (q (w 0x216c43c806d08d5 0x17da04ac0951172 0x103c0098e3b0aa6 0x25458b810b07fe) (w 0x1afc36684d90602 0x1f0442b8f330d4e 0x189432985251e5a 0x1dc402782bb0056))))) (q (q (q (q (w 0xdd41b9833b00ee 0x192c0128b8d0506 0x15c329828c8057 0xac18486310f4a) (w 0xaec0128b8d0506 0x1dc3258771009e 0x22a45ce8e72804b 0x15e2a281f68057)) (q (w 0x1de7d68e6f0911 0x3bba04ac611168d 0x16e418686290d22 0x174c4a48000812f) (w 0x16e42f8815d0d16 0x2e601c80410c22 0x17c401c80970c45 0x62098c6110b72))) (q (q (w 0x103c1fc413794ca 0x195c32a8221026e 0x19d453386e10262 0x4c630885b90be2) (w 0x70c671805f1f89 0x1041a686e10262 0x3292098c0b90072 0xa432280010dee)) (q (w 0x16e40ae813119c2 0x188a098c0390082 0x4c415a82210cae 0x17c404b8a670172) (w 0x25401c86110b72 0x25e7a4821e812b 0x25a204ac0951f31 0x145401c80950292)))) (q (q (q (w 0x3e5a05ccfc912ae 0xe404a80b91b86 0x1c4c4f540959f92 0x2567cc80951f92) (w 0x2c1a05cc6b31949 0xd443ea4095812a 0x65605c82c28263 0x2d0a0decad305a9)) (q (w 0x192c48c41bf8762 0x77662a80408387 0x382a0fbc6d9129d 0x5760ae86730d8a) (w 0x35ca10ec61f1f91 0x256a120c5570ad2 0x293428f8519066a 0x96e7e48f990c2e))) (q (q (w 0x2d8c6bc84590ead 0x1bdc7d6816d16f6 0x253a12ec0410db6 0x1bc44f6825d0a3e) (w 0x96c1b080950bb6 0x3f245268cd50616 0x96e7cc8617160e 0x2aa412d821d1fc9)) (q (w 0x8745998422843b 0x3e6466a8b070c2e 0x10bc2ce421d9f92 0x1ddc485425b8cea) (w 0x97628f8f99043a 0x256c583843f1659 0x3e6410e87690a3e 0x21dc06e8bce84bf))))))) (q (q (q (q (q (q (w 0x7c45a181bd04d7 0x2e0c43b82af060e 0x256c12f894b0af2 0x3f2458385190a3e) (w 0x6f67cc821d0ed2 0x32c3c8848d0809 0x10c2d9425f81a2 0x217c12f811b022a)) (q (w 0x197c54c8399071e 0x252c4a98921129e 0x256c1a681f70dee 0x8743b480950a32) (w 0x6f4020825d1f32 0x8743af8aa90a3e 0x36c16c40959f32 0x15c41c341bd8566))) (q (q (w 0x371c022811883ef 0x23b44ec839105ca 0x32c15080fb05ba 0x2540e789eb01a2) (w 0xd3469a421d8bb6 0x3ec10e811484bb 0x1c7cc421d812a 0x39da12fc0410626)) (q (w 0x87412f42898716 0x1c245421d9552 0x1684554821d062a 0xb8c15382e6843b) (w 0x74212fc2dd11da 0xd5c1ec41d18542 0xa3616082dd11da 0xa9e36c8a7f1949)))) (q (q (q (w 0x21e2155c56710f1 0x257a176c90d06a6 0x57455442f3943a 0x57604a8389072a) (w 0x252a17acbe31565 0x256c28c83039a56 0x1c6268aa90a3e 0x10404a86e10626)) (q (w 0x99c7ce4007960e 0xe2413683cb10b2 0x2aa433984230ebe 0x2c1c16e88ed1a56) (w 0x252c4a98617012a 0x288457a426d8a32 0x2aa2185c6170ce6 0x216426c830b1dc2))) (q (q (w 0x256c530815d1576 0x14644a580fb04da 0x185c5838095116e 0xebc4f68f99000e) (w 0xd82003c51f0de2 0x6e00382bb0036 0x27b209bc2b9026d 0xb041a6815d875e)) (q (w 0x2c6c36d82a10de2 0x254003816d0036 0xae67de850684db 0x22dc10e8d2b02b9) (w 0x1bc41368361129a 0x2c6c28f8521012a 0x19a45bd426d8036 0x253c45b8ceb043a))))) (q (q (q (q (w 0x2c6c28f8521129a 0x147c4a5826d0036 0x664172421d8a32 0xa84185c4371642) (w 0x2541b080fb000e 0xc56136851f129e 0xc5401481650589 0x6c58d86db0542)) (q (w 0x147c4a78095000e 0xa34172431584da 0x2c6c0b286db0542 0xd8407d821d0036) (w 0x32c28f8953012a 0x6e003831501a2 0x253c00d830b0051 0x1c150836101f6))) (q (q (w 0x1e136851f012a 0x1c7200dc1991b05 0x32c08a40298db6 0xd5c754871c812b) (w 0xc4c020421d8db6 0xa361ca8a9884db 0x102185c38b0891 0x1bd4565431386da)) (q (w 0xc863a586a3062b 0xcd60a782991a85 0x22e219bc81b0081 0x2d943e943478a26) (w 0xdb632b882886bf 0x89a1b7c6191a7d 0x2dd442f42278b02 0xe1e2bd80b286e7)))) (q (q (q (w 0x231a1d6c3930c29 0x38402043b18a3e 0x19ec69c874c81c3 0xace159804087a3) (w 0x254a1e9c6470e49 0x1eb21ecc9a30022 0x33c7f143dd8ee2 0x32941128e6c87f3)) (q (w 0xd2436b822f079a 0x7f41678200845f 0xdde1bb80408807 0x1020bdc17b0081) (w 0xb5c02042d385a6 0xbfe17f804085af 0x10216ac2d50081 0xdac0204307860e))) (q (q (w 0xb6616c804086d7 0x39216dc2db0081 0x37402040e58576 0x35e06b804081bb) (w 0x10206dc0db0081 0xb3c02040e381c6 0xc3e1878040859f 0x1020c0c1810081)) (q (w 0xabc0204305860a 0xac61588040855f 0x1021b2c3650081 0x62402041838306) (w 0x6360c680408313 0xc6218ec2bb0639 0xaec18b43198576 0x63e15d818e862f)))))) (q (q (q (q (q (w 0xe020cbc2bb032d 0xb4402043818576 0xdee1bd804085a3 0x1021bcc3790081) (w 0x2b4c020440d958a 0x108e5268040881f 0x10221bcb0b0081 0x2c0c020443d95ae)) (q (w 0x112653b8040887f 0xe12235cb770081 0x323402043858576 0x24e049804088fb) (w 0x102244cc2d0081 0x3194020448b93ee 0x14566178040895b 0x1020f8c1f10081))) (q (q (w 0x285c020454d9136 0x157e15d8d0a8ab3 0x1022b4cd6d0081 0x346c020456b9ac6) (w 0x166e51380408b07 0x1022d7cb1f0081 0x2dc402045d39bee 0xeee1dd80408be3)) (q (w 0x1022fbceb70081 0x2d5c02046119d4a 0x185e74280408c2b 0x10230fce650081) (w 0x3d7402046239e36 0x95e12b80408c53 0x102326cbf30081 0xb240204125824a)))) (q (q (q (w 0x197e7d380408593 0x522220c4410081 0xaec5eb41498576 0x19be53e80408ccf) (w 0x10233ac2bb1e2d 0x28640204035806a 0x1a2e15d8d668d0b 0x102348ca890081)) (q (w 0xaec25540c38186 0xcce15d83328957 0x52165c2cb0081 0xe402040158576) (w 0x10d621a80408073 0x2d8235dca550081 0x13f402042bb8576 0xce019804089fb))) (q (q (w 0x1020dec1bd0081 0x4ec02042498492 0x9ae13580408277 0x102163c2c70081) (w 0x1274020407180e2 0x1af650e8040893b 0x102179c2f30081 0x1c9c47940418806)) (q (w 0x256400389508807 0x156e2ad89628dc3 0x3a2a2eac5b90ba9 0x5aa1edcb2707b6) (w 0x2b1c161416b81a2 0xb62375c33b06ea 0xd9416c46f98676 0xd0409843658562))))) (q (q (q (q (w 0x69c0108b048263 0xd0615082e5058a 0x1c162998483126d 0x3e32095c12b0429) (w 0x1f3c2468ab316ca 0x3eb449e838f10be 0x3e32384c3c9069e 0x24fc24747118192)) (q (w 0x1b6c0ca47118e22 0x35c418f850a832b 0x6843ae8de2863f 0x1c96529894a8e43) (w 0x25745f485510f4d 0x25440a48a530ff2 0x1cbe1148abc8e4f 0x187c232836312b9))) (q (q (w 0x25321b1c94b12ae 0x3cc1d38db71cba 0x187c092895d0712 0x4963b887f9052a) (w 0x774232c5171299 0x1fe43a38a530e4a 0x15bc6bb894a8ebb 0x19a466287510dce)) (q (w 0x207c4a881a10c02 0x1dc43ae895d0ab2 0x22dc3fc8747129e 0x133c19a4125824a) (w 0x1c1c2c9874a866b 0xe9c23246018dce 0x36fc40647478e4a 0x1d86068875d9566)))) (q (q (q (w 0x1446478851111e5 0xb923bbc03903b9 0x1742081c19f0206 0x67e20386550c4a) (w 0x19441a6816f1219 0x93439e896f12d2 0x258c6fe8837049e 0x8c0228bc50f26)) (q (w 0x24944b281df151a 0x11c415182a50d66 0x11fc51788f3057e 0x5b46f286b70b8a) (w 0x22e47dc86d70c1a 0xa543b287f28047 0x8ee11d818e808b 0xd341a582ab12d9))) (q (q (w 0xaae240864e854b 0xd3436d871f194a 0x11c622c8a10880f 0x193e31581830bb1) (w 0x19463b2828307cd 0x1a7a38fc30b1d05 0x25a239ecaf10466 0x1bc430585b10ab6)) (q (w 0x944542455b9172 0x5b4155424f849e 0xaae1048d790c66 0xd0e1a1835514b5) (w 0xd5642786eb12d9 0xd41f3817b1381 0xa543b2830f0e32 0x28bc0608e72806b)))))))) (q (q (q (q (q (q (q (w 0x16dc30386d50b86 0x320c25180a08183 0x1f7c40382770bce 0x211c05587910f26) (w 0x1e403d807510b6 0x5c40b981fd00c6 0x18c401a80c102ca 0x27940cc81a70352)) (q (w 0x249430385b7111e 0x243414a81cf11e6 0x19cc4b1867b0cd2 0xa841aa403592d2) (w 0x155427388a48143 0x252c29280c708a6 0x277c43c80f3022a 0x1d940508a5112da))) (q (q (w 0x23cc15086d712d2 0xa0437d82208183 0xd44b080c1061e 0xa5433c86730cf6) (w 0x190a01ac969121a 0x195c25e895f1382 0x189c34f86a50f32 0x3064b48765052a)) (q (w 0x187c14a8631156d 0x31c20141738eca 0x5cc0bd836b05b6 0x3060608969061e) (w 0x5ce318880f0d49 0x5ca0d3c56f101d 0xa8424387510ade 0xd43cc895f0182)))) (q (q (q (w 0x25a44868765052a 0xe14050403591e6 0xfb41f3814f0dd6 0x23cc37886d70632) (w 0x168431282f28143 0x32c29f87608183 0x1bac10a84bf12da 0x24944b280a110b6)) (q (w 0xc641f386d71172 0x16a406082a10de2 0x1d943a8856f0b56 0x28647988b9013e) (w 0x121c32b82a10d79 0x23cc35180a11382 0x2a2050c7650d4a 0x2aec42d81550f02))) (q (q (w 0x1d4445780f30922 0x1d9447986a31172 0x170a050c0a112be 0x3cc12f89610a56) (w 0x88c32b86ad0d6e 0x2841c489c1090e 0x181445c88f312ca 0x1d9435186450d4a)) (q (w 0x257c26888ae8143 0xbca060c751034e 0x216c26d8d230ef6 0xe241da80f31576) (w 0x22e447987650182 0x32ec37f89628183 0x2820aac8b911e6 0x378a050c1550182))))) (q (q (q (q (w 0x258c2ad81a101e6 0x28433486730cf6 0x243447980351172 0x1554666403592d2) (w 0x252c205852508a6 0x1d9410a80c7158e 0x25b438688788143 0x1d9452887f70183)) (q (w 0x2e3459380c082ab 0x2840aa885a82e7 0x182c0af40a182e6 0x75401141559172) (w 0x5543fb8ac70236 0x5cc050896116e6 0x19cc4b185af0c16 0xecc3b286690cf2))) (q (q (w 0x2aea011c8b90dd2 0x12fc29f806d0e72 0x4842d585a910b6 0x5cc38688790fee) (w 0x1d9449289650b5e 0x1b4c45c86e90766 0x15bc4b686f502de 0x8c3a88cc50e9a)) (q (w 0x8e37483b30eca 0x5cc19c85390b2d 0xad42d78b950cf2 0x303465d828f0f1e) (w 0x1ba41d987650046 0x110c4a5402392be 0x8542d480c702be 0x28645c860b10b6)))) (q (q (q (w 0x2cd419d8a7907b5 0xecc3b287f7034e 0x5562b78b2d10f2 0x257c0aa80a1009d) (w 0x1b1c67e856f0506 0x8c33d874d0dea 0xecc4b48765010a 0x258a050c6d30dd2)) (q (w 0x32cc4b680a102de 0x1d9401182170cf6 0xd4486808512d2 0x19ec5c784ec8047) (w 0x8c02285f702e6 0x2141d986e912be 0x25a44868765006a 0x8c188896a8047))) (q (q (w 0xf2011c969121a 0xd60c585d7047e 0x1c7201ec2a51219 0x194c19740458d66) (w 0xa6a050c56d1ede 0xc2474c84130cce 0xa542058e630c4a 0x11842b1843282ab)) (q (w 0xff4263881482bf 0x102c274831b0abe 0x85446341738c4a 0x3845a841a790c6) (w 0x9de4d0802283ab 0x85442d857910cd 0x27a42d5827714ba 0x85446442778dae)))))) (q (q (q (q (q (w 0x31c13b88650503 0x189420584e7114a 0x12f426c85ad0a7a 0x8ec2e842778a26) (w 0x9dc2668f6f14c6 0x131c26786250816 0x396c1fe83368477 0x133c26680170032)) (q (w 0x8544354277898e 0xa0c2a482808507 0x333406380e11b42 0x16b429e823b04ee) (w 0x8ee26c84bd0816 0x1b42a9846d1149 0x22e4229885b0d96 0x8ec32980110ba2))) (q (q (w 0x136428986250816 0x1e0a11dc4c7099e 0x1a347294277897a 0x35343b287510b46) (w 0xa0673184bd1382 0xa04141c915070d 0x31c22142818046 0xd344f4829b904a)) (q (w 0x102c3128281054b 0x60c0b286d30a26 0x9de13b80010476 0xafa140c40b0549) (w 0x35343a5429b8536 0x1b1434686950346 0x9dc7728a630bb2 0x144c20584bd0c4a)))) (q (q (q (w 0x159c2a980a08347 0x193c0f285d08143 0x189420586531c76 0x7942bd896c83cb) (w 0x12f42d685ab0a7a 0x68e28981a30476 0x79627484e70635 0x225c51781b711e9)) (q (w 0x2964101841302ca 0x18944f4890f052a 0x155443d423b8da6 0x9de06380cf114a) (w 0x329c11583450681 0x3ec0d68d35145e 0x8ec487830911ea 0x102c2de827713d2))) (q (q (w 0x37644ba844b0c4a 0x4d44be86d3039e 0x131c0f281a312be 0xa9628d8513099e) (w 0xc140cc8aef11e9 0x243c34c820303fa 0xa940c186110c9e 0x257c22586250816)) (q (w 0x131c0f281a30a26 0x23d2152c51b099e 0x243c07d82f3809e 0xc4603683bd0232) (w 0xc440eac1d510f5 0x136442e8dd912be 0x22ec289813512fa 0x133c26381e50346))))) (q (q (q (q (w 0x9dc08d43118a36 0x376445d806d0622 0x7940d184d910ba 0xc4628d84cf098e) (w 0xcbe2aa80d91149 0x59447a83090405 0x243c14a8af71d66 0x1894205827713d2)) (q (w 0xce628d851312be 0x36c0de86450091 0x102c19c81830c9e 0x144c09a897d0da6) (w 0xa94197887b0896 0x7940d18dd90622 0x12628d84cf098e 0x7f447a8165145d))) (q (q (w 0x113c11d80610612 0x229406f889700ea 0xa540248555065e 0x189413b89e9121e) (w 0x144c09a897d0da6 0x1c720d1c51b0816 0x2bdc3598165197a 0x68c43d835913be)) (q (w 0x25f436986250816 0x68e28d8513026a 0x243c02082671619 0x1d4227861100c2) (w 0x22942e980db112e 0x10628d86250816 0x13ec030c6f90d51 0x25f402480410a7a)))) (q (q (q (w 0x191428d8513026a 0x298c366840b0c9e 0x75431281a30306 0x243a020c51b0346) (w 0x1854746830f075a 0x25d449485bd01c2 0x146c289813512fa 0x1d47a641a38816)) (q (w 0x36c11dc46903ab 0x68c0c388a50ba6 0x102c0c18df51bb2 0x144c09a80490c4a) (w 0xa20d1c0410a36 0xa64be897f0dee 0xa540148765040d 0x21ec1ac80b7121e))) (q (q (w 0x25f44af86250b7a 0x73c28d8513026a 0x37c06c84688053 0x189402481d50052) (w 0x1d9435240298816 0x39ac05bc90f052a 0x14f4714897f0cf2 0x37643228029114a)) (q (w 0x18942058df50bb2 0x144c09a897d0092 0xa628d81a30082 0x189433c8281016d) (w 0x4d44be86d30092 0x59428d81a30a26 0x1f2435040b78052 0x229429e8e290c8a))))))) (q (q (q (q (q (q (w 0x243c43d829501b2 0x257c4bf828115ee 0x144c09a897d0da6 0x11a40b2851b0346) (w 0x102c312804903aa 0x2de05b8029030a 0x75614a87650a49 0x27e2152c34d0535)) (q (w 0xe7c07d8ab51b76 0x90c2768b9311ea 0x1a84414897f0cd2 0xa94487829503aa) (w 0x158c32a86bf0d9a 0x2dc6ec8475033e 0x1040d1802902ca 0x25d449480490c4a))) (q (q (w 0x144c09a897d12be 0x5cc0c140298a36 0x139c531819f0972 0xa631280290d96) (w 0x37cc282858b12fd 0x12cc4b98bc711ea 0x113c68384190962 0xaec0cf831b006a)) (q (w 0x13a427384f50abe 0x1b0436384dd0d96 0x257c02486250816 0x146c01488bb0a26) (w 0x1d945ca88f4806b 0x38a44b9897f178e 0x113c29e84b1084a 0x63c01b802f114a)))) (q (q (q (w 0x189420586450cae 0xa9448788bb0092 0x25f401a802902ca 0x146c289895f026a) (w 0x6641f082f88083 0x12cc2f686a10d3a 0xbc74c844f0832 0x16d436686bf1bda)) (q (w 0x2de312840b0ba2 0x19a433c8db512fd 0x23d405b818f1bae 0x39544b98f59178e) (w 0x124312840b0082 0x594152890f1176 0x4d44be80350052 0x10628d851312be))) (q (q (w 0xccc2b28af710f5 0x4d44be80490816 0x2de28d80290a26 0x63c10b828f06d9) (w 0x21ec2aa88a501be 0x243c024862515ee 0x25f401a8029054a 0x2dc6ec8513026a)) (q (w 0x68e020851b02ca 0x14d471485c712fd 0xdc452853d0a66 0x39542088645031e) (w 0x10405b8dd90346 0x102c0b282a5121e 0xa4289813512fa 0x257a020c0350a36))))) (q (q (q (q (w 0x144c01a82771342 0x14c18040b78a36 0x109c02ac44f00aa 0x3a6406f80d9112e) (w 0x21ec29e890f114a 0x1bdc3b68e29194a 0x1b3477280350092 0x176432b864514c6)) (q (w 0x2f1c47a86250816 0x22ec7e0897312be 0x144c09a897d0052 0x37d428d80b71bb2) (w 0x3b7422740358082 0x19e451f87550962 0x2dc6ec803512fe 0x1b1432b8bc711ea))) (q (q (w 0x37d453185d912e6 0x102c0208ee51f82 0x144c4af80490c4a 0xd628d80291176) (w 0x1b14383819f1bb1 0x144c76e895e8083 0x17c3d040b78a36 0x160c362841680bf)) (q (w 0x19e4277811d0eaa 0x106402f84331962 0x25cc7ac80b7089e 0x102c01c82af147e) (w 0x1b4c4af80490c4a 0xa4289813512fa 0x25ca05bc0350a36 0x3d5420c84251392)))) (q (q (q (w 0x22ec02486250816 0x2dc47a80fb0052 0x47628d851312be 0x19a42b78acd05cd) (w 0x3d640d08de31aee 0x68e07d88bb12e6 0x7941fd82b30da1 0x158c44e8e2f0c46)) (q (w 0x47402081a30b72 0x257c31280b711ea 0xd4014851b0a26 0x195c0c485d88083) (w 0x272477681da816f 0x25cc7ac80fb0342 0x1ba4372816511ea 0x257c02480411dca))) (q (q (w 0x146c01488bb0a26 0x102c3128035016e 0x243c75f82f28083 0x31c070887b06a6) (w 0x38a438e853d114a 0x1afc36085d10c8a 0x1b4c4af86250816 0x1044bf86f7006a)) (q (w 0x146c289813512fa 0x257c0278f60823b 0x1044bf80350a26 0x3d6439041a38a36) (w 0x90e07d88bb12e6 0x88444b81c11d75 0xb24452870b01b6 0x37640f28e290a7a)))))) (q (q (q (q (q (w 0x395468386230c8a 0x90c2dc8fc10ac6 0x25fc08e81a311ea 0xa401a80b70082) (w 0x102c4af813512fa 0xa628d85130c4a 0x2c7420a4035874e 0x15e407d8d77154a)) (q (w 0x25b40f3803c8083 0x1060688040823b 0x68e07d860b0e41 0xb9435c850319e9) (w 0x23020e0c0fb1aee 0x7041c3898f0342 0x265c79f80708487 0x3ec12188c90b4e))) (q (q (w 0xa402486250816 0x6640e040718022 0x1c47e080011c3a 0xd402486250816) (w 0x1a7425a80a080e3 0x269450987591aaa 0x146c312840b0ca6 0x1fe35f807e8143)) (q (w 0x8c05083ad12d9 0x1c40e0c96512de 0xb7447680490a26 0x144c0e04071806a) (w 0xd416e88ed0092 0x31c29e8dbc806b 0x102c08385a9022a 0x70601480350af6)))) (q (q (q (w 0x22920b9c4e702e5 0xa451780c71fa2 0x298c0c1817302ca 0x67c03884b90c4a) (w 0x2baa01ac0350382 0x14dc2c48a150702 0x28fc38385550a66 0x26d41c3896e80e3)) (q (w 0xa42898dd513ea 0x33fc01141c18dae 0xa428981c10487 0x79a0e0c3c10a7a) (w 0x12431281c10ca6 0x47456382be8383 0x38ec008856702ca 0x1894205870f0ca6))) (q (q (w 0x113a08ec0490a26 0x1a740f7827f138a 0x23aa0f3c77d0d4e 0xbe20f7c903054a) (w 0x3b1a0e3c1c703da 0x16a424c8c4900ca 0x21542d681191046 0x11d42b280c103ee)) (q (w 0x1a8407486791ede 0x28fc03881c708aa 0x5946ea81e703de 0x39542ec86bf0d9a) (w 0x146c28986250ba2 0x13cc29e80350092 0x35ac2058e630dae 0x147c0e08029023a))))) (q (q (q (q (w 0x79e67f896c838f 0x9de29e86f50e36 0xa9672d82a50415 0xa942aa892710e1) (w 0xb0416280cf0476 0x172c53586d1053e 0x13cc0b281ef04ee 0x191432a8185006a)) (q (w 0x1b5c08e81c1038e 0x189428980490052 0x2b544b6423b8816 0x1ba40008e2904ef) (w 0xd428981ef0476 0xa408e84f30a7a 0x5940e386450382 0x19e45728df283df))) (q (q (w 0x1b1429e80711ede 0x8ee29e85131b4a 0x8ec4818e6b11d5 0x191432a81ef14c6) (w 0x398c0e0811d038e 0xd401486250816 0x23ec1c3411d8a7a 0x2fc29e82428383)) (q (w 0x79c29e8e291cd6 0x1764322853d0a26 0xa4312840b1c76 0x2fc5748000817f) (w 0x2c8c17d41c78052 0x16243aa831d0d92 0x1c400984b30962 0x57c0e38a3f0dd2)))) (q (q (q (w 0x63c007802f089e 0x12428986250816 0x1c608e80bf0a3e 0x1d943a1831d1c65) (w 0xe243f0808682bf 0x14c09c83fe810f 0x21c719830107c6 0x1a1c3be844f030e)) (q (w 0x1b340af8001138a 0x174435386690d7e 0x8c46eb82370bea 0x85c20886571bda) (w 0x144c312840b00e2 0x14f401480490a36 0x47405f868b0a3e 0x21e45638d3a80e3))) (q (q (w 0x2842b380250e56 0x12428980710022 0x240a038c0bf02ca 0x23cc47d8011070e) (w 0xa42898071010f 0x2b544824071806a 0xd4014851311e6 0x35fc62940bf8a7a)) (q (w 0x38a4322869d0cd2 0x47629e82770a7a 0x191409cc33b0d51 0x44da85d90912) (w 0x4763be853d023a 0x40c3c965044d 0x47471d80110e56 0x2fc02785691ad6))))))))) (q (q (q (q (q (q (q (q (w 0x12428d851f0a26 0x189403884fb0052 0x200c41340bf8816 0x19a42f485e7033a) (w 0x19ba08ec5b500fe 0x15bc08e85d1062a 0x1b4c2d685a90932 0x8c4b689630c16)) (q (w 0x28fc67f80391172 0x28427d8569016e 0x13cc03880bf0092 0x189428980290a7a) (w 0x70448140718816 0x144c47980490142 0x2fc014803500e2 0xd4289808680e3))) (q (q (w 0x19e403f40358052 0x57c35340879962 0x176436682311bae 0x398c20886570ba2) (w 0x147c312840b042e 0x2fe01a86e90092 0x113a02ac05f00a9 0x6c403a826500b6)) (q (w 0x8840c7867b04fe 0x15436682b514c6 0x1ba402486250816 0x17e01a80bf147e) (w 0x78c227808d0601 0x102c0c78a3d03e6 0x28fc37480490c4a 0x17c4ed8035017e)))) (q (q (q (w 0x21c219408d8a26 0x7243b28c56810f 0x21c22781eb063a 0x1b143668f630602) (w 0x17c4ed808d14c6 0x147c28986250816 0x2fc51f86e90092 0x21c227405f806a)) (q (w 0x3c01b802d14c6 0x144c312840b00be 0xd405f8a3f0092 0x17c2dc809680bf) (w 0x13d401a8625017e 0x1b5c6ce82c480bf 0x2360608419010f 0x25e22780630235))) (q (q (w 0x31c02480d9011a 0x432981650a26 0x102c2e8802900be 0x25a046c62514c6) (w 0x31c024808d07f6 0x189453180370816 0xa04462890c811b 0x113c20c808712da)) (q (w 0x63c04681b700ea 0xdc00086530cae 0x102c53185d102ca 0xd401480490c4a) (w 0x17c27a80c70dae 0xe2470440878a26 0x25b406c884700aa 0xd402486250182))))) (q (q (q (q (w 0x13dc01b86cd0d7e 0x144c02f80290002 0x172c038840b02ca 0x11540c7408d810e) (w 0x19a41c480e91bae 0x15e439d873f13aa 0x189416286b3011a 0x31c36b80350092)) (q (w 0x401b8165010e 0x2dea046c02900be 0x21fc714859f00ae 0x25e38686331116) (w 0x15e45f2852f0eb9 0x268c4da89971112 0x10cc6338495012e 0x37c22780c10832))) (q (q (w 0x31c007801d005a 0x36fc7fb85aa817f 0x14ec5f2811b0fc6 0x270c6fd411d8af2) (w 0x3641ff80550712 0x15e4297811d1112 0x25b44d189b5132e 0x47636686bf018e)) (q (w 0xe2474c8e09123d 0x36404b80c082bf 0x27a40af805507fe 0x195c6b580bf023a) (w 0x23471d85d90c8a 0x21c35f86cd0b72 0x189420580c700be 0xd401480490a26)))) (q (q (q (w 0x17bc3ea405f8dae 0x15141ab845f00ae 0x38a40f4860b0a7e 0x25b44b188b90c66) (w 0x46b58a8112ca 0x106465884b31be6 0x341c007802f089e 0x19143298657092a)) (q (w 0x13740f28173030a 0x17440cf86c10d8e 0x17c6de88a514c6 0x12428986250816) (w 0x17e01a80710052 0x2224043c12b0e11 0x268c464891d10ca 0x19a45c985a912da))) (q (q (w 0x2240ad84bb065a 0x35fc2cc807300a2 0xe2451f844f0002 0xff402a84271ad6) (w 0x1b0427481e50ca6 0x298c2e8819f0c46 0x36f44528ccd0ad2 0x1c401480490a36)) (q (w 0x13c2058625016e 0x144c01a805f055e 0x1ba451f805480a3 0x4ec48e8da9136a) (w 0x2dc024851312da 0xabc027840b0c4a 0x226028803500be 0x38ec2e882d11e9d)))))) (q (q (q (q (q (w 0x1c4312840b0ca6 0x2038c05100be 0x2361c48a3f1c12 0x15e42be835101ed) (w 0x220443f887109f2 0x14fc2a4854505da 0x191437b8e2903d2 0x1afc37485d10002)) (q (w 0x25c56082fe812f 0x189405b82cf011a 0x31c28980390816 0xa46b5805101c2) (w 0x22401a805f009e 0x2cb4445408d80e2 0xe2451f8d7f1376 0x3b9453183ff00aa))) (q (q (w 0x38c0388089011a 0xabc02880e101b6 0xa401a805f016e 0x144c312840b0092) (w 0xd670489b28053 0x25ec02a8389147e 0x102c77280b70a36 0x1b3428f85130052)) (q (w 0xd2024c62514c6 0xe2447e891b1382 0x189405b851b12f6 0x147c4b589010816) (w 0x184201ac0290a26 0x53c2d2405180ea 0x113c02d80a5014e 0x1b0c431829900e6)))) (q (q (q (w 0x144c4b58051118e 0x3c312840b0bb2 0x146014851f1202 0x240402888fd13d9) (w 0x25ac28d897b0092 0x126289851f0052 0xcdc4a081390379 0x38c03040518d96)) (q (w 0x176432286cd00a2 0xa44bd8049066e 0x1b2c205851b0a3e 0x26ca024c62514c6) (w 0x28dc4d9405195aa 0x3b9401a874d00b7 0x12f4362851312d6 0x25ec2ec86950d1a))) (q (q (w 0x12428d851f0052 0xd6205862514c6 0xd402d8a3f0e99 0x12425e868d0d2a) (w 0x3b9453185d90d8a 0xa44b5851b12f6 0x189405b85130a3e 0x31c0d340358816)) (q (w 0x1241be88a48093 0x136426784c703ca 0xa428d897b097a 0x12601a81830a3e) (w 0x25ac28d8fd112f5 0x25aa02dc5130a3e 0xa44bd851319fe 0x26ca02fc51b0a3e))))) (q (q (q (q (w 0x250402a8a3f16fa 0x38445286c109d2 0x25ec02f8549110e 0x12402d82af0a36) (w 0x63428f851312d6 0x189401480b7006a 0x1e3c352405b8816 0x26cc374876516aa)) (q (w 0x30c31e888707de 0x189402d891b0656 0xd40c1851b12f6 0xa44b58039055e) (w 0xd6024851f0a26 0x25ec289857b12d5 0x12628f80290a36 0x16a429e84c51149))) (q (q (w 0x2cb444380e101f6 0x25ac01a89010092 0xa428d897b0a26 0xb4439940358a3e) (w 0x2840284049914a 0x14f402dcde7098e 0x174436286cb0092 0xd44d886531c76)) (q (w 0x146c4bd86250816 0x144c28f802912d6 0x146c02d897a806b 0x144c28f802912d6) (w 0x191473540498a7a 0x1d342998ece80b7 0x1444e087650b46 0x1b1432b805b1236)))) (q (q (q (w 0x3b946fa8a630bb2 0x146c4bd86250816 0x26c429e851312d6 0xd428f80290092) (w 0x14629e805080b7 0x393c1c489d91201 0x1afc36287050e9e 0x8c42e886a7040e)) (q (w 0x1443b2840b0cae 0x144c4b5803500b6 0x147c014851b12f6 0x3a04443405f8c4a) (w 0x46a038c55500c3 0x231c14c80739f0a 0x15b406781d50a4a 0x14c2044c765110e))) (q (q (w 0x2242b289370cf2 0x1d9402f89c100e2 0x25ac28d897b00a2 0x12429e80350a26) (w 0x2092028c51f0052 0x59402889ed069a 0x14f402489b100b6 0x12601a851f0052)) (q (w 0x22946de819f03c9 0x1c72028c0490816 0xa6c35986cb0396 0x1b6c312840b0582) (w 0x27b401a834d006a 0x13dc2e8405b8052 0x102c02d89b10ca6 0xd428f80290c4a))))))) (q (q (q (q (q (q (w 0x394202dc1650092 0x221a02fc7c10ee2 0xf9c1f6813315ee 0x2402038ce990612) (w 0x31c36d8071141e 0x5942928173114a 0x1894024805f1362 0x398c01a851f0052)) (q (w 0x16c14a81850816 0x25045848dc080e3 0x2402044c309039e 0x221c498808914a6) (w 0x1d944d98579165a 0x25ec0c2829500e2 0x26c4289896b0a36 0x1894024805b00be))) (q (q (w 0x1c628f80290816 0x154039c4d900e5 0xecc1ea83248113 0x23646383190112) (w 0xe241d987531365 0x25c7118900812f 0x294c4d940978712 0x38cc3b289010143)) (q (w 0x24c44a0808d07ce 0x1afc11882170cea 0x25c32b85d10d9a 0x31c0c78411132a) (w 0x1c4463855f114a 0x1894024805f1362 0x25ac01a805b0816 0x23628f80290a26)))) (q (q (q (w 0x72475f83011201 0x25c04680150cce 0x26542e886bf0d9a 0x85c2088657018e) (w 0x25ac2af818f114a 0x16c02f89b10a26 0xd420586250092 0xa428f8071118e)) (q (w 0x168c54089b280bf 0x341c22784191962 0x14436084dd098e 0x62c01788a51b7a) (w 0x16c02f800f006e 0x146c4bd86250816 0x144c28f802912d6 0xc641f3400f8092))) (q (q (w 0x19ec3478055164e 0xde3b2874d0d1a 0x14671380891201 0x1d3471c867b0be9) (w 0x26cc48087651382 0x221c2a48ad51d7e 0x15606380d9016a 0x113c4d987651d0d)) (q (w 0x3942a4802d15aa 0x564b58887002a 0x3c92016c9c1006d 0x26cc2bc80511c4e) (w 0x5406f8941005a 0x31c4ca896b00aa 0x146c4bd8073118e 0x26c47e08ee50a26))))) (q (q (q (q (w 0x195c36686c51c76 0x298c6de80c70bb2 0x1242058625001e 0xa428f88c7006a) (w 0xb61a68194802b 0xd400a803793da 0x147c0148e3b1362 0x36f406385d90c8a)) (q (w 0x102c312800f14c6 0xdc01a40158092 0x147c0148e3b1362 0x36f406385d90c8a) (w 0x102c312800f14c6 0x24c476a40378092 0xc240aa82f90826 0xd4014851f1d32))) (q (q (w 0x298c6de86cd1dca 0x3c2ec86570092 0x5414a86250816 0x5475f8900802b) (w 0xa4289896b006e 0x298c6de80c70a3e 0x1242058625001e 0x224a00ac9ab001f)) (q (w 0x12ba014c48f0192 0x8d201ac893091a 0x15e44fc40378b0a 0x1c043a28eae8093) (w 0x74c5e282c480a3 0x16e183844080ab 0x344202fc3730791 0x15dc05940718ec6)))) (q (q (q (w 0x146c45d8b191182 0x464023879280e7 0x117c07a850b1046 0x14ec2d48dbf0a7e) (w 0x22ec58c88b51182 0xb62039c0730a36 0x15ec03940898312 0x9e2039c51b1176)) (q (w 0x91c3eb8a11097e 0x36fc70d8bd9161e 0x335c1178aa30792 0x1ce0398346811b) (w 0x14fc11482ad08e1 0x329475583cd0a8a 0x1b4c37b834d13ba 0x2962b98e1a812f))) (q (q (w 0xec2059c5811815 0x694542407380e6 0x12c4eb40b5874a 0xf441b4404b950a) (w 0x2de2678659146a 0x28ca039c073116d 0xebc5c340bf8aba 0x30e1e080228183)) (q (w 0x3c2419d8de9148d 0x452072c7a70916 0x19a425b40f79bd2 0x1cc45981a11bc6) (w 0x164407b812506c6 0x3ec3b985610aa2 0x30c00887270bb6 0x39428b8f690182)))))) (q (q (q (q (q (w 0x3da406080c30022 0x146c28b87250a2e 0x30e1ce89d88183 0x39670b879100ed) (w 0x3de48c8aa31359 0x126c3358587094d 0x49630b8072823b 0x46a095c53d0641)) (q (w 0x2f7c072413380d6 0x30407388f28273 0x4c4611827a82ab 0x294404845f00be) (w 0x25ba02fc6f7126a 0x80c03940a58046 0x57e18982da82b7 0x1ca0b9c6cd05a9))) (q (q (w 0x1dc427e41838306 0x6262bd894c830b 0x1ca0c5c1ff00e5 0x1b142e3419594b2) (w 0x37640cec5950cfe 0x2eac2ee861b090a 0x19cc3b286011976 0x143c5a78602833f)) (q (w 0x27441da83b30d8a 0x165421789670b8e 0x6963b286e50ce6 0x18040d288491bb1) (w 0x67e3b28673033e 0xecc47a844d12bd 0x1c1c2e3819f0ade 0x32ec3b280591bb2)))) (q (q (q (w 0x34f46ec40599092 0x1c1c65d8b15166e 0x19cc37280590e9a 0x2a7202cc6190eca) (w 0x17e42fd84190332 0x106400d419f81f6 0x1fc1c48bf105ce 0x1b9433980fb033e)) (q (w 0x1d345168b148037 0x6960b682a6833f 0x69e3b289c107d5 0xf241fc82470005) (w 0x46c08a83cd0086 0x6f6067834b0dae 0x257a0e0c51504d5 0x145c4bf41c78a26))) (q (q (w 0x3a40cc8d528397 0x2fe3b780be83ab 0x23c20f3c70117f5 0x117a0f5c8f30022) (w 0x902014cdf10052 0x149c70d41ef8ace 0x80e289884683ff 0x11bc008851f126d)) (q (w 0x80c41c846308d2 0x11a4231846f1ae6 0x85e31880728407 0x1b82118c0190635) (w 0x18ec2554235827a 0x8ee36d8d78846f 0x95a120c3b50ca1 0x1d8c3b54243801e))))) (q (q (q (q (w 0x99631a84a884af 0x2d4a135c00705bd 0x18dc4f942778daa 0xa0631a883284f7) (w 0x13aa14dc3f117a5 0x1bdc755429f8c0e 0xa9e3ac873c854b 0x20ca08ec41b0239)) (q (w 0x16dc44a42298452 0xb2631780728577 0x1ca143c28700e5 0x5f4039428b8516) (w 0x5ee0bd807282fb 0x1ca13ec27d00e5 0x189c0394295852a 0xb463158072859f))) (q (q (w 0x1ca16fc61b00e5 0xc3403942ed8c42 0xbfe184807285e7 0x1ca180c30f00e5) (w 0x9fc03941e183c2 0x1ee03d807284ff 0x1ca03ac07500e5 0xc1403941818302)) (q (w 0x6c60d88072860b 0x1ca0d9c1b300e5 0x6ec03941b5836a 0x6e60dc80728377) (w 0x1ca0bfc17f00e5 0x7b4039407980f2 0x78e0f1807283db 0x1ca0f9c1f300e5)))) (q (q (q (w 0x9b403941b7836e 0x7ee0fd807284db 0x1ca0fcc1f900e5 0x7f403942018402) (w 0x7160e781c480e7 0x64a0e4c1cf0391 0x73c0c74193839e 0x7f60e7831c831f)) (q (w 0x2520e7c1cf0631 0x14fc5ea409581da 0xc2614a820081db 0x20b2186c1b90bfd) (w 0x2e4500430f8a26 0x1ba45c782f88173 0x71612c81c48623 0x17e2186c6ed0619))) (q (q (w 0xffc422867307f6 0xc5642282df107e 0xb0443986b91941 0x80c41083868633) (w 0x146c44b830f108e 0xc6e36f8b6e8407 0x209a18ec48d01c9 0x1e4455987db0556)) (q (w 0x385c41b892f0196 0xd3436d8035091a 0x9e42a286128557 0x2acc3c987d9104e) (w 0x16cc06880cb155e 0x91c36d834d03fe 0x1b9418a43219532 0x80e101882c862b)))))))) (q (q (q (q (q (q (w 0x16b424c85270135 0xc5618a883e864b 0xca195cb5d05cd 0x85c0ad40338602) (w 0x84162432d852a 0xc3a08bc0d1022e 0x7ce01781f3120e 0x3a62162c2ff0611)) (q (w 0xbfc0c58d7b02fa 0xd2c17481bc82fb 0x250c4d181bd819e 0x1c0c1ba89cc85d3) (w 0xc3e18083e68613 0xcbe145827f0441 0x2d22199c75914d1 0x57a19cc1b905fe))) (q (q (w 0x178c2f9415f81c2 0xd0635a80fb19ea 0x8d21a3c72512b9 0x8d627f81490022) (w 0x8ec161802702ed 0x1eec3e583450546 0x37c06c820286ab 0x16602c890e81bf)) (q (w 0x6ee21681bb0b39 0x65c11082b502f9 0x8040c5828704fa 0x3d0a0bec2ed0372) (w 0xd9c10040fd81fa 0x882143c2f705fa 0xa2c0ad43598362 0xd9e0c1856a86c7)))) (q (q (q (w 0x80218cc16d0631 0x2a321b6c1b905be 0xd147ef43738c1a 0x142424f850686fb) (w 0xe1663b82c08703 0x1c72106c6e90419 0xb246ad439f8d5e 0x1d4143818a8763)) (q (w 0xb2418d4287836e 0xbe411981fa8637 0x140658002876b 0x19240b885c28007) (w 0xaf439140058db6 0x1ad435886ab0b86 0x280c007897882e3 0x1b9c1df42bd929a))) (q (q (w 0x208c04f8786877b 0x94415486711076 0xb3417282e70942 0x7221eac1a11392) (w 0xa3c10687ed00ba 0xf9c1208295181a 0x120c1e8405d8766 0x19640f3872d0892)) (q (w 0x155c4e941c98e02 0x242a0f3c6e70b26 0x29441de8d550aa6 0x82c4d2890a87a3) (w 0x29441de880107a2 0x17617f805c8417 0xef64a882cd11e1 0x23c21e8c43b09e1))))) (q (q (q (q (w 0xe243808e4f1a46 0xf742a98be70ab2 0x27021edc5931146 0xecc3fb43dd82f6) (w 0x85c33981ba87c3 0xf8e0bd81fa8377 0xc4633d81b10621 0xfae16f81b51d75)) (q (w 0x242c06080e711e1 0x39e0b08b948183 0xb3c32b828b0d4d 0x279410d829e82c3) (w 0x183c511421b90d2 0x2c454b82528517 0x54c21540b18ce6 0x5c009820282a7))) (q (q (w 0x2c5426580138032 0x28c416f8295166e 0x197435140178ce6 0x6642f9401989a2) (w 0xa7e04288f084a7 0x1aea1f6c17b0819 0x43618281b7021a 0xde6182837907d9)) (q (w 0x23b41c980f30981 0x72400943ed85ba 0xa5e7f1829687df 0x16a21f8c52914e5) (w 0x248408782eb064a 0x1c7c14e84d6821f 0x8bc1e4838b1cb2 0x222214ec0a3069a)))) (q (q (q (w 0x3d44ce42e985d2 0x4a1fcc6e90e02 0x1d6440081e7016e 0x39a05bc6e70e02) (w 0x3c4400985930aae 0x39e3ac88010666 0x45401080f100dd 0xe120f3c11b057e)) (q (w 0x4640bb8cdd008e 0x3443c88afb13c2 0x1ef43e281e70196 0xe3471e87d30f36) (w 0x21da023c2470dae 0xd341a5895b016e 0x8457d41e79216 0xdf415f81150f9e))) (q (q (w 0x2aca010c6d70236 0x38f40238af31cf2 0x8406580d1008f 0x2a64551822f048e) (w 0x23c4073895b069a 0x254c49081bd10ee 0x256c065829c8043 0x297c0f380b71732)) (q (w 0x6f443b80210542 0x86485892112a6 0xb61be82650059 0x9943de81770171) (w 0x3441178bd91c7a 0x1f6413c8935005a 0xf341e4824706aa 0xb61a6822f0dae)))))) (q (q (q (w 0x6f443b80e712b6 0x2534490895311e2 0xf24112871e816f 0xb041618027079a) (w 0xa8448589530dae 0x8430380b703ce 0x145c4a8890b12ae 0x2de47788f08043)) (q (w 0xda05cc10f1215 0x5de66b8cff08f2 0x25344a5895312a2 0x38f213cc02103cf) (w 0x31a473783c904e6 0x32c3cb8ab30f22 0x3d44d08aad1046 0x24844a983f9083a))) (q (q (w 0xfb4478429d8eb6 0xa764a9829d057f 0x208c1e480cb008d 0x3d44d0822f1546) (w 0x256c4908953069a 0xeb44a8894b053a 0x24844a9829d12b6 0x84485894b12a2)) (q (w 0x17844a6404784f2 0x254c0c4808c84f3 0x256c1a6894d1242 0x255c485894b04f2) (w 0x8d929e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17047003262),(1,2353021977261412141442458263379972),(2,4612154448320548741165),(3,2040039),(5,164713947643017702001692593162894172143635),(6,1148550411634647255),(7,16175112405),(8,139102516093015),(9,14631420108),(10,136354811519096),(11,77380661380308377942892584),(12,77380144857960215316136109),(13,77077913376038259933241399),(16,631418941203226601753445572648),(17,140202094542912),(18,1144053406526529657),(20,17614238573117501033254939201622056989),(21,802221719743082816760656986121),(22,309521583738548568177154367528),(24,16644759672),(25,76170222711448091618607144),(26,1842020080779960361),(27,477438191860375628),(28,127008962437172),(30,66801047699544089108652085),(31,262462633281675482617090310160),(32,38386973832958183658029077),(34,563013732343971891),(35,631418941092456026284837216296),(36,572017632325853206),(37,34088551882759),(38,1157564208629350464),(39,106115153993780),(40,9408979010907908071607),(42,157908632611511210463520125196092278120452),(43,2576175538225075449395465035399212),(44,9408924972110693793856),(45,1148557009911996468),(46,5192928282312693445347946916143144),(47,2576175541247500678888233892323345),(48,1116978477548625973),(56,1148550411231813822),(57,8560081975006121230376),(58,9195020328),(59,14905541226988472541225),(60,9195003944),(61,9731907624),(62,16643981398),(63,1148548762098712766),(64,9408979023553701355727),(66,123708011634809),(67,2576128491062825981241845587615761),(68,8449455560357066211380),(69,1139536064412590180),(70,5172569110754129442097273202188328),(72,139650796011693),(73,9408979020803646873652),(74,3691421715),(75,314474553374939047715043549237),(76,9408924972660920164535),(77,2535588431865418743148354898239548),(79,3691323399),(80,1144050652847726647),(81,4612230989720119058468),(82,117656200593472),(88,633902378396466153429483135184),(89,8523620411),(90,571987392802971655),(91,954863182399676469),(92,7822284264151601545313),(93,9335160511064878801074),(95,1139543211977056444),(96,139103322144832),(97,47832715681845),(98,5172638443557316751253578446143660),(105,454892702778236933),(107,86321663205428),(109,117107988783156),(110,86321663090740),(111,117108525670534),(112,117108525670452),(113,117107988668468),(114,314468808947969358342756909062),(115,9408979020803177111709),(118,8389402715),(123,1135039060378034224),(126,17613609744134619581452547077712166916),(127,262474421489161483201370308626),(128,47832917008412),(129,30239925542919),(130,8214690355266556165292224770646037),(132,391843407506776071),(134,968374534258720808),(135,64080152691929919859204161),(139,522446697188737029),(142,572025879065714767),(143,69826371108911),(144,4612235521360111845453),(145,8080543201829485658269),(146,1031427681042202664),(147,2535600813079015750836023021830166),(149,348491517859476152316468501292743885037684),(150,77378373745326616365891759),(151,2515281263461055165612601259868188),(152,15089999660526313381934),(153,2751627269),(154,1139533865389334624),(155,9076816011044274528403),(156,21103644626026187005890030216103100434),(157,9298118361792853803060),(158,1139537163924217958),(161,6375858196),(163,572010484829003831),(164,139103723774005),(168,77077913344508114605678737),(169,77379554359468629979152541),(170,1139534415145738326),(172,262463238002875734110222065670),(173,8560118009300698333224),(174,16711090240),(175,7859182271294428389428),(176,9445818459157528158248),(177,1139543210634780829),(179,562979093835259945),(181,522446697188892677),(183,1148550411634352311),(184,309517654655852345189554626581),(185,1022420481855356980),(186,4612140932571314167849),(187,58281029279831),(188,10773348927599370608644),(189,95118829191208),(190,571997214042835696264117919784),(191,125905692565544),(192,90718635196456),(193,125905154768936),(194,9335137974922450829364),(195,7895778474032449994817),(196,123159530168407),(197,8560118003803140194344),(198,125905155432500),(199,774709854475821097),(200,83017289097269),(201,1026915284114505769),(202,8892199939422297325608),(203,1026915284114505781),(206,77077913376038259464462529),(207,5192928283521803781967651052036161),(209,4686017986907825692713),(210,37782916828106973918961705),(211,77077913200374231879483552),(213,262460819745340580137078677510),(214,36573769570976976991485972),(215,10847144912193109417993),(216,100617059360808),(217,96218475716648),(218,127005338427432),(219,100616522227752),(220,127005875298344),(221,1148550411633877032),(222,4464589483686458990621),(223,8523265057949247488175),(224,81922609283100),(225,1966144),(226,860287595594170409),(227,123159597285462),(228,77380661434359820882386996),(229,139652406165600),(231,1116994424627699753),(232,35061247124809994245414953),(234,7932955736241567227927),(238,1026874047126208553),(240,97317987590184),(241,101716034101288),(242,117112150016204),(243,126458871333076),(244,572025880273846332),(245,1139528365683712054),(246,101716705189928),(247,139103053660317),(248,1121500773101920308),(249,64986515060305552884154408),(250,876630),(251,53332421566486),(252,6789194543930004275240),(253,8560118009300832780328),(254,1116998273119723561),(255,563013731606028348),(256,8560118009300832550952),(257,9798992004),(259,9445881516150992003248),(261,9408979020804116897856),(262,9408681751889541693606),(263,468396903785209861),(266,2751627281),(267,16175145000),(268,68725986951197),(269,20937795367649191050651043086161362988),(270,563017027187785773),(271,77077544414123640489361580),(272,12483674284),(275,572015433302425665),(276,269902968788186869195566759985),(278,490925348289355796),(279,563016478237302829),(280,119860929085644),(281,12819341489),(282,1139477233024032821),(283,105561505751093),(285,68723436593188),(286,8523364137141049639047),(288,9408924951217557668015),(289,1148557009375502388),(290,314468810091766577252987641885),(292,990909030103818292),(293,468430992873758767),(295,61026586763311),(297,91812912341014),(298,126458132217952),(299,9408924968811555643564),(301,8892375605649576943782),(302,562985691240636436),(303,32038821863774984626946052),(306,4021840609816753848364),(309,631425591586592153365460287678),(310,136901613223976),(312,563013731270271021),(313,35738154803217),(315,38388007003775639980097581),(317,33551455035463848864268334),(318,106114751782952),(319,132503030849576),(320,32946918338680239438708780),(321,864759854442143808),(322,132503634845841),(323,74357498024312842293927976),(324,68723839295543),(325,77380144857963515462033613),(326,572025876515315765),(329,262474421747429417079835607044),(330,132504104607784),(331,1182079702824743918615802531526479991309238276),(333,3911115110478942609412),(335,1013426477343907894),(338,572025876515356719),(339,631425893670518148126872502461),(341,20771337584978814101182180242961563689),(342,69827377504315),(343,12282388532),(344,12550823988),(345,12013690932),(348,252566065176379990021716885508),(349,66527366520839),(350,1035951067718557792),(351,116560447225921),(354,72846340790326953545629736),(355,9335137989766461972532),(356,136905372803112),(357,74356022284786945529905204),(358,4058752127205888040982),(359,132506789388328),(360,15638241320),(361,846777896962129972),(362,846777896961998900),(363,828760198978109492),(364,846774597487591476),(365,846777896022474804),(367,132506789404712),(368,463906499438460975),(372,9297861642869325439029),(373,954868684588818493),(374,15638257704),(375,8560329705974398378119),(377,136901614297128),(378,14647012066189341933572),(379,855785096552431766),(383,106115288719400),(384,106115287646248),(385,64685353340895792359546935),(386,101717106917416),(387,136901614297140),(388,1153060607526183069),(389,14352044306644888641580),(390,8560329705973257527336),(391,77378373754336014173110312),(392,633902378027301561982795505704),(393,106115556941876),(394,8523053361275547402280),(395,1116998273120780341),(396,287233524912152361977518661673),(397,1148554810351878184),(398,314468809722737119636060708882),(399,70126220505419381507285014),(400,1393940871415209480192124480311017200570138630),(401,463926293466570793),(402,309520072249210135817065340988),(403,468430992873889839),(404,68725987008541),(405,77380660794765648184262678),(406,8892199939422163107880),(407,132503634845736),(408,15034146912),(410,8892253987565024190600),(411,527425932572828993108897931316),(412,9408879915220948369448),(416,463925193283657781),(417,2150098844510410864821969250082820),(419,139652339761207),(423,35737148137501),(428,837770147548946472),(429,35738289086493),(430,15033172054),(431,262463237744553761984366157830),(432,2039894),(433,72846340749789059206938664),(434,842263300809064500),(435,8449437548705657290792),(436,139100905914525),(437,106115557072948),(438,72846303856306410151280680),(439,1085498367583903910),(441,4464566958540355608614),(443,103915459944500),(444,1139511322648936488),(445,139100905775156),(446,563013729055580180),(447,463924093772029993),(448,47834259382294),(449,77078282130749906077515828),(451,68726591070295),(463,563013732344291388),(467,8523620407),(470,563008231967301687),(471,2040001),(472,9335174032860353331240),(474,4990047223805073543605530114949160),(477,77380661434346623454306356),(478,69521056867044042696106006),(479,9408979023553701093565),(482,3837386693622905667631),(483,4685950412570973626390),(487,454896551270432809),(488,1148538315932835990),(489,4612208491515674730556),(490,311997463743345846187895103510),(491,16949421679320322871501563660721078276),(492,68177841971287),(493,77380661434357070627004609),(494,9408708777334387671080),(495,56630687752199),(496,633902378027315074980700725393),(497,70124486732196270561460264),(498,9408956492909435781240),(501,9076883578784056729640),(502,7114072119),(503,633902378470275652669387948084),(504,522471439086608434),(507,544991084745760809),(512,77380144655277889709908113),(514,17614035677213385455411782785823817732),(515,110016861820443816769265708),(516,9445818463007228567728),(518,846777897297674292),(519,103915527053364),(527,1468220762757849094),(528,1468229558850871302),(529,1153058409375260724),(536,3763487110844574400551),(538,596759038729724023150615117876),(539,1148524020133707828),(540,6308945990),(542,828760199582089268),(543,623979815286658157105034461236),(548,139100905914420),(556,69827176439887),(558,14905446628855638204445),(559,15053020595190753755202),(562,14430142560),(563,2150098843603716459575852614696964),(565,9408668240540165390388),(569,16949421679317904687820941075599736836),(571,5838905363),(574,1139516820878950452),(581,1148557007965921332),(582,5838807047),(583,14647106643979600633874),(585,7822122118622097449047),(589,69827377635407),(590,1085494519158644788),(594,468430992672825423),(598,7859141735599918260276),(599,1842008535035191302),(612,7637744768020833730696),(625,16107872342),(626,4362469423),(640,131949717823575),(646,38387195238944507204919318),(648,123707272642614),(654,139103657795686),(658,1153054011127603376),(662,1085494519158989007),(663,56631157776391),(669,6308945939),(678,9408924951217289035828),(680,139103322218702),(689,132506655170765),(698,572008834085085206),(702,572024229798355023),(706,745559),(717,1153060607123234868),(719,4686036011199658041364),(733,15436906723),(735,37782953708079925550268453),(736,3874280177923510427670),(739,9408965510005369061569),(740,9408695262688422813719),(742,76775681921134051743604901),(743,138552894521440),(746,127008962281605),(757,563007134804615245),(760,76473819184913245789143092),(761,30240126844950),(766,1148554810352246968),(768,1153061708313092311),(782,69825095983126),(788,9408979020804250853428),(793,68726724976693),(796,63778855731250),(798,106115288719412),(799,47832446869511),(800,262474118076930293647676858374),(805,1966273),(806,9445872497402972569652),(815,9445872508950931685428),(816,35738289135645),(817,1067421839351357493),(818,1148557009375166637),(831,9408884439714182652111),(832,2109534022582507853443204684857350),(833,8194380714003321626260839476830244),(834,959370087072161844),(836,16912449632),(840,1148524020133584948),(845,17614360195764928077464284904494039061),(865,47832447131665),(871,138851324357924845425471696868562692096004),(880,14228062310),(900,314468809722737119636530470941),(902,563016480384786461),(904,14647831753209508339741),(905,1121528813735911607),(906,9335178533711067709628),(907,14942254549158953459733),(908,106115557081140),(914,117661972291639),(917,1139528366354800704),(919,4280113054993776779309),(931,14228119607),(936,1153061708313116862),(937,69827377684542),(939,4095636594410358423596),(944,17614238570641620622588729482119626758),(947,141304358510688),(955,8523219974117707382825),(959,563016477566214173),(961,8523620432),(962,2068969203677620443952951140073476),(964,1139543211641413806),(965,9408979020802640289975),(966,1148550411634614465),(968,1823994134176776196),(969,1842008532686258180),(970,76473819441645366543835308),(971,19948751844240868136501252),(972,15101247574),(973,3252489),(974,3350793),(980,3318031),(983,3837377666631099293701),(984,3318037),(986,1026884493896384580),(987,3318043),(991,299612623073501708827656118280),(997,1769972931565568044),(998,8707854109071897763973),(999,1783483730447679532),(1000,9408979020804720935127),(1001,1819512527466643500),(1002,1842030525603495980),(1005,14905446628855839596585),(1006,53332622827535),(1009,69825498636367),(1011,53332421566493),(1012,1148557009375428796),(1013,3691397158),(1019,77380144655278989489971345),(1020,139101174472756),(1021,12818325564),(1024,1148557009375387855),(1025,3252551),(1026,3318087),(1029,262470492332655769768214151186),(1030,14610298737421724516418),(1032,855785096552194183),(1033,13503588686185123004494),(1035,53331481567249),(1036,4280108551390592573478),(1039,1148557009375518910),(1041,180229),(1043,14610384320109235150894),(1048,8892109854234201129096),(1056,563017031415865413),(1060,1148550411634450625),(1062,1130524467044843668),(1065,1148550411634622679),(1066,63775231475731),(1071,14905541226988472623148),(1072,83021651435585),(1076,544992186539229222),(1078,15101231224),(1095,544996034964398118),(1102,1148550411634647175),(1103,9445818460806594437293),(1105,9408924967162288283820),(1106,1031445275242807444),(1107,35737819275286),(1108,544994935452770340),(1109,1010196854899879905402200621122),(1110,77078319244940828349309135),(1142,1491011),(1143,47833118335029),(1150,53332152950839),(1156,77380144857966260683284574),(1163,17614238573116594006839822205619388460),(1175,19275956037725488262696618095085256710),(1178,68725986926609),(1179,1117012568181407864),(1182,2751700997),(1194,19647332235249081842475045),(1203,9408924972110560370878),(1211,35062759942494163139207209),(1218,9187564042125862961278),(1224,47831507435527),(1232,712724),(1234,1148557009375371469),(1236,906210194384828244073138995238),(1245,69827377741886),(1246,69827377766455),(1248,140200686117036),(1251,6510272582),(1253,68725987065933),(1255,70126220757660545743331415),(1258,51682885394454),(1259,34088551882774),(1260,47832917008437),(1262,572025879938170940),(1271,1139533859148005463),(1274,8523620444),(1279,1153061709319864508),(1288,262470492037476332793191841836),(1295,53332622893135),(1298,1153061709319733421),(1301,69827377619015),(1303,544965795038658580),(1304,1148550411634614491),(1307,69825498636368),(1311,140200551833772),(1312,68723839320093),(1314,9408979023553701331164),(1315,544968543952085012),(1316,69825498669118),(1320,1148557009375502524),(1321,8523538487),(1327,66524144902149),(1328,141303956013180),(1333,9224480046622218576019),(1334,8523358256),(1335,9445881522749001547998),(1336,1837515932202229766),(1341,522450545815232548),(1345,68723839180817),(1349,9224480046622017282231),(1350,3837377660034230853670),(1352,571992890495377446),(1353,16912449622),(1356,68723839320117),(1360,16711860310),(1361,68723839246384),(1362,572010484829044791),(1364,17047691390),(1365,8117414155484147056661),(1366,712712),(1367,1769950940997263366),(1369,1787965337157812228),(1371,633901471333153050184327233708),(1372,9445818464106941120593),(1373,2751643665),(1375,38387896237738956042018860),(1379,963856087936049173),(1383,19949194611137382822494212),(1386,69825498677335),(1391,69825297104947),(1398,1220630),(1400,9445881522749001547966),(1401,32038969482774016138862596),(1404,35737819324454),(1405,218257487486980),(1407,35738154770449),(1408,67626274054214),(1411,2039904),(1412,9150242661430939549736),(1414,68723839205405),(1415,1751958533525987372),(1417,68177841807427),(1418,9445818464106941358256),(1419,7932955736241568268423),(1421,16913473660),(1425,14362534021),(1427,106115557081245),(1428,1117025213370474616),(1430,68725987065885),(1431,314470321470415540720478142508),(1432,4464566959640202780692),(1435,77077913376038258994585776),(1436,16712016084),(1437,9076870067985173766183),(1439,68723839180841),(1440,9335137974922451017888),(1442,572025880273715260),(1445,138554371768461),(1446,138552693170293),(1452,9445818464106740195504),(1454,1153061699789250623),(1455,463926291520200745),(1457,563017030409134125),(1458,1823994134915096582),(1460,215422725472703844147861176324),(1461,9076874545743393079471),(1468,626470506219255790949660500104),(1469,572025879535558743),(1470,69827377684545),(1471,9150233644881339097129),(1474,4464575992129231691817),(1475,16644841592),(1481,69827377872958),(1482,9445881516150320717996),(1488,8523358268),(1489,35737685065757),(1491,125358553636981),(1497,138553766912117),(1509,1787965339640979460),(1516,8389140539),(1518,454892702778163205),(1519,468430988847120391),(1520,98530332310453589293457414),(1525,119688342092277903713206338),(1530,9076883579334148350118),(1532,4362526758),(1536,69822679752751),(1538,14831853662),(1546,138546250604604),(1547,77380587593332631719485585),(1551,563013731270230075),(1552,136353737015382),(1557,454896551404675113),(1560,468400752277233669),(1562,4575283464424686755886),(1568,8523702366),(1572,32039854998555396720312336),(1573,252559717614711136174987067396),(1576,17047412862),(1577,69827377872990),(1580,342311506240749574),(1583,4280131070491999150116),(1587,5839044627),(1589,9408979020803647135934),(1590,262462330902642123870004674578),(1593,16913195132),(1594,10404369013426366930965),(1600,17614360195764928077450771906454241284),(1603,4280113054993441464356),(1607,69825297129531),(1618,563017030878896181),(1623,141295700901952),(1625,9445881522748464226476),(1629,1148550411634352305),(1633,69827377766429),(1634,9408979023553499766974),(1638,990912328840544404),(1643,6510272592),(1650,9445818464107209556049),(1652,1148557007496159389),(1657,68725987041367),(1658,47834259308599),(1659,5839020087),(1661,3557007382),(1663,6510313559),(1664,704579),(1667,1108018014988288207),(1668,1148545463832297679),(1670,9445881521099398504670),(1671,69825498636355),(1676,9335178530960543547549),(1678,70125593703468927250366550),(1679,1062977070777933988),(1680,5839020054),(1681,4161200181),(1683,35738288988177),(1686,8523276341),(1687,4362526768),(1688,9335137996365948010660),(1689,55617340012335922936791142),(1702,14966071376),(1703,8744279165126729605156),(1706,1148557009375502556),(1708,6510272579),(1717,67),(1721,119860996194508),(1722,47832447107091),(1723,51682885427238),(1725,8523251547150365376678),(1726,9408911461862038323398),(1729,9408924972660920205478),(1732,727940178971584252433408524294),(1735,9335137998564367016093),(1736,423386197889835030),(1740,563000534513369133),(1743,990909030104408212),(1748,8523538497),(1752,69826371084375),(1754,8523726935),(1758,1022438075987951764),(1759,6510329933),(1763,252559716987521837668862312452),(1765,51681207427091),(1768,631422266376491898638158921885),(1773,9445872508952140120269),(1774,262474421489161483201370275844),(1775,35738289037353),(1778,454892702778335252),(1779,9335169515514951745656),(1780,116558701961237),(1781,262472305979671133941301526556),(1784,119687567288493311217205314),(1786,132506520756388),(1789,8523538514),(1790,262474118076966323544475885574),(1797,9445881521099197178046),(1798,572025878663061566),(1801,1148550411634393254),(1802,463904850170945558),(1803,3557105669),(1805,68725987065947),(1806,1148550411634647206),(1810,53332622827591),(1811,463922444504588329),(1812,572025880273846364),(1815,1148550411634647238),(1822,1783483730917580844),(1825,77078319244922132490059878),(1830,238715522013962260),(1851,68723839320123),(1853,2150158270771006118245676999884844),(1856,5838905373),(1864,77380587377136758250930350),(1865,454899300049502253),(1868,106115691372716),(1869,132506654990502),(1887,5838921748),(1892,9261310487120478986302),(1894,572013783364001814),(1896,572013783364026447),(1900,9445881521099398504543),(1901,9445872508950931685533),(1903,109407715909714),(1913,35738289037329),(1918,117108458127388),(1925,9445881522749001294014),(1928,9408979020801432281245),(1930,9408979020804653899959),(1947,1139540462795194525),(1948,2576168108166656024956687278940204),(1951,463901001746030614),(1956,9408884439714383716527),(1968,1008911878170869847),(1982,16711942240),(1983,12027736556553242206214),(1988,16107872376),(1994,950363987329343654),(1996,2040048),(1999,136353737015392),(2000,16643981408),(2001,122105418783588687511167017),(2005,4095636590559383044100),(2006,69823350825001),(2007,139652271947872),(2010,117110874046528),(2015,117110202957878),(2016,127008962683044),(2020,16711598134),(2021,122601385541654),(2022,16107872352),(2024,14831853655),(2030,15100985398),(2033,35737685041172),(2036,423386197420032007),(2038,1022438075987976340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2728370 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcbc0f681e10419 0x16346b985251bea 0x58451f8b9500e2 0x23405b84d50ec6) (w 0x11c3038957129e 0x8448589511296 0xaec20f8d888043 0xeec05d40478b6e)) (q (w 0x7242dd80130b26 0x1b9c40087590486 0x2360bd836280e3 0x45403180e908d6) (w 0x103a05bc3050236 0x60c09283b50362 0x2ee18282af05a2 0x46c133806302b5))) (q (q (w 0xd9c19d80c7079a 0x7861828183024a 0x7b60988a710435 0x26a10dc95307d9) (w 0x1cbc508809b8a8a 0x7b213cc3cd03fe 0xaec252827906a2 0x253c5ec85b7064e)) (q (w 0x1cdc10d88f10176 0x254449089531216 0x256c5a686e709fe 0x2e4010895700e2) (w 0x255c038895b169a 0xeb447841ed8042 0x24844a9890b0176 0x255c038895b0dce)))) (q (q (q (w 0x7b4303894f0042 0x242c4a6810f12a2 0x255c038895b169a 0x14ea038c5170042) (w 0x208c56784e10016 0x2e15d80f51342 0x2ee178823303f1 0x43e5a680b912b5)) (q (w 0x1ca0f6c8fd1295 0x242a039cd750332 0x78213cc953057e 0x106c5b441e1842e) (w 0x4a407a800b1046 0x252c15d86071242 0x1cbc71e429d929e 0x56455983cd0792))) (q (q (w 0xa7443b80c9019a 0x16dc05b82bb064e 0x7845d3894f0c0e 0x1c44ab821704f2) (w 0x242c4a9892112a2 0x172408a40218042 0xda038c6d70586 0x254c0c480b79b7e)) (q (w 0x192c01040cd929a 0xe240c883d082b3 0x1c1c451874f02c2 0x81c29280130b26) (w 0x1b9c3b28217052a 0x7ec03a81cc82c3 0xa5410b824102b6 0x58c1ed80128323))))) (q (q (q (q (w 0x1464041cd8eca 0xe744ad86070b6e 0xb940e6894f049a 0x37a406581611a46) (w 0x3cc08c8115003e 0x1d9410b8295040e 0x24844a9802102b2 0x7e47882a112a2)) (q (w 0x254400f80cd1295 0xe240a98876803f 0x252c33d89d90efe 0x30428b86a512b6) (w 0xf04478801f09aa 0x5643b28295042e 0x1c3443b401f8042 0xc444a68b2712b6))) (q (q (w 0xbfc042805d077e 0x1d9400f86e90766 0x64200fc02102b2 0x1d9414a830f07ba) (w 0x55a02ec04f0602 0x2adc3528b5909b2 0x1d942a687190cf6 0x3361b583130ff2)) (q (w 0x85c14a830100ba 0x7e0108159003e 0x1d64300819f0025 0x27fa010c7011002) (w 0x1b943ac8f15054e 0x1344009405d8ce6 0x343436280b10cfe 0x54e51887630b1e)))) (q (q (q (w 0x56619c86cd0619 0x1d94300819d0025 0x180400941618ce6 0x64640087590392) (w 0x67603a80790629 0x35f40da840f02e5 0x5ce16f86731b06 0x342411081370629)) (q (w 0x60c2b185d507d6 0x1b9439b85b9093a 0x58209bc1bb05be 0x1d9433982df162a) (w 0x2041f74161852a 0x6e41b741cd8ec6 0x78600f89570ce6 0x1f3c0fd8bcb04a5))) (q (q (w 0x8bc1c8838b04ce 0x9c18b8a99079a 0x9e051825d02ca 0x23c4010895b069a) (w 0x1bc40b0890b03c2 0x19cc49089530dca 0x8600f895705be 0xc8403f80f91f95)) (q (w 0xd341e4822f0712 0x253c20c895b1546 0x38746c185fb0292 0x1b9404c81b91216) (w 0x19cc4a6892112a6 0x252c00f895705be 0x3fa462541e18042 0x15bc06880cb0be6)))))) (q (q (q (q (q (w 0x6c0d680fb13b2 0x252c0f088f10542 0xb7c49085db0042 0x35ca010c01f12ae) (w 0x8d445686c5033e 0x23c40dc8e1d0bf6 0x19cc37285db11de 0xb7c0a9894b1462)) (q (w 0x255c3b180171216 0xb62010c01f0042 0x1b340b9840f03c6 0x10a442981c1036a) (w 0x2e409481bb06de 0x256c5a68153129a 0xb7c33981610322 0x7c372802112ae))) (q (q (w 0x28fc19783e28173 0xc140dc8d7b076e 0x25320a9c2df055e 0x2e44a5816191fa) (w 0x844ab815311e2 0x3b644ea4173803e 0xe4c26882e30162 0x7344568d73020e)) (q (w 0x5cc5188763026e 0x2e44a582df0dca 0x844ab815311e2 0x353400d40b1803e) (w 0x2cdc00b84bd129a 0x2c448582950eca 0x23c405c894b05be 0x7c010895702a6)))) (q (q (q (w 0xf2c7d183c8802f 0x861f6891c803f 0x66c4eb80fd03a1 0xa840818af90726) (w 0x3f8c71e801e8163 0x3c40358ab30f22 0x2e608a811b01d6 0x97c1ce83a30f9d)) (q (w 0x2261bb808881d7 0x25c207ec0671565 0x182c30689730072 0x77c12681ae8207) (w 0xb92083c16d151a 0x2472056c2a9015a 0x71209bc9030766 0x59a0b9ce1d113a))) (q (q (w 0x1f740a5419b8542 0xd1460f414b8afe 0x64433d8448833f 0x24220d7c6e714a2) (w 0x18042b780130cb2 0x99c3ac88010fa2 0x164c13541b58ce6 0x10d432a80130e0e)) (q (w 0x5ce339852d02e6 0x2220e2c38906b5 0x195c2044089818e 0x31ac0e2887683a3) (w 0x4620e2c0e70126 0x3f65798e3d01fa 0x8bc03881df8196 0xd3470b81fd1532))))) (q (q (q (q (w 0xf0449089530de2 0x255c00b81c512b6 0x4540358af280e3 0x66458b41e18236) (w 0x63405581d90406 0x30c416c80d502f2 0x16f415783cd0676 0xe7c25240ab818e)) (q (w 0x26a0bcca1104ca 0x2ac1e1817908a2 0x2c3c3d587b903c2 0xe3427f81dd0b7a) (w 0x254c04dc39701da 0xf0408781291242 0x7145a6895b167e 0x2ae00b895711e2))) (q (q (w 0x46c08a806b15f5 0x5142bf808e80d7 0x35457d8dcb015e 0x83c0ea8822811f) (w 0xb640b28bdf011e 0x1ec4157806b018e 0x1f6c19d87cf0f52 0x349c1e48e7704d2)) (q (w 0x254c03880ab0796 0xf0408781291242 0x23c40e2895b167e 0x1aa038c01712ae) (w 0x77415787cf0112 0xf2c54c8e7704d2 0x2cfc0388389147e 0x255c0e2895b021e)))) (q (q (q (w 0x25341e0892112a6 0x5c47884ff12a2 0x92c1918e7a80e3 0x2e8c1ad834f0a82) (w 0x7246aa8877129e 0x255c4ad875901ce 0x5c373892112a6 0x77a044c53d129a)) (q (w 0x26c0f0808f9c2e 0x26e3698b3f0712 0x1edc0a58c7500d5 0x9a43ed8a110f9e) (w 0x2f6459f809b0796 0x36fc0448b2d01da 0x16542c980130b52 0x24844a980710ade))) (q (q (w 0x23c44a8894d002e 0x1c60d08bf880d7 0x1ae4a8806b002e 0x2cfc044c2690555) (w 0x1ae03581e68137 0x216466b828519c9 0x1d2451f8d270cb6 0x2ae3ac8389076e)) (q (w 0x252c1ad80e710ed 0x207c53783890156 0x19cc37287590c52 0xe2403f88528157) (w 0x256c1a686730792 0x25344ab806b0156 0x1ac4a58777002e 0xe1a03fc017129a))))))) (q (q (q (q (q (q (w 0x2ac4ad80af92a6 0x1fc00b8957129a 0x19140d2407f80d6 0x3430c894f0d42) (w 0x4c1e684d304ce 0x1ac33985950b26 0xd3457f885912ae 0x2c0420340d5802e)) (q (w 0x284418c882f092e 0x36fc2d58bd9161e 0xf34134834d03fe 0x24844a9822f0792) (w 0x252c00b834d0ade 0x2ac4ad8b4d01aa 0x5c4a6895700d6 0x5a03fc8f100fe))) (q (q (w 0x1fc4a680af0eee 0x253400b80ab12b6 0x1fe478895700d6 0x101a057c1b51a5d) (w 0xc2c135882f0dea 0x66c0b689550712 0x256c06a80a3069a 0xf044a98957015e)) (q (w 0x5c03f806b129a 0x28e03f894d03da 0x1fc16e817303b9 0x255c339894b0322) (w 0x2534051806b0dca 0x253447e83c1002e 0x9a461a406b80fe 0xf3c43b82a31746)))) (q (q (q (w 0x11fc39a833b1e22 0x2e140b68c5f0c8a 0x2042a88d55129e 0x255c035876312b6) (w 0x1fe36b86e9002e 0x385c134800301f9 0x24844a98aa30792 0x88c1a686d7002e)) (q (w 0x1fc4ab806b04ae 0x75c551400392a2 0xd3407a8aad024e 0x252c03f80171242) (w 0x24a001c9510006 0x1fe37481cd0b1a 0x85455d8c3115e5 0x1aa049c2751a4e))) (q (q (w 0x254c04940a38a2e 0x2a049c0171242 0x2acc5b284e10702 0x253c19387cf0fa6) (w 0x2684246882303a2 0x24c42c829101ea 0x1d8c490895317b2 0x254459f895700d6)) (q (w 0x2e54051894b002e 0xc03f895b0ec6 0x10e2001c95700d6 0x3d42c2853b01fe) (w 0x16344a58d7308ea 0xc2b785910b1e 0xe035895312a2 0x4c00c82330e69))))) (q (q (q (q (w 0x207c78a8cb30aa2 0x19cc37487630102 0x198c351400b9462 0x2e5468682910dea) (w 0xc644a740198ce6 0x4c4a584750516 0x136c00c85910b1e 0x1b5c1a68aff10b2)) (q (w 0x28c433980170ec6 0x23c4001800b12b6 0x54200cc95700d6 0xbac13384db0256) (w 0x349c1e483cb10b2 0x1d8c1e087510712 0x256c33986e9002e 0x1ac001800b169a))) (q (q (w 0x2b3a03fc8f112ae 0x14ec41180fd1482 0x2cfc07a89a1091a 0x1fc2b7858f1296) (w 0xc005895b0032 0x24844a9895711e2 0xe10d801700d6 0x2e1e6822f0111)) (q (w 0xe4055895b069a 0x344a5892112a6 0x25444ab860d129e 0x6600b80030c16) (w 0x252c00c88fd11e1 0x255c306894f001a 0x5c001860b12a2 0x28c41458012801b)))) (q (q (q (w 0x253200cc6730ec6 0x38bc2128019001a 0x182c3068951129e 0xe4ab80170006) (w 0x24f408d8e4d00a9 0x19a443b8de9111e 0x82c66280e7129e 0x5c4ab892112a6)) (q (w 0xc48583b30dd2 0x1efc4a7400d8dae 0x11d42928abb00da 0x1c1c3fb801310b2) (w 0x1d3c14783710cf2 0x255c3b28b950ea2 0x242c1d986e9002e 0x1f340c740198006))) (q (q (w 0x18946fa8655113e 0x2e14191829a80ab 0x14f425e8055129e 0x36fc2d485ab0026) (w 0x642b785950b26 0x1c3443b80ed1c2e 0x1d944a9800d12b6 0xc485894d12ae)) (q (w 0x242c4a8804f002e 0x3637885230006 0x248439b80f307a9 0x3447880170c16) (w 0x2124009400d92a2 0x1d9433986010b2a 0x343436288528033 0x242c00680190eca)))))) (q (q (q (q (q (w 0x364200cc9570006 0x252c07d83890312 0x142a02ac8f10032 0x15bc3628d771676) (w 0x3ec02a89671c16 0xc485876511e2 0x255c00686730dca 0x340b780191296)) (q (w 0x36001890b12ae 0x3ec6bb832b0779 0x23c40d085171296 0x254430589570eca) (w 0xc00680171216 0xc006890b010a 0x242c4ab800d0f1a 0xa5c08a40038006))) (q (q (w 0x1c72006c2a105c2 0x144c00140178452 0x2cb42a483248033 0xcf4006405586a6) (w 0x2842006ca5f148e 0x7e2035cdeb1b32 0x23d203fc26700c6 0x18ca040c97507da)) (q (w 0x23a044c2090502 0xf341e480b904de 0x32c0788760811f 0x360a049c11b0232) (w 0x93c3a040a38372 0x47c50840ab874a 0xad41ac40af965e 0x2e617d82f70446)))) (q (q (q (w 0x1b9c52289a507c9 0xc628c803081ab 0x2e61c480b910bd 0x4b2073c51d12e5) (w 0x3a42078c27d05fe 0xb1460b81b11d32 0xa5410b84d900f6 0x155400940f385fe)) (q (w 0x379c06a40fd8aca 0xbb40ac40d59002 0xbfc0ce817c81ff 0x43e39b8339056e) (w 0x26c44ac8ce900c1 0x47e018896b1236 0x882093c17f043d 0x3c476d41238246))) (q (q (w 0x3c602683750ace 0xc44b5811f0141 0x151432381708143 0x15ec2e080370a0e) (w 0x262405080f5022a 0x26ac4cf8959001e 0xde018896b132a 0x3c45a080f302ad)) (q (w 0xbfc4d88959009a 0x2cb4443404d9236 0x1684026896b0af6 0x20c2050c9ab0062) (w 0x218c0cb814f0472 0x44c031806902b6 0x272c6ee801d01a2 0x271c2c2853b0142))))) (q (q (q (q (w 0x85c2bd80f5133e 0xbfc4b58995052a 0xdc480804d1236 0x26ac00780310b42) (w 0x2aac08a403792b2 0x8fc38385c70a72 0x374449b869f01fa 0x21243398207018a)) (q (w 0x26cc443800f0eca 0x24046968e8112b2 0x246c14a821701ea 0x25ac01b81491356) (w 0x8e409f404d8062 0x3f45938e99017a 0x6fc6bd82fd01b2 0x330c15b8959110e))) (q (q (w 0x7ec4d980791612 0x6e404c836d1d36 0x26c402682ff0dda 0x85c14a80370292) (w 0xc44b5891b1356 0x159c6a78d8e806f 0x1a8c1318b26809b 0x117a050c2990fee)) (q (w 0x33cc4d98ecd1396 0x2d2c74c80a10eca 0x53c05480a70106 0x18c43184d90532) (w 0x26c408c8abb006a 0x24047408887009a 0x262436e8f3f02da 0x24fc4ca8959001e)))) (q (q (q (w 0x3d448d89ab133e 0xdc018896b0af6 0x10043618862809b 0x3c3b28cbb1ba2) (w 0x3a044ac89b3110e 0x246c48081cf1a5a 0x1344d58619006e 0x48a050c03112d6)) (q (w 0x20c5a586a10cee 0xcd424a80a9126e 0x117c26c8299029e 0x2aec01a806310c6) (w 0x221c00789cb0232 0x26cc6618cf312b2 0x18644d880a10132 0x15ec01b804d0292))) (q (q (w 0x246c4d5899f127e 0x3e84018896b01ea 0x13678887e8806f 0x25ac5c3857b12f5) (w 0x1844b540998062 0x217c77940618062 0x1a455987910f9e 0x5b4304813880d3)) (q (w 0xc44d0896a8143 0x1a60328068814f 0x1e5a050c0cb0141 0xd2419e80690a5e) (w 0x28407a8ba10232 0x267c49f8149132a 0x262406580d10132 0x26ac0538959001e)))))))) (q (q (q (q (q (q (q (w 0xdc018896b1366 0x2860dc89ce80d3 0x26c2054cddd0a15 0xdc4d9806916fa) (w 0x2402034c03112d6 0x159c3f48f1111de 0xdc4d5803112d6 0x186034895900c2)) (q (w 0x6e47098fed0bf5 0x2f610b86e90ce6 0x28c4ca89cb1bb9 0x142c70d899f0832) (w 0x1a406580d1042e 0x3d44d580a70132 0x1844d888ef1202 0xde018896b006e))) (q (q (w 0x151401a8a1f08bd 0x24fc70d80370b52 0x264018896b133e 0x25647cf80611362) (w 0x1d2c33c8de6806f 0x1863ac8701148a 0x28942dd8a8b0441 0x379c0f2867b1aaa)) (q (w 0x1ba440f8f0b15e2 0x1a64d287590e02 0x144332878b1bcd 0x1ba40308069147e) (w 0x3e6401b405192b2 0x1a609785a880c3 0x1e603c80750405 0xc60188aa1006d)))) (q (q (q (w 0xda04cc5790a19 0x147c01b40a382ba 0xc40518161014f 0x3647e4803681b3) (w 0x364290803681b3 0x34406580a881b3 0x1b8c17986f28153 0xdc03082c901b2)) (q (w 0x2c6c1468fc881e3 0xdc03080f10ed2 0x3c43af8aa90146 0x2c6a089c061006e) (w 0xdc03080f10ed2 0x1c28f8950823f 0x386c0548114800f 0x2a62bc8ad50a8a))) (q (q (w 0x1e4415b801d0405 0x3e414380b905f6 0x248405480e901de 0x2a641c480a712a6) (w 0xc417986e30592 0x1840898007023e 0x1dd47be80370146 0x2aa4030803701e2)) (q (w 0x18401b80f10ebe 0x2a6152892e803b 0x39205ccb07006d 0x123423b892112a6) (w 0xc400e80a3014e 0xa4a051c0371552 0x19e465940e58a8a 0x3c443f4866503de))))) (q (q (q (q (w 0xc406c8e8110ee 0xdc03080a30ebe 0x3942d44061814e 0x33cc70b818908ee) (w 0x29c4a9806112b6 0xdc003801d0b42 0x6b2003c0b90062 0x190200ec0070082)) (q (w 0x4f44cb40318096 0x22240088878806f 0x25b4674890c8083 0x1860aa890c8097) (w 0xbe2051c0c112b5 0x1844b640a78362 0x1b5c02282c280c3 0x6f40034045800e))) (q (q (w 0x306001895c8173 0x6448240d9800e 0x1b3411e40e591e6 0xb140fd81f305de) (w 0x6e416f829505fe 0x266400c896281e3 0x26d400c896c81f3 0x7405089028227)) (q (w 0x7600384ff006e 0x4c33e8ab90f05 0x1dc418481630f12 0x94413d40a18ace) (w 0x314c4dd853f0936 0x16044fa87830242 0x47e00386d70dee 0x7a2091c80b0b7d)))) (q (q (q (w 0x4ae00383570c92 0x4b641e8beb1025 0x4be31b8b7b12e9 0x25fa09ccd0f1251) (w 0x25ca09ec95f0032 0x16409fc98f070e 0x52e150869a828b 0x67c29f81230111)) (q (w 0x1b5c151823b0c66 0xea45c94089800e 0x644d341238cda 0x644a3415192ca) (w 0x27bc4be4155924a 0x56e0f5890282b3 0x1120aec72b1239 0x265a022c357045a))) (q (q (w 0xd0c52340e781ce 0x1c0678cfb01a6 0x10c08d40d38542 0x257a021c0cf19f6) (w 0x28c4a6406180c2 0x2f7417a8bea82c7 0xa8405583a5016a 0x2d6628896e8157)) (q (w 0x1c08d8a5f0f2d 0xe540188a9082e3 0x263400c89608063 0x2ac40b817082e7) (w 0x33c0698043012a 0x3c050898110fe 0x23e44a88295042e 0x70c4cb8913004a)))))) (q (q (q (q (q (w 0x23ca021c0070e6e 0x144c04ac90d004a 0x28600387371a5a 0x242c0788d2d11e1) (w 0x10c0e180a11296 0x144c0b140439526 0x10e02180610143 0x294055c01918a1)) (q (w 0x10e003804301a7 0x25e2078c1ef0e29 0xf2a0b1c9690a2e 0xf2419e80311802) (w 0x3b240784031872a 0x21ec0dc825b06de 0xe6c19d851711ea 0x2e42e782df1742))) (q (q (w 0x19dc1b440f182c6 0x2fe3b780bf1bb6 0x99c19d87150d49 0x4c3818a6d1742) (w 0x13543b78bf5017e 0x257c2b081b90dda 0x3c44b6887911e6 0x39c0b182df0062)) (q (w 0xc602180b9044e 0x2fe4b48019135d 0x1fa2073c0ab000d 0xe241e4833b007a) (w 0x39c4b78003103e 0xf600380f90782 0x2fa078c51b0005 0x10c0188113007a)))) (q (q (q (w 0x23c2018c1f5000e 0xc2012c90b004a 0x144c23240319ad6 0x10e3cc895e807b) (w 0x740b1c51b02b1 0x13fc01b82ed12b6 0x18fc08c401d800e 0x32c1eb85f282e3)) (q (w 0x6b407d89d901a2 0x5e600380311626 0x16e47a481271f81 0x6e417f810f1f2a) (w 0x24740bc815b026e 0x744da82ed12b6 0xc411a84ff006e 0xe442394127800e))) (q (q (w 0x276406880cb0be6 0x1c58981ad01f6 0x3f406f80bc826f 0x2f60dc8e9b0376) (w 0x4dc0ad80df935a 0x26d409380b90082 0x8d401b895b003a 0xc427f83d91626)) (q (w 0x8ac5234031800e 0x2d2093c007145e 0x1c00c84ff1a5a 0x1c00c8024816b) (w 0x5e61a48ba0826f 0x2d40188513026e 0x31cc003801918a2 0x29ec0b28d1c82fb))))) (q (q (q (q (w 0x25bc02583491d26 0x49c563894b1a5a 0x52417680310dae 0x1c150817d006e) (w 0x5e404a80068097 0x25a2093c1490e6e 0x49c4b78a3f103e 0x88c0a4804b11e6)) (q (w 0x1c0be80370062 0x32c23985f28097 0x8140d680fb01a2 0x49e003896d1286) (w 0x43c1068f490441 0x43e0dc82ed05fe 0x43c48e80df05d1 0x744da812702b6))) (q (q (w 0xdc025896d12b6 0x1c018822302fa 0xc62898136803b 0x248427f81f5044d) (w 0xf405a80310a26 0x31cc003801918a2 0x25840b28fc08097 0x37e0038b31145e)) (q (w 0x34b404ac7370129 0x1c02580370292 0x10c4928186821f 0x12c01b8149021e) (w 0x344058410f800e 0x259449286d701be 0x5244b780230006 0x186402e4023800e)))) (q (q (q (w 0x25bc01188f312d2 0xdc00e810f0292 0x122011c0070096 0x3ec552816b1f56) (w 0x14ec36b82a10212 0xfa024c0070af2 0xdcc1518adf048e 0x273c4c581991bca)) (q (w 0x8544d68619001e 0x15e4003895b1346 0x20ac2a7403f92da 0x12bc30e85a91b7e) (w 0x18340ed80670222 0x273c4c5819902da 0x33c4d68619001e 0x15e4024815b007e))) (q (q (w 0x256c4a18037003a 0x8c003804b12da 0x1c0b1896c807f 0x12c011803f12b6) (w 0x15e429d831c807f 0x250c00e803f02c6 0x8c4b6895b1346 0x262a01fc0070096)) (q (w 0x29ec61581651f82 0xfa2024c0070dae 0x53c024833b195e 0x33ec1c488650082) (w 0x3ec4ec86c3039e 0xdc00e86f105ba 0x1c025896d12b6 0x176011891d007e))))))) (q (q (q (q (q (q (w 0x1740ad816f1359 0x26d4003804b006e 0xfe011891d007e 0xe2c065834908cd) (w 0x276408a80490be6 0x385c4d1894301f6 0x41c1e186828093 0x21543c887c7003e)) (q (w 0x3c4c5816d0c1a 0x123470b8049135a 0x250c01b801d0dae 0x8c4b6895b1346) (w 0x7601f80070096 0x29200fc0b50061 0x2540034023874e 0x7c052801f0046))) (q (q (w 0x25745298024803f 0x1c00f80110006 0x8e289896e803f 0x11a012c3d903e9) (w 0x89a018c5b7094a 0x9401bc5131242 0x64628801f000e 0x2494113403f800e)) (q (w 0x1260038011008f 0x148a02ec00f12d1 0x7c2d086f10092 0x1c0128007007e) (w 0xd2419e814a804b 0xa8417082dd11da 0x8941c5814a8093 0x1241e683c914f6)))) (q (q (q (w 0xb7447686d7001a 0x3600382a105c2 0x25a2024c3d912c9 0x1044b78567009a) (w 0x2e4006815b0022 0x4449280070092 0x1c01f80250182 0x28a00fc01f003a)) (q (w 0x28409a80610022 0x7c01e4025800e 0x1c3cc8134807b 0x7c01e80251b52) (w 0xf600c81ca804b 0xf4060851b0269 0x7e00f8025000e 0x15e4012c9a3016d))) (q (q (w 0x7400f804b12da 0x9201fc01f0d12 0xfc08980258af6 0x7600f8007003a) (w 0x744be80f1000d 0x7600f803f136a 0x7e00e8d6b023d 0x21e201fc12f070d)) (q (w 0x292020c88b0032 0x9a024c01f01ce 0xf0400386f105ba 0x25a2013c01d069a) (w 0x2ac4a5896f017a 0x104024802701ca 0x35ac07c815105da 0x7c003801d0e1a))))) (q (q (q (q (w 0x17cc12686ce804f 0x276407d80d10196 0x1c15081ad19ee 0x269c20c80fe8083) (w 0x4fc4e3823711f6 0x742d08041070e 0xe1a00fc01f004e 0x347a013c3c1046e)) (q (w 0x144c052404185a2 0x26f406089bd0093 0x194257404b800e 0x24c22f8c490b3e) (w 0x2cc0768545015e 0x1364fa85810f06 0x2449681ab10d1 0x1a82004c0af07e6))) (q (q (w 0x7a44888645052a 0x3c00483570256 0x12f40e18669042e 0x2cc076854518a6) (w 0x27d409185810f06 0x1c2be804b03ea 0x2600e801f0dee 0x15f400489210099)) (q (w 0x7c0fa80070dee 0x2600380d3003a 0xf0411b8d01012d 0x1294044404b800e) (w 0x1040b986070b6e 0x32c2a281650c8a 0xdf40cf823b0c66 0x1c06081550dae)))) (q (q (q (w 0xb430380308083 0x1f4c3e588050f86 0x34123804b0082 0x2a6411b83cd045e) (w 0x7400483c1069a 0xfa004c007003e 0x22943da400d8b42 0x14f426e80c718b2)) (q (w 0x18e475f85df0a76 0x271c2bd8cff08ae 0x3ec2f981a9070e 0x3406086d70542) (w 0x1514455402d800e 0x1b5c4ea81168063 0xeac0a64041800e 0x1e5c557809d0fde))) (q (q (w 0x45420e853b0b56 0x84c10881191046 0x3d44e38d590af6 0x24006802d070e) (w 0x24013801d003e 0x145c1ae4009803a 0x3f72006c0090086 0x146c485401f810a)) (q (w 0x146c060401f803e 0xb614f890a804f 0x1442021c5171219 0xd746968043010a) (w 0x292021c009000e 0x240038043007a 0x1e4420e8812807b 0x1f543e98a2b1086)))))) (q (q (q (q (q (w 0x310421c8041043a 0xfd427083a10752 0x37ec3a9858b0d72 0x5c2020c0f50dee) (w 0x1e140d6404381ea 0x3742026c00719ee 0x1d9c17f83e7001e 0x23d414a80030766)) (q (w 0x7c487897f10f6 0x7e0e18007042e 0x25c2030c027000d 0xaf40a5800f000a) (w 0xd04060806112ea 0x10c0268ebf0bb6 0x30c3f581170746 0x7c1508cf713b2))) (q (q (w 0x3d474080410386 0x7400386d7007a 0x348420240058012 0xd345ec80f5045e) (w 0x34400383c1046e 0x268400e80050196 0x2628b8798800b 0x71a002c0050019)) (q (w 0x2e1408f400d8096 0x24a00fc00707ee 0x24b401ecc4900da 0x16040e1800f003e) (w 0x151470b853f0536 0x71c3c1849b13ea 0x2534006c00d03ea 0x14fc24d803c803f)))) (q (q (q (w 0x27d42c087830a8a 0x24840fa801f007b 0x740048005001a 0x1b5c1a680a88013) (w 0x364c88045000e 0x1204006810500ed 0xb41a689dd194a 0x24842d086f70dae)) (q (w 0x13fc003872512a6 0x24002801d0a36 0x21045af8970801b 0x28ac035800f0eae) (w 0xe841d4894d02ce 0x36d40e189d50a16 0x162c740803d0b0a 0x1b5c6d480f50ea6))) (q (q (w 0x4e4003812f0dee 0x1400e8009001a 0x3600380270013 0x544024834d011d) (w 0x1c060800702aa 0x7e0048005003a 0x6940ba84810631 0xd3400386d70c1a)) (q (w 0x1c496800a804f 0x26c07b400b869a 0x9c005800f1276 0x1400e870f0782) (w 0x321c18c400b803e 0x18340b686d702ea 0xcec1f04027800e 0x25c44bb802711ea))))) (q (q (q (q (w 0x243c3b3800f028a 0x70c4bf885d10f6 0x2400e800b070e 0x3d455d8e81001a) (w 0x1400386d7003e 0xd440e84c2800f 0x24cc4ba857b0b56 0x2aec003845b08ae)) (q (w 0x3400f800501ea 0x3f2002c00901b2 0x20c14881410992 0x141bd8d18800f) (w 0x2e00789ac8013 0x172006c0fb078d 0x54289800b0022 0x1c443f3880c8017))) (q (q (w 0x2a00ac93f133e 0x3c271400b8a3e 0xacc06d82d6803b 0x14180815e803f) (w 0x1f4c5418796804f 0x229c064863f0f22 0x45408c88230512 0x7e002801e806b)) (q (w 0x35d4633838117c1 0x23b44018ab309c2 0x3f3201ec0fb05ba 0x11ec1404041801e) (w 0xb345ae8d768087 0x1a02022c1a11c2a 0x8cc4084049800a 0x6dc18281fb0316)))) (q (q (q (w 0x1fc08d404b800a 0x1360028305161a 0x2c007899b070d 0xd7a005c041003a) (w 0x255a007c9a117b2 0x2c485401d8016 0xc3a3895c8083 0x17600588f10016)) (q (w 0x16a42d685730085 0x1744ac404388b2 0x51c4ae405d8016 0x256c28c82431542) (w 0x141d7800b1216 0x18602e800b11e2 0xc6c28c830312b9 0x1c4002800b04da))) (q (q (w 0x1bc400586e11216 0x17400588f1075e 0x176005895700c2 0xb5a030c00505a5) (w 0x1416a4065800a 0x1ae002863c80cf 0x382036c00505b5 0x1406d4071800a)) (q (w 0x1fe00280e280ef 0xac2041c005055d 0x143fc4085800a 0x23e002837a8113) (w 0x103a049c0050819 0x1438c4095800a 0x26e0028422812f 0x10f204ec005086d))))))))) (q (q (q (q (q (q (q (q (w 0x1421f40a1800a 0x2a600284488147 0x11f2055c0050705 0x1463640af800a) (w 0x2ce002848a8163 0x77205ac005159d 0x1425640b7800a 0x2f600281f08173)) (q (w 0x17c2061c0050b35 0x1432640cb800a 0x346002865e819f 0xcda02dc00500b5) (w 0x1434240d3800a 0x36e002869081b3 0xe206fc0050595 0x140c24039800a))) (q (q (w 0x13e002804e81c3 0x4ea071c0050491 0x140e040e7800a 0x3c600282c681db) (w 0xc1a06bc00501ad 0x1418940f7800a 0x37600280dc81f3 0x9b207ec00506c9)) (q (w 0x140c140ff800a 0x41e0028300820b 0xc12084c0050301 0x140bd410f800a) (w 0xce00280328223 0xd9a08bc0050249 0x14187411b800a 0x33600280cc823f)))) (q (q (q (w 0x232091c00506f1 0x1416c408d800a 0x436002810c824b 0x40a093c005035d) (w 0x140a94103800a 0x174005894c800b 0x37606e820280bb 0xd1a095c51700b9)) (q (w 0x4ae095800b0006 0x174095800b10d9 0x4ae07c806680bb 0x176005805d11e1) (w 0xed209ac0c112b1 0x34c405486bf0362 0x2c4ab895b059e 0x45c08781050106))) (q (q (w 0x1fec17d413780ba 0xcec041811501d2 0x43c08d8117018e 0x5a09dc05d0dde) (w 0xf342a58543023a 0x30436986f7168a 0x252c49089530b7a 0x17401c800b12a2)) (q (w 0x2534249895c802f 0x5c4ac85210bfa 0x3b4094813b1296 0x2c4ab82cf0096) (w 0xcec087811b020a 0x5e09b805d022e 0xa5404b81b103f5 0x2c4ab890b059e))))) (q (q (q (q (w 0x17408b810f020a 0x89c4a64017802e 0x257449084ff03ea 0x255c28b800b024e) (w 0x38a2025c00b12b6 0x2cfc3ea80310086 0x24842de894d0afa 0x25441568fad0dee)) (q (w 0x5c02e80390016 0x4d427f81f50a2e 0x146400589590096 0xe66d4894a802f) (w 0x4d400bc0170016 0x26144ab40438016 0x5c02e80f70016 0x13c48540178086))) (q (q (w 0x256400b805d0016 0x5c020400b8016 0x5c389801c802f 0x23ca005c05d0016) (w 0xe9c4784017874e 0x243a00bc0170a26 0xda00bc0170102 0x1fc101401d83ea)) (q (w 0x424032403780ee 0x74023404180fe 0x42c06f401d83ea 0x434020820300ee) (w 0x10e3778083021e 0x10a00ec01d06b9 0x242c487890d016e 0x5e0058017003a)))) (q (q (q (w 0x47a00ec1070329 0x11e04482950ee2 0x80c025c10900d9 0x1d40d9801c80bb) (w 0x80c03f804a803b 0x17606c805c8097 0xe9c036c04f11e1 0x4aa03bc0170a26)) (q (w 0x364025407f80e2 0x1de03b83308097 0x257a044c0d701b9 0x23ca04bc077074e) (w 0x5c03b8097009e 0x21400e8220802f 0x3e403f805d0222 0x760838071004e))) (q (q (w 0x33a00bc01700f9 0x2441008259180a 0x1cdc079821700f6 0x11c3b88295020e) (w 0x11e005894e804f 0x57200bc361002d 0x23b427f83d9001a 0x15d448d400d85ba)) (q (w 0x1de529801680bb 0xe3c13b80570b51 0x181c2db89bb18a6 0x36a448e40578af2) (w 0xe4485407b8022 0x80201cc4ff00f6 0x12c39980750d2e 0x1ee10b80a901a2)))))) (q (q (q (q (q (w 0x1a9403a87290095 0x9fc13082010d42 0x256417b821700f6 0x1ee08781230196) (w 0x6c40db80a90095 0x14f403d407d821e 0x1f451b8ad5097a 0x246c430801712b2)) (q (w 0x26ac4d88901002e 0xe600b80770072 0x23dc02b8b63157d 0x1bdc2bc88ed11d6) (w 0x14fc62440578016 0x116456a85ab00be 0x15e40908139025e 0x17e36986f7002e))) (q (q (w 0x2e4050827f156d 0x85c438866900e2 0x1c3c2bc8b2d18a6 0x5c005810f0106) (w 0x15c02f89191216 0x1c3c3be801700ee 0x34a02bc7370072 0x2dac03a86c1088e)) (q (w 0x1c3c10b8ab70402 0x6c408780830142 0x2e456a800b04fe 0x43c041801700e2) (w 0x2404596888712b2 0x1c3c3be80571356 0x15e439b80770072 0x15e28f8039802e)))) (q (q (q (w 0x5c02b81471215 0x23c437183b080bf 0x17c02b895b12ae 0x5a03dc03901fe) (w 0x254033407f9c1a 0x2f417c80890362 0x3fc43b807f0712 0x2cb447886e30106)) (q (w 0x17c02b80170af2 0x17201cc03900f6 0x15e2bc800d01f6 0x14142f288190161) (w 0x137c5248db107e2 0x203202ec5b70af2 0x17e6df8069091e 0x4b43ab87af1565))) (q (q (w 0x17637e8db100ba 0x1f8c56a8dbf00be 0x3eb4246853b191e 0x268c4a18bb30c1a) (w 0x2c2bc89b11316 0x2de45bf83ca80bf 0x24009884d088e 0x1cdc32d85cd1e6e)) (q (w 0x113a03dc567011e 0x333426e8b291dbe 0x64c01d802f01c6 0x159c008857900f6) (w 0x4942ed839b0016 0x22017c083011e 0xbc3498445109a 0x1c22017c0c30ace))))) (q (q (q (q (w 0x2de4431407b8676 0x16a40098447010e 0x17343998703109a 0x15e403d87370cb6) (w 0x1fe008893f133e 0x3b4400a85470b51 0x1fc0c980e309ba 0x2c00885db0af2)) (q (w 0x1fe222884c802b 0x1fc39986930e61 0x24fc4cf807b002a 0x562bc8c050022) (w 0x1fe1cc838f0f9d 0x221c03d80150249 0x444cf893f005e 0x377c3e740158106))) (q (q (w 0x1fc1a78709067e 0x1c44438711069e 0x444cf893f002a 0x19646838230802b) (w 0x38c0048dbd199a 0x1bb40c987950076 0x23c09285670c32 0x4a017c00b0106)) (q (w 0x1b143638d071b3e 0xbc32d8f370012 0x26376808f0ace 0xd3c3308fad0f9d) (w 0x267c388834f00fe 0x5400489948027 0x44009888700e2 0x17c0088901002e)))) (q (q (q (w 0x4448e4009802e 0x444d540139236 0x15c009805f0012 0x1a2004c039002e) (w 0x3eb43f18dbf00ba 0x34246853b15aa 0x1b543068c8f048a 0x256448589531242)) (q (w 0xe42bc8009129e 0x3832004c00b002e 0x5c14180170736 0x2840c940098012) (w 0x5628f8008801b 0x18b404d814711e1 0x3ce2017c95714c2 0x248437085a90a7e))) (q (q (w 0x15e402389cb16c6 0xbc37b86f1002e 0x242c00a8009002e 0x9c0ab4009802a) (w 0x41c00b857901c2 0x5401989b0802b 0x5600b84ff003a 0x764d881a3132d)) (q (w 0x7400880991329 0x186418f401d81f6 0x762bc80fb003a 0x2ba013c15b1201) (w 0x13c4d880f109f6 0x192c00a801d004e 0x5600b800909fe 0x5200ec5011355))))))) (q (q (q (q (q (q (w 0x256200ac017007e 0x5c00a8a5300da 0x2600483af0012 0x2c4c4808b1315) (w 0x5c0048f60802b 0x319c1c08420802f 0xbe24680ef09c2 0x25ea019c0490265)) (q (w 0x208c01e40398a3e 0x23d201dc0fb013e 0x244bd8077009e 0x2600b83af002e) (w 0x1e6400440178a2e 0x99c1b64017802e 0x3a408c83cb00c6 0x6e417c838905fa))) (q (q (w 0xf6041810f0dda 0x5a01fc51b0011 0x1c9401640479b52 0x13fc0048047007e) (w 0xfc4ac4017802e 0xcc5594017802e 0x1f3c6fe8807005e 0x192016c48d0faa)) (q (w 0x5a006c00b001a 0xeb2004c0090a42 0x6400a800b1306 0x23b44c488f7131a) (w 0x223a00bc0090016 0xfb2017c0091352 0x24072803382a2 0xf640108026807f)))) (q (q (q (w 0xf0401f84ff0022 0x26aa010c009026a 0x26cc4b589b101aa 0x2409a80090042) (w 0x256447e8f9e808f 0x11c01080579202 0xfc61081348043 0x4c4139403f8012)) (q (w 0x11e29f80311422 0x11c2d48271122d 0xa2419384a5126a 0x11e30386d90b6e) (w 0x1e743cd8031104d 0x138431c804700de 0x46441180b50552 0x16dc2528115064e))) (q (q (w 0x181c1ef80fb0db2 0xc428d80808063 0xc2023c8ed0252 0xd7a018c6d900aa) (w 0x30541e282890e5e 0x16dc1a98b0d022a 0x3bf430386d90e1e 0x3ec1ef80470062)) (q (w 0x23ec0bb403191da 0x4d40188fbf0062 0x2401f80170042 0x862bb8b2c802f) (w 0x5e01f801700ad 0x29aa018c6d907a5 0xbe201fc2030156 0x48c03e86e9147e))))) (q (q (q (q (w 0x43c041811312de 0x6dc07340478012 0x43c04182fd01be 0x15e00489b50dd2) (w 0xf3423f838d1869 0xcec45485c50792 0x31c032806702ca 0x4402b80e9022a)) (q (w 0x181c36a8327008e 0xf0402180150b6e 0x5600b8083021e 0x43c04183b9014d) (w 0xdc01f40438dd2 0x222c0db804c807f 0x1940638071006e 0x2408780830002))) (q (q (w 0xfe374803e808f 0xbe40748aed0145 0x2e401f81b705fa 0x1c3c02386e90086) (w 0x16ec1e08041002a 0x5c08780830bb6 0x5600481350016 0x28fc08880bb0125)) (q (w 0x6dc17e82f900a6 0x20c02080b9007e 0xfe02186e9021e 0x5c00a89b3026a) (w 0x241e085db0b76 0x2401140158016 0x2d200bc009026a 0x18c31f832f00e6)))) (q (q (q (w 0x45408c8823135e 0x4445807101fa 0xbb401a800901f6 0x444da80fb134e) (w 0x266400b81350012 0x244768015120a 0x23cc0048032802f 0x384a011c0170032)) (q (w 0x35dc28581990832 0x6e07d801b0ade 0x319c6ba83810861 0x40431f80b509c2) (w 0x3ec08a81191046 0xae467a403391da 0x18fc6e382e50d72 0x46445388230192))) (q (q (w 0x23b407d8033022a 0x146c1c388f48067 0xcc01388fb0006 0x5c0118019002a) (w 0x543708c21002f 0x5c48088fd002e 0x5c37080171f3e 0xfc0014017802a)) (q (w 0x2c00485bb1332 0x8c01e89ae8047 0x2400b83c1002a 0x2ec02980368067) (w 0x28fc088806100ca 0x34cc6bd80330006 0x541e080230372 0x2400b810f0106)))))) (q (q (q (q (q (w 0x265400289aa8007 0x5400b80031366 0x1628f80038012 0x255a00ac00912ba) (w 0x3fc00a831b000a 0x41c19640038006 0x41c00f8079135e 0x24001891f0002)) (q (w 0x4a000c009026a 0xc002c915070e 0x270200ac009026a 0x12c08f8075011a) (w 0x1d940838217019a 0x29400a8017852a 0x70c09a80010032 0x246a00ac0090006))) (q (q (w 0xc0e18015002e 0x5600481350002 0x70c00b80031f69 0x4d40018001002a) (w 0xc6c48c40018012 0xc00080ff123e 0xebc00040038012 0x2cfc3e740018006)) (q (w 0x3ec14488a70076 0xe0058001016e 0x269c00883871369 0x2c0008009016e) (w 0x5428f89b2802b 0x17ac6f840158012 0x547d740178432 0xc72140158012)))) (q (q (q (w 0x18e420c81990342 0xaa42708c67015a 0x4542468823016a 0x405b80fb1766) (w 0x3894034401f8016 0x8e4d1857b138e 0x1864019c37f027d 0xd60058001016e)) (q (w 0x8c01a801b0065 0x4447680fb03ee 0x2c0008129016e 0x23ec1c380268047) (w 0x6405b86f10046 0x1172011c00b0002 0x12345b280551346 0x3ec5d98115003e))) (q (q (w 0x7e0058001016e 0xec596860d002d 0x4c488891510e2 0x2c00080b70de2) (w 0x947bf89c68027 0x201c000848d0af6 0x123400bc0c90f26 0x2dc444893d1d7e)) (q (w 0xb32012c00b0002 0x6c352887f0cd2 0xd430684d90532 0x1b0c07d887d1096) (w 0x4400980250eca 0x2c00088ed016e 0x23b400f80250652 0x5401180b70022))))) (q (q (q (q (w 0xa2009c00b0002 0x2cb42f584990ae2 0x9c437860d0432 0x8c00988fb11ee) (w 0x6437888ed016e 0x4e0058001002a 0x35d417380490285 0x9540d083df1c4e)) (q (w 0x23b4094808100b2 0x183400c895f01f6 0x2c000897111ea 0x117438b81148037) (w 0x11200fc00101f6 0x16448789730ece 0x183400d887b003e 0x25c44ba895f01f6))) (q (q (w 0x64476801311ea 0x4e0058001002a 0x23fc05f80030039 0x4c4bc899b0386) (w 0x2da001c0090de2 0x23f4009c0010016 0xa6400381a68033 0x4644318063029e)) (q (w 0x3e403880fb0d86 0x2ca003c51f0002 0x6e48d89b11fa2 0x7600586190189) (w 0x5a400e8c5f1329 0x1b6438782230c92 0x3ac00580011312 0x218c14c80fb133e)))) (q (q (q (w 0x324247801b0002 0x3ec3618823022a 0x147c48d8007110e 0x23b400c8001002a) (w 0x3e2428f89010026 0xe00180390006 0x2684411853b0169 0x123407a80078af6)) (q (w 0x4a405b80138002 0x666b580010016 0x43068327005d 0x407a80b68037) (w 0x74c015401d8016 0x6e000860d0036 0x24f400e80170229 0x2dc008848d1112))) (q (q (w 0x5e00580010032 0x445d980550025 0x5c0058001016e 0x2c00080b71ab2) (w 0xc02786f1000a 0x160058001016e 0x1f5441d87ff0035 0x4636a83270f96)) (q (w 0x44016826909c9 0x459f8aad17b2 0x24a44ba82dd0252 0x243c4b8810302b2) (w 0x1409e8003009e 0x4600580090002 0x21ec5868269001d 0x243c59f848d0022)))))))) (q (q (q (w 0x25d4494813d02b2 0x24001804f000a 0x1444d840058002 0x16c4d6400f8a3e) (w 0x1a007c00f1356 0x3d428f893f091a 0x4a40058001016e 0x84018880c800f)) (q (w 0x123c1a98cf30a92 0x24fc4cf80ef0023 0x428f80b71312 0x32400840138016) (w 0x24fc4cf8013022a 0x428f80b71312 0x147c00388870016 0xc0028015001e))) (q (q (w 0x342898b22800f 0x1ac04e80db006e 0x4041851f1236 0x400380388003) (w 0x146c00a8003000a 0xd840b088f08003 0x1d7c04d890b0a42 0x25744ab8b39075e)) (w 0x48001026a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  intro h12 h15 h16 h28 h36 h42 h56 h59 h64 h79 h81 h100 h108 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2728370 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1040,Z1712,Z2645⟩,⟨⟨Z284,Z3955,Z284,Z284⟩,Z1216,(R u37 Z1913 37),Z2850⟩,⟨⟨Z528,Z4062,Z528,Z528⟩,Z1393,Z2181,(R u121 Z3132 121)⟩,⟨⟨Z923,Z4141,Z923,Z923⟩,Z1549,(R u15 Z2392 15),Z3316⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3703,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z1788 u36 36),(R u100 Z2683 100)⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z4003,(R (R Z378 u16 16) u136 136),(R (R Z378 u16 16) u136 136)⟩,(R u57 Z1239 57),(R u37 Z1970 37),Z2908⟩,⟨⟨(R Z643 u5 5),(R Z4081 u42 42),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1455 21),(R u108 (R u100 Z2266 100) 108),(R (R Z3182 u64 64) u190 190)⟩,⟨⟨Z945,Z4157,Z945,Z945⟩,(R u15 Z1569 15),Z2435,Z3376⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3824,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1128,(R u100 Z1854 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z447 65),Z4028,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1310 u28 28) u154 154),Z2026,(R u121 Z2937 121)⟩,⟨⟨Z723,Z4098,Z723,Z723⟩,Z1504,Z2333,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z981,Z1606,(R Z2562 u178 178),Z3498⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3914 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),(R u101 Z1889 101),Z2797⟩,⟨⟨Z504,Z4045,Z504,Z504⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u57 Z2080 57),(R u121 Z3027 121)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4125,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1529,Z2371,Z3297⟩,⟨Z1016,Z1650,Z2606,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3661,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1046 21),(R u100 Z1751 100),Z2651⟩,⟨⟨(R Z296 u69 69),Z3959,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1220,(R u101 Z1936 101),Z2886⟩,⟨⟨Z532,Z4066,Z532,Z532⟩,Z1425,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨⟨Z927,Z4145,Z927,Z927⟩,Z1553,(R u15 Z2400 15),Z3321⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3747,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1080 21),(R u100 Z1799 100),Z2688⟩,⟨⟨Z405,Z4011,Z405,Z405⟩,(R u57 Z1251 57),(R Z1983 u167 167),(R u57 Z2915 57)⟩,⟨⟨Z671,Z4085,Z671,Z671⟩,(R u85 Z1475 85),(R u37 Z2281 37),Z3199⟩,⟨⟨Z956,Z4161,Z956,Z956⟩,(R u15 Z1573 15),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3388⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3868,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1132 21),(R u108 (R u100 Z1861 100) 108),Z2771⟩,⟨⟨(R u12 Z460 12),Z4032,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1322,(R u100 Z2044 100),(R u121 Z2941 121)⟩,⟨⟨(R (R (R u15 Z747 15) u16 16) u143 143),Z4102,(R (R (R u15 Z747 15) u16 16) u143 143),(R (R (R u15 Z747 15) u16 16) u143 143)⟩,Z1511,Z2345,Z3257⟩,⟨(R Z985 u81 81),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z2573,Z3506⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3941,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1187,(R u101 Z1894 101),Z2806⟩,⟨⟨Z512,Z4049,Z512,Z512⟩,Z1369,(R u121 Z2100 121),(R u121 Z3038 121)⟩,⟨⟨Z896,(R Z4129 u56 56),Z896,Z896⟩,Z1536,Z2375,Z3301⟩,⟨Z1022,Z1655,(R (R Z2616 u59 59) u179 179),Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1052 21),Z1755,Z2675⟩,⟨⟨Z333,Z3985,Z333,Z333⟩,Z1224,(R u101 Z1941 101),Z2894⟩,⟨⟨(R u12 Z567 12),Z4071,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1433,(R u108 Z2250 108),Z3166⟩,⟨⟨(R Z931 u81 81),Z4149,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1558,Z2416,Z3325⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1103 85),Z1811,(R u100 Z2692 100)⟩,⟨⟨(R u1 Z414 1),Z4018,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1268 121),(R u101 Z1995 101),(R u57 Z2924 57)⟩,⟨⟨Z701,Z4089,Z701,Z701⟩,(R u85 Z1487 85),(R Z2299 u173 173),(R Z3207 u122 122)⟩,⟨⟨Z967,Z4165,Z967,Z967⟩,Z1584,(R u108 Z2474 108),Z3418⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3902,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1144 21),(R u37 Z1873 37),(R Z2777 u56 56)⟩,⟨⟨(R u12 Z473 12),Z4036,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1331,Z2051,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z818,(R Z4117 u42 42),Z818,Z818⟩,Z1515,Z2358,Z3261⟩,⟨Z990,Z1635,(R Z2588 u122 122),Z3522⟩⟩,⟨⟨⟨Z173,Z3946,Z173,Z173⟩,Z1194,(R u101 Z1901 101),(R Z2830 u56 56)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z4054 u42 42),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,Z1384,Z2112,Z3052⟩,⟨⟨Z901,Z4133,Z901,Z901⟩,Z1540,Z2383,Z3305⟩,⟨Z1028,(R u37 (R u1 Z1666 1) 37),Z2630,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3691,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1062 85),Z1765,(R u100 Z2679 100)⟩,⟨⟨Z353,(R Z3995 u42 42),Z353,Z353⟩,Z1228,(R u37 Z1960 37),Z2901⟩,⟨⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R Z4075 u56 56),(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140)⟩,(R Z1444 u76 76),(R u108 (R u100 Z2257 100) 108),Z3178⟩,⟨⟨Z936,Z4153,Z936,Z936⟩,Z1562,(R Z2431 u79 79),Z3352⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1108 85),(R u100 Z1848 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z440 65),Z4024,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1280 121),(R u101 Z2000 101),(R u57 Z2928 57)⟩,⟨⟨Z718,Z4094,Z718,Z718⟩,Z1496,(R u101 Z2317 101),Z3231⟩,⟨Z971,Z1597,(R u121 Z2516 121),Z3488⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3907 u42 42),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1166 85),(R u37 Z1879 37),Z2793⟩,⟨⟨Z492,Z4041,Z492,Z492⟩,(R Z1339 u122 122),(R u100 Z2056 100),(R u57 Z2951 57)⟩,⟨⟨(R (R Z826 u76 76) u79 79),(R Z4121 u42 42),(R (R Z826 u76 76) u79 79),(R (R Z826 u76 76) u79 79)⟩,Z1519,Z2367,Z3292⟩,⟨(R (R Z1011 u28 28) u148 148),Z1642,(R Z2593 u122 122),Z3546⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3951,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1205 u56 56),(R u37 Z1907 37),Z2840⟩,⟨⟨(R u12 Z521 12),Z4058,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1389,Z2152,(R u57 Z3111 57)⟩,⟨⟨Z908,(R Z4137 u56 56),Z908,Z908⟩,Z1544,Z2388,Z3310⟩,⟨Z1036,(R u101 (R u65 Z1692 65) 101),Z2641,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1041,(R (R Z1734 u36 36) u42 42),Z2646⟩,⟨⟨Z287,Z3956,Z287,Z287⟩,Z1217,(R u101 Z1933 101),Z2852⟩,⟨⟨(R u15 Z529 15),Z4063,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1421,Z2188,(R u121 Z3137 121)⟩,⟨⟨Z924,Z4142,Z924,Z924⟩,Z1550,Z2394,Z3317⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3742,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,(R u100 Z1796 100),Z2684⟩,⟨⟨Z400,Z4005,Z400,Z400⟩,(R u57 Z1242 57),(R u37 Z1971 37),Z2909⟩,⟨⟨Z654,(R Z4082 u42 42),Z654,Z654⟩,(R u21 Z1456 21),(R u108 (R Z2272 u76 76) 108),(R Z3183 u190 190)⟩,⟨⟨Z946,Z4158,Z946,Z946⟩,(R u15 Z1570 15),Z2437,Z3382⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3825,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1129,(R u108 (R u100 Z1855 100) 108),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z450 65),Z4029,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1311 u28 28) u154 154),(R (R Z2034 u36 36) u56 56),(R u121 Z2938 121)⟩,⟨⟨(R u15 Z743 15),Z4099,(R u15 Z743 15),(R u15 Z743 15)⟩,Z1506,Z2339,Z3246⟩,⟨Z982,Z1608,(R Z2563 u178 178),Z3500⟩⟩,⟨⟨⟨Z141,Z3915,Z141,Z141⟩,(R u85 Z1171 85),(R u101 Z1890 101),Z2802⟩,⟨⟨Z505,(R Z4046 u56 56),Z505,Z505⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2086 u42 42),(R u121 Z3029 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4126,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1530,Z2372,Z3298⟩,⟨Z1017,Z1651,Z2610,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1048 21),(R u100 Z1752 100),Z2656⟩,⟨⟨(R Z298 u69 69),Z3960,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1221,(R u101 Z1937 101),Z2887⟩,⟨⟨Z554,(R Z4068 u42 42),Z554,Z554⟩,Z1427,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3150 121)⟩,⟨⟨Z928,Z4146,Z928,Z928⟩,Z1554,(R u15 Z2401 15),Z3322⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3749,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1081 21),(R u100 Z1800 100),(R u100 Z2689 100)⟩,⟨⟨Z406,Z4013,Z406,Z406⟩,(R u57 Z1254 57),(R u101 Z1985 101),(R u57 Z2917 57)⟩,⟨⟨Z690,Z4086,Z690,Z690⟩,(R u85 Z1478 85),(R u37 Z2284 37),Z3204⟩,⟨⟨Z957,(R Z4162 u56 56),Z957,Z957⟩,Z1575,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3412⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3896,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1133 21),(R u108 (R u100 Z1862 100) 108),Z2772⟩,⟨⟨(R u12 Z462 12),Z4033,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1325,Z2045,(R u121 Z2942 121)⟩,⟨⟨(R (R (R u15 Z748 15) u16 16) u143 143),(R Z4114 u42 42),(R (R (R u15 Z748 15) u16 16) u143 143),(R (R (R u15 Z748 15) u16 16) u143 143)⟩,Z1512,Z2349,Z3258⟩,⟨(R Z986 u81 81),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2574,Z3517⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3943,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1188,(R u101 Z1895 101),Z2823⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4050,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,Z1372,(R u121 Z2102 121),(R u121 Z3039 121)⟩,⟨⟨Z897,Z4130,Z897,Z897⟩,Z1537,Z2377,Z3302⟩,⟨Z1023,Z1656,(R Z2617 u179 179),Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1057 21),Z1757,(R u100 Z2676 100)⟩,⟨⟨Z336,Z3987,Z336,Z336⟩,Z1225,Z1957,Z2896⟩,⟨⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),Z4072,(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140)⟩,Z1435,(R u108 (R u100 Z2251 100) 108),Z3167⟩,⟨⟨(R Z932 u81 81),(R Z4150 u56 56),(R Z932 u81 81),(R Z932 u81 81)⟩,(R u15 Z1559 15),Z2420,Z3327⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1104 85),Z1817,Z2700⟩,⟨⟨(R u1 Z415 1),Z4019,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u121 Z1271 121),(R u101 Z1996 101),(R u57 Z2925 57)⟩,⟨⟨Z709,Z4091,Z709,Z709⟩,(R u85 Z1488 85),(R u101 Z2304 101),(R Z3209 u122 122)⟩,⟨⟨Z968,Z4166,Z968,Z968⟩,Z1586,Z2485,Z3445⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3903,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1156 85),(R u37 Z1874 37),Z2790⟩,⟨⟨Z476,Z4037,Z476,Z476⟩,(R Z1336 u122 122),Z2053,(R u57 Z2947 57)⟩,⟨⟨Z819,(R Z4118 u42 42),Z819,Z819⟩,Z1516,Z2361,Z3262⟩,⟨Z992,Z1637,(R Z2589 u122 122),Z3524⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3947,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1196,(R u101 (R Z1904 u69 69) 101),Z2837⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4055,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,Z1386,(R u108 Z2144 108),(R Z3100 u122 122)⟩,⟨⟨Z903,Z4134,Z903,Z903⟩,Z1541,Z2385,Z3306⟩,⟨Z1029,(R u37 (R u1 Z1672 1) 37),Z2636,Z3610⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3694,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1064 85),Z1782,Z2680⟩,⟨⟨Z359,Z3997,Z359,Z359⟩,Z1229,(R u37 Z1961 37),Z2903⟩,⟨⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z4076,(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140)⟩,(R Z1445 u76 76),(R u108 (R u100 Z2260 100) 108),(R (R Z3179 u64 64) u190 190)⟩,⟨⟨Z941,(R Z4154 u56 56),Z941,Z941⟩,(R u15 Z1563 15),(R Z2432 u79 79),Z3353⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3820,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1109 85),(R u108 (R u100 Z1849 100) 108),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z441 65),Z4025,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1288,Z2009,(R (R (R u57 Z2929 57) u59 59) u185 185)⟩,⟨⟨Z719,(R Z4095 u56 56),Z719,Z719⟩,Z1500,(R u101 Z2320 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z972,(R Z1600 u79 79),(R Z2537 u81 81),Z3489⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3908,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1167 85),(R u37 Z1880 37),Z2794⟩,⟨⟨Z495,Z4042,Z495,Z495⟩,(R Z1340 u122 122),Z2057,(R u57 Z2953 57)⟩,⟨⟨(R (R Z828 u76 76) u79 79),(R Z4122 u42 42),(R (R Z828 u76 76) u79 79),(R (R Z828 u76 76) u79 79)⟩,Z1521,Z2368,Z3293⟩,⟨(R (R Z1013 u28 28) u148 148),Z1643,Z2594,Z3547⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3952,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1206 u56 56),(R u37 Z1908 37),Z2841⟩,⟨⟨(R u12 Z522 12),Z4059,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1390,(R u108 Z2156 108),(R u57 Z3112 57)⟩,⟨⟨Z920,Z4138,Z920,Z920⟩,Z1545,(R u15 Z2389 15),Z3311⟩,⟨Z1037,(R u101 (R u65 Z1698 65) 101),Z2642,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3649,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1044 21),(R u100 Z1749 100),Z2647⟩,⟨⟨Z288,(R Z3957 u56 56),Z288,Z288⟩,Z1218,(R u101 Z1934 101),Z2856⟩,⟨⟨(R u15 Z530 15),Z4064,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1422,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨⟨Z925,Z4143,Z925,Z925⟩,Z1551,(R u15 Z2395 15),Z3318⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3745,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1077 21),(R u100 Z1797 100),(R u100 Z2685 100)⟩,⟨⟨Z402,Z4006,Z402,Z402⟩,(R u57 Z1245 57),(R u37 Z1972 37),Z2910⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4083,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,(R u21 Z1458 21),Z2276,(R (R Z3184 u64 64) u190 190)⟩,⟨⟨Z953,Z4159,Z953,Z953⟩,Z1571,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3385⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1130 21),(R u108 (R u100 Z1858 100) 108),Z2753⟩,⟨⟨Z455,(R Z4030 u56 56),Z455,Z455⟩,(R (R Z1312 u28 28) u154 154),(R u100 Z2042 100),(R u121 Z2939 121)⟩,⟨⟨(R (R (R u15 Z745 15) u16 16) u143 143),Z4100,(R (R (R u15 Z745 15) u16 16) u143 143),(R (R (R u15 Z745 15) u16 16) u143 143)⟩,Z1507,Z2343,Z3247⟩,⟨(R Z983 u81 81),(R (R (R Z1627 u16 16) u28 28) u160 160),(R Z2565 u178 178),Z3501⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3916,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1180,(R u101 Z1891 101),Z2803⟩,⟨⟨(R Z506 u76 76),Z4047,(R Z506 u76 76),(R Z506 u76 76)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2093 121),(R u121 Z3036 121)⟩,⟨⟨Z883,Z4127,Z883,Z883⟩,Z1532,Z2373,Z3299⟩,⟨Z1020,Z1653,Z2613,Z3557⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3665,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1049 21),(R u100 Z1753 100),Z2662⟩,⟨⟨(R u15 Z309 15),Z3981,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1222,(R u101 Z1938 101),Z2888⟩,⟨⟨Z558,Z4069,Z558,Z558⟩,Z1429,Z2214,Z3155⟩,⟨⟨Z929,Z4147,Z929,Z929⟩,(R u15 Z1556 15),Z2411,Z3323⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1083 21),(R u100 Z1801 100),(R u100 Z2690 100)⟩,⟨⟨(R u1 Z408 1),Z4015,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1256,(R u101 Z1986 101),(R u57 Z2918 57)⟩,⟨⟨(R (R Z693 u16 16) u142 142),Z4087,(R (R Z693 u16 16) u142 142),(R (R Z693 u16 16) u142 142)⟩,(R u85 Z1481 85),(R u37 Z2290 37),(R Z3205 u122 122)⟩,⟨⟨Z959,(R Z4163 u56 56),Z959,Z959⟩,Z1580,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3413⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3898,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1140 21),(R u108 (R u100 Z1864 100) 108),Z2773⟩,⟨⟨(R u12 Z470 12),Z4034,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1326,Z2047,(R u121 Z2943 121)⟩,⟨⟨(R (R (R u15 Z749 15) u16 16) u143 143),(R Z4115 u42 42),(R (R (R u15 Z749 15) u16 16) u143 143),(R (R (R u15 Z749 15) u16 16) u143 143)⟩,Z1513,(R Z2351 u42 42),Z3259⟩,⟨(R Z988 u81 81),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2580,Z3519⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3944,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1190,(R u101 Z1896 101),Z2824⟩,⟨⟨(R u12 Z515 12),Z4051,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1373,(R u121 Z2106 121),(R u121 Z3040 121)⟩,⟨⟨Z898,Z4131,Z898,Z898⟩,Z1538,Z2379,Z3303⟩,⟨Z1026,Z1657,(R (R Z2618 u59 59) u179 179),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1758,Z2677⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z3989,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,Z1226,Z1958,Z2899⟩,⟨⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z4073,(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140)⟩,Z1438,(R u108 Z2252 108),Z3168⟩,⟨⟨(R Z933 u81 81),Z4151,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1560,Z2425,Z3328⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1106 85),(R u100 Z1845 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z434 65),Z4020,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1274 121),(R u101 Z1998 101),(R u57 Z2926 57)⟩,⟨⟨Z710,Z4092,Z710,Z710⟩,(R u85 Z1490 85),(R u101 Z2310 101),(R Z3210 u122 122)⟩,⟨⟨Z969,Z4167,Z969,Z969⟩,Z1588,Z2488,Z3446⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3904,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1157 85),(R u37 Z1875 37),Z2791⟩,⟨⟨(R Z484 u42 42),(R Z4039 u42 42),(R Z484 u42 42),(R Z484 u42 42)⟩,(R Z1337 u122 122),(R u100 Z2054 100),(R u57 Z2948 57)⟩,⟨⟨Z823,(R Z4119 u42 42),Z823,Z823⟩,Z1517,Z2362,Z3263⟩,⟨Z995,Z1639,(R Z2591 u122 122),Z3525⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3948,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1199,Z1905,Z2838⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4056,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,Z1387,(R u108 Z2147 108),Z3105⟩,⟨⟨Z904,Z4135,Z904,Z904⟩,Z1542,(R u15 Z2386 15),Z3307⟩,⟨Z1030,(R u37 (R u1 Z1677 1) 37),Z2639,Z3613⟩⟩⟩,⟨⟨⟨⟨Z35,Z3696,Z35,Z35⟩,(R u85 Z1066 85),Z1785,(R u100 Z2681 100)⟩,⟨⟨Z360,Z3999,Z360,Z360⟩,Z1230,(R u37 Z1962 37),Z2906⟩,⟨⟨Z618,Z4077,Z618,Z618⟩,(R Z1446 u76 76),(R u108 Z2261 108),(R (R Z3180 u64 64) u190 190)⟩,⟨⟨Z943,(R Z4155 u56 56),Z943,Z943⟩,(R u15 Z1565 15),(R Z2433 u79 79),Z3359⟩⟩,⟨⟨⟨Z87,Z3821,Z87,Z87⟩,(R u85 Z1111 85),(R u100 Z1851 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z443 65),Z4026,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1305,Z2011,(R u121 Z2935 121)⟩,⟨⟨Z720,(R Z4096 u56 56),Z720,Z720⟩,Z1501,Z2329,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z979,(R Z1603 u79 79),Z2541,Z3491⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3909,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1168 85),(R u37 Z1882 37),Z2795⟩,⟨⟨Z502,Z4043,Z502,Z502⟩,Z1341,Z2064,(R u57 Z2955 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4123 u42 42),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1525,Z2369,Z3294⟩,⟨(R (R Z1014 u28 28) u148 148),Z1646,Z2600,Z3548⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3953,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1213,(R u37 Z1910 37),Z2842⟩,⟨⟨(R u15 Z524 15),Z4060,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1391,(R Z2168 u122 122),(R u57 Z3117 57)⟩,⟨⟨Z921,Z4139,Z921,Z921⟩,Z1546,Z2390,Z3313⟩,⟨Z1038,(R u101 (R u65 Z1703 65) 101),Z2643,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3651,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1045 21),(R u100 Z1750 100),Z2649⟩,⟨⟨Z291,Z3958,Z291,Z291⟩,Z1219,(R u101 Z1935 101),Z2858⟩,⟨⟨(R u15 Z531 15),Z4065,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1424,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3143 121)⟩,⟨⟨Z926,(R Z4144 u56 56),Z926,Z926⟩,Z1552,Z2399,Z3319⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3746,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1078 21),(R u100 Z1798 100),Z2686⟩,⟨⟨Z404,(R Z4009 u56 56),Z404,Z404⟩,(R u57 Z1248 57),(R u37 Z1974 37),Z2911⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4084,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u21 Z1462 21),(R u37 Z2278 37),Z3198⟩,⟨⟨Z954,Z4160,Z954,Z954⟩,(R u15 Z1572 15),(R (R (R Z2457 u16 16) u44 44) u176 176),Z3386⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1131 21),(R u108 (R u100 Z1859 100) 108),Z2770⟩,⟨⟨Z459,Z4031,Z459,Z459⟩,(R (R Z1314 u28 28) u154 154),(R u100 Z2043 100),(R u121 Z2940 121)⟩,⟨⟨(R (R (R u15 Z746 15) u16 16) u143 143),Z4101,(R (R (R u15 Z746 15) u16 16) u143 143),(R (R (R u15 Z746 15) u16 16) u143 143)⟩,Z1510,Z2344,Z3252⟩,⟨(R Z984 u81 81),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2567 u178 178),Z3505⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3917,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1182,(R u101 Z1892 101),Z2804⟩,⟨⟨(R Z507 u76 76),Z4048,(R Z507 u76 76),(R Z507 u76 76)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2096 121),(R u121 Z3037 121)⟩,⟨⟨Z894,Z4128,Z894,Z894⟩,Z1533,Z2374,Z3300⟩,⟨Z1021,Z1654,(R (R Z2615 u59 59) u179 179),Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1050 21),(R u100 Z1754 100),Z2674⟩,⟨⟨(R Z323 u5 5),Z3983,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1223,(R u101 Z1939 101),Z2889⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4070,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,Z1431,Z2222,Z3158⟩,⟨⟨(R Z930 u81 81),Z4148,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1557,Z2414,Z3324⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1085 21),Z1808,Z2691⟩,⟨⟨(R u1 Z411 1),Z4017,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1265 121),(R u101 Z1987 101),(R u57 Z2923 57)⟩,⟨⟨Z698,Z4088,Z698,Z698⟩,(R u85 Z1482 85),(R u37 Z2291 37),(R Z3206 u122 122)⟩,⟨⟨Z962,(R Z4164 u56 56),Z962,Z962⟩,Z1583,(R u108 Z2468 108),Z3417⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3901,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1142 21),(R u100 Z1867 100),(R Z2776 u56 56)⟩,⟨⟨(R u12 Z471 12),Z4035,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1328,(R u100 Z2049 100),(R u121 Z2944 121)⟩,⟨⟨Z817,(R Z4116 u42 42),Z817,Z817⟩,Z1514,(R Z2354 u42 42),Z3260⟩,⟨Z989,Z1634,Z2586,Z3521⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3945,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1193,(R u101 Z1898 101),(R Z2829 u56 56)⟩,⟨⟨(R u12 Z516 12),Z4052,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1375,(R u121 Z2109 121),(R u121 Z3041 121)⟩,⟨⟨Z899,Z4132,Z899,Z899⟩,Z1539,Z2382,Z3304⟩,⟨Z1027,Z1658,(R (R Z2619 u59 59) u179 179),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1060 85),Z1763,Z2678⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3990,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1227,(R u37 Z1959 37),Z2900⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z4074,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,(R Z1443 u76 76),(R u108 (R u100 Z2254 100) 108),Z3175⟩,⟨⟨(R Z934 u81 81),Z4152,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u15 Z1561 15),(R Z2430 u79 79),Z3351⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1107 85),(R u108 (R u100 Z1846 100) 108),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z437 65),(R Z4023 u42 42),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1277 121),(R u101 Z1999 101),(R u57 Z2927 57)⟩,⟨⟨Z712,Z4093,Z712,Z712⟩,(R u85 Z1493 85),(R u101 Z2311 101),Z3211⟩,⟨Z970,Z1592,(R u57 Z2490 57),Z3447⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3905,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1159 85),(R u37 Z1876 37),Z2792⟩,⟨⟨Z491,Z4040,Z491,Z491⟩,(R Z1338 u122 122),(R u100 Z2055 100),(R u57 Z2950 57)⟩,⟨⟨(R (R Z825 u76 76) u79 79),(R (R Z4120 u42 42) u56 56),(R (R Z825 u76 76) u79 79),(R (R Z825 u76 76) u79 79)⟩,Z1518,Z2365,Z3291⟩,⟨Z1001,Z1641,(R Z2592 u122 122),Z3545⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z3950 u42 42),(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z1204 u56 56),(R u37 Z1906 37),Z2839⟩,⟨⟨(R u12 Z520 12),Z4057,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1388,Z2150,(R u57 Z3106 57)⟩,⟨⟨Z906,Z4136,Z906,Z906⟩,Z1543,Z2387,Z3308⟩,⟨Z1032,(R u37 (R u1 Z1678 1) 37),Z2640,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3697,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1068 85),(R Z1787 u36 36),Z2682⟩,⟨⟨(R (R Z375 u16 16) u136 136),Z4001,(R (R Z375 u16 16) u136 136),(R (R Z375 u16 16) u136 136)⟩,Z1235,(R u37 Z1969 37),Z2907⟩,⟨⟨Z625,Z4078,Z625,Z625⟩,(R u21 Z1449 21),(R u108 (R u100 Z2263 100) 108),(R (R Z3181 u64 64) u190 190)⟩,⟨⟨Z944,Z4156,Z944,Z944⟩,Z1566,(R Z2434 u79 79),Z3373⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,(R u85 Z1112 85),(R u108 (R u100 Z1853 100) 108),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z446 65),Z4027,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1309 u28 28) u154 154),Z2020,(R u121 Z2936 121)⟩,⟨⟨Z722,Z4097,Z722,Z722⟩,Z1503,Z2332,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z980,(R Z1605 u79 79),Z2548,Z3495⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3913,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1169 85),(R u37 (R Z1888 u5 5) 37),Z2796⟩,⟨⟨Z503,Z4044,Z503,Z503⟩,Z1358,(R u57 Z2076 57),(R u121 Z3026 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4124,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1527,Z2370,Z3295⟩,⟨(R (R Z1015 u28 28) u148 148),Z1647,Z2604,Z3550⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3954,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1215,(R u37 Z1911 37),Z2849⟩,⟨⟨(R u15 Z525 15),(R Z4061 u56 56),(R u15 Z525 15),(R u15 Z525 15)⟩,Z1392,Z2170,(R u57 Z3118 57)⟩,⟨⟨Z922,Z4140,Z922,Z922⟩,Z1547,(R u15 Z2391 15),Z3315⟩,⟨Z1039,(R u101 (R u65 Z1704 65) 101),Z2644,Z3641⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
