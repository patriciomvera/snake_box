import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2690536 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362632278) (lf 57349) (lf 57349)) (lf 792726454291169416) (lf 98531217821735768159698950) (lf 9076870068535266394278)) (node (node (lf 7379382255801213173892) (lf 14362001475) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 35737416605737) (lf 5436465223) (lf 62129789599792)) (node (lf 14429905055) (lf 4094124083) (lf 51132995624981) (lf 3178761)) (node (lf 24741763391493) (lf 35738154827808) (lf 6510338127) (lf 98965710602256))) (node (node (node (lf 4630585349) (lf 116559507521576) (lf 4630585349) (lf 4630585349)) (lf 1532079) (lf 43985364631620) (lf 1049465172316979368)) (node (node (lf 1187857) (lf 125357748158536) (lf 1187857) (lf 1187857)) (lf 106114751766697) (lf 16040714383) (lf 679987)) (node (lf 4093911067) (lf 35738221977645) (lf 6308946002) (lf 3178801)) (node (lf 99517413499013) (lf 565315) (lf 122609976598687) (lf 1335448))) (node (node (node (lf 2617319431) (lf 125356405981236) (lf 2617319431) (lf 2617319431)) (lf 12684992677) (lf 876635) (lf 7584194605)) (node (node (lf 1728659) (lf 131955757547606) (lf 1728659) (lf 1728659)) (lf 3959873587) (lf 101553901350691461298487312) (lf 16443547829)) (node (lf 4362346527) (lf 35738356244511) (lf 16846151899) (lf 3293511)) (node (lf 88859811084653856798556166) (lf 46734412128261) (lf 9445746397716005126304) (lf 10603487262))) (node (node (node (lf 9740205138888510980100) (lf 131953610063926) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879702671) (lf 6241755205) (lf 7584211023)) (node (lf 810731505810817156) (lf 134702859460773) (lf 8855378520966094717072) (lf 901182)) (node (lf 123705863905425) (lf 106115691405471) (lf 6241820749) (lf 3342691)) (node (lf 22542605918217) (lf 8412634141899923931268) (lf 128108474179749) (lf 131951999451166)))) (node (node (node (node (lf 1204357) (lf 15435874339) (lf 1204357) (lf 1204357)) (lf 1044931881915941000) (lf 127008023060679) (lf 9076870067985174806694)) (node (node (lf 112161729937549) (lf 15301640259) (lf 112161729937549) (lf 112161729937549)) (lf 62126769446957) (lf 7449731143) (lf 141303419347177)) (node (lf 963870386419810438) (lf 12685107379) (lf 46734747664404) (lf 3260709)) (node (lf 55528088969221) (lf 141300197744817) (lf 6376087583) (lf 13087408144))) (node (node (node (lf 9463472261) (lf 126455112319016) (lf 9463472261) (lf 9463472261)) (lf 1053944579064430754) (lf 43985364615176) (lf 893035)) (node (node (lf 7674638256168252850316) (lf 117661971955796) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751733905) (lf 62127843434569) (lf 2007267)) (node (lf 4093911061) (lf 4362575917) (lf 14967038151) (lf 3309875)) (node (lf 6641602578041397330052) (lf 1614019) (lf 53332690051105) (lf 12886147136))) (node (node (node (lf 1122439) (lf 131953475846196) (lf 1122439) (lf 1122439)) (lf 15906349229) (lf 1794253) (lf 7315497005)) (node (node (lf 46732801122323) (lf 15772418144) (lf 46732801122323) (lf 46732801122323)) (lf 12550840499) (lf 132506252353743) (lf 16577650871)) (node (lf 53330676293663) (lf 4362592311) (lf 53332555817045) (lf 3260747)) (node (lf 127005338443943) (lf 97926681115943859833552900) (lf 6913040483) (lf 100066161770526))) (node (node (node (lf 110511187370119) (lf 116561118134336) (lf 110511187370119) (lf 110511187370119)) (lf 16040452263) (lf 14027432133) (lf 110620845065368920025317422)) (node (lf 14429659283) (lf 1098977826827436180) (lf 6107603027) (lf 17248944352)) (node (lf 1008911880453079192) (lf 105015911309471) (lf 123709890978005) (lf 3211631)) (node (lf 22542538801160) (lf 47834058006599) (lf 9003056068993060733092) (lf 12214255651)))) (node (node (node (node (lf 1335431) (lf 1925283) (lf 1335431) (lf 1335431)) (lf 876591) (lf 127008023044231) (lf 132506789404873)) (node (node (lf 113809185431687) (lf 1925187) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446929) (lf 14027448519) (lf 9445818464107210014928)) (node (lf 87971199090824) (lf 9224227824150620029082) (lf 990909030104334484) (lf 3227943)) (node (lf 88255274378863047984037892) (lf 141300197630113) (lf 6375989279) (lf 123154966773776))) (node (node (node (lf 10000375941) (lf 100067638165556) (lf 10000375941) (lf 10000375941)) (lf 7315267629) (lf 1044949476249747652) (lf 1958123)) (node (node (lf 3422724115) (lf 14227955796) (lf 3422724115) (lf 3422724115)) (lf 7084346957107568115856) (lf 44535388905489) (lf 2023651)) (node (lf 1302559) (lf 499765) (lf 6376104027) (lf 3350935)) (node (lf 30239724216359) (lf 1613893) (lf 53332622835744) (lf 14228324436))) (node (node (node (lf 1368199) (lf 109963377180726) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 1925327) (lf 132507057627309)) (node (node (lf 46732801122309) (lf 15772450916) (lf 46732801122309) (lf 46732801122309)) (lf 12550824083) (lf 132506252353741) (lf 884828)) (node (lf 53330676293649) (lf 4228341815) (lf 6241869909) (lf 3211601)) (node (lf 127005875364007) (lf 125908377215173) (lf 59930162520133) (lf 109961766567966))) (node (node (node (lf 92919001325701) (lf 126456722931776) (lf 92919001325701) (lf 92919001325701)) (lf 8781505959783715618958) (lf 14832738501) (lf 1080995317913796814)) (node (lf 12282175623) (lf 34638307680295) (lf 102157552558725185994768402) (lf 3187075)) (node (lf 417827) (lf 860289795624386718) (lf 123160135155916) (lf 3342703)) (node (lf 92919941079177) (lf 47833655336967) (lf 61029808136231) (lf 1597475)))) (node (node (node (node (lf 873787397950718084) (lf 105564391079976) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417379) (lf 1646665) (lf 132506789388457)) (node (node (lf 783713206245908614) (lf 16107724912) (lf 783713206245908614) (lf 783713206245908614)) (lf 106114751783081) (lf 14966972615) (lf 9445818464106941382832)) (node (lf 102265185853586) (lf 4362575931) (lf 1098999269653250196) (lf 3195179)) (node (lf 125905692598437) (lf 9445602264933595480224) (lf 123710025162959) (lf 15771762704))) (node (node (node (lf 13221666949) (lf 109963242962996) (lf 13221666949) (lf 13221666949)) (lf 11879686309) (lf 1044949476249747592) (lf 7584194661)) (node (node (lf 10403094675) (lf 125358687682646) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 62127843385361) (lf 1859763)) (node (lf 14966841503) (lf 105565801365676) (lf 423388948615282714) (lf 3342661)) (node (lf 56627600613383) (lf 55531042054213) (lf 123709890896033) (lf 15436284006))) (node (node (node (lf 22541129293831) (lf 125356540198966) (lf 22541129293831) (lf 22541129293831)) (lf 7449468967) (lf 1679437) (lf 1957999)) (node (node (lf 99516071190661) (lf 131956831289446) (lf 99516071190661) (lf 99516071190661)) (lf 32988906012708) (lf 132505178546321) (lf 7248511036)) (node (lf 106113677910161) (lf 4228309023) (lf 6510321749) (lf 3318163)) (node (lf 8486285992611741450374) (lf 117111747289221) (lf 59380406698020) (lf 125354929586206))) (node (node (node (lf 110511187435657) (lf 13422362691) (lf 110511187435657) (lf 110511187435657)) (lf 62125695688745) (lf 14832738445) (lf 62129856946257)) (node (lf 14429708435) (lf 4161200166) (lf 14698602707) (lf 3260675)) (node (lf 1466531) (lf 35738289143856) (lf 6510338139) (lf 10201726992)) (node (lf 97318121808009) (lf 56630151012359) (lf 60480052314150) (lf 13423108168))))) (node (node (node (node (node (lf 155655) (lf 15033720928) (lf 155655) (lf 155655)) (lf 1044931881915957412) (lf 118211393167559) (lf 8781695141208057757862)) (node (node (lf 7379454313395251101828) (lf 14362894422) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 26941055115281) (lf 6376005711) (lf 62129655382064)) (node (lf 14429905031) (lf 4228341811) (lf 51132995510293) (lf 3178789)) (node (lf 55528357437477) (lf 106115691421873) (lf 6510338079) (lf 100065222246416))) (node (node (node (lf 2483200005) (lf 117659019165736) (lf 2483200005) (lf 2483200005)) (lf 1925295) (lf 360328107062231048) (lf 1080992019110232232)) (node (node (lf 6493974569610265067656) (lf 126457259802696) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833321) (lf 8781650092566125265038) (lf 6577340466)) (node (lf 6241394715) (lf 4362575925) (lf 5839142982) (lf 3309873)) (node (lf 125906229502117) (lf 581699) (lf 1004422578034032798) (lf 11275534376))) (node (node (node (lf 4764803079) (lf 126455917625396) (lf 4764803079) (lf 4764803079)) (lf 11611185293) (lf 12175328519692063703106) (lf 62129722466349)) (node (node (lf 1220629) (lf 125359358771296) (lf 1220629) (lf 1220629)) (lf 3691405331) (lf 123709085573321) (lf 16443416757)) (node (lf 6509830175) (lf 4362592315) (lf 14967070875) (lf 3162443)) (node (lf 88859811120685952352403462) (lf 55531042021381) (lf 1153045214564843680) (lf 10940039198))) (node (node (node (lf 84122371432583) (lf 12885450816) (lf 84122371432583) (lf 84122371432583)) (lf 16040468655) (lf 7315497029) (lf 7584210991)) (node (lf 954846693886673028) (lf 846776247694688404) (lf 8855446076609906966672) (lf 770110)) (node (lf 123708011454617) (lf 106115691372719) (lf 6241820749) (lf 3178861)) (node (lf 26940786663433) (lf 8412670170696942895236) (lf 9003074085041039229124) (lf 11275624488)))) (node (node (node (node (lf 1335429) (lf 15436374118) (lf 1335429) (lf 1335429)) (lf 385069) (lf 118210990497927) (lf 132506789404901)) (node (node (lf 112161729912964) (lf 15302418532) (lf 112161729912964) (lf 112161729912964)) (lf 35737416572945) (lf 7449862223) (lf 132507057660081)) (node (lf 10805780629) (lf 12685107355) (lf 50583239688212) (lf 3309861)) (node (lf 55528894341157) (lf 106115557105825) (lf 6376054863) (lf 109960827043856))) (node (node (node (lf 10000343173) (lf 11275165736) (lf 10000343173) (lf 10000343173)) (lf 1417261) (lf 114912455614661) (lf 909419)) (node (node (lf 7674638256168252850312) (lf 123159530176596) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607913) (lf 53331750412305) (lf 2007251)) (node (lf 6241394709) (lf 532541) (lf 16577716439) (lf 3326259)) (node (lf 8412490009117514285188) (lf 1630403) (lf 53332622934096) (lf 1245251))) (node (node (node (lf 11208302727) (lf 105565330604086) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 1925325) (lf 110016382146554406048989228)) (node (node (lf 3556941829) (lf 131956428636256) (lf 3556941829) (lf 3556941829)) (lf 12148170899) (lf 123709085573265) (lf 16846119099)) (node (lf 4362346513) (lf 35738356146207) (lf 6510321755) (lf 3293515)) (node (lf 100616656707719) (lf 117111747322053) (lf 106993846205060452603936802) (lf 105563719991326))) (node (node (node (lf 110512261111943) (lf 117660629778496) (lf 110512261111943) (lf 110512261111943)) (lf 12819226767) (lf 14832771277) (lf 132507192058063)) (node (lf 10671562887) (lf 9002857884217955877012) (lf 5704933395) (lf 17248944320)) (node (lf 1335331) (lf 105015642808479) (lf 123709890928845) (lf 3244399)) (node (lf 26391030841352) (lf 56630151028807) (lf 9003074083391570215076) (lf 12215148598)))) (node (node (node (node (lf 1597575) (lf 16107462768) (lf 1597575) (lf 1597575)) (lf 876603) (lf 7896134315035445444742) (lf 132506789404841)) (node (node (lf 96217938927759) (lf 1597547) (lf 96217938927759) (lf 96217938927759)) (lf 91880723694654925561987088) (lf 14966989007) (lf 9445818464107210014896)) (node (lf 1269787) (lf 1548349) (lf 1098999269653364884) (lf 3309863)) (node (lf 88255274414894044026257412) (lf 869299194305052832) (lf 105784551419033653416149022) (lf 125353990062096))) (node (node (node (lf 11074117765) (lf 105565196386356) (lf 11074117765) (lf 11074117765)) (lf 4094009381) (lf 936859236700815496) (lf 1925347)) (node (node (lf 5570207763) (lf 15772319828) (lf 5570207763) (lf 5570207763)) (lf 8855301943827497320616) (lf 53331750395921) (lf 2023635)) (node (lf 34636831121435) (lf 499757) (lf 6241869907) (lf 3178821)) (node (lf 56628003282983) (lf 46734412161093) (lf 53332488618016) (lf 14362542166))) (node (node (node (lf 1630343) (lf 116560447045686) (lf 1630343) (lf 1630343)) (lf 4228259887) (lf 1794243) (lf 130307497500845)) (node (node (lf 99516071190675) (lf 131956697071716) (lf 99516071190675) (lf 99516071190675)) (lf 1482805) (lf 123709085556881) (lf 884796)) (node (lf 88521357598865) (lf 4228341791) (lf 761947) (lf 3277139)) (node (lf 127005875298439) (lf 117111478853765) (lf 59930162520101) (lf 116558836432926))) (node (node (node (lf 110511187370117) (lf 12885778496) (lf 110511187370117) (lf 110511187370117)) (lf 1450033) (lf 15906480325) (lf 1080995317913600174)) (node (lf 14429659271) (lf 34088551858214) (lf 14430150867) (lf 3195139)) (node (lf 811043) (lf 1581121) (lf 121510666338508) (lf 3252619)) (node (lf 128104447402149) (lf 56629748359175) (lf 60480052543558) (lf 1335363)))) (node (node (node (node (lf 1089541) (lf 11274838056) (lf 1089541) (lf 1089541)) (lf 1532077) (lf 40136939708425) (lf 128108474212521)) (node (node (lf 927828394321764486) (lf 116561655005256) (lf 927828394321764486) (lf 927828394321764486)) (lf 132503030849705) (lf 16040714439) (lf 9445818463007429755056)) (node (lf 119857371898002) (lf 4094124085) (lf 1761367) (lf 3244331)) (node (lf 99517145063557) (lf 1153027620231053472) (lf 123710025162911) (lf 131951059927056))) (node (node (node (lf 13221798021) (lf 116560312827956) (lf 13221798021) (lf 13221798021)) (lf 12685025453) (lf 1044949476249731208) (lf 62129722662989)) (node (node (lf 14161191059) (lf 126458199326806) (lf 14161191059) (lf 14161191059)) (lf 3691421747) (lf 62128917192721) (lf 1728691)) (node (lf 8191210140627843104910) (lf 103916332548268) (lf 14967087323) (lf 3162439)) (node (lf 56628540203047) (lf 46734143692805) (lf 1153045214564942032) (lf 1245291))) (node (node (node (lf 40134925950983) (lf 126456051843126) (lf 40134925950983) (lf 40134925950983)) (lf 7449600047) (lf 5436448837) (lf 7584211047)) (node (node (lf 117108257235077) (lf 16107044971) (lf 117108257235077) (lf 117108257235077)) (lf 32988906012692) (lf 132506252353681) (lf 7248511036)) (node (lf 123705863954577) (lf 4228243487) (lf 6510321741) (lf 3162467)) (node (lf 8486322024707295297670) (lf 125907840311429) (lf 55531914428452) (lf 126454441230366))) (node (node (node (lf 110512261177481) (lf 13423370312) (lf 110512261177481) (lf 110512261177481)) (lf 35737416622097) (lf 15906480269) (lf 62129856946225)) (node (lf 14429905043) (lf 12819292327) (lf 14430134419) (lf 3293443)) (node (lf 1859747) (lf 35738289143840) (lf 53332690001999) (lf 86871082516496)) (node (lf 128104984289445) (lf 56630687883271) (lf 128108608413863) (lf 14227767331))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15301640227) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044928033423917192) (lf 127007486189767) (lf 9076843046387410583718)) (node (node (lf 5167521805) (lf 15033172035) (lf 5167521805) (lf 5167521805)) (lf 62125695672361) (lf 7449747535) (lf 132507192107217)) (node (lf 819742003801768070) (lf 279256166205636634) (lf 50583239802948) (lf 3195173)) (node (lf 29139809902597) (lf 106115691421857) (lf 6376087639) (lf 105562780467216))) (node (node (node (lf 4630683653) (lf 123156577386536) (lf 4630683653) (lf 4630683653)) (lf 1532067) (lf 40136872591368) (lf 1080992018976014504)) (node (node (lf 7674566190327676371080) (lf 15772221512) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766673) (lf 1712209) (lf 2023669)) (node (lf 4093861909) (lf 4362575925) (lf 6308945990) (lf 3326257)) (node (lf 125905692565637) (lf 680003) (lf 1843297) (lf 12080840756))) (node (node (node (lf 4765048839) (lf 12080472116) (lf 4765048839) (lf 4765048839)) (lf 15906218149) (lf 1695949) (lf 7315693645)) (node (node (lf 3556941843) (lf 126458870415456) (lf 3556941843) (lf 3556941843)) (lf 92484965266054652776169490) (lf 132505178595529) (lf 16577781975)) (node (lf 35736342749201) (lf 35738356211759) (lf 9224371956933029675162) (lf 3195211)) (node (lf 100617059377319) (lf 97926090784102505085681668) (lf 1153045214430625952) (lf 92369580261406))) (node (node (node (lf 110510650499207) (lf 13087801408) (lf 110510650499207) (lf 110510650499207)) (lf 12819226791) (lf 7315628109) (lf 7449927759)) (node (lf 10671562899) (lf 1098981675319574692) (lf 1728595) (lf 7382745150)) (node (lf 123708011454609) (lf 106115691372703) (lf 761941) (lf 3309933)) (node (lf 26391030841380) (lf 8412670172895966150788) (lf 9003074085041039229092) (lf 12080021539)))) (node (node (node (node (lf 1597573) (lf 1925155) (lf 1597573) (lf 1597573)) (lf 483373) (lf 127007083520135) (lf 128108608659657)) (node (node (lf 87420906365063) (lf 15435874371) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446953) (lf 7449731087) (lf 141303419314353)) (node (lf 10268876937) (lf 16845873339) (lf 121510330671253) (lf 3326245)) (node (lf 55528894275589) (lf 141300197728433) (lf 52232641437727) (lf 116557896908816))) (node (node (node (lf 11074084997) (lf 15771959336) (lf 11074084997) (lf 11074084997)) (lf 3288703013) (lf 110514274869385) (lf 876643)) (node (node (lf 7674638256168252833928) (lf 125358553464916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030800529) (lf 53331750395977) (lf 2007219)) (node (lf 6241624097) (lf 4094074925) (lf 1108007568553951430) (lf 3211583)) (node (lf 8412526040113556504708) (lf 1728707) (lf 53332622934048) (lf 1597592))) (node (node (node (lf 13355786375) (lf 12214362166) (lf 13355786375) (lf 13355786375)) (lf 8707709976289488437388) (lf 1695939) (lf 132507057823949)) (node (node (lf 5704425477) (lf 126459138850916) (lf 5704425477) (lf 5704425477)) (lf 12550856883) (lf 123709085556937) (lf 138004414546106)) (node (lf 6509830161) (lf 4362592303) (lf 6510321755) (lf 3342667)) (node (lf 127005875314855) (lf 125907840344261) (lf 15504023779) (lf 10603749406))) (node (node (node (lf 84122371432581) (lf 123158187999296) (lf 84122371432581) (lf 84122371432581)) (lf 16040583343) (lf 15906513101) (lf 132507192058031)) (node (lf 12282224793) (lf 1098981675319459988) (lf 6107619411) (lf 17248813248)) (node (lf 303139) (lf 864796144299327662) (lf 1008927827197329612) (lf 3285391)) (node (lf 26391030824968) (lf 43435608825863) (lf 9003074085041038983332) (lf 12885426211)))) (node (node (node (node (lf 1335443) (lf 98967321215016) (lf 1335443) (lf 1335443)) (lf 10994736881380318609442) (lf 8486430125394151096454) (lf 128108608430249)) (node (node (lf 113811198713999) (lf 1925315) (lf 113811198713999) (lf 113811198713999)) (lf 91882494582086001678942224) (lf 16040730831) (lf 8892402629997261095088)) (node (lf 3959676955) (lf 35738222026805) (lf 1098995421161226388) (lf 3326247)) (node (lf 99517413531813) (lf 1153027620231151792) (lf 123710025195735) (lf 126453501706256))) (node (node (node (lf 13221601413) (lf 12080144436) (lf 13221601413) (lf 13221601413)) (lf 7315234853) (lf 8560226109437932765320) (lf 2056427)) (node (node (lf 369322658980069395) (lf 131955623329876) (lf 369322658980069395) (lf 369322658980069395)) (lf 8855234388183685070992) (lf 62128917192777) (lf 2023603)) (node (lf 52229017165851) (lf 106115557187765) (lf 6376087635) (lf 3227973)) (node (lf 30239321546759) (lf 55530505183301) (lf 123710025212065) (lf 15033630816))) (node (node (node (lf 13356032135) (lf 117659958689846) (lf 13356032135) (lf 13356032135)) (lf 7449485359) (lf 1925339) (lf 1080994218401956012)) (node (node (lf 117108257235091) (lf 15435915366) (lf 117108257235091) (lf 117108257235091)) (lf 33538661834773) (lf 132506252353737) (lf 753724)) (node (lf 106113677910169) (lf 34638307647519) (lf 53332555767885) (lf 3293523)) (node (lf 6715398561535624495238) (lf 125907571875973) (lf 59930162274341) (lf 117658348077086))) (node (node (node (lf 110512261111941) (lf 15772155968) (lf 110512261111941) (lf 110512261111941)) (lf 35737416622121) (lf 13758931085) (lf 1076488969238724782)) (node (lf 14429905049) (lf 4161200178) (lf 14698586323) (lf 3227907)) (node (lf 1351843) (lf 35738356260913) (lf 123160135106764) (lf 3187075)) (node (lf 97318121824393) (lf 56630687948871) (lf 60480052543526) (lf 1597603)))) (node (node (node (node (lf 1409359877) (lf 13087604776) (lf 1409359877) (lf 1409359877)) (lf 1925293) (lf 44535120453641) (lf 132506789159081)) (node (node (lf 927837190414786694) (lf 117661166649416) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751783057) (lf 13893165199) (lf 811091)) (node (lf 119859250946194) (lf 4094124085) (lf 52232641470535) (lf 3309867)) (node (lf 125906229469349) (lf 1153027620096835744) (lf 123710025097375) (lf 10604445726))) (node (node (node (lf 7231862348606289805445) (lf 117659824472116) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686285) (lf 745549) (lf 62129722662957)) (node (node (lf 1269907) (lf 14362173526) (lf 1269907) (lf 1269907)) (lf 3959857203) (lf 101553310987325458780586000) (lf 9224480056518695862450)) (node (lf 1318945) (lf 1564735) (lf 14832853203) (lf 3211591)) (node (lf 56628540137479) (lf 55530236715013) (lf 1013431976714698912) (lf 1925272))) (node (node (node (lf 40134925950981) (lf 12214689846) (lf 40134925950981) (lf 40134925950981)) (lf 11879702695) (lf 6241787981) (lf 62129856897103)) (node (node (lf 117110136316053) (lf 16108052592) (lf 117110136316053) (lf 117110136316053)) (lf 29140413874196) (lf 8855446076609906966728) (lf 7449862207)) (node (lf 123708011454623) (lf 96111964126363120197550110) (lf 6510321741) (lf 3228003)) (node (lf 1384489) (lf 125908377182341) (lf 59380406452260) (lf 10604077086))) (node (node (node (lf 110512261243017) (lf 14227767363) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446959) (lf 8707854109071898083468) (lf 62129789829200)) (node (lf 12282224775) (lf 1107989974220161190) (lf 14698569875) (lf 3326211)) (node (lf 1351717) (lf 292768064666468384) (lf 6510338135) (lf 10939924496)) (node (lf 128104447385737) (lf 98530627489893313900199942) (lf 131407143297191) (lf 14228414548))))) (node (node (node (node (node (lf 1106053) (lf 15302156388) (lf 1106053) (lf 1106053)) (lf 1044931881915957384) (lf 113812943986823) (lf 9076870068535266164902)) (node (node (lf 112711552835717) (lf 15033983072) (lf 112711552835717) (lf 112711552835717)) (lf 35737416605713) (lf 6375989319) (lf 132507191877809)) (node (lf 963857191877623942) (lf 12819341499) (lf 50583239802900) (lf 3227941)) (node (lf 55528894308389) (lf 106115691323553) (lf 52232909938719) (lf 9664225296))) (node (node (node (lf 4630814725) (lf 125355600674856) (lf 4630814725) (lf 4630814725)) (lf 1925307) (lf 43985364631560) (lf 1925227)) (node (node (lf 7674638247921714299016) (lf 131954818023496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607917) (lf 53331750412361) (lf 2056437)) (node (lf 6241345557) (lf 4362575917) (lf 122609976631495) (lf 3277107)) (node (lf 125906229436549) (lf 811075) (lf 53332690051153) (lf 12215058486))) (node (node (node (lf 9597689991) (lf 15772057652) (lf 9597689991) (lf 9597689991)) (lf 12684992653) (lf 1679555) (lf 7315693613)) (node (node (lf 5704425491) (lf 15033262176) (lf 5704425491) (lf 5704425491)) (lf 12282405043) (lf 114912858284177) (lf 16577781943)) (node (lf 53328528793617) (lf 35738356211743) (lf 1810525) (lf 3244363)) (node (lf 96218610196615) (lf 97926681079912863791333380) (lf 1859683) (lf 98966650126366))) (node (node (node (lf 92919001325703) (lf 109964048269376) (lf 92919001325703) (lf 92919001325703)) (lf 11745419407) (lf 3984911095072614285324) (lf 7449927727)) (node (lf 12282175635) (lf 1098981675319574676) (lf 5839167571) (lf 141303419248833)) (node (lf 864779649745617040) (lf 106115691307167) (lf 761933) (lf 3342701)) (node (lf 216195324652584968) (lf 1630279) (lf 8707908163813707907236) (lf 12080930868)))) (node (node (node (node (lf 1204359) (lf 1335403) (lf 1204359) (lf 1204359)) (lf 483375) (lf 127008023109831) (lf 128108608659625)) (node (node (lf 96216999387271) (lf 15436636262) (lf 96216999387271) (lf 96216999387271)) (lf 62125695639569) (lf 4058707078566841466894) (lf 132506789224625)) (node (lf 10805780617) (lf 16845889723) (lf 1098999269653364932) (lf 3211559)) (node (lf 88253503491431971867082756) (lf 141300197728417) (lf 6376054815) (lf 117657408552976))) (node (node (node (lf 13221568645) (lf 131952670539816) (lf 13221568645) (lf 13221568645)) (lf 4094042157) (lf 128107132035271) (lf 1941739)) (node (node (lf 1204243) (lf 126458065109076) (lf 1204243) (lf 1204243)) (lf 132504104607889) (lf 62127843418185) (lf 2056439)) (node (lf 6241624085) (lf 4094074925) (lf 1794139) (lf 3309887)) (node (lf 1368103) (lf 1859779) (lf 436900847076114464) (lf 13423018056))) (node (node (node (lf 1171591) (lf 13087719478) (lf 1171591) (lf 1171591)) (lf 1433647) (lf 1794255) (lf 132507057823917)) (node (node (lf 5704687637) (lf 15301697636) (lf 5704687637) (lf 5704687637)) (lf 12282388627) (lf 132505178579145) (lf 7315628093)) (node (lf 6510092321) (lf 4362592287) (lf 6241869909) (lf 3178833)) (node (lf 127004935774343) (lf 112713432342661) (lf 1876069) (lf 13087522846))) (node (node (node (lf 110510650499205) (lf 125357211287616) (lf 110510650499205) (lf 110510650499205)) (lf 16040452239) (lf 14027432077) (lf 131407143362735)) (node (lf 14429708441) (lf 1499191) (lf 5839151123) (lf 3162371)) (node (lf 319523) (lf 864796144299262110) (lf 123160135155924) (lf 3309935)) (node (lf 97318121824421) (lf 56630687899719) (lf 1892455) (lf 12886237248)))) (node (node (node (node (lf 1597587) (lf 100066832859176) (lf 1597587) (lf 1597587)) (lf 1433773) (lf 8486466157489704943750) (lf 132506789388489)) (node (node (lf 113811198828687) (lf 16107044931) (lf 113811198828687) (lf 113811198828687)) (lf 91882494649641645491191824) (lf 14027448463) (lf 9445818464107209818288)) (node (lf 6107160603) (lf 4362575931) (lf 9003002017000365523092) (lf 3162411)) (node (lf 95119098552453) (lf 1153027620231151776) (lf 123710025195679) (lf 9664552976))) (node (node (node (lf 11074183301) (lf 13087703092) (lf 11074183301) (lf 11074183301)) (lf 7315365933) (lf 1044945627757707400) (lf 1941613)) (node (node (lf 1220755) (lf 123159664394326) (lf 1220755) (lf 1220755)) (lf 8855301943827497320592) (lf 53331750363153) (lf 1859795)) (node (lf 10805829787) (lf 106115557138605) (lf 6376087579) (lf 3293509)) (node (lf 56628540153895) (lf 42336097181701) (lf 141302345474257) (lf 15302066276))) (node (node (node (lf 1122313) (lf 123157516910646) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 1053962173398220994) (lf 1067481769849749676)) (node (node (lf 117110136283283) (lf 15772467302) (lf 117110136283283) (lf 117110136283283)) (lf 33538661720085) (lf 123709085524113) (lf 7248511036)) (node (lf 123705863954585) (lf 4228309039) (lf 6510321749) (lf 3211615)) (node (lf 8486322024707362447522) (lf 125908377247941) (lf 59380406698052) (lf 123155906297886))) (node (node (node (lf 92919001391241) (lf 131954281152576) (lf 92919001391241) (lf 92919001391241)) (lf 26941189333009) (lf 15906611405) (lf 1974385)) (node (lf 12282224787) (lf 3691397158) (lf 14295916691) (lf 3252619)) (node (lf 1368227) (lf 35738356260897) (lf 1826911) (lf 3219847)) (node (lf 128104984289447) (lf 47834057990151) (lf 56631426072614) (lf 13422362659)))) (node (node (node (node (lf 2483101701) (lf 109962437656616) (lf 2483101701) (lf 2483101701)) (lf 1433763) (lf 44535120437257) (lf 1080992019110461608)) (node (node (lf 927837191354310790) (lf 123158724870216) (lf 927837191354310790) (lf 927837191354310790)) (lf 132504104607919) (lf 16040845519) (lf 811059)) (node (lf 2214813717) (lf 499771) (lf 51682885648454) (lf 3326251)) (node (lf 125905424130181) (lf 1597507) (lf 122610245099679) (lf 1245219))) (node (node (node (lf 1105927) (lf 123157382692916) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 745551) (lf 7584194637)) (node (node (lf 1466515) (lf 15772336214) (lf 1466515) (lf 1466515)) (lf 3557187603) (lf 101553901283135817486237712) (lf 16443547861)) (node (lf 2214846481) (lf 35738356244535) (lf 16846135515) (lf 3227975)) (node (lf 88858040197222780681601030) (lf 55531042086981) (lf 1153045214564941984) (lf 16107372656))) (node (node (node (lf 40134926016521) (lf 15772074038) (lf 40134926016521) (lf 40134926016521)) (lf 12819243183) (lf 7315529805) (lf 62129856897071)) (node (lf 117110136283269) (lf 32988905898004) (lf 8265082710607389065360) (lf 901214)) (node (lf 106113677861009) (lf 106115691405495) (lf 794717) (lf 3309923)) (node (lf 26940786663461) (lf 7822338331541218279556) (lf 130307766132901) (lf 15771877406))) (node (node (node (lf 6198790635083801870468) (lf 14228676692) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62125695688721) (lf 1695823) (lf 62129789829168)) (node (lf 14429708423) (lf 4228358203) (lf 1744981) (lf 3350935)) (node (lf 29140078370853) (lf 35738289045536) (lf 53332690001951) (lf 92368640737296)) (node (lf 128104984289417) (lf 98531217785703672605851654) (lf 9076870068535266394310) (lf 14362001443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x50446fc34706f5 0x238e1f7851e91c3 0xb8e17186ad05d9 0x1482176c3590dc5) (w 0x1a7c17b48e589ce 0x160c17648e78bee 0x179c35485ec91d3 0xd5c0d882f28bcf)) (q (w 0x1c0c38d8191042a 0x1bbc37a86f10dee 0x1ae430045ed800a 0x196c37048eb8d6a) (w 0x23be05c811891db 0x23c62ce859708ad 0x1442479c6a10a41 0xbd2288c5190d56))) (q (q (w 0x139c28345198576 0x394075801891eb 0x23e6273852291ef 0x37c47dc3d30a29) (w 0xd841b3822891fb 0xd9e2e485f286c3 0x1d1247fc0dd0a25 0x5543eb49018eee)) (q (w 0x1a742ed490382c6 0x241e30d85e2920b 0x143a484c4090c09 0x139c284490b8796) (w 0x23fe36188fe921b 0x6540ce88d10451 0xd24371490f82ea 0x244e15082289223)))) (q (q (q (w 0x144248ac2bb05b9 0xaac1ce49178796 0x246e26a85c49233 0x247641080dd1029) (w 0x247e44d80dd1071 0x248642480dd1169 0x110c38e87590e95 0xb2c1734923842a)) (q (w 0x123436f492581ae 0x249e2058018891b 0x1c7e10a86ff0e3d 0x176a494c4f30a25) (w 0x11a421c492b8d3e 0x8e4114492d886e 0x20fc0b18832925f 0x249e1d589269263))) (q (q (w 0x24ce455816310d1 0x24d645b816310d5 0x81249bc2ab0411 0x85249cc17502ee) (w 0x151c2e2471d8e3a 0xc1c13283709277 0x24fe24d8674927b 0x126429d847108ad)) (q (w 0x8224a0c5c30b8a 0x624a1c2a1032a 0x3a43e7c7c30f9e 0x1f524a2c0ef01e6) (w 0x2514400888311ee 0x1ff447b87d2928f 0xaac10348f790fe 0xd241bd49498c3a))))) (q (q (q (q (w 0x25362af86d49297 0x16ba4a7c0570221 0x151c36a45af829a 0x254e1a482f292a3) (w 0x1af24aac3d10bd1 0x15f428f46cb8d96 0x110c480876892af 0x7924adc66912b3)) (q (w 0xec4210495d82fa 0x25862be891092bf 0x5244b1c34f06fd 0x259e02f877892cb) (w 0x1c6c4b4c7730de9 0x91432a496b800a 0x1d1a4b6c5e30bd2 0x25a6221800512d2))) (q (q (w 0x1d1a4b7c2bb05b1 0xc4c36949718ee6 0x25d618982e692e7 0xbca4bbc69f05e5) (w 0x61c2ed49798576 0x1bf637f86fc92f7 0x141437fc69d0bad 0x25fe19586d492fb)) (q (w 0x10ea4c0c32b06f1 0x53c2d6498380de 0x261e0c381e4930b 0x141a4c2c5571309) (w 0x61c2ee4989819e 0x21bc1dc88669317 0x216431c8860931b 0x1a6411f8690931f)))) (q (q (q (w 0x1b4a4c8c6910cae 0x157c2d649938c82 0x265e33d86d2932b 0x1b4a4ccc4bb0b61) (w 0xee4282499b8662 0x1bdc37a8004933b 0x1bde19886d48deb 0x267e132825d0729)) (q (w 0x268616e86a10a0d 0x1a4c34c846d0cad 0x15f42c187d49347 0x269e27c86ca934b) (w 0x26a641c83b91081 0x21424d5c71f0ee1 0x1b424d6c8590772 0x30c28549af88c6))) (q (q (w 0x26ce16382e49363 0x1b824dac1c90451 0x22824dbc393067a 0x8524dcc3c30776) (w 0x18dc368496b92d6 0x26f60d189b29377 0x110a38dc71b0429 0xcd411447478e8e)) (q (w 0x27061dc8420937f 0x16aa4e1c24105cd 0x12ec3c549c58ab2 0x15642d649c7896a) (w 0x272e2aa85049393 0x1bbe37886ef0009 0x1bc613983130725 0xc424e6c5770b59)))))) (q (q (q (q (q (w 0xd0c4d54311859a 0x1b7c371825b0cd2 0x273e15d82f69357 0x148c4e8c6a105ed) (w 0x27561ee85e893a7 0x148a4ebc3590fc1 0x15c428b49d98d42 0x277631c86d093b7)) (q (w 0x14424efc55f0da1 0x160c37149e187ba 0x27962be882293c7 0xb3e27b82cf0d79) (w 0xb6a4a5c32b1295 0x16b24f3c331019e 0x160c2af89e98286 0x190419786d293d7))) (q (q (w 0x110c480875693db 0x240603e81108eaf 0x16b24f7c28b0701 0x26fa4f8c5830292) (w 0x88419c49bf866e 0x166c2de49f3842e 0x17a423985e493eb 0x27e61d8851093ef)) (q (w 0x14524fdc02d0875 0xd3c37149fd89e6 0x1b52500c58f13ff 0x28161988a038aca) (w 0x281e16e869f0bb1 0x282600a8011020d 0x17ca505c58f0a49 0x26fa506c5230d3a)))) (q (q (q (w 0x283e1cd8397053a 0x141a508c56511e9 0x196c36f4a138aca 0x45408b8922942b) (w 0x10dc26a861e942f 0x1c083461f8866 0xc1c19c4a198012 0x28762cc852c9437)) (q (w 0x287e27c85950a59 0x17d2510c3b10bd5 0x6ac1724a238b92 0xb8a512c21b0592) (w 0x15cc2dd4a2782fa 0x28ae24d86729453 0x28b633286671245 0x16ea517c69d0bed))) (q (q (w 0x17343004a318a8e 0x44401682e89467 0x163c1764a3581b2 0x28e632d85f2946f) (w 0x171251dc65b0cfd 0x191c36c4a3d899a 0x29062bb85c2947f 0x20dc42388f10f8d)) (q (w 0xe74153836091e3 0x166c2e14a43872e 0x28fe1998a3e948b 0x291e26485990b85) (w 0x5dc12e80f103b1 0x18e43694a4985fa 0x29361f386089497 0xcf43714a4f8cb2))))) (q (q (q (q (w 0x294e2a3851094a3 0xd8452ac25d0735 0xd8252bc337137e 0x29661cb839d054a) (w 0xd8414e809304e1 0x296419b89bf14ae 0xd8c15382288127 0x295e1cb839d06be)) (q (w 0x148a52dc1d105f9 0xfbc2924a5d945e 0x29861af822894bf 0x298e015802d05c5) (w 0x10e2532c0c3144d 0x1440ea4a6780fe 0x22ba534c26505f6 0x1b8a535c8b50cb6))) (q (q (w 0x97c4974a6d8b1e 0x29be0268604925f 0x188a538c0dd0a29 0x15cc2de4a738c12) (w 0x29de2c788e494eb 0x29e635486b905c9 0xba253dc4b90851 0x182253ec6a90d72)) (q (w 0x13cc5384a7f8d8a 0x1bf40024a818d86 0x182c36286048dfb 0x17c2144a838b9a) (w 0x2a1e19e8396950b 0x22fa544c29f137d 0x3b407a87df14ee 0xe6c1b189be9517)))) (q (q (q (w 0x163c3e94a8d873a 0x1b040d382e8951f 0x2a4e13482fc9523 0x10e252dc6c714b5) (w 0x270c1744a95881a 0x2400381089387 0x289e1898a26952f 0x17da54cc4b90d05)) (q (w 0x2a761f78a9b8b92 0x6aa54fc3131405 0x2a86174851507a2 0x2a8e3c6828f1169) (w 0x2a9626a86110871 0xe6a553c6390fc1 0x1de2554c15d06c2 0x15dc2df4aab8972))) (q (q (w 0x2abe0678a12955b 0x2ac610b82210675 0x1452559c5cd0bfd 0x36c0888ab5805e) (w 0x2a9255bc6b30d4a 0x25c439a4ab9881a 0x295a4b8c3c70886 0xe72544ca8d1512)) (q (w 0x422546c337054e 0x29a255dc2c70596 0x5dc0eb4a6982ee 0x1b3631a86cc83af) (w 0x19c233ac6310ce9 0xeac20b46718c62 0x10561d58414882f 0xf92209c3ab0825))))))) (q (q (q (q (q (q (w 0xea41ef43e58752 0xf861d483e087bf 0x7521f1c3a907c5 0x5dc0ed41d582ee) (w 0x7660bb81d883b7 0x1952339c6310ce5 0x18bc32b46558c5e 0x6ae0ba81aa8caf)) (q (w 0x6b20d4c1750351 0x18c449f41ad82ea 0x24be0ba892e927f 0x192a515c6311455) (w 0x5bc0df464b8c52 0x70e0b781c2837f 0xb120e0c16f0381 0xe9427842c582e2))) (q (q (w 0xf261d083c889e3 0xff21e3c3a1078d 0xe8c20043fd8746 0xffe1d183fe8803) (w 0xf120c7c16d031d 0x18ac33443c58742 0x172e31685ca8cd3 0x64a0c8c16d0321)) (q (w 0x1afc4aa419382da 0x275635f89d492ab 0x2502538c6c314e1 0x89451249418752) (w 0x29660ac8a58944b 0x28b2246c58b0919 0x5640494a2d8c56 0x17b60b685ec8127)))) (q (q (q (w 0x1237dc6fb0009 0x1be400246f38de6 0x1be638b8214800b 0xb1210ac7190429) (w 0x1ca416247178e4e 0xb1639582c48e33 0x110a393c7430885 0x1d2422147298e8a)) (q (w 0x1d0e3a584428e57 0x13c2221c74d0885 0x1d4c27847458eaa 0x1d263ae85ca89e3) (w 0x172a3a5c7610b95 0x1d6c2e5474d8ebe 0x1cee3ba873a8b97 0x1c9a37cc7750df1))) (q (q (w 0x1dd42e547278eea 0x1c163bb87048b97 0x852379c7770de5 0x1ddc39442158eee) (w 0x1c1e3b987068e53 0x1cd2388c7730e21 0x1dcc39f47358ee6 0x1d263b987488e7f)) (q (w 0x12384c76d0e11 0x1db439540058eda 0x1cde3ac87368e57 0x1bea3a0c7590e81) (w 0x1d643a146fb8eb2 0x1d163ac87448e87 0x1c52386c7310e19 0x1cc439247158e62))))) (q (q (q (q (w 0xb1639882c48e4b 0x62398c8950031 0xeb400c444d889a 0xea61d48018875b) (w 0x623a9c7f10031 0xe7c00c47559126 0xeae1d58018873f 0x621d7c3af0031)) (q (w 0x114c00c4447888e 0x1d6640e801888a7 0x623adc88b0031 0x21fc00c475d90f6) (w 0x1d8643280188ebf 0x623b6c8990031 0x213c00c47739106 0x1dde44780188eeb))) (q (q (w 0x623d6c7ad0031 0x20dc00c47f1910e 0x663c48018903b 0x115a00bc01708ad) (w 0x3422b47898fea 0x4e0098456801b 0x1cc222bc8110f11 0x5ac3a947319022)) (q (w 0x1d5640787548ea7 0xeba1cfc7f3073d 0x5cc3a543af82f6 0x1d360b9874c8e97) (w 0x1d222e5c1730b95 0x1f8c3ac474982e6 0x1d6e403875a8eb3 0x1d7a3aec7f90eb9)))) (q (q (q (w 0x1fbc3b0475f8ffa 0x1db6409876c8ec3 0x1dd23b9c8010ee5 0x202c3bb47758fd6) (w 0x1e263d087ac8eef 0x20723d6c8030fe1 0x1df400c47f18fce 0x1df60c38a068033)) (q (w 0x1fd607880e70ec1 0x1adc36d86370bd5 0x1afc28885150a8e 0x61c49582d8903b) (w 0x213e0348ab8906f 0x61415f82bd12d5 0x10ea432c2df05b6 0x21ee26a861707a2))) (q (q (w 0xba44e1802d0355 0x13541ea843a90ff 0x39c1d448838c2e 0xd1c17a488781e2) (w 0x223e36386049117 0x1462449c25f056d 0xaec16d489586b2 0x67416582e89133)) (q (w 0x2af61a7837a940f 0x1d6255fc3230701 0x2a62560c0d501b6 0x187421c4ac38c72) (w 0xc8c55e4ac589aa 0x8c42318922958f 0x2b262ec85db0c52 0x2b2e41c83ef1085)))))) (q (q (q (q (q (w 0x149427783f10de9 0x12c42334acd8a42 0x19142b383b5010a 0x16342c387428963) (w 0x212432d8842959f 0x2b4e15d888a95a3 0x3c444383ab086d 0x66c1744ad581ce)) (q (w 0x2b6626485ba95af 0x144447f84f70751 0x3c4073875895b7 0x2b7e19588e095bb) (w 0x2b8607880e70fe1 0x2982571c1cd0c01 0xe741cb829d054a 0x2b961d8851694c3))) (q (q (w 0x28e12f826b0145 0xb24573c03705c9 0x1ccc1e24a25944a 0x13ac274896895d3) (w 0xb8c0be85da92d3 0x142c28280c30d3a 0x6cc0dc896a95d7 0xb2451282e692d7)) (q (w 0xa9414e8228944b 0x2bb619e8392854b 0x288a577c5790dc5 0x18ac33f4af1836e) (w 0xb0c17a4af38c52 0x2bde2a4850495eb 0x152457cc5790b59 0x2bf635082f495f7)))) (q (q (q (w 0x2be257fc5d10d45 0x8e40d54af98a9a 0x2c0e23a808a9603 0x17da582c5770dc5) (w 0x172451c4b07836e 0x4c00b87609613 0x6d417b4b0b801a 0x2c3e1a986e2961b)) (q (w 0x2c46314862b0cf9 0x2224589c6390bad 0x1b4a58ac3a1074e 0x155c3684b178c52) (w 0xd5417c4b198c72 0x2c6e18f86d486ab 0x23f258ec6410da1 0x95437048fd8d86))) (q (q (w 0xe842824b1f84a6 0x9543724b21874a 0x1be43904b2384a6 0x1c9c3a74297852e) (w 0x1b14204852c964b 0xf1437e8738964f 0xb9a1e2c3a1004a 0x18b42ec4b29858e)) (q (w 0x2cb634f85f69657 0x1b42597c25305e5 0x8bc36d4b318c52 0x19141df897c9667) (w 0x25f618c86d4877f 0x176259ac6450da1 0x122c2f94b378b92 0x2cee2e485d69673))))) (q (q (q (q (w 0x2cf621f843d097d 0x2cfe23084650bb9 0x1b8a5a0c62b0dbd 0x10242ff4b438686) (w 0x2d1e2798516968b 0x2caa5a4c4d90869 0x8bc3694b2b8c52 0xdea5a6c6471697)) (q (w 0x174c3514b4f8686 0x2d4601d83a88ba7 0x7a25a9c6cf0bb9 0x160c2d64b558046) (w 0x5c009875a96af 0x8c45994b59801a 0x2d460ba8b509667 0xe02585c8751615))) (q (q (w 0xc4c36a4b5b8656 0x18a431685d696bb 0x1454238857096bf 0x2d8e00b83aa96c3) (w 0x192a5b2c45f0da1 0x8dc5b3c7430eca 0x2dae3b8866896d3 0x1c725a7c319169d)) (q (w 0x1dca5b6c2750502 0x22fc00b800d0026 0x35c4e18aa096df 0x2a8647e86c30596) (w 0x248a5b8c3cb0865 0x13a42824b739686 0x2c9e2798b2696eb 0xf825bbc4090871)))) (q (q (q (w 0x2de6289851508e2 0x15c25bdc00901ae 0x341f04b7d889e 0x2dfe289851508e2) (w 0x1d0a5c0c55f12fd 0x1d1a5c1c5810af2 0x2bda5c2c5810af2 0x124426e4af789d2)) (q (w 0x283c13689be970f 0x24e0ac8a590126 0x8a252cc4b30b65 0xb925c4c2a7053e) (w 0x1e325c5c17902ea 0x2d745754b8d896e 0x100c2058b62971f 0x5c009876c96c7))) (q (q (w 0x35c1d54b9191ba 0x2e5627988fc9727 0x10da5cbc3cf0875 0x10e25ccc92d07ca) (w 0x7525cdc4d900de 0x2e7630285ff04d2 0x2e7e03284d90871 0x138e21c892d09c5)) (q (w 0x24b621c802f0861 0xb9a5d0c0d70a29 0x6dc0f24ae795ce 0x2e9602484329747) (w 0x19fa5d3c53f0d99 0x2ea62ec8a2303be 0x2ea25d5c3e50865 0x2ce25d4c5c90cb6)))))))) (q (q (q (q (q (q (q (w 0x19142eb4b3987d6 0x2c8443e4bad876a 0xff602283fc975f 0x17ca5d8c1bb05e5) (w 0x21e25d9c4850902 0x2ed61d183a10842 0xfe61fc81bd0bed 0xeaa5dbc3250da5)) (q (w 0x15ac2b480b7001a 0x2ee6029850f0a2a 0x14c24c85290825 0xc3e18786cc9777) (w 0x15be2ba84490add 0x22a2bac3d10355 0x2ef605480ab0052 0x2efe2ce84c30b85))) (q (q (w 0x8f401884790115 0x105a23cc0a50156 0x36408844998932 0x1d625e1c0731783) (w 0x2e3a5e2c0e501d6 0x151c2df4b8f8772 0x2f261898950978f 0x1f12537c04b14dd)) (q (w 0xc945254bcb8b06 0x2f3e2af86f6979b 0x15413485fd03b1 0x2f4625a85b08bfb) (w 0x1a0a5e9c06d0221 0x1a41d64bd58976 0x2f66036875897af 0xfae32e83eb0be5)))) (q (q (q (w 0x2f6e01d85e10355 0xb8a5eec0490221 0xbc01d8111071e 0x15d61e9857497bf) (w 0x2f863778733078d 0xba45f1c9c30355 0x2f9e36182e697cb 0x238a5f4c8eb05f9)) (q (w 0x68c2f24a2f945e 0x17342f24beb8c9e 0x2fbe272852097db 0x1d62549c26d1525) (w 0x7625f8c0df01ae 0x198436f4bf380a2 0x1236246848e97eb 0x2c4a247c66107d2))) (q (q (w 0x1c1c3a34bf78b92 0x2fee279850e97f3 0x24ba5fec3d10a1d 0x1a6a5ffc9b306be) (w 0xee42854c0189aa 0xca459983809807 0x301626a85c29667 0x14d629885350a0d)) (q (w 0xbd2603c5650a09 0xe42894c098692 0x15944bf4c0b8a1e 0x2c862ab8b20981b) (w 0xb8c17382cb16a1 0x3046284887c981f 0x26124cbc9970dc1 0x255c44049858afa))))) (q (q (q (q (w 0x26660a389989827 0x30561d383a50d45 0xc4c4a64c178576 0x306e2bf89e89833) (w 0x175a60ec4d50b75 0x307e31c83a70742 0x148a60bcc171099 0xb8a610c3a50746)) (q (w 0xcac1bd4c23833a 0x309e0a7894a984b 0x30a641a82bb0d45 0x2d12615c4a50b79) (w 0x30844404c2d8d8a 0x30be25284209843 0xe7a618c1ef0c01 0x1324619c017001a))) (q (q (w 0x30de2a3897e986b 0x6a2503c6c1140d 0xf4440e4c39848a 0xe9c1d18b069877) (w 0x30d62688c34987b 0xb6a61fc3d10a29 0xe946144c418662 0x132c2e14c29874e)) (q (w 0x144c23885149887 0x2d865b08512988b 0x30d2623c28b06fd 0x15ac2884c359122) (w 0x312e029852c9893 0x17a2626c4a51769 0xe8c51c4c4f87be 0x3743d54a39874e)))) (q (q (q (w 0x30be61785c498a3 0x2852629c3d10bc5 0x30c40e4c558afa 0x315e16c82db02fa) (w 0x30fa62cc067040d 0xd841c94c3f8d7e 0x31761ac82f498b7 0xdfa62fc4a50b55)) (q (w 0xc8c44c4c618296 0x3082632c0c318c7 0xaec6204c6781e6 0x31ae1ac88ec98d3) (w 0x218a636c6870731 0x3082637c163181a 0x31bc43e88ff09e6 0x24444314c6f8f56))) (q (q (w 0x16f42e285770dce 0x30d60098c3498e3 0x313663884d51899 0x374638c3d10a21) (w 0x21346378c4c98e7 0x223461e881a989b 0x218c56f87cc911b 0x1eac0b181570f9b)) (q (w 0x4c6194c3d909a 0x80c132839a9867 0x13244488c3498df 0x291c6194c3588d6) (w 0x170c2bb851f1102 0x2ebc2b4856b186a 0x30f461b88630dce 0x151c1d288910746)))))) (q (q (q (q (q (w 0x1cc4414863989a 0x183430d888c975f 0x30ce1258654911b 0x30d6619888d0bcd) (w 0x130c61ec88d0875 0x2236446884c989b 0x3640d38c350079 0x218c63380e9073e)) (q (w 0x17344b64c35909a 0x223421b8c35082e 0x319c62686c11122 0x30f2446c84d10c6) (w 0x2236426888d099a 0x30d61cf80e91841 0x2236633888d07aa 0x30d261ec4f7187d))) (q (q (w 0x1eac633888d00e6 0x30d62ce85bc911b 0x22344448c1f112d 0x584088488d90c6) (w 0x109425c80570f0e 0x21e41d083a3176a 0x1eac4468863112e 0x30c6288c1090c7)) (q (w 0x218e1d083a510c6 0x20d2446c34906f1 0x170a431c863182e 0xca44c94bb582c6) (w 0x304615d8c089327 0xa4460bc4b90d01 0x31361248654983f 0x1a02628c4f91895)))) (q (q (q (w 0xf442184c67851a 0x31d620184c50c2e 0x10e263bc1dd0c41 0x53c1bd4c79880a) (w 0x31f61ac894698f7 0x31fe07980e9073d 0x32063d58a8107ba 0xe7a641c1110f55)) (q (w 0x320c01783e100d2 0x3a45408c451902 0x1eac06e86c309e6 0x54c0af87cc9903) (w 0x31fa3e6c7ab109a 0x1e1c25b887911fa 0x320409e85b30f9a 0x1eac431888509e6))) (q (q (w 0x22141d283a31826 0x1054296478790c6 0x15c4227853b0f9b 0x7543004879988a) (w 0x218c59088849827 0x2c843c3887c9643 0x30a443188850abe 0x3744944787909a)) (q (w 0x218e1e88bfa909b 0x1e1a494c1af03d5 0x4f44e44b2181ea 0x31fe2a386f69853) (w 0x1adc2f48c390bc5 0x135421d4c398d56 0x2c865908c209903 0x292a610c0d51879))))) (q (q (q (q (w 0x1b0c1744c838656 0x254447f4c8581ba 0x32262bb85bc990f 0xba2563c141158d) (w 0xba2645c2c70d82 0x3236360819d01a6 0x6a2647c7110385 0x28e444b4c918486)) (q (w 0x1eae59087aa912f 0x1d7a51cc8f305ed 0x22cc009800d002e 0x34c06c875e9643) (w 0x98e13186729927 0x32560ce82c905c9 0xbf2489c2991225 0x13420b4c978d8e))) (q (q (w 0x3266218843b0936 0xf9601c850d07c9 0x180430186c50825 0x119429884429937) (w 0xd441ab8922993b 0x328601d81a8993f 0x17cc2fb8259037d 0x32962ab86d49947)) (q (w 0x3400980170f11 0x13340094ca78f7a 0x345c84ca98986 0x1bf464e4b9191ba) (w 0x1b5416d86d30046 0xac1004cab85b2 0x1afc4314cad806e 0x32be19786d490c7)))) (q (q (q (w 0x242a658c0d91385 0x2c340c8490b8ad6 0x1c7438d86fb0e0e 0xbdc02285229967) (w 0x32de2be86e2996b 0x2a4265cc7690cd1 0x39c3a98cbb81b2 0x145a65ec2c701e2)) (q (w 0x374173831312a2 0x37c56b4cbf8d86 0x5041bd4ad78d86 0x50455e4cc18656) (w 0x3c407387529987 0x34c06c8752998b 0x1fec27386a28ea7 0x5ce0b981710d86))) (q (q (w 0x1acc5018c870ff5 0xb1c35282e70626 0xcf45364cc78f3e 0x29dc47e87fa9993) (w 0x33140b78a9d0fee 0x332417e81d11012 0x3d43ff8cbd100a 0xb1c3cf80ed0f82)) (q (w 0x163c29047f7998e 0x3b43e087f709ca 0x1fde3cf80f50ffe 0x33123fdc1d11465) (w 0x1fde3fb879f01b2 0x27a2402c5471375 0x28ce2ac88098b06 0x29de26d81610155))))))) (q (q (q (q (q (q (w 0x1fb44df81731651 0x1f043a987ff1402 0x5ac07680f101ea 0x1b4a0b5c7f7101a) (w 0x5ac3cf41738656 0x1d4e35d82e882d7 0x5be0b8816f05ed 0x30fa3cfc155072d)) (q (w 0x17345a247c189e6 0x1fde23184208fdb 0x28523ffc47307bd 0x58c1cd480d8aee) (w 0x32f606e8110968b 0x1fa2662c57d0dbd 0x24020b5c16b02de 0x1fa60b1816f81ba))) (q (q (w 0x326a550c4f71541 0x316a663c6030922 0xcd464a4c5b82aa 0x126c2094c958d82) (w 0x19dc3744ccb8c02 0x333e19882d8999b 0x178a668c1970411 0x15f42d54cd388da)) (q (w 0x27e606189f899ab 0x1fea66bc4930b89 0x117434147fb8d8e 0x149452786de99b3) (w 0x293e36382fd0d72 0xc8c16f4cdb8afa 0x337e038811099bb 0xf7a670c4f311f5)))) (q (q (q (w 0x136c2e14ce38076 0x333a673c16119cb 0x5ac3f2816d02e2 0x5b623b865482d7) (w 0x1d220b8c3a70e99 0xe9c3a54749874e 0xe9e1d385ca8e97 0xf922e5c47b1865)) (q (w 0x37464943e588e2 0x1f96361884c8e9b 0x3272426c6bf17f9 0x1b0c5bd4c338c52) (w 0x2a8600a8aa096f7 0x2b6a1dfc561077d 0x117459a4adb81ba 0x2f7e01c8bde966b))) (q (q (w 0x2df2637c29918dd 0x162c2474b7d888a 0x180c3588606891f 0x181e1658c8c8c07) (w 0x2d925bdc4f716f5 0x12a42474c8d8ac2 0x324e0c38914891f 0x15262a485550885)) (q (w 0x1eba4bdc5c912f5 0x6dc4e7496792ce 0x33a63a586a2993b 0x2f82675c18d05b9) (w 0x12942134be182d6 0xbfc18082f299db 0x94c4bb85f499df 0x17841f0497784aa))))) (q (q (q (q (w 0xeb22f0cc450076 0x1aec016887f00ce 0xfbc2f9487f82ea 0x13945724cf18b92) (w 0x2d62572c51f0842 0x1a742834b5991a2 0x33d602081be99e7 0x175a67bc3ef0a45)) (q (w 0x33e634e83b50c76 0x144c5c9c0df1725 0x110c2a7850499f7 0x2f860b586fd17c2) (w 0x141267ec2c305ed 0x64a67fc561135e 0xa0c260422d845a 0x3645e94d01850a))) (q (q (w 0x1b0c5f18c8497a7 0x58c0884be381ba 0x26fc0e488789a07 0xe2c22a8a970402) (w 0x4446058b6102aa 0x1c4003800b0d86 0x66c17182c70d6a 0x2b5c35d88fd01ba)) (q (w 0x1f542af8b5690f3 0x341625b85b2952f 0xea44ed4d078abe 0x21fc4edc44708a6) (w 0x21fe0ba80dd0d86 0x802684c9a50b59 0x3943d64d0b838e 0x181c5bd4d0d81d6)))) (q (q (q (w 0x3745ee89010f5a 0x2b6c5e482e69a1f 0x374361800f0596 0x1f5a688c8791006) (w 0x343c0aa8d13946e 0x3c442b80f3116e 0x343e43c8d110f5a 0x21e41038c5910fd)) (q (w 0x7e4088487f833a 0x1f45bd4c598716 0x31640ce820710fe 0x105c271487f81ba) (w 0x244c685822889c7 0x2d844ed845500ce 0xcd40bc86bb0596 0x1b0c17182e9066e))) (q (q (w 0x276a685c87901ba 0x268c27149db875a 0x113c11482690392 0x2dec0748b6108aa) (w 0xcd41c789db09ee 0x6740ba88790d86 0x57c0f981ef032a 0x342c0f880510222)) (q (w 0x2a0455d41f381ba 0x1440f982e7181e 0x1b0c0f8811102aa 0x34220f8cd0b01ba) (w 0x138e0aa81f3827a 0x1e3c25d86390cf9 0x2a9c3684d099182 0x2a9e68485ad0afe)))))) (q (q (q (q (q (w 0x23fc2a384e31a1d 0x14541d480f317ba 0x21e417382cb0d76 0x1b0c06e8d0b02ea) (w 0x2a9c32c82709a13 0x9c645c88bf0452 0x15fc3bd84bb0fc1 0x9c613885ad0b66)) (q (w 0x3cc553c9a51329 0x4440aa813d1a1e 0x7c4684887f03fa 0x9c2688c0dd1a16) (w 0x2d844a4844f0136 0x151c27b8b7b01d2 0xe146888adb13b6 0x44409e815f02aa))) (q (q (w 0xcd462c887f03fa 0x6740ca81f11a12 0x21e46878d0b02ea 0x1dea04dc0dd0d86) (w 0x1e2a0f8c143029a 0x12d425d88a5054a 0x12ec25b88a683fb 0x3400b801884e3)) (q (w 0x16fa1c2c7990026 0x281c5bd487999ae 0x18f4491487f81ae 0x5ac2ed85d908c6) (w 0x1b142048a1e93b7 0x31661ac82f896c3 0x2eae00380651755 0x28b266bc5850dbd)))) (q (q (q (w 0x16f42bb86df1686 0x1b4c2a3854f0c8e 0x248a684c16b0daa 0x342e0b585850b16) (w 0x343e2d8845d0b59 0x285a4d5c16b1355 0x5ac5164a1782d6 0x21960b58864945b)) (q (w 0x2b224b5c16b12d5 0x5ac3774ac982d6 0x160b580048ddf 0x25a2379c16b0de5) (w 0x5ac37e496982d6 0x1bd60b586f48dfb 0x1c7237dc16b0df5 0x5ac38f471d82d6))) (q (q (w 0x1c6e0b5871a8e3f 0x85237cc16b0df1 0x5ac566421582d6 0x2dce0b58b72959b) (w 0x2db2491c16b1245 0x5ac14b4b6d82d6 0xf160b583c4852f 0x32aa64fc16b193d)) (q (w 0x5ac6594cab82d6 0x32ce19286d482d7 0x3446330866511b1 0x345637d87130381) (w 0x1c723f6c60d0fd9 0x1bd43b54d178df6 0x183c3004d198cd2 0x1a5268dc5cd039a))))) (q (q (q (q (w 0x1bbc3804d1d8cea 0x1c6c38881be8e03 0x347e25a8680837f 0x5c00680130f59) (w 0x1bf42214d219192 0xe0419f8b6c9a47 0x53c4ca4d2586f6 0x298c16587889a4f)) (q (w 0x1a7c2fa4d2985ca 0xd5c4bc4d2b85ee 0x61c16e4d2d8376 0x1efc55587ae9a5f) (w 0x34c60b185c49557 0x179a4dac1771369 0x120c33e4d33834a 0x147a69ac6610dbe))) (q (q (w 0x19a269bc58b07d2 0x92c0444d3984aa 0x34f61d98d229a77 0xf7c01780390221) (w 0xf4c06d85109a7f 0x144401584329a83 0x37c28b4d4387a6 0x6bc5264d458d86)) (q (w 0x18c426a8690949b 0x2c142e14d478c5e 0x178c67185e49a93 0x338e319862f0896) (w 0x346a6a5c51910bd 0x18346294d1b8d8e 0x18cc31786bf18a7 0x353e4d286e29a9b)))) (q (q (q (w 0x354628d833d06ca 0x354e3cc82af11b9 0x329a6aac33d1a95 0x11442258d5781ea) (w 0x35566aa8d5988aa 0xcf41b28a6d0fbd 0x104a6aec8bf1ab7 0x35746a54d5f809a)) (q (w 0x31a26aac33d1aaa 0x168c2e04d5d8186 0x2b8e3638ae29ac3 0x7b26b1c05f03d9) (w 0x11446534d65830e 0x29c26b3c4550896 0xb9c6078d698d76 0x35ae36180dd17ba))) (q (q (w 0x18cc31881fb1861 0x180402a85fe9863 0x2d446188bdb1adb 0x1ad435d82cb0a2a) (w 0x18c410e82e305ce 0x35b26b7c6c30c66 0x329a6b8c6330c62 0x114422a83871ad6)) (q (w 0x355442383830896 0x18240fb8a689ae7 0x35c4319863100a6 0x155c61788c894d3) (w 0x2d641dc8b8f0a8e 0x114422584550d82 0x22fa617c3e7114a 0x30bc2048d7591f2))))))))) (q (q (q (q (q (q (q (q (w 0x2ec3984d7787ce 0x18d457382e70d7a 0x7dc0ea40bb8c66 0x88c3188d770c12) (w 0x28426bbc2ef0c66 0x35ee45f8d798186 0x30bc0f78c2d05c6 0x35dc30085ff03aa)) (q (w 0xe1c31982230c62 0x35cc45983830712 0x2ec1778d55108e 0x3554423838314d2) (w 0x18042178c2e9aef 0x2dbc17d85c30a5a 0x15dc2c1858f1192 0x217c1b287df0dc6))) (q (q (w 0x29a405d86ab1aee 0x1154228844b0c62 0xe241c3833d0c66 0x22cc6aa88470706) (w 0x1cfc1ff40bb9ae6 0x35ec17343898e8e 0xe0c05d86a50d8a 0x35cc4598d55108e)) (q (w 0x87461881aa8177 0x10bc6bc82e2885f 0x33fc3a387490b9e 0x189c27385850d46) (w 0x122c00385ef1122 0x2dba217c6e30dc2 0x88c1b8842f01fe 0x1154228844b044e)))) (q (q (q (w 0xae46b988b3067a 0xe0c6aa8847058e 0x2f02217c0bb0d6a 0xe0c6b38a6994c6) (w 0x2ec165842f0e62 0x2ee1c38d55108e 0x10be35286b515cd 0x2f0606e8d791165)) (q (w 0x6aa617c1b705e5 0x2f04171811103f2 0xe1c1c18a69043a 0xb9c05f87309aab) (w 0x35543608bc117ba 0x2fe1c3838314d2 0x1cc26aac1b703d5 0x35de0748d7381e6))) (q (q (w 0x112c53480bf16de 0xe0c1c3845508a2 0x30be15d8c2e817f 0x211c19e80f11a95) (w 0x139c4c44d4b817e 0x31060618c409313 0xcf428c80e710bd 0x352c39880bf108e)) (q (w 0x35ee05b81109a97 0x35f607380f10e61 0x4440398a5f1149 0x163c47288b301b6) (w 0xd9407a87df117e 0xe1c6a580bb11ae 0xaec19e82f48177 0x2ec42f80bf108e))))) (q (q (q (q (w 0x2fe25d85b28177 0x18bc1e886bf0bc5 0x2ec6534d4b8c66 0x2ee22a84510896) (w 0xabc1c28a851149 0xec4225845508a2 0x1a4425286330bc6 0x16ca6bfc6310c5e)) (q (w 0x34840a68d818ab2 0x22cc22a844b08a2 0x12946bf8d471a96 0x20b431786310d22) (w 0x115422882af070a 0x5f45104d7f8896 0x18cc31781ed0852 0x2dba510c05f096e))) (q (q (w 0xec421283ef1aae 0x5f40db85eb10be 0x114422581ed03d6 0x17c319862f08aa) (w 0x9cc6bf8617114a 0x11441578385105a 0x22926abc44b08aa 0x217a510c3d11442)) (q (w 0x30c5948d7f9746 0x288445985570a16 0x17941d8817d1942 0x1a341c68d210bc6) (w 0x8741398d570dce 0xe1441686330c5e 0x112c22a8451055e 0x355e07d87309443)))) (q (q (q (w 0x2dbc6c1c0ef0f79 0x16ac2c1857d0fbe 0x351c2528d210aae 0x112c31886170d22) (w 0x351e317845508a2 0x6bc0db82fd10bd 0x229402f81eb1b0b 0xec42854d479a8e)) (q (w 0x7940be82d70bce 0x34842ab86d51b0a 0x22cc6a386e70d1a 0x1ab436086bf108e) (w 0xabc1c28a210d4a 0x1154228844b04e6 0x288641680bb0c5e 0x3243a885350e51))) (q (q (w 0x107434e8be1097a 0x1b7c31f84830086 0x28ec34085f90bea 0x189c37485a50cb6) (w 0x7ac0c288dd1122 0x361442388b303ca 0x1a9435686c10d7e 0x28441680bb04e6)) (q (w 0x8744688a21056a 0x35ec6b94d478446 0x24345b78ca71ae7 0x15c22a84510896) (w 0x33c17188469b0b 0xf544598d850186 0xec42f7862307a2 0x7ac0be85e50bd6)))))) (q (q (q (q (q (w 0x20b4319862f03ca 0x34fc06d8d7c9b0b 0x15c22587bd0222 0x2dbc0818d569b0f) (w 0xf5445980cf121a 0x26cc4238d8707a2 0x1144225821d17b6 0x329a486c3b108aa)) (q (w 0x179401d8bdb9afa 0x1154228844b121a 0x6dc42f86330c5e 0x2c9425e490d905a) (w 0x335c2be858b08be 0x196c51d86df0d02 0x35f26abc8910c4e 0x17ac3de8111006e))) (q (q (w 0x18cc3178057121a 0x243641681b710be 0x2f6a6c3c5ef0c45 0x17942f58d8707aa) (w 0x217c48681ed02fa 0x9cc6a38d85036e 0x18bc22a84510896 0x20b44688a210c66)) (q (w 0x1f32486c391071a 0x5643ef47cd89e6 0x1b7c1898583072e 0x29020acc65b0daa) (w 0x2f6e34086df094a 0x1b7c34085a702b1 0x5945ed41598cb6 0x5646904bdb91ba)))) (q (q (q (w 0x112c139865b17b6 0xad405d845508a2 0x288446e8223043a 0x248a0acc90d11a2) (w 0x2f04174490d8c82 0x5f40c388471443 0x31625edc27303ca 0x1f7c42f8d47836e)) (q (w 0x20b46c2c0ef01ea 0x114422a8b6f194e 0x2fcc17e4d878896 0x28861638a2097e7) (w 0x1cc26c4c2c717e5 0x5546bd8bc301d6 0x31646aa87df00ae 0x2a7445281b70f7a))) (q (q (w 0x6dc6c3815904e6 0x2f8a6c5c82d10be 0xe2c51a4d8d91fa 0x87451081ab085e) (w 0x362465382c70d4a 0x114422582231b16 0x173c2f780bb08aa 0xf12217cd8702b2)) (q (w 0x14841f782dd09de 0x163c472852511e6 0x6e43de80ed0fbe 0x25ec59b846303ca) (w 0x5640c38d8704e6 0x28862178847105a 0x1cc6c3c0db1a05 0x61c5108d7e9b13))))) (q (q (q (q (w 0x564139842f108e 0x36c0884159905a 0x28861f78420885f 0x232430d8d4b1451) (w 0x18e425284bb11a2 0x285451d86810aee 0x28a632d84550896 0x18d427986c90d79)) (q (w 0x35fe36182c70c66 0x23723f4c7e90135 0xaa41c282ab1452 0x564225845508a2) (w 0x305c4524a2984e6 0xaa41c282731452 0x196c225845508a2 0x28a60ac82ab11ba))) (q (q (w 0x10ec02980390e61 0x1f448084391af6 0x12e446888a50c36 0x28ec3408639094a) (w 0x112c22a8451070a 0xaa413988dd0cb6 0x28a41c881590556 0x1154228844b194e)) (q (w 0xe460b285c482b3 0xad2514c08b0149 0x354a60bc6150c22 0x89c40881fd096e) (w 0xc4c52541fd914a 0x362e1f385249aa7 0x30c26c7c187108d 0x18bc2f385e30d4a)))) (q (q (q (w 0x155c6904d918c66 0x1414061811102c6 0x1f46c883b10a12 0x235c6b38d4d1166) (w 0x112c228845502b2 0x2d6402f8d649b27 0x112c308860b114a 0x17926cac45508a2)) (q (w 0x18044688d978d4a 0x7b40d7817d030e 0x9cc02f8d9983d6 0x20b415783850c5e) (w 0x18cc0ac88d70556 0x18c4225845108aa 0x18bc3188d989b37 0x32842f14d998c66))) (q (q (w 0x18bc10e8ca18bca 0x4446b34d9d8c66 0x20b40f089150186 0x2d645ed80570556) (w 0x28dc3ef81551b3a 0x23ac35286c710be 0x30b445f82d30c02 0x359c6cc8d9b114a)) (q (w 0x112c22884550c66 0x235c155882d0c62 0x7525edc27302b2 0xf546b8873101ce) (w 0x23442f285e70d4a 0x6bc0f2817d030e 0x18bc111827317b6 0x235c6b382ab105a))))))) (q (q (q (q (q (q (w 0x366c452863302b2 0x22fc27388b297b7 0x18c46168d4d1b26 0x35360ac88d70c66) (w 0x180c2ff81ef1b2d 0x229425c842107ce 0x18c46c883b11a9a 0x56446b86330c5e)) (q (w 0x115422882a9070a 0x2b0c4524d4d8896 0x9cc15483851b23 0x2f6c46e8d4d16b2) (w 0x364e228844b08aa 0x28dc3ef81551201 0x1b1c0d6885f006e 0xb4c10e8601040a))) (q (q (w 0x18cc61688bf00fa 0x273c42f4c2d8c62 0x30b40d781cd1b2f 0x235c6b38d4d1b26) (w 0x30b65ed88dd02b2 0xf9c0ea80f51ae9 0x1afc2ff8d711166 0x5f446885e50d4a)) (q (w 0x88c0d781e5130e 0x18c4319882d0c5e 0x324c061894e9a9b 0x1b1c6ce885f16b2) (w 0x36646a686010d4a 0x30b441682b502be 0x18c410e827317b6 0x1154228844b0446)))) (q (q (q (w 0x359c0ac88d70c66 0x13bc351494f85a6 0xabc6ca838497b7 0x1154228844b04e6) (w 0x442616c15911ae 0x15c0f089150186 0x87415a815f139e 0x359c4a78c2d0446)) (q (w 0x2f6c45f42b5905a 0x1c6c3ef874901de 0x189c17a835106b2 0x359c4e781b10576) (w 0x7b40bf818702b2 0xd4417a4c2d84e6 0x61461685ed1a9b 0xad40f6818702fe))) (q (q (w 0x189c13989cf036a 0xad641682bb1122 0x1f7a616c0c31131 0x3b41f388bf1416) (w 0x217c363860901ea 0x235c3198631056a 0x22ca15acd6702b2 0x34826bacd87140a)) (q (w 0x11442258d75179e 0x7ac02b8d6708aa 0x35f413981af105a 0x6bc6cb8d67056a) (w 0x18546c842b5856a 0x237413982a9070a 0xad43078b590556 0x11442258455129e))))) (q (q (q (q (w 0x104a15ac15911ae 0x17c0f5494f81e2 0x1894157838516b3 0x11442258273114a) (w 0x35f465d81af08aa 0xb1c64b81cd105a 0x2ec6b382b5108e 0x44205dc15911ae)) (q (w 0x2ec60b807902be 0x35f406c8223043a 0x211c6b3815911ae 0xf9c50540bb856a) (w 0x22fc3ef80bb0bfe 0x18c436380f501da 0x359c0ac88d70c66 0x34c06c87308177))) (q (q (w 0x282e2068901070b 0x305e5e180e50755 0x11444088d830826 0x211a690cd6702aa) (w 0x217a690cd21056a 0x1f7c45f80bb146e 0x15cc2df4d219a42 0xeac534838d1776)) (q (w 0x112c408816301d2 0x235c690840908aa 0x359c15a884702b2 0x69c07483aa94d3) (w 0xee446886c10bd6 0x23240fe84210762 0x18bc40884ff14d2 0xad442383e70c66)))) (q (q (q (w 0x348420488a51ace 0x35ba0fec15911ae 0x22cc3a687e51792 0x359c15a884703fa) (w 0x14c0ac88d71a42 0x29a602881d483fb 0x348630485ff03ee 0x235c31982230c62)) (q (w 0x35be05d81fd02b2 0x1ad41738313190d 0x1b0c06e8d6f0d66 0x321e6b382b5108e) (w 0x22fc54f8d7905cd 0x348435286b50d8a 0x18c415a80bb108e 0x56446b86330446))) (q (q (w 0x2ee64388b303fa 0x87430886150565 0x258a0acc0bb0446 0x1b0c45941fd8282) (w 0x18d427284e70d7a 0x305c3de42b58c66 0x21d450087df1022 0x15dc29246358176)) (q (w 0xc9436a85470b7a 0x1f7c0ad8635108e 0x356445f84131402 0x11443008d7103aa) (w 0x18c426d88750c66 0x87405d82b10566 0x260231ac3e70446 0x1b1c42f89818692)))))) (q (q (q (q (q (w 0x2ec43a82730c6a 0x180c3638a688c6b 0x88c31886330bfe 0x232231ac63514d3) (w 0x217c43a863512c2 0x10446094c178176 0x18c460b88bf0d8a 0x29a653486330446)) (q (w 0x1f7a609c0ed0f79 0x9cc5348c1312ca 0x2ec43a86351192 0x21d41398b5a8c6b) (w 0x166c6734a698176 0x53c0a088c90fbe 0x18d434682b114d2 0x21d4111821d0566))) (q (q (w 0x2f8a534c7bd0176 0x276416c4c17858e 0x1ef460b8847064a 0x23e44598c171b1e) (w 0x11441f38413000e 0x234441680bb10ea 0x301a47cc7bd117e 0x32144598c878772)) (q (w 0x61c42382c7056a 0x18240d781e502fa 0x29a445f87bd11f2 0x9cc31986310d8e) (w 0x23440ac88a5105a 0x87415986350c16 0x1d1a31ac2230176 0x158e37a85510ac6)))) (q (q (q (w 0x217c43a82731119 0x21d419580bb0c6a 0x243c2f246358176 0x18bc113822311a2) (w 0x18c457148f98c66 0xd2417c490f8c66 0x2ec43a81af14d3 0x326c50587bc95c7)) (q (w 0xd241bf813d00a6 0x11443188ae30c06 0x21d431a82730c66 0xc8c1bc4a0b8176) (w 0x2ec43a827315c7 0x21d41a48a0b108e 0x14c1d54a0b8176 0x1ef406c80d31a43))) (q (q (w 0x1824191884705c6 0x18cc40886311862 0x282c1bc831303ee 0x21d41a482730c6a) (w 0xc8c4234c318176 0x1a9435a82e51acf 0xde41898c3103f6 0xd2431a82731416)) (q (w 0x217a0fdc0bb10ea 0x104a505c1fb1ab2 0x5645058c3180a6 0x1b1c0e6890f0c12) (w 0x114431881fb10be 0x217a0acc6350c66 0x23b446b41fb9222 0x2ec43a834902b2))))) (q (q (q (q (w 0xab40a587988c6b 0xd241bf863511ba 0x243e05d887504e6 0x1e6415688ed11b9) (w 0x3182505c15911ae 0x282c05d887504e6 0x28341f78d569417 0x56446b865b04e6)) (q (w 0x355e60987de98c3 0x243c42f8a0b069e 0xbf2505c0bb10ea 0x1b0447c4d6f858e) (w 0xcac43a48f991a2 0x13b428f4d718176 0x8cc11b85d89aeb 0x364635682fc9b1f))) (q (q (w 0x1f7a6c9cc1306dd 0x1afc2f24d95869e 0x166c6ca86e29b2f 0x36143de4d998aee) (w 0x36760ac88d71b37 0x254a6cfcc370b79 0x33dc42f86a1036e 0x28043ef87bd01da)) (q (w 0x56446b8d9d117e 0x20b405d8875114a 0x2cb44a94d9d9416 0x6dc5344b2d836e) (w 0x3ec5cf83a89b43 0x2925cdc4311736 0x1f7c04f8963027a 0x21d413984510446)))) (q (q (q (w 0xc4c1714da38176 0x211c6d1815b1a12 0x17242eb897b0c8a 0xf4c01a88d11166) (w 0x10b45a888830072 0xacc15884db0762 0x235c4168223043a 0x224405d887502b2)) (q (w 0x1cc44c1840b0e62 0x20445cd840b01f6 0x136c6ce8da110be 0x88c10e82b30562) (w 0x235c505882d1192 0x10b605d887502b2 0x1c03784170871 0x1ef2037c15908a2))) (q (q (w 0x260e21c881180f2 0x260a21ac8110869 0x20460ac8451082e 0x2044032808d1451) (w 0x28043ef815b00de 0x136c6ce842d117e 0xacc158844b1192 0x21d45058223043a)) (q (w 0x13bc4b540658176 0x224431389571536 0x3f44b0885e80df 0x288c333871a811b) (w 0x1cc4057896b0dea 0x624037808d07f6 0x23442e485db0306 0x22443138d4b07a6)))))))) (q (q (q (q (q (q (q (w 0x25943ef857d1686 0x282c0ac88d7105a 0x9cc05d887500ca 0x2614459406f8762) (w 0x2ec43a806500de 0xac426c843480df 0x282c111821d0566 0x1be45f806f0176)) (q (w 0x1bc046c053082d 0x217a037c15908a2 0x20b459680af8202 0x282c43a815911ae) (w 0x260a037c06f0176 0x25943ef806f07ce 0xacc158827309b2 0x21d45058223043a))) (q (q (w 0x359a037c0650176 0x10b605d8875058e 0x235c5058d9b1059 0x15f452f443582b2) (w 0x229421a88bf1023 0x56446b806500de 0x1be1f78a2e80cb 0x2972030c70100c1)) (q (w 0x1c1c38d470187f6 0x26162a786d09307 0xd3c1a480af0fbd 0x1a9435a82e4815f) (w 0x1a343478d489453 0x18d409e88c911ba 0x194139837f12ca 0x18d605d88750692)))) (q (q (q (w 0x18d631a8d830fbd 0x10b417e810106dd 0x89c11180af06f2 0x1b2405d887504e6) (w 0x23d2057c63510be 0x30c06e88b3025a 0xdfc1bc831305ce 0x22fc05d887504e6)) (q (w 0x3b46ca436f815e 0x21d435287bd06de 0x364c17e436f8176 0x2ec113822306de) (w 0xc8c1a7837886df 0x9cc07687df085b 0x211c3de80bb10ea 0x35c4446436f86de))) (q (q (w 0x21d41b7885f04e6 0x1b7452f436f8176 0x10940f085f90c6b 0x17ac45283b107de) (w 0x5f40c388d10c2e 0x211c19282d906f2 0xacc6d0885f058e 0x18bc111821d105a)) (q (w 0x235c03282730c66 0x22fc05d887502b2 0xdbc35682b9015e 0x217c0a28d568d5b) (w 0x21d4139888d0702 0x1ab415687990176 0x217c6858910945f 0x211c1638319175a))))) (q (q (q (q (w 0x199c51783251b1e 0x229446885c919e2 0x2244313861d0c32 0x2bc45f815911ae) (w 0x21d403286ad06de 0x28463040658176 0x87403288dd056e 0x2bc45f80bb0446)) (q (w 0x12c0fa81d880cb 0x76408181d68143 0x7dc0f785e4815f 0x7d603286330c5e) (w 0xc8c0be89b3108d 0x75c1bc81e50626 0x147c0fa86dd105a 0x17e4468869d0d7e))) (q (q (w 0x88c1f78a9d0bee 0x21d403281af04e6 0x56446b88a50176 0x10546cc852c856f) (w 0x21d422886c90396 0x19405784f30176 0x217a1b7c22302b2 0x88c057836f121e)) (q (w 0xadc45f815900ca 0x7d635f81f486df 0xab426f86ed0d21 0x2344511865b11ba) (w 0x112c31881f703ea 0x1940d7862f08a2 0x56446b80bb06de 0x88c15b88bf015e)))) (q (q (q (w 0x1ef2057c06502b2 0x23444bd8847182e 0x28421983b107a2 0xacc15884d903ae) (w 0x76402a8007043a 0x2ec0328223015e 0x75e0ac88d7105a 0xdf215bc71f0ee1)) (q (w 0x119436e8a2d0632 0x16cc2d882350a62 0xec425285db0bae 0x22440a884370872) (w 0x2bc11180a104e6 0x1e6454d83e70b92 0x288c32d88dd055a 0x6bc0fb80bb10ea))) (q (q (w 0x235c0fa88d100ca 0x23221b7c1d702b2 0xf9c46e836f158a 0x23445118a9b0cb6) (w 0x6bc05781d703ea 0x235c11180650142 0x2eac0ec40af82b2 0x2a6c1f38ac50562)) (q (w 0x2ec225821d0b9e 0x19405081af11ae 0x1354057822302b2 0x1424067884683af) (w 0x17dc0ec869d11f2 0x10e41d883e700aa 0x75c46886171902 0x19405081af09aa)))))) (q (q (q (q (q (w 0x22cc0ac88d70446 0x7bc2f340a1815e 0x14403241d783ee 0x23e4502884683df) (w 0x88c0f781d903ee 0x2bc459815900ca 0x2a7421a88be83df 0x235c05088a503de)) (q (w 0x28603281af02b2 0x15dc3758a310a09 0x12940eb8a150762 0x17d434088d10d3a) (w 0x2374159865b1446 0x18bc111821d0142 0x235c03281af04e6 0x2ec05788b302b2))) (q (q (w 0x7dc30b82b28143 0x19405d8223043a 0x28605088c883af 0x211c0f7c5571965) (w 0xf7c2f581f58d82 0x7640f2800702fa 0x112c11181f7105a 0x6bc13986330c5e)) (q (w 0x2ec43a80a100ca 0x7de05788b302b2 0x22cc0fb81f519c5 0x2ec43a80a1015e) (w 0x2ec0f7887483eb 0x7be05080af1166 0x1b04416895d0bc9 0x9cc319862f11f2)))) (q (q (q (w 0x7de2e78065035e 0x75c0fb81ef108d 0x197c49141d783ea 0x2ec0a7887483df) (w 0x152436e85ac83eb 0xdfc12d82ff0e3e 0x7940c181f50702 0x22443138a0b105a)) (q (w 0x122405788b304e6 0x21d40508a9b1446 0x235c0eb88d10176 0x19603281af02b2) (w 0x1c4a050c0dd05cd 0x18c6b940af8df6 0x57c0748bd30e62 0x155c3f288b28177))) (q (q (w 0xf8428741598a8e 0x7d61f78b0883af 0x248a0fbc4b519a9 0xb62158c63d0c76) (w 0xee4284436f830e 0x10d62c187de86fb 0x2e3a2a4c17d0bd5 0xaf416c45db8aae)) (q (w 0x1b1c15a85208c67 0x199436f42b5858e 0x2dd2356c5810c7b 0x23e61dc88d78a9e) (w 0xfbc27685850a3d 0x257637c8762921f 0x13024b5c96b0bed 0x120c36f44c1964a))))) (q (q (q (q (w 0xfec54d4a0b890a 0xd0c37041b98372 0x496092850687f7 0x1a02517c5650da1) (w 0x16f2518c4830cc2 0x95c0f54a5d89ae 0x2c960da86f49613 0xa341bc4b9b8e36)) (q (w 0x318629886d09757 0x248c659c31d0da5 0x3426331871a99c7 0xde26a5c22f1245) (w 0x19f2144c3290512 0x1bd26abc6810462 0x15542d94d6787e2 0x35ce13e89229ae3))) (q (q (w 0xb046c1c2150e1d 0xcec1c94d938382 0x1b4422e867c9b2b 0x121c2104d998c7e) (w 0x360c0e04d9b8906 0x367660c83949b07 0x368e1a683430e39 0x1f7a6d2c58f1221)) (q (w 0x1ef443a8a0101da 0x36a607a88be9b4f 0x1b426d3c7bd1b4e 0xc64685863f19b2) (w 0x264c448862706f2 0x1b4266cc6e10cc6 0x1bac66c867b178e 0x15dc37088750cee)))) (q (q (q (w 0x33662738cfe978f 0x6c40da801b1a31 0xbd417c87310586 0x22446d080e501d6) (w 0x55c5e386e10916 0x24443de8a370fbe 0x21d46d3885f0692 0x1c40cd8200978f)) (q (w 0x3ac17c8731035e 0x1f7c5e3882d01ca 0xd243de8065146e 0x2f1e43a8da710be) (w 0x1ef45e380ef117d 0x1c6c4c986689a33 0x6d437e86f50ee2 0xb0444886271b0a))) (q (q (w 0xbe412c82f50586 0x3a4398801b0692 0x20b26c2c7bd01e6 0xe143988d8519be) (w 0x244424580f301d2 0x369c42f83490dc2 0x1ef45e388bf10ea 0x4f41958abc870b)) (q (w 0x21d468c87df070a 0x292c65d88d0870b 0x1b9c1898d7d11ba 0x1946ad839b0726) (w 0x36a416387bd02c6 0x342c5fa4bc78f7a 0x154c31f8641193e 0xc4c46e86d50da6))))))) (q (q (q (q (q (q (w 0xd5c1cd83930dce 0x2244313833d06a2 0x34663de816300ca 0x292a5e0cbc10f79) (w 0x224431389db144e 0x2eb4323892293b7 0x135418988a50da6 0x23743738697073a)) (q (w 0x96454888d113b6 0x1cc415c869f0582 0x39407582f505f2 0x1b8424585851782) (w 0x28dc3ef8d190dc6 0x224431786270c62 0x217c3de816300ca 0x1f7a4edc385178e))) (q (q (w 0x289e2bb859b05da 0x1b9c54084e114e9 0x1cc41cd8bc317be 0x289c07780f306e2) (w 0x276c45f80bb01d2 0xe140b18bc710be 0x114422582270446 0xe163de806508aa)) (q (w 0xdea225c02f0a21 0xd2444c84518256 0xc9436a8da710be 0x23241c2884710ea) (w 0x8746ad8d9488ab 0xe140b18065044e 0x8763de8da90f7a 0x17b40b88351185d)))) (q (q (q (w 0x3243518cb50df6 0xaec448862709ce 0x1d22113c1870046 0x14c464f8747185e) (w 0x229435185211a6e 0x144428983d109ca 0x234411388b30d7e 0xaec4488627030e)) (q (w 0x1cc2113c0c30a8e 0x2f7408880e500e2 0x8d42328227105a 0x226436982d90186) (w 0xaec3de81630daa 0xe144238a370fbe 0x211c198821d10be 0xd643ef4227870a))) (q (q (w 0x22963de80ef05ea 0x217c15d8227117e 0xe144238455043a 0x2b5c459421d9192) (w 0xb1c3de8a8b1afa 0xe1626d8696844f 0x1f7c4888c1310bd 0x115610e828d12ca)) (q (w 0x1943748d511b39 0xe72464c21d0b4a 0x169403286e91832 0x151c0fb48d1843a) (w 0x1f7c0aa88d083ef 0x21d4464885f146e 0x15f43de867708aa 0x16943764455843a))))) (q (q (q (q (w 0x16c2464c373043a 0x232434b84a5029e 0x15f4032862f0c62 0x20b422a88dd043a) (w 0x2ca43528bf288ab 0x35445e08c19056a 0x8742be8223058e 0x1b8c60c8aec8447)) (q (w 0x55415ac21d00ca 0x88c42f8a370fbe 0x15f43de845510ea 0x7ec1138223843a) (w 0xad20fdc21d0afa 0x22cc10e857d1852 0x88c0fd88750136 0x7ee10e85a50f7a))) (q (q (w 0x2afa111c14f0439 0x121449142278516 0x1be0db806e856b 0x7ec4238bcf0439) (w 0x1156352860883f7 0x1c02317c55b14b1 0x96c2fa4631837a 0x88c1bd48c984ae)) (q (w 0x7ec6ac88be91a3 0x15362a6844291bb 0x237442f834911a1 0x77c16c48d190ea) (w 0xf7a0efc37912f2 0x53410e4965805e 0x276c0ac85ac93b7 0xe4a0acc21d0f7a)))) (q (q (q (w 0x5643cc815f1832 0x7ec45f821d00ca 0x229442f40658f7a 0x217c03288470576) (w 0x22fc468833d11ba 0x2ec3cc406583f6 0x1ef40fd88bf02b2 0x19603286e28177)) (q (w 0x56645982231391 0x562111c21d1afe 0x56610e87bd01ba 0x1bd41bf822f0e35) (w 0x6c40da81490036 0x1f7c39882c10586 0x3cc07482f505f2 0x88c42f834901de))) (q (q (w 0x22fc3de88910c4e 0x211c10e806503f6 0x66c6bb4223905a 0x7ec45f815905c6) (w 0x211c11180650626 0xd2461741598f7a 0x56419180648447 0x211a05dc0bb10ea)) (q (w 0x19603280bb0662 0x16aa05dc2bb13cd 0xee44824159896a 0x1cc60a88c468c4f) (w 0x3bc03284350439 0x1963de81fb117e 0xde20fdc0d10de9 0x121c291421d8252)))))) (q (q (q (q (q (w 0xf1c2988b74886b 0x1b7a39cc7390886 0x162c28f87998912 0x1e6624387988f7b) (w 0x1b4a3efc54f0da9 0x9440e1482d8c8e 0x7a2423c1e903da 0x1754368485f808a)) (q (w 0x7ac10581c290eb 0x2246423822d0326 0xe62452c67d11b5 0xd2437048b384e6) (w 0x1c3c3858890917f 0x1a0a468c6f30df6 0x8b40f548dd845e 0x2edc439422d83d2))) (q (q (w 0x61c66e49058c52 0x289e37d871893b7 0x16142c58cd90885 0x29d6194882c94b3) (w 0x2a2e30884d50861 0x224255fc2c10e39 0xe9c3a587030e2a 0x2f0618c86d296eb)) (q (w 0x2f1e1dd83e91a45 0x2bca25ec28f0979 0x6cc4914c13851a 0x323c38d4c2987ea) (w 0x323e0e98604988f 0x2d522b1c0cd0ac5 0x18b43514b55803a 0x33761d98442996b)))) (q (q (q (w 0x7b213bc2770e35 0xd443714d198462 0x941dc88d09aa3 0x356633186e491a3) (w 0x61c15d817f0bd9 0x35de2a785389ab7 0x5c26bec2ff0dc5 0xfa41f781718e86)) (q (w 0xa1413c871a9aff 0x9de14182769b0b 0x9dc128806103d1 0x1863d586f50e36) (w 0x2342128c31d0c65 0x1b62319c3ef0836 0x12f433e48d1863e 0x337666e8504897b))) (q (q (w 0x2f1e1d983f1178d 0x217e291804310bd 0xce2f580331921 0x32460bc817705f9) (w 0x36560bf832d05bd 0x33a617b81b719d1 0x1092557c4e7155d 0x17e26cec3f100b6)) (q (w 0x106c4484da7836e 0xe02448c52319ee 0x8d40f64da98296 0x36b61f885229b57) (w 0x36be000843512e2 0x1c2e38587131121 0x1eac27386330a45 0x36bc3a1870a8c67))))) (q (q (q (q (w 0x1eac27380250766 0x1c2e01287ab12e2 0x289c645817d10bd 0x84c65a88cf0162) (w 0x158a109c0c30f56 0x182c2f14563818e 0x9c01081e89123 0x8b2513ccfd0dfa)) (q (w 0xffa6d8c1b50086 0x36c4513873b036e 0x1ce41e3870d0e66 0x114221ec43d0882) (w 0x1734448412f825e 0x8a603282288883 0xd82228c0651281 0x1944d1436180ca))) (q (q (w 0x1ce6032896c8e1b 0x264239dc065137d 0x194521489180ca 0x25b60328a889283) (w 0x295a497c065125d 0x194554499180ca 0x26fe0328a0e9347 0x2982006c0650019)) (q (w 0x1941524a0f80ca 0x4e0328012854b 0x2dfa00bc065002d 0x1940494a2780ca) (w 0x290e0328b888127 0x2d8a52bc0651771 0x1945ff4a6180ca 0x244e03289129513)))) (q (q (q (w 0x316a554c0651951 0x1944da4b6380ca 0x26d616086a280cb 0x1c5a5bfc2350325) (w 0x1c241d386a30602 0x31843ef8b7f0e06 0x942818b310e16 0x2abc21a885f0006)) (q (w 0x2dd2384c4e711ca 0x2c429186a30836 0x9455784e70c66 0x1ccc1d386a28837) (w 0x106c5f083c70162 0x1c2401287ab09ce 0x2114109885c874f 0x239421a83a68427))) (q (q (w 0x139c55780250426 0x139c6038503135e 0x148c1f8843c8427 0x2abc47284e71b5e) (w 0x1bf452c43a78f56 0x1eac47283a70837 0x84c47280c70b16 0x26bc2818b31004a)) (q (w 0x1b044ba42138a06 0x32d446786d90572 0x301a1d3c629108a 0x1e72109c4e70426) (w 0x10d648187b502ba 0x16142c58cd90e15 0x239427385650a0a 0x1b9c4b6443d955e)))))))))) (q (q (q (w 0x1c045aa841a8c67 0x239421e81b719fa 0xe9a109c2130f56 0x2abc27382130aca) (w 0xe4a109ca110186 0x343f843a784e6 0x10f614686828837 0x296436882c515fd)) (q (w 0x239427385051636 0x31c10987ab155e 0x95c37042c591ea 0x1594162470184b2) (w 0x1c262b28b30858b 0x6c40f242c5858a 0x26d4030c0610e36 0x1eac37a85d10c8e))) (q (w 0x1eac37a80608e17 0x18419986d880c3 0x21d442f870b11a2 0x267428280c7019a) (w 0xb1427385651426 0x30c7090426 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(25,604186074244249544311061151885),(48,5839167529),(50,1040433780048076967),(55,3800452665382795665449),(70,126458200178887),(73,9445602259984048185489),(77,8265100717857529208985),(80,9002970478057132277913),(81,7047444454062500708488),(87,1328598175166021636),(93,5704704053),(95,508960090381090833),(146,414377900465692699),(151,51131653275669),(172,508960090515800137),(181,144296340263207871467024384530026814652420),(182,131957301944492),(183,7859218298442515480729),(184,262474119626695511910847709250),(185,884801),(199,10773132750418941878276),(200,10773348923201055662084),(201,10773348927599370608644),(212,810742502202318980),(213,1026915284316102788),(214,1026919682631049348),(220,463926292795170823),(223,262460819745340580137078677510),(224,10847144907794660253702),(225,10847144912193109417990),(234,819750800968704134),(235,604183656060510382628976263300),(236,1035923583082487942),(237,1035927981531652230),(239,19647332235249081842548777),(247,18777597050402363529304283675741339692),(248,86871083065377),(249,963858841547317340),(250,508963389520404553),(251,995357646566121545),(253,119989023840511190087385094),(254,4362469407),(266,1769972931565568044),(270,292768063861039125),(273,463906499438485545),(275,292763115588943889),(276,102266259734690),(278,88255274414892394825711620),(296,3959857188),(305,131957436039345),(312,1080973868241920017),(315,14610298719827592028177),(324,62126769553453),(331,277330607695589446404865884176),(338,869296994543485073),(344,2292182188181463838263381710028846),(346,2251609936497483573855380341899308),(347,1652879341253935148),(359,75566940623001156706558099),(369,103366241058964),(374,6308683807),(391,16846110911),(392,9224227824150620070042),(426,30239724191775),(432,869299742987010207),(435,60480052568134),(439,454896551270432809),(446,454910297112125460),(450,77380144857966263972266129),(452,2150187984958800258232302042628102),(456,9445746396615688069265),(463,80273342496835),(467,869299194304921649),(468,887298196832829572),(469,896305396087570564),(470,950348591616016516),(471,124804368744580),(479,6778691661),(482,25390246441303524251942918),(483,11953940561512800755716),(484,11953940565911115702276),(495,954875284611965060),(496,1026932878649892996),(497,1026937276696404100),(498,125359158239381),(501,508963389319012425),(508,463924642990972935),(509,7382507579),(510,12027664488512367419431),(511,12027736546106405347334),(512,12027736550504854511622),(521,963883583378350214),(522,1035941177416278150),(523,1035945575865442438),(525,65894058146388948185825332),(534,35737685065759),(535,959354691828908165),(538,106113677393950),(542,508966136890007593),(544,9003096605238333579460),(545,15053020595190753755202),(547,923326993851793540),(549,990909025943101573),(550,932334193106534532),(552,9445746390018014355616),(553,986377388634980484),(554,9039976579837755703462),(555,119860593524899),(572,66800826099900788803485832),(582,4058707082415199346758),(583,62128246087753),(588,1035950524204638342),(600,55530505183249),(606,55829868007631132482757242746137092137),(608,2271892347914856037619194541916176),(625,7896075746796725084252),(632,14757800630218742456338),(648,120960574849172),(652,4161200181),(666,52232909922324),(676,9003074083391570214949),(678,123314344747336098625716290),(689,32039965697034236815646726),(695,15034196180),(698,7859218307238809895077),(727,436900847076114449),(741,16108069005),(745,490947890223923237),(749,815207064401518665),(752,604185166959516967586600624276),(755,1062977070777794724),(758,144296340263207871467024375518977994047492),(766,131404995559591),(769,1071984270166769830),(771,1031423831812808851),(783,569521335144933125875760955528),(787,454910297179234340),(791,53331481591825),(792,56630687752199),(793,72846082535909922618753184),(794,499956189326024767),(798,6912983119),(805,13429734148748914294828),(810,131957301805228),(811,130307430383788),(820,13503521126143398363182),(824,131957436235982),(825,131957436039342),(826,131407076245678),(854,6913007695),(869,74357940935341590908985522),(870,16846110906),(887,1751936540138848260),(888,869299192425062449),(889,1769950938648330244),(890,1787965337157812228),(891,753717),(892,1751958533056086060),(893,1823994134176776196),(894,1842008532686258180),(895,59380406575172),(896,385063),(898,3219749),(899,3252517),(902,77380144857964065150337196),(904,3252519),(906,3350823),(908,14905230450026009223186),(909,1783483730447679532),(910,1819512527466643500),(911,1842030525603495980),(914,3350833),(915,14352044320389790793794),(916,14499618272979467206722),(917,14794766178158820032578),(920,436884902143926289),(922,3252549),(923,3318085),(924,73753330478608783041462468),(925,869298644079460514),(927,3252551),(928,3318087),(929,14942340130748496445506),(930,14942268070955837972498),(931,14610298737421724516418),(932,218259904036963),(933,224307217989731),(934,815235655193903188),(937,1098994319703179412),(938,80273342496875),(939,12950091770787864870978),(940,756685010740740136),(941,1026900988382969956),(942,900800198816596040),(943,954843394345042004),(944,864771401797632064),(950,1080944183911415920),(953,963850593599782998),(954,819735405523927094),(955,1035908187637710950),(958,486444288650321940),(963,1491011),(964,83572682702980),(972,647239),(975,9445602264933595340953),(981,67),(982,1008886589873487968),(990,5839142991),(992,1031442526463664276),(998,609136020754357696186654720134),(999,711649014467035166),(1007,6107603004),(1010,990910129817165977),(1012,7859218305040390627481),(1014,9076870067985376272585),(1016,810728206269186100),(1018,864791744037814336),(1019,490936345016475718),(1021,8781695141208258961583),(1023,1067469673342738564),(1026,1941725),(1028,6510313503),(1030,14966202471),(1032,56631359103049),(1038,8449568160242751143996),(1046,6778486829),(1051,454900949786730537),(1059,88859811120683203371794438),(1062,1031445275242807497),(1063,8892371098750474723463),(1071,391858250309730311),(1073,1031445275377049801),(1074,2150098844208105591415721020260358),(1084,1153045214430617760),(1085,8892362091552025682056),(1087,959376683940782227),(1089,8892362091551219843205),(1091,887309742778818692),(1093,35737819299871),(1094,35738154885168),(1095,8560329705973257527462),(1096,77380144857964065150599372),(1097,8855301951524280041616),(1098,3691421727),(1099,16106971203),(1100,32989040254996),(1106,1080924390957080656),(1113,9445602264933595349041),(1119,7382507575),(1124,56631426015279),(1131,6107603012),(1134,508966136889974829),(1135,292766964819165215),(1136,35738154885151),(1137,463922444504809545),(1138,6308946005),(1139,56629546901542),(1140,6510010399),(1141,1071984270166614182),(1142,7584145470),(1143,102265185853589),(1144,8302039248048467902494),(1145,6308945971),(1147,954847242501128222),(1148,55531444805705),(1149,9002970490153102114949),(1150,959382182841196677),(1151,990909030104211609),(1152,905316444572688532),(1153,869283249036984350),(1154,12885778485),(1155,73753182891143743537709225),(1156,74357498236005668642955430),(1157,9003024534998502449353),(1158,2292182188181057955849465059819566),(1159,56630956449865),(1160,6308765751),(1161,869296994543542434),(1162,30240126828564),(1163,990909029768831124),(1164,9445818439364976648352),(1165,9445818456959310438560),(1166,6198795141428650868776),(1167,7379386762146062336052),(1168,8855126288044705611828),(1169,262470492037476332793191841836),(1170,1098995419684708499),(1171,7933005284632488460420),(1172,91812442480648),(1173,55529901023268),(1174,1044949476249747589),(1175,105015844151461),(1176,6641553030194527731764),(1177,7822144650911939199040),(1178,7895931627206777421888),(1179,8892375584755768656008),(1180,127554691555464),(1181,1153045213624926301),(1182,860291444891771038),(1183,131407076188334),(1184,77380144655277888233537695),(1185,8560158544446727987336),(1186,118207768723486),(1187,84121498599454),(1188,8892235973167320187016),(1189,4362526752),(1190,794684),(1191,7896134315035445354649),(1192,1810492),(1193,35737819299878),(1194,8560320698775009566884),(1195,53332153090118),(1196,13540387581146570522690),(1197,2271904730338006202848682145497134),(1198,1643872141999194156),(1199,108307264643142),(1200,53332152950839),(1201,35737349390367),(1202,954875284611965065),(1203,900803498021822473),(1204,262468981064678267941168398340),(1205,17614360274996717775038350706438455300),(1206,77380144655275140729553056),(1207,32989040255012),(1208,2150183033198643116711202311913476),(1209,1548396),(1211,463901001477644326),(1212,34088551882790),(1213,463926291520200745),(1214,6174548027),(1215,753729),(1216,4362526768),(1217,1319612968828518444),(1218,7248502869),(1219,454892702644117542),(1220,50583374045237),(1221,486444289657053225),(1222,8412616123095850721344),(1223,1080989267109191734),(1224,77380144655277889642840224),(1225,7583834157),(1226,6510329888),(1227,62126568210481),(1228,508960090515300369),(1229,884789),(1230,454914145604223049),(1231,1153027620096827559),(1232,414377898519330836),(1233,77379554359460933129224351),(1234,117658348167263),(1235,74357940935341591244529842),(1236,8412616116498780954676),(1237,33853834118372087590035500),(1238,8412616117598292582454),(1239,6174646341),(1240,81919790981188),(1241,1098981675453816996),(1242,53881573171255),(1243,869298093987987566),(1244,1026930671908069381),(1245,1941596),(1246,9003042535651304448173),(1247,77378373754332164943773841),(1248,454910296977907782),(1249,1098977826827509908),(1250,53332622876752),(1251,900799097895395409),(1252,53332622876704),(1253,436895898602676292),(1254,122602056810528),(1255,3691421734),(1256,5570486310),(1257,47833453879334),(1258,8560320698775009263749),(1259,1080950779504222263),(1260,5839044659),(1261,454899300049428500),(1262,7584129116),(1263,884833),(1264,1031445275242299525),(1265,6510067743),(1266,963862685744357416),(1267,5704687666),(1268,53332622934047),(1269,794655),(1270,7583735853),(1271,292766963879641105),(1272,53332488495135),(1273,12886450351),(1274,8302025743298779676831),(1275,9003056068993060806820),(1276,120960573808661),(1277,8560226109437798293637),(1278,1098996520874180756),(1279,6308765727),(1280,5839003679),(1281,696380),(1282,696373),(1283,1031423831812767891),(1284,117658684211352),(1285,663631),(1286,60480052453446),(1287,77378373745326065200660625),(1288,5839167508),(1289,5704925204),(1290,7584145502),(1291,262466865186185465618499887131),(1292,117658348617861),(1293,105565935607980),(1294,9076811512392852299974),(1295,1108009218089869510),(1296,463918595744276548),(1297,60480052568102),(1298,9003038032051945513128),(1299,604183655986723406334272274580),(1300,135802303979684),(1301,131957435981998),(1302,33551491928950896100589612),(1303,884821),(1304,62128782958640),(1305,6510256159),(1306,9002826357370088792197),(1307,5838921759),(1308,51682885427238),(1309,62129655570480),(1310,9445746396615486808224),(1311,6778748973),(1312,1153045213624926303),(1313,1085473625552068770),(1314,9445746393866908729503),(1315,9445818456958974943392),(1316,609136019573621941037767655577),(1317,7584129084),(1318,9076870067985173766183),(1319,8523251546599468023895),(1320,1564766),(1321,117111142907997),(1322,9445602264932722991264),(1323,604182749107877741626920566946),(1324,15053020597940136878146),(1325,1040435979809603759),(1326,8302034753246343725201),(1327,56631157776457),(1328,65894390187793823386845316),(1329,103366240837765),(1330,103366240018453),(1331,4706034071859358359526735292186756),(1332,4362526758),(1333,1080990368634101844),(1334,5838979103),(1335,9076843046387410083975),(1336,959382182505652377),(1337,4990067045656851374555240179499174),(1338,6778527789),(1339,72846082459332233862955144),(1340,124807187701924),(1341,508946894630821896),(1342,124806717800596),(1343,8781690634858913120422),(1344,968391031027835033),(1345,8892371100950437871782),(1346,360328106927792145),(1347,1153027620096704575),(1348,73751596299995726747181233),(1349,8892371098750475092164),(1350,9445818439364506919072),(1351,954849988797194324),(1352,1031423832416747653),(1353,1108016912255041711),(1354,8560329696077853819015),(1355,963857188186144800),(1356,508966136420106257),(1357,56631627399206),(1358,463926292795432998),(1359,1548373),(1360,959377233696587923),(1361,8855391997672062066729),(1362,8892371098750475092104),(1363,117658348167200),(1364,1013429776953188487),(1365,1080973871933423697),(1366,1153045214430232671),(1368,12685050031),(1369,9076870068535266418886),(1370,9002970490149545255045),(1371,1112506216687542405),(1372,8892371098750474584199),(1373,963869838073380998),(1374,35738154696735),(1375,14905446623357811671084),(1376,7859069664260307075112),(1377,508962288129409041),(1378,8892344063958369771656),(1379,4362510367),(1380,2048766033420227578026672261546020),(1381,8486403092793753395252),(1382,14647138180724012105732),(1383,122407650373614628820762655),(1384,1080990366486618164),(1385,35737819324447),(1386,70125113953013925892128900),(1387,959366238378991749),(1388,9445818456959444811983),(1389,66498779207020608142491780),(1390,824251101054271528),(1391,4362526751),(1392,824257698124038196),(1393,35738289086512),(1394,4949452701289053704875105606770758),(1395,1098981675319574661),(1396,14315051745353585434628),(1397,6936790978778857381956),(1398,869298093987987519),(1399,6510305342),(1400,495452590638030889),(1401,7584178224),(1402,4161200147),(1403,53332421550148),(1404,6510305312),(1405,53332421550112),(1406,5570543671),(1408,1026918033095172228),(1409,108313439215748),(1410,1826878),(1411,463924642386993193),(1412,283753167957860360),(1413,981897982156210240),(1414,30239925542919),(1415,6308716575),(1416,7584178256),(1417,62129185767492),(1418,15301746755),(1419,876604),(1420,62129185759317),(1421,753723),(1422,7584055341),(1423,401455),(1424,981901280825409620),(1425,6308634671),(1426,119988322814690197361541124),(1427,1040453574143418569),(1428,1098981675453816980),(1429,7181475876),(1430,463909248888660009),(1431,247725470584791078),(1432,876636),(1433,50581897322528),(1434,6778658893),(1435,59380540940324),(1436,463924644064911433),(1437,59380540940356),(1438,12396716470724299653136),(1439,55531578957860),(1440,876638),(1441,6308765755),(1442,9445746381771072995481),(1443,9003002018100078477460),(1444,72846340826363998915141768),(1445,7248158765),(1446,6778396717),(1447,4362559520),(1448,108312969494662),(1449,454914694219014180),(1451,53332488224799),(1452,328789163828887569),(1453,4362469408),(1454,1548380),(1455,7181475908),(1456,1040455223679312073),(1457,58337607564905675761115289),(1458,6174679117),(1459,2271899778577775274351287710793772),(1460,2271899778577775274351287710793789),(1461,15053047628335000698926),(1462,14905446628855839596585),(1463,981902380337037398),(1464,7859249836836194402440),(1465,2150168177918171692144604718940204),(1467,8560329699926614810760),(1468,73752887671172173986431108),(1469,1026937826452086931),(1470,15034196175),(1471,10773389486384832880644),(1472,794689),(1473,14942340134597927993410),(1474,14610298741271156064322),(1475,8855446076609772716231),(1477,134153036538019),(1478,7822068058931142991945),(1479,815207064065974345),(1480,1080983771162443888),(1481,7859209291242790887558),(1482,968391031363379333),(1483,8560226111637156855941),(1484,70126110207819738898301060),(1485,17613609726801645310645872814238875652),(1486,609136625549358428175966994566),(1487,8892375589155761168519),(1488,9002970490152766840979),(1489,463901001410486308),(1490,936859236700815495),(1491,16846135482),(1492,508966138433806377),(1493,508942496182009897),(1494,55531914502217),(1495,8892362091551219982469),(1496,463904850171019311),(1497,56631426162767),(1498,9445746397715199697049),(1499,7248289845),(1501,14966915271),(1502,62871669684270893737582734),(1503,9445746389468392456351),(1504,7248289851),(1505,905323041642455173),(1506,756692158841389096),(1507,2150158273491421285300415744196626),(1508,1810621),(1509,756691605327175720),(1510,62129185497141),(1511,794677),(1512,508960090515644448),(1513,815239503753126021),(1514,508966138030718993),(1515,63778253305456582278062212),(1516,50780529785106249844572200),(1517,53881908641811),(1518,87971199090823),(1519,9482513769128321556613),(1521,68916630846258663591714948),(1522,73752887527039391577047172),(1523,959370086871089300),(1524,74357719601440899886145702),(1525,73753367372096930460377261),(1526,9003074085041173471396),(1527,14160740439),(1528,7859128219301800099880),(1529,74357424264358147099312296),(1530,7584071759),(1531,62129320009796),(1532,10810269458237556883522),(1533,1098999269787607236),(1534,9003042553245503996105),(1536,77380144848956865694474416),(1537,454914145604149268),(1538,9445818456959444656288),(1539,5704925252),(1540,4362526770),(1541,1098999269653364869),(1542,696385),(1543,9002898420463094104198),(1544,4362526773),(1545,62129588150313),(1546,548914),(1547,68916630855267512113897604),(1548,1548385),(1549,53332488675359),(1550,9445818456959444811977),(1551,508967235931873297),(1552,1031441426146336915),(1553,1031427680908943508),(1554,4362584096),(1555,6510092343),(1556,144296839210555928168030771995941166981159),(1557,1013431976714305617),(1558,81917643251765),(1559,463904850171043881),(1560,117661570236615),(1561,15053034108739421585474),(1562,8302025739450421870751),(1563,1810497),(1564,70126147096801536703266948),(1565,8449568162991530213436),(1566,1031441426146295955),(1567,1031441426750709908),(1568,9999654962),(1569,9445746397715132317841),(1570,1098995421161300116),(1571,262474118076966323544475885574),(1572,1013427027905642644),(1573,1108007568553951367),(1574,131957301805245),(1575,4949482416688578056024804088381572),(1576,1108007568822427783),(1577,73753182900152593737752777),(1578,62129319977047),(1579,8449568160235771043890),(1580,3691298847),(1582,3691397151),(1583,114905475432540),(1584,7248535643),(1585,35737819324436),(1586,81917978796085),(1587,508967236401635369),(1588,3691421716),(1589,62129319632927),(1590,633898146713231507827038060704),(1591,77379812613877415105822880),(1592,1031445275242733716),(1593,8449599694788474871961),(1594,8892362086054467592393),(1595,1049465172316979241),(1596,8560329696078257004680),(1597,53330676531260),(1598,689123316526997559),(1599,1810485),(1600,8892375602350102446216),(1601,7584129089),(1602,959366238378950809),(1603,55531042127945),(1604,1013430876397371487),(1605,1031424932129833108),(1606,5704917069),(1607,74357498236005667501957255),(1608,135252682399907),(1609,454893802491289620),(1610,1031430430090764457),(1611,1040435979809603750),(1612,72241878047169870420320452),(1613,589329584920792348176835461254),(1614,56628540252201),(1615,262470492037476332793527459884),(1616,604186074354943536044875022504),(1617,88859848212345678522023942),(1618,6510256188),(1619,119860593524888),(1621,2150170650171030010138756093460486),(1622,792726454291046533),(1623,6174449709),(1624,9002826357370961207429),(1625,7248240693),(1626,7181320242),(1627,6510272574),(1628,14462751817976295047214),(1629,1031423832416788613),(1630,959366237170901128),(1631,7859258839086304477337),(1632,4362584095),(1633,4362567711),(1634,7382769751),(1635,589329584920792349826102902918),(1636,12818505759),(1637,4990047236500344315685013342699654),(1638,17248813169),(1639,3557179428),(1640,8560081978854747472005),(1641,73753035317191154398240964),(1642,53332488675408),(1643,7382720599),(1644,5839167565),(1645,8523251546599468048471),(1646,8275485589386824681509549414883394),(1647,761196308224704645),(1648,9002979499001624297605),(1649,2190762707686417882119095995187244),(1650,9445818456959444320401),(1651,9445818456959444263057),(1652,15052993569193399304233),(1653,454892702778163205),(1654,114903864623112),(1655,33539064520742),(1656,495452590638293065),(1657,54432000286740),(1658,10846928735012546469897),(1659,56630687973449),(1660,508962288800735305),(1661,604181237950603219490953248902),(1662,3691298835),(1663,5704925261),(1664,831924723608170158329017245737),(1665,1013416029299310728),(1666,436899746289025041),(1667,53331213156369),(1668,14610330274165867102252),(1669,262472003526792244406432153644),(1670,1008893737974136928),(1671,53332622811168),(1672,131956831281231),(1673,1008893184392749111),(1674,252559716987521837668862312452),(1675,262463237744553761983627837444),(1676,490917101146767368),(1677,1071983720276615337),(1678,596758434119235748101247860910),(1679,508967237542551600),(1680,109412279795844),(1681,262470492037476332790507159556),(1682,122105418783588137889505312),(1683,6510329921),(1684,73751411787505797157691526),(1685,60480052191270),(1686,56628540252207),(1687,454892702778335252),(1688,9445746396615688069273),(1689,8707908163811694452869),(1690,7584186447),(1691,47834259382345),(1692,13503521126143398363185),(1693,130305819279501),(1694,17614096571487847391846150224063021060),(1695,7822338331541218001049),(1696,990909029500002437),(1697,8117526773515532419205),(1698,8117526774614708363397),(1699,56628540153887),(1700,1153045213624926270),(1701,2150158270771006118243477641109550),(1702,3959873586),(1703,117658348167230),(1704,6308716599),(1705,12684501093),(1706,463901001410486280),(1707,62129789599789),(1708,62128715710511),(1709,17613609726801645568886776846857846788),(1710,9999671349),(1711,963883583378350217),(1712,5192853998051469872759626200776862),(1713,328789163828871185),(1714,454892702644117512),(1715,119989097659022580941733892),(1716,959374484917608601),(1717,959370086870941849),(1718,9076870068535266394247),(1719,1107989974220185766),(1720,436895898468458528),(1721,18777495598732707710884520403124232236),(1722,51683154124870),(1723,423388398456815642),(1724,9999933525),(1725,87971199082632),(1726,6308732987),(1727,2150183035919168982243682177048642),(1728,53332018855968),(1729,262474118076930293647676858374),(1730,14610330271413866733609),(1731,8301994206003068993669),(1732,8301994210403799998597),(1733,13355434071),(1734,564565040962565718358415966361),(1735,55531914371117),(1736,1108020211259728038),(1737,2150187974379703077300932383662086),(1738,29140078370836),(1739,8707908163813708046500),(1740,7584202829),(1741,52232104517700),(1742,391853304319385607),(1743,1013431975908999233),(1744,56629211357225),(1745,1819512527936544812),(1746,47833118335007),(1747,495452588557656105),(1748,35738154827793),(1749,490918750682685448),(1750,47834259333127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690536,get4 s2690536 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690536 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dd2109c5630a11 0x1dda162c00d002e 0x1b6600680170026 0x3392384c0610f45) (w 0x2a344d1470b82ca 0x320238bc6e70556 0x106a43ac07d0c3a 0x179a20dc0170026)) (q (w 0x234630c81990c9e 0x23d60ce8c6f0e75 0x1d62042c08508cd 0x2b12233c00d002e) (w 0x33c3d2497580fa 0x2abe30e8c00819f 0x177257fc31906f5 0x6744d94b558c72))) (q (q (w 0xda41144b758d82 0x26743ec436986d6 0x187434c436b8fa2 0x2f1c1094b8989aa) (w 0x84e2a884e707d2 0x1546190818b05b1 0xb12233c01308cd 0xd7c11442c58026)) (q (w 0x2f1e2be88e49773 0x2394072858f0f89 0x58c5e18bdd0eb2 0x1c240618bc7104a) (w 0x2f865088061102a 0x2bd45ffc2570381 0x33437e4c5b99fa 0x205c6d68cf718b6)))) (q (q (q (w 0x1c242c787c501da 0x206c52c871509ce 0x18440f88e500c2 0x1bf467b8c5a9953) (w 0x3b438988171b5a 0x16143e287430886 0xeec472881b0b1e 0x32a4284850708c2)) (q (w 0x20645f0881f1a6e 0x142603084e70e12 0x5f44ee850316a9 0x30c61182e30f6e) (w 0x10d438b87bf153e 0x14243da87a10f3a 0x28443d4858f178e 0x2f8635c82fc8e13))) (q (q (w 0x2e22384c7090f49 0x32a6155861d1932 0x1f5a384c70911c9 0x2b0c00c4ce59a1a) (w 0x3ac3ad875d0eda 0x2d8c13982a901ca 0x66c0ca8c230e2e 0x2b0e481890105c6)) (q (w 0x2404561856506d5 0xb8c611819b19ca 0x163c54f890309ce 0x2a7c171436b8afa) (w 0x33721b5c36b02ea 0xdaa2b1c5630dfa 0x8221b5ca110186 0x67464a861b1226))))) (q (q (q (q (w 0x1c241b585089587 0x308c643886e86d7 0x139c4808a9f10ce 0x163c43687cb02ae) (w 0x158a66ecd790afa 0x33722b1c0cd018e 0xdae384850906d6 0xb0c3518c871afd)) (q (w 0x148c3f8801b0dfa 0x36b407587ab01ca 0x336427380ed1062 0x1f1c2c287ab14b2) (w 0x142448088390b1e 0xdac2be87091262 0xe74150836086d7 0x35e41b545098f3e))) (q (q (w 0x1c261b18bb886d7 0x14121b5c36b11c9 0x1d041e083ff0426 0x1c3c38987290de6) (w 0x17c412c80450382 0x139c29186e105f2 0x84e1dd8d3c8383 0x174435180b10e31)) (q (w 0x140c4b8897d0da2 0x139c6038743004a 0x28441d1858b0b0a 0xdac66c84e70a46) (w 0xfc42b18a108163 0xe8c2c585850162 0x702058c4e70a46 0x1eac2c5858500c2)))) (q (q (q (w 0xdac058834915ea 0x70633186e08163 0x106a058c0b111c9 0xb621b5c5970b3a) (w 0x34e41bc43c1846a 0x2c7c1bc43ff8dc2 0x15944c480b08ac7 0x1c66331867e8163)) (q (w 0x1082067c2d3019d 0xe9c579474188ba 0x1c5c58b88db0626 0xd24463887302ba) (w 0x1b843ee857d067a 0x18ac4078a370dbe 0x18603080b11056 0x163c3ee80ed0f75))) (q (q (w 0x217431586df0e2f 0x186058884500c2 0x1a8c15d871710b9 0x2c427380610c5a) (w 0x186058862b0dbe 0x1802058cccb0c09 0xf3c219462d9456 0x3c40714717899a)) (q (w 0x1802071c0b7000e 0x117c210479f8cda 0x2bce072877494b3 0x2ee62f487ff0bc9) (w 0x1c62603c14b0f21 0xe43ff4719963e 0xba43ffc5e90bca 0x2432643c6b10d6a)))))) (q (q (q (q (q (w 0x3943f8490d8c7e 0x268c120839c9997 0x9643704cd982ba 0x33961ef873899bb) (w 0x25d40b184d508a1 0xd342b1487590ea 0x10ec24884168ac7 0x19643014d0d886e)) (q (w 0x1a9435885e89a7b 0x2bce0758af29af3 0x248a6bfc25d03b5 0x153c4914daf8cc2) (w 0xc4c5764db18ac2 0xaa4307820895db 0x25764ae864a9b67 0x357a4c4c5571311))) (q (q (w 0x13442e24d5f8936 0x39c078875c9b6b 0x5d40bb82029b6f 0x36ee0de8d169b73) (w 0xdfa69ec3e71a79 0x6420a8c1510522 0x3ac3b04dbd9306 0x6146ad4dbf81ca)) (q (w 0x37065e18dbe9ab7 0x2fca109c3a10425 0x1f126e1c2fd133e 0x19ac34c4dc582ba) (w 0xf540d385e89b8f 0x372e02886049b93 0x24e26e6c6a90bfd 0x181249cc7f900fa)))) (q (q (q (w 0x15c219462d8c5a 0x34009875c9b9f 0x13146e34dd1802e 0x34f60d78d3c9b8f) (w 0x1a7c15f82bd12d5 0x1b7c1a18a2c92d7 0x182c5f64dd38dc6 0x29413082b297db)) (q (w 0x12ac2d84261815a 0x37563a18da28567 0x7ba057c0af0385 0x5fc16c41ef8cba) (w 0x376602d81ea9baf 0x34ea581c0351605 0xb1c56b447b88f6 0x1fb636287ec95af))) (q (q (w 0x2bca65dc2c71975 0x58452e4af381da 0x34ee3608dc894bb 0x2a224b4c3a512d1) (w 0x5d466c4a898706 0x37263618cfa99b3 0xe221d0c3a112e1 0x55428443898746)) (q (w 0x25c63528c868a13 0xac2486c6291219 0x18ac0f742b18c52 0x6ee0dd897683df) (w 0x30a24bbc00318b5 0x2d044d54c298746 0x2ab609e8aac9357 0x316e257805d1a45))))) (q (q (q (q (w 0x10e2643c3df0bcd 0x130c0064ddb80d2 0x316c2124ddd899a 0xf942194c5b8842) (w 0x8741bf43e58222 0x373e1f38dce843b 0xf7a04bc09703a9 0x30d26efc42b08d2)) (q (w 0x10341d54c358986 0x378e00b87ce9bc3 0x16f2665c0eb1995 0x5343bc4de58996) (w 0x37a601b85109bcf 0x8a26f5c3dd13aa 0x6144234ded83a2 0x17343068954908f))) (q (q (w 0x37c607085129bdf 0x10ea12fc25f0451 0x67c4ea4df3899a 0x362c3014df58b9a) (w 0x362e2be86df0cb2 0xc5e18b83270e39 0x16146fbc4ed0a71 0xc6c196871c9bf3)) (q (w 0x33ac1de892a9bf7 0x33e43a343bd831a 0x24ae2908acd09da 0xb6a6fec46907c1) (w 0x1ae464b4dff857a 0xf9c32c833d0c12 0x1b1c29286df0dc6 0x34f669e86de9c03)))) (q (q (q (w 0x380e17b80450a49 0x115c00980170751 0x147a702c3dd07ae 0xf221d1c3a3074a) (w 0x5fc0b543a58e66 0xbbc3c382bb030e 0x38260d78c969c0f 0x1614705c4ed0a41)) (q (w 0x1a043218d089c1b 0x1d1c6c284af0d06 0x342627785208c87 0x36161ab81b112f1) (w 0x383e06a80db0f59 0x2bd467482570e3d 0x324c6ad84ef19fa 0x245444c82330576))) (q (q (w 0x356a674c2bb161a 0x33f615d8b0d1a9a 0x27e641b89f905bd 0x1bea5b5c71f16d5) (w 0x35366fd80c50196 0x36326fdc2bb06dd 0x33aa6c6c6b30d6a 0xafc1e24ceb8196)) (q (w 0x3543b643c585be 0x384e0db8a389c23 0x4ea4a4c07d1291 0x1aec17e411d823a) (w 0x385e28a8e158d66 0xdc270cc69d0a3d 0x1e4a10dc2170436 0xec44c547938976))))))) (q (q (q (q (q (q (w 0x386e02f84269317 0x21e270ec4d10d2d 0x130c2dd4e1f82c6 0x388e05b80e09c43) (w 0x1dfa712c4cd0b75 0x115c1d64e27814e 0x13242ce85c29c53 0x38b61a8871c9c57)) (q (w 0x27a242fc85f0df5 0xc5c6924e2f8a8e 0x12b42ae85b29a4b 0x38c613a837e8abb) (w 0xea2692cd25068a 0x350428880eb01ca 0x38d66a08c169c67 0x38c26e3c6111b8d))) (q (q (w 0x91c5de4e31869a 0x35a40504e378152 0x35a60e98c968143 0x34aa5c5cb8b0fcd) (w 0x20da695c65b036e 0xf160c3836f078a 0xd9a0c4c18903c9 0xe0271cc65d07ea)) (q (w 0x1a52193c3270502 0x96c3344e3b8cb2 0x188a71ec6e30dbe 0x5f42f585e70b9a) (w 0x1a0c0f683b10c6e 0x1064147805f150a 0x3906036875c9c7f 0x390e0bb89490ff1)))) (q (q (q (w 0x335a722c0cb0779 0x36c7084e478cb6 0x24ae1f4892a9c23 0xf4403e861b0875) (w 0x18a431588a49c93 0x108401083c8914b 0xcfc10a4e4b884e 0x131e2638c789c9b)) (q (w 0x31e634e851d0be5 0x30841e88de1086d 0x37bc0ba8df500fa 0x393e00683ac9bc3) (w 0x16f26e2cdc51031 0x36c61c4e5182c2 0x376e5548dda9ca7 0x395621d804d0861))) (q (q (w 0x33da72bc58f14bd 0x37c3c44e5995fa 0x1314267800c9cb7 0x283436e85249cbb) (w 0xc461af83109cbf 0x17fc30080550825 0x24ae49585249cc3 0x16f2731c34d06f1)) (q (w 0x1b1c6b74e65827a 0x17aa733c1cd1adf 0xdba734c1a707ba 0x1c82735cd2f1a9a) (w 0x39be14a8e6d8df2 0x2292738c349102d 0x2a42739c8db096a 0x13cc2964e7581be))))) (q (q (q (q (w 0x39e607a885c9cef 0x2aca73dc3311495 0x1aac2964ab38cd6 0x22f473c87ba9cfb) (w 0x2e6e0d88b9a9cf3 0x1d1a73fc637176d 0x3a063d586f50aa6 0x16f208ac1150609)) (q (w 0x143a741c5970ad2 0x3792729c5111ca6 0x120c70c4de58b3a 0x1540ea4bb39766) (w 0x290a70cc6010bfe 0x2a344a089a3066a 0x9961328a54951b 0x4dc05e830b0231))) (q (q (w 0x3a1626b816694ab 0x89a743cc4b0829 0x5ec35e42278296 0x1a946c84e8982f2) (w 0x3a2e0b187b29b23 0x3882746c4030a59 0x16647464e218b32 0xf9c32c8a729d1b)) (q (w 0x3a3e58f81ea94e7 0x173430481771bd9 0x1efc5558e3e9bdb 0x3a463d187af0ef2) (w 0x2a2a749c35b0381 0x2e4436c83a914c2 0x1b660098017001a 0x1b1429686b70c11)))) (q (q (q (w 0x310e2cc8c429d2b 0x342a73ec6a51cf9 0x6274bc3290632 0x1e4039877b01ca) (w 0x1e2c0728e409d33 0x4445ee8e990fa2 0x375e1978dd69c83 0x3a660d38a7d13a9)) (q (w 0x96c48685330a41 0x1b7c3718d510cc2 0x3a7616082f49d37 0x327c3a181c10e3a) (w 0x119474d858b0a62 0x1b0467d4e9b8c82 0x3a7e2b3892299f7 0x3a8635a86bb0a59))) (q (q (w 0x3a8e1d583ad0a59 0x151c0f18ced0b79 0xc12676c6d506f2 0x3a963718d0b0246) (w 0x38fa753c06110d5 0xb345214ea98972 0x3ab65f9839b1d57 0x179a0cbc1970401)) (q (w 0xc9416f817d1cfe 0x11142348d1c9cff 0x1adc2a482de9a3b 0x18dc6388bfd0186) (w 0x1afc36a86d30a8e 0x5ec302454987a2 0x1b142048eaf82ee 0xaac6dc4eb19002)))))) (q (q (q (q (q (w 0x2cdc11881e49b73 0x5dc53f4eb38306 0x3d43ba4a7f82f6 0x3d41a487749d6b) (w 0x4400580151d6f 0x3aee32c86e09d73 0x5dc0bd86c50c02 0x2c275cc80b1d72)) (q (w 0x2c60bd81770022 0x180c227849d0239 0x15dc40181571936 0x1b843718cb70cb2) (w 0x44112817b02ee 0x1843fe411d802a 0x369408e87ce893b 0x1b1c3ba836d0692))) (q (q (w 0x87c75c88010162 0x2c4058761044a 0x6208ec0150022 0x1bac75485c30996) (w 0x183c30587591026 0xdb6008800b002a 0xdb41f08c370a1d 0x1d743b086a50d66)) (q (w 0x111400a80110016 0x18242488d9e86db 0x1f0c401815706da 0x1b8c50085770afa) (w 0x1843af817b02ee 0x4400580150ec2 0x13b4298851e86db 0x1d0623087409d73)))) (q (q (q (w 0x1d6c4098b4d1ae5 0x2db43f1860f0c26 0x1d0c008800b002a 0x2bca5a6c80f0fe6) (w 0xdb45b6c7c30692 0x1d8408e880b1402 0xdb6008800b002a 0x11945a682c11d49)) (q (w 0x16141bd8b1f0462 0xd2444686d30b16 0x1b1c3ba86d51222 0xcac1b684130c12) (w 0x1fcc0bd81771002 0x2c4058761101e 0x47608e80150022 0x1dd41b6c8e1128d))) (q (q (w 0x2d3628d832b01ea 0x1d8400880150016 0x35ce00880150016 0x251a2c9c7570b25) (w 0x35cc08e47578016 0x5475b86e0823b 0x47432c80110016 0x4400580150ec2)) (q (w 0x3a9657987c29ae7 0x20043708a0116d9 0x1d8408e86591ae6 0x476008800b002a) (w 0xd3c3ba80ed0f85 0x4400580150692 0x543b086e116db 0x35ce32c80110016))))) (q (q (q (q (w 0x256253fc40914fd 0x1b4c5258d390c8a 0x16146f7875b06f2 0x1b8c3af832b0b16) (w 0x203c3f9817500c2 0x444058b6d0dc2 0x29fc400800b002a 0x151c36b4b6d9016)) (q (w 0x35cc5b64eb78a22 0x2c00a8761023a 0x18743b6411d8022 0x1d6c0c38a4b0fc6) (w 0x3743f882df0a92 0x4400580150186 0x2db660b87e68a93 0x1d646d0897b0eea))) (q (q (w 0xec4525876d0c3a 0x151c61d85110eb6 0x1d7c19586d50a92 0x54008817500c2) (w 0xf145b645498016 0x1d646d081b90eea 0x1b4c36a84650eb6 0x5400884ff0656)) (q (w 0x5d44aa89390016 0x12742a4841902f6 0x54008811d0ec2 0x5d46cb45498016) (w 0x33b414a493982f6 0x200c1bc813d0296 0x15f436e8aff0e46 0x2dcc51687430aee)))) (q (q (q (w 0x2a7432386670cca 0x24e43ad8cf103ea 0x1b4c75c84650c6e 0xfbc40787f30daa) (w 0x44030875f0656 0xde20fac00b002a 0x18643ac81e30c6a 0x10840fa86790eda)) (q (w 0x18dc2f583b1084a 0x5ec0ba832b0da6 0x1843af88070d7e 0x1d743b0811d07de) (w 0x4400587a10a92 0xfbc5064635802a 0x3ae42d384c08e47 0x1d6436a851f00be))) (q (q (w 0x1db42fb86190d3a 0x2ecc39186790c6a 0xec4210842508be 0x1afc36986370bd6) (w 0x1fcc0bd8175100e 0x1d7c19583ef101e 0x15243ae81f500c2 0x2c00a8761023a)) (q (w 0x2bfa31ac7a10022 0x200c5168da31cca 0x3ae42d386470e86 0x1fcc36a86d30a8e) (w 0x2eb4678832b101e 0xfbc5d984a50b92 0x191c5b94aff8aee 0x1b543698aff1d72)))))))) (q (q (q (q (q (q (q (w 0xfbc40787f31766 0x9642e48bad0656 0x321257fccf1153a 0x1b4a5b6c17502f2) (w 0x1fc4210896f0baa 0x1d7c1f78aff16da 0x1d7431a80610656 0x1d843d0811d0a92)) (q (w 0x2ece008800b002a 0x1c3c29184ef0de5 0x840208bb319ea 0x77457f84270842) (w 0x33c454e862104b2 0xfbc0fa86350b9e 0x1d843f985490eba 0x17bc008800b002a))) (q (q (w 0x3ada0fac7a1023a 0x1caa2a4c3b10baa 0x2cc278800507f2 0x203c3f985d30a66) (w 0x1b4c32286d50b92 0xcac15d896f031a 0x5400587731d6a 0x226475a40058022)) (q (w 0x14008800b002a 0x5400587730656 0x2c3b0811d0022 0x144a002c011002a) (w 0x47644c80c312a2 0x2c3af84f30656 0x3d43ba8011002a 0x1afc00880150016)))) (q (q (q (w 0x1dcc3af8005100e 0x4400580150ec2 0x1464287e6800b 0x540ba81790ebe) (w 0x1d82002c0110016 0x440058005181a 0x163d081f5002a 0x248a0fac6650b25)) (q (w 0x3240fd43f9890e 0x6f41f985f883f7 0x13c61dc875a890f 0x5ec0ba861712a9) (w 0x18863ab87a08a67 0x24043ae83ef1cbd 0xbdc62081b70fc6 0x44005801505ea))) (q (q (w 0x1f0c0aa86210576 0x19f2310c0050f42 0x22543104635921a 0x105624884148c43) (w 0x1f3a379c56b1479 0x2bcc19e872b94da 0x1dd407a88011922 0x2c00a87a10022)) (q (w 0x118c19883c48eaf 0x61c4bd85d90372 0x4400a800b0eb2 0x163c75241b98b92) (w 0x6e47218813142a 0x3d440080610832 0x4400a800b0eea 0x17aa0dcc0050f42))))) (q (q (q (q (w 0x14cc1e88bfd02da 0x1a9435981b9100e 0x5ec0ba82190eae 0x3d440080610ebe) (w 0x5400587a10eea 0x196c506416d8022 0xcf41b2872a8373 0xf16008800b002a)) (q (w 0x2bcc52f858f0f9d 0x3d4400816d0eba 0x2c00a86210eea 0x16fa0b6c7a10022) (w 0x58c37383971792 0x23b440185770eda 0x3bc1b888e905da 0x251c1ac821f044a))) (q (q (w 0x1843b980f50eea 0x5e40ba8c850ffa 0x4400587a1000a 0x2e2a310c7e7002a) (w 0x5b4310472b96ba 0x188663e82f482db 0x1d5e0bd817513ed 0x1e223e1c3730009)) (q (w 0x2c00a897b81ea 0x31543bb49f78022 0x2c0bc8015192e 0x27dc40081770022) (w 0x1f3c2c18a5093ef 0x1f0c3f789f706ca 0x1dd400580150022 0x1f0e008800b002a)))) (q (q (q (w 0x16aa4fbc16d0eed 0x17aa51ec4b50abe 0xa4a4afc3e712be 0x18e44ef42939cda) (w 0x2c00a875b13bf 0xd5c31a4a9d8022 0x1ddc32d86e106a2 0x1fcc008800b002a)) (q (w 0x19544af86088c6b 0x1b3422784490ce6 0x13cc31a86c51d12 0x15e42be85810ee6) (w 0x86433b8a9d0d7e 0x5d4008800b002a 0x89410f817b02ee 0x18d651e87c3096a))) (q (q (w 0x348a4afc3510dc1 0x300c2758cf9003a 0x2bdc40787f3133a 0x27040218a3d1b36) (w 0x543ad83b90852 0x18d43fe80110016 0x5b42004a9d896a 0x2a742aa87470e7e)) (q (w 0x27046cd84290086 0x1d6c1dc806115ee 0x1fcc008800b002a 0x1ff451e84b5101e) (w 0x155c3fe45558c6a 0xd5c4864a9d8c6a 0x15e42c086d106a2 0x54362877711da)))))) (q (q (q (q (q (w 0x2bde3f980110016 0x13ac02d82130841 0x18244da875907ce 0x196448686010c1e) (w 0x1b840e0880b0e92 0x18fc3a38c9f11da 0x2c00a86d10c82 0x1fcc0bd81770022)) (q (w 0x1b4257fc5cf101e 0x160451e4bb38c7e 0x2ff42bc8afe97fb 0x54030877315ee) (w 0x1f0c25a80110016 0x155431a87fd147a 0x18d424e47c3953a 0x18dc73e85ea953b))) (q (q (w 0x5ec0ba85570da2 0x2a743b985550aee 0x109c1f384290762 0x2c3e186350ffa) (w 0x28f425a8011002a 0x17d41fe85f28aab 0x37bc24e8eb087fb 0x1b5a24ec1750c1a)) (q (w 0x152c36846358abe 0x5b424e880a8daf 0x277c2aa87f9100e 0x15560ae8a44893b) (w 0x54008800b13ed 0x27de23585be8f87 0x1ff42b282d30e55 0x87c3398a7e8e57)))) (q (q (q (w 0x87e35586a51d1a 0x1cac36089dd0eb5 0x5400587fd0aca 0x1f943c4472b8022) (w 0x2c18986d50a8e 0x1cae3958011002a 0x165451ec5690b7d 0x113c2ca87cc94ff)) (q (w 0x2c5b687888f9b 0x1843af8011002a 0x2a7600880150016 0x159428584f10eb9) (w 0x1ff4061821f0d82 0x2db4171880b1716 0x200c0ba87a102da 0x1cac33b82d3093a))) (q (q (w 0x540058a9d0ee6 0x1bac2df421f8022 0xd244cb888c893b 0x5dc0bc8c9689e3) (w 0x540058775078a 0x6e2395c0050022 0x1cac3bb899787de 0x17ac1e8875d1d36)) (q (w 0x1b4c40386370d7e 0x5ec0ba8a4b0daa 0x1843af880f0fe6 0xcc400880150016) (w 0x54005821f0fe2 0x15a422b417b8022 0xb5c5aa472b8ad6 0x3d444a87748fe7))))) (q (q (q (q (w 0x1f3a403c0ef0f9e 0x2a762bb880f85da 0x203e2bb859b101d 0x2c00888070ee5) (w 0x87c3f887a1002a 0x4400a800b02f6 0x87e73d875a82f7 0x1dda57bc1410f9d)) (q (w 0x2bfe29686c511da 0x2eca5c5c32506f5 0xfac4914bfd8ac2 0x251c1ac87749807) (w 0x30ee3c4851b01ea 0x19ca620c6bf0a29 0x31f630285ff04d2 0x24be1cb892f0739))) (q (q (w 0x143a648c5771d45 0x15dc57f4ced8d86 0x5ec1d683ab0dc6 0x30c5294aff9876) (w 0x30ee030875e94a7 0xdf42ee82d70da5 0x1c644914cf18772 0x159c2a9831f0666)) (q (w 0x1afc10f4cf59496 0xeb453887f10a1e 0x2dbc030875f0f12 0x114c223844d15fe) (w 0x1fc463f817b0752 0x1d7c1d683a914e2 0x113457f8b6f00c2 0x1e240bd8453088e)))) (q (q (q (w 0x33e62cc8c4a843f 0x2a42691c5951895 0x334c39c4d73858e 0x365e5188bf499a7) (w 0x35666d18d590e39 0x243472fc3330da5 0x136c1c84e658e3e 0x36ac36943918dce)) (q (w 0x33d2141c3330506 0x33d631c86d11a6a 0x36ae06980d90ee5 0x39b607380f10ee5) (w 0x2e3a5f3c0dd17cd 0x18c3b94e898aca 0x1c43b94ea580da 0x5141c04eb780ce))) (q (q (w 0x189c2824ebd8516 0xccc2a98e9e8c4f 0x103c5594e9f863e 0x17862f085149567) (w 0x37a25dfc15d177d 0xf4461c4de98076 0xa345714ebf987e 0x372e6e58b9c9d83)) (q (w 0x2876362840f1439 0x36d25d0c6c31741 0x1c546194db58ad6 0x8c41c047159946) (w 0x17344474ca3846e 0x2e8627b8ba09d87 0x2c0a762c31d1735 0xdc66f42438486))))))) (q (q (q (q (q (q (w 0x341e0a68d069607 0xf22763c1e105ed 0xcac6d4445b88b6 0x167e2cf8e049d93) (w 0x144a765c4091515 0x3b3636184f701ae 0x32362ab8c8d0b65 0x32767cb830e39)) (q (w 0x106a530ca610806 0x124e29d849308d6 0x23b2624c3d71891 0x15a420d4ed18692) (w 0x134c265841a9da7 0x9be137809e89a7 0x36c21b8c30706e1 0x3a43f84ed58cc2))) (q (q (w 0x1c0704ed781e6 0x3b6e02d84009db3 0x2e1611687071709 0x3b7626484d10835) (w 0x3b7e2df85c50b2a 0x1e9270dce1b0f01 0x18e45d44ee182c6 0x134c14787809753)) (q (w 0x16fc25285690d02 0x2b4450a85770b86 0x210c030883b1092 0x20e45658e1a9dc7) (w 0x386e25284d509b6 0x1a4432c8a410dbd 0x18dc49d86d09dcb 0x3b847718e1b1dca)))) (q (q (q (w 0x25cc1cc493b902a 0x18dc32c86e1067a 0x24ec155869b0d32 0x36c02887f08d33) (w 0x1e946818d7b040e 0x109c03080571076 0x129426a88391596 0x1a6649d82ab0d32)) (q (w 0x4ec02784970139 0x1b7c2bb858f0f8e 0xa6415489130616 0x2763f3839b072e) (w 0x1b7a09dc9510b81 0x274189813b0aee 0x2b44370833d072e 0x276770893b0d32))) (q (q (w 0x18e441c8e491081 0x19fc3c084a50972 0xc2e13982a90d02 0x190464f80ed1061) (w 0xc2c1c983130da6 0xcf44248845106a 0x162c3e387a502ba 0x335c3708a150b1e)) (q (w 0x2b4442488431b32 0x27437380611076 0x1a8c1818c288617 0x178c2e385f30bea) (w 0x28ea181c6370c82 0x10641e88303097a 0x2b2c0dc43038d7e 0x2ea442083030373))))) (q (q (q (q (w 0x162c63c87290ea2 0x1b846cc8cd7142a 0x18441d830b102a 0x274373884915a2) (w 0x16944218845106a 0xd6c1a98e64813b 0x1e92181c4430b26 0x36d4769430b81de)) (q (w 0x19d224bcedf148e 0x16ba25ec691053e 0xb045cd45af8976 0x1fc675583948d33) (w 0x19f225ec4bd0d35 0xa14341493b896a 0x12ae25585aa850b 0x11024b9c6c51565))) (q (q (w 0x350476b4ab38c9a 0x151c01b85169597 0x18dc32786d10352 0x173435f84410bd2) (w 0xbb43e34ba98c16 0x31e668387809853 0x332a137c4a104dd 0x3bc3e344a18012)) (q (w 0x392625285b29c37 0xe6c18388d10675 0x2054155839d1a7e 0x2d8420d48d19066) (w 0x23a43e34d3f8986 0x335441f4ed39062 0x129420d84c31dc7 0x2c9c41e846b0a8e)))) (q (q (q (w 0x15a47714ee58926 0x1294593883d1dca 0x14b2771c4930a8e 0x1b1424984090a7a) (w 0x18441e8d3f0ada 0x34fe2358ee31076 0x36ca771cb7d09b9 0xbda6d9c06d1606)) (q (w 0x3b9635084eb1736 0x1bec5cd83550e39 0x16c7728a13018e 0x109c4208db3102a) (w 0x20cc58d8b1d1382 0xf9c3e3801b15be 0x14b40778ed71062 0x18441e86c501ea))) (q (q (w 0x13842b4853d1076 0x129442288350836 0x212423584930a8e 0x16e43d28d3f1072) (w 0x173422a8ea886ab 0x1a0c0d785d51082 0x17c0f581ed14f6 0x11564248815051e)) (q (w 0x20ec2508df50899 0x20f451b80610f8e 0x180c2ff81cf0d8a 0x173468d860f1062) (w 0x12543f389dd1082 0x132c3c084550922 0x12941aa84950922 0x34fc41c88490a8e)))))) (q (q (q (q (q (w 0x7dc41c43558f4a 0x212469f8355107e 0x20f43628e7683ef 0x2e1c227856d03ee) (w 0x11ac249835509ba 0x23443d241f79a7e 0x109c210805f1352 0x1b14296832b07ce)) (q (w 0x20ec030883d0daa 0x20e43c085690a7a 0x16e426a84db1dba 0x124c2a384a50b6e) (w 0x3b4a0fbc1f708d6 0x20fc3d280f501de 0x20f222ac1f706ab 0x151c252845519aa))) (q (q (w 0x1b820fbc1f7107e 0x20c43e3835915a2 0xd64370445581de 0x115607a84548927) (w 0x20fc0a3c1470b65 0x129426c84d50f02 0x7dc07787c708aa 0x386a22ac7a50a8e)) (q (w 0x151c25285b30286 0x234442044a18f4a 0x28b41d983bf150a 0x1b541ac86e10666) (w 0x20c407787c715be 0x11ac252883501ea 0x136c3c084551072 0x125c41d8edd0a5e)))) (q (q (q (w 0x20fc2db85b91636 0x151c0fb88430942 0xe6441944978f4a 0x23b4189832b067a) (w 0x7bc34082730daa 0x14bc5d98b1b163a 0x21242a384a5106a 0x16dc0fb8843092e)) (q (w 0x22cc41941ef8b72 0xc4c60f8681067a 0x1e0436a8ad111da 0x16dc2dc81ef09a6) (w 0x125c4248547094a 0x7dc42184551072 0x115424b846b1dc6 0xe662b48edc83df))) (q (q (w 0x18fc340827f1a15 0x2b4458d8781142a 0x15a41cc84d31092 0x1b4411b8cd5107e) (w 0x20f4030883b0daa 0x20d40fb884303de 0x7be2a384a5108a 0x386a0fbc7351c95)) (q (w 0xd3c372427f8b06 0x1fb456843998b06 0xf9c2f944558cb2 0x125e272869d0a5a) (w 0x173430682690c09 0x19c433986c50812 0x12865a8843684d3 0x2a6a269c07317ad))))) (q (q (q (q (w 0xecc4e544dd835e 0x14b6305897289c3 0x129c36f84890841 0x1004212453d8b02) (w 0x10a402184008adb 0x129c2d544018842 0x91c04545b98b02 0x19ce51b883c8ce3)) (q (w 0x1b962e181ef0b7d 0xe12459c2130a09 0x10ca1c2c2af0dce 0xf4c0f7856914c2) (w 0x234676b87e71a82 0x20fc468856b1595 0x23461ac86e30b06 0x234646880731dad))) (q (q (w 0x20ca4b9c0db1569 0x33d442486e715be 0x1b943e38c411082 0x43c077810d005e) (w 0x20d407a88311dae 0x112a087c4f3108a 0x26a676b844b821a 0x16642ca841b0ad6)) (q (w 0x12dc0a3410f821e 0x1f1c2a387811072 0x3bc4d4806d00e6 0x43c41f41479dae) (w 0x2b7c418410f828e 0x57c63c8930828f 0x51c06d81111066 0x3b5c07a80ef0f8e)))) (q (q (q (w 0x234441c410f821e 0x3d43e38831021e 0xcac661410f81de 0x12de07787c7028f) (w 0x106a3c0c10f0f49 0xca41ae48d18ad6 0x1b7c12d8d7d1246 0x1cbe3a1872f0dc6)) (q (w 0x3b624d4c6e71b69 0x166420d49c1801e 0x1a9c2a249cb8b2a 0x1afc1ee8b46956b) (w 0x23462b488d09597 0xf7a398c3490e61 0xdf201ac03508ea 0xdf61dc86390dfe))) (q (q (w 0x11d651d86f10da5 0x2dc01580490ebd 0x3a420484a08de3 0x3c4073875e8943) (w 0xc1c11d825e8dff 0x13b42778c5a84bf 0xce019847c9477 0x38f46be825b056d)) (q (w 0xade2c28cd70dc6 0x2d1e363840d191d 0x68c2f282491365 0x2e1e30686c10b9a) (w 0x2ee227ec4fd0d95 0x1b042e681a3170e 0xc3405b8b288d97 0x173436380c10d7a))))))))) (q (q (q (q (q (q (q (q (w 0x21a25c3c6c1058e 0x35c3654bb38656 0x68c2f2824905d6 0xb1c2e681d10452) (w 0x2e1c00a80090d82 0x179412482ea8d97 0x8a25dcc6c10346 0x180405b8bb91526)) (q (w 0x1b1c00a8b870d96 0x2a42365c2c70b9a 0x1b040d38d3b0ffe 0x2f5e03087b0970f) (w 0xea260fc0611155 0x17a401c87ff168e 0xb1c2e681a31772 0x223a5dcc6cb0d82))) (q (q (w 0x1734447c1d300a6 0x1d7c030877298b7 0x17345c386cb18b6 0x14cc0584b87858e) (w 0x2faa058c17b1026 0x19ac6184beb8d82 0x17a44ea83a898b7 0x2d4465f878898f3)) (q (w 0x74c63c81a7075a 0xb1c3658c5b0c0a 0x2e1c05885cd0d82 0x69c63c4c5b8d8e) (w 0x18042ff81d30756 0x2c436586c10b9a 0x1db268dc6c7170e 0x31e40d38d3f843e)))) (q (q (q (w 0x17344478db38d82 0x1b1c5c380b10d96 0x178c3428430911f 0x2d1c69d83d10756) (w 0x2c468d888f18b6 0x1b042e686c7170e 0x2a043c440b18d96 0x1b2c63c81a716a2)) (q (w 0x223e36085cd0162 0x8945d387e50f41 0x2c427986bd111e 0x1b0436385cd058e) (w 0x1b1c2088c8e844b 0x343358654911f 0xea45a883db0bca 0x1b7a5c3c6c10b9a))) (q (q (w 0x17a40d38ba79922 0x2ee411489a7170e 0x17fc75781d10cb2 0x1b0416386c70c0a) (w 0x2c444782250d96 0x1e7c32a4b878b9a 0x344d3822903a2 0x69c2f485e507b6)) (q (w 0xb1c3638bb90756 0x223c11286cb0d82 0x2c45c3840f0b9a 0x5d43ab8c4e8d97) (w 0x2e1c20486cb0016 0x1734058888f044a 0x5ec40940b18d82 0x896224830e82f7))))) (q (q (q (q (w 0x5ec365c0fb0755 0x1d5e058860b0822 0x2c43058cbb0f7d 0x3ec57f47578eae) (w 0x2e1e19587a89027 0x2ee605885fb1add 0x98601582611d21 0x5a41308a1b05d5)) (q (w 0x13ec1d685270b76 0x8941b486bd0dd6 0x172c329847708da 0xb1c2e686c70bbe) (w 0x5ec307860d0d82 0x2ee420880b10c16 0x69c1ed85ea82d3 0xc3c35e42258d82))) (q (q (w 0x5a41128aff09f6 0x1b0416385cd0d8e 0x2ee43ab84490822 0x194c043824c82d3) (w 0x3ec690873b0346 0x1b041b187091512 0x182c0bd8bb902d2 0x31342f540878162)) (q (w 0x69c5488ae70072 0xb1c2e680fb1a42 0x2c4305817b0d82 0x32ec4094039810e) (w 0xe620887570072 0x325c0298365020d 0x32ec37f4087858e 0x39c69041078f62)))) (q (q (q (w 0x1843d941699976 0x182c0bd8169049b 0xe608380390162 0x1efa083c0611181) (w 0x2c4305817b02d2 0x325c1b1873a84c3 0x21e1638087124a 0xcf41bc828d0f45)) (q (w 0x5a430783131772 0x984058860b02f6 0x13942f082ea84c3 0xb1c02985231726) (w 0xe413086c107ce 0x2c4306860b02f6 0x182c0bd81690f66 0x1b0404387a90162))) (q (q (w 0x182c0bd85fb02d2 0x32043c0390162 0x2b2c734853f08ee 0x2e4c35e86cb0d82) (w 0x21c208840f09e6 0xb1c2e686c70072 0x2c4305817b0d82 0x21e57f876c8073)) (q (w 0x39a417584771899 0x37c3608acb034e 0x21e07d808682d3 0xb1c2e6810302d2) (w 0x37b20b4c0b10c16 0xcd439d82619526 0xb1c3638b291386 0x2c4305817b0d82)))))) (q (q (q (q (q (w 0x984114430f8072 0xb1c49289c3061a 0xe4058860b02f6 0x1b1c36082cf01ae) (w 0x1cec4de430d8b9a 0x1e721b4c6c10e12 0x1ecc36f80fd0b1e 0x74c304865902d2)) (q (w 0x3c436385cd0072 0x34fc06f8d7282d3 0xc34058860b02d2 0x35a4549836882d3) (w 0x2c4305817b058e 0x173436381d30c12 0xcdc130430d8072 0x34fc57383350e76))) (q (q (w 0x1b1c187830d016e 0x182c0bd86c1058e 0x1eca01cc0390162 0x986073806101f6) (w 0x182c65d80f11a7d 0x40c126430d8162 0x182c1638a911a7e 0x2c6130830d0162)) (q (w 0x9860b4830d0f61 0x5a413080e70f61 0x30343d840b18162 0xc36069830c84c3) (w 0x2c4186816904c1 0xc3607a87a88163 0x21a4030830f90d6 0xe6058803902d2)))) (q (q (q (w 0x20f2058ce050bc5 0x20f20b4c8a913ce 0x2c21edc83b00c2 0x270428a40b18d7e) (w 0x884366452789ea 0x13a46bb453f9456 0x122c298895a8b97 0x1b8c37082550cf6)) (q (w 0x2edc2328b1706f2 0x11322efc3250daa 0x119a2f0c0d501b6 0x396a2fdc5690ad6) (w 0xa2c76446bd81ae 0x1b360ab8e828d97 0xea469f8611086d 0x133c21d47578756))) (q (q (w 0x117c491476d8796 0xe041bd86db04a6 0x274a129cb3312fa 0x1f4a36dc0430082) (w 0x5946214813946e 0xbd40f18d9292fb 0x10a43a0804305f2 0x256222ec45d08c2)) (q (w 0x1b5436983ff08ca 0x1b8c24586d50a62 0xb2c10f43ff8dc2 0xb8c36081a705ce) (w 0x26f63508dac92b3 0x270e17a8bff05ed 0x12bc368845d0d05 0x13c418c8e97121a))))) (q (q (q (q (w 0x16141a486631326 0xffa22ec9110916 0x211422e89d38656 0x20f44188349106a) (w 0x1b441db8a5888bb 0x28b438e87410df6 0x8c436943b78cce 0x286e194837913cf)) (q (w 0x342447184ed076d 0x18c472c83510dba 0xbbc3c3862b07de 0x1b4422f87f6876f) (w 0x342c292445f8e82 0x1fde12d86de8e83 0x14cc0bd4a2b8dc6 0x2966721817a8a67))) (q (q (w 0x39b2544cdb902f5 0x1b0c4924a9181ea 0x1af606e86bc924b 0x21d2565c56b1c49) (w 0x186c6f048758dce 0x2bfe3608e6895cf 0x348a594c0df1d31 0x13cc62044f989f2)) (q (w 0xda61b183689667 0x2825dccc731c69 0x18ac5b540a18d86 0x2a363738a8c96d7) (w 0x347236cc4570db1 0xee43134bff88e6 0x2b361d18acc8c4f 0x24aa620c6bf1ca5)))) (q (q (q (w 0x2d0439743a38746 0x94e59882528e5f 0x21aa495c1dd1d51 0x1c72621c855111a) (w 0x1712627c7430382 0xaac1014c5b8dd6 0x1b9c0b18c0498f3 0x32461e68ab2991f)) (q (w 0x1a54300825d1c31 0x323c29d891a9a37 0x13242514d1d82c6 0x348e0068d3e9a43) (w 0x5c665a81710d45 0x6040f282311695 0x1b4c11a896e8303 0x39942214b4b865e))) (q (q (w 0x2d841e686d8996b 0x19dc2f78ecb0a5a 0x35be29886d49ad3 0xbf2256c4ad1ae1) (w 0x3a9c4344d718e12 0x2cbe59781e49ae7 0x2daa6bbc0d919bd 0x28b412d8679090a)) (q (w 0x364e37186df0b56 0x36b607480f30f59 0xc0618082ff05e9 0x1b142e6860d1211) (w 0x36e606c82e29213 0x69c0ce8ddf1a35 0x2fb42e686c50bfe 0x3786360860b0882))))))) (q (q (q (q (q (q (w 0x27de2cd89f71489 0x1b526f6c1451579 0x32f26fac1290256 0x96c2fc4cbd80f2) (w 0x116c21245f984ae 0x165c51e445b884e 0x386e7438e7c947b 0x2132712c4511901)) (q (w 0x80a71ac4f50ad2 0x390e0ce8c951226 0xe6a668c07519a1 0x67c1044e538556) (w 0x11140038ce49cb3 0x33962e68c7d173a 0x105a72dc1850df9 0x1aec51a4e658c22))) (q (q (w 0x353448a4a3592e6 0x4046e54d4d92de 0x15a447f4dcb8d8a 0xb43a94e6989ea) (w 0x39b636180dd12e6 0x27223a9c6ab0ea5 0x13ac1094e918286 0x84e285850709d2)) (q (w 0x2672237c46f0115 0x2eb65d685610d3a 0x1b4274bc5650425 0xd6474cc6e10cf2) (w 0xf9630b83e49d4f 0x3a9c46086e71236 0x14c42a84390aca 0x22dc49a80f1128e)))) (q (q (q (w 0x374454886b094a 0x3643b9889d00d2 0x327c17a4ea781a6 0x65a754c6a109d2) (w 0x65e1af87091226 0x191c51681170b95 0x1b4436f8b0f08b2 0x1b942a385771396)) (q (w 0x1e0441d8ee11dbe 0x15543e386e7106a 0x1b9c26a86111086 0x28b450b8df89397) (w 0x1b7c5158a3f0c8a 0x23c458d847f0da2 0x26a42a388d10aee 0xf6c770891b0dca))) (q (q (w 0x211437389cb107a 0x272e3088843106a 0x363e3238d8f0da5 0x37e42d681210da9) (w 0x28aa6fcc57d0a96 0xa447644eaf8afa 0x2ba63938ae88523 0x3b4e41a884519e9)) (q (w 0x17d276bc3b116a9 0x10a232fc65f0366 0xbd21dac3b5166a 0xf6428849d993b2) (w 0x3b665498bf287b3 0x2e5a70dc6ab1c35 0xb44aa4b9780ea 0x14124aac6b71872))))) (q (q (q (q (w 0x349a273c55709ce 0x192c4c24c398afa 0x1b4a3b3c7670886 0x1afc5f64edd9946) (w 0x1b9c0ae891a9dbf 0x3b9667a88409dc7 0x1e92773c0f50f49 0x2fbc28a4ee995c2)) (q (w 0x163c77480db07ba 0x20ec35f80ed0f8e 0x1e94773883d00c2 0x3ba62258d8697df) (w 0xc4c36a854715c2 0x20cc49886e71322 0x20f441f87e71402 0x1f1a775c7a5021e))) (q (q (w 0x21243d28eeb01da 0x2fbe5f788411da6 0x2fbc775c0f507b5 0x3bac3d24bef8f4a) (w 0x33141fb8b6a9ddb 0x13bc38d86f50a4a 0x1b8c290835306b6 0x20d442288411da6)) (q (w 0x38bc28b43f78afa 0xf742be852109ca 0x36c087883d0d7e 0x60c34e85d89c5f) (w 0x21041fb85210c8e 0x3b400d87c71c5e 0x20f42be85ef15c2 0x1e94776810f17de)))) (q (q (q (w 0x15f45288cda8307 0xfdc07a883c87ef 0x60c40a81cd0f4a 0x340c500883287ef) (w 0x3b403880db0f8e 0x3b9c41e83db15c2 0x60c40a83f7107e 0x11dc39c41838f4a)) (q (w 0x1afc1e88c410bc6 0x129c2d843f787b6 0x2fbe27f8eec95c3 0x1f1a66dcad11989) (w 0x55c3d24e2f9402 0x1f1c37185771b3e 0x367e3c0883d1402 0x38ba776cd0b1ba5))) (q (q (w 0x20ec3c0883d01da 0x16ca717c7a517de 0x18dc0b9425384a6 0x156c5b285aa9ddf) (w 0x3bc62af8c1a96cb 0x20ea779c51b07b5 0x3bc441e87811d22 0x37e43974ef58b06)) (q (w 0x20d45058b650daa 0x15f42d58ef505de 0x3b9c41e4ef58abe 0x396277acef51def) (w 0x3b43d24e5980ea 0x272c30b88409df3 0x3be472b87c69397 0x210c04e89cb1072)))))) (q (q (q (q (q (w 0x20fc71788330306 0x1c7c3b349cb9dea 0x272e4e58ef69df3 0x1e9408781b91079) (w 0x60c4e588491086 0x2ba2087c7a51dd6 0x9c5688cd71b32 0x21145898b371c72)) (q (w 0x3b9c41e8419106a 0x18e40c188430b92 0x20ec087884d1082 0x6e64e5884917de) (w 0x211404e861b1dc9 0x21247178833106a 0x20f408781831396 0x27677a883f1dce))) (q (q (w 0x194c770870908e9 0x3b4c42080330c6e 0x38bc41988430fce 0x1aac0c189cb1092) (w 0x106c1e584cd0d6e 0x20fc46881b909ea 0x43c5f7883b1dea 0x20342de41b9813a)) (q (w 0x272c42481831086 0x20fc08781b90986 0x7c5bf410f9dea 0x2c7c12b81eb03ca) (w 0x2c6c39389230e06 0x23b43688d990c82 0x43c2a38ad119ae 0x27440a8ed31dc2)))) (q (q (q (w 0x3b9c41e81b908fe 0x3bd441f89cb1092 0x60c4218835108a 0x267200fce2f1066) (w 0x1b8a04ecb671d52 0x282c25f410f84fe 0x2d944e485ab029a 0xd5c10a875104fe)) (q (w 0x8dc4228b1b021e 0x20ec2ab86d50da2 0x14e2087c01f1062 0x272404e8ea90242) (w 0x1b54368823716ca 0x142a0c1c5570b72 0x6e664683b30252 0x60c2bc809d0aae))) (q (q (w 0x21143d2810f0b72 0x8dc4188677106a 0x155c00f86d50da2 0x2761ed883b107e) (w 0xeec0da805b1709 0x211428582130766 0x43e00f8831106a 0x1bd40da805b0459)) (q (w 0x7c41888350e0e 0xd4416083048307 0x47c0c18643045b 0x43c09480c7019a) (w 0x15642dc85ab0af2 0x3b4c4188835108a 0x205441d84b5003e 0x360404e8849107e))))) (q (q (q (q (w 0x274424883b096a 0x3664767410f907e 0x1b4432086df06ae 0x1154370895f0aae) (w 0x20d4422810f1072 0x21041ed883b1062 0x20fc04e88491da6 0x1904142409d803e)) (q (w 0x18342e683f6821f 0x60e0db8eb2823f 0x335213fcc9f12b6 0x9fc24282858abe) (w 0x3abc41a88451da6 0x15f45b286e3198a 0x7c4188781107a 0x13945d4884284ff))) (q (q (w 0x1e0441e87bd0d5a 0x18c40c086fc87ef 0x327c4ad8443036e 0x3abc41a884907ee) (w 0x2d943718d09198a 0x9fc42083d10afa 0x20c43c0883d1bf2 0x60640a8845003e)) (q (w 0x19dc66d811f0f49 0x37e413f88410302 0x47e40a8781107a 0x12d4330810f193d) (w 0x256c1f485248303 0x47c41c818100de 0x33146fc86e316ca 0x1e0441e857d1d5e)))) (q (q (q (w 0x20fc4188835108a 0x1be04e801f102a 0x5541048b031995 0x23a43e387a500fa) (w 0x20c44b0883300de 0x20fc3c0883d003e 0x20c44b088330556 0x20fc3c0883d003e)) (q (w 0x210204ec06f0c3a 0x21243d28ae713be 0x20f441f809d19b6 0x3bcc037c06f0f02) (w 0x47e09085ca813b 0x16ac24283571246 0x2d946a886df0dc6 0x8dc41a88450b5a))) (q (q (w 0x20c465285570da2 0xc2c3e34121803e 0x27441e81210b06 0x1be41f806f1076) (w 0x1b4a04ec5791219 0x2d944868c9f11ba 0x37e41a88357091e 0x211442484b50dc6)) (q (w 0x20c42be8839106a 0xa1441e4121803e 0x256c253883f06aa 0xd5c5b28cc514be) (w 0x20d442286e31bf2 0x7c418857d1072 0xd5441e81210cee 0x16aa037c83f00de)))))))) (q (q (q (q (q (q (q (w 0x12dc41e41218902 0x367a0c0c83b00c2 0x20c41a4806f09aa 0xedc22e427f803e) (w 0x286c45f827f1072 0xd240c08781107a 0x1e9400f88331062 0x9fe0db82f88303)) (q (w 0x30a20edc04b03b5 0xd5641e82858b36 0x1e044d4867311e1 0x1b9c372801f1062) (w 0x16940c083731262 0xd521fbc7a500de 0x20c41fb883b00c2 0x1b9c3728577003e))) (q (q (w 0x16940c083731262 0x313a0c0c7a500de 0xccc2c8858917fa 0x211436a86e3063e) (w 0x15940c08849106a 0xd5600f883106b2 0x19f434082310525 0x1f1c0d78c588527)) (q (w 0x7c41880ef1d2a 0xa121fbc6590f4a 0x7c41883f70aee 0x3b4c424428580de) (w 0x382c65a43f78302 0x15dc1b58d5108b2 0x19843318835108a 0x20c451b87c700de)))) (q (q (q (w 0x2124142883d003e 0x25c304436b8302 0x7bc46886b30946 0x337c1ee85110a2a) (w 0x196466580eb01b6 0xdac51b87c702ba 0x20ec35f801f1062 0x1bc142883d00c2)) (q (w 0x211477287a50b9a 0x6044248833106a 0x13fc18583da812f 0xa161ac87c703df) (w 0x7c41880970dc2 0x342c3208e5e86d7 0x106e41d8781107a 0xd441ab86df06d6))) (q (q (w 0x211404b86e11b32 0x212400f8831106a 0x211420d40978302 0xd446cc836b906a) (w 0x212436f86e106ae 0x7c418818115a2 0x1b841ac87c703de 0x20c404b81ef95a2)) (q (w 0x13c204bc181003e 0x20c404b841b8656 0x25e0c08849003e 0x25c1f389d91079) (w 0x1f1a22ac01f1062 0x1e0441d830b06aa 0x49436a430b88aa 0x24346d884e90b96))))) (q (q (q (q (w 0x198c41a88450c82 0x28bc0c088490cc2 0x1e046ba883c824b 0x117c092883b196a) (w 0x25c1f38835108a 0x60442486610cc6 0x21341fb8840824b 0xf6c468851f09ca)) (q (w 0x20e42048405107a 0x25c1f3806f024a 0x20c418586dd06a2 0xdac36f406f803e) (w 0xd5c14281811092 0x20c46cc86e106a2 0x1bc0c08849003e 0x7c418818103de))) (q (q (w 0x1be0638d16803f 0x25e3ea89a51d21 0x1e3c063cbd3128d 0x4f40a681430f66) (w 0x49645b85590b5a 0x31e0aa8131018d 0xa74051846f0155 0x18346ed40a3842e)) (q (w 0x22ec44e852f081a 0x198c32d8e97121a 0x22a444088bd0cc2 0x12e47534181807e) (w 0x13c23c41ef8f1e 0x3a5c752889d14ba 0x15dc51884a503de 0x22e40c086df0d02)))) (q (q (q (w 0xdcc44088bd19ea 0x3643b9803f0186 0x9cc0b185a501a6 0x37445485650da2) (w 0x3a5c647889c83df 0x215417685910aee 0x200454686330faa 0x37445480c3117a)) (q (w 0x34c06c8773007e 0x7bc460428582c6 0x22a42b282851636 0xc4c4db41ef81ba) (w 0x22e436886d50302 0x58c44088bd19ea 0x7bc58d88a90aca 0x34c06c87730186))) (q (q (w 0x60606e88a90aca 0x6060c082851181 0x24d40f7c55f03e5 0x200448c850906e6) (w 0x55454b893483e7 0x1c32142c373027a 0xc2e19b82ab11ea 0x26c6818b7b1d6d)) (q (w 0x22e474488a901ba 0x252444e830b0c32 0xa141cd826504da 0xaac40081f30e76) (w 0x2d745b1809683e7 0x227403e861d1286 0x155c15588010bb6 0x1b9c45b809b1152)))))) (q (q (q (q (q (w 0x3adc104409783e6 0x22e4303819d0c32 0x2b6a04bc2ab012e 0x33fc49141f3946a) (w 0xbe435082c104b2 0x164450d86e105ea 0x9961a786e30b12 0x343c2d8822f0569)) (q (w 0xe645918aef161e 0xd3c0a4837f157a 0x9b60d88b2e845f 0xa161cd8eab1491) (w 0x7a15ac73b003d 0x1354654430b992a 0xdae23089ae86ab 0xe6627c8cf90025))) (q (q (w 0xf6e2e6860b17d5 0x2d9a1fbc9bd1619 0x1b8424589230382 0x9f45b344558dc6) (w 0x15ac1ec427d9246 0x1176161869887b3 0x1d82230c2c71909 0x11be3618ecd1816)) (q (w 0x3ac23ac0e51a7d 0x12064f588ca88f3 0x327a242c57d1329 0x12de5a586e316ca) (w 0x1b5225fc3571761 0x25446a044e5863a 0x13e607480f31a7e 0x151c367898b0a21)))) (q (q (q (w 0xbdc12b8dba8a3f 0x146212bc2bb0a32 0x34fa2d8c0ef13ae 0x3cc0748e1119c2) (w 0x15a405d88b48c13 0x2ec27c88b48c63 0x30b428844f98662 0x18c4741842b0ca7)) (q (w 0x254461a442b8662 0x194a339c1630c63 0x19cc5c8856b0796 0x28dc3f083310856) (w 0x230403088b502c6 0x38ca215c8cb09f2 0x182227cc17b1aba 0x28dc46086099cfa))) (q (q (w 0x13e62b484f90fc2 0x16543f08a371181 0x1f8227cc4f90b2e 0x18446080ef18ba) (w 0x1efc15d84f9116a 0x1842d888c089f3 0x31fc61a45b18f7e 0x1664304465382c6)) (q (w 0x194c3f08a371182 0x14440348e108c13 0x13342b583cb0866 0x16c445a86091722) (w 0x2f3c465842b09f2 0x245a215c8a70f7e 0x3cc69f44f98ad6 0x2f0c304c0e90b63))))) (q (q (q (q (w 0x19ce5ee8d3e8ca7 0x22d449087e91542 0x2f0c32988c100c2 0x10c234cc01f02c6) (w 0x1a643df46ab880e 0x11e234cc8a70856 0xe22359c2e30336 0x13b45b2855f0242)) (q (w 0x14944798e131c06 0x236c3f0857f0a42 0x5545e184788243 0x1efc3f4882f0242) (w 0x229c4608107116a 0x1a64465842b003e 0x1efc0aa8652820f 0x41c215801f114e))) (q (q (w 0x1b0c60789fc820f 0x41c47487e08243 0x1efa083c6991196 0x12043f0886101da) (w 0xafc5ed4389820e 0x14e02984328857 0x34fa043c103010d 0x22d46c4848181ce)) (q (w 0x3c407a88c100c2 0x41c43083890f7e 0x334432b4107914e 0x18746008e59172e) (w 0x148626a86e70556 0x2ac419d830917e5 0x15fe3f88dc28613 0x11f434cc6370da5)))) (q (q (q (w 0xc4c18486330b6a 0x1c5c30880290afe 0x14a4006892d079e 0x1b2426a85990b2a) (w 0x1b9c00587090a42 0x11de23b86568053 0x184476c82c70611 0x1b9c1c58c010d2e)) (q (w 0x102449645b589aa 0x39dc2b946e58c22 0x111422785991c42 0x128a3c0c675127e) (w 0x1b42251c4030b32 0x342ca85bb0a8e 0x1a5c31b86510946 0x1c241b180990f02))) (q (q (w 0x26442bf8165070e 0x1b9c2aa86c9000e 0x148426a86e50016 0x9243c086968133) (w 0x1b9c38483630706 0x3ab21c1c6c909aa 0x1e021c3c29f0716 0x135434b85b5042e)) (q (w 0x16d6373839b0d92 0x92423b80291839 0xe1c2da40298dce 0xe1e36486e70706) (w 0x69c441802b1915 0xe1c12480290612 0x1b9400586c90afe 0xa6373852109aa))))))) (q (q (q (q (w 0x2c01483830131 0x266a014c4d50dca 0x281445440998c6e 0xe0e12687b08613) (w 0x1cc6408e650e2d 0xe0c1e78445000e 0x3b8c2d143878052 0xe1c1e7cacb0ad6)) (q (w 0xa437384450892 0xac3088c80870f 0x15a46a18511082e 0xf4c00384d5001a) (w 0x14862028a8a882f 0x323c2e1815d1431 0x1c26a86e70932 0x16d61e984170a42))) (q (q (w 0x19144918a171bed 0x1b4451f835306b6 0x1edc3ce858f0dc6 0x2efc3d587bb0f66) (w 0x10cc30b854700e6 0x11fc2da892d1a86 0x135437383d3082e 0x170c29d85c4882f)) (q (w 0x1b9c68e83828b6b 0x1b960b183828ca3 0x194437285730b89 0x105c328c4d50dce) (w 0xa60838029070e 0xe1e3fe80611001 0x105e5b780611641 0x329c64780ed0b45)))) (q (q (w 0x191c30b87b68dcb 0x154c32c89230d22 0xd4c36a86df0ace 0x1b4c371863706b6) (w 0xc42348c7bb0f56 0x17bc521857f0d5e 0x2a845b583950236 0xccc198801f0dbe)) (w 0xcf41ad82ff0626 0x1e842c786e30d22 0x16940b1815d086a 0x46e23f84d50dce))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1573027),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(15,1474612),(20,68009493813735864639815752),(25,40546241087151246336802813209816236200),(26,116561655931021),(28,127008962437301),(41,936859236566106247),(48,712789),(50,1040433780048076967),(55,2150145887743171632728846702264324),(66,3984911095072614285329),(67,131955825238148),(70,126458200178887),(73,9445602259984048185489),(75,72845676707539200691609686),(76,1941557),(77,8265100717857529208985),(78,279807395686176675921849172014),(80,959374485387387033),(81,477902587829124466117000102020),(87,252559717282696764445979361284),(88,71335183677961896652873934),(93,5704704053),(95,508960090381090833),(99,7121258451405884235862),(103,83568588398613),(113,116560514687111),(131,131954348261448),(135,62127776047145),(138,279256166205636639),(141,2687546086778952484124638339280391787768578135),(142,9002970490143639003189),(143,423388398456643617),(144,7933059321781978038406),(146,8265105214854247661653),(151,51131653275669),(157,9445746397715199426620),(163,532511),(168,508960088569397265),(172,508960090515800137),(180,963886880570130482),(181,144296340263207871467024384530026814652420),(182,1335399),(183,7859218298442515480729),(184,252569994480491213132006965298),(185,884801),(189,1966243),(192,68009973429080682919010390),(193,463926290647719977),(196,454889953395261445),(199,10773132750418941878276),(200,10773348923201055662084),(201,10773348927599370608644),(203,477902588124312915239213531269),(212,810742502202318980),(213,1026915284316102788),(214,1026919682631049348),(220,3579082728199783260221),(221,56628540219439),(223,262460819745340580137078677510),(224,7583809583),(225,10847144912193109417990),(234,819750800968704134),(235,604183656060510382628976263300),(236,1035923583082487942),(237,1035927981531652233),(239,19647332235249081842548777),(247,117658549993569),(248,86871083065377),(249,4949452701290271496268882172256390),(250,18445188631978360631351094354817597470),(251,119989577323913041765015622),(253,14647097636781151133702),(254,4362469407),(265,32039928803546089866297350),(266,1769972931565568044),(269,105015575683230),(270,35738289045525),(271,80273342496881),(273,463906499438485545),(274,8707894651364148945029),(275,35737685008401),(276,102266259734690),(278,32989308706842),(279,3911146644471756103711),(289,13221798029),(294,14362542165),(296,3959857188),(297,240188176235980160128348815392),(299,2150190453584585946956089062998020),(303,105016045478050),(304,14228324417),(305,131957436039345),(306,3911092585882997678111),(308,8855513641600037798089),(310,247725470450524196),(311,131402243891334),(312,1080973868241920017),(315,14610298719827592028177),(318,148380726276937133354443399985792811409452),(319,56629010030633),(321,24741763227656),(322,348490022376541597985392620579944393867417),(324,62126769553453),(328,7583834129),(329,2292184664060767528668248936874000),(331,277330607695589446404865884176),(338,869296994543485073),(344,279807395833728110513388732462),(345,436900846203306001),(346,869298643609600052),(347,277330609097690635687363584044),(354,981897982156128310),(359,75566940623001156706558099),(369,103366241058964),(374,6308683807),(384,4094124087),(385,18777495613593126633641359080354758719),(388,117661971955765),(389,1031430430090666036),(390,118210386387008),(391,105565397893184),(392,9224241334949502181530),(395,1819512527936528430),(403,35737148137504),(426,5192893615155299808378178881724585),(432,869299742987010207),(435,60480052568134),(436,8449478085502700003490),(437,630853),(438,5645298208989298262071),(439,454896551270432809),(440,860291444891828382),(446,508962288934920212),(449,14363033752),(450,8892402629996791210129),(451,14363033763),(452,1080987068824158280),(456,1085491220019945617),(460,9076811512392852275335),(463,80273342496835),(464,262473514794756239832910438404),(465,34156065568772145860386820),(466,14315123807345938309124),(467,869299194304921649),(468,887298196832829572),(469,896305396087570564),(470,950348591616016516),(471,124804368744580),(474,55530505183240),(475,4095641102958794825772),(478,454903698095767557),(479,6778691661),(480,490925348289396781),(482,869299743725215831),(483,11953940561512800755716),(484,11953940565911115702276),(487,42540184482970700017249961742932975809),(492,1013427027905249413),(493,1085494519158710445),(495,954875284611965060),(496,1026932878649892996),(497,1026937276696404100),(498,4888637661339185843954703119097992),(501,508963389319012425),(507,391853303446970375),(508,2150170653798176453410861072367660),(509,7382507579),(510,98531513046213137300832328),(511,33853834118356693554806844),(512,98531217821736868141146180),(521,963883583378350214),(522,1035942826683719814),(523,981902380739707084),(525,7583834167),(533,53881908666387),(534,35737685065759),(535,959354691828908165),(538,106113677393950),(542,508966136890007593),(544,9003096605238333579460),(545,15053020595190753755202),(547,923326993851793540),(549,990909026278645893),(550,932334193106534532),(552,9445746390018014355616),(553,986377388634980484),(554,2211045120312826823437385816555564),(555,119860593524899),(557,97926681115942210632744964),(558,262463237633895815541051154436),(559,5167980614),(560,959367338091905177),(563,981897982156013608),(567,66498779337641491889700928),(570,1080951332012081284),(571,130307430523052),(572,131952066896004),(573,15905980557),(576,1080964526151614596),(578,6510272544),(579,495452588758982663),(582,4058707082415199346758),(583,62128246087753),(585,7382425631),(587,9076798001587258450003),(588,1035950524204638342),(590,8855450587357299343520),(592,574474001627504458328219648134),(593,71939388270291888180371598),(597,436900847076106257),(598,436895898267099168),(600,55530505183249),(603,262472608248019525745343127605),(606,633898146602654646518383493313),(607,56628540227631),(608,2271892347914856037619194541916176),(611,8560329695528098078856),(617,7785431311701242953865),(622,91816133959750),(624,436895898602676297),(625,7896075746796725084252),(626,6174498869),(627,53332153114692),(632,62126769537079),(636,1013427027905683604),(638,74357940935341589365407891),(644,77378373745318368619258009),(648,120960574849172),(652,4161200181),(655,64380760585639515329568809),(656,8892371098750877769924),(659,73752555629771149290963079),(662,1085494519158989007),(665,125908377215139),(666,52232909922324),(670,53331616145476),(671,1130535463906132167),(676,7858979563675088027685),(678,123314344747336098625716290),(680,454899300049502253),(682,9445746393866908999839),(686,53331481927712),(689,4362567727),(694,807167736395659413863899660294),(695,15034196180),(698,7859218307238809895077),(713,2150173131189928875084353894891550),(719,69219231389185426411004063),(727,508960090515800081),(728,1080982118337757316),(730,1153045214363517088),(732,53332488609865),(741,51683154108442),(745,490947890223923237),(749,815207064401518665),(751,459403450238091317),(752,7859245309593845407878),(755,1062977070777794724),(758,144296340263207871467024375518977994047492),(764,56629546967087),(765,8302030245798761267240),(766,131404995559591),(769,1071984270166769830),(771,1031423831812808851),(772,131955824992388),(783,569521335144933125875760955528),(784,689123316526932018),(787,454914145604149284),(790,74357793388417197140197542),(791,53331481591825),(792,8301967188803821232188),(793,72846082535909922618753184),(794,7248551996),(798,6912983119),(801,8032114009534794968867087099314217),(805,13429734148748914294828),(808,72846082630501459255959745),(809,8855405539813536039065),(810,131957301805228),(811,130307430383788),(815,508963389318750249),(820,13503521126143398363182),(824,112162870763652),(825,8855157815443536887940),(826,131407076245678),(844,1941564),(853,8560226112736668975239),(854,6913007695),(857,72542485967893917231947924),(862,117110136283270),(869,4362412049),(870,8302021238599640670361),(875,7248552027),(876,557138912068617926376648736870),(877,47832446869511),(882,4888617853392084296609516790227127),(887,1751936540138848260),(888,116558232887380),(889,9445746392767196111008),(890,1787965337157812228),(891,753717),(892,1751958533056086060),(893,1823994134176776196),(894,1842008532686258180),(895,954863736585224276),(896,385063),(898,3219749),(899,3252517),(900,869299743725289634),(901,9445818456959444590737),(902,77380144857964065150337196),(904,3252519),(906,148380227775886278737626202559101935091718),(908,7584186415),(909,1783483730447679532),(910,1819512527466643500),(911,1842030525603495980),(913,60480052453449),(914,3350833),(915,14352044320389790793794),(916,14499618272979467206722),(917,1013431426489106595),(919,232759931094627206195814252574),(920,436884901674164241),(922,3252549),(923,3318085),(924,73753330478608783041462468),(925,869298644079460514),(927,3252551),(928,262469585269297623928708382764),(929,14942340130748496445506),(930,14942268070955837972498),(931,14610298737421724516418),(932,218259904036963),(933,224307217989731),(934,815235655193903188),(937,116010624778388),(938,80273342496875),(939,69822882403525879189782660),(940,756685010740740136),(941,1026900988382969956),(942,900800198816596040),(943,954843394345042004),(944,864771401797632064),(947,8275500448898905409603325349347372),(950,8892375595753301155976),(953,963850593599782998),(954,819735405523927094),(955,1035908187637710950),(958,486444288650321940),(963,1491011),(964,83572682702980),(969,8412363878087015538769),(972,647239),(975,74357830281905344559308966),(981,67),(982,1008886589873487968),(992,1031442526463664276),(993,1884323),(998,609136020865056176127402901638),(999,711649014467035166),(1007,6107603004),(1010,990910129817165977),(1014,1071983720276877513),(1017,4169419061608212504597),(1018,864791744037814336),(1019,6308749359),(1021,8781695141208258961583),(1023,604184865318429938479321612437),(1026,1941725),(1027,7932789082711437377589),(1028,6510313503),(1031,68010305569533958764396599),(1032,56631359103049),(1033,954849988260298807),(1038,8449568160242751143996),(1046,6778486829),(1051,454900949786730537),(1059,727939572700690847966047551493),(1062,1031445275242807497),(1063,8892371098750474723463),(1071,1002757728983297929059017834500),(1073,1031445275377049801),(1074,2150098844208105591415721020260358),(1082,8892344063958034227353),(1084,1153045214430617760),(1085,8892362091552025682056),(1087,959376683940782227),(1091,887309742778818692),(1093,35737819299871),(1094,35738154885168),(1095,8560329705974398378119),(1096,77380144857964065150599372),(1097,8855301951524280041616),(1098,3691421727),(1099,16106971203),(1100,32989040254996),(1106,16107003984),(1113,2150163226158272832068732426797062),(1119,7382507575),(1124,56631426015279),(1131,6107603012),(1135,292766964819165215),(1136,35738154885151),(1137,463922444504809545),(1138,6308946005),(1139,56629546901542),(1140,6510010399),(1141,1071984270166614182),(1142,7584145470),(1143,102265185853589),(1145,6308945971),(1147,954847242501128222),(1148,55531444805705),(1149,9002970490153102114949),(1150,959382182841196677),(1151,990909030104211609),(1152,905316444572688532),(1153,869283249036984350),(1154,12885778485),(1155,73753182891143743537709225),(1156,1040457422434017446),(1157,9003024534998502449353),(1158,34156176199688194714189870),(1159,56630956449865),(1160,6308765751),(1161,869296994543542434),(1162,30240126828564),(1164,9445818439364976648352),(1165,9445818456959310438560),(1166,6198795141428650868776),(1167,7379386762146062336052),(1169,262470492037476332793191841836),(1170,117110606307475),(1171,7933005284632488460420),(1172,91812442480648),(1173,73753330465034202215948305),(1174,1044949476249747589),(1175,9445602263833949544608),(1177,7822144650911939199040),(1178,7895931627206777421888),(1179,8892375584755768656008),(1180,1062977070777933987),(1181,508967238280945737),(1182,860291444891771038),(1184,77380144655277888233537695),(1186,118207768723486),(1187,84121498599454),(1189,4362526752),(1190,794684),(1191,7896134315035445354649),(1192,1810492),(1193,35737819299878),(1194,4706086068968265568331064403099785),(1195,53332153090118),(1196,8449455562004655816817),(1197,2271904730338006202848682145497134),(1198,277331515939669825596911108140),(1199,7382458423),(1200,53332152950839),(1201,35737349390367),(1202,954875284611965065),(1203,900803498021822473),(1204,32039670540121858879045636),(1205,2150190454793806905467598824349700),(1206,77380144655275140729553056),(1207,32989040255012),(1208,74659729681894429093699748),(1209,9002970490149880799365),(1210,8892344063958369771673),(1211,1324114369231257619),(1212,34088551882790),(1213,968374534997590148),(1214,9445746393866841890961),(1215,753729),(1216,4362526768),(1217,1319612968828518444),(1218,7248502869),(1219,454892702644117542),(1220,53332153114677),(1222,8412616123095850721344),(1223,1080989267109191734),(1224,77380144655277889642840224),(1225,7583834157),(1227,62129319895113),(1228,508960090515300369),(1229,884789),(1231,1153027620096827559),(1232,414377898519330836),(1233,77379554359460933129224351),(1234,117658348167263),(1235,74357940935341591244529842),(1236,8892344070555909496992),(1237,4132530091355212881964),(1238,8412616117598292582454),(1240,81919790981188),(1241,1098981675453816996),(1242,53881573171255),(1244,1026930671908069381),(1245,1941596),(1247,77378373754332164943773841),(1248,98966248267911),(1249,10847144912743133675526),(1250,53332622876752),(1251,900799097895395409),(1252,53332622876704),(1254,122602056810528),(1255,3691421734),(1256,5570486310),(1257,4132548110150963568702),(1258,8560320698775009263749),(1261,454899300049428500),(1262,7584129116),(1263,7584129121),(1264,1031445275242299525),(1265,6510067743),(1266,963862685744357416),(1267,4026933293),(1268,53332622934047),(1269,794655),(1270,7583735853),(1271,292766963879641105),(1272,53332488495135),(1273,12886450351),(1274,8302025743298779676831),(1275,9445746393866707402911),(1276,66498778846676556148187172),(1277,8560226109437798293637),(1278,1098996520874180756),(1279,6308765727),(1280,5839003679),(1281,696380),(1282,696373),(1283,1031423831812767891),(1284,117658684211352),(1285,663631),(1286,60480052453446),(1287,77378373745326065200660625),(1288,5839167508),(1289,5704925204),(1290,7584145502),(1293,4362584109),(1294,1040455223410835663),(1295,1108009218089869510),(1296,463918595744276548),(1297,60480052568102),(1298,9003038032051945513128),(1299,604183655986723406334272274580),(1300,135802303979684),(1301,770095),(1302,33551491928950896100589612),(1303,884821),(1305,6510256159),(1307,5838921759),(1308,51682885427238),(1309,153825243883983492761725020421144304754694),(1310,9445746396066267529375),(1312,1153045213624926303),(1313,1085473625552068770),(1314,9445746393866908729503),(1315,9445818456958974943392),(1317,7584129084),(1318,9076870067985173766183),(1319,8523251546599468023895),(1320,1564766),(1321,117111142457365),(1322,12684894363),(1323,604182749107877741626920566946),(1324,869287647755051080),(1325,1040435979809603759),(1327,56631157776457),(1328,8043748802220925706402),(1329,103366240837765),(1330,103366240018453),(1331,4706034071859358359526735292186756),(1332,4362526758),(1333,1080990368634101844),(1334,5838979103),(1335,9076843046387410083975),(1336,959382182505652377),(1337,4990067044145435728508737131765831),(1338,6778527789),(1339,72846082459332233862955144),(1340,124807187701924),(1341,508946894630821896),(1342,124806717800596),(1343,9445746396066402181280),(1344,968391031027835033),(1345,8892371100950437871782),(1346,360328106927792145),(1347,1153027620096704575),(1348,127556302217379),(1349,8892371098750475092164),(1350,72846082535908821832040607),(1351,954849988797194324),(1352,100615582679126),(1353,1108016912255041711),(1354,8560329696077853819015),(1356,508966136420106257),(1357,56631627399206),(1358,8227959505888927055927),(1359,1548373),(1360,959377233696587923),(1361,8855391997672062066729),(1362,8892371098750475092104),(1363,117658348167200),(1364,1013429776953188487),(1365,1080973871933423697),(1366,1153045214429700129),(1367,77380144848953015792959657),(1368,12685050031),(1369,9003096602489420095684),(1370,9039904516195934159002),(1371,1112506216687542405),(1372,8892371098750474584199),(1373,963869838073380998),(1374,35738154696735),(1375,14905446623357811671084),(1376,7859069664260307075112),(1377,69218419633349396719222920),(1378,8892344063958369771656),(1379,4362510367),(1380,2048766033420227578026672261546020),(1382,1787980734951661572),(1383,122407650373614628820762655),(1385,35737819324447),(1386,70125113953013925892128900),(1387,959367338091946117),(1388,9445818456959444811983),(1389,66498779207020608142491780),(1390,824251101054271528),(1391,4362526751),(1392,436900846203641888),(1393,35738289086512),(1394,4949452701289053704875105606770758),(1397,6936790978778857381956),(1398,869291495843684413),(1399,6510305342),(1400,495452590638030889),(1401,87421443145782),(1402,4161200147),(1403,5829828726513952366625),(1404,6510305312),(1405,53332421550112),(1406,5570543671),(1407,8707894651364685815941),(1408,1026918033095172228),(1410,1826878),(1411,463924642386993193),(1412,283753167957860360),(1413,981897982156210240),(1414,30239925542919),(1415,6308716575),(1416,7584178256),(1418,15301746755),(1419,876604),(1420,62129185759317),(1421,753723),(1422,7584055341),(1423,401455),(1426,119988322814690197361541124),(1427,1040453574143418569),(1428,1044961021927006341),(1429,7181475876),(1430,463909248888660009),(1432,876636),(1433,1031442526463623316),(1434,6778658893),(1436,463924644064911433),(1437,59380540940356),(1438,12396716470724299653136),(1439,55531578957860),(1440,876638),(1441,6308765755),(1442,9445746381771072995481),(1443,8560329705973458854023),(1444,72846340826363998915141768),(1445,3691421741),(1446,7932789082711437377601),(1447,4362559520),(1448,108312969494662),(1449,454914694219014180),(1450,62129185521700),(1451,53332488224799),(1452,328789163828887569),(1453,4362469408),(1454,1548380),(1455,7181475908),(1456,1040455223679312073),(1457,58337607564905675761115289),(1458,6510329933),(1459,2271899778577775274351287710793772),(1460,2271899778577775274351287710793789),(1461,33854018585804027250196524),(1462,117110136397977),(1463,981902380337037398),(1464,7859249836836194402440),(1465,2150168177918171692144604718940204),(1466,1031427681043259561),(1467,8560329699926614810760),(1468,73752887671172173986431108),(1469,1026937826452086931),(1470,15034196175),(1471,10773389486384832880644),(1472,794689),(1473,14942340134597927993410),(1475,12886147133),(1476,77380144857960215047700649),(1477,35738289086496),(1478,7822068058931142991945),(1479,815207064065974345),(1481,7859209291242790887558),(1482,968391031363379333),(1484,70126110207819738898301060),(1485,2150098843603716459575852614696964),(1486,609136625549358428175966994566),(1487,8892375589155761168519),(1488,117111143178387),(1489,463901001410486308),(1490,936859236700815495),(1491,74356870735914802328141934),(1493,508942496182009897),(1494,55531042086985),(1495,8892362091551219982469),(1497,116561118134333),(1498,9445746397715199697049),(1499,7248289845),(1500,66498779297104147441320089),(1501,14966915271),(1502,62871669684270893737582734),(1504,7248289851),(1505,905323041642455173),(1506,756692158841389096),(1507,6510272597),(1508,1810621),(1509,756691605327175720),(1510,62129185497141),(1511,794677),(1512,508960090515644448),(1513,815239503753126021),(1514,508966138030718993),(1515,14228324439),(1516,50780529785106249844572200),(1518,87971199090823),(1519,9482513769128321556613),(1520,1108010315655078054),(1521,68916630846258663591714948),(1522,73752887527039391577047172),(1523,959370086871089305),(1524,74357719601440899886145702),(1526,9003096605238333579428),(1528,7859128219301800099880),(1529,74357424264358147099312296),(1530,7584071759),(1531,62129320009796),(1532,10810269458237556883522),(1533,1098999269787607236),(1534,7583998029),(1535,72846340956972236466946222),(1536,77380144848956865694474416),(1537,153825244208539188248218461430575914139692),(1538,9445818456959444656288),(1539,1008885487811174433),(1540,4362526770),(1541,1098999269653364869),(1542,696385),(1543,9002898420463094104198),(1544,4362526773),(1545,62129588150313),(1546,548914),(1547,68916630855267512113897604),(1548,1548385),(1549,53332488675359),(1550,9445818456959444811977),(1551,123159530176599),(1552,1031441426146336915),(1553,1031427680908943508),(1554,4362584096),(1555,6510092343),(1557,1013431976714305617),(1558,81917643251765),(1559,463904850171043881),(1560,117661570236615),(1561,15053034108739421585474),(1562,8302025738900263403679),(1563,1810497),(1564,6510272577),(1565,954843394345042007),(1566,1031441426146295955),(1567,1031441426750709908),(1568,574473397349116151990498689177),(1569,7896071254737473208368),(1570,1098995421161300116),(1571,262474118076966323544475885574),(1572,1031448024021835924),(1573,1108007568553951367),(1574,131957301805245),(1576,1108007568822427783),(1577,73753182900152593737752777),(1578,62129319977047),(1579,8449568160235771043890),(1580,3691298847),(1581,8855450586256982409376),(1583,114905475432540),(1584,7248535643),(1585,35737819324436),(1586,81917978796085),(1587,508967236401635369),(1588,3691421716),(1589,62129319632927),(1590,633898146713231507827038060704),(1591,77379812613877415105822880),(1592,1031445275242733716),(1593,8449599694788474871961),(1594,8892362086054467592393),(1595,1049465172316979241),(1596,8892375584755768672420),(1597,53330676531260),(1598,74357793388417197140459718),(1599,1810485),(1600,8892375602350102446216),(1601,7584129089),(1602,959366238378950809),(1603,584377824689800799288105926788),(1604,1013430876397371487),(1605,1031424932129833108),(1606,53332018831392),(1607,8892344075503443386521),(1608,9003096602489420095689),(1609,454893802491289620),(1611,1040435979809603750),(1612,72241878047169870420320452),(1613,589329584920792348176835461254),(1614,56628540252201),(1615,262470492037476332793527459884),(1616,604186074354943536044875022504),(1617,59927746158624),(1618,6510256188),(1619,119860593524888),(1621,2150170650171030010138756093460486),(1622,792726454291046533),(1623,6174449709),(1624,9002826357370961207429),(1625,7248240693),(1626,279806488733480985624857493550),(1627,6510272574),(1628,14462751817976295047214),(1629,1031424932129742981),(1630,7859218298441911443601),(1631,7859258839086304477337),(1632,4362584095),(1633,4362567711),(1635,589329584920792349826102902918),(1636,12818505759),(1638,17248813169),(1639,3557179428),(1641,73753330478608783041503428),(1643,7382720599),(1644,9445746381770133381279),(1646,4161134631),(1647,761196308224704645),(1649,2190762707686417882119095995187244),(1650,334878395372427666860629144426771241156776),(1651,9445818456959444263057),(1652,262469584900308693211339366420),(1653,55528894382085),(1654,990909030104334517),(1655,33539064520742),(1656,3984951630218375274549),(1657,54432000286740),(1658,62129521336386),(1659,56630687973449),(1661,567043036772041811243979522182),(1662,32038969437732522105806866),(1663,5704925261),(1664,831924723608170158329017245737),(1665,1013416029299310728),(1666,436899746289025041),(1667,6510157841),(1669,262472003526792244406432153644),(1670,70126184003803232857030790),(1672,131956831281231),(1673,1008893184392749111),(1674,252559716987521837668862312452),(1676,490917101146767368),(1677,40878649520431437027892218338399928488),(1678,77380144799410121357140121),(1679,508967237542551600),(1680,72846562295392469364818062),(1681,8855419053362740609158),(1682,14905446628855638204448),(1683,6510329921),(1684,73751411787505797157691526),(1685,62129319632937),(1686,56628540252207),(1687,454892702778335252),(1688,9445746396615688069273),(1689,8707908163811694452869),(1690,7584186447),(1691,47834259382345),(1692,13503521126143398363185),(1693,8560320698774204096645),(1694,1044962113451778087),(1695,131951194325124),(1696,990909029500002437),(1697,8117526773515532419205),(1698,8117526774614708363397),(1699,56628540153887),(1700,1153045213624926270),(1701,2150158270771006118243477641109550),(1702,32038969437732522441342982),(1703,117658348167230),(1704,6308716599),(1705,12684501093),(1706,463901001410486280),(1707,62129789599789),(1708,122105677222671446914318380),(1709,2150098843603716500108249126813702),(1710,9999671349),(1711,1076477972109123721),(1712,5192853998051469872759626200776862),(1713,328789163828871185),(1714,454892702644117512),(1715,119989097659022580941733892),(1716,8892371100951109099721),(1717,959370086870941849),(1718,9076870068535266394247),(1719,6376087612),(1720,74356059173768746019111074),(1721,117661972824128),(1723,815244452025278597),(1724,1112516666678870180),(1725,87971199082632),(1726,6308732987),(1727,1035927981732978822),(1729,262474118076930293647676858374),(1730,30240126918697),(1731,8301994206003068993669),(1732,8301994210403799998597),(1733,1044962118283829335),(1734,74659582035878196790231193),(1735,6778798125),(1736,134702926586022),(1737,2211022835578804807202681318228012),(1738,29140078370836),(1739,7583948848),(1740,7584202829),(1741,52232104517700),(1742,391853304319385607),(1744,56629211357225),(1745,1819512527936544812),(1746,47833118335007),(1747,495452588557656105),(1748,35738154827793),(1749,7896021699202881994838),(1750,1008924524299714656),(1751,2292187139941215088357867306467372),(1752,262471398990104467996261335084),(1753,4868352778273971378819967776604294),(1754,9445818456958840709280),(1755,900820541056778312),(1756,846776246755074181),(1758,262473513614020486333089488900),(1759,864778549898281024),(1760,60755606800598924652650560),(1762,8301791526421677801502),(1763,9445818460256972906672),(1764,66498779337645340180627590),(1765,70126220951342272520454303),(1766,9076901597031260020934),(1767,936859236565573641),(1768,981897982156275784),(1769,31133308248328310979305516),(1770,262470492037476332793661743148),(1771,29140413947945),(1772,328789163828887559),(1774,1013429776953188485),(1775,954878033323925636),(1776,4888650045273899197649841059971253),(1777,65894058146376852752597022),(1778,8302025738897511932049),(1779,83572548182049),(1780,120960574595205),(1781,8560320698775479427205),(1782,35738154688529),(1783,1040457422299799716),(1784,604181237950603209043646496900),(1785,8560302672830822645896),(1786,270357),(1788,6510305367),(1789,454896551404675113),(1790,1026935627428962436),(1791,32989308690452),(1792,1040432130377367639),(1794,1031444175731146949),(1795,2150079035656319750811386629996548),(1796,1040435979809603623),(1797,6308978775),(1798,745559),(1799,8265100695865148883040),(1802,116011228913830),(1803,73752334192277772777603220),(1804,609138438975003871658447847592),(1805,74357977846845786440712392),(1806,77380144857966263972503728),(1807,9445746396615620960409),(1809,98966248267908),(1810,5192893615759762691163895905910920),(1811,515036255277526834930159779856),(1812,65894242622850078675615876),(1813,9445818456958437687455),(1814,14905446627756126617644),(1816,35737282355232),(1817,66498779297092601092710548),(1818,1031448024424554697),(1819,62871669742819887916654734),(1821,8892393620597372223599),(1822,1648379043114631246),(1823,4949502223727066353872110811947025),(1824,5903647235698736742416),(1825,70126147015728496335175842),(1826,55530236583941),(1827,62129319927895),(1828,114905475416096),(1829,97926681115946059326627910),(1830,118780872779649556926545964),(1831,65894242622850079749456006),(1832,8302034753246813429905),(1833,9445818439365110866080),(1834,1044949476249731207),(1835,56630687899679),(1837,123615100264526885496700934),(1838,1085487370991116421),(1840,609138438975003871660595593416),(1841,35738154827823),(1843,1040435979809628329),(1844,1013430326977274009),(1845,262473816140654823666065154054),(1846,959366236701008005),(1847,277330607474187983474303238160),(1848,819747495520755752),(1849,131948576776265),(1850,1031441424804364421),(1851,1108007568553976006),(1852,7181353014),(1853,7584129077),(1854,134705074331846),(1855,8560320682272401825812),(1856,32039965665507936691077124),(1857,8302021238599640678559),(1858,68009788997674790693355672),(1859,609136020754357694537387278535),(1861,1013427576855863382),(1862,9076811512392852299977),(1863,25841275027464),(1865,7583686687),(1868,62128581648446),(1869,34156176271754036498677815),(1870,4161232951),(1871,3911128621277153566766),(1872,122060220711091),(1873,74357129229031411410845828),(1874,7895895594564756512854),(1876,262468981064678267941168799788),(1879,6510272559),(1880,1044962120633180246),(1882,7932789082711437377590),(1883,7895967656007152246870),(1884,51133398310982),(1885,1957950),(1886,292766963879632913),(1887,574473397090807682966138028164),(1888,508942496181952553),(1889,8560329707622524969126),(1890,17613609734229285804612571495567343620),(1891,247725470047838217),(1892,4362469393),(1893,8892371098751414640836),(1894,120960574726291),(1895,262472608284849956900372332588),(1896,62129319714871),(1898,2292187139941325809354706210111532),(1899,108309479464996),(1901,807167736395659413864101257225),(1902,35738154803232),(1903,8892393620049025999012),(1905,8892344074403931758751),(1908,8302025742198261358725),(1910,17614360255194815450176550299268137004),(1911,1941569),(1912,6510272543),(1916,18611342124020509706495488460495110188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690536 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5a2bfc331003d 0x1b8c19e86d50626 0x246c2e185470aee 0x46e26a86e70236) (w 0xec41e88b3b0f6d 0x371c64c86370f72 0x187443a8b89155e 0x1b9c372811b0556)) (q (w 0x31e208dc65109aa 0x85c1228675039a 0x18745c48aaf0cae 0x299a348c6e70556) (w 0x37c20e9c1d30bfa 0x1fc354800f1366 0x3e36384390c0a 0x10346e4899b003d))) (q (q (w 0x8641228249001e 0x74c27a86370cae 0x113c71a86911122 0x1b9c68e85690722) (w 0x2824521400f89aa 0x3c600838b0622 0x3b8c26a85b51a3a 0x15a460e85430a82)) (q (w 0x85c32b400f8dce 0x22440078675097a 0x38d422784d50dce 0x191459a8084801f) (w 0x1b7c516856706d6 0x1b8c2e483531b1e 0x1e743db87790f72 0x15dc00786110f56)))) (q (q (q (w 0x38d460e8ee30722 0x46c2978d1d0ad2 0x1eca007c6510dce 0xa4083800f1522) (w 0x54008897a801f 0x46e2da8456810b 0x3ec0e9ceb50f11 0xe46081831185de)) (q (w 0x3ac2007c029001e 0x3ec223440d8c22 0x216042810308af 0x12f645d8061115d) (w 0x112422286e7079d 0x15060788382879f 0x150422380e70705 0x2141e78387079e))) (q (q (w 0x3e0838029001e 0x3584014c1630f5d 0x134422484450dce 0x5746da40858ad6) (w 0x41c00786e7010a 0xf3e00787ae810b 0x1ac455b8ca103ad 0x29b43e841d78d4a)) (q (w 0x302a2a0c33d06ca 0xa146db8bbb1b9a 0x1a3c34584f503ae 0x17142df8dd10d0e) (w 0x394c3fc896d1c3e 0x2544373839b054e 0xf3c4c883130a82 0x1b9c44e80850052))))) (q (q (q (q (w 0x21600787f9020e 0x291c6da8a7f1ba1 0x41c37380850052 0x13a45b34029801e) (w 0x61c283850b06d6 0x1b4436a89a1046e 0x227407a83ce810b 0x3c014889b00c2)) (q (w 0x227460d87d08053 0xa162ac80f501da 0x2d946c981330b95 0x160c3718d7d0b5a) (w 0xf3e2ab86d1046e 0xa160148285113d 0x7c1638c1917cd 0x2f3c44d889f0a83))) (q (q (w 0xa16014889f050a 0xcbc369823505bd 0xa1614287ae8a87 0x17f61a9835b1245) (w 0x1ecc328c1010f39 0x364a343c5830afa 0xc7c6fc86d116ca 0x1a2e2af86d50666)) (q (w 0x2e5408180fb0f11 0x1e740a189c90f62 0x1a1c34587b30202 0x36e2343c7ab003e) (w 0x2bb436a46918342 0x66c56a46b18dc6 0x187452c807d0412 0x155c60d46e58556)))) (q (q (q (w 0x3b454886ff0f9e 0x1a5a38bc0e701e2 0x3d40f747819cba 0xabc0f841ef81da) (w 0x6843848aa70726 0x3b438b800b1b72 0x7bc60c82c717ce 0xa14083868701ea)) (q (w 0x2a4c3c041a1803e 0xe2c39d84f508ee 0x23f45e18cb1071e 0x1b0c5f38bb91b1a) (w 0x1eb465d80611156 0x3c407386e5116e 0x1ed440182c701ea 0xa1401481070342))) (q (q (w 0x3aec34b41a1803e 0xa16015844c83df 0xd7610a872d06b9 0x30d416244778dc6) (w 0x13f627e8016858b 0x214a343ca0510d1 0x30c28f46e5940a 0x1c7a28fc6d10efa)) (q (w 0x281441047178652 0x25440c389f88e5b 0x1df61b18a5a8e77 0x3892301c49f0c05) (w 0xfa43a0478189aa 0x195a3d2c9ab07d3 0x287451347bd8492 0x1f9e5ef801e8f8f)))))) (q (q (q (q (q (w 0x338a3f4c3f10a49 0x140467847f193da 0x140631c89dd06fa 0x1e1c17a845d05f1) (w 0xaec0ef47f985de 0x14dc18241df864a 0x14de2458b6b12b6 0x1e1c1368b0d1cd5)) (q (w 0x20360c382bb05de 0x3b12090c121003d 0x20561778787065e 0x34440a483185b2) (w 0xd240ef48158192 0x20d65378a949067 0x54c0758bd308e9 0x2bac1898ca488eb))) (q (q (w 0x377449648398aae 0x20f61958baa9077 0x13342618aa91c9d 0x21060068e28907f) (w 0x210e5bc86bb17c9 0x21aa422c32b1031 0x8f404548498656 0x348a045c0ab014a)) (q (w 0x2992052c0170026 0x292c1be8b550626 0x3a7c4ee40ab8772 0x18e45ea423d9496) (w 0x9c6138879a86fb 0x24323cdc0131081 0x16042d548418cc2 0x220e6c1895290eb)))) (q (q (q (w 0xea2168c2d109f9 0x143c60585450172 0x234626680a489fb 0x20c615d883105ed) (w 0x1b4a1d2c7270749 0x22e21e0c32f0782 0x2e2a46ec7d90b36 0x13dc41f48f18692)) (q (w 0xf4471a884d0876 0x1dfc148882e91eb 0x343248bc4d709aa 0x8fc699492187a6) (w 0x24c62ca8466847f 0x119a49fc31f1459 0x371451e89a91c56 0x1e8a4a1c3730f8a))) (q (q (w 0x3814287494982c6 0x7a4bdc5fb12db 0x3bc3d1498b9ad6 0xec45fb49958f8a) (w 0x32f440f499d904e 0x12d43bf801f0f46 0x16ac2d786f7027a 0x250a2d7c55f0b5a)) (q (w 0x208c0308821146e 0x106400788170dce 0xd646a449ab8cee 0x1b9c26a85550f8a) (w 0x106400788171356 0x1b52007c9490cee 0x20921e7c557079e 0x160c4f4800f0abe))))) (q (q (q (q (w 0x208a4a4c00f104a 0x172c49149ab80c2 0x8dc1ad81331416 0x1b542d685ab16ca) (w 0x2c3c2ab86d10dc6 0x3a43ac41338b06 0x7c0aa8bc301d6 0x25243e28bcf0b97)) (q (w 0x26ac3d1800f104a 0x2d946be8922935f 0x206c41189e51d5e 0x1b4436a82371056) (w 0x1b8c64f872e936f 0x172449f83fc8e5f 0x1cbc2bb8b271052 0x206c5b387290e7a))) (q (q (w 0x252433b84191056 0x26bc410851b046e 0x2fc401b8e228e5f 0x185c3e085e71582) (w 0x191441380ff07a2 0x25243e289b70e5e 0x18dc36a89af1042 0xde00788250da2)) (q (w 0x8543a8814d1679 0x16b42d58d7d04b6 0x20ac2bc8aef0dbe 0x1b5411b86770832) (w 0x96e00788250da2 0xdc2d5ca0b10e9 0x157c007882504b6 0x172a007c00f104a)))) (q (q (q (w 0x27942d740378dee 0x157c007882f006e 0xdc40487c4806f 0x2b7201bc7a30abe) (w 0xdc41287a31b12 0x172e476882884b7 0x1245b846f7905e 0x2d8450e8aa908ce)) (q (w 0x102c3e283590dee 0xdc412800f01fe 0x1cbe279825b102e 0x1d4600f8e7b104d) (w 0x58c56086530f82 0x3c417872f0f46 0x1d42397c037104a 0x17ec6a08adb18e2))) (q (q (w 0x2b04007882f0fc6 0x1f123a8c037104a 0x7c51b83310c62 0x96c40b8037104a) (w 0x1d62318c72f1046 0x1d443188bc31542 0xde01b882502c6 0xdc51b80eb0f89)) (q (w 0x1cbc411825b102e 0x162c1ab8cb4806f 0x1b7c370895f1b32 0xdc3d1425b99ae) (w 0x18c65b0883a806f 0x1b42397c9ab1041 0x155c22f8ca516d2 0x38f23a8c5810af2))))))) (q (q (q (q (q (q (w 0x129c2d387290ed2 0x8be2c1822e894f 0x342a3b4cedd1b45 0x11940a58b4f1946) (w 0x328c1f48b7290eb 0x119443a8b430296 0xc945db85630daa 0x20642978e69003e)) (q (w 0x1b9c233881f0efe 0x16fc26884d509b6 0x17ec415881b0b7a 0x39c21f4c82502ae) (w 0x1b8c4d4881901da 0xfa42bb859708ce 0x31021f4c82502ae 0x1734629446787a2))) (q (q (w 0x18dc31c88270d7e 0xd6428c801e8b2f 0x3bc2fd87c511fe 0x238243ac4f3143a) (w 0x291a49fc819108a 0x58c1ac86f70dce 0x211436a46f7927e 0x252607787c4927f)) (q (w 0x2c1470d46f78dee 0x17ec28983590d4a 0x1bde3e284f30dee 0x1bdc0618c691239) (w 0x3a45ec46f789fe 0x24760af811117ba 0xf02165c2cb003d 0x3c456049b78d42)))) (q (q (q (w 0xf624dec8170f46 0x2c7c34043d981b6 0x328c5db49cb8cc6 0x276667a88ac93af) (w 0x22d4458887d0346 0xdac257842893cb 0x107c51d8522895f 0x123c10889cb083a)) (q (w 0x231a108c7ab00b6 0x57c25285770b7a 0x2c443cb8b411ce6 0x19dc3dd8c1310e6) (w 0x159c65a441d80be 0x1b442a3841d083f 0x1eac2478211121a 0x35ac2bf42119c1a))) (q (q (w 0x15fe36a841d8626 0x25123cbc32b1615 0x65400f49e9801a 0xb96172801e832b) (w 0x7a174c2e9003d 0xcd400f42e785ce 0xcde19b801e866b 0x7a06ec0dd003d)) (q (w 0xb8c00f42eb85d6 0x38616980e085c7 0x7a069c0d3003d 0x36400f40d781ae) (w 0x37e06f801e81b3 0x7a361c6c3003d 0x66c00f46c18d82 0xb1e163801e8337))))) (q (q (q (q (w 0x7a19dc2d30675 0x67400f42c98592 0x68e0d1801e833b 0x6a20d3c1a7003d) (w 0xb4c0d641a985a6 0xb86170801e835b 0x7a47fc8ff003d 0x298c00f49b39366)) (q (w 0x2826538801e93f3 0x7a50bca81003d 0x29e400f49bf937e 0x289e53e801e9433) (w 0x7a518c2d31561 0x2b6c00f4a25944a 0x28ee55d801e946b 0x7a503ca07003d))) (q (q (w 0x2a8400f4a3f96f6 0x23f647e801e9493 0x7a049c093003d 0x31cc00f4a5b9786) (w 0x298e611801e94bb 0x7a532cc0f003d 0x32fc00f474d8e9a 0x29c6642801e94cf)) (q (w 0x7a53ccb95003d 0x1f9400f4a7d9916 0x181e303801e8fcb 0x7a540cdc9003d) (w 0x2f4c00f409b8136 0x2a565c7801e9527 0x7a43fc87f003d 0x2e4c00f4a9797c6)))) (q (q (q (w 0x5be0b7801e9543 0x7a554cad7003d 0x351400f4ab19a52 0x28a6514801e956f) (w 0x7a55dcc17003d 0x176c00f4ac19976 0x2b0e561801e8bb7 0x7a565cb75003d)) (q (w 0x25c400f46338c66 0x2b466e0801e92e3 0x7a56bcd3b003d 0x399c00f4adb97ce) (w 0x286050801e95cf 0x7a574caff003d 0x2a3400f4aeb9652 0x2bb667d801e951b))) (q (q (w 0x388a57fcb6d003d 0x3b3400f4b0385a6 0x2c2e676801e960b 0x7a589cba1003d) (w 0xda400f4925924a 0x896112801e86d3 0xca590cdb3003d 0xb4c0b4403385a6)) (q (w 0x149e169852682d3 0x270235ec6bd003d 0x256400f49c185a6 0x2c8e73a801e92b3) (w 0x7a01cc039003d 0x378400f4b279cd2 0x2cbe6bb801e9653 0x255259ace43003d)))))) (q (q (q (q (q (w 0x1d4c00f495585a6 0x2cde736801e8ea7 0x7a230c461003d 0x194c00f46b38d66) (w 0x6060c0801e8ca7 0x7a092c125003d 0x36ac00f446f88de 0x25e04b801e967b)) (q (w 0x7a063c0c7003d 0x7cc00f46918d22 0x75e16981d683e7 0x7a5a1c2d31d7d) (w 0x11d400f43db87b6 0x20e641c801e88eb 0x7a421c843003d 0xb4c23340ab8156))) (q (q (w 0x7e4f2801e85a7 0x179c360817d199d 0xa3c0f644678bc6 0x246c1f2843893cb) (w 0xf960b184d50dce 0xff62e4865b07f9 0x34d44c287190fe1 0x16242fe47198c72)) (q (w 0x2a7c53145fd8b22 0x240444e80ab1172 0x3a2c04b88c10302 0x14d422a47f19152) (w 0x1c661df87189237 0x21543f882bb02d1 0x1b8c245859282d3 0x5a43d947f18dc2)))) (q (q (q (w 0x26162b288a882d3 0x1ecc6478a951139 0x8dc44088bd16ce 0x1b8424585770daa) (w 0x16244c286d11182 0x33fa5aac8a90dc6 0x22a442a8b5515fa 0x2bf44a087d495fb)) (q (w 0x1b541898e8b1002 0x250646086e7130a 0x25044bc88150109 0x22f437086e30916) (w 0x5a441188551102 0x2a1c45489850daa 0xc4c74588c10dce 0x2562042c9850daa))) (q (q (w 0xc4c3d9818101d6 0x1f5404289dd1172 0x21544c286d506b2 0xaec40a82f69283) (w 0x13ac02d8d5a92b3 0x141c48a8021078e 0x8636a89590a16 0x25665058799084d)) (q (w 0x142c28383c71d52 0x7a21e3c18505ae 0x841e38915102a 0xd4437c87331282) (w 0x215444088bd06ae 0x5a441186d5046e 0x1b44042863f13ba 0x246a010c8a9130a))))) (q (q (q (q (w 0x8dc4bc831d102a 0xae417343c78dc6 0x13a429a86a30186 0x22f438f84550e96) (w 0x1b8c11b83131102 0xf1c18088b90d82 0x18fc01081c111da 0x1b54368808513ba)) (q (w 0x215444088bd130a 0x860b488231152 0x21606881851229 0x179a0b4c5350b25) (w 0x109c35481af14e6 0xec40be86370d02 0x2a6425c892b03d6 0xa3c02f8a7b13ca))) (q (q (w 0xa3e0ee84190cee 0xf1e0f58a4d084d 0xc4c17381810f65 0x8416388a91406) (w 0xc2405588b90d82 0x296c54840ab9152 0x2ac18487b3113a 0x18ca055c0211d16)) (q (w 0x8405588c1140a 0x2ae40088a91d16 0x179a29ac3511ab5 0x2056326869b08d2) (w 0x340c22585470afd 0x15fe0558a9101b6 0x266a2b9c57310f1 0x3b43ea491b921a)))) (q (q (q (w 0xdcc49a857e9283 0x2c7c6a5457f916e 0x34d433f8c6105fe 0x366436f86e10da6) (w 0x16242c883028cff 0x2c9c61685128607 0x2f743b9498589ea 0x144428983dd09ee)) (q (w 0x1afc2d28373126a 0x226406180ab12a2 0x29362d2857f10aa 0x2934539ca4b1171) (w 0xa7471b4a4d8f66 0x20c70284cb012a 0x28fc3038b130ad6 0x2f7459b877303e6))) (q (q (w 0x3744c582b51a06 0x24d44008a4d0d86 0x2ac3d985a506e6 0x1afc53941f38832) (w 0x2ac0f98569130a 0x16943d9857f10aa 0x4c0068de283e7 0x1edc52587be930b)) (q (w 0x234626188d0949b 0x25b627986bf12d9 0x2a8459086b7187d 0x2c4c218843b009a) (w 0x1c5e18c8716809b 0x29ce5cd8dd90df5 0x18e4320898316fd 0x29ee0b18a5a9307)))))))) (q (q (q (q (q (q (q (w 0x27824bec6e712f9 0xac1d549e181b6 0x13dc41f84311382 0x21341e888f518e2) (w 0x14a421848f59c6a 0x26143e283cb0c3a 0xc94371834f0e76 0x26423e45298aee)) (q (w 0xf2c58584cd0062 0x1fbc22b84f309f2 0x287c46844578206 0xc0c47649859a86) (w 0x22243ec88cd142a 0x10244cd86390c7e 0x19dc10f898514f2 0x218c20c85a50052))) (q (q (w 0x39e408186c90202 0x2a1e07d851b05de 0x1f6c50a85290fc1 0x3a34080851b11ba) (w 0x16542bb84f30d92 0x1baa294c57713fe 0x10ec23e85bb0d12 0x218c01580310a52)) (q (w 0x2a1c22b83cb1616 0x115e27984cd09f2 0x2a1c22b8005088d 0x21a22bc10301f6) (w 0x13342048a8b1a86 0x1baa22bc4570796 0x10ec0b380a70d1a 0x127223ec5bb0b7a)))) (q (q (q (w 0x11f426a84d702ce 0xc408c8221013e 0x14442ca85450056 0x302c1e9800d0d4e) (w 0x3a3408181011a82 0x3ec54384f30d92 0x40c17781d308ae 0x19dc052403181f6)) (q (w 0x23c4438409f8db2 0x30742de86e7027a 0x2d8442d859509aa 0x39ec46c41198062) (w 0xe6450f8a810232 0x202c43188cd09e6 0x1644158411996c2 0xb0437181c10bae))) (q (q (w 0x233446c82f50d3e 0x384512422186b2 0x2b142de88ef14aa 0x1f6c079822109aa) (w 0x2e407f80490816 0x144c2a283b109fa 0x1a943578c0b0a1e 0x165442d880b0232)) (q (w 0x218c279852f16c2 0x3aea05cc0310f0e 0x13c3ed84a306b2 0x2dc08cc77701fe) (w 0x350c42d86a50a26 0x130c50e8e8d0806 0x27d2110c03109e6 0xd6443887db02ba))))) (q (q (q (q (w 0xc442d85191822 0x13cc1e58b0b099a 0x88405c809e8563 0x34fa05cc2b1013f) (w 0x261405b84330092 0x1a9405c8ecb0812 0x13341e584f91216 0x2e9204fc4f3013e)) (q (w 0x31a43d340b98816 0x3540b683aa8443 0x5b422342b19a82 0x88222bcd4101aa) (w 0x115c0618b0b0062 0x13341e584f30172 0x3205cc09f09f2 0x2c0c09b8c0b156a))) (q (q (w 0x4de05c84f31d1a 0x1a941e5cc0b1605 0x125c05a445789e6 0xc0411986dd04ae) (w 0xaec44c8519122a 0x33d442c40b58aee 0x22943758107016a 0x135435385450226)) (q (w 0x6c605800d094a 0x4dc58185bd0b7e 0x13cc20c84571d1a 0x27c018878710c6) (w 0x1af42bb80c30172 0x2b7c23740b581fe 0xb92089cb050f9e 0x1a3405386710486)))) (q (q (q (w 0x12435a8b9f009e 0x29e26a83990816 0x59c05381130ee9 0x135460e85bd0dce) (w 0x2d42bb80b90062 0x13cc5858a790d86 0x1cf41fe4113960a 0x2cec314863b0e52)) (q (w 0x95e2c885890487 0x41c5fb8c6b0fb1 0x3b4446943fd8832 0x90c3df447d90de) (w 0x1f82121c5910b12 0x11f412187cb1da2 0x1e1c20c851b07fa 0x218412b87c88487))) (q (q (w 0xec4089824310b2 0x13cc20c851b1616 0x27c018878710c6 0x2dc0824113816a) (w 0xc405a81131382 0x44e1cc8104816b 0x16f437380a702cd 0x302c05c84d5183a)) (q (w 0x16fa053c4f30a1e 0x59e37585bb1d0a 0x10640b38a15020d 0x384082852b014e) (w 0x13cc08986a51816 0x2d405c809f0062 0x3b8c488846e814f 0x115c6058d3f0eea)))))) (q (q (q (q (q (w 0x2d401884f30d4a 0xc605b80a701fe 0x1baa089c0ff0d79 0x16fc26a8a15020e) (w 0xc408981370b7a 0x2d405b80a70b36 0x187a018c09f0832 0x34fc1d48975021a)) (q (w 0x218c27983990562 0x3546a080b90bde 0xea2053c09f02da 0x29c352850f01e6) (w 0x13cc6a080d502da 0xea2018c031013e 0x14441e9809f02da 0xc428986a50732))) (q (q (w 0x151204fc0b909e6 0x27c00b8595017a 0x144c35286a71d1a 0xc627980b90062) (w 0x27e3d388950f39 0x29e37382ab155d 0x27c7508b5d05cd 0x29842cc80f91cfa)) (q (w 0x5c07480b70a8e 0x15ac00a80fb0ad2 0x277446c409f8062 0x2fdc43040b5919a) (w 0x12414240b990b2 0xf4461f80bd8866 0x143405e410d89e6 0x44e24987d8817b)))) (q (q (q (w 0x18e409bc10710ed 0x2e40898b3b117e 0xec40bd810d0832 0x2d42798e7d0a2a) (w 0x3fc02784a30cb2 0x2f428a83d31a7e 0x3a3473e86c9021a 0x23445308599143a)) (q (w 0x151c279817b014a 0x27c018856b0ad2 0x14541e98118816b 0xc442d880b017a) (w 0x287405a84d5013e 0x1b2420185991cfa 0x1f1205cc4f31d1a 0x1e9c370835915e2))) (q (q (w 0x4140248ac50f6e 0x100c05a8c75013e 0x2e42798e8d0d92 0x10cc1e98788821b) (w 0x25f43f7411389aa 0x466005807f117e 0x13cc05e88fb0899 0x1fba05ec4031cfa)) (q (w 0x1b8408c8349014e 0x86432b84030226 0x43407f80bd0ad6 0xc404f84d50b32) (w 0x2f43f580b518ea 0x27c018810d01fe 0x1b242cc80b509aa 0x2f2086c4f31d1a))))) (q (q (q (q (w 0x348402780bd82da 0x27c018810d0cb2 0x2d4201859909aa 0x3cc05e410d8172) (w 0xc42cc80b9021a 0x2d605a84d5013e 0x1b541988a17194d 0x4c395800d0752)) (q (w 0x15a42b5809f016a 0x1552018c0310a8e 0x7d204fc4d50dce 0x1b5437086e30aa6) (w 0x2d42b386d4816b 0x34f429240b58656 0x2f636e80b99472 0x1b7c3cc83c116d5))) (q (q (w 0x22d2086c52511e6 0x277445a4113942a 0x16f4252867c8233 0x15dc31c81190a8e) (w 0x22d40ab88ad0226 0x2c1a089c5ef14d6 0x22208cc2f30d3e 0x57c19b847b044a)) (q (w 0xf54171803d144e 0x59e0d38a5b00e6 0x27ba0fac0bf0341 0x341c0fa88691766) (w 0x327c37041f58abe 0xcbc4f381e4844b 0x9a43f6424382fe 0x39f475082e884af)))) (q (q (q (w 0xac60b08a92850b 0xbce35286b505d1 0x4621ccc14d0c5d 0x28ac6d74119836e) (w 0xff62c786df161e 0x15ca0bfc17f1a31 0x189a201c445089e 0x178a227c3b916a6)) (q (w 0xf361e6864d0c2e 0x141c28584631d51 0x11be232864a88af 0x13fc2ab80ab116d) (w 0xa740af839288f7 0x262c6838934853b 0x28c14e447d913a 0x1e3c0af8ea5011e))) (q (q (w 0x1dcc1148c3f08fa 0x69c0d186bb0592 0x200417182e7124a 0x23e43580dd0d7e) (w 0xc4c36a854711fd 0x157c49a8bdc8147 0x13dc59187730daa 0xc4c06e80a30d76)) (q (w 0xdcc424408f811e 0xa762a38aac8147 0x2a4223ec4f716f1 0x50404744939582) (w 0x118446f8854892f 0x238442a449d811e 0x1272251c08f1522 0x125e24b84a3034e))))))) (q (q (q (q (q (q (w 0xae4163888b10a9 0x1b0424b831305ce 0x1dca047c08f01ba 0xb8c49281a701d6) (w 0x69c4a3449781ba 0xf744a88ab6893b 0xc4c24e8753128e 0x23c3ea80dd092e)) (q (w 0x125e16582e6811f 0xbda24ec0eb1679 0x3adc1398201035e 0xae453e88550c0e) (w 0x674360849d05d2 0x28c1b98c4285ef 0xbdc0ce849d14fa 0x1f540518cc285ef))) (q (q (w 0x29dc45b42f785ee 0x1e3c13981491182 0x3af41bc837b1756 0x13c0248947068e) (w 0xae4604404f800e 0x21540278b3d05d2 0x1b0405182f71046 0x13c0d3836c809f)) (q (w 0x13e24988550146 0x4942c18a93128d 0x57c05588b71152 0x28e047804f10d6) (w 0x12cc3688b690da9 0x16042bc85b30976 0x22f40928559029a 0x22a42e788b71102)))) (q (q (q (w 0x28c3c7808f0156 0x11ba027c04f10d6 0x8341288cb3030e 0x28e0ae8a8c811f) (w 0x6942f5824b0079 0x178463f8c70824b 0x134c1e88433080e 0x2ba20a4c5331842)) (q (w 0xeac09281490caa 0x1afc22284070bc2 0x10ec30b84330d6e 0xf44610853309a6) (w 0x10ec30684f3011a 0x14cc26983d10866 0x264019408d9842 0x26623585708067))) (q (q (w 0x13d4299808d107e 0x1a7c32f41259842 0xcc46ca82db10ca 0x209446288cb118e) (w 0x185c306803f179e 0x31c416983ad0186 0x20fc3d581251a82 0x308427a8533011a)) (q (w 0x11b4248879a824b 0x1afc30d8907086e 0x134c27a86b707a2 0x4940468c210a66) (w 0x49404c8a5c824b 0x14cc27a808d107e 0x31fc426408d9842 0x2361e8808d1412))))) (q (q (q (q (w 0x23404ccde70b65 0x129426a84d90f6a 0x185c04683d10862 0x2343da41258a8e) (w 0x1b9c1aa4149979e 0x30fc015807e834b 0x6942e1895502ca 0x185c04683d10932)) (q (w 0x1fe373887b09aa 0x1d40158955187d 0x39fc3d4402b87a2 0x5c061852100fe) (w 0x15ac01583ab187a 0x14cc0a4887b1c6a 0x49430b808d07a2 0x23401887b48057))) (q (q (w 0x15c2015cbcf0056 0x1adc03583cd10f6 0x27042938c3f1686 0xf4435f802b000e) (w 0x382015c617011a 0x144435b84f71bd6 0xf4435f802b0a1e 0x1aaa015c617011a)) (q (w 0x15c203fc013098a 0xeb42188b0b09aa 0x185c29983ab088e 0x4961e8802b1626) (w 0x1fe03f84cf1ca9 0x52656b86b711f9 0x5241e8807f0249 0x1ed203fc6170056)))) (q (q (q (w 0x151c71a808d0132 0x114c72a84d9094a 0x2c4c29986170292 0x13d41e8802b1616) (w 0x13d43cd402b80fe 0x35c69f407f89ee 0x26601587c114f2 0xdea092c57d0d15)) (q (w 0x17bc08641498ed2 0x1fc34781d717e6 0x18dc2a38e1f0b8a 0x290c36986d5059a) (w 0xe6c1988a31054e 0x2c3c40b86331322 0x1b9c4d48943146e 0x1e8c33b87e302c6))) (q (q (w 0x2064371833d1456 0x4343458824821b 0x3b43e2410d9036 0x4343718a011ce2) (w 0x3d440b410d8f46 0x205c43a86f6834b 0x2524098803101ea 0x144435f899c83af)) (q (w 0x75c3d1424b8a26 0x18c048808a83af 0x1e8c2f0816101b6 0x44426584450fc6) (w 0x28dc3e2408b82c2 0x24656e8bc5102e 0x75c411808b00da 0x154c6ea408b8f46)))))) (q (q (q (q (q (w 0xdec14386d50ace 0x2064422814b1d92 0xa9e23f881b1056 0x13243738a410219) (w 0xb4e01b81d71046 0x1b542a389e10121 0x20bc67a8827083a 0x1e8c153816305a6)) (q (w 0x75c411881b1056 0x432045c08b0efe 0xdc37389430b1e 0x1e8a048c1d71046) (w 0x1f1404585a507d2 0x75c41188451986 0x20a2048c0911032 0x16ec2cb8577142a))) (q (q (w 0x21142fd86eb0da6 0xdc0458091105e 0xa9e01b8819122e 0x1e8c4de8c6901b9) (w 0x189463e42d38186 0x144c35286a90d7e 0x288403f83e71052 0x14441d884690842)) (q (w 0x22c2fd84a505a6 0x208c153881f0122 0x196433f42d383ae 0x209c31286391cc2) (w 0x20a435286a90d7e 0x206c415824b0a26 0x33d4413424b905e 0x92c27a8e0505ef)))) (q (q (q (w 0x17ec40d882b0a22 0x75c048882f0116 0x20ac67a424b854e 0xa9e048882f1036) (w 0x1adc3d1803301b9 0x209c35f83d712f6 0x22c2fd8449054e 0xff2019c24b05a6)) (q (w 0x27b44cd87c50c7e 0x20ac0b180dd1d06 0x208c169882f1036 0x294297824b03ae) (w 0x1e8c048808b0066 0x17ec0b08c5a8067 0xa443bf82d30116 0x24441780331032))) (q (q (w 0x10c37e40338f46 0x20942a088168087 0x20ba045c7a30066 0x15f401b85af021a) (w 0x258440c8033104a 0x2f3c01988250116 0x2bba045c033104a 0x2d9c37c8b830fee)) (q (w 0x192c2dc87630eca 0x2f3c41240918d9e 0x157c49f410d8066 0x34120ebc033104a) (w 0x2474077877f03e2 0x157c0eb8037103e 0x208c019882501ba 0xce3d1810d0116))))) (q (q (q (q (w 0x37fa01bc045037d 0x1344498408b862a 0x58c69885bf148e 0x8dc048410d8dce) (w 0x155c3688b6505fe 0x1b52048c6e3194a 0x12d44e241bf9b62 0x2084502803883af)) (q (w 0xbb44a4424b8066 0xcc39787a3034a 0x1d6407d8b9c834b 0x35a4468883b106a) (w 0x1b1430685cd16c2 0x372c5e542918812 0x2094204860d0b9a 0x1b82148c1a50522))) (q (q (w 0x274427042a79ce2 0x1fec40b8cef1246 0x8dc40d882b049e 0x20842ab86d1194a) (w 0x180470c81af0066 0x327a169c24b0b9a 0xb4c32c86e10372 0x329411b824b102e)) (q (w 0x155c2bc85810da2 0x1b140d2881b1056 0xcc4108291103e 0xb4e254867c8373) (w 0xcc4108637145d 0x12e402b8e26862b 0x99c4178421084a 0x207c0ea8d1b04ba)))) (q (q (q (w 0x17fc1f386011ada 0xec5a88ddf01f6 0x178c2f283b1006a 0x17fc0198291062a) (w 0xd636285cd1ada 0xd412eca050d81 0x208201ac0331042 0x1cb212ec03304ba)) (q (w 0x3e45a842678066 0x104431b85e30bca 0x20ac4178ce50cfe 0x1f1436285cd1036) (w 0x205c32c86e106b2 0x31b42e043158066 0xc5433686e7056a 0xcf41ac88191b8a))) (q (q (w 0x15dc3f186e1054e 0x6e44128291034a 0x205c12e80350cb2 0x28ba01ac2670072) (w 0xcc410881b121a 0xd6417a8e930582 0x20bc0d285890b22 0x92c40b80350c16)) (q (w 0xb0c3514035932a 0x1cf420041b989d6 0x206c486893a8497 0x15e42c088290cb6) (w 0x1dfc72887a284bb 0x2432133c4a50972 0x206c415867f1036 0x15dc13342918cb6))))))))) (q (q (q (q (q (q (q (q (w 0xe4a153c1a504cf 0xc4c1ba88191b8a 0x19f41398231037e 0x1b8419e82a70d02) (w 0x206c41582910b12 0x69412e88250cb6 0xcc41080351052 0x19f431b846684bb)) (q (w 0x12a41d8869f0b8e 0x188c12e8d9b1672 0x196c33b8419034a 0x1f1212ec0351052) (w 0xd441a988170202 0x12d44e542918b96 0xa9c1338824854f 0x69401a829104ba))) (q (q (w 0xd4148825d1396 0x99e0808e7084bb 0x434148c565127d 0x208412e882f0f46) (w 0x4a4256410d8066 0xfcc11b821316ce 0x155c65287510da2 0xfea153c5790b02)) (q (w 0xc565b3895d0916 0x974153810d1049 0xcc410881b1056 0xd441481a50b9e) (w 0xcc2b28820821b 0x205c07a87a284bb 0xe9c34042a786ae 0x37144fa84a5068f)))) (q (q (q (w 0x1f14412833d1032 0x110a133c7c504ce 0x99c1aac5890b22 0xa9c38e871f1706) (w 0x196c6cc88ed05fe 0x8dc189881b1056 0x2112133c6d10daa 0x1b54133882f001e)) (q (w 0x43440f81a504ba 0x20844d580351052 0x232441440358066 0x20ac33b844112ba) (w 0x300a086c6370b9e 0xd644ca41a59192 0x6944148039102e 0xecc22a810d105e))) (q (q (w 0x142c34e84e90762 0x1b54199831f1426 0x173c40d882b0da2 0x18441180350a8e) (w 0x208440f8a050d82 0x69c041410d8066 0x58c48e811117ba 0x2814189884505c6)) (q (w 0x208c08687a30186 0x1b54019882100c2 0x1b82086c0350a8e 0x15bc01a41a58cce) (w 0x436086825d8066 0x972133cb1f062d 0x26c4175425d8b4a 0xcc0308820854f))))) (q (q (q (q (w 0x21144a8803485ff 0x58c5028652806b 0xcc4108035135e 0x97441282ff1046) (w 0x92a01ac7a3021a 0x282c210410d8e52 0xa44410424b8f32 0x2a52007c00f0066)) (q (w 0x207c12ec565140a 0x208401a8827001e 0xd417b400f8066 0x3c417882b1036) (w 0xce10d8394801f 0xd634e86dd11c5 0xb8a148c0cf0f61 0x25411442f78336))) (q (q (w 0x1c7204ac445177a 0xbfe177878714e6 0x1a840da85891165 0xc5e17a82f905da) (w 0x146438783451c99 0xe15d80031386 0x3746f488870a21 0x33744bc436d88c2)) (q (w 0x1a94147437586ae 0x342a147c1dd1c7e 0x28546cc83fb069a 0xe9e4c9865b11da) (w 0x1ee401c8cf50f6d 0x1ea43dd87ab074e 0x13e47418ca6879b 0xfa43d287ae87d3)))) (q (q (q (w 0x1b2c3bc84db02b6 0x3f423f800f0d7a 0x1ed43a18d0b15ce 0x159c19e83431b46) (w 0x1b541ff855f0aa6 0x1efc3dd87ab0656 0x29d403087b10bde 0x28043ce80390f6e)) (q (w 0xcac2b143e98f52 0x32221f4c7a907d2 0x154c3da8dd302b6 0x151c3d584d90abe) (w 0x154c5a78eec87f7 0x19141fd87790296 0xcac36a86d30ac6 0x17246c78a010f3a))) (q (q (w 0x1eec3d5802b0f6e 0xa521fdc7b90f52 0x2a6c392842703c6 0x162c18a8c330982) (w 0x78e1f782311ba6 0x7de3a384c103ed 0x282c332858b0919 0xde453a8da287fb)) (q (w 0x5240a581e303ee 0x3ae42af83fd0e86 0xcac36a86d30ac6 0xfec3d783ef08be) (w 0x1ea43dd87ab09fe 0x2f5c1f487b90f7e 0x25442884149879a 0x2aa4656802f0662)))))) (q (q (q (q (q (w 0x1e841af8913032e 0x16ec4028696832f 0x34e46b28b0a83c7 0x329c2f783b10ad2) (w 0x134426484150846 0x1d0c3b781e3094a 0x1c2c3bc89670962 0x33d432c87bf1486)) (q (w 0xf9c0cb800f0dc2 0x15dc2c885891cee 0x40c17d878914a2 0x13cc01887af01f6) (w 0x1eec3d087ab0d92 0xd943ce835f067a 0x29b43d941978f6e 0xd943ce833d032e))) (q (q (w 0x65c4f187b4832f 0x65e1b2879d067a 0x1b9c0f1ccf50f7d 0x1eec3d589e30f6a) (w 0x1e7419e81970f6e 0xf74043419786ca 0x13cc50e8e7714ae 0x1b8c2bb858f0f66)) (q (w 0xbee36386bf0f42 0x193c3058ebb0d25 0x1ed417d86e71486 0x39da17dc7a113c6) (w 0x132436484f31d0e 0x15dc2c786970f66 0xac37086e30cb2 0x1e843738a430c9e)))) (q (q (q (w 0xf3447687be879b 0x1e740cb82fb0f72 0xd7c3d0870906ca 0x2f3c3da42fb867a) (w 0x65c1b482fb06bf 0x75c3d741978f42 0x28141b442fb8f62 0xf360cb87b10f42)) (q (w 0xfa633b825d0051 0x1ec21fdc44f106d 0x1eec3d581e307d2 0x28cc3da41e38f6e) (w 0x65c3d883cd03c6 0x1ea20cbc3650f3a 0x5220f1c19712fe 0x4bc05a829513b6))) (q (q (w 0x16a439281410296 0xde42328c3316ce 0x14c45c3837b0da6 0x199c50d866503c6) (w 0x1eec3d586e30dc2 0x78e0cb87a9067a 0xf363dd87ab13a5 0x65c19e81e30f52)) (q (w 0xe411e87b683c7 0x196c33185df0f72 0x78c37186e10916 0x1ea419e87bb0f56) (w 0x2b2c00741e3832e 0x108400e8042847b 0x8b40b5401d8852 0x22644b780cb024e))))) (q (q (q (q (w 0xaec36a8b4b06ea 0x19459a40438662 0x177a032c60f0616 0x2d2c716416b8692) (w 0x155c429430b86ae 0x214c030885487d3 0x101e0b18cde8803 0x251a208c04f0f65)) (q (w 0x105606e8111166e 0x2b2220ec5810955 0x5340f28af9163e 0x3aa44da86a308ba) (w 0x21543c7800f083a 0x17442ea80c7012e 0x1f5446081a1046e 0xf3c36a89dd0da2))) (q (q (w 0xefc23d88bd0f56 0x22e441c83c30bb6 0xc4c4c54097809e 0x25c45480c78daa) (w 0x21fa04bc55f09c6 0x28ec0848a9702de 0x10545ee8b370262 0x15fc0c080211a06)) (q (w 0x13c04b88b7126a 0xc46d6402186e6 0x232a027c4f311fa 0xd6436881ef0c72) (w 0x215c4618b7d09be 0x1ef4481815f0716 0x29940888d0301ea 0x2de400389730fce)))) (q (q (q (w 0x151c27980dd0d86 0x13c3f28a1708e2 0x3a41d4404f8042 0x13a04bca1715fe) (w 0x285c079809707ba 0x16244ad404f8042 0x5be31c86450b22 0x3640c0ca9f05c5)) (q (w 0x6dc0d8816e83df 0x316436882ed0dc2 0x3c1ac88c3118e 0x7bc0cd87ab0aca) (w 0x3d442b80ef0fae 0x824007416f9156 0x5bc0d3818083df 0x27e20b7c8ab01b2))) (q (q (w 0x5bc0104181953e 0xa0c3fc416f809e 0x1e343e9885306b2 0x3bc02b81811162) (w 0xac400780f50222 0x3640b7840702c6 0x5be02780210036 0x20c2a38b5d1231)) (q (w 0x1b8c2bb8ce70b7e 0x24620c0c6e702c6 0x82669f86e7153e 0x15943ba84eb062d) (w 0x30c4a280f51426 0x1b8c37081110916 0x2a7c1cb833d0302 0x1b9c3aa8209001e))))))) (q (q (q (q (q (q (w 0x3a43af84191a7e 0x2a743ba418182c6 0x1d740d08c05013e 0x34fc10f86e70302) (w 0x5bc6d6816301d2 0x3be2027c021009e 0x674007416f99fe 0x84079804e8303)) (q (w 0x82647487d2809f 0x27e2141c8e91289 0x1f4218bc2831832 0x821c5c77b1a0e) (w 0x1f3a18bc04f062e 0x2d74171439791d2 0x34c16582e8880f 0xc4c36082e6882b))) (q (q (w 0xb2c2ed86d510b2 0x1dd41f4885301a6 0x1e0a1f4c851012e 0x21441f4806d1a0e) (w 0x1f221f4c0f301ea 0x214c077841d879e 0x1a403980970f56 0x8418b83e901ea)) (q (w 0x3d40104069809e 0xc5e19b8690812f 0x3ad453c83cf10a5 0x1eac3e480e901e6) (w 0x2d4421943e981de 0xa1607980e9050a 0x108e45781330fb5 0xf9c2d984a50509)))) (q (q (q (w 0x1eac21181b711ce 0x2cc452d813d01de 0x29e42af800f01b2 0x2a8c1be88ac850b) (w 0x1e4c2d9437d8f1a 0x16941c4837d1632 0xa141f4437d801e 0x13c0108069012e)) (q (w 0x296c2af813d139a 0x39242194285809e 0xeac1d4855f0286 0x1a43e18285128a) (w 0x8407980e9009e 0x1d5c2068d3e850b 0x2e742508a268713 0xdf21f4c4090d8a))) (q (q (w 0x4f40af83e90c22 0x29e40b38a5b0abe 0x3cc142838901b2 0x1a404b841901d2) (w 0x1f3a04bc021009e 0x1dd40808167879e 0x3cc06980d90f56 0x3aa2142c04f0042)) (q (w 0x18a41bec7ab0b56 0x1b5411b850b08c6 0xa1402786d10a0e 0xa16027855f0186) (w 0x8414280f30e99 0xfa607a8852850b 0x4f407a8b570f91 0x108e07781110abe))))) (q (q (q (q (w 0x4860798c190241 0x4f40af8b8d0b65 0x48407782088863 0x69c20341218846) (w 0x101c09987d8880f 0x2cc43d585db072e 0x4cc3e843978aae 0x3bc07480f3072e)) (q (w 0x4842ab8b310f56 0x9c64e382708267 0x4cc07780f50839 0x1a404b82850242) (w 0x1a602780210f56 0x1f8204bca330fb1 0x20243e841219012 0x66c4938b988267))) (q (q (w 0x187452c89371586 0xa1620c80e900fa 0xe5e06c8c1905ed 0x17d458d83331459) (w 0x33cc46684e90766 0x101e54a85070a16 0x19143338ecf0d61 0x1b4458d83331446)) (q (w 0x101c45688af0862 0x101e2af8b310f56 0x1ab401f89b912d1 0x1d74283850b077e) (w 0x101c48f88a11146 0xc4c17180c301a6 0x18640d78b310daa 0xaac49b82010c26)))) (q (q (q (w 0x157c0108285072e 0x13c2d280690136 0x25e54a8096872f 0x4cc04b820907d1) (w 0x157c36a831316c6 0x5d40ca819d012f 0x26c14282ab072e 0x13c03480210b4a)) (q (w 0x6765ab838a8267 0xaac1718195012d 0x542d2809b050a 0x25a104c0d3140e) (w 0x1d7a04bc209066e 0x281c04b416782ce 0x169404d82850556 0x1d746838018812f))) (q (q (w 0x34c00a80968413 0x169404d82850412 0x1c40338021009e 0x25e034813300ee) (w 0x16ca099c2f70b61 0x1424154855f03e2 0x16943748913066a 0x826154827102f6)) (q (w 0xe7409e815f0339 0x5ec36a83130a12 0x1694374855f0412 0x42c5ae8132833b) (w 0x157c0ce80e90ca6 0x13c0108069012e 0x13e0338d3e8043 0x1ba034c0d3092d)))))) (q (q (q (q (q (w 0x30ea037cb1d1636 0xb2c4c5809797ba 0x2d8c0aa83170042 0x25c56d82e302ea) (w 0xb8c01081551602 0x1acc1558b62812f 0x4ce1718175032a 0x2d8c1648a430ce5)) (q (w 0x25c36081a305ce 0x4cc171817502aa 0x18465b88aa812f 0x1b045808393067a) (w 0x55404b892500d2 0x1a609982e30042 0x1a404bc9f90221 0x277c45a406982aa))) (q (q (w 0x4ce03088ab115a 0x6764618ef10fb1 0x27742a38ed70a2d 0x227c2ba80a08413) (w 0x1844f288ab00be 0x286010817d03ba 0x22ac2af81f10b59 0x1e2c4cc87d084e3)) (q (w 0x7c40ce8bd1011a 0x9c603082710412 0x482050c0a10f21 0x672090c8cb0abe) (w 0x1b0c56d86bb0412 0x484171817d0266 0x344c42b41338042 0x2842be8270833b)))) (q (q (q (w 0x1aec164892f02be 0x298c0d182e7001e 0x1ba409081330d82 0x286171817d0042) (w 0x1002090c81310a5 0x4ce28d80611026 0x3c424042098042 0x6ac10d839284e3)) (q (w 0xb9c07386c11602 0x4440168a3b1a7e 0xb8c010851b17ba 0x822142c0a102c6) (w 0x19c681431795b6 0x9c418b82cb1a7e 0x286050828505ee 0x18400f42718d66))) (q (q (w 0x1b040108adb0356 0x7e13882e305ce 0x18445a88b113b1 0x55404b801e84e3) (w 0xb469f401f8142 0x7c1658bdd0222 0x7e17180a102aa 0x4ca04bc1670f59)) (q (w 0x262c5ee809701ce 0xb403480210f56 0x672034c11105c6 0x55409e851b154e) (w 0x286163802100d2 0x1843c681f51265 0x39c04b82f7001e 0x28456d813301e2))))) (q (q (q (q (w 0x55409e87ab06e6 0x1a6010806902be 0x8204bc19d0041 0xb2418b40a180c2) (w 0x1b9c31980a3125e 0x5d400f806902c6 0x100c2d1401f85c6 0x8428d81091492)) (q (w 0x1b9c68e8c8f02c6 0x28c57f838680d3 0x1a6010851b00d2 0x34fc52484790411) (w 0x24045ee8a7b00d2 0x132c71b406982c6 0x6ac28a8c451c0a 0xac45938a7105c2))) (q (q (w 0x184090802082cf 0xa944df826b02ce 0x28ec00a80c1056a 0xcdc010851b0212) (w 0x58c5ee801f066a 0xabc09c839a8183 0x58c06084750e16 0x2cdc5ee80828183)) (q (w 0x824041c1631a06 0x9c209cc0690182 0x28c45a84b9051e 0x1843fe878d1136) (w 0x1eac06080830272 0x306010800f00d2 0x4e63698e9b0da9 0x1844588853116a)))) (q (q (q (w 0xc4c01087ab0106 0x1a406086e7003e 0x59e37384748107 0x31242db80950149) (w 0x1b40318843146a 0x4843618d03164e 0x5ec041816700c2 0x84060838d0dce)) (q (w 0x58c00f8335066e 0x2cdc027406380d2 0x257a027cd0310fe 0x1b4c032890d14d6) (w 0x1b5424788ad0aa6 0x22c442988b519ea 0x13c030817b1136 0x1b9c0bd82b5049e))) (q (q (w 0xcdc18980210f56 0x13e0318069003e 0x196084887f0265 0x146c0ba81f91346) (w 0x31bc15a4083866e 0x146c03240959512 0x2bfc47b40658042 0xe6c032813106c2)) (q (w 0x2cbc041809503fe 0xcdc0108bdd0222 0x18c02780a102c6 0x1ff2027c01f00d2) (w 0x16343eb406395fe 0x4fc3c840658af6 0x215a034c1f10fae 0x1eac60c88c70272)))))))) (q (q (q (q (q (q (w 0x7c02783130042 0x25c19e8d4e8107 0x146c0318093137e 0x24e0af804f0042) (w 0x24e0498a9f003d 0xe6c14f81251195 0x28403182b506c2 0xcdc01087ab02aa)) (q (w 0x20e041804f003e 0x256455802b113d 0x1a404b84850041 0x1a602780930106) (w 0xc4c4a6804f012d 0x306400f4083803e 0x25e52d84788127 0x369c08c80350bed))) (q (q (w 0x151c719889f07de 0xc4c46281b70daa 0x7c01088030106 0x24c42b809b001e) (w 0x282c5724035809e 0x358c0fb40a58b16 0x327c3238231046a 0x13fc052895b0dc2)) (q (w 0x5c417881e48183 0x327c3238231046a 0x256c36f86e10a3a 0x154c2b380c10f32) (w 0x30636a86d30a8e 0x3ac5248a5b0f59 0x231c0604109913e 0xd42f78109199a)))) (q (q (q (w 0x1eac361809b001e 0x20c034838f0626 0xad4127802110ae 0x13c049801f1006) (w 0xd450188aa806b 0x7c189804f0126 0x24c60f8020806b 0x1c9c0768064809f)) (q (w 0x1eac7258ae50e66 0x13c01086c309fe 0x265c44f4065806a 0xc4c52588c3011a) (w 0xad43be88c50042 0xd4163804f15fe 0x1a600f80931196 0xcdc3848e1514cd))) (q (q (w 0xb1c00f804f15fe 0xec26e8083806a 0x26c2308abb1186 0xad43be88c507de) (w 0xb1c00f804f15fe 0xd403486770342 0x6bc041403b8042 0x109411883b103ce)) (q (w 0x1304369805f16ce 0x151c2a980a500ca 0xec2e786d508be 0x1eac46388c507de) (w 0x5f400786c30626 0xad43be809b08c2 0xb1c00f804f15fe 0xd403486770342))))) (q (q (q (q (w 0x7c189894d0042 0x34fc59b8d028077 0x18c31980e701e2 0xd40b1802100c2) (w 0x163c50a404f8076 0x3b402787d300cb 0x22d40108061006a 0x18cc3be804f115e)) (q (w 0x58c0308063056a 0x7c01a82c70076 0x19c007401f8042 0x840758812806b) (w 0x3743a680f110a6 0x327a00fc0a1003e 0x23442840218b16 0xcc431a403b90b2))) (q (q (w 0x18e102800e809f 0xe22033c1af12f1 0x33a2034c51b01d2 0x18dc3698cb305ae) (w 0x1e1c1f788c517da 0x230c0be88c705de 0x14d44bc4083830e 0x24e399845b03c2)) (q (w 0x230c35f80830a45 0x353204dc8ab030e 0xbbc3c380a184da 0x29615d8b0d118e) (w 0x1afc37780830125 0x61c04d88c309de 0x22ac58680a5030a 0x231c177878700c2)))) (q (q (q (w 0x122c5b540838576 0x26e37188bf0127 0x1e72052c3dd1039 0x34c57b40c18282) (w 0x1b43bd40d381b2 0x39c0a087cf0296 0x36609e8bdd0222 0x36406e80e301a5)) (q (w 0x1e3c030878c81a7 0x34e07680d281b3 0xdcc08081490f65 0x3a62069c0d30182) (w 0x170409d854706ee 0x1f4a071c13d094a 0x10343e14109845e 0x146c08cc3a91a7e))) (q (q (w 0x377c3428ede8243 0x1b14541860108a2 0x143e186e702c6 0x2d441d78d3f0f42) (w 0x1f0a099c3a902ee 0x34fc09981398c16 0x34c43c441338752 0x142b58d3f0dce)) (q (w 0x37f41f183e10752 0x1712090c1210266 0x169400284350dce 0x11a42388775146e) (w 0x34fc1d481210ee6 0x5e464b87c28267 0x4cc00283c502ee 0x4ce1d481210ee6)))))) (q (q (q (q (q (w 0x24e43428cc70f85 0xf841d48177075e 0x4e469f813309aa 0xea469f84d507c2) (w 0x4e469f413b8266 0x180c395413f8752 0x58c2e285c308a2 0x5dc09f87a10f86)) (q (w 0x4ec69f86e70752 0x203400f87a08277 0x29c00780290eea 0x1d6c1f086570832) (w 0x1d5410f8d3f0276 0x1409983a90432 0x4843b98c3b0752 0x46608c83e2814f))) (q (q (w 0x29c3d683b109cd 0x2a2208cc1190ebe 0x4863e180050c26 0x4840078331106d) (w 0x2bfc1d8875b1a7e 0x4661d487a10232 0x1b4431b8bed0f85 0xcc465241338aae)) (q (w 0x34fc3af81330d82 0x46405387ad16a2 0x2cc00e41338752 0x129c16a844302e2) (w 0x1b44369855b0a96 0x2bfc76f853d0c6e 0x173c3d0816d0f86 0xe7c3aa821f1a7e)))) (q (q (q (w 0x14cc3ae8b510762 0x46405387ad0266 0x1cfc76d401d8752 0x1d1c21484211d5e) (w 0x156c2a584a71246 0x14f431b86d11966 0x2bfc76f800f0a86 0x1e840b687c30242)) (q (w 0x1d5410f8d3f003a 0x1d745a883b1073e 0x4641d481330a66 0x3a00ec0a70f5a) (w 0x135446840a78c3a 0x4660ad8de48167 0x35c2090c0310f99 0x18a44ae4133858e))) (q (q (w 0x4fe00f8ad08277 0x2d9a0a4c62b12b5 0x198c420415b8c52 0x59e314898282bf) (w 0x381a0b6c3f507f9 0x8c413e4179830a 0x68621f82b682f7 0x3a0d5c51f0e75)) (q (w 0xa8c00741e18542 0x6560ca800e83cf 0x3a0f8c299001d 0xaac00741f58552) (w 0x7fe30c800e83f3 0x3a102c60f001d 0x184c00742098c36 0x8d630a800e8433))))) (q (q (w 0x3a135c2ad001d 0x1dc00742718536 0x1ee03d800e80ef 0x3a03ec07d001d) (w 0x1ac007407180e2 0x66e0cd800e80d7 0x3a0e2c1c5001d 0x72400741c7838e)) (q (w 0x73e0e7800e8393 0x3a0e6c1cd001d 0x67c00741998332 0x1d603a800e833f) (w 0x3a0e5c1cb001d 0x2038406 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,262474118335225248024327684115),(2,1573027),(6,119860593524869),(7,1376296),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(14,108311694327940),(15,12953264180),(16,2150170653798582304298481154973740),(20,1013416031312281672),(21,132506520821961),(24,123709488275657),(25,77378373745325516384477342),(26,84121834545192),(27,262464748901864310168371920935),(28,127008962437172),(29,7859132714651801419830),(33,3911160139876737130514),(38,4868352778273491740967050589519924),(39,7248551989),(41,936859236566106247),(48,712789),(49,1044926384022028328),(50,62129319895071),(51,91813382119477),(52,69823399088004176815374468),(53,110510113611816),(55,2292174756309397353416185234898948),(56,84121834528808),(58,110510113595432),(59,84122371432488),(61,110510650499112),(62,110511187370024),(63,117112150016204),(65,596754802323618427190842400809),(66,382836208453361669),(67,131955825238148),(69,35738087759892),(70,125908377215129),(71,13429734139950069620777),(72,277330609023930684839050158146),(73,33854018585813373099032620),(74,8892362090994417172552),(75,8855342466877288030260),(76,8449577176790337634356),(77,277329398806681339270026084396),(78,279807395686176675921849172014),(79,8892344071655152689311),(80,262463237633904826038840754182),(81,8892344059557907259444),(82,8449568142649491234876),(83,132506789158952),(85,1013427578131193942),(87,252559717282696764445979361284),(88,71335183677961896652873934),(89,123709689569481),(90,262474421710517902988297093150),(92,1044962113451909175),(93,5704704053),(94,8560329642743888863287),(95,508960090381090833),(96,86871619674145),(99,959354691828547636),(103,83568588398613),(105,100609676443681),(107,117107988783156),(108,117661972430864),(110,117108257234996),(111,117107988668468),(112,684629066775560245),(113,77379554490030681598992417),(131,131954348261448),(132,64078898088137530930643009),(134,17614339972784909714679224528248799298),(135,62127776047145),(137,594280135930690249526281560148),(138,279256166205636639),(140,1013430876330254481),(141,77379554427031422361690272),(142,9002970490143639003189),(143,423388398456643617),(144,74357424422003927749927046),(146,6510272578),(151,51131653275669),(153,74356059173765447081541684),(155,131948912115776),(156,132506789388451),(157,33853944789819433645621292),(159,7416311780993061617716),(163,532511),(164,277332120254960645426268094510),(168,508960088569397265),(172,508960090515800137),(173,277331515718263861816842534956),(175,4169464120146420842554),(179,34156176055558711644823556),(180,17614218290706688381977924330357768212),(181,459403450238033973),(182,6912925775),(183,18611342124020509854078448249426264108),(184,252569994480491213132006965298),(185,884801),(188,262460819782265594581468094482),(189,18112881625602677411431079099828224049),(191,490921499461754888),(192,125905154768936),(193,463926290647719977),(196,454889953395261445),(199,10773132750418941878276),(200,10773348923201055662084),(201,10773348927599370608644),(202,95118829191208),(203,106115691372696),(204,125905692565544),(205,90718635196456),(206,1008906382693105751),(207,125905155432488),(208,33853834118370438926540844),(209,125905692565556),(210,6912720943),(211,125905155432500),(212,774711505958502453),(213,959326101036245033),(214,1026915284114505781),(220,53881774465043),(221,56628540219439),(223,262468980880156775211914870828),(224,7583809583),(225,10847144912193109417990),(226,100617059360808),(227,96218475716648),(228,127005338427432),(229,100616522227752),(230,127005875298344),(231,127004801294376),(233,968354193227153462),(234,819750800968704134),(235,508960090515742793),(236,1035923583082487942),(237,1035927981531652233),(239,292768064330965033),(240,106114751766568),(241,12819292312),(243,132503030833192),(247,1044931881580167208),(248,106114751782952),(249,68009973429043295026749500),(250,106114751537192),(251,1248986027458586655322505057374892405438300176),(252,132504104607784),(253,14647097636781151133702),(254,4362469407),(255,132506789388328),(257,1044931881714614312),(258,128108608659496),(260,128108474212392),(264,4169356013962006962185),(265,32039928803546089866297350),(266,1769972931565568044),(268,132506789404712),(269,105015575683230),(270,35738289045525),(271,80273342496881),(272,100065759109140),(273,463906499438485545),(274,272378848497768703975462723628),(275,35737685008401),(276,102266259734690),(278,32989308706842),(279,477434891244937247),(282,128108608430120),(286,1031427681042202664),(287,8560320682279919001733),(289,29140078370854),(293,5302198340),(294,14362542165),(296,3959857188),(297,240188176235980160128348815392),(299,8855477612803018834121),(301,4169459614897324703799),(302,6778691657),(303,105016045478050),(304,14228324417),(305,131957436039345),(306,3911092585882997678111),(307,1819512527936528433),(308,8855513641600037798089),(309,132503030603816),(310,247725470450524196),(311,131402243891334),(312,132503030849576),(315,14610298719827592028177),(319,56629010030633),(321,968358041383346231),(324,62126769553453),(328,116558433525781),(329,2292184664060767528668248936874000),(331,277330607695589446404865884176),(334,1153045206041075745),(339,604171565252566992884712636468),(345,436900846203306001),(346,869298643609600052),(354,4564086920332895758612042070876214),(355,12282388532),(356,12550823988),(357,12013690932),(359,75566940623001156706558099),(360,74357940935334443680751763),(361,508967238280798281),(369,103365100077108),(370,1098981675118133300),(371,1098981675118002228),(372,1098976176620339252),(373,9002857882567748780084),(374,6308683807),(377,135800693096500),(381,7822320290748791791710),(383,17613751703668870946134825588492484612),(384,4094124087),(385,2292174757518692198000776842829855),(388,117661971955765),(389,1819512527802261557),(390,118210386387008),(391,105565397893184),(392,118209782005892),(394,152464613262206035820603251584587484479532),(403,35737148137504),(411,106115557072948),(413,103916332482613),(419,58337681405918565769265232),(426,15053020597939398524959),(430,262462633466165444101101944862),(431,15033630773),(435,60480052568134),(436,8449478085502699847732),(437,630853),(438,8117526759769019457588),(439,454896551270432809),(440,860291444891828382),(442,3691421743),(446,262472608174210034201818226732),(449,14363033752),(450,8892402629996791210129),(456,14429905028),(460,6510190609),(463,80273342496835),(464,262473514794756239832910438404),(465,34156065568772145860386820),(466,2150183033198864486649485104529412),(467,4169441598849547780161),(469,896305396087570564),(470,950348591616016516),(471,124804368744580),(474,55530505183240),(475,4095641102958794825772),(478,454903698095767557),(479,6778691661),(480,3557179437),(483,4990062091780815136696132941717512),(484,11953940565911115702276),(485,73752592523266991412387893),(486,684608722857107518),(487,53332018741279),(492,1013427027905290373),(493,1085494519158644788),(495,954875284611965060),(498,72846082571946966780158088),(501,508963389319012425),(507,391853303446970375),(508,2150170653798176453410861072367660),(509,30528513220562077035601956),(511,33853834118356693554806844),(512,117661972742198),(520,125908443381812),(521,963883583378350214),(522,1098968479300739124),(523,981902380739707084),(525,7583834167),(527,279806488844215494362154876974),(533,53881908666387),(534,35737685065759),(535,959354691828908165),(538,106113677393950),(542,508966136890007593),(544,9003096605238333579460),(545,15053020595190753755202),(547,923326993851793540),(549,990909026278645893),(550,932334193106534532),(553,986377388634980484),(554,2211045120312826823437385816555564),(555,2211045117894790725774589156491284),(559,5167980614),(560,959367336950964276),(571,262471700446706041967331344414),(572,131952066896004),(574,73752887671166672938623108),(578,6510272544),(579,495452588758982663),(583,62128246087753),(599,62127574949896),(600,55530505183249),(603,262472608248019525745343127605),(606,126458200227942),(607,56628540227631),(608,2271892347914856037619194541916176),(611,8560329695528098078856),(626,6174498869),(632,62126769537079),(640,508962288934920245),(648,120960574849172),(652,4161200181),(662,1085494519158989007),(667,1248992834102967777765065237997098198181986348),(670,53331616145476),(671,1130535463906132167),(673,3557138452),(676,7858979563675088027685),(678,123314344747336098625716290),(680,454899300049502253),(686,53331481927712),(689,4362567727),(694,807167736395659413863899660294),(703,7896075758891352981590),(713,2150173131189928875084353894891550),(719,69219231389185426411004063),(730,1153045214363517088),(732,53332488609865),(745,490947890223923237),(749,454916894383218740),(751,459403450238091317),(755,1062977070777794724),(758,144296340263207871467024375518977994047492),(764,56629546967087),(766,32040039443471537736613919),(772,131955824992388),(784,689123316526932018),(790,74357793388417197140197542),(792,70126220946838673094656133),(793,72846082535909921343668276),(798,6912983119),(801,8032114009534794968867087099314217),(808,118209782153246),(809,8855405539812126695476),(810,131957301805228),(820,13503521126143398363182),(826,131407076245678),(831,508967238281019458),(835,116561117970485),(844,1941564),(854,6913007695),(862,117107988676660),(864,16443547700),(865,16443416628),(869,4362412049),(870,8302021238599640670361),(875,7248552027),(877,47832446869511),(882,116560446799925),(888,116558232887380),(889,9445746392767196111008),(890,1787965337157812228),(892,1751958533056086060),(893,1823994134176776196),(894,1842008532686258180),(895,954863736585224276),(896,385063),(898,3219749),(899,3252517),(900,869299743725289634),(902,77380144857964065150337196),(904,3252519),(906,148380227775886278737626202559101935091718),(907,1842030526073380910),(908,4169441597749901934645),(909,1783483730447679532),(910,1819512527466643500),(911,1842030525603495980),(913,60480052453449),(915,14352044320389790793794),(920,436884901674164241),(922,3252549),(923,3318085),(924,73753330478608783041462468),(925,959322249994084393),(927,3252551),(928,262469585269297623928708382764),(929,14942340130748496445506),(930,14942268070955837972498),(931,14610298737421724516418),(932,218259904036963),(933,224307217989731),(934,689132665597231156),(937,116009483796532),(938,80273342496875),(941,1026900988382969956),(942,900800198816596040),(943,954843394345042004),(944,864771401797632064),(947,8275500448898905409603325349347372),(950,8892375595753301155976),(953,963850593599782998),(954,819735405523927094),(955,1035908187637710950),(960,633898146455049152787792527496),(963,1491011),(964,83572682702980),(971,981897982156210237),(972,647239),(975,74357830281905344559308966),(978,1248986027790853082019468450396004236040454188),(981,67),(982,1008886589873487968),(993,1884323),(995,40546139672627045694669582568007467156),(999,711649014467035166),(1007,6107603004),(1010,990910129816936500),(1012,51682885574663),(1014,1071983720276877513),(1016,262472305868972654000351985694),(1017,4169419061608212504597),(1018,864791744037814336),(1020,3910988997042844803076),(1023,604184865318429938479321612437),(1027,7932789082711437377589),(1028,6510313503),(1031,68010305569533958764396599),(1032,56631359103049),(1034,77380144830940816575168676),(1046,6778486829),(1048,32038563600349103835463684),(1049,35737819324457),(1050,74357498236005668173193351),(1051,454900949786730537),(1052,454916894383177780),(1054,62126769553449),(1059,727939572700690847966047551493),(1060,117660629778493),(1063,8892371098750474723463),(1071,1002757728983297929059017834500),(1073,1031445275377049801),(1084,1153045214430617760),(1089,17614339910879444347209587409404887046),(1091,887309742778818692),(1094,35738154885168),(1095,8560329705974398378119),(1096,77380144857964065150599372),(1097,8855301951524280041616),(1098,3691421727),(1099,16106971203),(1100,32989040254996),(1119,7382507575),(1124,56631426015279),(1131,6107603012),(1138,6308946005),(1139,56629546901542),(1140,6510010399),(1141,1071984270166614182),(1142,7584145470),(1145,6308945971),(1146,4706086072595375122614221798572085),(1148,55531444805705),(1151,990909030103982132),(1153,869283249036984350),(1154,12885778485),(1156,1040457422434017446),(1158,34156176199688194714189870),(1159,56630956449865),(1160,6308765751),(1162,30240126828564),(1165,34155475169363600616103982),(1168,574473699359210129509103747205),(1169,262470492037476332793191841836),(1170,117110606028852),(1172,91812442480648),(1173,73753330465034202215948305),(1174,1044949476249747589),(1182,860291444891771038),(1184,963870935839588382),(1189,4362526752),(1191,7896134315035445354649),(1192,1810492),(1193,35737819299878),(1195,53332153090118),(1196,5302198280),(1199,7382458423),(1201,35737349390367),(1202,954875284611965065),(1203,900803498021822473),(1205,2150190454793806905467598824349700),(1206,8449599697538193727694),(1207,32989040255012),(1208,74659729681894429093560372),(1211,1324114369231257619),(1215,753729),(1216,4362526768),(1219,454892702644117542),(1220,53332153114677),(1222,8412616123095850721344),(1223,1080989267109191734),(1225,7583834157),(1227,62129319895113),(1229,884789),(1231,1153027620096827559),(1232,414377898519330836),(1233,77379554359460933129224351),(1234,117658348167263),(1235,74357940935341591244529842),(1236,8892344070555909496992),(1238,8412616117598292582454),(1241,1098981675453677620),(1242,53881573171255),(1243,5570469933),(1245,1941596),(1249,10847144912743133675526),(1252,53332622876704),(1253,7583957039),(1255,3691421734),(1256,5570486310),(1257,4132548110150963568702),(1258,8560320698775009263749),(1259,35737685041184),(1262,7584129116),(1264,1031445275242340485),(1268,8043748803320638283806),(1269,794655),(1270,7583735853),(1272,53332488495135),(1273,12886450351),(1274,8302025743298779676831),(1275,9445746393866707402911),(1277,8560226109437798293637),(1278,1098996520874180756),(1280,5839003679),(1281,696380),(1282,696373),(1284,959382182505422900),(1286,60480052453446),(1287,77378373745326065200660625),(1288,5839167508),(1290,7584145502),(1291,968391031027605556),(1292,124807187562548),(1293,4362584109),(1294,1040455223410835663),(1300,135802303840308),(1301,770095),(1302,33551491928950896100589612),(1304,12685008949),(1307,5838921759),(1310,9445746396066267529375),(1311,1026937826451808308),(1313,1085473625552068770),(1314,9445746393866908729503),(1315,9445818456958974943392),(1317,7584129084),(1318,131956697399356),(1319,8523251546599468023895),(1321,117111142457365),(1323,604182749107877741626920566946),(1325,905311496300437556),(1327,56631157776457),(1332,4362526758),(1334,5838979103),(1335,9076843046387410083975),(1338,6778527789),(1340,968391031362986036),(1342,1031424930988851252),(1343,9445746396066402181280),(1346,360328106927792145),(1351,954849988797194324),(1352,100615582679126),(1359,1548373),(1362,8892371098750475092104),(1365,1080973871933423697),(1368,73751411710938005415968820),(1369,9003096602489420095684),(1372,8892371098750474584199),(1374,35738154696735),(1375,14905446623357811671084),(1376,1031424930250530868),(1379,4362510367),(1382,1787980734951661572),(1383,122407650373614628820762655),(1385,35737819324447),(1386,70125113953013925892128900),(1387,8560320698774203703348),(1388,9445818456959444811983),(1389,959370086669557812),(1391,4362526751),(1392,436900846203641888),(1393,35738289086512),(1397,1044961021926613044),(1398,567043036772041811242704224308),(1399,6510305342),(1400,495452590638030889),(1401,87421443145782),(1402,4161200147),(1404,6510305312),(1405,53332421550112),(1410,120960574447668),(1412,283753167957860360),(1414,30239925542919),(1415,6308716575),(1416,7584178256),(1417,117111142899764),(1418,15301746755),(1419,876604),(1421,753723),(1422,7584055341),(1423,401455),(1425,1031441424602669108),(1426,119988322814690197361541124),(1427,1013430326977044532),(1428,4888650045273899197649841059971124),(1429,7181475876),(1430,463909248888660009),(1432,876636),(1433,1031442526463623316),(1435,959350842464444468),(1437,59380540940356),(1439,55531578957860),(1440,876638),(1442,9445746381771072995481),(1443,8560329705973458854023),(1444,72846340826363998915141768),(1445,3691421741),(1446,7932789082711437377601),(1447,4362559520),(1452,328789163828887569),(1453,4362469408),(1454,1548380),(1455,7181475908),(1461,33854018585804027250196524),(1463,981902380337037398),(1467,8560329699926614810760),(1470,15034196175),(1472,794689),(1473,14942340134597927993410),(1485,2150098843603716459575852614696964),(1489,463901001410486308),(1491,74356870735914802328141934),(1493,508942496182009897),(1494,55531042086985),(1495,8892362091551219982469),(1497,116561118134333),(1498,9445746397715199697049),(1499,7248289845),(1504,7248289851),(1507,6510272597),(1508,1810621),(1510,62129185497141),(1511,794677),(1515,14228324439),(1518,87971199090823),(1520,1108010315655078054),(1524,74357719601440899886145702),(1530,7584071759),(1532,10810269458237556883522),(1533,1098999269787607236),(1534,7583998029),(1535,72846340956972236466946222),(1539,1008885487811174433),(1541,1098999269653364869),(1542,696385),(1544,4362526773),(1546,548914),(1554,4362584096),(1555,6510092343),(1557,1013431976714305617),(1559,463904850171043881),(1560,117661570236615),(1563,1810497),(1564,6510272577),(1565,954843394345042007),(1570,1098995421161300116),(1571,262474118076966323544475885574),(1572,1031448024021835924),(1573,1108007568553951367),(1574,131957301805245),(1576,1108007568822427783),(1578,62129319977047),(1579,8449568160235771043890),(1580,3691298847),(1583,114905475432540),(1584,7248535643),(1585,35737819324436),(1586,81917978796085),(1587,508967236401635369),(1588,3691421716),(1595,1049465172316979241),(1597,53330676531260),(1599,1810485),(1600,8892375602350102446216),(1601,7584129089),(1603,584377824689800799288105926788),(1606,53332018831392),(1608,9003096602489420095689),(1609,454893802491289620),(1611,1040435979809603750),(1613,589329584920792348176835461254),(1614,56628540252201),(1615,262470492037476332793527459884),(1617,59927746158624),(1618,6510256188),(1619,119860593524888),(1621,2150170650171030010138756093460486),(1623,6174449709),(1625,7248240693),(1626,279806488733480985624857493550),(1628,14462751817976295047214),(1632,4362584095),(1636,12818505759),(1641,73753330478608783041503428),(1644,9445746381770133381279),(1653,55528894382085),(1655,33539064520742),(1657,54432000286740),(1658,62129521336386),(1659,56630687973449),(1662,32038969437732522105806866),(1663,5704925261),(1664,831924723608170158329017245737),(1665,1013416029299310728),(1667,6510157841),(1669,262472003526792244406432153644),(1672,131956831281231),(1674,252559716987521837668862312452),(1679,508967237542551600),(1682,14905446628855638204448),(1683,6510329921),(1685,62129319632937),(1686,56628540252207),(1687,454892702778335252),(1691,47834259382345),(1695,131951194325124),(1696,990909029500002437),(1699,56628540153887),(1702,32038969437732522441342982),(1704,6308716599),(1705,12684501093),(1706,463901001410486280),(1707,62129789599789),(1708,122105677222671446914318380),(1710,9999671349),(1711,1076477972109123721),(1715,119989097659022580941733892),(1716,8892371100951109099721),(1718,9076870068535266394247),(1719,6376087612),(1721,117661972824128),(1724,1112516666678870180),(1725,87971199082632),(1727,1035927981732978822),(1730,30240126918697),(1731,8301994206003068993669),(1733,1044962118283829335),(1735,6778798125),(1736,134702926586022),(1738,29140078370836),(1739,7583948848),(1740,7584202829),(1742,391853304319385607),(1744,56629211357225),(1745,1819512527936544812),(1746,47833118335007),(1748,35738154827793),(1752,262471398990104467996261335084),(1754,9445818456958840709280),(1758,262473513614020486333089488900),(1759,864778549898281024),(1767,936859236565573641),(1771,29140413947945),(1779,83572548182049),(1780,120960574595205),(1782,35738154688529),(1783,1040457422299799716),(1785,8560302672830822645896),(1786,270357),(1789,454896551404675113),(1791,32989308690452),(1792,1040432130377367639),(1794,1031444175731146949),(1796,1040435979809603623),(1797,6308978775),(1798,745559),(1799,8265100695865148883040),(1802,116011228913830),(1803,73752334192277772777603220),(1806,77380144857966263972503728),(1816,35737282355232),(1818,1031448024424554697),(1821,8892393620597372223599),(1822,1648379043114631246),(1824,5903647235698736742416),(1826,55530236583941),(1827,62129319927895),(1829,97926681115946059326627910),(1835,56630687899679),(1837,123615100264526885496700934),(1841,35738154827823),(1847,277330607474187983474303238160),(1851,1108007568553976006),(1852,7181353014),(1853,7584129077),(1856,32039965665507936691077124),(1857,8302021238599640678559),(1862,9076811512392852299977),(1863,25841275027464),(1870,4161232951),(1873,74357129229031411410845828),(1879,6510272559),(1882,7932789082711437377590),(1888,508942496181952553),(1889,8560329707622524969126),(1891,247725470047838217),(1893,8892371098751414640836),(1896,62129319714871),(1898,2292187139941325809354706210111532),(1903,8892393620049025999012),(1908,8302025742198261358725),(1910,17614360255194815450176550299268137004),(1911,1941569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2690536 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a100c201001d 0x7740ea400f840e 0x7660ee81d883ab 0x14da0d4c1dd0351) (w 0x19dc49541dd8c56 0x9f63148454840f 0x1e22142cc590f9d 0x6dc142813113d2)) (q (w 0x1ddc2268453088e 0x7fc305828583a6 0x7c3c4428f9a7e 0x3860708b328533) (w 0x5fe197817f0da5 0xa6e3e780ef0f11 0xa7e36081810bd1 0x1b4a150c9bb0bcd))) (q (q (w 0x114c22383730f2e 0x1b042f18637089a 0xa8e14783af003a 0xa6615182990ec1) (w 0xa12122c2450351 0x9142f142858bde 0x19645d342458bd2 0x1a9414287770bfe)) (q (w 0x741d78299048a 0x382142c28f0756 0x1dd4502875f01ea 0xa3c14f829b06b2) (w 0x38614283af003a 0x1b2473b8a050ebd 0x74147829f0756 0x14643ba4299875e)))) (q (q (q (w 0x38437185770532 0xebc00e828f053e 0x7e400740e1850a 0xa660e68604851f) (w 0x2d2214dc07d086d 0x1d82151c0a700f6 0xe7c3aa801f04ca 0x219c046886884cb)) (q (w 0x29c21b42a590de 0x1afc2f442a980fa 0x86410142ab83fe 0xab60ba81770f86) (w 0xe741cd83070675 0x1eb2158c1630dce 0x1d840fc82b1009e 0x178c0cc8637176e))) (q (q (w 0x34fc35f81ff0556 0xab2155c3af003a 0x62156c00503f2 0x7e413587611b52) (w 0x6669f833104e6 0xade60880ed0ee9 0x1c8456784b10529 0x1c7438d86f9159a)) (q (w 0xd2c1a0838113ae 0xadc3e78cc10282 0xe7c7228b4d0ee6 0xaac3ad821f0eaa) (w 0xeac154875d0662 0xa5669f82ad003a 0xdd42b383b703b9 0xaec36a86e30dc2))))) (q (q (q (q (w 0x33243e783650eea 0xcf4198821f073e 0x3bc177821a83bb 0x8ac0ee87731d6a) (w 0x58c37382b10736 0x1eb400c82950ec2 0xeac154875d179e 0x6600e8d3f055a)) (q (w 0x640eec3310e75 0xa1409c82448437 0x34fc10d875b0d7e 0x1dcc00c83af003a) (w 0x36540c2896a8273 0xcc406182df05b6 0x1ddc1d683ef0a2a 0x1d74122860b0f86))) (q (q (w 0x1d541cf802b0d7e 0x641d7801d1a7e 0x7743ad41398272 0x2b6a00cc0190272) (w 0xeb428a4139858e 0x7406e86c3000a 0xa7a00cc019003e 0x9943e7421b83fe)) (q (w 0x1d7c20b80ef03a6 0x113422984470032 0xa820e9c01f000a 0x3840ba87c30c16) (w 0x34fc2ab80610ee6 0x1d6c00c875f003a 0x1934342811a843f 0x58c37385e71936)))) (q (q (q (w 0x14484860b0a5a 0x3840ba81770f86 0x87c3d680610ee6 0xebc00e8d3f0eb6) (w 0xfea002c0190ebe 0x3b2c3ae80e18772 0x1d7c00e8d3f0f86 0x30ec3b981d3030e)) (q (w 0x1dda00ec019000a 0x203c75186c51a8e 0x7475a80ef0f9e 0x7600c8c3b0ee6) (w 0x34406488311d69 0x743d685571342 0x140c38c3b0ee6 0x74c00c875f0eaa))) (q (q (w 0x763638298800b 0x114c2268807082d 0x74c00282ad088e 0x179a002cd3f0032) (w 0x143c440198d32 0x1a7c36785d881a3 0xe6a08dc2dd05be 0x1afc2f5417583f2)) (q (w 0x74e58f8e6e82ef 0xbe416082590135 0x35bc129409b85ea 0x26a10fc5b30906) (w 0x26e1a488bf14ea 0x94e32285670da1 0x18a016c02d0621 0x13545bb425980fa)))))) (q (q (q (q (q (w 0xa1636182ea84cb 0x16042d389cb1245 0x9c411442958ab6 0x1c490427183ce) (w 0x1f40538438800f 0x4c00680d08533 0xf5c2f3400d802e 0x30c400e40138c9a)) (q (w 0x1b9c0ff869a802f 0x197416942a183f2 0x2b402380a88553 0x2b651b879c808f) (w 0x33d444c80c50085 0x28dc3ee87e10662 0x7ce19881f28557 0x154c48642ad9182))) (q (q (w 0xb4e4cd86d5056f 0xb5636a8553083d 0x34216ec0711b0d 0x342170cd7b01e2) (w 0x3ba4175c2e10092 0x1efa178c16301ce 0x1ee43ce858f142a 0x4108884685ef)) (q (w 0xd8c2c78a4e8623 0x1f620e8c2f703a2 0x30543ee87e119ea 0x3804316858f040a) (w 0x1b1c64b82b90d72 0x2b3418881cd03a2 0x1ea43d387af0f72 0x27b419e871b0e22)))) (q (q (q (w 0x28045368a151456 0x2c3c5a088950cee 0x38020e8c79d0b1e 0xd406842f7839a) (w 0xc5e16e80e705c2 0xd0c16a43359206 0x1f2c19285df0ac6 0x1f743e987d7066a)) (q (w 0x146c17b858f134a 0x311a16ac48f0f56 0x1d0410881eb07e2 0x264c1a1828d0c7e) (w 0xc942ef8bb70ac6 0x2b3219ac7dd0f96 0x27b438d87110622 0x163c5878b411456))) (q (q (w 0x1744234311866a 0xcd63888acd0002 0x2d0419a8e0d0c85 0xd06177858f161e) (w 0x151c1788bcf0fad 0xd043e983310daa 0x1eac17782d50622 0xaac3e442d5891e)) (q (w 0x246a155c7ab0cee 0x163c5878a2b1c1a 0x1eac24782d50556 0x246a0e8c06103a2) (w 0x28ac36f86610f56 0x163c705858f161e 0xb4a0e8c1d10fa2 0x123c3d582ab8662))))) (q (q (q (q (w 0x228c371835306b6 0x7460e887db0b1e 0x28542c787230fa1 0x6420e8c1d10cb6) (w 0x94416d80238046 0x1c1410a831d057a 0xb4e0cf82028323 0xb562b4856b194d)) (q (w 0xc0a0d5c6390355 0x28546cc83591cf2 0x34216dc65b11da 0xbc6605851301aa) (w 0x125441a892d01a1 0x1fb430685cd04d2 0x215a134c4090d8a 0x342181c0f5112a))) (q (q (w 0x1cea188c0eb01ca 0xc8c5014341864a 0xd860cd84608697 0x27521b1c26b03dd) (w 0xdde10285cd033e 0xb9a1c3c3dd13f9 0xb9e36185131792 0x442181c3030fad)) (q (w 0x7840d643899c1e 0x2b521c5c00f00c6 0xe3646580a7000e 0x285a1c7c0e904d1) (w 0x10bc170439787ba 0xb2c0c082e885c3 0x18a1cfc6c3147e 0x7ba1d4c1ef1afe)))) (q (q (q (w 0x3b442b43ab83ce 0xeb650087d71b42 0x28041d7c0ed0fad 0x13646038c24878b) (w 0x1f4053876d1122 0x19641db889f012a 0x215c1a488bf1436 0x1bb446583ad078a)) (q (w 0x231c4428373074e 0xe2204ac0611156 0x22ac44f807d01d6 0x28321c4c15500c2) (w 0x2d2c1c483ef076e 0x21b400f8857033a 0x163c1d7419d812a 0xe321c4c19d14be))) (q (q (w 0x3b43eb858f142a 0x6741c4889f00fa 0x18445585ef1006 0x774461419d8a36) (w 0x184455889f011a 0x254436801f033a 0xebc2c78acc8713 0xfbc22f890f0e8e)) (q (w 0x231c442816d0712 0x6cc6808922871b 0x9440f4842703da 0x1c9c3a7818500ba) (w 0x117c1c68885118e 0x5b41c483ef121e 0x254436801f033a 0x7b464e885683db))))))) (q (q (q (q (q (q (w 0x254436801f033a 0x6760c08a7c812b 0x3b43eb858f05ed 0x21b20f6c095118a) (w 0x77417bc01f078a 0xe260f680611156 0x22ac5b5808d03a1 0x14944728dd70912)) (q (w 0x1b7c09882f711e6 0x7b42c78b0f1456 0xebc1c488c3012a 0xc7457a8caa83db) (w 0xaac15d8d5106a2 0x20c1fb88cb091e 0x215c1ba88c7110a 0x25dc021408383da))) (q (q (w 0xdd404181910e1e 0x215c46388851696 0x227c04a85cf03da 0xffa021c8ab011a) (w 0xcac041c34909e2 0x10c00f886d05ef 0x215c04a88c7110a 0x38f2021c06103da)) (q (w 0x1dc432286391a16 0x230c463899b0e3e 0x22141ba8b4b0086 0xe260f68857012a) (w 0x162c1c6c7990a49 0xd4428c43898712 0xe260f688570712 0x2f0427886450291)))) (q (q (q (w 0xeb645f820f0632 0x22fc278856316d5 0xeb419583491436 0x21b448885850b16) (w 0x10c4618389003e 0x221404a81ed10ae 0x2561a285188087 0x7b60e68219001d)) (q (w 0x9e01380251229 0x110a1c4c31d1bfd 0x243431f82511cb6 0x367439a83c8875b) (w 0x18fc1d687470002 0x119409d43ad8c72 0x7341028ec2875f 0xbf412f8202878b))) (q (q (w 0x6961a681a484bf 0xd9c36f88c907f1 0xd9e2e48a2d0dc2 0x62e323818b0bb1) (w 0x261c0f48059052d 0xc6c6a680c51736 0x61c697826d065a 0x9b615d8ceb1bf6)) (q (w 0xcdc15a81c50265 0x6b612081ac8267 0x72610c81c90f3d 0x90602f828b1aa9) (w 0x342145c59915b1 0xcb65d7831b81e6 0x19a1cec1630739 0x71c0404067867a))))) (q (q (q (q (w 0x71e50287b08103 0x321f0cdb50019 0x36d42df84c90ad2 0x321f1c163176a) (w 0x5744fb8a3d148e 0xc5e0b1831687d3 0xf865238a7f07c1 0xe544d981950e11)) (q (w 0x32099c1f90266 0x325a1f8ca3d0b3a 0x361c16680571252 0xe6c17582731486) (w 0x2d12175c16301ce 0xe7418b8203127a 0x36d41f8821903f2 0x3b7a1fac16307c6))) (q (q (w 0x2ca1fcc1990c9e 0xfee2e185bf0ad2 0x22441f8849f0b45 0xff64d485c30b6a) (w 0x100e01a807101a1 0x4ea203c043116d 0x1b3c679440d8766 0x239a154c3eb0552)) (q (w 0x321a0dec3f3037a 0x4ec5db43eb8c9e 0x6541d543f38712 0xec435c82a6832b) (w 0xa9e36085e70bca 0x4406843ab8c6e 0x25a005c0150016 0x1541d4401182ae)))) (q (q (q (w 0x1ec0f7401580c6 0x2fc3bc405583ea 0xc4c1d540979bce 0xe241978dbc817f) (w 0xf921d5c899122a 0x29c03e81630f02 0x105e20387b487cb 0x1f414d83d500d1)) (q (w 0x24240e78409046a 0x107607284028537 0x1efc3d785010f6d 0x11cc62682e2883f) (w 0x1b042f285e90ffe 0x108e2e682050302 0x1ffc11482c905d1 0xf6c0c086c10392))) (q (q (w 0x10a610c800b0b9a 0x10be38889770de9 0x12a402d83ed084d 0x109e07f8d3e87db) (w 0x10c65cd805b03d1 0x34c219c28d16b5 0x1ffa21cc7a70f52 0xb244d3443f9432)) (q (w 0x28615d80a0888b 0x111e425801f0f4d 0x1b5436985610275 0x21c400f87b88893) (w 0x114615d8dd6889f 0x114e36a82370da1 0xb7a22ac01f0f6d 0x115443742df8a06)))))) (q (q (q (q (q (w 0x1b5416f883688ab 0x87a16fc325030e 0x87e1958d270abe 0x1d4104819f03dd) (w 0x87e0a7821e88b7 0x1176106815b1965 0x121c3c6bf070d 0x374622400581b6)) (q (w 0x1db2231c6c309e6 0x1f2a233c0a700fa 0x10920a1c14f0286 0x22fc73c40418082) (w 0x1b741a344698c56 0x8ac0d44347867a 0x198c13c8d1e8353 0x1cdc1e4853c88d7))) (q (q (w 0xdbc3b2818502b6 0x32cc18e808f04a2 0x152c2ad820d057a 0x83607a8650811f) (w 0x179212ac25516d5 0x16842cf43c9840a 0xf2e1e5851288db 0x11be434855710d9)) (q (w 0x342238c5570f61 0x16644b6447586ee 0x98c169447b8b2a 0x3ec300840f01a2) (w 0x17340e6801d111e 0x3b52169c2050d92 0x15943d8440f8cc6 0x44407484028903)))) (q (q (q (w 0x122637383e08907 0x123618e832f0e35 0x1b4427483b302b5 0x10ea1d9c5070a16) (w 0x8fc32a44918b6e 0x8fe104845b0bce 0xad2114c00b0451 0x2c4d142b58016)) (q (w 0x124e0058ad488b7 0x221a24ac00b141d 0x2c22644978016 0x12660058a56889b) (w 0x18ca24ec00b0e11 0x2c576449f8016 0xda600583688943 0x23d2051c00b0145))) (q (q (w 0x2c02644a38016 0xdb6005836c809b 0x9c2175c00b05d5 0x2c09942718016) (w 0x2e005825e8267 0x11c054826f0709 0xd9424e82470492 0x136c0b284950736)) (q (w 0x102431840478dce 0x36e06d83868153 0x1e220d9c1b31d1d 0x3cc2264247870e) (w 0x179c5ff89648493 0x79c327819903de 0x76c0f74199842e 0x19bc00b41db8406))))) (q (q (q (q (w 0x1b1c0e6862d0c02 0xf2200bc5cd040a 0x18dc0f3c5cd0d7e 0x7341028600842f) (w 0x2f8400e425f8b9a 0x7636381cd0432 0x1b9c26a802b07f9 0xe160a486de84df)) (q (w 0x121c3c1e10451 0x356088800581aa 0x45e2c381170a71 0xf121e4c0e70805) (w 0x37cc11f43e787ce 0x8fe10483d5033e 0xf921f5c81507d5 0x1fc28943e58dce))) (q (q (w 0x100e0a5894a87fb 0x7bc2f281e10ca9 0x11364a587a683c3 0x1de0b0807705c1) (w 0x1d603a806b01a1 0x34224ac03b0f4d 0xac3db447d88fa 0x85c369402b8f5e)) (q (w 0x25bc0be87b90f6e 0x19842c086de842f 0x97e363825e894f 0x702169c2d3002d) (w 0x139213cc2791612 0xc12255c38914a6 0xaf45878353026a 0xdc2fa4135863a)))) (q (q (q (w 0x7c41c340378be6 0xd9417e8393059a 0xe1e09881d0859b 0xe943a38d670849) (w 0x109607f80d0874b 0xd7437180930dc1 0x248c2fc86e0895b 0x243c22f8543145a)) (q (w 0x12ce1c483ef02da 0x27743d885471815 0x38543db841f010e 0x78c0e682d31b22) (w 0x31a420fc7bf0f4e 0x12e63dc84190f66 0xaec1d580011385 0xeae44c848d0e22))) (q (q (w 0xef41d186dd05e9 0xaec12d83750756 0xb346a987b6877b 0x1e9c36381cd05a6) (w 0x7440ae83bd059b 0x1efc20c87ab0972 0xb4e1af87b90f76 0x47627986bf0239)) (q (w 0x1edc14883bd8662 0x10643dc841f05a6 0x1eec3d58cf50f66 0xcc410b441f8f7e) (w 0x85e20f80610f62 0x2cfc0138d0b0745 0x277418e82d70bba 0xdd410b8a4b0c72)))))))) (q (q (q (q (q (q (q (w 0x27b416987bb0f56 0x57416687bf083e 0xd7c3dc87bf03a2 0x1e9a013c419083e) (w 0x177c0b5834f0ca2 0x1ea40aec7ab0f66 0xf9c3a04217804e 0x264c3d387b70c7e)) (q (w 0x292c36985630686 0x1eec3d585df02d6 0x85c19287bf0f72 0x2262013c0270f52) (w 0x1ec40fd81690552 0x121c1ac871b077a 0x169415d84bf12be 0x27b450a8d9906be))) (q (q (w 0x19fc31c87b711da 0x1ecc32d87bb0f56 0x17f432841fb8f7e 0x36644f681fb0f4e) (w 0x1eec3d58a1511da 0x7ee3df87b30cb6 0x265c3df4217804e 0x2932013c217004e)) (q (w 0xec435f87b70fe6 0x31a406185110a26 0x13cc50e82d50f7e 0xfb464f42178f72) (w 0x1a8c2f682f509d2 0xe2424687490372 0x27b43d58899122a 0x14045fe8d850576)))) (q (q (q (w 0xb5c0df42a9810a 0x2e6c02d83ed03d2 0x146418583510df6 0x1ec404282a90192) (w 0x1eac1af8d85042e 0x9c3d989ed0f76 0x302c04340858f7e 0x28743db82d50d7e)) (q (w 0x71c3df84f30356 0xd7c3d980850f4e 0x5c2042c7b9004e 0x33f4043c4ef1c1a) (w 0xaec369896f0c7e 0x1eac24783311496 0x9c3dd87bf0f4e 0x342c23b40c9810a))) (q (q (w 0x27b410884af04f2 0x36740438e80837f 0x1edc2e681770762 0x5f40c286370c7e) (w 0x94465984e51496 0x123c0df831d057a 0x9c3dd87bf0f56 0x21403087b10f72)) (q (w 0x21e06482ef06e6 0x123c1a683430555 0x21c3d48ec10f56 0xe1c04280270f7e) (w 0x9e04287bf0832 0x1efc013899703f6 0x80c081802c804f 0x73410c81f9051e))))) (q (q (q (q (w 0x2160e68d8a805b 0x12b2043c32f1059 0x1c040f540c984a2 0xd6c3704185963e) (w 0x2b843a141fb8cce 0x85e2ae8af91706 0x1ecc3d4802d0441 0x85a110c0270f72)) (q (w 0xd3c10642a9829e 0x318c3d387ab0bbe 0x10d2110c7b30442 0x1ed437383e1112a) (w 0x1ea401687a7179e 0xa4401387b90f66 0x832016c15d0442 0x820aec7a7158e))) (q (q (w 0x1b6c3f48519076a 0x63438d81a1085e 0x24541c488990756 0x147421041a186ea) (w 0x12942e985d50dbe 0x1a4c34d87b70cb2 0x1b4c0be863703ce 0x9c3dc821912de)) (q (w 0xaec01680610f62 0x2f3c3da86e70662 0x23aa110c02703f2 0x7b464b801d1abe) (w 0x8643d381cd032e 0x1ea200ec7a903f2 0x1ee428d801d0442 0x760168419004e)))) (q (q (q (w 0x11d2110cd0b0f49 0x21c3db80fd01ee 0x1e7403087b10442 0x158c3d3834308ca) (w 0x177c36a86d31402 0x1eec3d5867702d6 0x7419280270f72 0x6f437d401d805a)) (q (w 0x1c743d580cb018a 0x8b2016cd2d0f76 0x6f6272831d024e 0xb600e8c69005a) (w 0xa2c00686751c39 0x1b4c09085470c6e 0xcc43d88a310daa 0x1ed43738a05072a))) (q (q (w 0x7e400e85ef179e 0x65c08186c9004e 0x1ecc01687a90f4e 0x486608815c805b) (w 0x62a016c7b3005a 0xbc00c415d8b92 0x1edc0ff819f03de 0x40c07d80d102ba)) (q (w 0x7e41978b4b0f4e 0x1ecc00e80270f52 0x4ac1c04019805a 0x1b5436985430462) (w 0x6601680190642 0x117c0b683b70449 0x5d2016c90f07de 0x163c3da84350dce)))))) (q (q (q (q (q (w 0x1e9c52f81971022 0x1eec3d58027005a 0xbe3d4801d0032 0x392c3da84a50541) (w 0x1edc31b87331022 0x117c48786d30e4e 0x1eac013816d010e 0xcbc3d483ef0f76)) (q (w 0x6400e8061005e 0x1d0c6d1812e805f 0x117c48786d50966 0x4be19283ef02da) (w 0x7400c87bb0f56 0x26dc4ab4175805e 0x67e6fa84b2832f 0x64017817513ae))) (q (q (w 0x663dd87ab003a 0x7658f8701130d 0x13cc35f82d50795 0x1ee43db852d038e) (w 0xbe5e787b5004e 0x1ec20bac1dd0031 0xbc0c3817501c2 0xd0c1d7402f8032)) (q (w 0x23e04784e481c3 0x4ec15e83530229 0x266c0fd86d508ca 0x5d41f084350662) (w 0x19dc5e787b50dce 0x1ea43d9802f004e 0xbe3d98121038e 0xd54740863d0385)))) (q (q (q (w 0x40432487130f3a 0x32bc36986fb0dfa 0x16c02e87a7057e 0x11446eb8243065e) (w 0x1ecc017820b02fe 0xbe00c87bb0f56 0x1edc31b817d1dbd 0xfdc136899b0142)) (q (w 0x1eec3d580270cee 0x6401780610f62 0x56c1d8824a822b 0x18dc23285530882) (w 0x19dc198899b0daa 0x1eac3db86bf0243 0x9c01780610f62 0x61c00e80c882eb))) (q (q (w 0x643dc811502ea 0x7601386770f76 0xd6c1a983350e35 0x74536858f146e) (w 0x7600c802f0f76 0xafc02d805d015d 0x82c0bf84510486 0x643d5801d0782)) (q (w 0xd0c2328220803b 0xffc36986d50ac6 0x90c15c8e08815f 0x2bc1e0833d0f4e) (w 0x7419283ff1066 0x1eac01386770f72 0x7600c802f0f76 0x184757808f0e39))))) (q (q (q (q (w 0x17c0d98922811f 0x32622f81f708ba 0x3240c3825106cd 0x5b422f8743011e) (w 0x23e1f78061121e 0x5fc0cb805f03ed 0x5b422f808f02ba 0x17e1f78061121e)) (q (w 0x1eec00c802f003a 0x6601386770f56 0x764b780231131 0x214a011c5d305b1) (w 0x9a2013c8ad078a 0xb3c068402f81f6 0xfec37983f0811f 0x57c14a86d08193))) (q (q (w 0x3ee37086e315de 0x2cea08ac55b0a99 0x28520aec36b0c8a 0x27b444b816d8bfa) (w 0x19dc32d88ed1b32 0x2ae055886a82eb 0x9120cbc54307e5 0x37bc2e6860d13f6)) (q (w 0x7ee2c58bf48387 0x1ea4018834b0f61 0x88600c87af013e 0x643d78031038d) (w 0x3420e3c7b306be 0x1d46408ab907a6 0x1db40064225814e 0x1de4741807b098e)))) (q (q (q (w 0x29c2268403027a 0x89407b87a709aa 0x643d7851b0706 0x10d4137407b838e) (w 0x8c403d87a88463 0x146c1c180a70262 0x643d787b5038e 0xc94060837a80f7)) (q (w 0x1e9c01487a9069e 0x1ed403d879d146e 0x2f3c0e386770032 0xe240958b4e80f7) (w 0x1eec3d5855306ce 0xc9436a8bb70c8a 0x62c00c80290f52 0x30443d440c18b92))) (q (q (w 0x3043d38a370462 0x1ed41c1802b0cee 0x71c00c87af0a36 0x1ee400c87af014e) (w 0x23a03dcbcf00f6 0x38d435f8b470a7e 0x173412f83c506ee 0x2fa2047c6c7046a)) (q (w 0x1edc31c867f0cb2 0xe0c3dd87ab011e 0x1efc0e381e30a36 0x643d7823500f6) (w 0xda047c1cd0d8e 0x178c25585c71192 0x1edc10483d10d7e 0x27b433f86370c72))))))) (q (q (q (q (q (q (w 0x1eec3d588ed0cb6 0x1ebc28d83830f7e 0x23c3dc82ef0032 0x128a01bc1c700f6) (w 0xf4435f87390ad6 0x71c28d83830b9a 0x23e00c87af046a 0x1efc0478e7b0f6d)) (q (w 0x3664010408f80f6 0x196c50a8e471696 0x863dd87ab11da 0xdc3d3808f0f72) (w 0x1ec3df81c70f6a 0x178c31b804e806f 0xdc2e683d10d7e 0x13e00c87af046a))) (q (q (w 0x643d782350109 0x12da042c037038e 0x1eec3d5857d03f6 0x18e436b80850f4e) (w 0x1ec3df804f0f6e 0x1ec2027c1c7006e 0x71c01b804f1312 0x13c62a87b8809f)) (q (w 0x71c03d87bf006e 0x153c2c8817a806f 0x1b8c571813508ca 0xd3c55e86d30daa) (w 0xc9416f82210f3a 0x1ec401b87bb0f56 0x1ea400c87af0062 0x13e00c87bf0052)))) (q (q (q (w 0x1ee3dd87ab0e31 0x1ee408081750f39 0x1eec03d87b7005e 0x13c33b80190f5e) (w 0x1ebc3da80310f62 0x33c649402f8032 0xc43d880370f6e 0x1e72027c0190f5e)) (q (w 0x30bc3d48359013e 0x13c6b487b90446 0x13e01b80190f5e 0x95c13484fb1d19) (w 0x32743dc40858d8a 0x1efc03d87b7010a 0x1ec401787a7009e 0xdc00c87af0062))) (q (q (w 0x774015402f8f6a 0x640178383006e 0x1afc1e881c2809f 0x6ac3db8e350166) (w 0xe0c01b804f0f7e 0x1ed400c87af005e 0x9e46e785f880f7 0x5d447683a706ba)) (q (w 0x2cc4f687bb0f56 0x1edc1e884ab1c6a 0x1ecc02787bf0356 0x1ebc0178383006e) (w 0x1ec3dc87b50032 0x1efc03d87b90042 0x2f3c01787b3009e 0x3c45d784128033))))) (q (q (q (q (w 0x101c4608a910043 0x97c1e280f50936 0x98c007402f8032 0x126c44e803780fa) (w 0x73412f83c501ea 0x1eac0b5404f8032 0x640fc82b080f7 0x34462482d0811f)) (q (w 0xfe411480f3000a 0x72429686bf06ee 0xe72060c6c50b9a 0x7e43738b4506e2) (w 0x164465c40cf81de 0x1a1a0bdc6e10322 0x1b140e480cf00f6 0xddc304418b8032))) (q (q (w 0x70e0b184888323 0x1f520e3c16b10a9 0x1eac07683ff069e 0x71c19288bd0032) (w 0x6b41fa41c78f56 0x7e437382dd073a 0x71c43580ab035b 0x6420388bb1182)) (q (w 0x86403e8264838f 0x88e07787c88443 0x5ac2ef8231869e 0x90e00c80f50f56) (w 0x1b9c0678a310739 0x33e00c80f503f2 0x6407788950f95 0x3d406782459096)))) (q (q (q (w 0x62131c2430032 0x2254430426581ea 0x98c07787e101ea 0x216a131c1c70032) (w 0xc2a134c2651822 0x8c28c85530e8a 0x28144cd80c50daa 0xaec4638c690662)) (q (w 0x230c00c80f510ae 0x2152011c1c704c6 0x39ec45c41c79822 0x39ec42c42638046) (w 0xc1413e426f84ca 0x49c31f83590aa6 0x31a44cd87d90daa 0x27b43d58e7b0662))) (q (q (w 0x6407781278576 0x8e011826304de 0xc0a131c7ab19e9 0x23a137c01901de) (w 0x5ac43580ab07f2 0x22ec460802f10aa 0x62a0b5c0230f56 0x6443b884b0182)) (q (w 0x5ec17640c18b9a 0x1f841ac8b4b06ea 0x33c07788db10c2 0x6401782430182) (w 0xbe0b580230b9e 0xf8418381990675 0x58c1f2839b073a 0x21c40ff81f90dce)))))) (q (q (q (q (q (w 0x8c00c88d904d2 0x253a017c02f02d6 0x13c316866f0832 0x1b1c0e6825f078a) (w 0x71c2e682050032 0x8c01786771176 0x2340f9889c809f 0x13c00c886b0156)) (q (w 0x1f4a027c02f0046 0x3bc060c0bb112a 0x64413286e50032 0x13c01786770046) (w 0x3d442d402f8032 0x47445740cf8032 0xbc19880cf0176 0x101a011c04f0046))) (q (q (w 0x8e00c802304de 0x1f22017c4970031 0xbc366804f9402 0x32042028009001a) (w 0x13545528467044a 0x2610c801900fa 0x38546c880f105e1 0x2ba05dc019039a)) (q (w 0x2ec42c8851010e 0x177c36a833d0a8e 0x24143d583250012 0xdcc01180190086) (w 0x2be50087e08013 0x8c004886101da 0x5141bf40098032 0xd3c139826b01b2)))) (q (q (q (w 0x3b403887d303da 0x2445a84010dfe 0x8c00c80610a36 0x18c63f8de88013) (w 0x73418b87f500e2 0x2ee10c80190086 0x10c05d81ad1095 0xc5c43b40bb8032)) (q (w 0x6402180bb10c2 0x7341e4828e8177 0x22d42008d730432 0x18428d80090176) (w 0x892004c0230032 0xf943e5801901ca 0xfc41f140bb8032 0x33e0b186e71352))) (q (q (w 0x342c1da86db1385 0xaec10a870f0172 0x6f43d58b4b06ea 0x21bc43988670342) (w 0x240118b4b0f56 0x3660d680188173 0x36451b80bb0171 0x64021821900f6)) (q (w 0x340a05cc0230012 0x2d2c0d080c3083a 0x1f8403d813710ee 0x1eac05c88db146e) (w 0x2400c80230086 0x2d1403382028173 0x7e437387d319b2 0x86403d8d73146e))))) (q (q (q (q (w 0x146c00480b9116a 0x8c00c804300c2 0xd3c07687d88013 0x1b4c2ef8639131e) (w 0x19dc00c87ab064a 0x3b43e5406780f6 0x2bca05cc019062e 0x2e442587c905ba)) (q (w 0x364470b40bb8032 0x1fd4085889307a6 0x964170800f0472 0x1f40e6831700ee) (w 0x73c1c5400f846a 0x212c16e8d03000a 0x74403e8235001e 0x6402180bb0262))) (q (q (w 0x154c5fc400f8cee 0x1b5400e81fb0c7e 0x39ec46783311336 0x3c01187ab1696) (w 0x3e004802300ce 0x240078e7b1159 0x1242004c02300c2 0x2162007cd4107a6)) (q (w 0x1fc24c401d979a 0xf14017866b1566 0xbe1bb86bf04be 0x177c1a78af30f91) (w 0xbc60880190f56 0xddc00c80230086 0x21e405840678012 0x151c31b8157147a)))) (q (q (q (w 0xc9436a86d303a2 0x1bac00c808d10c2 0x19c00b807b06e6 0x2342e682050a36) (w 0x6401180430012 0x28dc6df87ca80cf 0xfe4017808f1096 0x8c021800906ee)) (q (w 0x2182017c0670032 0x6402180bb070e 0x28dc18887e080ff 0x742047c0190046) (w 0x5c03f808f0622 0x23428d8067005e 0x64011800906ee 0x6401086fe805f))) (q (q (w 0x5a010c25f0936 0x97c24d8021006e 0x642008027039a 0x1ec00bc2050b9e) (w 0x10c0308009005e 0x86011851b0032 0x1f41f2823f08f1 0xfac03881ee804f)) (q (w 0x7e43738cd908b6 0x96c05e8518806f 0x1f4c0138037116a 0x5c0108d73146e) (w 0x24102802f1162 0x10c030851b0f56 0x1f6a004c0230032 0x8c00480ed1402))))))))) (q (q (q (q (q (q (q (q (w 0xc443ed40178032 0x216c00c8021946e 0x2425e80a7000e 0x6403e80230a36) (w 0xbc52588d8805f 0x244668325002e 0x1e546f687da805f 0x12f442d807701da)) (q (w 0x146c19280190086 0x10201bc0090046 0x15240018d15008a 0x273c04a8551031a) (w 0xdc15d8c6512de 0x1eac466802f1146 0x2419284bd11aa 0xc42001c0230a36))) (q (q (w 0x2b4c62b87db07ba 0xc00b885b0576 0x146c00484bd064a 0x216a001c0190046) (w 0x21c416e83170042 0x10c00484bd0006 0xe00c80230a36 0x352004c5ef179e)) (q (w 0xb8200bc15501d6 0xa010c0190792 0xb2017c7ab043e 0x212c43380379696) (w 0x3044020c7ab10e6 0x67c65140458006 0x217442886d3025e 0xc0208325008a)))) (q (q (q (w 0x1f42020c7ab179e 0x1eac51b87dd006e 0x214472b80ba806f 0x101c16e8311006e) (w 0x1041b98bcf0006 0x29c00740378032 0x55c06483110dd6 0x6403e8c110f96)) (q (w 0xdc5e78407146e 0x1b34162400f8032 0x151c50087c902ae 0x218436a846709aa) (w 0x3c425801d064a 0xdc0468bcf080e 0x19405d400f8032 0x101c1f28107024e))) (q (q (w 0xdcc00b8bcf0006 0x1f40468419001e 0x21c2007c019006e 0x219a00bc009005e) (w 0x763d58811043e 0xbe4338e570171 0x1f443bd8287025d 0xbc50083810fba)) (q (w 0x4f407680770f56 0x101c00c80210662 0x640078017003a 0x8409e8484802f) (w 0x29c0038492803b 0x2e42c78a1510ee 0x74203800300fa 0x3c00c80170012))))) (q (q (q (q (w 0x19142a98eec800f 0x1b5413d82870686 0x1eac1c0837b0da6 0x28043ee877b0fb2) (w 0x1dc0768331000e 0x4f400e8003080e 0x3c00b808d0042 0x2f3c20340078032)) (q (w 0x3c0038317002f 0x16a43f840078032 0x1b5437184650a62 0x1eac56f837b0da6) (w 0x3e1a48325117a 0x843ea813d1579 0x3c42a832501da 0x1882007c019000e))) (q (q (w 0x21ac5e788b705ba 0xaec00c8007001e 0x865e7857e803b 0x3c435801d10aa) (w 0x85a003c0070032 0x355c38e8293029a 0xb444d400f92be 0x10040308b4b1162)) (q (w 0x1c3d58bcf0006 0x10046088d72803b 0x9c089402d800e 0x1841f28a370fa6) (w 0x2f3c00184070802 0xb400e80070032 0x9e5e388ae803b 0x3b4016ca010fa5)))) (q (q (q (w 0x7400380611ae6 0x9c001402f8032 0x2a3a001c0070012 0x7e45a28a5f06ca) (w 0x744cb88b50dce 0x101c0308003005e 0x260038019179e 0x163c013c0ed0fa5)) (q (w 0x1c0048029142a 0x184001802f003a 0xe00c8bcf080e 0xd5409a8a1b0e3d) (w 0xc943d5834f157a 0xc00383088013 0xd3c00486e28007 0x119407787c9000f))) (q (q (w 0x6941928bb70daa 0x11a401180191822 0x2f3c12280030a36 0x119400340098006) (w 0x1e5db83250daa 0xc63480c30905 0x2f3c44a80191206 0x3a475a401d8012)) (q (w 0x215c00480f305ba 0x64001801d179e 0x6407a801d0dca 0x9d473140038006) (w 0x1c3e440098006 0xc8c00484691822 0x1e28d801901ea 0x1a004c2270005)))))) (q (q (q (q (q (w 0x212a003c01901de 0x1c3e5889504ca 0x1c0778018800f 0x7607480d0800f) (w 0x2a4034402380e6 0x327400140238046 0xbc44a87da805f 0x8e4278022805f)) (q (w 0xbe00c80ef005d 0x645e781c310ad 0x1f240ba8861000e 0x1b94017885b10ba) (w 0xbe00c80ef005e 0x6ac53f86e70fc1 0x36c1ec87d9001a 0x3440b18a1d06b2))) (q (q (w 0x1c074826f0a32 0xbc27980f30006 0x640778bcf0032 0xbe00c80ef0182) (w 0x58c01784890dc9 0x1822003c019000e 0xc0d5885901b6 0xbc00388610032)) (q (w 0xbc5e788570dca 0x5e2003c01901ea 0xd1419f896f018a 0xc0ef832518c6) (w 0x36fc63f844a805f 0x22543e581570222 0x24140178d5d0032 0x640038bcf080e)))) (q (q (q (w 0x4440368310805f 0x2b1c3e480eb000a 0x212c004878302c2 0x645e78407005e) (w 0x6ac45c4005800e 0x1c0018019011a 0x1f4404687d8805f 0xbc13688b8806f)) (q (w 0xdcc00187ab011a 0xbe00388bd0032 0x33c2bb82ed0fa9 0x1c00c86e707c6) (w 0x645e78407055a 0xbe003802f113a 0x41c067826d006d 0xdcc00180190f56))) (q (q (w 0x159c4ac83a4806f 0x32c36a8ec70aa6 0x31a419880a1018a 0xc15d8b0d0f56) (w 0x13fc3d5803704da 0x1c5e7840706e6 0xbc00188950032 0x1f7406788da805f)) (q (w 0x1c5e78407005e 0x33f2017c8950032 0x1eac63480a1018a 0xc01bc2bb161a) (w 0x151c2bb8c2a8083 0x1045988b411622 0x2f3c2038163005e 0xbe0028019000e))))) (q (q (q (q (w 0x10600380170031 0x19a46eb86a11a6d 0x17c19a876b0e36 0xd4c36f8a2b0f56) (w 0xea022c0030dc6 0x15dc3e4804503ba 0x10437383e3019e 0x217400280030032)) (q (w 0xbc430800710aa 0x1c0e8885480cb 0xf5c08c83fc80cf 0x139425580c30a8e) (w 0x4c40df86bf0712 0x1afc103878300ce 0x6ac42c803b011a 0x217442a80650082))) (q (q (w 0x1eac0028373005e 0x1600180070032 0x1042008c110155 0xda017c007000a) (w 0x100401780611162 0x1600280070006 0x2dba017c3411171 0x46436680c31892)) (q (w 0x151c2b387d5032e 0xcc436a8ac70ac6 0x243c784db0b9e 0x230400c8b81080e) (w 0x1c001802f000e 0x1d0c0458d588013 0x190409585530b26 0x10b436a8d970c7e)))) (q (q (q (w 0x22f43d586d30702 0xc1468331000e 0x21aa004cb810012 0x6400380050042) (w 0x280c45440098012 0x2600383310012 0xb84078807301a1 0x2d3c09d402181ce)) (q (w 0x159c0cb812b064e 0xc4cd86d50ac6 0xa4152802f8662 0xcc4020873b00c2) (w 0x1400c80030012 0x365c1a182b6806f 0x1eac4cd86d50ac6 0xc1468ec10662))) (q (q (w 0x742032c0370077 0xa940b1802101da 0xdc198873b00ca 0xc0048061000a) (w 0xba010c0190082 0xde00183310e76 0x14177858f0089 0x8ac24e40458012)) (q (w 0x1f6c37382eb0242 0x8400287ab0f96 0xcc400c80410e76 0x3b7a032c6bf0006) (w 0x33c43881210352 0x151c4f0804500ca 0x266c02f86d50c6e 0x10439d80210f56))))))) (q (q (q (q (q (q (w 0xc1988b170032 0x19635f80370012 0x21bc06780450fb1 0x10439d802100ca) (w 0xc1988b170032 0x11742564065806e 0x6144ac85530ace 0x17c36a804502fe)) (q (w 0x21dc0b182e100ae 0x1cec58b8065006e 0x1417787ab0662 0x8400c80410006) (w 0x10601d80378012 0x1d24107842b0759 0x4c42a98747037e 0x1b540fd89970c7e))) (q (q (w 0xbbc3d5899b03a2 0x8420c8061000a 0xcc458b873b006e 0x8602080090006) (w 0x217a017c5cf005d 0x1c7401286a1057e 0x20dc1b7811b04a2 0x22c43d58187010e)) (q (w 0x8419286d50ac6 0xe001800900c2 0xc456803b005d 0xe00480610042) (w 0x9a00bc029002d 0x6400288b1008a 0x5c00480610042 0x1c01080031ae6)))) (q (q (q (w 0x1b7a001c019000a 0x1eac2c78b0f02be 0x1b542a9899b0006 0x1401380090662) (w 0x2403080190042 0x3741cf82488007 0x160018397011a 0x1112003c0f30039)) (q (w 0x5e11480098006 0x14b40e4821b1c0a 0x1b0436285cd07b6 0x334c02640198006) (w 0x173436083d10c1a 0x29bc068401d8006 0x11cc62681e1124a 0x8140f38377053e))) (q (q (w 0x60436086c50b9a 0x2df412b40218006 0x10da013c03110c6 0x264104840b00d6) (w 0x3a017c00307a2 0x3e25a865b1396 0xc08186bd0339 0x8246bc800a806f)) (q (w 0x8f4163818107a2 0xf74212400b8006 0x13cc2368c4a8077 0xc06b80df01a2) (w 0x34429d8c508083 0xe5c1798415001a 0x1606e80050fca 0x12022c0030821))))) (q (q (q (q (w 0x1600181810d82 0x1ee4026ccc10169 0x7fc00980050f76 0xc02281810032) (w 0xc23180048027 0x4c20d87be800b 0x1e1c3d48349184e 0x4e022800505de)) (q (w 0xb8c50c804102ed 0x1e7431b83131452 0x157c40486d10daa 0x59404040418006) (w 0x2bac10181db03de 0x7fc0fc86e707c2 0x1401781810032 0x1af412340198006))) (q (q (w 0xb6c3ce80ff01f2 0x643df80210f72 0x1400980410f6a 0x6041778787008a) (w 0x14410040138006 0xf7411d80d1006a 0x105450482c90672 0x374171875305d2)) (q (w 0x6600181810d82 0x863dc8eef03cd 0xac3708a1b076e 0xc1a481810b9e) (w 0x1efc4768020805f 0x643d48349005e 0x8600180130302 0xc00f80a30159)))) (q (q (q (w 0x28a45378ab0805f 0xa7c2398c4d03c2 0x1ee42e6820503ce 0xbc3df825b0cb6) (w 0x7c3dd8125082e 0x604009851b0042 0xc17787870d82 0x21ac1cb82828027)) (q (w 0x1a010c003184e 0x1f92003c003072e 0x2542020c003186e 0x13240b085bd1092) (w 0x23b412088c10f1e 0x15e1a486e30aee 0x3402b88490105 0x22dc44e8b271892))) (q (q (w 0xbbc3c38041117a 0x8404680dd0026 0x1c43540218006 0x1e1c09240078042) (w 0x5f4142402185de 0x6c44a981e50572 0xc4c18c825516d6 0x18ac6d083ff1436)) (q (w 0xd2417787870dc2 0x11fc33b80418006 0x3746248b27001a 0x243434140578006) (w 0xdfc44680e30632 0x15dc2c28663051a 0x1bac37186e10082 0x11fc177878700ae)))))) (q (q (q (q (q (w 0x3746248b27001a 0xc1a480210086 0x16f42a380c680af 0x1f2c2ce81570992) (w 0x3124593800d146e 0x1e1202fc00301ba 0x21dc2e182070996 0x55c2ce805f0dd6)) (q (w 0x15c1528a370f96 0x10c5938c49001a 0x173c06e80070042 0xc00984ff0d82) (w 0x19dc6d089d2800f 0xd243dd82ef0f0e 0x8441e87be8043 0x4c00387a90692))) (q (q (w 0x1c1c02e8192800f 0xa5c38d8d5503ca 0xc0db827f06ae 0x110407c803a8043) (w 0x2c6c31b80210f72 0x157c68386d108a6 0x1b043da88e90f3a 0x19dc3d987bb06e6)) (q (w 0xc00f85cf0056 0x312c16a84a08043 0x1ee4362852d1cee 0x1e7417685771a8e) (w 0x13cc01086e707d2 0x86001801f0f66 0x1e1c07d855f1635 0x562015c7bb05de)))) (q (q (q (w 0x1c7c08a86d1013a 0x129c087802b06a2 0xbbc3c384b508d6 0x412015c7af0f76) (w 0x11ec5828c4b0076 0x1ed450e82d517f6 0x1ee401386c50056 0x13cc01087bf1a56)) (q (w 0x7c17786c10f66 0xbc3da40218006 0x7c1778787024a 0x96a013c0030042) (w 0xae17787870cb6 0xbbc3c38e9d1969 0xc04108402f8b0a 0xbc31f84af0da6))) (q (q (w 0x96c331848f0dc6 0x32d2017c2ef0f0e 0xd4410884af1c1a 0x123c12d8663005e) (w 0xac3dc801d0f5e 0x1eec01080270f7e 0x1e1c0098007003e 0x2afa003c00305de)) (q (w 0x4e17c82f50362 0x762768553022d 0x1601b80050f4d 0x1ebc35e81cb0015) (w 0x173c24a8461033a 0x62005c0030302 0x1b4a00cc003003e 0x1a7436a848b0e2a))))) (q (q (q (q (w 0xfbc67b803f141a 0x1ee418986bd14be 0x1e9c01c823d033a 0x11400587ab0032) (w 0x23fa002c003000a 0xc3d38447186e 0x11400cc4f30017 0xb1c59183908043)) (q (w 0x1c00180450042 0x9e486843c8043 0x1f2457981a70149 0x111c06e832b1402) (w 0xc01080070f4e 0x4e45e4836c806f 0x124029403b8006 0x105a01fcb230f12))) (q (q (w 0x10e28d87ab024a 0x2cc01f40538042 0x1ebc1e88e351626 0xfe00182c70076) (w 0x1b2c36a856703ed 0x1eac3d484390656 0x127a02bc0030f76 0x265c2c787bf086a)) (q (w 0x283424584ed00ae 0x1ee41f78a5f19ee 0x14c2d2803f0076 0x13fc2e780370072) (w 0xc0108007000a 0x72c0248062800b 0x8605f86d0800f 0x1441d440378daa)))) (q (q (q (w 0x60414d807d00c6 0xea201fc00303fe 0x18a024c0d100e2 0x82403e804900a2) (w 0x60436084150536 0xc01b40538006 0x3a456b831a806f 0x15e00186170b9a)) (q (w 0x349202fc787043d 0x18e44e814f0552 0x1d416580b705d1 0xfc3d481f903de) (w 0xc0ff81810d82 0x11bc0108ca4807f 0xc2d2800510d2 0xd41b187848043))) (q (q (w 0x105443380491a0e 0x25c421486c1003e 0xc00281ff0302 0xc4c0258ab080cb) (w 0x7e436a81ef0406 0x1b0403284710f52 0xc00281ff0302 0x4ea01fc045007e)) (q (w 0x33bc0dd82970732 0x8411b817d03ca 0x11bc65281b70da2 0x15c434887310e2) (w 0x19dc2d285cf003e 0x8600180050c2e 0x6ec6fa8c8d0275 0x8dc3568ba308ae)))))))) (q (q (q (q (q (q (w 0x12e652831f0da2 0x3244653866d002d 0x1734362852d0fda 0x1ee200bc0030d82) (w 0x5f40d180170096 0x1b441898637054e 0x1ec43dd8471194a 0x19dc00285cf0042)) (q (w 0x323200bc0030c2e 0x15e41d9815b1bea 0x2442dc86d108a6 0x219c439846f0043) (w 0x142d285cf10d2 0x11c401087ae8097 0x12c00f87b10f76 0x5c00180050b9e))) (q (q (w 0x111c01f86770f0e 0x7c43540178006 0x21c2010c0030f66 0x21dc4398423001e) (w 0x14c0018867000a 0xc00f84470f0e 0xe3c6958870807f 0x12e001801f10ee)) (q (w 0x2e0c2bc8c9f0025 0x75c08785b90027 0x21cc2d2846f17fa 0x12c4338869096a) (w 0x1e1c00f8877007e 0x8400b8005088e 0x25a01fc00300be 0x82402a800508e2)))) (q (q (q (w 0x12e00187bf0302 0x1ebc211800f0f71 0x1eec22387870096 0x1ea401080170f7e) (w 0xc002803f00be 0xe840948afa801f 0x115c1be8505004a 0x1b4425384530c7e)) (q (w 0x1eec2e784710daa 0x1e1c20c80050f62 0x111c01080170f7e 0xb040b840258006) (w 0x16e42bc837d121a 0xbec368810f1a56 0x1eec2e7847117fa 0x1ec43d7846b096a))) (q (q (w 0x1efc0078025000a 0x111c3c38017007e 0x3e001805f0042 0x7c6b940179872) (w 0x2f5c00180050a36 0x3e00b800f000a 0xc36089bb0bc9 0x1b0421f82e2802f)) (q (w 0x1e32012c003000a 0x7bc139826b1b52 0x105402480351766 0x17bc360818103fe) (w 0x143d8801f10d2 0x7c4348da10006 0xfe00180050f62 0xfc1a48bb307fd))))) (q (q (q (q (w 0x22c445a801f10d2 0xc3c380050f62 0x12e00182e4807f 0xcda02ac00305d1) (w 0xc17140578006 0x19e00180de80cb 0x1b0a034c003031d 0xc360406b8006)) (q (w 0x1c600182c680db 0x69a039c0030591 0xc4d940758006 0x1ee00182b480ef) (w 0x29e203fc00314b5 0xc3f240818006 0x21e0018ac08107 0x25c2045c0030bb5))) (q (q (w 0xc09f408d8006 0x2460018924811f 0x1af204ac00306d1 0xc01c40978006) (w 0x2660018b288073 0x2cda04ec0030ca5 0xc1ed40a18006 0x2a60018b26814b)) (q (w 0x20e2056c0030e99 0xc06e40b18006 0x28e00180a28167 0x60205bc00302cd) (w 0xc00f40b98006 0x2ee001819a803f 0xdb205ec00301a5 0xc20a40bf8006)))) (q (q (q (w 0x316001823c8183 0x4e2063c0030339 0xc0ca40c98006 0x33e00182e68197) (w 0x4ca008c0030021 0xc1b040d38006 0x35e001842281ab 0x113a06cc00308a9)) (q (w 0xc21c40db8006 0x37e001844681bb 0x122001c0030851 0x1b4060820901e6) (w 0x4b41bf40e58172 0x112073c349111a 0x2a7c02540eb9422 0xd40f7827100e6))) (q (q (w 0x17bc03680c10092 0x2f0201ac1ff0172 0x15842a78db102b6 0x199c3328a1b006e) (w 0xd243dd85cf0dc2 0xd40ff80b90f0e 0x2d744cf4037807e 0x80c0ed84810093)) (q (w 0xdc3d486e703f2 0x7fc05c85ef000a 0x3c01f80350f6a 0xde07787ca806b) (w 0x12e00f8da11a8e 0x1ce0db8a691ae5 0xd40258005003e 0x1a84160816e8097)))))) (q (q (q (w 0x254c0d287991436 0x3c60db8b2d0692 0x2a140d98b1b0819 0x1de44b386d108a6) (w 0x16fc25284db0a8e 0x27c2cd8a450f5e 0x173c6a384350f3a 0x3c43d487b50dce)) (q (w 0x1eec01f87870b9e 0x93401a800f0096 0xc5201ac03f0096 0x1d9c38b86d30fbe) (w 0x33fc2f889d08097 0x344450d804b08be 0xd2437186e10cce 0x1e1c2e780e5114e))) (q (w 0x7c43b88db0bde 0x1efc01f8061008a 0x173c078404b806a 0x1efc00f887711b6) (w 0x1fe03f831081e3 0x1e1c01a80f10095 0x35807e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,74357830277400644480991272),(2,1876181),(3,1044935729870856232),(4,9076897086833690337467),(5,117112082710582),(6,14631420108),(7,15369420897),(8,1080987619117228185),(9,2150175607069564678944539910963241),(10,70126183936238790938525736),(11,1044961022799282268),(12,118211795664950),(14,6107619359),(15,1581209),(16,14362001472),(17,72846340961486832418758809),(18,1044961021054648484),(19,2292135138601104507996916848902185),(20,1013416031312281672),(21,508965038922063927),(22,954849988260298817),(23,34156065505710204527239209),(24,123709488275657),(25,77378373745325516384477342),(26,1031424377743007799),(27,968379483269103646),(28,15504023735),(29,14295687321),(31,1031424377742852151),(32,64380760635170865161887785),(33,1835095),(34,15369683030),(35,8892344059559316684945),(36,1153027619224346716),(38,32040334681459704954626110),(39,819741999439028278),(41,8449577170191992954920),(42,134152365310100),(43,12953559213),(47,12214607937),(48,712789),(49,4340930863237284898318500407730217),(50,12617810068),(51,14295408773),(52,1315075283132653572),(53,2007253),(54,2007269),(55,2292174756309397353416185234898948),(56,1499315),(57,7896161332228719566889),(58,15369281669),(59,134153036554404),(61,12953559214),(62,110511187370024),(63,110511657312409),(64,118211795820677),(65,120960709206169),(66,8855477612803689996489),(67,125906363555973),(69,55531847458889),(70,9113736533434378551460),(71,905311496703254592),(72,14295728275),(73,33854018585813373099032620),(74,125907034955959),(75,14295408774),(76,596759038729724023150615363766),(77,504459240137039927),(78,1080982121559097497),(79,8892344071655152689311),(80,117108257136773),(81,132506252222623),(82,132506655170733),(83,132506789158952),(84,123709756711065),(85,1013427578130317376),(86,84122639843412),(87,1080950779504418881),(88,55531847458884),(89,14295441557),(90,262474421710517902988297093150),(91,4169455084906666565636),(92,15369281576),(93,11074052136),(94,12281454625),(95,120960574742681),(96,134151425695891),(98,125906699345960),(99,125906363514920),(100,117110606323865),(101,1085495065156059176),(103,117112082677908),(104,9798992004),(105,77380329352431345463648296),(106,959367336212602920),(107,8855477612802817458216),(108,15301640256),(109,15435874368),(110,864774698922590249),(111,12214337590),(112,277331515718277365468026486828),(113,77379554490030681598992417),(114,69521684205011369538560040),(115,51131653218352),(117,125908443373588),(132,64078898088137530930643009),(134,17614339972784909714679224528248799298),(143,423388398456643617),(157,33853944789819433645621292),(161,105563720261665),(163,532511),(164,277332120254960645426268094510),(168,508960088569397265),(174,6913040461),(180,17614218290706688381977924330357768212),(182,279806489213087318844291514399),(185,884801),(193,463926290647719977),(196,454889953395261445),(220,53881774465043),(224,7583809583),(226,100617059360808),(233,33853833920188962692202512),(234,819750800901324841),(236,1035923583015108649),(237,70126183859674299409661992),(241,12819292312),(247,1044931881580167208),(248,106114751782952),(250,106114751537192),(252,132504104607784),(254,4362469407),(255,132506789388328),(256,792724804889280552),(260,128108474212392),(262,14429904926),(265,32039928803546089866297350),(268,132506789404712),(270,35738289045525),(271,6510100545),(272,72846304040971588737376296),(273,968373985710882846),(276,12483674284),(278,32989308706842),(279,477434891244937247),(280,7932919690944290742326),(293,5302198340),(297,827469),(301,4169459614897324703799),(302,6778691657),(304,14228324417),(305,7584170085),(307,1819512527936528433),(315,14610298719827592028177),(319,56629010030633),(324,62126769553453),(331,277330607695589446404865884176),(332,8892267502764704342056),(334,1153045206041075745),(337,8892235975917911023656),(338,7084238830028674629696),(340,14942340134596451516481),(345,436900846203306001),(374,6308683807),(379,477437640024006711),(383,17613751703668870946134825588492484612),(390,118210386387008),(391,105565397893184),(392,10671562884),(403,35737148137504),(406,72846230253995293899169938),(419,58337607492815641633226815),(435,262474421895003363621527306284),(437,630853),(446,262472608174210034201818226732),(449,14363033752),(450,277329399876718607331272179758),(454,6308945999),(467,4169441598849547780161),(475,4095641102958794825772),(479,6778691661),(483,4990062091780815136696132941717512),(486,684608722857107518),(487,53332018741279),(495,954875284611965060),(496,9445818456958974992544),(511,33853834118356693554806844),(512,117661972742198),(519,279808000481118873212244410412),(523,15034138720),(525,7583834167),(526,87421443186728),(531,1080982118740410500),(536,144291854118722097375731950729916395347972),(537,62126769381408),(538,106113677393950),(544,9003096605238333579460),(545,15053020595190753755202),(548,33853612680863316370112556),(553,753709),(563,8892290022962065776680),(564,7181353025),(568,116558433886301),(574,73752887671166672938516612),(576,14228324445),(599,62127574949896),(600,55530505183249),(606,126458200227942),(608,2271892347914856037619194541916176),(662,1085494519158989007),(689,4362567727),(694,807167736395659413863899660294),(713,2150173131189928875084353894891550),(732,53332488609865),(755,1062977070777794724),(772,131955824992388),(831,508967238281019458),(888,116558232887380),(890,1787965337157812228),(892,1751958533056086060),(893,1823994134176776196),(902,77380144857964065150337196),(910,1819512527466643500),(911,1842030525603495980),(920,436884901674164241),(927,3252551),(928,262469585269297623928708382764),(931,14610298737421724516418),(932,218259904036963),(933,224307217989731),(963,1491011),(981,67),(995,40546139672627045694669582568007467156),(1016,262472305868972654000351985694),(1018,864791744037814336),(1020,3910988997042844803076),(1028,6510313503),(1054,62126769553449),(1060,117660629778493),(1089,17614339910879444347209587409404887046),(1131,6107603012),(1140,6510010399),(1142,7584145470),(1148,55531444805705),(1158,34156176199688194714189870),(1160,6308765751),(1169,262470492037476332793191841836),(1184,963870935839588382),(1189,4362526752),(1193,35737819299878),(1201,35737349390367),(1215,753729),(1216,4362526768),(1222,8412616123095850721344),(1223,1080989267109191734),(1238,8412616117598292582454),(1242,53881573171255),(1252,53332622876704),(1257,4132548110150963568702),(1262,7584129116),(1269,794655),(1272,53332488495135),(1273,12886450351),(1274,8302025743298779676831),(1280,5839003679),(1293,4362584109),(1301,770095),(1307,5838921759),(1317,7584129084),(1334,5838979103),(1338,6778527789),(1365,1080973871933423697),(1391,4362526751),(1400,495452590638030889),(1405,53332421550112),(1415,6308716575),(1418,15301746755),(1421,753723),(1422,7584055341),(1423,401455),(1426,119988322814690197361541124),(1429,7181475876),(1439,55531578957860),(1447,4362559520),(1452,328789163828887569),(1454,1548380),(1455,7181475908),(1461,33854018585804027250196524),(1472,794689),(1485,2150098843603716459575852614696964),(1493,508942496182009897),(1494,55531042086985),(1497,116561118134333),(1504,7248289851),(1518,87971199090823),(1533,1098999269787607236),(1534,7583998029),(1542,696385),(1554,4362584096),(1555,6510092343),(1563,1810497),(1583,114905475432540),(1584,7248535643),(1587,508967236401635369),(1595,1049465172316979241),(1597,53330676531260),(1601,7584129089),(1615,262470492037476332793527459884),(1655,33539064520742),(1658,62129521336386),(1667,6510157841),(1669,262472003526792244406432153644),(1685,62129319632937),(1699,56628540153887),(1705,12684501093),(1716,8892371100951109099721),(1718,9076870068535266394247),(1721,117661972824128),(1735,6778798125),(1739,7583948848),(1740,7584202829),(1744,56629211357225),(1746,47833118335007),(1752,262471398990104467996261335084),(1779,83572548182049),(1816,35737282355232),(1821,8892393620597372223599),(1824,5903647235698736742416),(1852,7181353014),(1870,4161232951),(1896,62129319714871)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2690536 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2dac004824f0451 0x18dc3268bc1001a 0x286c32c848b0132 0x21b41a486e11222) (w 0x29400f852d0d8a 0x1ed446584170b9a 0x3c002806d118a 0x9cc4c04009806a)) (q (w 0x9400189f303b6 0x7fc060832d011a 0x7c002806d0172 0xc6419480928007) (w 0x361ff86e30dc2 0x961a488d513a5 0x35b4006824f03a9 0x1b8432c862b0c02))) (q (q (w 0x173430586c50f0e 0xc3c38349004a 0xbe2001c0350012 0x1b8432c8601035e) (w 0x1b1407787cb06b2 0xc43885cd0c16 0xffa001c01f006a 0x35cc45e83491092)) (q (w 0x1e1c00280610006 0xe00f803f006a 0x116437083570275 0x110404c83df0cb2) (w 0x5c229863700ea 0x35a42408b1b0da2 0x173430580610f66 0x1b42e780030f72)))) (q (q (q (w 0x2401a803f000a 0x5e00280d68007 0x286c304801b0ff2 0x1841a488c1010a) (w 0x23643df801f10ee 0xd4004800311b6 0x18ac3f84003807e 0x164c1c240098dc2)) (q (w 0x214a00dc5610a9e 0x37c0018005181a 0x106c43640038006 0x3c00187b5003e) (w 0xc76888ae804b 0x3e42134035800a 0x18dc3ce85e707aa 0x1e1c370867f06b2))) (q (q (w 0x2e43dd80030cee 0x3943dc865b0412 0x303401a403f8006 0x23b41ac8036806b) (w 0xc00f803510e2 0xd1c0fa8aaa806b 0x120436a83130726 0x23b419e8359086a)) (q (w 0x196c76886df0f52 0x3c00280350f72 0xd601f80030cee 0x1401a808501ad) (w 0xd601280030cee 0x319a01fc28d03f9 0x702025c4a90cc2 0x6e459240758692))))) (q (q (q (q (w 0x20f2046c74905f2 0x24e00180350692 0x24c1ac88ed01b5 0x7c15240998006) (w 0x29600285cf0f62 0x1ee206bc01f006d 0x19840b440db9a56 0x36a072c6e10dc6)) (q (w 0xd4049809901ae 0x7c3d740998006 0x264042809310ce 0x2160018677004a) (w 0x318433c867b078d 0x1b8437180090cb2 0x7c3d840db895e 0x3ce002886901e3))) (q (q (w 0xeec2b640fb8126 0x1cfc046800100ba 0x16442c4862b0e8e 0x2361ac82ed0dc2) (w 0x14c402d805d00dd 0x704072800901b6 0x142a004cbfd0dc6 0x1bea02dc3bb019a)) (q (w 0x6e402d80b70862 0x2c7438f871d0e96 0xd441ab85650da2 0x23406b87bb0012) (w 0x1b1428d85ef17fa 0x2642e6808501f6 0xd400787870b9e 0xdfa004c0930006)))) (q (q (q (w 0x7bc3e982730282 0x29403e83490022 0x226c10480b90706 0x184022400f800a) (w 0x940018677001e 0x2ecc5d5400f8012 0x1405283730692 0x1412008c00f0006)) (q (w 0x24342f184e90762 0xc6420786d10c6e 0x18343708d970512 0x1d45d588bb0b9a) (w 0x22741a4828d1da2 0x4403088bd0156 0xc3c3800500da 0x3e0078009004a))) (q (q (w 0x22c401580170979 0xc33b800500c2 0x24022800f0832 0x87407382128023) (w 0xb0c11982fe8057 0x254c0f28cef00ba 0xd24015403583d6 0xd245d58035036a)) (q (w 0xc146804b00ea 0x22f401280ab0022 0x3c00280091152 0x35cc36e8910804b) (w 0x1ec400f825b005e 0x1e1c00280611162 0x3c00180110012 0x19dc00b4009804a)))))) (q (q (q (q (q (w 0x8c4476400f8006 0xc029800f10b6 0x3e00487a701be 0x3c111803f01bd) (w 0x100400487a70006 0x1a001c009000a 0x22d43d880ad03fe 0xc06380b9000a)) (q (w 0x21c06080d0800f 0x2600180b900da 0x3e0018b5d0189 0x1e00380118aca) (w 0x240028481001d 0xe9a004c0030206 0x24454887d1162 0x1c0018039115e))) (q (q (w 0x30c0754007800a 0xc0038009018e 0x7143788200800f 0x14434807b03e2) (w 0xc06380c50172 0xa003c011000e 0x143d8800981ea 0x173c1958448801f)) (q (w 0x3c7188b4f064e 0x3e0038003017a 0xbbc007800901b9 0x114003800306e6) (w 0x9d414080e0801f 0xe04369837b0daa 0x2f400385cf0656 0x21f445783a70006)))) (q (q (q (w 0xc01c80051162 0x3e0078061001e 0x50c4e4401181e6 0x7c3e5886d0b06) (w 0x1ed200bc011001e 0x1eac00b879d079e 0x1240ec40178022 0x1b9c17e81030902)) (q (w 0x243d487bf012a 0xe40388005002e 0xc364800f000e 0x3664320816c800b) (w 0x1e7432d88ed0cfe 0x39e400280090f72 0xc01c82ef008a 0x18400840058f56))) (q (q (w 0x1140808004800f 0x1e72001c003000e 0x163d487bb045e 0x1e041854713e1) (w 0x50c003894b0f91 0x1c40487ca800f 0x1e1c00280830a8e 0x22f411787d4800b)) (q (w 0x163c3800510d6 0x21b4003cadf0fad 0x22aa002c00510ae 0x1445888690212) (w 0x99c1bf40058f0e 0xd240a782a918f6 0x309c07787a68013 0x46004889a801f))))) (q (q (q (q (w 0x136421d83d30621 0x1e3c03180790c22 0x5e6d088bb0e62 0x22405d83d30079) (w 0x1fc06581530622 0x2cc03e80a708ce 0x26004889c804b 0x22f400b88bd004a)) (q (w 0x21543d988a91182 0x1ea2007c787001e 0x14007886b01de 0x5e07787b4801f) (w 0x16002800f116e 0x1ac03380bb00a9 0x22dc07a87b4801f 0x1418780051702))) (q (q (w 0x13cc613800a800b 0x54c33b809c8017 0x441a481510f1a 0x214c47487d30f0e) (w 0x1400587b11162 0x54c03f80088017 0x22f447487d50f66 0x21541a481510f1e)) (q (w 0x2600287870016 0x1ed4041854713b9 0x22ac45b80031186 0x1f2a004c0050012) (w 0x212c3d480ef11d2 0x26004886b10da 0x2e07a8b810f69 0x2407a87a90012)))) (q (q (q (w 0x1ecc6a980c88023 0x22a4012c0031172 0x1600280090022 0x1fc2003c00710ad) (w 0x1a004c8f9077e 0xaca003c05f002e 0x23c0a140118b02 0x160c01b4017827a)) (q (w 0x5e43680171392 0x21bc00b808b10cd 0x1c001886d0f52 0xc340058005800a) (w 0x220410f4005800a 0x16002886b116e 0x25c06880bb00c9 0x3e406840078122))) (q (q (w 0xc4c07f80068017 0x157c404879d0daa 0x342003c01f0f62 0x1c00240178176) (w 0x1c00f87b4800f 0x3fc0054007800a 0x317c34a400b8102 0x2bc413f86590dba)) (q (w 0x1b4431b87b918ee 0xd5c5b5402b8006 0x17bc00986e30dbe 0x16e43bc82af0056) (w 0x191400587af1a0e 0x1b4458d87bf0c8e 0x23a43ce855f19ea 0x36400f87bb0f56))))))) (q (q (q (q (q (q (w 0x2e001800506e6 0x37c08089eb0f39 0x7c1b987b10016 0x7c3da8007000a) (w 0x15e408f4007800a 0x38ec370400b95f6 0x442d98c9f094a 0x102415187791bce)) (q (w 0x18dc00583670f72 0x1b441d881f9014e 0xc7c1df80b10f7e 0x1e1c36a8cf50666) (w 0x1eec1b980d905de 0x7c2388003003e 0x2e002800709fe 0x364005808b0f5d))) (q (q (w 0x14003801f06e6 0xf3c3ce400b8006 0x463d580df0202 0x1c005801f06e6) (w 0x1400f87b5000a 0x9dc02c86f48017 0x7940f48b1f052e 0x17440dc89b51736)) (q (w 0xdf428283c30baa 0xefc36889dd08a6 0x1eec3d584ff08e2 0xc1b980d9003e) (w 0x4600f83730022 0x4e6d881830035 0x1c00580110f69 0xdcc0108005003e)))) (q (q (q (w 0x7c3df4005800a 0x2e4398cf4800f 0x5a002c0430009 0x1f4205801501d2) (w 0x4626a8299014e 0x22242d28adf0169 0x3640028349119e 0x2a43e340158006)) (q (w 0x1ac27980310166 0x184401140178006 0xd2400a89d28037 0xc467888901b2) (w 0x216407a87b6802b 0x5600188b9002a 0x55c011c41d0221 0x1406c8a010fb2))) (q (q (w 0xae00187b70166 0xd24020858b0dc5 0x1edc05980d9005f 0x5403088ad0056) (w 0x28043ec40318006 0x364018885901da 0x5600180150f6e 0x1694370862b0099)) (q (w 0xc61a487ab000a 0xd607780170fb5 0x1401a88bd07fd 0xd2401883cc806b) (w 0xc456f832b006a 0x2152018c3490f56 0x51c3ce40198032 0x2fa01ac10101ea))))) (q (q (q (q (w 0xd43d98039986e 0x42018c0310032 0x9743e840118442 0x3bc00a8adf0fa6) (w 0xf600282ef0022 0x3bc0a3820d0f91 0x227201ec031007a 0x1f540ab800900fe)) (q (w 0x5400285a515be 0xfe1a488a9117a 0x1624006815d1245 0x1b843718b1f0916) (w 0x29d45a7834f12c6 0x22f4006c941002a 0xf401f8401017a 0x22d201ec0310f56))) (q (q (w 0xf6018803d181a 0xfe00a8da10135 0x169400d80b510b5 0x244284041800a) (w 0x11a400285a50082 0x135461b89f48083 0x110a021c00502ae 0x26b45d6824b11ae)) (q (w 0xd0c38f804310a2 0x214c3e48041069a 0x51c001846914ea 0x1eac01f80f510c2) (w 0xfe00a803d0062 0xf41b980730135 0xf6018803f002a 0xf420080bd0019)))) (q (q (q (w 0xc43d58469007e 0x340188260801b 0x33c15c82f4801b 0x97443484f30166) (w 0x443e5886706b2 0xbbc002801f01de 0x6c458f8b588023 0x2eb408681490982)) (q (w 0x6c4348867131a 0x16442c48871002e 0xd641768d470dc2 0x21cc00287ab0b4a) (w 0x8400f88770022 0xdc0018015001a 0x46006801f0042 0x7c00880f51095))) (q (q (w 0xd9a008c00d0042 0x17240ae8d8f1d3a 0x5e1ac86e30b12 0x1ee200dc0570065) (w 0x19643868219002e 0xd643dd87ab0dc2 0x7e4051801b0f3a 0xc00286e705de)) (q (w 0x2c7c0c487f88037 0x540a4820b0362 0x16442c4801706b2 0x1eac1ac82ed0dc2) (w 0x1efc00d82530f76 0x5400680110f52 0x327c0098452802f 0x23e4125835706a2)))))) (q (q (q (q (q (w 0x1ec43d783b90012 0x10d43ce83e1013e 0x169400d8253002e 0x1eec00a80210f56) (w 0x343d487bf0dce 0x33a004c011000a 0x9743d884f3012e 0x1b240f182fd00a2)) (q (w 0x2406f80710052 0x5400280110f52 0x8b2004c00d0042 0xedc720400d8246) (w 0xdec1ff813d0296 0x2cc1958a1b0dc2 0xd246d287dd0fa6 0xb2008c00900c2))) (q (q (w 0x1eac008804f0076 0x8a008c00900c2 0x74a009c1570166 0xde40a58123045a) (w 0x2ecc50d8c250daa 0x18445883730692 0x5e00280090026 0x5c00dc0ed0801)) (q (w 0x1428d80110026 0x3468540178012 0x159c1a4891106f6 0x342006c32b0ac6) (w 0x1c400780fd01ee 0x1e744bf800d0f4e 0x1eec3d88a0114ea 0x5403087ab002e)))) (q (q (q (w 0x3543fa400d8012 0x4c3e58a3701be 0x146c002801f1ae6 0x191c1f78740801f) (w 0x1de436987b90962 0x34c02383130d8e 0xcf406f83950052 0x29b451b8b0f1456)) (q (w 0x28c0fc879d0b1e 0x1ec43d4806b0dce 0x1eac006800f0f76 0x240028061002a) (w 0x3e0178008801b 0x11f2008c0110f39 0x4445ee807f0142 0xc03580b302ae))) (q (q (w 0x8e6d082f6802f 0xa63dd87ab0f4e 0x154c685838d0885 0x2d3c38f897f0ace) (w 0x1eec01480bd1c62 0x29d40028011002e 0x2400a800d1402 0x8c00d40118f56)) (q (w 0x443d888b10fa6 0x2804030851b0f56 0x1f2a006c009001a 0x1ea2008c79d003e) (w 0x7c439401b8146 0x363c1b340238f76 0xe340a440298b92 0x2c3c36f801d0052))))) (q (q (q (q (w 0x8c3d5858f1456 0x5600a800904a6 0x5400880170035 0x35ca008c00d000a) (w 0x18428d801101e2 0x2ba006c00d0012 0x22d4059800f0026 0x34004800500c2)) (q (w 0x3c01c8860801f 0x340048061116a 0x21da004c00d0f7e 0x1e0068009000e) (w 0x1b8c36a829d06f5 0x1bac1a4832b000a 0x261b980070cee 0xc641948db110a5))) (q (q (w 0x1b4c00c86630cc2 0x39e44c786d10cfe 0xc3d580070cee 0xca420740098012) (w 0x1b4c368867f0632 0x22e401286391152 0xbbc73c87ab000e 0x2401a80030012)) (q (w 0x1be438180688013 0x3e00f87b6801b 0x1c004800b10dd 0x3a005c0030f0e) (w 0x33d2005c00b0006 0x33d4003400f8046 0x2fea008c7870016 0x2d7c45883b100d6)))) (q (q (q (w 0x18e436885470022 0x1b442b280070016 0x2e00580070c72 0x98c001800901b1) (w 0x2c1778e79000e 0x2c00480208017 0x18401588ac8013 0x220a005c0030012)) (q (w 0x175c006869f0002 0x198c685836b167e 0x1b8c18c83290c56 0x18e436886d30dc2) (w 0xd240038ed10012 0x38c01340018016 0x16145d5837f0632 0x1b8c6cb86630aee))) (q (q (w 0xd24000828d0dc2 0xdcc3758009000a 0x5ca000c0070cee 0x19dc3c38001131e) (w 0x2a000c003000e 0x2f421980071906 0x364000c0070002 0x1e1c00740058006)) (q (w 0x60008005000e 0x1c0028b1519e9 0x1ac03b40038006 0xc59588b102fa) (w 0x40028a4b0626 0x48061000e 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  intro h12 h14 h28 h44 h52 h58 h59 h60 h62 h63 h64 h75 h92 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690536 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3998,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1036 u92 92),Z1791,Z2642⟩,⟨⟨Z189,Z4083,Z189,Z189⟩,Z1193,(R u37 Z1959 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u75 Z557 75),(R u21 Z1452 21),Z2124,Z3351⟩,⟨Z895,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u63 Z2390 63),Z3901⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4023,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1066 85),(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2697 u124 124)⟩,⟨⟨Z353,Z4106,Z353,Z353⟩,Z1219,(R u101 Z2000 101),(R u57 Z2928 57)⟩,⟨(R u14 Z674 14),Z1511,(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3545⟩,⟨Z926,(R u37 (R u1 Z1666 1) 37),Z2426,(R Z3921 u12 12)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4042,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1107 85),(R u37 Z1885 37),(R u62 Z2768 62)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4129,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R u57 Z1248 57),Z2035,(R u121 Z2981 121)⟩,⟨(R u14 Z780 14),Z1556,(R u101 Z2316 101),Z3649⟩,⟨Z959,Z1730,Z2485,Z3961⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4061,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1158 85),(R u37 Z1910 37),(R u63 Z2814 63)⟩,⟨(R Z506 u78 78),Z1332,Z2060,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z821,Z1582,(R u62 Z2346 62),Z3774⟩,⟨Z992,Z1761,Z2583,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4003,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1041 u92 92),Z1799,Z2646⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4087,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1197,(R u37 Z1970 37),Z2896⟩,⟨(R u75 Z564 75),(R u85 Z1478 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3493⟩,⟨Z899,Z1641,(R u63 Z2398 63),Z3905⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4027,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R Z1075 u69 69) 85),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z403,Z4114,Z403,Z403⟩,Z1225,Z2017,(R u121 Z2932 121)⟩,⟨(R u14 Z683 14),(R u62 Z1515 62),(R u75 Z2214 75),Z3560⟩,⟨Z930,(R u101 (R u65 Z1692 65) 101),Z2439,(R Z3925 u12 12)⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4046,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u85 Z1111 85),(R u101 Z1891 101),(R u62 Z2773 62)⟩,⟨⟨Z469,Z4136,Z469,Z469⟩,(R u121 Z1268 121),Z2045,(R u121 Z3041 121)⟩,⟨Z787,(R u63 Z1560 63),Z2330,Z3666⟩,⟨Z969,Z1737,(R u57 Z2490 57),Z3965⟩⟩,⟨⟨⟨Z176,Z4068,Z176,Z176⟩,(R u85 Z1168 85),(R u101 Z1932 101),Z2829⟩,⟨(R u75 Z542 75),(R Z1338 u92 92),(R u57 Z2070 57),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,⟨(R Z826 u78 78),Z1591,Z2356,Z3820⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1770,Z2591,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4008,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1052 21),Z1811,Z2679⟩,⟨⟨Z333,Z4092,Z333,Z333⟩,Z1202,(R u101 Z1985 101),Z2906⟩,⟨(R (R Z617 u92 92) u108 108),Z1496,(R Z2165 u108 108),Z3501⟩,⟨Z906,Z1652,(R u63 Z2402 63),Z3909⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4034,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1080 21),(R Z1865 u108 108),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u1 Z414 1),Z4118,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1229,Z2024,(R u121 Z2936 121)⟩,⟨Z724,(R u62 (R u14 Z1519 14) 62),(R u37 Z2278 37),Z3613⟩,⟨Z941,Z1712,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3929 u12 12)⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4053,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u21 Z1130 21),(R u101 Z1896 101),Z2795⟩,⟨⟨Z479,Z4143,Z479,Z479⟩,(R u121 Z1280 121),Z2051,(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z797,(R u63 Z1566 63),(R u14 Z2336 14),Z3690⟩,⟨Z980,Z1752,Z2547,Z3969⟩⟩,⟨⟨⟨Z181,Z4072,Z181,Z181⟩,Z1180,(R u101 Z1936 101),(R Z2853 u127 127)⟩,⟨(R u75 Z546 75),Z1352,Z2086,Z3318⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1605 u127 127),(R (R Z2379 u78 78) u126 126),Z3825⟩,⟨Z1018,Z1774,Z2613,Z3990⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4019,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1061 85),Z1818,Z2686⟩,⟨⟨(R Z347 u69 69),Z4096,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1213,(R u101 Z1995 101),Z2910⟩,⟨(R (R Z665 u69 69) u78 78),(R u62 Z1504 62),(R Z2169 u108 108),Z3519⟩,⟨Z922,Z1656,Z2413,Z3913⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4038,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1103 85),(R Z1869 u108 108),(R u62 Z2764 62)⟩,⟨⟨(R u65 Z437 65),Z4125,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1235,Z2030,(R u121 Z2943 121)⟩,⟨(R u75 Z769 75),(R (R Z1550 u78 78) u126 126),(R (R Z2299 u61 61) u173 173),Z3641⟩,⟨Z946,Z1726,Z2476,(R Z3933 u12 12)⟩⟩,⟨⟨⟨Z147,Z4057,Z147,Z147⟩,(R u21 Z1142 21),Z1905,Z2806⟩,⟨⟨Z499,Z4150,Z499,Z499⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2056,(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190)⟩,⟨Z811,(R u63 Z1572 63),(R u14 Z2342 14),Z3756⟩,⟨Z985,Z1756,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3973⟩⟩,⟨⟨⟨Z185,Z4079,Z185,Z185⟩,Z1189,(R u101 Z1940 101),Z2862⟩,⟨(R u75 Z551 75),(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155),(R u121 Z2102 121),Z3323⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u63 Z2385 63),(R Z3895 u12 12)⟩,⟨Z1027,Z1784,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4000,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1037 u92 92),Z1796,Z2643⟩,⟨⟨Z190,Z4084,Z190,Z190⟩,Z1194,(R u37 Z1960 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u75 Z558 75),(R u21 Z1458 21),Z2135,Z3488⟩,⟨Z896,Z1634,(R u63 Z2392 63),Z3902⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4024,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1068 85),(R (R Z1841 u52 52) u164 164),(R Z2698 u124 124)⟩,⟨⟨Z400,Z4107,Z400,Z400⟩,Z1221,Z2009,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u14 Z675 14),(R u14 Z1512 14),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3550⟩,⟨Z927,(R u37 (R u1 Z1672 1) 37),(R Z2434 u127 127),(R Z3922 u12 12)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4043,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1108 85),(R u37 (R Z1888 u5 5) 37),Z2769⟩,⟨⟨Z459,Z4133,Z459,Z459⟩,(R u57 Z1251 57),Z2042,(R u121 Z2982 121)⟩,⟨(R u14 Z781 14),(R u63 Z1557 63),(R u101 Z2317 101),Z3661⟩,⟨Z962,Z1732,(R Z2486 u108 108),Z3962⟩⟩,⟨⟨⟨Z172,Z4065,Z172,Z172⟩,(R u85 Z1159 85),(R u37 Z1911 37),(R u63 Z2815 63)⟩,⟨(R Z507 u78 78),(R Z1335 u92 92),Z2061,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z822,Z1584,(R u14 Z2347 14),Z3810⟩,⟨Z995,Z1762,Z2588,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4004,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1044 21),Z1800,Z2674⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4088,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1199,(R u37 Z1972 37),Z2901⟩,⟨(R u75 Z592 75),(R u85 Z1481 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3495⟩,⟨Z901,Z1646,(R u63 Z2399 63),Z3906⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4028,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1076,Z1845,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z404,Z4115,Z404,Z404⟩,Z1226,Z2020,(R u121 Z2933 121)⟩,⟨(R u14 Z684 14),(R u62 (R u14 Z1516 14) 62),(R u75 Z2215 75),Z3561⟩,⟨Z932,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3926 u12 12)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4050,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1112 85),(R u101 Z1892 101),Z2776⟩,⟨⟨(R u14 Z476 14),Z4137,(R u14 Z476 14),(R u14 Z476 14)⟩,(R u121 Z1271 121),Z2046,(R u121 Z3150 121)⟩,⟨(R u14 Z791 14),Z1561,(R u62 Z2332 62),Z3668⟩,⟨Z970,Z1749,Z2511,Z3966⟩⟩,⟨⟨⟨Z177,Z4069,Z177,Z177⟩,(R u85 Z1169 85),(R u101 Z1933 101),Z2838⟩,⟨(R u75 Z543 75),Z1339,(R u57 Z2074 57),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩,⟨Z830,Z1596,Z2366,Z3821⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1771,Z2592,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4010,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1057 21),Z1813,Z2680⟩,⟨⟨Z334,Z4093,Z334,Z334⟩,Z1203,(R u101 Z1986 101),Z2907⟩,⟨Z618,Z1500,(R Z2166 u108 108),Z3505⟩,⟨Z908,(R Z1653 u92 92),Z2404,Z3910⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4035,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1081 21),(R Z1866 u108 108),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u1 Z415 1),Z4119,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1230,Z2026,(R u121 Z2937 121)⟩,⟨Z727,(R u62 (R u14 Z1520 14) 62),(R u37 Z2281 37),Z3632⟩,⟨Z943,Z1723,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3930 u12 12)⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4054,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u21 Z1131 21),(R u101 Z1898 101),Z2798⟩,⟨⟨Z488,Z4144,Z488,Z488⟩,Z1288,Z2052,(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z808,(R u63 Z1569 63),(R u62 (R u14 Z2339 14) 62),Z3703⟩,⟨Z982,Z1753,Z2548,Z3970⟩⟩,⟨⟨⟨Z182,Z4073,Z182,Z182⟩,Z1182,(R u101 Z1937 101),(R Z2856 u127 127)⟩,⟨(R u75 Z547 75),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2093 121),Z3319⟩,⟨(R u21 (R u1 Z849 1) 21),Z1606,(R (R Z2380 u78 78) u126 126),Z3854⟩,⟨Z1019,Z1775,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3991⟩⟩⟩,⟨⟨⟨⟨Z35,Z4020,Z35,Z35⟩,(R u85 Z1062 85),Z1822,Z2689⟩,⟨⟨(R Z348 u69 69),Z4103,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1215,(R u101 Z1996 101),Z2911⟩,⟨(R (R Z666 u69 69) u78 78),(R u14 Z1506 14),Z2170,Z3521⟩,⟨Z923,(R Z1657 u92 92),Z2415,Z3914⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4039,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1104 85),(R Z1870 u108 108),Z2765⟩,⟨⟨(R u65 Z441 65),Z4126,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1239 57),Z2031,(R u121 Z2944 121)⟩,⟨Z774,(R (R Z1551 u78 78) u126 126),(R u101 Z2304 101),Z3642⟩,⟨Z954,Z1727,(R Z2482 u108 108),(R Z3934 u12 12)⟩⟩,⟨⟨⟨Z151,Z4058,Z151,Z151⟩,(R u21 Z1144 21),(R u37 Z1906 37),(R u63 Z2811 63)⟩,⟨⟨Z500,Z4154,Z500,Z500⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2057,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z812,(R u63 Z1573 63),(R u62 Z2343 62),Z3765⟩,⟨Z988,Z1757,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3974⟩⟩,⟨⟨⟨Z186,Z4080,Z186,Z186⟩,Z1190,(R u101 Z1941 101),Z2863⟩,⟨(R u75 Z554 75),(R u75 Z1384 75),(R u121 Z2106 121),Z3325⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2387,Z3897⟩,⟨Z1028,Z1785,Z2630,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4001,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1039 u92 92),Z1797,Z2644⟩,⟨⟨(R u14 Z262 14),Z4085,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1195,(R u37 Z1961 37),Z2888⟩,⟨(R u75 Z559 75),(R (R Z1470 u61 61) u157 157),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3489⟩,⟨Z897,Z1635,(R u63 Z2394 63),Z3903⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4025,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1069 85),(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2699 u124 124)⟩,⟨⟨Z401,Z4109,Z401,Z401⟩,Z1222,Z2011,(R u121 Z2930 121)⟩,⟨(R u14 Z677 14),(R u62 Z1513 62),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3551⟩,⟨Z928,(R u37 (R u1 Z1677 1) 37),Z2435,(R Z3923 u12 12)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4044,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1109 85),(R u101 Z1889 101),(R u62 Z2770 62)⟩,⟨⟨(R u14 Z465 14),Z4134,(R u14 Z465 14),(R u14 Z465 14)⟩,Z1256,Z2043,(R u121 Z3039 121)⟩,⟨Z785,Z1558,Z2325,Z3663⟩,⟨Z967,Z1734,(R Z2487 u108 108),Z3963⟩⟩,⟨⟨⟨Z174,Z4066,Z174,Z174⟩,(R u85 Z1166 85),(R u37 Z1913 37),(R u63 Z2823 63)⟩,⟨(R u75 Z539 75),(R Z1336 u92 92),Z2064,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z823,Z1585,(R u62 (R u14 Z2348 14) 62),Z3816⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1763,Z2589,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4006,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1046 21),Z1801,Z2676⟩,⟨⟨Z331,Z4089,Z331,Z331⟩,Z1200,(R u37 Z1974 37),Z2903⟩,⟨(R u75 Z593 75),(R u85 Z1482 85),Z2161,Z3496⟩,⟨Z903,Z1647,Z2400,Z3907⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4029,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1077 21),Z1848,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z405,Z4116,Z405,Z405⟩,Z1227,Z2022,(R u121 Z2934 121)⟩,⟨(R u14 Z687 14),(R u14 Z1517 14),(R Z2217 u108 108),Z3608⟩,⟨Z934,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3927 u12 12)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4051,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1128,(R u101 Z1894 101),Z2791⟩,⟨⟨(R u14 Z477 14),Z4141,(R u14 Z477 14),(R u14 Z477 14)⟩,(R u121 Z1274 121),Z2048,(R (R Z3155 u126 126) u127 127)⟩,⟨(R u14 Z792 14),(R u63 Z1562 63),(R u14 Z2333 14),Z3670⟩,⟨Z971,Z1750,(R u121 Z2516 121),Z3967⟩⟩,⟨⟨⟨Z178,Z4070,Z178,Z178⟩,(R u85 Z1170 85),(R u101 Z1934 101),Z2839⟩,⟨(R u75 Z544 75),(R Z1340 u92 92),(R u57 Z2076 57),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1601 u127 127),(R Z2376 u126 126),Z3823⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1772,Z2593,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4017,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1814,Z2683⟩,⟨⟨Z336,Z4094,Z336,Z336⟩,Z1205,(R u101 Z1987 101),Z2908⟩,⟨(R u14 Z621 14),Z1501,(R Z2167 u108 108),Z3506⟩,⟨Z920,(R Z1654 u92 92),Z2409,Z3911⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4036,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1083 21),Z1867,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R (R Z429 u11 11) u137 137),Z4120,(R (R Z429 u11 11) u137 137),(R (R Z429 u11 11) u137 137)⟩,Z1231,Z2028,(R u121 Z2938 121)⟩,⟨Z728,Z1527,(R u37 Z2287 37),Z3635⟩,⟨Z944,Z1724,Z2465,(R Z3931 u12 12)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4055,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1133 21),(R u101 Z1901 101),(R Z2803 u126 126)⟩,⟨⟨Z489,Z4148,Z489,Z489⟩,Z1294,Z2054,(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z809,Z1570,Z2340,Z3704⟩,⟨Z983,Z1754,Z2560,Z3971⟩⟩,⟨⟨⟨Z183,Z4074,Z183,Z183⟩,Z1187,(R u101 Z1938 101),(R Z2858 u127 127)⟩,⟨(R u75 Z548 75),(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R u121 Z2096 121),Z3321⟩,⟨(R u85 (R u65 Z862 65) 85),Z1608,(R (R Z2381 u78 78) u126 126),Z3866⟩,⟨Z1021,Z1782,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4021,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1064 85),Z1825,Z2692⟩,⟨⟨(R Z349 u69 69),Z4104,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1216,(R u101 Z1997 101),(R u57 Z2926 57)⟩,⟨(R (R Z669 u69 69) u78 78),(R u62 Z1507 62),Z2181,Z3524⟩,⟨Z924,(R Z1658 u92 92),Z2417,(R Z3919 u12 12)⟩⟩,⟨⟨⟨Z87,Z4040,Z87,Z87⟩,(R u85 Z1105 85),(R u37 Z1875 37),Z2766⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4127,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u57 Z1242 57),Z2033,(R u121 Z2945 121)⟩,⟨Z777,Z1553,(R u101 Z2307 101),Z3644⟩,⟨Z956,Z1728,(R Z2483 u108 108),(R Z3935 u12 12)⟩⟩,⟨⟨⟨Z157,Z4059,Z157,Z157⟩,(R u85 Z1156 85),(R u37 Z1907 37),Z2812⟩,⟨⟨Z501,Z4155,Z501,Z501⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2058,(R u63 Z3231 63)⟩,⟨Z813,Z1574,(R u14 Z2344 14),Z3769⟩,⟨Z989,Z1758,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3975⟩⟩,⟨⟨⟨Z187,Z4081,Z187,Z187⟩,Z1191,Z1957,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u75 Z555 75),(R Z1389 u92 92),(R u121 Z2109 121),Z3327⟩,⟨Z883,(R (R Z1630 u64 64) u160 160),(R u63 Z2388 63),Z3899⟩,⟨Z1031,Z1787,Z2639,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4002,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1040 u92 92),Z1798,Z2645⟩,⟨⟨Z292,Z4086,Z292,Z292⟩,Z1196,(R u37 Z1969 37),Z2895⟩,⟨(R u75 Z560 75),(R u85 Z1475 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3491⟩,⟨Z898,Z1640,Z2395,Z3904⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4026,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1073 85),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2700⟩,⟨⟨Z402,Z4110,Z402,Z402⟩,Z1223,Z2016,(R u121 Z2931 121)⟩,⟨(R u14 Z678 14),(R u14 Z1514 14),Z2207,Z3559⟩,⟨Z929,(R u37 (R u1 Z1678 1) 37),Z2437,(R Z3924 u12 12)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4045,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1110 85),(R u101 Z1890 101),(R u62 Z2771 62)⟩,⟨⟨(R u14 Z466 14),Z4135,(R u14 Z466 14),(R u14 Z466 14)⟩,(R u121 Z1265 121),Z2044,(R u121 Z3040 121)⟩,⟨Z786,Z1559,Z2329,Z3665⟩,⟨Z968,Z1735,Z2488,Z3964⟩⟩,⟨⟨⟨Z175,Z4067,Z175,Z175⟩,(R u85 Z1167 85),(R Z1931 u166 166),(R u63 Z2824 63)⟩,⟨(R u75 Z541 75),(R Z1337 u92 92),(R u57 Z2067 57),Z3310⟩,⟨(R Z824 u78 78),Z1587,(R u62 (R u14 Z2349 14) 62),Z3817⟩,⟨(R (R Z1012 u52 52) u148 148),Z1765,Z2590,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4007,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1050 21),Z1808,Z2677⟩,⟨⟨Z332,Z4090,Z332,Z332⟩,Z1201,(R Z1983 u167 167),Z2904⟩,⟨(R u75 Z596 75),(R u85 Z1488 85),(R Z2164 u108 108),Z3500⟩,⟨Z904,Z1648,(R u63 Z2401 63),Z3908⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4030,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1078 21),Z1850,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z406,Z4117,Z406,Z406⟩,Z1228,Z2023,(R u121 Z2935 121)⟩,⟨(R u14 Z690 14),(R u62 Z1518 62),Z2276,Z3611⟩,⟨Z936,(R u101 (R u65 Z1704 65) 101),(R (R Z2459 u64 64) u176 176),(R Z3928 u12 12)⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4052,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1129,(R u101 Z1895 101),Z2792⟩,⟨⟨(R u14 Z478 14),Z4142,(R u14 Z478 14),(R u14 Z478 14)⟩,(R u121 Z1277 121),Z2049,(R u62 Z3178 62)⟩,⟨(R u14 Z793 14),(R u63 Z1563 63),(R u62 Z2335 62),Z3689⟩,⟨Z972,Z1751,Z2541,Z3968⟩⟩,⟨⟨⟨Z180,Z4071,Z180,Z180⟩,(R u85 Z1171 85),(R u101 Z1935 101),Z2851⟩,⟨(R u75 Z545 75),Z1341,(R u57 Z2080 57),Z3317⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1603 u127 127),(R (R Z2378 u78 78) u126 126),Z3824⟩,⟨Z1016,Z1773,Z2594,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4018,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1060 85),Z1817,Z2685⟩,⟨⟨Z346,Z4095,Z346,Z346⟩,Z1206,(R u101 Z1988 101),Z2909⟩,⟨(R u14 Z622 14),(R u14 Z1503 14),Z2168,Z3517⟩,⟨Z921,(R Z1655 u92 92),Z2412,Z3912⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4037,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1085 21),(R Z1868 u108 108),Z2753⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4124,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1232,Z2029,(R u121 Z2942 121)⟩,⟨(R u75 Z751 75),Z1537,(R u37 Z2291 37),Z3639⟩,⟨Z945,Z1725,Z2475,(R Z3932 u12 12)⟩⟩,⟨⟨⟨Z141,Z4056,Z141,Z141⟩,(R u21 Z1140 21),(R u101 (R Z1904 u69 69) 101),(R Z2804 u126 126)⟩,⟨⟨Z495,Z4149,Z495,Z495⟩,Z1305,Z2055,(R (R (R u62 (R Z3182 u61 61) 62) u64 64) u190 190)⟩,⟨Z810,(R u63 Z1571 63),(R u62 Z2341 62),Z3752⟩,⟨Z984,Z1755,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3972⟩⟩,⟨⟨⟨Z184,Z4075,Z184,Z184⟩,Z1188,(R u101 Z1939 101),Z2859⟩,⟨(R u75 Z550 75),(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155),(R u121 Z2100 121),Z3322⟩,⟨(R u85 (R u65 Z868 65) 85),Z1609,Z2382,Z3868⟩,⟨Z1022,Z1783,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4022,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1065 85),Z1831,(R Z2695 u124 124)⟩,⟨⟨(R Z352 u69 69),Z4105,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1217,(R u101 Z1998 101),(R u57 Z2927 57)⟩,⟨(R u14 Z672 14),(R u62 (R u14 Z1510 14) 62),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3525⟩,⟨Z925,Z1659,Z2421,(R Z3920 u12 12)⟩⟩,⟨⟨⟨Z88,Z4041,Z88,Z88⟩,(R u85 Z1106 85),(R u37 Z1879 37),(R u62 Z2767 62)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4128,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R u57 Z1245 57),Z2034,(R u121 Z2980 121)⟩,⟨(R u14 Z779 14),Z1554,(R u101 Z2310 101),Z3645⟩,⟨Z957,Z1729,(R Z2484 u108 108),(R Z3936 u12 12)⟩⟩,⟨⟨⟨Z160,Z4060,Z160,Z160⟩,(R u85 Z1157 85),(R u37 Z1908 37),Z2813⟩,⟨Z505,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2059,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z820,Z1580,(R u62 (R u14 Z2345 14) 62),Z3773⟩,⟨Z990,Z1760,Z2580,Z3976⟩⟩,⟨⟨⟨Z188,Z4082,Z188,Z188⟩,Z1192,Z1958,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u75 Z556 75),(R u21 Z1449 21),Z2117,Z3328⟩,⟨Z894,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2389,Z3900⟩,⟨Z1034,Z1788,Z2641,Z3997⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
