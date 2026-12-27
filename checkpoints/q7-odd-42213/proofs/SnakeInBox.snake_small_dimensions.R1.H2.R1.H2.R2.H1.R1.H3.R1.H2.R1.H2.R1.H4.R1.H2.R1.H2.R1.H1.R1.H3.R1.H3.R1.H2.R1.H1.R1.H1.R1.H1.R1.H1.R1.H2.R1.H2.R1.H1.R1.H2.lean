import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2614025 : Store4 := (node (node (node (node (node (lf 57349) (lf 3959873587) (lf 50583239802948) (lf 141304359002361)) (node (lf 7674638256168252850312) (lf 8389140541) (lf 139103322218701) (lf 3277107)) (node (lf 29139809902597) (lf 1459208065542299652) (lf 66528037642343) (lf 1490998)) (node (lf 7315234829) (lf 7315628109) (lf 62129856946225) (lf 138552827412566))) (node (node (lf 9463472261) (lf 1499191) (lf 51682885648406) (lf 141303956119745)) (node (lf 46732801122309) (lf 69823350956091) (lf 15101321435) (lf 3162443)) (node (lf 30239321546759) (lf 56630687948871) (lf 132506789404841) (lf 123156577386536)) (node (lf 4228243471) (lf 7449862223) (lf 1007699) (lf 139654889193596))) (node (node (lf 13355786375) (lf 136901614297257) (lf 1794139) (lf 3211535)) (node (lf 1270064576834265106) (lf 17114341567) (lf 53332622835744) (lf 3195235)) (node (lf 1384489) (lf 40136939708425) (lf 62129722466349) (lf 117659958689846)) (node (lf 62125695688745) (lf 62128917192783) (lf 2039929) (lf 62125695688745))) (node (node (lf 900799099506311300) (lf 8254873627) (lf 53332555767885) (lf 3162407)) (node (lf 414364152811913228) (lf 106115691421881) (lf 15839592612) (lf 3187075)) (node (lf 483373) (lf 8560262142083443753096) (lf 69826572574767) (lf 123158724870216)) (node (lf 97318524493969) (lf 123709085556937) (lf 141304224653533) (lf 97318524493969)))) (node (node (node (lf 1106053) (lf 32988906012708) (lf 121510599237829) (lf 141304358969537)) (node (lf 1812127763) (lf 8389107757) (lf 1826911) (lf 3326271)) (node (lf 99517413531813) (lf 14295834821) (lf 66527500754985) (lf 1753174)) (node (lf 15906250925) (lf 15906513101) (lf 508967238012370992) (lf 136354475212896))) (node (node (lf 13221601413) (lf 34638307581975) (lf 999917878962077846) (lf 3187075)) (node (lf 116558232961156) (lf 69823216705591) (lf 15101321423) (lf 3293515)) (node (lf 56628540137479) (lf 12027736550504854511622) (lf 16175145129) (lf 139649252048936)) (node (lf 12819243183) (lf 14966989007) (lf 679987) (lf 12819243183))) (node (node (lf 13356032135) (lf 136902151184553) (lf 8255168603) (lf 3277079)) (node (lf 2214813717) (lf 17114325175) (lf 123709890961569) (lf 3211625)) (node (lf 468400752277372964) (lf 360328107062231048) (lf 16175177933) (lf 138550679928886)) (node (lf 26941055115281) (lf 62128917192777) (lf 8389615675) (lf 26941055115281))) (node (node (lf 11745239183) (lf 1548349) (lf 6510321741) (lf 3309863)) (node (lf 1318945) (lf 141300197728433) (lf 1892455) (lf 3309947)) (node (lf 1532077) (lf 181425459019852) (lf 13503584177088541343790) (lf 138551887888456)) (node (lf 106114751766697) (lf 132506252353737) (lf 140754468700348) (lf 106114751766697)))) (node (node (node (lf 1409359877) (lf 103916265447589) (lf 118761551593620) (lf 141304224751857)) (node (lf 10403111059) (lf 106115557138605) (lf 69825498701911) (lf 3293509)) (node (lf 11342749829) (lf 14295801989) (lf 62129453998121) (lf 2031736)) (node (lf 12684992653) (lf 15906611405) (lf 132507057660081) (lf 136354877866086))) (node (node (lf 1105927) (lf 34088551759894) (lf 136903762043081) (lf 3252619)) (node (lf 1252030384766599174) (lf 11732696719070832541742) (lf 17114587343) (lf 3277149)) (node (lf 100617059377319) (lf 118210990497927) (lf 136905372803273) (lf 126455917625396)) (node (lf 11745419407) (lf 16040714439) (lf 2040023) (lf 11745419407))) (node (node (lf 40134926016521) (lf 1116998273120764072) (lf 122060556427418) (lf 3211553)) (node (lf 6241624091) (lf 35738356162593) (lf 9445746397716005126304) (lf 3342701)) (node (lf 101716705222821) (lf 128107132035271) (lf 16980484301) (lf 117660629778496)) (node (lf 35737416572945) (lf 101553310987325458780586000) (lf 13946306041455445753914) (lf 35737416572945))) (node (node (lf 26940249612297) (lf 4094124085) (lf 8389369941) (lf 3244331)) (node (lf 53330676293649) (lf 9445602264933595480224) (lf 56631493189671) (lf 100065222246416)) (node (lf 3288703013) (lf 14631420108) (lf 132507192058031) (lf 131955623329876)) (node (lf 106114751733905) (lf 8855378520966094717072) (lf 69827243663455) (lf 106114751733905)))) (node (node (node (lf 4630618117) (lf 103366442524820) (lf 52232641470487) (lf 141304224686273)) (node (lf 46732801122323) (lf 864795044787683500) (lf 12913153249393756520526) (lf 3227975)) (node (lf 1368103) (lf 56630151028807) (lf 16712016103) (lf 100066832859176)) (node (lf 7449485359) (lf 7449747535) (lf 9445818464107209818288) (lf 138554572243056))) (node (node (lf 4764917767) (lf 101717107974313) (lf 136904298930377) (lf 3350935)) (node (lf 12282159239) (lf 106115691372719) (lf 53332689952801) (lf 3293535)) (node (lf 127004935774343) (lf 1035945575865442438) (lf 9150666052579047833768) (lf 139650057355316)) (node (lf 8781505959783715618958) (lf 8781650092566125265038) (lf 2089143) (lf 8781505959783715618958))) (node (node (lf 110510650499207) (lf 8254890043) (lf 6510321755) (lf 3227941)) (node (lf 6241624097) (lf 35738289143840) (lf 15906709701) (lf 3309935)) (node (lf 8560118005452542083208) (lf 7969930299079227113608) (lf 69826572574823) (lf 138551351017536)) (node (lf 91880723694654925561987088) (lf 132505178595529) (lf 68727664902204) (lf 91880723694654925561987088))) (node (node (lf 2951695242168969052172) (lf 4362575925) (lf 139103322218715) (lf 3178801)) (node (lf 15101075617) (lf 46734412161093) (lf 468430992672604198) (lf 136349106503696)) (node (lf 4094009381) (lf 7315529805) (lf 140203773255855) (lf 123159664394326)) (node (lf 8855234388183685070992) (lf 6107619411) (lf 69827176546366) (lf 8855234388183685070992))))) (node (node (node (node (lf 155653) (lf 3691405331) (lf 50583239802900) (lf 141304359002353)) (node (lf 7674638256168252833928) (lf 4094074925) (lf 139103053717709) (lf 3309875)) (node (lf 29140078338053) (lf 1459212463857246212) (lf 62129454243913) (lf 1572928)) (node (lf 3984766962290204639244) (lf 3984911095072614285324) (lf 62129856716849) (lf 139652339056726))) (node (node (lf 10000343173) (lf 34638307680295) (lf 47834259308566) (lf 141303419248833)) (node (lf 117110136283283) (lf 35738356211759) (lf 123710025162959) (lf 3195211)) (node (lf 56628540153895) (lf 56630687883271) (lf 128108608430249) (lf 126455112319016)) (node (lf 7449600047) (lf 7449731087) (lf 1007667) (lf 7449600047))) (node (node (lf 11208351879) (lf 106115288703145) (lf 6376104027) (lf 3244303)) (node (lf 14698111123) (lf 12819325111) (lf 53332488618016) (lf 3228003)) (node (lf 26940786663461) (lf 44535120453641) (lf 1639371844329504812) (lf 123157516910646)) (node (lf 62126769446959) (lf 53331750395977) (lf 1153058409375531192) (lf 62126769446959))) (node (node (lf 112161729912964) (lf 4501284810151336230938) (lf 68725987057749) (lf 3211559)) (node (lf 10805797015) (lf 106115691389105) (lf 15570862244) (lf 3195259)) (node (lf 483375) (lf 647245) (lf 69826438291535) (lf 126457259802696)) (node (lf 132503030849705) (lf 132505178579145) (lf 139104127525053) (lf 132503030849705)))) (node (node (node (lf 1204359) (lf 32988906012692) (lf 119311307415701) (lf 141304358904033)) (node (lf 3422740499) (lf 106115557187765) (lf 53332690034775) (lf 3350935)) (node (lf 11611218085) (lf 117111478853765) (lf 57731273269289) (lf 1835104)) (node (lf 12684992677) (lf 14832738501) (lf 508966138500743216) (lf 138553498501216))) (node (node (lf 11074183301) (lf 34088551858214) (lf 123709622509781) (lf 3195139)) (node (lf 1237015) (lf 69823216672815) (lf 17114603743) (lf 3342667)) (node (lf 10846928735012546469894) (lf 118211393167559) (lf 16712016073) (lf 100067638165556)) (node (lf 11879702671) (lf 16040730831) (lf 67076786634802) (lf 11879702671))) (node (node (lf 1122313) (lf 864792845495992488) (lf 8255135771) (lf 3326231)) (node (lf 4093911067) (lf 17114325167) (lf 9445746397716005191888) (lf 3178861)) (node (lf 468396903785332744) (lf 468414498119122952) (lf 16175177901) (lf 139650191573046)) (node (lf 62125695672361) (lf 53331750363153) (lf 8523833435) (lf 62125695672361))) (node (node (lf 13892722831) (lf 35738222026805) (lf 8389402717) (lf 3326247)) (node (lf 4362346513) (lf 7121298999747529801888) (lf 61029942616135) (lf 3342715)) (node (lf 1532079) (lf 1695949) (lf 13503584176538181550126) (lf 139651399532616)) (node (lf 132503030833321) (lf 123709085524113) (lf 139104060407996) (lf 132503030833321)))) (node (node (node (lf 2483101701) (lf 103916265447573) (lf 120960574849172) (lf 141304224751841)) (node (lf 1220629) (lf 139101174472885) (lf 69825498701903) (lf 3342661)) (node (lf 12148121765) (lf 954875284611965060) (lf 66527500509225) (lf 2064508)) (node (lf 15906349229) (lf 1695823) (lf 9445818464107210014928) (lf 138553901154406))) (node (node (lf 1543577607) (lf 12416639143) (lf 123709622493385) (lf 3260675)) (node (lf 1252047976952643590) (lf 106115691405495) (lf 1843297) (lf 3211615)) (node (lf 96218610196615) (lf 127007083520135) (lf 136905372803241) (lf 131953475846196)) (node (lf 16040452263) (lf 13893165199) (lf 2039991) (lf 16040452263))) (node (node (lf 9740061023700435124228) (lf 1531963) (lf 1810525) (lf 3244321)) (node (lf 2214764557) (lf 35738221944865) (lf 9445746397715736690848) (lf 3211631)) (node (lf 101716705222793) (lf 114912455614601) (lf 16980484269) (lf 123158187999296)) (node (lf 62126769446953) (lf 101553901283135817486237712) (lf 2072701) (lf 62126769446953))) (node (node (lf 44532435656713) (lf 68723570860085) (lf 8389369933) (lf 3260715)) (node (lf 1297089473536073744) (lf 9445602264933327044768) (lf 61029808136231) (lf 105562780467216)) (node (lf 4094042157) (lf 1679437) (lf 140203907735759) (lf 136353669906516)) (node (lf 132504104607913) (lf 5839167571) (lf 69827243532351) (lf 132504104607913)))) (node (node (node (lf 2483200005) (lf 101167217803412) (lf 47834326425623) (lf 141304224555201)) (node (lf 3556941829) (lf 1135012671898730668) (lf 12913288357932669026382) (lf 3260743)) (node (lf 30239724216359) (lf 56630687899719) (lf 15638257865) (lf 105564391079976)) (node (lf 4228243495) (lf 6375989319) (lf 9445818464106941382832) (lf 139654083887216))) (node (node (lf 4765048839) (lf 136901614297269) (lf 1008925627905638600) (lf 3178761)) (node (lf 14429642887) (lf 12953575607) (lf 53332622934096) (lf 3318163)) (node (lf 127005875364007) (lf 1646665) (lf 1941613) (lf 105565330604086)) (node (lf 1450033) (lf 1712209) (lf 1892567) (lf 1450033))) (node (node (lf 110512261111943) (lf 4228341811) (lf 68725718605909) (lf 3260709)) (node (lf 6241624085) (lf 292768064666468384) (lf 15906709669) (lf 3342703)) (node (lf 8560118009301034123400) (lf 8560226109437932765320) (lf 62129856897103) (lf 139650862661696)) (node (lf 91882494582086001678942224) (lf 114912858284177) (lf 68727664771132) (lf 91882494582086001678942224))) (node (node (lf 6493974569610265067656) (lf 68723839311925) (lf 139103053766869) (lf 3211569)) (node (lf 123708011454609) (lf 42336097181701) (lf 495453140528185382) (lf 139647641436176)) (node (lf 3020201997) (lf 6241755205) (lf 1080995317645164718) (lf 126458199326806)) (node (lf 3691421747) (lf 5839151123) (lf 69827176415294) (lf 3691421747))))) (node (node (node (node (lf 155655) (lf 11289668611578937106450) (lf 46734747664404) (lf 141304359002337)) (node (lf 1543675923) (lf 68723570810925) (lf 1008927827197329612) (lf 3211583)) (node (lf 1315075283132653572) (lf 117111747322053) (lf 62129454243881) (lf 1638472)) (node (lf 11879686309) (lf 14027432133) (lf 508967238281003088) (lf 126458870415456))) (node (node (lf 11074084997) (lf 34638307680279) (lf 51682885550102) (lf 9482770504547611443392)) (node (lf 117110136283269) (lf 69823350956087) (lf 15101321431) (lf 3244363)) (node (lf 56627600613383) (lf 12027664488512367419398) (lf 16712081641) (lf 131952670539816)) (node (lf 4058562945784431820814) (lf 4058707078566841466894) (lf 811091) (lf 4058562945784431820814))) (node (node (lf 13355835527) (lf 136902151184565) (lf 8255152219) (lf 3211543)) (node (lf 14698373275) (lf 17114325179) (lf 123710025212121) (lf 3309923)) (node (lf 22542605918217) (lf 44535120437257) (lf 1639378441399271468) (lf 126456051843126)) (node (lf 62125695688721) (lf 62127843418185) (lf 8523849851) (lf 62125695688721))) (node (node (lf 1216014783430647814) (lf 12819341499) (lf 6510321749) (lf 3227943)) (node (lf 999903581619568782) (lf 106115557171377) (lf 15839297700) (lf 3219847)) (node (lf 163831125229612) (lf 745549) (lf 69826438291503) (lf 131954818023496)) (node (lf 106114751783057) (lf 114912724066449) (lf 140754468831452) (lf 106114751783057)))) (node (node (node (lf 9798992004) (lf 29140413874196) (lf 120960776315076) (lf 141304358904001)) (node (lf 3025491222364862709779) (lf 139101174472891) (lf 69825498701915) (lf 3178821)) (node (lf 99517145063557) (lf 13490495621) (lf 66528037642313) (lf 1884262)) (node (lf 11611185293) (lf 15906480325) (lf 132507192107185) (lf 139653010145376))) (node (node (lf 13221666949) (lf 34088551858198) (lf 119311441764553) (lf 3219847)) (node (lf 47832446984211) (lf 11732417495893935570990) (lf 17114587355) (lf 3178833)) (node (lf 10847144907794660253702) (lf 127007486189767) (lf 16712016041) (lf 105565196386356)) (node (lf 16040468655) (lf 14027448463) (lf 2089209) (lf 16040468655))) (node (node (lf 40134925950983) (lf 1116994424628740264) (lf 4501428942933745877018) (lf 3244315)) (node (lf 4093861909) (lf 1581121) (lf 8302034753247350751392) (lf 3244397)) (node (lf 468400752277372936) (lf 468418346611163144) (lf 139104396091597) (lf 109964048269376)) (node (lf 35737416605713) (lf 62127843385361) (lf 8523833403) (lf 35737416605713))) (node (node (lf 113811198713999) (lf 4362575931) (lf 68725718556749) (lf 3162411)) (node (lf 6509830161) (lf 9445602264933595545776) (lf 61029808365639) (lf 1179664)) (node (lf 12483674284) (lf 1794253) (lf 140203907735783) (lf 123159530176596)) (node (lf 106114751766673) (lf 132505178546321) (lf 1153060608667254972) (lf 106114751766673)))) (node (node (node (lf 4630585349) (lf 101716973625493) (lf 990910679573102740) (lf 141304224751809)) (node (lf 3556941843) (lf 139101174472877) (lf 69825364451415) (lf 3162439)) (node (lf 12148056197) (lf 1630279) (lf 13282160193960348811304) (lf 2080894)) (node (lf 3288719399) (lf 5436465223) (lf 9445818464107210014896) (lf 139653412798566))) (node (node (lf 4764803079) (lf 855785096552431766) (lf 136904298930389) (lf 3293443)) (node (lf 12282159251) (lf 12953575611) (lf 53332690051153) (lf 3244383)) (node (lf 127005338443943) (lf 118211393151111) (lf 132506789159081) (lf 136351522422836)) (node (lf 16040583343) (lf 16040845519) (lf 2089191) (lf 16040583343))) (node (node (lf 9740205138888510980100) (lf 4228358203) (lf 53332555817045) (lf 3178789)) (node (lf 4093911061) (lf 292768064666468384) (lf 9445746396616225063072) (lf 3244399)) (node (lf 8560118009301034123428) (lf 119311039013001) (lf 1135039063399170220) (lf 126456722931776)) (node (lf 62125695639569) (lf 101553901350691461298487312) (lf 68726792364093) (lf 62125695639569))) (node (node (lf 2951623176328392572936) (lf 8389107771) (lf 105181121531399715726983244) (lf 3309867)) (node (lf 12953329809) (lf 9445602263833815416992) (lf 495453140528414790) (lf 116557896908816)) (node (lf 3288702989) (lf 5436448837) (lf 140203907735727) (lf 138552693194836)) (node (lf 132504104607889) (lf 6107603027) (lf 69826438225983) (lf 132504104607889)))) (node (node (node (lf 4630683653) (lf 103366241058964) (lf 52232641372183) (lf 141303956250849)) (node (lf 5704425477) (lf 1564735) (lf 123710025195735) (lf 3293511)) (node (lf 25841275035655) (lf 47833655336967) (lf 15638257833) (lf 109962437656616)) (node (lf 3154436111) (lf 7449731143) (lf 9445818463007429755056) (lf 138555109113976))) (node (node (lf 10134560903) (lf 106115288719529) (lf 1117012018962530504) (lf 3211529)) (node (lf 14429905047) (lf 12953575599) (lf 436900847076114464) (lf 3342687)) (node (lf 819750800968704134) (lf 44535120453701) (lf 68727060930637) (lf 109963377180726)) (node (lf 35737416622121) (lf 53331750412361) (lf 1892535) (lf 35737416622121))) (node (node (lf 110512261177481) (lf 4228341787) (lf 6241869909) (lf 3309861)) (node (lf 270233571573268492) (lf 35738289045536) (lf 15906414757) (lf 3252619)) (node (lf 8560118009301034107016) (lf 8560262138234951729288) (lf 62129856897071) (lf 116561655005256)) (node (lf 91882494649641645491191824) (lf 132506252353743) (lf 563017030879117372) (lf 91882494649641645491191824))) (node (node (lf 7674566190327676371080) (lf 4362575917) (lf 123709890928845) (lf 3244337)) (node (lf 1351717) (lf 46734143692805) (lf 1071984270166769830) (lf 1376296)) (node (lf 7315234853) (lf 7315497029) (lf 1974385) (lf 131955757547606)) (node (lf 3959857203) (lf 1744981) (lf 69826371108926) (lf 3959857203))))) (node (node (node (node (lf 141838207991812) (lf 1482805) (lf 50583239688212) (lf 141304359002305)) (node (lf 3422724115) (lf 8389107765) (lf 1135030266232520908) (lf 3277119)) (node (lf 1315079681447600132) (lf 13758963909) (lf 66527500755017) (lf 1736788)) (node (lf 12685025453) (lf 14832771277) (lf 508967238281003056) (lf 131956428636256))) (node (node (lf 13221568645) (lf 30239992635415) (lf 119311441649815) (lf 3162371)) (node (lf 98966046916740) (lf 69823350956079) (lf 140202833862863) (lf 3260747)) (node (lf 56628540203047) (lf 12027736546106405347334) (lf 16175145161) (lf 136350717116456)) (node (lf 11879702695) (lf 14027448519) (lf 811059) (lf 11879702695))) (node (node (lf 13355901063) (lf 136901614280873) (lf 6376087635) (lf 3227927)) (node (lf 119859250946194) (lf 12819292335) (lf 123709890961617) (lf 3342691)) (node (lf 26940786663433) (lf 468418346611163204) (lf 16980517101) (lf 131953610063926)) (node (lf 35737416605737) (lf 62128917192781) (lf 8389615707) (lf 35737416605737))) (node (node (lf 9731956871) (lf 12685107355) (lf 68725987057741) (lf 3260711)) (node (lf 999903581619536014) (lf 106115557171361) (lf 129757942939812) (lf 3277179)) (node (lf 1433773) (lf 745551) (lf 13503521126143398363182) (lf 136352864600136)) (node (lf 132504104607919) (lf 132506252353741) (lf 140754468831420) (lf 132504104607919)))) (node (node (node (lf 1089541) (lf 32988905898004) (lf 120960776315028) (lf 141304358772929)) (node (lf 10134659219) (lf 139100906021045) (lf 53332690001999) (lf 3227973)) (node (lf 12148088997) (lf 14295867589) (lf 66528037642281) (lf 1966192)) (node (lf 15906218149) (lf 13758931085) (lf 141303419347121) (lf 131956831289446))) (node (node (lf 13221798021) (lf 30239925518358) (lf 123709622509769) (lf 3227907)) (node (lf 47832446984199) (lf 11732696719620923932718) (lf 14967038159) (lf 3211601)) (node (lf 10847144912193109417990) (lf 113812943986823) (lf 15638012073) (lf 109963242962996)) (node (lf 12819226791) (lf 14966972615) (lf 2040039) (lf 12819226791))) (node (node (lf 40134925950981) (lf 1116998273120780456) (lf 14967087323) (lf 3277083)) (node (lf 6241345557) (lf 35738356260913) (lf 9445746397716005191840) (lf 3309933)) (node (lf 468400752277356552) (lf 468418346611146760) (lf 139104396091565) (lf 116561118134336)) (node (lf 62126769446957) (lf 62128917192721) (lf 8255135803) (lf 62126769446957))) (node (node (lf 1187857) (lf 68723839311931) (lf 6241820749) (lf 3195179)) (node (lf 6510092321) (lf 9445602264933595545760) (lf 61029808365607) (lf 92368640737296)) (node (lf 1417261) (lf 1794255) (lf 132507192058063) (lf 126458065109076)) (node (lf 132504104607917) (lf 132506252353681) (lf 2089087) (lf 132504104607917)))) (node (node (node (lf 2483134469) (lf 103366442524836) (lf 1761367) (lf 141304224686305)) (node (lf 5704425491) (lf 139100905971885) (lf 69825364418639) (lf 3211591)) (node (lf 810742502202318980) (lf 47834058006599) (lf 16175145191) (lf 98967321215016)) (node (lf 4228259887) (lf 6376005711) (lf 8892402629997261095088) (lf 136355548954736))) (node (node (lf 2617434119) (lf 106115288719541) (lf 136903762026697) (lf 3326211)) (node (lf 14429642899) (lf 140200686117051) (lf 53332690051105) (lf 3277151)) (node (lf 100616656707719) (lf 1035941177416278150) (lf 136904835670185) (lf 138550545711156)) (node (lf 16040452239) (lf 16040714383) (lf 2089175) (lf 16040452239))) (node (node (lf 92918464454791) (lf 4094124083) (lf 68725987057755) (lf 3195173)) (node (lf 6241394709) (lf 35738289143856) (lf 23757373539) (lf 3285391)) (node (lf 8560081976655523119240) (lf 8560262142083443769540) (lf 1957999) (lf 131954281152576)) (node (lf 62126769446929) (lf 123709085573321) (lf 68727664902236) (lf 62126769446929))) (node (node (lf 2951695233922430500872) (lf 35738221977645) (lf 123709890978005) (lf 3326251)) (node (lf 15100813457) (lf 1613893) (lf 495453140528414758) (lf 117657408552976)) (node (lf 7315267629) (lf 6241787981) (lf 132507191861423) (lf 139652204838996)) (node (lf 8855301943827497320616) (lf 5704933395) (lf 69827176546398) (lf 8855301943827497320616)))) (node (node (node (lf 4630814725) (lf 846777897163456660) (lf 51682885648454) (lf 141303956250817)) (node (lf 5704687637) (lf 35738356244535) (lf 140202833862875) (lf 3342663)) (node (lf 56628003282983) (lf 56629748359175) (lf 132506789404873) (lf 117659019165736)) (node (lf 7449468967) (lf 5302181903) (lf 1007715) (lf 139654620758136))) (node (node (lf 11208302727) (lf 136902151184567) (lf 1117015867454570696) (lf 3326217)) (node (lf 963870385950048390) (lf 140200686117039) (lf 53332622934048) (lf 3162467)) (node (lf 1035927981531652230) (lf 57729259987013) (lf 68727060930605) (lf 116560447045686)) (node (lf 26941189333009) (lf 62127843434569) (lf 1761463) (lf 26941189333009))) (node (node (lf 756683911430455428) (lf 8254906427) (lf 8389369947) (lf 3326245)) (node (lf 414364153214615564) (lf 35738154827808) (lf 15839592644) (lf 3162491)) (node (lf 385069) (lf 8560262142083443769480) (lf 69826572574799) (lf 117661166649416)) (node (lf 106114751783081) (lf 123709085573265) (lf 68726725247036) (lf 106114751783081))) (node (node (lf 7674638256168252850316) (lf 68723839311917) (lf 139103322218709) (lf 3309873)) (node (lf 29140078370853) (lf 46734412128261) (lf 1908841) (lf 1474612)) (node (lf 7315365933) (lf 5167947789) (lf 62129856946257) (lf 136353804124246)) (node (lf 3557187603) (lf 51132995510293) (lf 1153061708313116862) (lf 3557187603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x107a3d1c31b083d 0x17ea3d2c321091e 0xfcc21047a78b8a 0x1eae2d084008f53) (w 0xafc0b647ad8bae 0x16842fd42b7856e 0x13e42d3822e8f5f 0x1ece18d84248f63)) (q (w 0x594155811b0455 0x18c432a8671020a 0x1c313862f0c52 0x1ede2ac85f88f6b) (w 0x8b23dcc5470bc9 0x12841b847bb8b46 0x1efe2d484208f7b 0x100a3e0c1fb0459))) (q (q (w 0xcac21447c387e6 0xc2c20847c58946 0x1b5c33347c7814a 0x1c0c30385e48ccf) (w 0x1cda3e4c7150e26 0x1dd23e5c7330a8e 0x3e43ac47cd8a8e 0xaf40b647cf8f16)) (q (w 0x10dc38342b5856a 0x1c2a15ec7110e0a 0x1f4638887050872 0x107a3e9c6070bd1) (w 0x1ee43ab47d587e6 0x1c3c2a387c88faf 0x1b9435147d98e26 0x1941b486410fb7)))) (q (q (q (w 0xa4c3e947dd8002 0x1c0c38987150fbf 0x181414b85e88fc3 0x1f96165816c8fc7) (w 0x1c423f3c5370b85 0x1c0a3f4c7050a56 0x1fae38086fd047a 0x98622582610181)) (q (w 0x1bf438182490e21 0x1fb62d085f68897 0x90c38147ef883e 0xc1420647f18dfa) (w 0xcc61988428860b 0x1f9a3f9c2a50bf5 0x18142f447f5848e 0x1fe632280b08fef))) (q (q (w 0x2ca3fdc5310b85 0x7a40b647fd8c8a 0x6840ce822a83d3 0x6860fd820c833b) (w 0x168c0fe85f70561 0x16b42d887828fff 0x200e2a385ec9003 0xda433a86bb0d51)) (q (w 0x28c006480582ca 0xe7c1d187ee900f 0xe8e14985e8873f 0x19de0b286390ced) (w 0x191a3f7c2c101cd 0x18e432546478dba 0x202609882348c97 0x1012405c1f302b9))))) (q (q (q (q (w 0x172c2fd480d87e6 0x204624084ca901f 0x592409c5470b29 0x7cc2cd46758cea) (w 0x3e425587ee902b 0x205e3d784208fdf 0x206629a81f302b5 0x206e23582870bb5)) (q (w 0x104240ec0a5100d 0x3a416f481f8612 0x208e2e285da9043 0x1c02412c38909bd) (w 0xb7211dc6ff0476 0xa941154827854a 0x20ae13d88229053 0x138a416c1fb0411))) (q (q (w 0x168c2ed482f8612 0x20ce2d4820a9063 0x130241ac491083d 0x1f6c36948378792) (w 0x20ee2b3883986d2 0xd1a41ec0fd0291 0x3bc413483f85ee 0x20a42d187f29083)) (q (w 0x9e416f48438922 0x211e0fd822a908b 0x18ba424c0510dd9 0x1c338884b8dba) (w 0x18a43468302909b 0x1552427c3690d42 0x214626f84e3031e 0x214e147829702d9)))) (q (q (q (w 0xda4003884b0d49 0x215629d85d89097 0x1c315862d0ff1 0x1fe614e822a8c5b) (w 0x3242bc46b0985 0xbdc20040b5816a 0x216e2a884de90b3 0x18da42ec0ef0985)) (q (w 0x14ec2eb46378c72 0x62c0b646398b8a 0x218614085da90bf 0x177a431c28105ad) (w 0x1a3418048658502 0xda435088678c52 0x21ae2e285d690d3 0x100a436c2a5108d))) (q (q (w 0x21c6232886f813e 0x1c3c431c1d310c5 0x21d62d1822a90e7 0x176a43bc1d305bd) (w 0x9ec16c487984f6 0x21f6244842490f7 0x21fe0e9827b05bd 0x220628883c90699)) (q (w 0x1762441c1fb045d 0xf3c26048858a7e 0x22261dd84c2910f 0x18be318862f000d) (w 0xbb2318c5a90805 0x832445c1af034e 0x19dc36d46318c62 0x223e1be85d6911b)))))) (q (q (q (q (q (w 0x18a4448c6cb0a85 0x5b2449c3690d42 0x21340b24135826a 0x22561c68312909b) (w 0x9ec44bc1fb0415 0x19c633881649133 0xda244dc5a70455 0xa2c0b646a58d4a)) (q (w 0x227e2d085da913b 0x119426148a18802 0x22962a984e09147 0x17ea453c2f70809) (w 0x118420048a98b46 0x18a431380069157 0x22b623284028c53 0x189e00388670c4d))) (q (q (w 0x12fa433c26905d5 0x118c25f48af88ca 0x22ce34282ac9163 0x21c245ac3f30845) (w 0x64c14c48b787e6 0x99e2f485e504ce 0x22e60498453081d 0x108a45dc31109c5)) (q (w 0x124425f48bd8b52 0x215613d8854917f 0x82a418c8310415 0x171440d48c1850e) (w 0x231618483609187 0x39a463c3090819 0x24c20948c98156 0x1c7c24887289197)))) (q (q (q (w 0x233623287c28e3f 0x233e143809f0415 0x234629f82850bb1 0x1f6e1b487db0d65) (w 0xb7a469c1d705b5 0xf3c26148d583ae 0x2276148889c91af 0xa6a46cc1150435)) (q (w 0x83a46dc16702d6 0x161a46ec4e301fa 0xf342c548df8a76 0x96012836091c3) (w 0x238e14384710bb5 0x27c472c4710f85 0x166c1c4859491cf 0x23a62d284f48713))) (q (q (w 0x79444e48eb8846 0x85a476c2f305de 0x136e2e185e709b6 0x100a477c1890bcd) (w 0x1a404048f188e2 0x23d62ac85f691e7 0x23de2b185651009 0x13ea47cc5a509f1)) (q (w 0x23f62ac88fb8246 0x135247fc59f09e9 0x17da480c48107c2 0x7bc15a49038b8a) (w 0x134a482c2ef05ea 0x1294269490787ba 0xf7425184d29213 0x243622984149217))))) (q (q (q (q (w 0x243e02883cd069d 0x227415a81a705e5 0x7b415a49118522 0x6e2489c2ef05ea) (w 0xad40f281b980d2 0x244c148889d1222 0xae40f7816c9223 0x245617782f50566)) (q (w 0x166a48bc8f90845 0x11c441149198a4e 0x24661f489189237 0x1d8a48ec2b302d9) (w 0x179a48fc5130a12 0x156448149218a8e 0x18de31b80069247 0x2272492c051069d))) (q (q (w 0xae444e492783ce 0x108a494c2f505e6 0x14942e1492b8636 0x24be18d84fa925b) (w 0x24c61e685590b11 0x24ce08c829d0469 0x8d249ac5590b0d 0x9a448d4937834e)) (q (w 0x1bb40ea870e9273 0x24f62ac892e9277 0x24fe07c82b505e5 0x103a4a0c3cd0dd9) (w 0xa340b6494388fe 0x27c4784945852a 0xae449b82f2928f 0x25262e285f8926f)))) (q (q (q (w 0x1d924a5c4390ff5 0x24524a6c5130a1e 0xbd2494c929124e 0x8624a7c29103de) (w 0x10bc3e249518526 0x252e30e894a8f8b 0x244a477c29711dd 0x125c1cf491381ea)) (q (w 0x24f6281893c873f 0x24c2488c0f51221 0x7ec3ff49318a06 0x23f628288fc8fff) (w 0x1a31ac635000d 0x18cc003462b8c56 0x18ce3368164800f 0x592336c66f02c9))) (q (q (w 0x1a0410241658ce6 0x81634182048cdf 0xda2339c6a106d1 0x1a9c1b446818d46) (w 0x1a8635483688d07 0x135a1b4c6ab06d1 0x1b1c26b46a38d86 0x1aa636084d68d4f)) (q (w 0x135a355c6c509ad 0x1b9c2e844d78d7e 0x1b0637585d08d7f 0x1742361c6e30ba1) (w 0x1b7c2e846c58dd2 0x198637086608ba3 0x18ca34ac6e10d29 0x1b8433946338dc2))))))) (q (q (q (q (q (q (w 0x135e37084d68ce7 0x195a2e8c6e10ba1 0x1b9431546578dca 0x19b6372866c8c57) (w 0x1aa2340c6e50d01 0x1b9436146a98dca 0x196636e86588d87 0x1a3a332c6dd0cc9)) (q (w 0x1b7434c468f8dba 0x1a8e36e86a28d33 0x1a6a32dc6d70cb5 0x1b5c003469b8dae) (w 0x59636b8164800f 0x1a42341c6d70d05 0x1aec34e46918d76 0x1ae635d86b88d3b))) (q (q (w 0x1a8231ac6bb0c69 0x1a2c34446a18d76 0x197e345865e8d13 0x18fa335c68b0cd5) (w 0x1444487463f8d16 0xfa429388c48d17 0x1b1e087821a8d77 0xd7e1f4853506bd)) (q (w 0x1b5e397831b0e61 0x18ba2b6c56d0b29 0x108421283fb063a 0x1b7e0eb82dc8dbb) (w 0x132a086c10d0435 0x143447046e187ba 0x7940f6891c8dc7 0xbca372c2f505de)))) (q (q (q (w 0x25140f286e78572 0xbdc20946e58dca 0x1bae13482de8dd3 0x2132462c3c9069d) (w 0x161a470c11f024a 0x7940b6490f8aae 0x123440741e583da 0xf041e3836883db)) (q (w 0x1a843678544923b 0x2556101822c92a7 0x12fa4abc4550801 0xb043a54959891a) (w 0x8dc10b495b8576 0x257e2d4822c92bb 0x24c4b0c0fd0439 0x256622c895892c7))) (q (q (w 0x13e21c7c38f00c5 0x120c18249658246 0x25a6090822e92cf 0x16124b5c4530805) (w 0xb04178496d8a76 0x1a242e682ac92df 0x25ce1e384c292e3 0x1a1a198c0bb0661)) (q (w 0x9544bac2af02ca 0x25e6216840e92ef 0x176a4bdc2010b55 0x25fe13a897d8b92) (w 0x26060cb81990bf1 0x260e0cb81990bf9 0xbc24c2c6070bcd 0x21d44c04987856a))))) (q (q (q (q (w 0x19e243ac197032a 0x26260ee86798c66 0xf4c356c6730d59 0x804154822a87a7) (w 0x263611b82189317 0x13e20dcc2c70371 0x654118498f8b4e 0x65c1154991832e)) (q (w 0x26560b985de9327 0x13e24cbc26f12f9 0xa4c10e49998072 0x2636149898c9337) (w 0xaba4ccc0371331 0xa4c10b499d84be 0x153c15a499f846e 0x268e2e685fa9343))) (q (q (w 0x181c3ab49a58542 0x18643cd49a78c06 0x1e824d3c9a70eb6 0x269c3cc87590c1a) (w 0x13041cc85f6934f 0x6c0a549a98926 0x26560bb89949357 0x10a24d6c0ab0851)) (q (w 0x2ac4d7c3150912 0x26ce2e685f89363 0x17a24dac54f0bcd 0xde43d649b78c06) (w 0x5fc44947ad86ea 0x26ee36d85669373 0x16724dec27f1099 0x176a4dfc2f11342)))) (q (q (q (w 0x71c33a49c18b8e 0xa9c16e49c3837a 0xac634382b0938b 0x20124e3c2691045) (w 0x33422649c9934a 0x272e1fa8400819b 0x26fa4e6c2c10bfd 0x18640fa83ed01ea)) (q (w 0x2ac18a842883eb 0x121e1b78486937f 0x26d60b688531369 0x12fa08ec11d0299) (w 0x11ac43049cf88d6 0x124c24686a093a3 0x124c24686a493a7 0x255e1fa895693ab))) (q (q (w 0x244447681b51139 0x5b2476c0f51226 0xdc20f7c1ef03ce 0x28c20849118656) (w 0x2766091814893af 0x276e2a684830bc9 0x150c18086910d9d 0x2776201817f003a)) (q (w 0x8aa4efc13f02ad 0x8ba4f0c2a3024e 0xe5427a49e38252 0x9ec2ec49e58732) (w 0x14c430f85c293cf 0x1fee21b87fa93d3 0x18a4f5c0af0259 0x8603f80810042)))))) (q (q (q (q (q (w 0x8d24f6c0ef115d 0xf5c26949ef8156 0xce24f9c4a913e3 0x7bc37349f5875e) (w 0x245648a828d128a 0x16724fbc53b09cd 0x186448a49f98a92 0x156c18c84f4922b)) (q (w 0x27f62ac85fc93f7 0x27fe14985471309 0x280638e85070e45 0xe742b085cd1009) (w 0x280e20f85fd0bf6 0x46447cc8f90f45 0x1ecc14e80ab046a 0x152c08984e0940b))) (q (q (w 0x28262868724940f 0x105246cc0a511b1 0x46411a44158612 0x28360dd85869417) (w 0xe92507c55f0bed 0x157c18b839f873e 0x284621988c6874b 0x167220ac4330829)) (q (w 0x17144714a1387d2 0x1b9607d86e491c7 0x285613f899505bd 0x100a50bc3e909a5) (w 0x16aa223c443088e 0xb42074a198b8a 0x48c1174a1b881a 0x1b7e15286de943b)))) (q (q (q (w 0x12fa50fc2811045 0x12444f64a2181de 0x28962ba85fe9447 0x289e2ff81b701cd) (w 0x2862514c25912f5 0x129c2ff4a1983f6 0x28b613c820a9457 0x28c60fd8a2f813e)) (q (w 0x87a519c18f022d 0x17fa51ac10f0486 0x12c42ff4a378956 0x179a51dc5731473) (w 0x41251ec553052a 0xc242734a3f8cb2 0x290e1ef84d29483 0x17b624085510bd9))) (q (q (w 0x250a522c2a505b1 0x17143f94943886a 0x292615287b6948f 0xcd605d83350851) (w 0x2922525c54709c1 0x8442704a4d8b8a 0x151c2e185e7149f 0x2400580a694a3)) (q (w 0x210e09188428017 0x1042529c491148d 0x28b252ac20b0126 0x10b44b34a2d83f6) (w 0xcc6252833092cf 0x2522460c1fb1181 0x7cc2ce4a578ab2 0x296e07582de94b3))))) (q (q (q (q (w 0xe8a52ec49d08a1 0xa9416b4a5f8c36 0xea41d585fe94c3 0x2996184835694c7) (w 0x233a533c3850819 0x9fc44248cf83f6 0x7ec152822c910b 0x75c1e6858894d3)) (q (w 0x29b60c9855494d7 0x92a537c1d30b11 0x114c2614a71840e 0x29d632380b294e7) (w 0x137a53bc3d90b35 0x24c44b4a798612 0xf642938a6494f7 0x15dc2ca432b8656))) (q (q (w 0x29f6231840094cb 0x28ce2718a3309bd 0x200a53fc3e906c1 0x180c2f248038c2e) (w 0x11fc2064a818a8e 0x11fc30285e49507 0x2a1e11c86c6950b 0x8ba544c40b09c5)) (q (w 0x2144264a8b8f7e 0x8ac4f0822f053e 0x2a3e0878216951b 0xce20efc1df03d1) (w 0xd5c1b083b10082 0xe04221836883d3 0xaa415588049523 0x2a5601781169527)))) (q (q (q (w 0x1ee254bc4df0316 0x67c0954a998c22 0xd1a54dc4f509f2 0x14f41e285d706f6) (w 0x27ee28189fa953b 0xdc252ec47914b9 0x1e3a54fc3d707c2 0x5b2550c5070a1a)) (q (w 0x17a42f2819304ca 0x6c31b8a909547 0x8242ed820b0bb2 0x2a9e14285da954b) (w 0x7ec0ff801f0c59 0x2aa61ff820b041e 0x412182c47d0609 0x18d432c80af12d2))) (q (q (w 0x177a555c6750ce2 0xedc2bd4aad82fa 0x2ab410441b7836e 0xec21143b7850a) (w 0xc9a556c0af045e 0x124440b4aaf872a 0x124447a4817854a 0x436052810c9563)) (q (w 0x267a3e3c42d0f8d 0x1a6436a4ab3821e 0x1fb63f684208dab 0x17aa55ac42d103d) (w 0xdf41a34ab784d2 0x155c24485fe9573 0x2ac62e28ab09577 0x1f0a42bc3cb10ad)))))))) (q (q (q (q (q (q (q (w 0x150c2ec4abd88c6 0x90c1458a8e957f 0x2b0e19e84ba9583 0x29da562c3090825) (w 0x10e42e14a778ae6 0x2b262298858958f 0x25ca565c6170f71 0x180c4904acd88c2)) (q (w 0x7860f088f2959f 0x20d21d4c3a909a9 0x23ce4d483950b42 0x2842017c02f0625) (w 0xfbc26949a988fe 0xcc6217833095a3 0x231a51ec6071479 0x10cc35d48c7885a))) (q (q (w 0xe1e1c38a668d77 0x1ee2195c42d0655 0x8dc4944a6788f6 0x1b9630d86e49253) (w 0xe92243c36b090d 0x11b43d643a5892e 0xe961df83a48f5b 0x2b4e22a846106d1)) (q (w 0x1c1248fc91f1401 0x1a9c2d548499092 0x89456ac6371403 0x1e9c18e831b015a) (w 0xbf456bc41f0842 0x2b661f9840107e6 0xba56dc96b0bc9 0x2a6426f84e10716)))) (q (q (q (w 0xfa421e402f8a8e 0x8aa56ec4cf09a2 0x13da56fc25504ae 0x6640cb889b9136) (w 0x2b8e18d84f495c3 0x126a572c5a50805 0x1002573c6810d66 0x18dc313836908b6)) (q (w 0x2b4101822e95d3 0x11b4447840095d7 0x176c00e89bc95db 0x15aa4dec4030802) (w 0xe5c1a64aef833e 0x41a578c3170faa 0xea42674af382e2 0x6540cf85888753))) (q (q (w 0x283e2d08a0e95eb 0x16142c4817712a5 0x8ac01b80b295ef 0x1042144af9845a) (w 0x12542fb4afb807a 0x1eec2fc4afd8b96 0x2bfe34f83268f77 0x2c0624a84971009)) (q (w 0x12fa581c5530bc9 0x4b2582c4c106ee 0x2012583c6350cd2 0x18ea0e6c3d3039a) (w 0x18d432e43d38c52 0x16b43a54b09820a 0x19940954b0b8b66 0xf242c44b0d8ce2))))) (q (q (q (q (w 0x15341f18592961f 0xb7c14f89c29623 0x3bc4e74b1385b2 0x2c5e1e48868962b) (w 0x130c20087a5078e 0x1f0c178809d01d2 0x1c34387857b035a 0x1c1c1f983710882)) (q (w 0xdc423c847b0e16 0x15ee1c884530526 0x2c661fe84b30909 0x2c6e11785a709ed) (w 0x258c2014b1d8246 0x1fc40dd81230292 0x1c2c07c82ef05e2 0xa4c16683f31632))) (q (q (w 0x1c3c280839108a6 0x1c3c29d8a0c92c7 0x169c20e822e9633 0x48c27b84fb097e) (w 0xbb417887f101d2 0x1c1c23f870b1632 0x155c2bd836f12c6 0x26142298607059a)) (q (w 0x1c242dc87010526 0x1c3c28087df0b6e 0x1c342d6871113fe 0x12c41b8457b8b6a) (w 0x15ec2ff844f12c7 0x26143ef83910c0e 0x28f415b457b8526 0x211a2bdc57b13ff)))) (q (q (q (w 0x167251ec1270556 0x25043824b198a8e 0x4d427e49418e1e 0x82c00d8b08963f) (w 0xe5c2c24b218412 0xa62591c55f0bee 0xac2592c16702d6 0x8e410b416582ca)) (q (w 0x123c24586a48563 0x2ca60cc8566964f 0x2cae238809f1061 0x25c596c2f91095) (w 0xfcc4728401013a 0x432597c31d062e 0x118c201410d8472 0x2cce319868c9663))) (q (q (w 0x1a663528699064d 0x8aa59ac6a30d49 0x48c11544ef89de 0x17142488ad8966f) (w 0x2ce6091814c95b3 0x130a59bc1fb166d 0x14fc4024b3b81da 0x220e0918882967b)) (q (w 0xd1a563c52b158d 0xf3c2c44b3f8636 0x2bfe31b8afe9683 0x2d0e2708a9509bd) (w 0x16aa5a2c6a30b55 0x2b42104b478be6 0x2d2e454822a9693 0x8c250dc47f1435)))))) (q (q (q (q (q (w 0x9ec16b4b4d883a 0x2d463d787a2969f 0x2d4e091898f1051 0x1ff25aac6370d3d) (w 0x4040a747fd8c56 0x23e618d88f896af 0x245a1e9c3d300a9 0x23e248bc323015e)) (q (w 0x116c2eb4b598246 0xa7451b4b5b8b8e 0x48c4c7822a96bb 0x2d7e2448b4a931f) (w 0x27ba5b0c0990c59 0x2d345a549ef853a 0x2d3609182a516a6 0x17625b1c55d1009))) (q (q (w 0xa942fe4b658b8a 0x2da631a866896cf 0x24ba49ec1231279 0x16945714b6b8246) (w 0x124425d4b6d8f46 0x9a416b4b6f8792 0x116022833696e3 0x10a219bc1d305ad)) (q (w 0x3f42724b738856 0x2dde134820a96eb 0x8225bcc4570975 0x158c2fb4b7b83fa) (w 0x18cc3654b7d8926 0x2e06279814a96ff 0x26ca356c6ad07a9 0x283c20f4b838542)))) (q (q (q (w 0x66c0a64a0f872a 0x19c4090862e970b 0x171c22185d6970f 0x172413985d89713) (w 0x2e362b086709717 0x16125c7c1731009 0x20325c8c58902ee 0xaec1794b9385ee)) (q (w 0x11842614b95847a 0x175c1bb8584972f 0xa8433a4b998a7a 0x23fc3db4b9b854e) (w 0x17d420f4b9d8ab2 0x4c3174b9f8b4a 0x2bac0a4814d015e 0x2e8e1f98aec9743))) (q (q (w 0x13da5d2c39d06d1 0x156447a8ba78b3e 0x2eae14f88049753 0x19c25d6c0af0c5d) (w 0x4a448b4a3f947e 0x66c0d184f6975f 0x211c0a182089763 0x1c3244bb385ae)) (q (w 0x118c2ed4bb595f2 0x2ee60bf858a976f 0x2eee51785a910e1 0x18ba5dec1050341) (w 0xec0a64bbf8142 0x16225e0c327006a 0x2e6a5e1c3a1072e 0xb5a5e2c2df04fa))))) (q (q (q (q (w 0x108a5e3c2dd01aa 0x2d545574bc98736 0x2f3605786369797 0x272a5e7c3230845) (w 0x1a4c1b483010886 0x53401988b497a3 0x16aa5e9c1250646 0xe744814bd5888a)) (q (w 0x2f6624b841f17af 0x26ca557caaf083d 0x2f6e5cd84971652 0x116c4e04bdd8ce2) (w 0x2f7e35b849a9383 0x2f8639d85b90eb5 0x4ba5f1c25b0409 0x2f960a5814f032a))) (q (q (w 0x8125f3c03b0295 0x2c625f4c10702c2 0x2afa58cc5270c2e 0x176255fc6cb0b92) (w 0x57c0974beb8b92 0x2f945798107029a 0x2fbe1ba84c297db 0x2fc62e684f30bf1)) (q (w 0x16aa5f9c2a50bf1 0x19745f64bf58d8a 0x2fde31586350cc6 0x2fe61b482f915fd) (w 0xa945a682310242 0xfcc211839b092a 0x2ce4579814a97f7 0x18d457f865d0246)))) (q (q (q (w 0x52c579814c97fb 0x541a0862697ff 0x1eec27982309803 0x2bfc359849b054a) (w 0x162a601c39b0c56 0x2f1416e4c0583ae 0x1ce25e2c9a51386 0x2012395c72b0b72)) (q (w 0xda2603c903073a 0x125424b85c51746 0x302e1ba86269813 0x17ec2fe84451749) (w 0x17a25d2c6351736 0x68c6034c0d8c36 0x1c02603c9030f4e 0x30460568c0f8b72))) (q (q (w 0xc84609c5b50e19 0xe4608863706d2 0x2b7260ac3f3083e 0x16e43b54c178c16) (w 0xfa41ab4c198e7a 0x185c3cd4c1b8a3e 0xc9c27685aa983b 0xd9e1b3844515fa)) (q (w 0x2f145f680eb00a9 0x18fc1b388690642 0x1a4433086950cbe 0xc04045868d0d26) (w 0x107c01c837b0c4e 0x18fe2de870c86cf 0x107c38083670636 0x111457886a486cf))))))) (q (q (q (q (q (q (w 0x1fcc3178c010c4e 0xe41bd8367015a 0xd9e3d483f3083e 0x1bb438783eb1631) (w 0x53c0dd81d103a6 0xbf400a801f0e0a 0xd9e385871306ce 0x19ac0a484f3025d)) (q (w 0xe742ec836902fa 0x17140af81c704fe 0x116c6038903148e 0xe41bd89a506ce) (w 0xd9e3d483f3083e 0x1c3c00f81d3029d 0x117460087b9182a 0x114c3898c110c0a))) (q (q (w 0xfcc20f803906f6 0xd9c38a870b0f52 0xfcc201840511ca 0xc6c56b8bec86cf) (w 0x197c2e288690682 0x1a62222c3690cd6 0xbf400a801f1702 0x116c481839d088a)) (q (w 0xdec2298a5f0e26 0x1ea41f9841f0072 0x239438944458dfe 0x1c0c22287150fbe) (w 0x101437f870b06ce 0xd9e1f9840308a6 0x1a9c32a866b17d9 0x41c0a4444589ae)))) (q (q (q (w 0x2b5e1378bea8cc3 0x2c6617e83171095 0xbd25c0c1cb1405 0x2e925f5c2930c36) (w 0x47c4024ba58c6e 0x9642d54c118642 0x192c00180b0983f 0x11541bd8ad310d2)) (q (w 0x1c4c2bd87149843 0x11941b34c238dfe 0x27f21b3c3f30806 0x5b2499cba91266) (w 0x212a612c2b30572 0x309e04e845d08de 0x18b24d5c0111355 0x107c01c8085013a))) (q (q (w 0xd9c614c7a907e6 0x4400d814e9857 0x17f41ce8c26985b 0x107c01c8085054a) (w 0x1c0c61587a907e6 0x305438a4c2b86ce 0x309c19086a6982b 0xa7c11286c50b56)) (q (w 0x36c06b83f305aa 0x18d431b847108ba 0xb5601c8085013a 0x274237845d1829) (w 0x30561b38c2b0f52 0x1612615ca5f0e15 0x30aa617c395073a 0x3054238871308a6))))) (q (q (q (q (w 0x29840584c31840e 0x26945e289c301aa 0x18b25e2c0850e06 0x2f12619c41f0072) (w 0xe431a862b0c8a 0x30c4200801d083e 0x81c1b387a9010a 0x19745ff4bc587e6)) (q (w 0x203c5fc4c358c6a 0x30de1148bf98246 0x25fc14481a30ce1 0x246e48d89030f4e) (w 0x1ea4619c3f31865 0x26364c687009873 0x30ee3858a5f1789 0x8040dfc1bf0ce1))) (q (q (w 0x30d4115834100aa 0x18ac31e862f0802 0xa7415a816f17f2 0x18dc20081bb05e2) (w 0x30dc4b0814880ab 0x11e41b8839300aa 0x186c07c8c3b0902 0x100400e86370e16)) (q (w 0xfcc20f80391862 0x263414987a9010a 0x81c1b38093178a 0x246e48d871280ab) (w 0x2ffc58c8229101d 0xe431a865d05f2 0x25863d483f3083e 0xe431780551235)))) (q (q (q (w 0x214200841f003a 0x81c1b383f30f52 0x9dc10740559862 0xb3c454491b81fe) (w 0x7c106820f029e 0x7fc51742cf802a 0xdec48d82cf174a 0xfcc20f8039080a)) (q (w 0x2d825d2c6ff0f52 0x2e942014b618142 0xfcc20f803916c2 0x29825d2c6ff0f52) (w 0x18d433889c304ee 0xb3c2024bc58c5e 0x21b408d8bc50142 0x1c0c4d28ba5015a))) (q (q (w 0x107c01c80550dfe 0x83a167c7a907e6 0xda25d2c0ff02e6 0x17f42fd839d0b96) (w 0x2fe60bb814e978b 0xc842ac8afd10d1 0xaa44074c318636 0x3fc31387b51632)) (q (w 0xe40fd80ad0342 0x10141bd87a9083e 0x2f92407c3f30806 0x745fb4c3591ea) (w 0x107c1a0896097ef 0x15437f496187e6 0x82c1348c0c80ab 0x198c61a4c0d83fe)))))) (q (q (q (q (q (w 0x654401866d0e1e 0x168c0fe826902e6 0x834107814f0296 0x303461c8101002a) (w 0x10143d4841f0072 0x30361f9840308a6 0x203e0d08101101d 0x2f92606c09f181a)) (q (w 0x18b261ac3410636 0xf4a61bc0390142 0x268a03cc14f00f2 0x3fc3da4c3b8552) (w 0x30341674c3d83f6 0x301a167c70b00aa 0x82c389845b04e6 0x10141bd841f03fe))) (q (q (w 0x3042603c3f30806 0x19c43328be508ba 0x7f45d2c195174a 0x54106814b029e) (w 0x1ea420f80390202 0xfcc201840506f6 0x83407f8c06981b 0x2d846068c3903fe)) (q (w 0x1ea41f9841f0072 0x2d8404f880e96c3 0x1a8202ac2cf00aa 0x22a42fb8be3073a) (w 0x258460542cf8b46 0xe423284010976 0x1ea404283f3083e 0x1b64594480f9852)))) (q (q (q (w 0x173433b86a10396 0x17f42fd8bc5073a 0x260c114812308c2 0x30b40a5840112ae) (w 0x203c008801d0036 0x107c3d483671852 0x17ea407c05507e6 0x203a4abc5cd04aa)) (q (w 0x15602a83f310e2 0x2c62407cc350c4d 0xdec080862708ba 0x18ac331880e92c3) (w 0xe4201840506f6 0x203e3d483f3083e 0x540a58ba5029d 0x258410681fd101e))) (q (q (w 0xe4201840506f6 0x203e3d483f3083e 0x258618b831b1669 0xc5c4b086a117e9) (w 0x2e9635585aa96c3 0x1a3434883210ba2 0x9c45b0830110d2 0x7fc105894708ba)) (q (w 0x10141bd880f0006 0xd9c1f9841f0806 0x70433845d180aa 0xe042a2480f8396) (w 0x11b422d86a497eb 0x6fe0e481be980f 0x7262a3852709cd 0x6fc0ca83d30295))))) (q (q (q (q (w 0x2dea605c62f0ce2 0xd045fb4b7b84e6 0x21461b4bf78636 0x2143164c0d883e) (w 0x174661485d09823 0xdec58c86ab17a9 0xfcc0fd8403080a 0xdec3134bd58636)) (q (w 0x2a32614c403080a 0x25143e94c358246 0x178c2724c378e26 0x28408081a08bc7) (w 0xfcc5ea8c289873 0x2bc04f8c390c6a 0xdf42ef4c3f815a 0x301c57484011883))) (q (q (w 0x309c2004c438c5e 0x37a622c14f0682 0x2ff406083d301d6 0x1004313836306ca) (w 0x18bc32683f305aa 0x1c0a623c0af015a 0x16d43984c499846 0x313612f85aa9897)) (q (w 0x98406f4c4f8456 0x89c16b85ab01e6 0xcf45ff80770452 0x19461384010682) (w 0x41c0bc817b02be 0x194c3268643188a 0x190e31a865d0c5e 0x16ac4e185cf1631)))) (q (q (q (w 0xd0417c8bff044e 0x19741668c150802 0x18d418d86ab0c86 0x107c61f8367062e) (w 0x17443d480ad015e 0x3cc06f4c4587e6 0x6fc0b9817518a3 0x16ac13085cf0ce2)) (q (w 0x2c645ff811b044e 0x309c200834105f2 0xc6c3558643188a 0x107c61f8367062e) (w 0x18bc329864d07e6 0x2bc05686350cba 0x311a0bac5d10f52 0x524338837f02f2))) (q (q (w 0x8a4151829f0c4e 0xfcc16a8bc70802 0x312405780ad0c5e 0xb563d483f3083e) (w 0x2ff420083630c4d 0xb340e883d3182a 0x5d416a80af015a 0xfcc20f8c3f06ce)) (q (w 0x5d602a85d10f52 0x2b7c115825d01bd 0xf4c03881bf0402 0xdfc57f8bfd0246) (w 0x18bc1ff862706c6 0x30fc0ba8c4884bb 0x1543d483f3083e 0x171c06640558ba2))))))))) (q (q (q (q (q (q (q (q (w 0x33623883f31382 0x310c09182890cc1 0x189c12e83631782 0x11c420080cd165e) (w 0x107c61f836700aa 0x197431b869f07e6 0x1ea405780ad0c6a 0x168c2eb40558ba2)) (q (w 0xd9c04e805482eb 0x17443d4841f187e 0x307c105405587e6 0x258458c81ff16c2) (w 0x30045ab425d87e6 0x7243ab42d58c4e 0x22dc02a45d18e9a 0x193623280548c87))) (q (q (w 0x194e01c801d1821 0x2ff425e80ed07a5 0x2b0c313836306ea 0x107c00e80390ca6) (w 0xfcc3d480850802 0x1934321836700aa 0x1ee42dc874680ab 0x1814301878686cf)) (q (w 0x1c4c2298367097b 0x19360fe89c28c87 0x100a12ec31d04b9 0x832321c3f30c86) (w 0x408082d50c9a 0x97612e88690006 0xb561f988710c85 0x190e2298ab71551)))) (q (q (q (w 0x4019834d0601 0x190e1bd841d0c86 0x1a3c321825d0845 0x123c25a8b270d42) (w 0x1e6c2a38acb0f1a 0x114c1bd82d50f42 0xfcc2018405088e 0xbe418e8b1884bb)) (q (w 0x151c29384de85ab 0x194e1dd89248c87 0x97602a809f04b9 0x52a330c03517cd) (w 0x198421180370066 0x28bc32682d68cc3 0x19363508b9b04f2 0x100c202891b06f6))) (q (q (w 0x15424a8497013e 0x1e6a12ec3f304ba 0x1c4a55bc79906ce 0x100c2298ab70f72) (w 0x2ade04f89a707e6 0x2b0e30b86190ea5 0x114c389870f0f72 0x2adc248809f0806)) (q (w 0x18bc3664ab787e6 0x15412e8ab68d9b 0x12d4326849a84bb 0x254c340858b0d66) (w 0x1014223891b06f6 0x19360e98bc30806 0x2ade1ba837d0b15 0x303c38a4b1990d2))))) (q (q (q (q (w 0xfcc04f864c96af 0x13da326c25d00aa 0x169c0ff81fd11c2 0x82c3a2810101fe) (w 0x16e42da8557041e 0x1c542f485ff04d2 0x1c4c2448be112b6 0x186c3c64be788a6)) (q (w 0x30565f0860717fb 0x1e843ac860f0f15 0xfcc2018be7182a 0x181c30287528f43) (w 0x2f9c5fe875a97cf 0x1e8604f87a097cf 0x1e825fec5b90e75 0x193402a83f310e2))) (q (q (w 0x3056026834c8f43 0x5400c87dd00ed 0x21a4376893b0ac2 0xeec19d83eb15ee) (w 0x3e426784d1087a 0x122420b83fd0e16 0x125c24a84910afa 0xa0c10743eb8e06)) (q (w 0x186c3854c1f81fe 0x114c1bd83eb0e06 0xfcc2e08403080a 0x1e8402a84910c9a) (w 0x976389809f04ba 0x1aaa046c0ad0119 0x46c2d583a109f6 0x2aac35f8bd506d2)))) (q (q (q (w 0x18d46148637187a 0x9c4068808d000e 0x82c2238aad1872 0x100c202837b03f6) (w 0xfae0d080ff07e6 0x13ea326c0ad0845 0x1afe0918b370bea 0xfaa3d0c5f31401)) (q (w 0x97612e8055013e 0x201402689c30239 0x18ca08ec8690d42 0x150c0a686cb037a) (w 0x108c5378033006e 0x4741cd83970742 0x265c4e085df06fa 0x1341a5411d87e6))) (q (q (w 0x251c12e43eb863a 0xd045f6425d87e6 0x22c500c4231256 0x108a5eac3010c6e) (w 0x1914058849b17e2 0x19a45f286810d66 0x7725f6c14b0d42 0xb6403a84f315ee)) (q (w 0x12d425b87dd0846 0x58c12b8bed1842 0x52c0a78be502c2 0x5400c820517c6) (w 0x2f54001801f05fa 0x1974334867f0d1a 0x111c350867306d2 0xfcc201840506f6)))))) (q (q (q (q (q (w 0x543338be48033 0x2c43168649003e 0xe8421184f50116 0x10142d380190736) (w 0x19745f4401987e6 0xe6c1cb8c1480eb 0x1d434886a10602 0x6400280010cc2)) (q (w 0x100c202844706f6 0x6612e805507e6 0x1c5203ac37b15cd 0x30743c6416386ce) (w 0x29bc0b1c163097a 0x1d41cb83a10e26 0x1ee4387407588a6 0x1c3a1b3c453040b))) (q (q (w 0x2e6c4d946498c2e 0x108c0e389c309e6 0x2c45f2814f0296 0x19a4001801f002a) (w 0x1926324870a8ccf 0x15645d2436786ce 0x5f40a745f18be2 0x29bc2c3834512a6)) (q (w 0x19fe35081d30be2 0x21a433f83670e25 0x1a8434086450cce 0x111c00c8075092e) (w 0x100c202837b00aa 0x1a4432e401987e6 0xdc1a68bff0602 0xe6c1cb84230066)))) (q (q (q (w 0xdc21140758002 0x197418e804d17fe 0x403a86a110d2 0x1c0c61586fe86cf) (w 0x1c4c1f9840308a6 0x100c1bd83670032 0x15412e8405088e 0xb7a00cc8cd07e6)) (q (w 0x74c333c0db01ae 0x280233fc45302c6 0x1f76042865d0cd2 0x16e439e86430e8d) (w 0x18b45fb84229403 0x178a5d2c01d07e6 0x2e943308bd581fa 0x28042dc87471242))) (q (q (w 0x25c17b83f3097a 0x58e38a871302c6 0x1d145e98ba50c4d 0x742dc80970b6a) (w 0x58c0e98715156e 0x1c4c1f9867f0802 0x19fe4c6870282c7 0x24c38981630e56)) (q (w 0x1a843ee8ba482c7 0xfcc00e82f906ce 0x26366168b190fbb 0x74c4c686670801) (w 0x743ee88688ccf 0x1c3c3218704931b 0x125424b87dd05ee 0x280604b8c268fbb))))) (q (q (q (q (w 0x9a416f81d10dd9 0x2b7440180e901ee 0x105c1fe85c10e1e 0x1c2c1f9840108a6) (w 0x58c3ee86490912 0x125c24a83f30cce 0x19fc37f416382c6 0x154389809302c6)) (q (w 0x1caa0b1c01904ba 0xdd442e46498922 0x122c247898d0ccf 0x119420047dd87fe) (w 0x19fc1f987dd10bb 0x58c38980930c92 0x6612e80550032 0x1cc436b855711f5))) (q (q (w 0x186c16085b50bfe 0x1ee42da878e82c7 0x145c26f4649897a 0x1b5e3cd85470cff) (w 0x2f0a3eec6490f2a 0xe8447d87dd03a6 0x2ade57387dd8736 0x270a4aac0ad12a9)) (q (w 0x53c0e381d317b6 0x1b6431b801f002a 0x125c1b386a106d2 0x2adc1528b4d12aa) (w 0x16d43aa4ab785ee 0x1c5458cc7df15bb 0x2b9c1cd83a111f6 0x80c5a3895497a7)))) (q (q (q (w 0x1f5e1d187d6968f 0x52c19382270845 0x18dc00f82fd002a 0xfcc3558b470b56) (w 0x540a54bdb892e 0x2f8e5758637003e 0x1f5e3eb8ac30e1d 0x7c00a814f0396)) (q (w 0x2d1c2e686371602 0x46c09186ab17b6 0x1a041b4869717c6 0x125c1f983670d42) (w 0x111c37f8ab717a6 0x100c202837b08a6 0x2f1a55bc71307e6 0x312c39c4bd383a6))) (q (q (w 0x7416a8afe97b7 0x2fb6008834e97d3 0x4845f8c03517fd 0x4845f8842297ef) (w 0x2fc632b862b015e 0x162a60ac25d0dfd 0x24ac3248c1d83a6 0x48c1934c21867a)) (q (w 0x1a345fb8be30d2a 0xd945e883010cbe 0x179429d8c2097a3 0x3f42f1821c9843) (w 0x8044e1814f0bc7 0x18dc31a86a70b56 0x25c00e82f70126 0x24ac18e86051842))))))) (q (q (q (q (q (q (w 0x2dd2610c34107e6 0x162c0a78b758a76 0x1b5e3ca86d703a6 0x1b5c61085b50f09) (w 0x2f4419e892b0682 0x7417b83f3083a 0x8945e9433d8892 0x1b5e35386490b56)) (q (w 0x155c2d387f90bfd 0x1fe609188fb09f2 0x89c4e185e30291 0x1a9c36b85ab0402) (w 0xbdc04986050ff2 0x7404286350c6e 0x162c0be81488bc7 0x169c1a281d3186a))) (q (q (w 0x1fe427c8bff097a 0x139225ec01d0246 0x89c2a889c3107a 0x1b5c2d584850402) (w 0xff42f184bd0d4e 0x18dc17b80550912 0x18a432a825d0c6a 0xfcc21180af010a)) (q (w 0x2bc3138715003a 0x112419e8423010a 0x1541f983650882 0xc9a19ec01d04ba) (w 0x48c57384bd85f2 0x140568aeb0846 0x1acc35b8bf10d36 0x1541f9833d0936)))) (q (q (q (w 0xdc219ec01d04ba 0x1c2c2f1c48108f2 0xbdc19e83930fba 0x15412e8019156e) (w 0x11bc573433d982a 0x2fc236bc4430736 0x110c24d86b3013a 0x100436b8423010a)) (q (w 0x1c523eecab707e6 0xe8447d8a6f0c92 0x114c36b87dd072e 0x641f9833d0802) (w 0x18da19ec05504ba 0x25545fd82310242 0x71c5ee4649854a 0x18bc31a8bc7037a))) (q (q (w 0x1b4c32480af17a6 0x25541f9801d17e2 0xb62324cb4d054a 0x100436bc0db01ae) (w 0x2adc1f982a50c92 0x1f7419e87128fbb 0xcf602a825d0032 0x2f7a3eecc130e29)) (q (w 0x24ac575800717a2 0x10743ee81230646 0x304a41ec01d07e6 0x2f9c244883d0ff2) (w 0x58c396483d8e2a 0x58c2f18b1882c7 0x214313833b0e16 0xe6c03a84230ff2))))) (q (q (q (q (w 0x1c5441e839306c6 0x7424483f317ce 0x1f2c33f873282c7 0x5c44c445e38e62) (w 0x80432c8991037e 0x2ab43308bf71782 0x2fc434b8be905aa 0x1a823e5c01d07e6)) (q (w 0x2d1c355869d097a 0x12541f987cb000a 0x203a25ec41d092e 0x2fdc5e082010cb2) (w 0xb5441ec697155a 0x741f98bf117d2 0x1a842a085869633 0x1aac3518671101e))) (q (q (w 0x2d1c08d85f50552 0x12f458c8aeb12aa 0x58c24b849507e6 0x1f7c62544bd956e) (w 0x100422987150e06 0x97455b833d02c6 0xfcc2e9801900aa 0x245c1cd8c268fbf)) (q (w 0x1f7c09187f915d6 0x2f9c38a81630802 0x2adc19e848907e6 0x15412e85d30032) (w 0x2140578c2682c7 0x125c12e8ab70846 0x64200805502c6 0x25ea3efc3f30ba6)))) (q (q (q (w 0x1a7433a86a90b9a 0xc9c4c881cb0d2e 0x2bfa5a3c001185a 0x20f65a38bf1107a) (w 0x1f5a5a3c3eb1401 0x58c24b8b47107a 0x10741f9840108a6 0x6455b833d0fbe)) (q (w 0x25c02a825d0ba6 0x174c00c825d156e 0x1f5e12e86ff00aa 0x162c2f88201101d) (w 0x262c0df47df8b0a 0x20f631783d3028e 0x302c0df817318a1 0x89c2d585cd04c2))) (q (q (w 0x18bc579883d17fe 0x18a432a80070c9e 0x1e406a81829317 0x46c0a280650cea) (w 0x16ac2e685f30456 0x266c2e840798c6a 0x89c0a2c14901fa 0x37c03b80f28307)) (q (w 0x1ed408d817900ca 0x1734130814f029a 0x262c0c185ab00f2 0xbe41be837f0fbe) (w 0xbdc049836906ea 0x18d4317863707fe 0x7404280070c9e 0xdd41be87de80cb)))))) (q (q (q (q (q (w 0x1a9c03285e306d2 0x18bc31a86410ca2 0x2140578bf10c6e 0xbdc00e84bd0846) (w 0x6455b83f30fae 0x12542e9833d04ba 0x19602a8163092e 0xdf441e87df0289)) (q (w 0xfcc1b4837505f2 0x125c24a8093067a 0x18bc5f182f702c6 0x18a432a8bff0c6a) (w 0x1940918aeb122e 0x15412e8ab7003a 0x97437f85d30032 0x1e6500840080ef))) (q (q (w 0x194091891700ee 0xfcc55b8163092e 0x174c00c825d00aa 0x1de1008c4e80cb) (w 0x1b040df81830b55 0x174c5ff83d300ee 0x18a432a862f0c6e 0xf4c0ee814e80ef)) (q (w 0x96408380df01da 0x16ac360826102c2 0x174c03b811b044e 0x1954003864f0c6e) (w 0x6642b540078c52 0xdfc00385850b16 0x108c1ba82f906fa 0x18dc5f486a706d2)))) (q (q (q (w 0x1942458491091e 0xffc17b809300aa 0x745f886d30cf6 0xfcc12e85d30032) (w 0x108c58c87ca800f 0x9741f98007015e 0x122c24785d30032 0x16aa003c05500ca)) (q (w 0x1aa43448077933a 0x2d8206fc6970d3e 0xc9c17c8961189a 0x2554211811b01be) (w 0x14056808715d6 0x9741f98bdb000e 0x124424785d30032 0x1e02a80650916))) (q (q (w 0x15a42d381a30455 0x37e09188fb09f2 0xdd417c8b3b07a5 0x194245848f06d2) (w 0x2ffc5f183ff00aa 0x2bac48b86290caa 0x6400e812304ba 0xfcc42e80070ba6)) (q (w 0x1941f988ad00ca 0x3bc5f78368800f 0x2f020a2c01d0c6e 0xdd417c84c305a2) (w 0x4841b384230462 0x2fc434b8145015e 0x174c00c825d07e6 0x1c02a848b091e))))) (q (q (q (q (w 0x58e00e83ff00ca 0x60e35486c30b55 0x1a5c19382f916c1 0x2554211829f0306) (w 0x58c00280ad010e 0x123c2e9801907e6 0x154032848b0922 0x88c2d54163800e)) (q (w 0x28a44e186c505ba 0xfcc0b1885c8307 0x60c5f1416380ca 0x1a841b386ab1626) (w 0x101425b846115a6 0x9741f981630806 0x124424785d30032 0x19400380550916))) (q (q (w 0xdd41a2862682c7 0x195420084c317fe 0x26ac314846501de 0x11845f183688307) (w 0x245c0c18403080a 0x1c0b1812315d6 0x64032848f0916 0x97402a83f30ba6)) (q (w 0x21c03b8954800f 0x745f186370236 0x1a8c1b380658d12 0x12442478369164e) (w 0x35426140778916 0x1c4c0c1c5df02c7 0xffc003837506fa 0x97402a83f300ee)))) (q (q (q (w 0xdd41be818280ef 0x1dc00c898d0307 0x154245848f04ba 0x5f4083407787fe) (w 0xfcc03b885c837f 0x16ac12b866e80ef 0x6fc32a865b09ae 0x26342248b891382)) (q (w 0x1984002801d0032 0xfcc02a825d00ea 0x16ac1a0844483bb 0x2e9404280870846) (w 0x96600e825d07e6 0x21c34684d70b55 0x112412c8ae90602 0x97402a83f3131a))) (q (q (w 0x21e0ee801d0032 0x7740438c111791 0x21e1f9801d00aa 0x108c01b803317fd) (w 0x7763308af31782 0x77460883270845 0x1acc35b86570d36 0xbe41be886b0936)) (q (w 0xfcc043836306ca 0xffc00c825d00aa 0x8dc3804087803a 0x21e03b808684b3) (w 0x16142b581c10b15 0xb46238840084c3 0x661f98019010e 0xd9c211831d17a1)))))))) (q (q (q (q (q (q (q (w 0x97402a83f3015e 0xd0656e875a810f 0x175c4e0817f0a85 0x111607c8ad086ff) (w 0x203c13081bf0291 0x89c5ff834506fe 0x80402a844904ba 0x17740be8bf8844f)) (q (w 0x2ffc08d86750512 0x80411384231802 0xda432a84490b56 0x189c3688c090d4e) (w 0x18dc31786290c6a 0x2fc43698055010e 0x1112043c3f304ba 0x1c3c376843d0c1e))) (q (q (w 0x89e38583410e2a 0x89c5e1897f101d 0x189c19d8af100a2 0x21c24b80750c5e) (w 0xfcc20b83fd012e 0x154244825d0b82 0x741ff801900ee 0x19203ac0070e26)) (q (w 0x195c354869b03ba 0x126c35986b70d7a 0x21ac3894065803a 0xd9417c837d00ca) (w 0x1541f9807506c6 0x6403b800704ba 0x1c4c1f982d107fe 0x17244bd4019800e)))) (q (q (q (w 0x176c144854280cb 0x2664440859f0bae 0x24ac18d804d0d96 0xda443486730c6e) (w 0x122c24780970306 0x29f400e846300aa 0x1c389801907e6 0x1de07c870a80eb)) (q (w 0x125c2e28ba31319 0x11c42008b57092a 0x21e12e805507e6 0xaba0c1c6231251) (w 0x37c4bf822b0aba 0x23ec27c83a10b4e 0x2f4424d40df8246 0x1d406f839b0636))) (q (q (w 0x2fc436986b30d0a 0x100402a86371812 0x245c12e89ab08e2 0x21c00c812315d6) (w 0x66003871307e6 0x239203ac1bb05d5 0x1e00387130032 0x47200cc0b90469)) (q (w 0x3bc1408145142a 0x154245848f012e 0x29f400e800708c6 0x8a40a440b987e6) (w 0x19544e181bf178e 0xe6c31486350846 0x1acc2d1849b155a 0x2fc44e085db0bbe))))) (q (q (q (q (w 0x274238897f0502 0x97402a83f3012e 0x2e604380b9000e 0x2e4043864905a1) (w 0x1c12e805507e6 0x2e61518674810f 0x512043c08711c9 0x10041ba809706ce)) (q (w 0x3bc23284c30806 0x122c247825d07e6 0x1c043833d00aa 0x1565008404800f) (w 0x2e52043c0070df9 0xa2c0ef40df83e6 0xb0430782f305de 0x1c0c38a870b00ee))) (q (q (w 0x7ec556411d8fe2 0x130c5668b16828b 0x77612186c6837f 0x89e3e18093010e) (w 0x89c12ec09f0dfd 0x152c27342278f86 0x1ce2130c5290216 0x89c38142af813e)) (q (w 0x2fac56081de844f 0xbbc15981de867b 0x77c37342b385ea 0xd06159828d128a) (w 0x214c1b3c2cb1449 0x18bc057899086ff 0x1116151895505ba 0x12de4cb8a150ce9)))) (q (q (q (w 0x266454d4445888a 0xb7c0cb82d8897b 0x9ec2ef44b7896e 0x1c04077844489af) (w 0x123c59386a10e26 0xfcc200801d0916 0x43c29784e2888b 0x17762d182088ba3)) (q (w 0x178e37f88790e25 0xfcc20086670889 0x21a222c2270f86 0x16e438a46418472) (w 0xc02222c4450c93 0x12dc075805315e2 0x18a431a86930c76 0x12de05782810c6e))) (q (q (w 0xfcc200837d10c9 0x108c04284b68c77 0x7411380070736 0x12de3e183f30802) (w 0x12dc57382811381 0x18ec11384450e02 0x147427144b7844e 0x196e1918c028c77)) (q (w 0xb5a25bc4b70e25 0x19861048b2102e2 0x19d2333c4f10259 0x21a337c26b04ee) (w 0x1f0c049869b950e 0x147438644b7896e 0xe8407e84f509ce 0x2b9c29d82090736)))))) (q (q (q (q (q (w 0x168c2cf84d704f6 0xbdc22285e30dfe 0x12dc1f982270802 0x135c37f4445810e) (w 0xfcc200844506fa 0x178a222c4b7044e 0x12dc11384450892 0x11262ee85da888b)) (q (w 0x111425b886f0e6d 0x3bc0df444587e6 0xfcc2008403003a 0x6fe113848b091e) (w 0x12de294854709cd 0x7416a865b1825 0x89c1f984010806 0x189a26bc41d0e2a))) (q (q (w 0x16d438683231256 0x1c5420e84d706ca 0xfcc2008403003a 0x135e2a883708647) (w 0xb2c2ff857909ca 0x126c220821d10a6 0x108c057862f0d6a 0x7404984890646)) (q (w 0x25c38a870b0c0a 0xbdc25b870f037e 0x1114043810f0802 0x6fe1f987010806) (w 0x73c05786cd0a89 0xe845e184230b0a 0x6fc1b1839b072e 0xbdc25b870f012e)))) (q (q (q (w 0x43c2018401003a 0x174c11383f30e02 0x6fe3248087088a 0x39a113c31d0845) (w 0x16d416285ff036e 0xb2c513432382da 0x126e16585fe888b 0xfcc0df825d0805)) (q (w 0x178e2ab85fe837f 0x89a191c4450645 0xf3c3764227815e 0x9743e144458986) (w 0x1a7e23281be8cb7 0xdfe301837f136d 0x1c4a158c10f0561 0x1792353c1bf08e2))) (q (q (w 0x181438786b392da 0xe5c1d0870b06fe 0x114c244846f15ce 0x1a7c35381bf0886) (w 0x1a9e087863a8d3f 0x5b234fc69f0dfd 0x55c35ac1e303d6 0x3e45f046b78a6a)) (q (w 0x17fc2da81b68d7b 0x1cec16086050fde 0x1af460b85b90e92 0x1b062de87548d7b) (w 0x16aa361c5b90e31 0x23458446678cce 0x101400f80d10506 0x7ec04f81a10416))))) (q (q (q (q (w 0xfcc34f8b57028a 0x5b2046c1bf000e 0x1012068c2c70586 0x23438a41bf86f6) (w 0x2af404981dc811b 0x21c37f87031892 0x2344f683f310e2 0xb0e00f8c2883bb)) (q (w 0x179c2ce81ad10a5 0x6b62a683e31622 0x221a163c4ad12c5 0x47437f40f181e2) (w 0x4760ee8007010e 0x1c022a6c8530bd1 0x171c226469f950e 0x1b3632087008d8b))) (q (q (w 0x2cbc373c37d0c4d 0x27414080cd0bbe 0xfcc20f84030802 0x1ea405780ad08e2) (w 0x336046811d181e 0x3dc16f81d70dd9 0x1fdc191826901d2 0x1c3c30284ab0fc6)) (q (w 0x1f2e2e887048e6f 0xbdc2da870d0636 0x1f5e04383f30802 0x1f5c229837f0e6d) (w 0x2ac37f80cd0e26 0x1ea425583f3083e 0x774046870b023a 0x4761dd834e819b)))) (q (q (q (w 0x1cde1f485350b35 0xfcc18b82d500a9 0x774385405588ba 0x1014161820c83bb) (w 0xc5e47380cc8587 0x2ac20b84ab0d79 0xff42018453062e 0x2343d485c107e6)) (q (w 0x77606681dd013e 0x97416180550805 0x5143d480ad083e 0x2341f981dd03f6) (w 0x1e4a046c0cd040e 0x28c404641dd8b7a 0x1d22046cb57019a 0x24dc4a240cd83ba))) (q (q (w 0x15742c441dd8566 0x23604687148567 0xc5e15181c305b9 0x4b235ec0ad0585) (w 0x2bac4aa87d78336 0x22c406a88228fbf 0x1c4a3f1c49108c6 0x1c0c3f887e312a2)) (q (w 0x23400380930dfe 0x1a7a3f1c3f3115a 0x20f6043869f8126 0x21c49c80931469) (w 0x1bfc4728703011a 0x1bfc00387f090cb 0x1c2c19e871290f3 0x7a439b48b180ee))))))) (q (q (q (q (q (q (w 0x22c20f4c1f30a6a 0x1f8e04387e310ca 0x1c0a00cc1370031 0x199a3f1c6ff0fc6) (w 0x8b411785f30556 0x1f8e43c87e28ccf 0x96c2d584ed0d55 0x202212dc5c50bee)) (q (w 0x1aae14b885301a2 0x219630d80f90681 0xa5414681df127d 0xc9c02a840090f3) (w 0x1a04315869d05fe 0xec09686630cd2 0x1eec11884f3033e 0xd2a02ac3f30846))) (q (q (w 0x22c617e84050022 0x2fb248bc2fd1659 0xc9c2b38405078a 0x18ac34e86db05fe) (w 0x198c334866b0d02 0xe74279819f025a 0x2b42fe8b4b0b96 0xe400382a50fe6)) (q (w 0x2343d483f3083e 0x1fce34d870085ff 0x125c24a800700a9 0x15604682a512aa) (w 0xbdc3e5c9170f95 0x21c1f980791253 0xa944aa8497092a 0x1f8c02a808d015e)))) (q (q (q (w 0x24a420240798fe6 0x255402a80af00f2 0x1f8c1f987f3054a 0x23424b8495010e) (w 0x1fce04988e480f3 0x23c355c6ab0561 0x2a61fe800f0152 0x24a624b849510d1)) (q (w 0xfcc494892b0c7d 0x1aaa494c7010152 0x1c4c32089290156 0xdec3f9808d0e02) (w 0xfcc04984050f86 0x255405787ca8c83 0xbdc32082a500aa 0xfcc03c8093080a))) (q (q (w 0x125c24a80870fc6 0x15842fc4055811a 0x2b8c2cf87b680f3 0x1aae31f87008c83) (w 0x1541f9841f0636 0xfcc41e84048f97 0x2141ff89bc8fe7 0x16ac04582ce9253)) (q (w 0x1f0c22d869909da 0x2e8c153839d1252 0x26942e287a71206 0x1ea41f9841f0072) (w 0x1cf2167c08d0fc6 0xbdc043869b0ba2 0x1c4a276c7f30f96 0x21c27687010152))))) (q (q (q (q (w 0x1ea43e582cf1866 0x2a636687f300aa 0x30c4387810f0391 0xc38986ab0e0a) (w 0xfcc20f80870152 0x1543e582cf05ee 0x23441e87c306f6 0x1f8c02a82ff0fe6)) (q (w 0xfcc12e84048007 0xe00186fe80ab 0xc02ac20700a9 0x7260be82088153) (w 0xb5a167cb9b1291 0x1c0a17fc5f91652 0xf52276c71310ca 0x3ac2fa834d0b0e))) (q (q (w 0x108c06e82d70066 0x3040be817102f6 0x7f4082891705aa 0x9e4517820f03fe) (w 0x1244001800707e6 0x193c34086af07fe 0xdec1b4865f0d06 0xbf40468497092a)) (q (w 0x188c30b87588183 0x5f400f810481bb 0x5ee13d85d9041e 0xa16ac5610b0d) (w 0xc0217ec3f3128e 0x30413c820f003e 0x19cc34683ff0006 0x23424a849706f6)))) (q (q (q (w 0x1c2c3f584ec8183 0x23424880070182 0x196a054c2fd0152 0x1c0400180a9040e) (w 0x18bc60340a9810e 0x101420080990142 0x96c0bd82ac8183 0x1a0435086590d0a)) (q (w 0x2e8c1ff845b180e 0xe7406081a30b8a 0xfcc20f80391206 0x264050884c8183) (w 0x208c2018aa712ae 0x240c01c81a30182 0x17143d387a9083e 0xc046800707e6))) (q (q (w 0x303420240c18152 0x2a400183f30f52 0xe413c8aa882f7 0x96e3d483f3083e) (w 0x77217ec0030152 0x1b0411e861b00ee 0x2ac259831b019a 0x37a066c3f3083e)) (q (w 0x12cc3cc87cf01ba 0x376381823d10ca 0xda406fc19b12e1 0x27f41908ba911ea) (w 0x5ec1bd808d0d82 0x77605483f3083e 0x17341eac66d1165 0x17dc2fe898302ee)))))) (q (q (q (q (w 0xe541ce8c2f0b12 0x77411e89330d32 0xbf4066845d01ba 0x1ea4055841f0072) (w 0x304054808d07e6 0x1c4a066c17b06f6 0x186417640dd840a 0x24cc4a2878703e6)) (q (w 0x16f415d87851012 0x2ac3c58753047a 0x1ea40bd825b08ca 0x2a406080cd0006) (w 0x1ea2060c701011a 0xfcc20180a9181a 0x21e04380030182 0x199c116866b0f41))) (q (q (w 0x7ec1f9841d0636 0x3061bb83468153 0x2b431b891706d2 0x1c05484231162) (w 0xc04383f3028a 0x2a60468497092a 0x1a742d584f1064d 0x8bc11686690be6)) (q (w 0x33624b841d0cce 0x8341bd801f1095 0xaac5e2417b880a 0x5e431b862f0ce2) (w 0x2aa41068957003e 0x5ea0bcc3ff06f6 0x33421180ad04ba 0x1c24a84970152)))) (q (q (q (w 0x5140fd8207011a 0x1e001808707e6 0x1ea4056817900a9 0x5140fd80070faa) (w 0x21c001808d07e6 0xe00183f310de 0x2292003c4390fcd 0x15dc2cc40558216)) (q (w 0x2360018710810f 0x1382054c379068d 0x1f0a066c5470a52 0x214c547417988a6) (w 0x5660ac815d034e 0x5ee299861d0b85 0x5620d3c46315b1 0x5c42c34159821e))) (q (q (w 0x1384016889483bb 0x81610d802d89c6 0xff412dc52d021e 0xc1c53642fd811a) (w 0xffe271837789c2 0x43c29b894b042e 0x13c629e8b3c89db 0x13b43898b310e15)) (w 0xbf41f986c70126 0x4ed811a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66527433515093),(3,9445854485755054194857),(5,12080816263),(12,855785096552456327),(16,62871669684270893737582734),(18,70125667467947571225600133),(22,1044951675205615765),(23,9335174030110970511560),(34,1035941177416278159),(42,139103791587497),(50,563003834994483255),(58,7121298999747529670705),(59,12953329760),(60,572024230469156911),(67,77380144848943670346776751),(70,136346421878869),(84,4021858624766025973828),(90,100615448477828),(92,14905261980171605827628),(96,3837341644433029382212),(102,139104395534500),(104,12819292332),(110,140752253321328),(111,123617351082568498106777639),(120,508960090515578897),(134,959367338091946117),(142,941309501624582152),(154,1040433780048076967),(162,391858251249393671),(172,9335097437577800917128),(177,436899746759024661),(178,4648863265240792809516),(186,68726725247027),(188,121501874036756),(189,9187564039927108141225),(193,8892344059559316725920),(206,30239925592079),(208,30240126828564),(211,38388006895679902000422967),(214,77380587593332631518388405),(219,131957436235919),(220,8781474434586324025489),(223,418881500093194260),(228,490925348289396781),(230,18611017558423014092934938014148599854),(238,4169459615997977010213),(239,106115355779241),(240,7674633757517434462344),(242,106115355779217),(244,348489191385925354324619846342153684394153),(246,69825498669118),(247,132504104681649),(250,76473450466214450726142097),(258,8560244123285746786468),(275,391858252457369607),(285,136901613240372),(300,106115288703030),(301,9187433421791871541417),(302,12080291861),(304,132504305901737),(307,9445872497404180594843),(343,1144013269855019029),(344,103366375415977),(345,4169432591649823129647),(346,12953575596),(347,140200686117036),(350,119305065365576),(353,210474592314386611514491682822),(355,17114587340),(359,14905541237436853002284),(360,68725181661252),(362,4685981960860726591535),(382,60453080197795032116944981),(383,7423676388582859890083266424193084),(386,1013428677710029001),(395,508942495712141344),(401,77380661375799826956157078),(405,1085485721992159433),(408,123709488177287),(410,999917878962151559),(411,508942496182009897),(414,76472859994754359898742944),(416,77380587377133459648880800),(431,72846082639502610793832584),(435,1153061708514443439),(436,224306412503116),(443,76171182117822646281805988),(447,9408979020803647176885),(451,118761551700173),(452,9445818464106941358256),(455,108313439215748),(463,38387453479846891496267846),(465,1153060607593291957),(466,572019280922140745),(468,9445746396616225054880),(475,563000534513369133),(489,2656412220204165152772),(490,2361467000100808409132),(501,3837314620635906121735),(511,9298240004617022185636),(522,1013430876733251732),(546,648580475258634272),(547,52232909922324),(548,563000534983155748),(549,101712879157288),(579,138553499295951),(589,1153061708313116847),(603,1139543210030604452),(606,727940178971584252433408524311),(619,139104127500494),(621,77380587629352631303340213),(630,76169115852785211388125269),(631,4095641109555126394930),(632,37783101318059662709833774),(678,1153060607593193646),(694,77380661380311127192035504),(701,140204712665269),(750,67623992074276),(753,1153061707239112815),(758,1153060607928934588),(760,122106193763040056035655730),(787,2804229396311381688324),(788,213856219611140),(789,216055242866692),(790,243207025469734916),(791,218254266122244),(792,414377898519330836),(793,213858904293420),(794,222652312633348),(795,224851335888900),(796,130300651741276),(797,127006747730084),(799,1499238),(800,314470926191642830306598789182),(801,139104395796676),(803,3252503),(804,1499262),(805,3350807),(806,391858252256043027),(809,7711207437308577259537),(811,3219749),(812,3252517),(816,160950945671151469604966121478),(818,3252519),(821,3350823),(822,216057927548972),(823,1819489987679658030),(824,217707194990636),(825,213861052039244),(826,222105241501740),(827,224854020571180),(828,167679415926828),(831,132506990731460),(832,216060075294796),(833,220458121805900),(836,3350847),(837,508946894631018513),(839,3252549),(840,3318085),(842,3187015),(844,30830929165428868883472390),(846,3318087),(847,99517144154133),(848,222657145061452),(849,26643054691),(850,217709342736460),(851,127006747828393),(852,26374619235),(854,33853465129440271045066768),(857,77380587498691612025618512),(858,132503634845865),(859,72845197060661489580671112),(860,3318111),(861,1085491219550249096),(862,14457078662021199646750932083144818694),(863,314468205850253729818286137385),(865,140199007273000),(866,4612109407376003186714),(867,101167217844372),(874,3006791),(875,51131653275669),(878,14647138180724011745284),(879,4685981937217938128913),(880,77380144799411771899838671),(881,4464621031974131597329),(882,9335065917328413089937),(883,4021714505176212094980),(884,120960574455877),(885,103908211294240),(911,9371909852130196578344),(917,98964502659124),(923,77380144857960215047700649),(977,463922444504809545),(978,463924093772251215),(979,69827377741886),(980,51682885672982),(981,67626139820100),(982,68725181653069),(983,69825297276990),(984,3837386676579804168214),(985,463922444504735766),(986,2576009637332894140240437096529924),(987,572024230469492798),(988,140754468872412),(989,572017629976780822),(990,123710025089228),(991,51682885394454),(992,34088551882774),(993,50583374045204),(994,1013428127551529110),(995,968391031363379333),(996,1062970466795225152),(998,1085497816552276052),(1000,119305065463880),(1001,1148557007965921468),(1003,10847144917140509089798),(1004,990861195576475712),(1005,192970331111500),(1006,1032294),(1007,88859811269309687924940806),(1008,990891432280555584),(1010,140200551858348),(1011,9445854480807251869865),(1012,15637348424),(1013,101709120978984),(1014,572017632124526614),(1015,1148541612990840974),(1016,101716972797992),(1018,9445854480807251845289),(1019,1148557008301686972),(1020,633902377325937933076073472041),(1021,9445854494551952662712),(1022,387322213545590788),(1023,96113661366432238636785710),(1024,16711139414),(1025,1139543211977179324),(1026,3320765255823988736044),(1027,959366236432547972),(1028,7010591510958125162646),(1029,72846340790327503502999688),(1030,47834460618772),(1031,1783487578738401321),(1032,77380587521269540660576461),(1033,9445872508952140120240),(1034,77380144857964063808299177),(1035,4685909891719199383574),(1036,72845197092194933510815880),(1037,68727664812085),(1038,117110136283270),(1039,118761551634580),(1040,88515048603696),(1041,69827377725500),(1042,127557376254148),(1043,571992890495336480),(1044,571992890495352870),(1045,572025878327337013),(1046,32989040255012),(1047,127557644656804),(1048,563000534983155732),(1049,45633759518740),(1050,572010484829143110),(1051,508960090515644448),(1052,201766424133708),(1053,33854018585810625662386222),(1055,887266306565939270),(1056,572010483352526896),(1057,38387195238940657437827113),(1058,35737685065760),(1059,34088551882790),(1060,109960826789897),(1061,3320765255821304053764),(1062,2140029502323630850052),(1063,3320792278522472734724),(1064,1135039063063625924),(1065,139100905971886),(1066,1067421839351357493),(1067,563003284634468369),(1068,108308070047826),(1069,139103791849668),(1070,53332018872388),(1071,103916332499109),(1072,68727664771137),(1073,563012080190865449),(1074,9335065917328413089961),(1075,7121298997547969544253),(1076,3320765255824928448516),(1077,69827377856604),(1078,571992890495377446),(1080,53332018872373),(1081,1080932634408239145),(1082,69822679752751),(1083,508942496047636512),(1084,77380587521253595929837737),(1085,562985691710398496),(1086,122601385541654),(1087,4612194960922965778464),(1088,4169401049959085973512),(1089,463901001746030614),(1090,563017031214440493),(1091,508960090515308561),(1092,114905475416096),(1093,9445602263833815408807),(1094,201764276387884),(1095,563017029805252677),(1096,1747458235386396716),(1097,4132561614353581309996),(1099,32989040254996),(1100,562985691240636436),(1101,4058752127206357917734),(1102,106115557138606),(1103,68725651431484),(1104,563000536661000252),(1105,53332018855968),(1107,108307600261140),(1108,69825297104947),(1109,436895898602676292),(1110,53332018872340),(1111,53332622876704),(1114,47834460635158),(1115,53332153114677),(1116,118761550749717),(1117,127557644353669),(1118,47833453846550),(1119,572010485164728352),(1120,68723168157716),(1121,69827377766453),(1122,4169432588350818648072),(1123,120960709206217),(1124,999903581619470359),(1125,120960574849045),(1126,53332153114644),(1127,68725181440053),(1128,563017031214342189),(1129,4169256928723025002513),(1130,508942496047562769),(1131,508960090381090833),(1132,117110337872005),(1133,138551351550127),(1134,1044942869716443156),(1135,1067415241476603952),(1136,31131979875570177766735876),(1137,69827377668149),(1138,68725315903508),(1139,68725315903541),(1140,495453140528291910),(1141,4058752127208035762198),(1142,1153027619828441233),(1143,1153060604975915181),(1144,68725181661204),(1145,4685909891720273322016),(1146,572024230469492830),(1147,38387490413869084560539692),(1148,3837386689776091471910),(1149,4058752127206894788649),(1150,4685981958109665878057),(1151,554003234286264390),(1152,77380587521266241387438240),(1153,69827377872990),(1154,9445818439364976771232),(1155,77380144799411771631329440),(1156,9445746394417134698656),(1157,77380144799408473029337248),(1158,972894630654935133),(1159,1076422440597127216),(1160,981902929958609095),(1161,1153027620096901265),(1162,9335137974922451017888),(1163,27203967239142594794635270),(1164,9445818464106471563440),(1165,292763115857453076),(1166,1837530776884428881),(1167,1035937876733272169),(1168,140754468872380),(1169,572025879736934494),(1170,3837283095438514528273),(1171,1085473625753428145),(1173,463918595878494230),(1174,1153058409979510968),(1175,4058752127208035786790),(1176,4685981958109867147281),(1177,455617248347862551842549194846),(1178,4685981960860727042096),(1181,131951059410985),(1182,38387564200843729929953321),(1183,9445746381770670342316),(1184,131954818285649),(1185,1139547610023633044),(1186,139101174472878),(1187,68725181661237),(1188,69827377872958),(1189,1121528813467541688),(1190,1080973869852729385),(1191,77380144655275690485457056),(1192,1139516820946329748),(1193,4575283472122610548780),(1194,47832917008403),(1195,69825297096763),(1196,69825498669088),(1197,106115690905654),(1198,869298094457921700),(1199,45633893752854),(1201,140202699604172),(1202,3837386691973973729321),(1203,1139528917520589001),(1204,247725470047715335),(1205,121501739794452),(1207,9445881489759759892640),(1209,508960090381459488),(1210,4648867771589467684908),(1211,4648867771589669011500),(1212,990910129817329812),(1214,68725651243067),(1215,8389361723),(1216,69827176046639),(1217,69825296998447),(1218,1148557009039663292),(1219,9445602263833278513312),(1220,33852284393686771224117264),(1223,3837386676580274069545),(1225,247725470584791078),(1226,68725651152941),(1227,68725651284027),(1228,468430992672219143),(1231,1139516820879220900),(1232,1139543212782264511),(1233,69825297104955),(1234,69825297129531),(1235,1157494381789184064),(1236,139103322153161),(1237,468396903785209861),(1238,999917878962077719),(1239,972895727079120967),(1240,972895723387936791),(1241,69826370846779),(1242,9445872508948650041518),(1244,4132561614353581310013),(1245,15053047628335000698926),(1247,999917878961037335),(1248,68725584339004),(1250,571992890025566240),(1251,103912372674652),(1252,314465183056012789434441646124),(1253,50583642480708),(1254,1153061708313116865),(1255,68725987065888),(1256,68727664812097),(1257,1824027674583752780),(1258,1783495277937418316),(1259,972894630655205523),(1260,3837386668332997222436),(1261,1153060609002741965),(1262,2271899774345981467347977513771069),(1263,4706088535477877643381044008779910),(1264,463906499438460975),(1265,463901001544548359),(1266,468430992672694351),(1267,563017030878896181),(1268,9187564034978299257016),(1269,727939573918184966781059522583),(1270,53332622876737),(1271,828762947890700311),(1272,77379554490087314904653984),(1273,9445746394416597770400),(1274,1035950524204638342),(1275,127556503502957),(1276,9445818460806795862192),(1277,508963389319012425),(1278,572019281996005438),(1279,140204712665279),(1281,2576145822525718206518734099038252),(1282,3732416484562157569832648654241855),(1283,132506721886381),(1284,8855193826645483528232),(1285,855785096552300583),(1286,797199263834407016),(1287,4685981953163004616783),(1288,123709823819977),(1289,77380144848956865694474416),(1290,563000535318634528),(1291,77380144799411771631280288),(1292,4686035998557220560949),(1293,1139534415280119941),(1294,463901001544704022),(1295,69827377725505),(1296,53332622934081),(1297,572010484829167681),(1298,9445881516150320775343),(1301,9445881514501254799550),(1302,35737819324436),(1303,46733606690866),(1304,46733606707253),(1305,1044942877770449028),(1307,1153061708313141438),(1308,1153061708312993982),(1309,1153061708514320574),(1310,572013781216305199),(1311,2140029502325107499012),(1312,1062977069704093860),(1313,77379554490087314904318097),(1314,571992890830938144),(1315,572025878461554743),(1316,4686022496006085025847),(1317,139104396050596),(1318,4686036006804967137335),(1319,1062977068093350069),(1320,77380587629366378151739573),(1321,4686035998007800373303),(1322,7969952814319322701874),(1323,572025879736934462),(1324,77380144848956864553558185),(1325,35738154827793),(1326,1139534415481462938),(1327,1139534415548391605),(1328,571992890830938160),(1329,1153061706366836926),(1330,77380144848956864486310063),(1331,1153060609002791125),(1332,571992890495377430),(1333,4169459613796873543697),(1334,1135039063399170237),(1335,4169459613797343305769),(1336,864792845495894069),(1337,121502545084448),(1338,1787976332609732614),(1339,77380661380308926490812592),(1340,129757943079113),(1341,81917643251765),(1343,72846340934460285912645768),(1344,140204713058524),(1345,1139534415280120004),(1346,1148557009039925461),(1347,100617462030484),(1348,1044954424857100437),(1349,423386197419933718),(1350,2089249138005804045390101610545156),(1352,1837528577726980174),(1353,38386715538020300621275180),(1354,887308094182588581),(1355,8707908141820388114597),(1356,139104932995292),(1357,727940178971584252433408524294),(1358,37783433377475084505653318),(1359,123709689569481),(1360,1080990362527146057),(1361,1153060607593275566),(1362,2535603286540910613948541442342918),(1363,563017029805056045),(1365,1764713253186827332293595865694212),(1366,391858251249369095),(1367,807167736690847856388574085126),(1368,4686036006804967399511),(1369,1139516820879220905),(1370,118211795820692),(1372,4021858626415561875526),(1373,1153061705090981983),(1375,117270416693082401068769324),(1376,106115422920873),(1377,1157564208629153856),(1378,120960574890132),(1379,1153058408905646264),(1380,121509256011858),(1381,139104395993308),(1382,508960089911697440),(1383,140204713058492),(1386,36876001003359885020151812),(1387,68726725025851),(1389,9445872506193092165652),(1390,140200618278976),(1391,33539064520742),(1392,3837386668333064380454),(1393,4058752127208774099017),(1394,54432000286740),(1395,4649011904371877331020),(1397,47832447107091),(1398,563017029335531597),(1399,13503584176538181550119),(1402,508963937866604583),(1403,307043285955930541509908742220),(1404,10256777048639016419346),(1405,999917878961578119),(1406,69826371084375),(1407,30830486416546749686530052),(1408,38386900045993434027507756),(1409,140754468700333),(1410,53332622811168),(1411,30829305680793252013326340),(1413,16711139382),(1414,17531416839961858464342022),(1415,4169459613798484222000),(1417,14905261978522136944672),(1418,68725987065921),(1421,4058752127205888016406),(1422,4058752127205888040982),(1423,71939646596761015184359593),(1424,18135842874295424141901830),(1425,4686022496006420889679),(1426,105565801316527),(1427,1783478785128718412),(1429,68725181481013),(1433,178674532204588),(1434,459421593857802316),(1435,463904850171043881),(1436,3837386668332997222408),(1439,3837386685927331012676),(1440,4169459613798484017169),(1441,1062977067489263784),(1442,1787996129121157170),(1444,423386199232012307),(1445,572008833883758630),(1446,38387232159450402621153321),(1447,562985691710398512),(1448,4685936917166730846270),(1449,38387232159441056772317225),(1450,179771359150084),(1452,31435871762645741338026025),(1453,68726725238869),(1454,1153061708313141311),(1455,1004372540053184550),(1457,279808000370424894123485380652),(1458,69827377856572),(1459,572017632124346423),(1460,162179173105668),(1461,33249297426088229165522985),(1462,4058752127208505663561),(1463,4685981954812607651913),(1464,103908211408944),(1465,8302034750498370273430),(1466,13154230309),(1467,103907406004244),(1468,563003286044237904),(1469,68723436593188),(1470,572024229798355023),(1471,200664764760108),(1472,21103786578130683547801469739321401385),(1473,69826370871355),(1474,3837206520499544596488),(1475,143617668984422448746939432964),(1476,68726725271643),(1477,68726724976693),(1478,14610393325660497461292),(1479,27203708975711765798461486),(1480,508967238012370989),(1481,108307734503444),(1483,436895898468458528),(1484,4612235519711716900941),(1485,1819524072808636460),(1486,4685981958661636407358),(1487,4685972948712528855103),(1488,982955826473883111824445194263),(1489,563017029469773901),(1491,554003234286264358),(1492,4685981958661636603942),(1493,222852783929048802568687697964),(1494,14647106637931078631428),(1495,468430991934283783),(1496,468430992672546863),(1497,19647332235249081842548777),(1498,25994192765705135744663556),(1499,563017030140862524),(1500,4169432579004164341805),(1501,53332018733109),(1502,88253614212431009995194372),(1503,14647097629632178044934),(1504,807168341448865030987638505513),(1507,35738289045525),(1509,30830597097011191943839748),(1510,15089828495700107870212),(1511,463918595878076423),(1513,508942496181854229),(1514,1139532214914490405),(1515,572025878461669447),(1516,572025877991931983),(1517,98964503052340),(1521,1012666387416795292665098059782),(1522,727940178934492589958258294790),(1523,1157564200911634496),(1525,76472859994754359898800288),(1529,572024230267854903),(1530,1639378441399410732),(1532,4021858607171692167176),(1534,140200617967670),(1538,4169450606598088564753),(1543,2089014),(1544,243207025671061508),(1545,2089062),(1548,109959619084342),(1549,72846304040972138493558980),(1550,4169450606598088564777),(1551,29140078370836),(1553,106111328813108),(1554,106115691372716),(1558,468400752277233669),(1563,1148538864211968124),(1565,69825297080375),(1566,2576009637333004807194080471728132),(1568,563000536124137532),(1572,69277554573364)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614025,get4 s2614025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ba2bbc613000d 0x3ac38585d18922 0x85c37682930e06 0x15dc2f9c10f0e2a) (w 0x13b40ac85ad00ba 0x1bfc04682fd0a6e 0x13b60dd893085fb 0x17e22bbc2a513f9)) (q (w 0x91c046464f833e 0x246217ec6ff05fa 0x139a0f1c57503c6 0x1ad232dc549060e) (w 0x91c12d465f858a 0xbbc2a982b484b7 0x3e443c86678bce 0x1a6e0e182d48d0b))) (q (q (w 0xd741b083a70671 0x1aae2ab84fc86bb 0x1b061dd81bb0b15 0x23aa366c8e705f9) (w 0x2b8a3acc5590636 0x116c402478b8b3e 0x2dfc2a147a188da 0x1f3e55784ba8f97)) (q (w 0x285a3eac3e709a9 0xc541ad47e38872 0x1b3438947f38096 0x20f646787008d9b) (w 0x21be3a180070e79 0x202355c3150d55 0x2bc35e487980d6 0x2e614f80b88d7b)))) (q (q (q (w 0x22561ee83e706e1 0x1c2a432c23d10c9 0x23436688a58c26 0x22c645b82fc8d9b) (w 0x28c438046cd8d9a 0xbf604682fd0b66 0x162a459c5b30e01 0x16bc38642d385a6)) (q (w 0x24c62d687149253 0x1c0c38586cd0d09 0x22c42e081410896 0x22c60808c3c8d9b) (w 0x9740fd83f30d79 0x81c1f984910842 0x24de0578bce8d7b 0x1af43e887e90b85))) (q (q (w 0x1afc20f46bd8b82 0x1af418d86fd0d7f 0x1af649486cd07e6 0xb0a366c1bb029d) (w 0x24dc04f8aeb03f6 0x1afa161c12307e6 0x112c49482c30636 0xb0e2e083f30d7a)) (q (w 0x1af621080ab1265 0xb0e49882c31165 0x17a235fc8b70f19 0x3a446b493392d6) (w 0x1c3c47686670dda 0x136c49084530fa2 0x1bfc12282930746 0x23bc15a46678b82))))) (q (q (q (q (w 0x199e161866691db 0x1dc5f588ed05dd 0x136c21d84b30526 0x105c37f82450526) (w 0x114c2f4443b8676 0xff421d866691db 0x1c0a161c7030586 0xb0e161843b8c2a)) (q (w 0x137c27082951529 0x1bfa333c5471242 0x1740f048ef916e 0x179c4d082ec9273) (w 0x199e333870e92c3 0x914124844b0a0a 0x25ae30a84ff0b82 0x138414a82931529))) (q (q (w 0x1c3c2a3892109be 0x13fc0a085050c2a 0xbcc0f886ec92db 0xad425f80e901da) (w 0x1c54248805508ca 0x25b437e86150b5a 0xb0c27f892912d6 0x140c017870e92db)) (q (w 0x25ac2e187d10676 0x17041fe896d0e1a 0x18542d782c309fe 0x23604682c38e06) (w 0xc36186811509c5 0x199a161c2c30e21 0x199e27f86fd0a1e 0xad24b5c94505e1)))) (q (q (q (w 0x2b242f4496d852a 0x54617881510c76 0x544134825d0415 0x7ec15a88b700ee) (w 0x1540a083f30fd6 0x13fc38682070cce 0x1c2a0a8c08d0586 0x199c0a888b70d0a)) (q (w 0x54604682c3040e 0x18ee4a285711025 0x2372333c94d0e39 0x1e6a409c80d05ee) (w 0x18ea46ec7290a1e 0x143c387463b83de 0x143c38b49718dfa 0x24844b8497b8e66))) (q (q (w 0x25ea4c5c2c3011a 0x262c14682930c76 0x544161808d09fe 0x33608780cc8c77) (w 0x1540ef813502a9 0x1fc44bdcac1021e 0x5440a084ff0dfe 0x546386808d0c76)) (q (w 0x2f2a31dc24312f5 0x12ec042809d0072 0xfcc20188350f52 0x1e1c3d4c4650922) (w 0x186430388dd0c36 0x262e3d4872092f7 0x186c4c5850f12f5 0x25ee30c860711ba)))))) (q (q (q (q (q (w 0x262e391850f0f1d 0x544161897b0119 0x186c477870a92f7 0x13fc4bd863b02a2) (w 0x1c3a31dc70d011a 0x54430c863b0a1a 0x229a046c08d0586 0x48c5d441518126)) (q (w 0x23be490870e8c77 0x23bc4bdc6190e1d 0x23416180030a02 0x264604f8896931b) (w 0x151c50988b70e15 0x1c1437e870f03be 0x2634146800309fe 0xb0c00185010a12))) (q (q (w 0x263414986ff011a 0x1ccc43887869337 0x14044cd86190c36 0x263414982c30006) (w 0xa4c6c08d07e6 0x2344c682c30a0e 0xb0e0258358811b 0x24824c6c4530f71)) (q (w 0x151c2708b430316 0x23604687028317 0x5b242dc30710b5 0x61c2ca499b858a) (w 0x344505499d8a9e 0x6142ce49a18292 0x5e60bc8a98936f 0x62e29286110315)))) (q (q (q (w 0x2b6a0bcc25d02f1 0x13824dec54707e6 0x1e7a4dbcb43136e 0x61427049c39446) (w 0x27c4de41859686 0x1aaa39ac1790e6a 0x270c3c446ab8232 0x5e439a86170c06)) (q (w 0xb143f24179811a 0x1f9630889208e6b 0x92a4dec51709c1 0x1bac2f449c38b72) (w 0x28062d9874a8dd7 0x282e56385ad0f19 0x282a50bca310119 0x2341668a011386))) (q (q (w 0x22de45b8a171832 0x1afe30986010d7d 0x12b41b848b7916e 0x270e1528b36895b) (w 0x92a500ca230119 0xb3429585c30b66 0x28043e88705011a 0x1ffc104424b916e)) (q (w 0x282e45882088fff 0x92c3098a010e15 0x2cda125c6ff116e 0x2da409748b7853a) (w 0x285e1328298825f 0x1f0c22988df0bc9 0x14440e9870d0ab2 0x24c42d7808d0e1e))))) (q (q (q (q (w 0x220246fc6fd04ba 0x288c3c34a27809a 0x237c35f8613011a 0x28d65cd82d69453) (w 0x74c53ec511161d 0x246c3508a34951f 0x15842af86a10cde 0x1f0c2308455151e)) (q (w 0x184c385808d03a6 0xf141a344558d7e 0x28a404f845488c3 0x70c337445591be) (w 0x184c51187208d7f 0x23446f86010e52 0xc74608445588aa 0x92c22a86fe8c03))) (q (q (w 0x156c5b1417982f2 0x115607f82088497 0xe3a3e1c04d0299 0x10ac50d40298052) (w 0x196e293865a871f 0x24d23f1c61d0fc5 0x142459c48df8a02 0xcf6121833c9237)) (q (w 0x78a1a0c23d0681 0x149401741e38c16 0x24d60938ae0805f 0x283a3efc0050fbd) (w 0x13642e14a0f872e 0x11fc2f28435081a 0xa1c59544d98c26 0x1a1630d86849437)))) (q (q (q (w 0x28a62a38a4f1241 0x14c451187d114a1 0x5e4498808d0c22 0x293e24889fc946b) (w 0x1c3c0e98b711265 0x28d404682a507e6 0x24ce49885b30e02 0x1c343878a4f0e15)) (q (w 0x16bc51a89330c26 0x16cc0468701054a 0x24ce37e87051262 0x212a51ac04f0c6d) (w 0x101a425c3c5009e 0xd140a74a4f81b2 0x138c29d80fd183a 0x74c28882f709be))) (q (q (w 0xb5c52782dc94a3 0xcec1fe802e949f 0x74c5288a4e951f 0x22cc15285190e1e) (w 0x1c3228cca8f011a 0x2a3c28c870f127a 0x142c3c745199166 0x146437e4a4f8a22)) (q (w 0x1ce228cc9311266 0x13fc17e49339462 0x16b4499808c94a3 0x90438049339616) (w 0x184c2d9886e951f 0x16cc3a1486f8966 0x1464547886f1402 0x28b4046486f9266))))))) (q (q (q (q (q (q (w 0x229645285c29267 0x21be37f893310dd 0x16b40ac805d0be5 0x234259824714a2) (w 0x1f4445245f38e0a 0x294443782470be6 0x1f922f9c519011a 0x1bfc38781fb16ee)) (q (w 0x22cc17e89290a06 0x96c04685190be6 0xff428c85f30676 0x29dc32f85fe84b7) (w 0x114c2f542fd8ae6 0x96e12d87108a33 0xd2a2f9c6d50acd 0x197e28883471096))) (q (q (w 0x1c5236ac88d0ad5 0x174638580ef0ba2 0x2323f2c0ef1489 0x174638885ad0ba2) (w 0x12140d4844f0bfd 0x151c29381ad0b2a 0x248442985750f72 0x2f4c38741ad8c06)) (q (w 0x1fa45638a29090b 0x1fa615286130e0a 0x1fa419d802f0909 0x22cc38a86fd054a) (w 0x2342e8825b07fa 0x74c0a4402f82f2 0xbe2d6802e82f3 0x1c42242c3150585)))) (q (q (q (w 0xfb449c402f805e 0x1fa612e825a8ba3 0x96c04982470d8d 0xbe388802f0fd2) (w 0x100a12dc8530431 0x1e1228cc3f30a32 0x1c32363c7210a12 0x1fa637e87858a12)) (q (w 0x1c92363ca230d8d 0x1e52425c5010a12 0x199a437c7290a12 0x17f2333c94d1412) (w 0x124441a8b4b0d56 0xbdc157880c914b 0xbc00184ff09be 0x15d42c942af8a8e))) (q (q (w 0x6b449083e910a6 0x204a499c5470c06 0xc27f809f04f2 0x11e425084ce9027) (w 0x253615288a49273 0x13fc0c2856d055d 0x180c2a3802f0006 0x26342004185855e)) (q (w 0xabe2a384df05ee 0x6b42b6c5130ec1 0x61442e878d0e42 0xfcc1fe84df05ee) (w 0x151c017800309fe 0x100417b8642830b 0x247c4378a8108a6 0xbc00183f3030a))))) (q (q (q (q (w 0x6b627487a8830b 0x1d0c3b0c2a50dad 0x2034200833b035a 0x16f40c284df05ee) (w 0xc27f808d0a8e 0x1c623a1c3f3005e 0x16f44a681ad0a26 0xbc00184ff011a)) (q (w 0x15b439041ad87e6 0xbc0018743035a 0x61400186c7030a 0x26f20c2c02f011a) (w 0x185c15741ad952e 0xc27f83f3030a 0x204c0464185805e 0xc0c28970855f))) (q (q (w 0x3142284185805e 0xabe157802e8adb 0xb7c0dd88890b39 0x83c07e84b68d8f) (w 0x1464202826905ee 0x10162a3818507e6 0x1012275c4eb083d 0x61406686ff013e)) (q (w 0x1466280870e880b 0x101438747218e1a 0x1014280870c880b 0xabe15786fe880b) (w 0x1a9a3a1c6910171 0x1ea60c282af1726 0xfcc04687610801 0x1ea434f86a705ee)))) (q (q (q (w 0x1c52046c185055e 0x101404681858b6a 0x1d8a046c02f0006 0xdc2157c7650a02) (w 0x2f6a202c47b0906 0x1244324469f8922 0x1ea607686ec8ec3 0xfe4409c6371239)) (q (w 0x13041e08aff106a 0x23cc260485d8922 0x1f3c1fc891c90df 0x16f438047cf8976) (w 0x26360de89c49113 0x271630b86030f19 0x2e6c16c86bf05b9 0x12a403580e68d7f))) (q (q (w 0x282628d882e9403 0x288e2a8830f09c9 0x5b2514c0fd1411 0x73c5cd41a98352) (w 0x44608888ba94a3 0x2a56136827d0ce9 0x294616c8a5105bd 0x12541fc85cb0899)) (q (w 0x9c41418674952f 0x2abe2da874a9553 0x1afc528815f0cdd 0x1afe0fe820a8cdf) (w 0x1c12355c6ab0fd9 0x28b43814a519412 0x17a2516c6ff1112 0x2ade37f889704d2)))))) (q (q (q (q (q (w 0x2ada480c90106e1 0x234383861b08fe 0x205255bca2d1112 0x1c3c1dd856f0a42) (w 0x120c5b784bb06e2 0x1c1c2f4845308f6 0x20563858491011a 0x1bb40f8805d10f1)) (q (w 0xdc407480ed0776 0x11ec24184bf0976 0x205438285e908a6 0x1c2c248808d0e0e) (w 0xf2c47684ba902b 0x244c3768a090e0a 0x8842488815049a 0x3f4516808d0e0e))) (q (q (w 0x1c2c44b82690342 0x61444486ff156e 0x2dbc06c88368797 0x1ebc45248798922) (w 0xec21248a58922 0x294201dc0af045e 0x181c387871510f2 0x3f444b83cb0c32)) (q (w 0x28b455b870b0342 0x222437f808d0e0e 0x13541c383708797 0x12cc03b89390752) (w 0x16bc1e5487988fe 0x29a44f5886c8797 0x29462868584945b 0xd2a55bc30f06e1)))) (q (q (q (w 0x99c228434b8dd2 0xcc18e834a84cf 0xda435286370dba 0x12a4250837106e6) (w 0x5f44a940338912 0x1a2c371814f06fa 0xcec376893b1092 0x2c1a1a5c70f0a1a)) (q (w 0x21b405781d30386 0x2c7a345ca6914c2 0x17a4581828d0a3a 0xeac1d3834b0dfa) (w 0x1c1c23f85d307be 0x1a021efc61b011a 0x14ec17b86510706 0x1bc2f2841301e6))) (q (q (w 0xeec19d83df07e2 0x3a4381861b09a2 0x11fc387850d0066 0x1be04687070e16) (w 0x1bc079c3850825 0x1a2c381861b09a2 0x3a427485bd0e02 0x2a5c01980d301aa)) (q (w 0x26c04a80d70192 0x1c3c28686ff074a 0x1c54385847f0e22 0xf2c049808d0e0e) (w 0x12541fc842080df 0x19c43328a2c81a7 0x9ac13b81d30386 0x1c0415282d905ba))))) (q (q (q (q (w 0x1bfc38a84e90b7a 0x1aca037c06f0e1e 0x251409d81b90aae 0xd2c37285e905ca) (w 0x174c01984d10776 0x1434046870708fe 0x186c07c870f074a 0x108209dc8650dfa)) (q (w 0x12541fc841f0c02 0x88404d80950276 0x11fc2f4413b8126 0x186c04687070373) (w 0xf4014807a8387 0x39c20980c3017e 0xfc41b8806908a2 0xa5419d841707be))) (q (q (w 0x70c17282e1128a 0x1c3c286803309a2 0x1c1c23f861b01f2 0x79417940bf811a) (w 0xad41ef80bf07e2 0x70c14a828d01e6 0x1c1c23f803309a2 0x1c3c286833b011a)) (q (w 0x2b52019c61b01f2 0xcc1fc85cb028a 0x7ec38783a509d2 0x4ec04a809b0e02) (w 0xf2c049806f0e06 0x1c2c38887150dfe 0xcc20a87048067 0x1c2c23f83cb0126)))) (q (q (q (w 0x4b2019c08d0e0e 0x2f1c10488750286 0x7ec315866304f2 0x2b2a037c86d054a) (w 0x23438380bf88fe 0x2e32019c70b0066 0xf142c585890a82 0x2dba079c6a5101e)) (q (w 0x4ee248883701ae 0x1f3a0a1c3fb1691 0x18dc42e869701ae 0xec0a1809b0c56) (w 0x13a42de870103f6 0xcc387813b0922 0x4ee1e586ff0e2a 0xf0c1de8a970d49))) (q (q (w 0x114c25f84bb0192 0x18bc38186190f72 0x50c274809b00de 0x1be0fd84910076) (w 0x166c27e83530d6d 0x82409a857101fa 0x9a414a828d128a 0x186428f81f3102a)) (q (w 0x70e47684be828b 0x82413482ef01d2 0x18640a2824d1452 0x229414e82a50e06) (w 0x7ec03787050a3e 0x124409d85bd0e02 0x1c1c1e580330966 0x16bc37f8715011a)))))))) (q (q (q (q (q (q (q (w 0xaac08d88468067 0x4ee2da803280df 0xdc2033c06700f9 0x2bc4b4407d8756) (w 0x17ec20c85f0828b 0xaa42e689b3045a 0x7ec0a288b10c6a 0xb9633b89ba84d7)) (q (w 0x2aa404a809b0c69 0xe1623d840c8697 0x4121d5cabb11f1 0x11ec3e94017802e) (w 0x15d42b9894506e2 0xf2c16385fe8797 0x99a1e5c9db0582 0xb1c51d837108f6))) (q (q (w 0x2cfc3a6426793b6 0x166417b83bb07b2 0x225c0498411030e 0x179c4ce826909fe) (w 0x5b41b8854f0ae6 0x99c55182c508f6 0xf2c3aa82c706ce 0xdc21efc9db040e)) (q (w 0xb24133445188f6 0x81c1ef83cb0e76 0x6b21efc5b504cf 0x107a0d6c5470a2e) (w 0x15ec399451f8b4a 0xa4c490454f8796 0x90c4b045718e72 0x15c22bdc29303e6)))) (q (q (q (w 0xb1451d45718a9e 0x2a8a2f8c9b506e2 0x102426f46018596 0x1f9a328c5471532) (w 0x7bc043468b886e 0xd9a043c28d128a 0x10143dc41ef8962 0x7cc53289448d67)) (q (w 0x1b7615f8a2a8d6f 0x197a371c47f0f71 0x2bac049855b0dd2 0x48c0a2889711f6) (w 0x28e2374c31b03f6 0x2aec47548158aae 0x17bc2e987d890bb 0x304a3ecc47f059a))) (q (q (w 0x1bf460787050dd2 0x312423f87f704d2 0xb342f785d30fb2 0x135c50886670882) (w 0x1b72374c47f150a 0x11fc3fb89450af2 0x39404880c68dbb 0x2ac3f7409181ce)) (q (w 0x17fc2ab81b711d6 0xafc386850d0636 0x30dc38785b50e0a 0x2a8415740c78ba6) (w 0x127c50880c681cb 0x31e23f8a8509ae 0xabe475829d0bc5 0xf5e21983d70995))))) (q (q (q (q (w 0x132a053c08f014d 0x2a0a1f0c43307c2 0x14143b1449f956e 0x1c8a2f1ca4f0eca) (w 0x178c392871d0a06 0x1f660f389448bc7 0x266a432c2a90ce9 0x1eba0f7ca3b03de)) (q (w 0x23e43d987a30452 0x15c62be857090db 0x130a452ca951625 0x25a61e1896188d2) (w 0x229415181bd05b9 0x276c163837e914b 0x153e2be854e9337 0x11ec16383670be1))) (q (q (w 0x17c64ed899b06cf 0x67c1ce85f3064d 0x22a4115883509e6 0xa9405787af0bfa) (w 0x822193c491102e 0x1cec13481fb17aa 0x99c20483cb0b72 0x1c542a385e7035a)) (q (w 0x153c39c41ad8f72 0x1d6a0d6c1ad0e5a 0x6b410385f10ae2 0x50c1548a0a835b) (w 0x22c2133c1fb028a 0x99c10481451346 0xdc2133c1fb0286 0x2484241847b010e)))) (q (q (q (w 0x64401040878a8e 0x21c381419180fe 0x1ee422984bb0776 0x1c52043c1ad0922) (w 0xeec2cc83710ae6 0x9a416f84c30376 0x120c23d854701de 0x151c2f387b908a6)) (q (w 0x6b42488a20835b 0x1c2c04387b908a6 0x6b6244849a810f 0x153e15f85791471) (w 0x1bbc0f2806d0041 0x12ec07480ed0776 0x25142a7871f097e 0x1c6c202828d052a))) (q (q (w 0x153e2418453082e 0x251415b85790bfd 0xb1c24d42b7852a 0x3a44b7449b8af2) (w 0x15e612682ec8ae3 0x166638788870dd9 0x4ec38685590e1d 0x17ce57e86a08be3)) (q (w 0x201438fc1a30b0d 0x232c44b473992a6 0x1c7418485b90e32 0x7745904719906e) (w 0x2ebc2ab8209012a 0x1b0c2ff81fb112e 0x179429d87190912 0x1c5c391884b0a9e)))))) (q (q (q (q (q (w 0x1ca414989ff0b6a 0x77613487250e36 0x18da2a7c0870e1d 0x7ec44b81450136) (w 0x247438086c38286 0x116426082690b72 0x1b0c48e4717897e 0xa6412988048d87)) (q (w 0x1cb42e98c228e33 0x221e07a8190902f 0x174c3f08717102d 0x273438c47178e2a) (w 0x11a42ab81990396 0x143c26185850b16 0x26c04a88128e33 0x1f860fd8897028a))) (q (q (w 0x6dc409c1e5110d 0x2abc378828d0bfe 0xf3c3f0873b12b6 0x123c13487190776) (w 0x1bc624485b90916 0x1c6647d841d1635 0x27fc09185ff0aae 0x1bc4396869f0e56)) (q (w 0x1c6234fc4890a1e 0x6b43aa85570246 0xa3c5fe816d0b6a 0x14ec2a8869f0526) (w 0x1c542878b030bca 0x21c0ee854f0e2e 0x130c13487e0835b 0xdc234fc4bf0916)))) (q (q (q (w 0x1c5e5fe86f1856e 0x1cb41b8849b10a5 0x1c5c34f86f10e33 0x204a34fc4bf0912) (w 0xdc437d828d00d6 0xeec1e7869f0eb6 0x114c23d84830986 0x21c0ee854f035a)) (q (w 0x2cdc5d88674835b 0x11343e7859f0b9e 0x12ec1e486c307f2 0x3fc44b80c901ae) (w 0x18ac34b86370c6a 0x51410481010286 0x17fa064c50f03f6 0x155c0cc856b116e))) (q (q (w 0x12e436c85850b16 0x32431a8489091e 0x4040a28897012a 0x9a428781fb0412) (w 0x312460785e50a76 0xada064c7150ba6 0x7da0eec4050962 0x2cdc56e42b7830e)) (q (w 0xadc0c88a63053a 0x1bcc163806b0e2e 0x774592837101da 0x11ec0748087040e) (w 0x258c37841918906 0x120c23d81910e32 0x153c0d680c90e2a 0x283417840c98dfa))))) (q (q (q (q (w 0x1bbc2ff80f50aae 0x130c25f83cf0912 0x6ec40a85868323 0x1c8c42581910ae2) (w 0x14ec22984050b6a 0x1ca44ff85e70fa6 0x15e20c8c7250e36 0x17fc2ab85870376)) (q (w 0x81c2e081ad8582 0x1c0c28784bf0912 0x28720eec5b90e1e 0xc8c0fd878f0156) (w 0x16e43a385b50962 0x6b215bc0e906e2 0x154429d89630b72 0x6b62f4847b0bce))) (q (q (w 0x1ac01082c514c5 0x126c37981f702da 0x143c0d6837101da 0x81c0ee80e9056e) (w 0x14ec04381910b82 0x114c2f385510aa6 0x312406485e908f6 0xab2064c7150ba6)) (q (w 0x6464fe88f504be 0x27f45d480df11e9 0x40460840df86d2 0x167c4cc820b0412) (w 0x1c342fb87ed0b46 0x12442f785f10066 0x1c3c287829304d2 0x1bfc134849104ce)))) (q (q (q (w 0x21c06482930dfa 0x23d42d086bc835b 0x6b60d6870283bb 0x7de47a85a10f45) (w 0x3240e1c4910385 0x7542c5425f835a 0x23b45b74267879e 0x24743448190855b)) (q (w 0x27f457e819b0246 0x12ec38685f11752 0x17bc01985e908a6 0x6b42f442b78922) (w 0x8402586cc858b 0xcb407e811306b6 0xc240358a090a36 0x18ec386870506e2))) (q (q (w 0xeec12c80e90922 0x120c3d484bb1226 0xadc162845308f6 0x1c3c37e850f055a) (w 0x6b40648491010e 0x1a82064c70304be 0x1304582895911e6 0xb7c16c81c71736)) (q (w 0x21dc37e41ad8922 0x3bc2a782690192 0x2aec25f425f8192 0x17a429d84530b0e) (w 0xb7414e87150bce 0x32437e80ef03a6 0x262a156c54f04be 0x237442582b78b6a))))))) (q (q (q (q (q (q (w 0x70a043c087055a 0x32412f808701de 0x156458e40878e16 0xb640e780b88193) (w 0xf1c4b041c385be 0xab60a18bcc84bf 0x18dc15687bf0075 0x11a425d403b8286)) (q (w 0x181c38142c5878e 0x25644e442c78e2a 0x6b4437827d131a 0x21ba0d6c0ef0922) (w 0x71c16f43238922 0x66c0c8444d84fa 0x1fb20c8cba913fa 0x186438144838452))) (q (q (w 0x159a24dc4b3010e 0x642258c5f70346 0xf0434186870c76 0x64625f84590982) (w 0x107c21080390d31 0xd1c02783028a9f 0x1c022a8c3c91102 0x3f42de81490452)) (q (w 0x1094382870d1412 0x1ebc2fb85831782 0x1a042a786970b42 0xf241e082c70322) (w 0x12fc260870f08b2 0x64424882c68323 0x1bf425980870936 0x124412f89a68323)))) (q (q (q (w 0x21c2e98191160a 0x29e43a641918966 0x25c4163c6190a8e 0x1bf40c884ff0a26) (w 0x2a4a0c8c4b3010e 0x7c0a78be50396 0x1ebc31b804f118a 0x19a41b481f707f6)) (q (w 0x8a45c0449b8d42 0x231400f8be3029e 0x10841b4803b009e 0x2dd224dc3a50936) (w 0x24942c5814f05ee 0x21a0eac1d500a2 0x22222b5c4b312f6 0x1a342a8831d0936))) (q (q (w 0xb1422c870d0ce6 0x12445b783a503ee 0x181c2b586fd0e2a 0x1c0c2598087011a) (w 0x1e9457e80de863b 0x23d42d085590c76 0x1b0403340df8922 0x85400682eb00b2)) (q (w 0x178420940678146 0x18c15a853b00ce 0x44c26f885b0526 0x282428d813b022a) (w 0x124416280df0e1a 0x1bf438287150612 0x181c07487a90e1e 0x64425980870c32))))) (q (q (q (q (w 0x25c2033c703063a 0x37e25980870c32 0x143c28982c70ead 0x19c27f80df0e36) (w 0x1092033c4b3010e 0x1e8c18d85a5097a 0x122c22c84be81bf 0x19dc4a9871e8323)) (q (w 0xf0416e827d04da 0x13040e98877123a 0x6b438a42c7960a 0x2c1438786030dfa) (w 0x6b603384b3010e 0x1c3c24886030e29 0x6b62598087035a 0x6442e982c70df9))) (q (q (w 0x9f41368738858f 0x1bf40e9887705ba 0x6b412f82c7091e 0x3bc03385d30322) (w 0x29e438241ad80ce 0x6b437e851309fe 0xadc31242c78a8e 0x21c2e082c71096)) (q (w 0x6b403382cd0966 0x7b43d78a0280cf 0x6b607482f2810f 0x36606c80d7112d) (w 0x130425f84591239 0x254c43a82d4856f 0x68444b81031552 0xadc350803b0136)))) (q (q (q (w 0xee582886f12b2 0xfe43328b7d0d49 0x37e3d180df0b42 0x211416c81970399) (w 0x2a5215bc95904f2 0x70e35081c3062e 0x225a163c61914b1 0x21a16ac2790136)) (q (w 0x5bc501408782de 0xc5e14e82b50f5e 0xb1c1dd8a730f71 0xc762a385290c32) (w 0x1b1a22cc0ad1759 0x180c490845304d2 0x273224dc5471502 0x18042ff44bd8c0e))) (q (q (w 0xd1c00a83028aa3 0x2bbc117456b869a 0x2bdc2b5841d0636 0x2c9c340868f0da6) (w 0xf24245848f0922 0x15e6294849a8ae3 0x160e2b5868f164d 0x18f431583fb0c99)) (q (w 0xd1c1a6801500a6 0xbf2029c31b175e 0x15e403342fd8a6a 0x173e12f81c28af3) (w 0x1c3a2f0c01b0209 0x17bc2e989a707be 0x7ec4b4857087bf 0xf7c04685d3106e)))))) (q (q (q (q (q (w 0x105c2e0833b087e 0x14c38645718966 0xf7c1e4857101da 0x170420b833b087e) (w 0x4ec03381410966 0xf2c38143df840e 0x17bc2e989a70e1e 0x1740f089448797)) (q (w 0x1c0c37687d301ea 0x12fc1dd83cf08a6 0x14ec3e445718982 0x17c6261858508a6) (w 0x3d40f8805d0101 0x17c41dd83cf0dda 0x122425e8557036e 0x174c38287030ae2))) (q (q (w 0x81c09d85ef00ce 0x2061e5857d07be 0xdc4014847b0825 0x24c1f283db00f6) (w 0x251444b81e100d2 0x1741788269052a 0x1ea430382c103e2 0x20407487030e0a)) (q (w 0x174c624806707be 0x2ebc42640298bde 0x254151829f02e2 0x225c16c82090e1a) (w 0x3bc42282d504f2 0xa4103813b03f6 0x206301899a80f7 0xf040f0c1910b9d)))) (q (q (q (w 0x12fc22980810e1e 0x1ec37f80290982 0x276c1b3837e8103 0x78438742d58c06) (w 0x204244848f05aa 0x3bc03d80290dfe 0xc7438740298052 0x124403385d30076)) (q (w 0x15ea01dc0290e2a 0xc5c175407b8c32 0x1c3c2cc80f503e2 0xa4c3f8895900f6) (w 0x504582803b0dfe 0x1c54248870300ce 0x25140fa403b8052 0x3a429a87a90ba2))) (q (q (w 0x156424189fc8103 0x1c14040870f1752 0x81c019870d10da 0xa438a849100ce) (w 0xa7404382b483c3 0x1ea416281f105d6 0xa4c3f8807b0e1e 0x19c0a081e10dfe)) (q (w 0x1244381803b01d2 0x253201dc0290e2a 0x107c279870d0a3a 0xa945a587af0bfa) (w 0xa403387150922 0x77438740298076 0xcc386831d0077 0x1c543818761040e))))) (q (q (q (q (w 0x19c0a087eb0b72 0x1bfa043c0290e02 0x1c0403387031566 0x245401d41dd8052) (w 0x21c01980e90e1a 0x16e438a81dd040e 0x5043f587030ec2 0xce014870100ce)) (q (w 0x130201dc029181d 0x26944378b05056e 0x19bc2ac85f2810f 0x1c5443780df010e) (w 0x4ec3868b050076 0xa40338141040e 0x14bc0ac40878066 0x37e58280de82b3))) (q (q (w 0x202409b880704b5 0x7760868239046a 0x8e40ee80190169 0x9f416d40b5821a) (w 0x130458281cd11ee 0x1ebc2fe87a50aca 0x37c05a829d03da 0x19c0198141134a)) (q (w 0xec38a80290e02 0x1c0431f80870dfe 0x1740ac40b58052 0x7dc38280f10dda) (w 0x1c5405a863f0472 0x19c04386ff0076 0xa601980290e02 0xa4248803b0e29)))) (q (q (q (w 0x62014c03301de 0xf8c228401981a2 0x151c16386b701ba 0x174c30c870511de) (w 0xa428384ff0a02 0xa428c870300ce 0xee09d870c8067 0x1c3c2bc80338066)) (q (w 0x21e01d80290a02 0x141c38083270e29 0x21c01980290a02 0x1ec3a640338076) (w 0x19c08784b70612 0x1d52043c0290a0e 0x334033407b80f6 0x1c8401440b58066))) (q (q (w 0x1c3c286870481a3 0x34406fca0901bb 0x2d40148067021e 0x141c38240338066) (w 0x1c0a078c029016b 0x19c01d80f10102 0x204043807a8103 0x4ea03dc03300ce)) (q (w 0x1ec0338081819a 0x1ec077803280f7 0x4ec08780de8067 0xa403380330e42) (w 0x1d54283874c8067 0x299c1c3807c80f7 0x7cc30c82c70b2a 0x170421f807b0a8e))))))))) (q (q (q (q (q (q (q (q (w 0x105c2a38a7909fe 0xa427f80670966 0x1daa03dc0670102 0x1cba03ec7950a0e) (w 0x126a043c7310a0e 0x155c3ff40cd81de 0x2e6c344859702e2 0x1a841dd81bb1306)) (q (w 0x2c1416f82d906d2 0x9e40c883230982 0x1c3206fc49101de 0x37c03e40b5816a) (w 0xa427f8087019a 0x13fc53c854700f6 0x55203dc5470052 0xa3c42986b50262))) (q (q (w 0x1ec11c810f0562 0xcc01484ff00ce 0x16f406880670102 0xce38580298066) (w 0xca033c6351529 0x14ec528407b817e 0x20626883bb0bca 0x202066c6dd0dd1)) (q (w 0x7dc2ac848900ee 0x11fc014870f0e2a 0xec3818705019a 0x1c0a040c03300f6) (w 0x20601980810c36 0xcc040847f14bd 0x33607b84d08103 0x2d72040c0810e05)))) (q (q (q (w 0x9a42c382d70aae 0x1c5454287f70a76 0x2082068c1d308fe 0xeec4a984d102fe) (w 0x29bc57e848906f2 0x15641d281f711be 0x1bf438781d301a2 0x199c382847f0ba6)) (q (w 0x37e040803300f6 0x237c2c483790d01 0x2c3409581cf0cc6 0x1edc15082a7054a) (w 0x13ec57e859f006e 0xe942ac8ae311d6 0x3c618d87250e52 0x11d4042808901c1))) (q (q (w 0x1ac40bf81810162 0xda434189530c96 0x2bf45378379024a 0x156446f88eb09f6) (w 0x2d3438781d3074a 0x174c18d80f10e2a 0x18143338029011a 0xb7c039814e8113)) (q (w 0x1abc0bf817d07a2 0xde4507868112a6 0x74c57e88df14de 0x1c743b2876b0ab2) (w 0x174c06f86050112 0xcc03d86670052 0xd5a039c70d0102 0xca03dc3610082))))) (q (q (q (q (w 0x24aa039c0731352 0x11644f1408192be 0xa7c05c86710c6a 0x167c20e84f48113) (w 0x1acc35b89848163 0x14a437187530f1a 0x1aca05cc9c50a8e 0x37e4e2878d1476)) (q (w 0x179c2b9899d142d 0x1b8c3c686b301be 0x151c4e280b9059a 0x31a05cc2070a52) (w 0xcc38a87030dba 0x31e0148be70172 0x155c59081cf0b0d 0x1c3c2558551012a))) (q (q (w 0x1fdc29d8269112e 0x7ec23f8a850c0a 0xcc38a8c0f175e 0x1cc05c8141018e) (w 0xa405c87210052 0x8a427d40b980e6 0x2b0c37140c791d6 0x31c18d870481bf)) (q (w 0x186c2ac88790866 0x37c05c87030e1e 0x1c0a070c0290066 0x50407087eb0d0a) (w 0x1c12070c0730066 0x167c43c8ae30866 0x1c3c2ac861b0bf2 0xcc06f80e10e06)))) (q (q (q (w 0x27f206fc0b90052 0xa9453487b70162 0x150446f40b18ab2 0x2c3433181cf0d02) (w 0x23ac27d80370256 0x156457e831b074a 0x167c3db82a70542 0x2c44d4870515c6)) (q (w 0xcc05f870f0ab2 0x2e4039814101be 0x1c8405f870a8163 0x156415286408173) (w 0xeec066894081bf 0x12ac2ff85570b0a 0x1534387833b0596 0x1c5454286050a76))) (q (q (w 0x37c070c6ff08fe 0x6400640df8e1e 0xac411c80a3052e 0x37c3808a87021a) (w 0x297c3818a110e0a 0xcc23f80bf0dfe 0x1cc01480b90162 0x27ac11640198e1a)) (q (w 0x181406840299052 0x1ce37e870f0e2a 0x2c60ab821102b5 0x62014c2a50051) (w 0x137410e40b98276 0x13c03340d18bd6 0x29840a4814f0236 0x297c38140678a26)))))) (q (q (q (q (q (w 0x37e01980b908fe 0x38438781d314c1 0x81c33386fd01c3 0x2b2c01980df0172) (w 0x864019847f04d2 0x2e42e08221049e 0x62078c0df059a 0x382078c0f11112)) (q (w 0x9a437e85131596 0x37c05c820708fe 0x3f410b40e18066 0x1c3c01881d300ce) (w 0xa944aa86fd001a 0x384401866700e6 0x11fc2e08221049e 0x2e407880a50146))) (q (q (w 0x222401980df059a 0x472033c7050032 0x1a405880210096 0x3ac16b86ed0376) (w 0x1c5415282d901d2 0x1a9c17b826901ba 0x147402a828f026a 0x34402ac8530e02)) (q (w 0x37c511847f150e 0x1a9c01980bf0b6a 0x6403380b9021e 0x1562de805480e7) (w 0x6ec376805702ad 0x29616c82d701d6 0x8c420e84611601 0x198c014812d1152)))) (q (q (q (w 0x29413e826d0cda 0x1c3c38a82a50d36 0xc4087814101ba 0x1a9c17b851d09d2) (w 0x15415887010272 0x16d403980a3001a 0x14ec5118111017e 0x2e428e810f09c2)) (q (w 0x37c00c803300ce 0xccc1ab40298e0a 0xe14051800d153e 0xcc23f8433082a) (w 0xc2428d80b9022a 0x6600c80291412 0x100a014cab70819 0x4c0a440339066))) (q (q (w 0x19e08d8b8680ab 0x1ce317845f0d49 0x2964f283970a3d 0x253c4828927127d) (w 0xd44186800c8163 0xfc2068c3310173 0x37e1b6836f14ce 0xa62070c4791422)) (q (w 0x10a42f48b0301a2 0x297407180c3018a 0x11e426584cf01f2 0x3c6070877281a3) (w 0x344086cacb07e1 0xdbc078808d0efe 0x133c07b84cb06da 0xdbc08640d188f2))))) (q (q (q (q (w 0x1d02078c47906da 0x1d443be86f70dbe 0xfa42d885b31002 0x37c3e640f181e2) (w 0x174c1b6836f07e2 0x1ddc15288d281bf 0x1cfc3a786f50ee2 0xfa42d685b301c2)) (q (w 0x9a4078802f01be 0x3a406885e90bca 0x133c07b80f90996 0x75c375402f88f2) (w 0x1bd408683e90ee2 0xdbc04680190e9e 0x1df2068c47906da 0x2e421440df91aa))) (q (q (w 0x37c37b40b98662 0x3441f480b90ea2 0x132c07b80e9005e 0xa6407180c304d2) (w 0x64c26780f9018a 0x43423c85e90bca 0x133c07b836d06de 0x37a05cc4790996)) (q (w 0x29743a886f71596 0x3442f482690172 0x3dc07480f9005e 0xbe23c84cb099e) (w 0x1c2405cc0190e0d 0x30c21587068187 0x7944b540c3805e 0x1284061406980d2)))) (q (q (q (w 0x3162df87088187 0x34604685b30ee5 0xbcc37c84ed0f2d 0x1e7c61286e5122a) (w 0x136421987670f22 0x1d62068c61b01a2 0xfc403480df9192 0x1e5c0fb848909a2)) (q (w 0x10cc3b387b90a16 0xb843b987910f3e 0xdb41b780d1047e 0xa5414680f90b72) (w 0xe8c09d808d0bd2 0x24e4062861b08f2 0x1c9a034c61b01f2 0x1a430d85b30682))) (q (q (w 0x31404680c301f2 0x309417740698c36 0x267c11b82930226 0x13441d680de8187) (w 0x1e5c3cf81f70912 0x10d43b385e30f22 0x30942dc83a90866 0x17a42f2829509ae)) (q (w 0x1c1c00c847f0f72 0xd0403480c30276 0x1a606280f90c36 0x1c22061cba70bf1) (w 0x1a603480d1811a 0x27c206fc2830209 0x1a2070c42f0946 0x128c52140698b7e))))))) (q (q (q (q (q (q (w 0x3c624e802e81c7 0x436140828912ed 0x446249855f0bf9 0x2c8208ec503167d) (w 0x9bc580412b8a7e 0x5ac0fc412d84fe 0x11f4206415982d2 0x11520adc371156e)) (q (w 0x45445d4169850a 0x6061e681d482d7 0x73633b86d10a89 0x1e8a0eac49103ed) (w 0x139a0eec3f9092a 0x82c07e85a310aa 0x1db20f0c27b041e 0x202a0fac08d0032))) (q (q (w 0x149451942118a66 0xc6c1d584fa8433 0x96e2a389bc849f 0x9f61fc8443083d) (w 0x1262060c37b0181 0xa943dd428f8fb6 0xade2b1828e8533 0x7ec04c80a11769)) (q (w 0x76e33e81da858b 0x13ea04cc099177d 0x100a094c129063e 0x27bc47542c787ee) (w 0x762165c55914ae 0xaa44d942d58cf2 0x1884124800685b7 0xb8607c8908800f)))) (q (q (q (w 0x18ea18bc477099d 0x24c486431d8a0a 0xc9e29588508647 0xcc61fc8b89083d) (w 0xd061e4848b0975 0x1e5a1a8c5a10845 0xafc14d43678a22 0x214214dc26502ce)) (q (w 0xa242ec42bf904a 0x176a1bfc67709e2 0x14140bc43878b3e 0x9ec41641798246) (w 0xeb60e98b4e8757 0xdc21e5c47d10a1 0xf6e23e83d188ee 0x2a421efc47d0fa9))) (q (q (w 0xb7a1f2ca9b0cd6 0xd6a1f8c17f02ee 0x177a02cc33300b2 0x215a199c2890a7e) (w 0xa0452d435b81da 0xe1e2298386882b 0x78221fc61d1259 0xc40684ff05ee)) (q (w 0x11561498a6c88a3 0x130a230c2811489 0x176a23ac4630f5a 0x23c55a44838196) (w 0xc141848326811f 0x6d60da816c860b 0x133c26a849d1129 0x166c0c981b4864f))))) (q (q (q (q (w 0xb2a0c9c2650b3a 0xf4208cc4fb0232 0x10ac193890b07be 0xb2e31180f9036b) (w 0x162a193c4310fcd 0x240a0e5c5110396 0xf8c4fc43d18aae 0x2514490449b8a4e)) (q (w 0x152433f41e783ce 0x12f61b88ab7096f 0x14ec2e2846b0bad 0x102620485ea89af) (w 0x1376397850d0e65 0x15aa276c9f70bbd 0xa945ce44f38d1e 0x14664cc89e289eb))) (q (q (w 0x21a20f3c61903cd 0x147e2008403003a 0x17ea2a0c2f91155 0xe741a344b18962) (w 0xe7624983bd0bee 0xd1c1a780350651 0x124c1de84ba8653 0x153634783028a8b)) (q (w 0x4aa2a8c5590185 0x176c2ef859f0a32 0x7ec2808897012a 0xe54052412b850e) (w 0x9940c381a8814b 0xfe41fd865e830f 0x144c0c0870e8353 0x22320c0c7110dfa)))) (q (q (q (w 0x1e9c25889570346 0xe562e2849515fa 0x3408a88bb0019 0x15c614087028a33) (w 0x60638281810dd9 0xa5e08982970439 0x309444e811312b9 0x147628e86fc8227)) (q (w 0x1d9a2b9c0d10e0d 0xd9e333872706ce 0x16041d084431075 0xb5c2fd85f90332) (w 0x208c2e289e70702 0x74420a457984f6 0x65c1bc8804882b 0x265c16f82d90bbe))) (q (q (w 0x3ec0714197942a 0x7e40d5809081c7 0x168c414409182b2 0xbfc1c0883882b3) (w 0x110c2e288230bb2 0x1e9c1d085c50bb6 0x16a411341ab9292 0x8b43eb822e83f3)) (q (w 0x21ac17d80a885ff 0x23dc33a80c10c6a 0x5dc2ec40a98aca 0x19213fc27f05ae) (w 0x2a420c820109de 0x1e9c4aa8081092a 0x2a2032cbaf0636 0x17d40a187a307f2)))))) (q (q (q (q (q (w 0xc6c5d780650552 0x21ac1bc8ab880cb 0x68c48140818182 0x4f217dc7a70153) (w 0xee42de80430362 0x3dc500404389fa 0x6c623e83e0827b 0x8420dcc6130371)) (q (w 0xae408942118492 0xae630c89208227 0x24ca0c3c1870325 0x142447d41938a4e) (w 0x2c631180b087c3 0x322182c4370609 0x144407940c98a0a 0x1da4283879281e7))) (q (q (w 0x188c48c870489df 0x6cc38687210a0e 0x77c148889d026a 0x141c3a241359582) (w 0x4d40aa41b38e7a 0x43c560821703be 0x4d6121800309fe 0x23940efc08d0e25)) (q (w 0xa09ac13504ba 0x4d609a829192e2 0x11c420086e70bbd 0x1c0a27ec281013a) (w 0x81c0ef825d08a2 0xbdc1684135826a 0xfcc39086ff0d4e 0x4d414881df0006)))) (q (q (q (w 0x8741348b64826b 0x614389880d0126 0x1a9c4de82f70a76 0x97609a808d021e) (w 0x1c4c3808a190dfd 0x1aa42de83f3011a 0x15f40a085150d92 0xc19d825d09d2)) (q (w 0x147a12ec185026a 0x14ec33f429188e2 0xfcc24a829085a3 0x10e196804288a3) (w 0xa4225bc307096d 0x17145d18bd90882 0x10a288c3f30676 0x153c24483710ade))) (q (q (w 0xfa419d800309fe 0x17145d184e9026a 0xe52021c3f317b2 0x10c4e08b5b02fe) (w 0x12dc0ef8bd90a22 0x13a409a857d07e6 0x27744e5404384ba 0xd9422d89c116b6)) (q (w 0x10c0c2425d87e6 0x2e8c5ec851e8087 0x1c4c1b2c5c508e2 0x110419d83f3011a) (w 0x2b0437f43958e2a 0x16742a5894702da 0x142437e81e303e6 0x182c1f484ff0e1a))))) (q (q (q (q (w 0x25c49b84fc83c7 0x1c3419d83f311e2 0x10c1ca81e30e06 0x1c4c00183f3026a) (w 0xe520f1c701011a 0x2afa0f1c1e30b72 0x159433988f7025a 0x139a167c6a1059e)) (q (w 0x5460878a8702a2 0x544134853b16c9 0x13ac48141518562 0x1bfc1d58702872b) (w 0x43c07e81f30e02 0x182c38a44418cb6 0x29dc1b844b7826a 0xc27f849b0e2a))) (q (q (w 0x126e25b81e3026a 0x1c541b884a705f9 0x78c09a849b0882 0x78e37e84b703be) (w 0x7cc22883d10e6d 0xb3a17ec33b0c46 0x1c0c52382a504fe 0x1c0438686fd05fa)) (q (w 0x171412e8ba317b2 0x15f419d83f303c6 0x1e140ef8043026a 0x10e32480430006) (w 0x10c0f1c25d06c9 0xfcc19d81350afa 0x8cc09f404383be 0x24013815702ba)))) (q (q (q (w 0x42c2ce83e70626 0x247c0f5854b04c2 0x182c27f81670b6a 0x182c39a85fe826b) (w 0x10c1fe81350956 0x27c0d041358006 0x59e07e810f010e 0x16d42dc81b3123e)) (q (w 0x277a119c0030086 0xc4c013858d0012 0x13fc11984e309c2 0xff42da891f0b72) (w 0x4d42ba80430006 0x170421e84ca8013 0x2430583e7082e 0x9e02183fd0956))) (q (q (w 0x9c1c5816709cd 0x247c0d980090a92 0xc27f85b90b6a 0x14343cc40098086) (w 0x216435340278ed2 0x17041b38a1b09ba 0x9e013847101ca 0x10c004808d07e6)) (q (w 0x2cd42d540098006 0xc0468026826b 0x5fc448402787e6 0x25c43585db0c52) (w 0x59e2e28471013a 0x22d409a808b122d 0x2034201833f08b6 0x8ce0018ba307e6)))))))) (q (q (q (q (q (q (q (w 0x9861f982271111 0x9840f1c1e30ed5 0x24013857d07e6 0x171411942618086) (w 0x1c52119c3f317b2 0x59c11942cf8012 0x2e8c274857d02cf 0x10c01382610b8a)) (q (w 0x15f41f981e3059e 0x1c4c0218009004e 0x89c0b341e3811a 0x13bc1f985c51746) (w 0x141c0f1807d011a 0x24013857d0006 0x286c04341678086 0x247c0b381b302a2))) (q (q (w 0x23427783f309fe 0xc004804300fa 0x974148408783c6 0x17145d18bd9010e) (w 0x15f40f1807d09de 0xfcc0218009004e 0x20b2004c003011a 0x9e1428b6502fa)) (q (w 0x1f61b485c506fd 0x21e2e384430bb5 0x5220a8c3c3172d 0xe6417241679326) (w 0x12ec47b81a30afe 0x8b20d9c7a71206 0xa3a0f1c25704aa 0xe6c5eb4227888e)))) (q (q (q (w 0x35406b88228467 0xe641cb890281af 0x66c0d184fa84af 0x98625083168337) (w 0x17e20e8c1d1104d 0x48c3d8415982b2 0x11dc50842918a12 0x2264f08088859f)) (q (w 0x68217ec1010c6d 0x2d42189c82d0696 0xc5e18d8491140a 0x100c1fa83f7122d) (w 0x11943ba433f880e 0x2a4c3258af88697 0x16a41fa83f706d2 0x12fc065882286cb))) (q (q (w 0x32e2488457152e 0x13da1b3c49105f5 0x8b21bfc55d023e 0xef4260438b917a) (w 0xda42a18b5a877b 0xfc45b243d18da2 0x11062298638887b 0x130a228c0a506d1)) (q (w 0x11ac1408197832e 0x12ec1bc85d68937 0x19dc1e8437988ce 0xaa41008262894f) (w 0x14fc0e542638b9a 0xf0424784ba8397 0x126e077849a896f 0x14245a989bf0461))))) (q (q (q (q (w 0x4fa26ec2a50246 0x10bc170413f807e 0x14f416985d885c3 0x5dc16a42d3878a) (w 0x11216ac5850b12 0xe6454940458766 0x225c3d785f70506 0x101c2d083f506ea)) (q (w 0x119425d809f10e2 0xbbc49382f28733 0x46c0b343b38c3e 0x13ae44e86fe82cf) (w 0x1bfa0f4c3e903d1 0xdec44742938526 0xa94091815886f7 0x13be28b8a0682b3))) (q (q (w 0x87a0fcc1f90289 0x185c40844fd9512 0x253c15a83b28a23 0x1bfc38782450c3e) (w 0xc9e12483268767 0x206410881af10bd 0xbd4132818706aa 0x9240f987e705e6)) (q (w 0x8620c3c5310c3e 0xc2440f882f0056 0x8620d7c4370a62 0x116400780a1114e) (w 0x108415481690ce2 0x12441f985fb147a 0x1c5438487130b8a 0x16b42d8818b0e1a)))) (q (q (q (w 0x7ec37e82070b5e 0x61c1d985b30e02 0x1c1a007c70f0e0a 0x81c007818b835e) (w 0x1c3c38281870766 0x15244f98370801f 0x113c2988207136e 0x187c3f183e909aa)) (q (w 0x1c2c38287d1000e 0xecc387800f0b82 0x16b445f8714801f 0x1c242b9871308c6) (w 0xc9c3858707030f 0x3a400382490d16 0x61c3e841af8c3e 0x1fec4f487070862))) (q (q (w 0x61e382861f0b82 0x3a40c3823f1079 0x6bc103818b001e 0x1c4a0c5c00f0e0a) (w 0x61c173818b0572 0x61a0c5c00f01d2 0x3a40c586ff048a 0x692007c70f001e)) (q (w 0x6742b28127126a 0x21d40d241878556 0xaac0ce8565024e 0x676139897c8317) (w 0x130a0d2c32f06ad 0x8dc37f41af872e 0x12401f83588423 0x11e02383588093)))))) (q (q (q (q (q (w 0xb8210cc28716c9 0x1c2211bc62307d2 0x306a021c7070086 0xf411a423f865a) (w 0x243b7403d807e 0x5f410742658ef6 0x6ca170c28516ca 0x9d4065886b06f2)) (q (w 0x11ac2e288230512 0x6ce011800c8197 0x1e9a0fac1f50ef1 0xe141b8428987aa) (w 0xc9e23585de85eb 0x872196c28116c9 0xa1c193432f8146 0x27421aac53b064f))) (q (q (w 0xece38a83858b8a 0xa9444b86d71045 0xdc162443184f6 0xb160fd822d0456) (w 0x1c4a21bc1fb1765 0x16c4384444f9436 0xece2d683b289ab 0xa3a28ac2810ea1)) (q (w 0x2343a8451f8b96 0x122c5bc45318e9e 0x160617c8a928af7 0x72614281c90bb1) (w 0x1daa123c2470dfd 0x16bc3b187651246 0x1d2a2c6c4890b5a 0x16cc3a287471246)))) (q (q (q (w 0x1c4c24485ad0b5e 0x16bc526870c8b2f 0x166449187548b33 0x122438980070b5e) (w 0x1c542cb87130b1a 0x291c3cd459b8b5a 0x1c2cb859b0eae 0x1c4c24485ad0b1a)) (q (w 0x1d74046875e8b1b 0x1d322cbc4d90b62 0x904124873d16ce 0x1d943b585590b2e) (w 0x12242d685af0ec6 0x15dc3a042418b1a 0x1d443be87830ef6 0x26a438342498912))) (q (q (w 0x16cc2d88249011a 0x16bc2c68241000e 0xc1c3de42418b5a 0x10e4299805b14fe) (w 0xe343de405b8482 0xd7c1ab81531426 0xfa42d7805b13ea 0x14cc30e85b11296)) (q (w 0x246202dc4390482 0xebc1da835f02a6 0x187421c894b00b6 0xc1202dc7050482) (w 0x54e2be87050ba6 0xbc0d883d706e1 0x54c389861308fe 0xbe382843900b6))))) (q (q (q (q (w 0x22ca0a9c5b10ae5 0xbc0a987130b32 0xbe38280070e06 0x54e0a9882b0e25) (w 0x54c23f84610e25 0x2a3c26586ff08a6 0x5ec1f487f501d2 0x1c0c387861d0fc6)) (q (w 0x10e4003805b005e 0x1e2d687150e0a 0x112a017c2450dfd 0x162202dc2cd0b82) (w 0x14f42b541539302 0x6c64fd833e82f7 0x2c82120c3110821 0x225c2d08095155a))) (q (q (w 0x7ec14383b70bb6 0x1f64177424588d6 0x1fc437f424985e6 0x10cc54f84cc860f) (w 0xaac03e4311859e 0x252416d8b99092e 0xd7e2e28afd1206 0x21aa1d7c0b70851)) (q (w 0x118c0408bb71372 0xed6249848d0b8a 0x14421ebc43d1735 0x16a40e443e787ce) (w 0x54e2b08152887b 0xb7c4f381710bb9 0xd3a16fc27707e2 0x108a1a7c37b078a)))) (q (q (q (w 0x66c0d481350116 0x2e641a183450c5e 0x158403c815301e6 0x1341d285c50a26) (w 0x11cc03e40f3809e 0xe9407984f110d6 0x18d40458b4481e7 0xd0c0e586750ce2)) (q (w 0x107c0fb82fb0842 0x171407983f9092a 0x1bfa079c04f009a 0x85c37f41098212) (w 0x7de10d86fe8353 0x1bfa10bc28b0dfd 0x87c37f421b843a 0x28e05186fe843b))) (q (q (w 0x1bfa109c2130dfd 0x90c37f4215842a 0x8e611c86fe843f 0x1bfa087c10f0dfd) (w 0x81c1284115822a 0x936103824c8487 0x1bfa08bc207022d 0x254437f425189b6)) (q (w 0xbee1d186fe8517 0x1bfa1a1c7c70dfd 0x96437f4345903a 0xac615886fe84b3) (w 0x1bfa19ec33d0dfd 0x81437f41838306 0xc3618686fe840b 0x4ea0c9c1930dfd))))))) (q (q (q (q (w 0x81c01d413b840e 0x5ae0b586fe8077 0x29a058c0b10dfd 0x115437f40a7840e) (w 0xfc64eb86fe8747 0x1bfa089c1130dfd 0xa5c37f44558a32 0x2e103800a852f)) (q (w 0x1bfa103c8d90dfd 0xcbc37f44cd89fa 0x136e27786fe865f 0x13be3b985af0edd) (w 0xad403f818d0435 0x1fe09e806b05c6 0xa3a09ec2691321 0x17142fc87a70742))) (q (q (w 0x83e07f820e831b 0x2e2412a8981171d 0x25245b28b230b0e 0x13f62e28b991206) (w 0x1152014c42b0051 0xfc41ab83610082 0xd8614388308083 0x11dc1b8808f0f89)) (q (w 0x6ca047c8c708fa 0xc2440f835915f6 0xdc454f89110946 0x231c23e8477085e) (w 0x117c15b408f811e 0x6ce41189490f4e 0x6cc15bc4731045 0x1aac21241b38502)))) (q (q (w 0x2a4c4a444259516 0x5240bb8b6488e7 0xae20bbc0ff050a 0x1a438045118526) (w 0x1c0c389870b0a33 0x2fe22c6c2a70556 0xdf41b2459781fe 0x45a1b2c403080e)) (w 0x137c208802b031e 0x2b89c6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(3,136904298537032),(4,123703179010133),(5,10000326709),(7,136902150586440),(11,1315075283132653581),(12,139102516093015),(16,62871669684270893737582734),(18,70125667467947571225600133),(19,572025875844210733),(20,8302025744948517314766),(21,8560262144831887048757),(22,1044951675205615765),(23,136902151184436),(25,414377898989232148),(29,139095066730549),(30,855785096552194183),(32,70125667490469417988948020),(33,1013427578131259513),(34,126457260597391),(35,65289669010055925983150215),(36,7969930299079092658311),(41,257522661221307970811783872528),(42,3837138962656239099909),(44,70126220870269782511984775),(45,136902151184424),(50,2576175538225112369901912153579564),(51,17531453724441157293981700),(52,139103321989303),(55,571987392802971689),(57,37782363308677425270931460),(58,7121298999747529670705),(59,12953329760),(60,572024230469156911),(61,8560262142083443753095),(62,314474553079719074496963362862),(63,306288694355671714567132118068608187375668),(64,4686036001855420047430),(67,68725852823612),(68,2089303610390326816050881071562756),(70,16979255381),(71,123709488275657),(72,4868328016147311339566398491066512),(76,1787975784867209222),(81,117107988783156),(82,468430991934496847),(83,83023128199221),(84,572025878461538351),(88,8892344059559383662644),(90,126457259958377),(92,139096341798996),(95,139104395993301),(96,468425493705203782),(97,4685968447862754230310),(98,1499222),(99,33249297426088228964261943),(100,4685981958108659130390),(101,572025878663118935),(102,9445746397716005126289),(104,16980295765),(105,69825095983126),(107,69827377242133),(108,51130982113313),(110,131954818097257),(111,10773173287763390537732),(112,9445746393866841956512),(113,77379554463065167384551569),(114,1080990367828877417),(120,9445872500154771898583),(121,2576175541247758888266520236204041),(132,95119098552372),(134,567522276753776686),(135,11342749748),(136,572019281593229374),(137,106115691372596),(138,11074052148),(139,774711505958502453),(140,30575955898485086412284305518407376966),(142,4169428079254102941764),(148,4058752127207096115207),(149,309521583996816493258520043560),(150,314474552415622775944287592494),(151,30829600855720029130375172),(154,36876001039406278252265522),(157,139103723774005),(158,103909553528885),(159,1035927981531652233),(161,51682885427219),(162,391843407506776071),(168,436895898267099168),(169,4686022496006152257583),(172,4685968447310448222249),(173,1013429777423048910),(177,436899746759024661),(178,4648863265240792809516),(179,3837170492802037260324),(180,562979093835259945),(181,127557644099636),(186,68726725247027),(187,38388006927186405009727526),(188,4169428067157797052452),(189,6571810230749138825169523169632326),(192,1117024662406365328),(193,8892344059559316553780),(194,1892478),(195,4685941425712012869679),(197,572013781216280623),(198,38388006891177951707627582),(200,53332421566496),(201,9408979020802975932468),(203,309514329667076999896604573728),(205,468430990793498671),(206,68725651234869),(208,30240126828564),(210,70125667467950870096281735),(211,38388006895679902000422967),(212,103366442385460),(213,38388006963242141405921340),(214,9445602264933327044641),(215,436901396831920160),(216,279805582334327235175384252422),(217,38388006922706447634014270),(218,9445818456958974992544),(219,131957436235919),(220,1139547610023633084),(223,418881500093194260),(225,34155475169369098644021280),(228,563017027187785773),(229,4612194969170645196841),(230,4575283464424686731308),(232,4685765758937326682129),(234,4685981958111478079561),(237,119687788433222472697184272),(238,572013783632502857),(239,8322211925),(240,8560172024452035813396),(241,33539064520726),(242,106115355779217),(243,139104395731121),(244,42540184495352216104079567238062416041),(246,69825498669118),(247,1153061708514320556),(250,1139533865389334624),(251,101166076821556),(252,391853303446970375),(258,8560244123285746647092),(259,117110337478708),(263,270245117720600596),(264,106115288719412),(265,103916265185332),(266,101715899752500),(267,106115557187636),(268,69827377856565),(269,103365100077108),(270,846777896022474804),(271,106115288604724),(275,29017724939481407440912404),(281,69827377619015),(283,1085491219684466881),(284,101717107875892),(285,136901613240372),(287,72846304040972138896236740),(288,118761551200389),(289,1116998273120665653),(290,4612122915423690072104),(291,136901614182452),(292,77380587593311190034874528),(293,34156250045217882449068076),(294,1116994424628641845),(295,633902376145346312359803166758),(296,77380587629352631303340084),(299,69827377635407),(300,106115287662644),(301,139104396042404),(302,4612190471619271630920),(303,62128917159968),(304,9445746396066469290144),(305,571990141984759834),(306,8486515701484524347494),(307,4169450606599229218833),(309,2576145820408806596963043438116868),(318,51133398310982),(319,563017027993190445),(324,314474552378625695109095997484),(325,1139516820946059316),(327,3542202753600629358668),(328,4464575975085928947734),(329,139101174472756),(331,139099831959604),(332,572017630178107414),(333,1148556456263917743),(342,15089860038491833032708),(343,5192928275054083547768540738609174),(344,103366375317556),(345,4169432591649823129647),(346,12953575596),(347,69827377602620),(348,139104395731132),(350,119305065365576),(351,1135039063063666884),(353,7969930299079227113481),(354,3173222820734921252885),(355,50583239294995),(357,1085491219684565185),(359,123709756711113),(360,132506654900333),(361,309521886228275892270311940129),(362,2292184663456304618860934349520912),(365,69826370822199),(367,562985691106353184),(368,572025875709927444),(370,33854018585804027250196524),(378,9335025395928359600324),(381,1153060607593291828),(382,15089675365617135403014),(383,88859811125191751070040070),(386,9298280541413325840585),(387,101709120962600),(390,127556838793268),(392,8302034753247149367456),(393,247727119650816006),(395,455617247499208736162452267081),(398,4685981958111276490793),(401,972894630654484501),(403,68726725287989),(404,807168341448901064183173947460),(405,1085485721992159433),(406,69827377856577),(407,959370085729984564),(408,563009333156831302),(409,68727060791341),(410,999917878962151559),(411,508942496182009897),(414,9335065917327406268468),(415,3394583758416736583686),(416,4169401060405856100425),(417,968391031362986036),(418,117107988676660),(421,1135023662652203101),(423,37783433377475084505653256),(424,67625804152854),(426,130300517294133),(429,68725986893841),(430,574473699433001609407595872390),(431,38388006967750141697253431),(432,68725651185684),(434,2576135918400793430707230954848276),(435,572025878663061551),(436,224306412503116),(443,76171182117822646281805988),(444,563017030140936269),(445,68727664648261),(447,4169432591651031081001),(450,69827377766465),(451,121504424288316),(452,9445818464106941358256),(453,391851654649405462),(455,1139534415213011077),(458,38388006931717495716503634),(460,4685909895568832258101),(462,38387896246746154290192452),(463,38387453479846891496267846),(465,8855504620655411175476),(466,572019280922140745),(468,9445746396616225054880),(469,562985691240636452),(470,4612194960923569856553),(471,999917878962077843),(473,136897587060801),(474,2576175538527343797788370534998086),(475,563000534513369133),(478,436900846203641888),(485,76171182117835842032148676),(488,123315045791160495952724012),(489,2656412220204165152772),(490,2361467000100808409132),(491,122106193817057960648998944),(493,123709890928846),(495,77380144799408472895103136),(496,4464607518426269147177),(498,148380394030805228115620728096892037431302),(499,9335137992517187469517),(501,3837314620635906121735),(504,972894630654926900),(511,9298240004617022185636),(514,139103053717710),(516,9335115470120399970492),(522,68723839148049),(530,70126220505419381507285014),(536,572025876515315765),(539,2398355985748178935849),(541,141304224751680),(542,563017029201076269),(543,1121528813467664568),(544,130306959990909),(546,648580475258634272),(547,52232909922324),(548,563000534983155748),(549,101712879157288),(550,35737148137504),(551,16912130101),(552,123314270987379752888311884),(554,1044952221337305140),(556,1787976884513071108),(560,572025876515315744),(569,314474552969038610054706028588),(570,563003285440143392),(577,563017029804892187),(578,7969930299079091871753),(579,138553499295951),(589,563003285775695937),(591,9335065931074456166606),(595,309518862880592093428566048812),(598,140202699505868),(600,110621398517234025747955790),(603,508960090381541455),(606,1085494518420775118),(614,70125704383946569150660660),(618,2039894),(619,130300651741281),(620,1139547610023633080),(621,132506654711860),(622,4503229787092090940668270696914985),(629,106115557081140),(630,8560172045896539406396),(631,116556286443604),(632,37783101318059662709833774),(633,119989724897865631441428550),(634,38387564205356125449101367),(638,4686036006805437251688),(648,139104395730996),(650,963875881762865213),(652,139103321989174),(654,15638257704),(655,38387933104204405648506956),(664,1139528367697559616),(672,436895898602676297),(674,572010485164662857),(678,1787975236655292420),(679,252568181091784311385539313736),(680,4685981958661636341798),(693,97926828689898649003040838),(694,122060556427451),(696,12885925949),(697,16980295892),(699,4685981958111276572727),(700,4686036000755103023157),(701,563003285842878544),(704,2576088874563385199977861585756204),(705,2109610787862593415526467190202438),(710,572025328839942191),(715,4021858611570007154696),(752,1315075283132653589),(758,1153060607928934588),(787,2804229396311381688324),(788,213856219611140),(789,216055242866692),(790,243207025469734916),(791,218254266122244),(792,414377898519330836),(793,213858904293420),(799,1499238),(801,139104395796676),(803,3252503),(804,1499262),(807,572024227046481959),(808,9335174030110970552533),(809,7711207437308577259537),(811,3219749),(812,3252517),(816,160950945671151469604966121478),(822,216057927548972),(824,217707194990636),(825,213861052039244),(826,222105241501740),(827,224854020571180),(831,132506990731460),(832,216060075294796),(840,3318085),(842,3187015),(846,3318087),(848,222657145061452),(849,26643054691),(850,217709342736460),(854,33853465129440271045066768),(860,3318111),(861,1085491219550249096),(863,32989308690452),(866,4612109407376003186714),(874,38085258954455229361668140),(875,51131653275669),(880,77380144799411771899838671),(881,1153060609002840277),(912,131956831363177),(922,17114325164),(929,1463705617251622956),(962,126451958226985),(965,4538394495273078022217),(976,37782363340203724858834988),(977,463922444504809545),(978,463924093772251215),(979,69827377741886),(980,9664471073),(981,67626139820100),(984,3837386676579804168214),(985,463922444504735766),(986,2576009637332894140240437096529924),(987,572024230469492798),(989,572017629976780822),(992,34088551882774),(993,3837251556495415623687),(997,4132561606655657492524),(1000,119305065463880),(1006,1032294),(1007,10847144930335655264275),(1010,572010483352567863),(1012,126455112474729),(1013,101709120978984),(1015,1148541612990840974),(1017,8560226109437797523465),(1020,633902377325937933076073472041),(1022,387322213545590788),(1026,3320765255823988736044),(1031,1783487578738401321),(1037,68727664812085),(1039,118761551634580),(1041,69827377725500),(1044,571992890495352870),(1046,32989040255012),(1047,127557644656804),(1050,572010484829143110),(1055,887266306565939270),(1056,572010483352526896),(1057,38387195238940657437827113),(1059,34088551882790),(1060,109960826789897),(1063,3320792278522472734724),(1064,1135039063063625924),(1070,5192928265382676990855906528378902),(1072,68727664771137),(1073,563012080190865449),(1074,14905541203348301398060),(1075,7121298997547969544253),(1076,3320765255824928448516),(1077,69827377856604),(1080,53332018872373),(1081,1080932634408239145),(1085,562985691710398496),(1086,122601385541654),(1087,4612194960922965778464),(1089,463901001746030614),(1090,563017031214440493),(1092,1892406),(1093,9445602263833815408807),(1097,4132561614353581309996),(1099,32989040254996),(1100,562985691240636436),(1101,4058752127206357917734),(1103,68725651431484),(1104,563000536661000252),(1105,53332018855968),(1106,1819489987276906528),(1110,53332018872340),(1111,53332622876704),(1113,2039862),(1116,118761550749717),(1119,572010485164728352),(1120,68723168157716),(1121,69827377766453),(1122,4169432588350818648072),(1123,120960709206217),(1126,53332153114644),(1127,68725181440053),(1128,563017031214342189),(1131,508960090381090833),(1133,138551351550127),(1135,4686017992406793510960),(1136,31131979875570177766735876),(1137,69827377668149),(1138,68725315903508),(1139,68725315903541),(1140,495453140528291910),(1141,4058752127208035762198),(1147,38387490413869084560539692),(1148,3837386689776091471910),(1149,4058752127206894788649),(1150,4685981958109665878057),(1151,554003234286264390),(1152,633901772974222062692798636192),(1153,69827377872990),(1154,9445818439364976771232),(1155,77380144799411771631329440),(1156,9445746394417134698656),(1157,77380144799408473029337248),(1159,1076422440597127216),(1160,981902929958609095),(1161,1153027620096901265),(1165,4464575966839121977352),(1169,572025879736934494),(1170,3837283095438514528273),(1172,2039910),(1173,463918595878494230),(1175,4058752127208035786790),(1176,2039934),(1178,468430989786751023),(1180,9445872500154771898528),(1181,131951059410985),(1182,38387564200843729929953321),(1184,131954818285649),(1185,1139547610023633044),(1186,139101174472878),(1188,69827377872958),(1194,47832917008403),(1196,69825498669088),(1202,3837386691973973729321),(1203,1139528917520589001),(1204,53331481927712),(1206,139101174489277),(1209,508960090381459488),(1210,4648867771589467684908),(1212,990910129817329812),(1215,8389361723),(1216,69827176046639),(1219,9445602263833278513312),(1220,33852284393686771224117264),(1222,571992889958408224),(1223,3837386676580274069545),(1224,46733271162933),(1226,68725651152941),(1232,455617249159622868925638058020),(1236,139103322153161),(1237,468396903785209861),(1238,999917878962077719),(1239,972895727079120967),(1240,972895723387936791),(1246,132506990731428),(1249,4685936901221664596009),(1251,103912372674652),(1255,68725987065888),(1257,1824027674583752780),(1258,1783495277937418316),(1260,3837386668332997222436),(1264,463906499438460975),(1270,53332622876737),(1273,9445746394416597770400),(1274,1035950524204638342),(1277,508963389319012425),(1278,572019281996005438),(1284,127007888842916),(1288,123709823819977),(1293,8389304373),(1295,69827377725505),(1298,9445881516150320775343),(1299,4169401049959085973511),(1303,46733606690866),(1304,46733606707253),(1306,15089765437608407670790),(1307,1153061708313141438),(1310,572013781216305199),(1311,2140029502325107499012),(1312,1062977069704093860),(1316,4686022496006085025847),(1317,139104396050596),(1318,4686036006804967137335),(1320,4464621033075992297545),(1321,4686035998007800373303),(1322,7969952814319322701874),(1323,572025879736934462),(1328,571992890830938160),(1333,4169459613796873543697),(1334,1135039063399170237),(1335,4169459613797343305769),(1336,864792845495894069),(1338,1787976332609732614),(1339,77380661380308926490812592),(1340,129757943079113),(1341,81917643251765),(1342,4169459609948582707241),(1350,2089249138005804045390101610545156),(1353,38386715538020300621275180),(1354,222105711386670),(1358,37783433377475084505653318),(1359,123709689569481),(1362,2535603286540910613948541442342918),(1363,563017029805056045),(1365,1764713253186827332293595865694212),(1368,4686036006804967399511),(1370,118211795820692),(1373,1153061705090981983),(1378,120960574890132),(1379,1153058408905646264),(1382,508960089911697440),(1383,140204713058492),(1387,68726725025851),(1391,33539064520742),(1393,4058752127208774099017),(1394,54432000286740),(1395,4649011904371877331020),(1397,47832447107091),(1398,563017029335531597),(1402,508963937866604583),(1408,38386900045993434027507756),(1414,17531416839961858464342022),(1415,4169459613798484222000),(1418,68725987065921),(1422,4058752127205888040982),(1424,18135842874295424141901830),(1433,178674532204588),(1435,463904850171043881),(1440,4169459613798484017169),(1446,38387232159450402621153321),(1449,38387232159441056772317225),(1450,179771359150084),(1452,31435871762645741338026025),(1455,1004372540053184550),(1458,69827377856572),(1461,33249297426088229165522985),(1462,4058752127208505663561),(1465,8302034750498370273430),(1466,13154230309),(1469,68723436593188),(1470,572024229798355023),(1473,69826370871355),(1474,3837206520499544596488),(1477,68726724976693),(1479,27203708975711765798461486),(1480,508967238012370989),(1484,4612235519711716900941),(1485,1819524072808636460),(1486,4685981958661636407358),(1487,4685972948712528855103),(1488,982955826473883111824445194263),(1491,554003234286264358),(1493,222852783929048802568687697964),(1495,468430991934283783),(1496,468430992672546863),(1499,563017030140862524),(1500,4169432579004164341805),(1501,53332018733109),(1502,88253614212431009995194372),(1516,572025877991931983),(1529,572024230267854903),(1530,1639378441399410732),(1538,4169450606598088564753),(1543,2089014),(1544,243207025671061508),(1545,2089062),(1551,29140078370836),(1554,106115691372716),(1558,468400752277233669),(1565,69825297080375),(1568,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614025 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24121bec3810a85 0x92630c824912da 0x29ba061c2a50185 0x235a2ccc3c90ab2) (w 0x68c423459b81da 0x172451f419f833e 0x1e022e4c5db076e 0x14561348515159e)) (q (w 0x8c401c82030165 0x48c284898f1052 0xa9433882e50c8e 0x5841be8b8a85cb) (w 0x2c607c80b086fb 0xaca1b0c46b06c1 0x24c1b042b38382 0x173e3d484c28b9b))) (q (q (w 0xfa41f685d18e16 0x149c18483570776 0xd843a4435788a6 0x207c04985bd0342) (w 0x121c19c8a0901fa 0x12cc1ab84170032 0xc244b382f486c3 0x173438982f58656)) (q (w 0xcae1b08709156a 0x1c2a0fac47f03e9 0x188c0f443618656 0x207c011805e83d3) (w 0x27d40f484d301f6 0x188c35d83e90612 0x8c0f087028047 0xdc43898093047e)))) (q (q (q (w 0xd84167847d103e 0xd5c293830903ea 0x23c38540238656 0x1e7a011c32b0046) (w 0x16dc3ce87891186 0x8c17a808f0b62 0x8e011871080bf 0xc2419d80070055)) (q (w 0x18442c940078a4e 0xec400384870a8e 0x16bc1ae833906a6 0xc241ab805f0046) (w 0x2c40f40078a4e 0x1e184840d000e 0x2e1b883d90349 0xc2400383f10019))) (q (q (w 0x2c1f1807a8047 0x1c18683090046 0xeec2e8400b8a4e 0x1ec1f68453059e) (w 0xfc4293830d001a 0x2c1848007081a 0x173c2358712800f 0x1c22005c3bb07da)) (q (w 0x1c216800b0032 0x2e00384330e16 0x8e00384330e15 0xae2a3871309ae) (w 0x48c0a587f309f1 0xc2401584de80bf 0x1fa402f402b8a4e 0x149c18486fd0e1a))))) (q (q (q (q (w 0x2b7c5c7400b8016 0x17640a4846708ae 0x48c3d281670bae 0x1bf438687e90e26) (w 0x167c2d284df0a76 0x149c184800b0b4e 0x20ba005c0190046 0x614293800b01fa)) (q (w 0xc24321400b8056 0x1c21687088057 0x1c4a005c00b00bf 0x64417810f048a) (w 0x149c005814100be 0x1c52005c7010046 0x149c2dc84df09ae 0x1c4c00580230612))) (q (q (w 0xcec15e400b8056 0x1e003800b07fa 0x8e08982110469 0x2ad41a180a30019) (w 0x176c2bf88fe8057 0x23a420f405f8bbe 0x1ee247855b0642 0xb62065c4910195)) (q (w 0x2a40f6411387ae 0x1b3c449863313a6 0x17542a185450d96 0xe5c58a40a982fe) (w 0x176c2e384c30936 0x255433041a588d6 0x8240be858683c3 0xb5a0bec277039e)))) (q (q (q (w 0x73e0e7858702fe 0x2a2066c3ef0199 0x118c435837904aa 0x2a62e287a7176e) (w 0x29420b8c1711059 0xefc2c241e98792 0x54c57a8ba683eb 0xf0c1a342098ab2)) (q (w 0x3540a8421185f2 0xc7c0bf833f1126 0x118c5db83b510d6 0x1714283848d0926) (w 0x26040ca8ba681ab 0x8fe47381de832b 0x1f02122c5651291 0x2d5212ac847006e))) (q (q (w 0xca41fb80350142 0x15041088407118a 0xcfa01ac3c905f2 0x114c17d40a18132) (w 0x186c11585a90806 0x1f0a108c0690e02 0x27cc48042f58a26 0x15cc21980771272)) (q (w 0x2402186c61b0966 0x1dc21780f101c2 0x38630d84b3061a 0x6e2053c0a70851) (w 0x136421a83a905ce 0x29a186c47f0c36 0x10ac265840f074e 0x6438484a3071e)))))) (q (q (q (q (q (w 0x186c23f830d0e22 0xa540f28090814f 0x92417782f3051a 0x1c32124c29d00ee) (w 0x92459b82ef8b76 0x128c1b7861b0966 0x93437e80a70ae6 0x1c52124c2210b82)) (q (w 0x16dc2b9430d8b6e 0x11bc402432b814e 0x414000833f08ba 0x9c414186330caa) (w 0x61c04f89910342 0x9240a0839303f6 0x29c383832b0e2a 0x15cc17780e10e0a))) (q (q (w 0x141c1774249814e 0x38438285730492 0x16c43884249814e 0x92405385730657) (w 0x10ac078815a814f 0x27c383415b8c36 0x1c24053815a8493 0x10d424f415b8032)) (q (w 0x56c053836d0e22 0x56e0ad87108673 0x136421a82e704c1 0xce41b885e902b6) (w 0x56e23f80a70c36 0x1c1c09e861b0bd9 0x11e42f442e782b6 0x1c1c09e82e706e2)))) (q (q (q (w 0x29e0ad80a70c36 0x29c30d847f05f5 0x29c17d413d8e0e 0x242c1b842e78c36) (w 0x120430d80f101f2 0xcf40c0433985ce 0x38405385b101f2 0x3c419c837101c6)) (q (w 0x38e30d82e70902 0x186c19e84c905f5 0xee20c0c0e3014e 0x1b40b642e78aae) (w 0x179a010c36b0042 0x243c1dc406d8526 0x1fc03684270a76 0x79c387809100d6))) (q (q (w 0x131423c829d05e2 0x60437e8513098e 0x1324049828b0656 0x29c30d829301c6) (w 0x109c17387ba8673 0x244035807f0156 0x131423c81e705c6 0x1c540b78181098e)) (q (w 0x1324049828b0b6e 0x261c053829301c6 0xa4c07184c90672 0x1ae0b7861b014e) (w 0xcfc03fc12105e9 0x4f41c9845300d6 0x1ae19581810dfa 0x29c19f81210421))))) (q (q (q (q (w 0x60437e813d08a6 0x1404b833e8123 0x154c0f28020800b 0x2124033806d04a6) (w 0x18a2010c14f0292 0x84083865500fe 0x131c264861b00d6 0x1bf4289800501c6)) (q (w 0xcac22983930302 0x1609e80e1014e 0x18c02580831091 0xa5c07e81150296) (w 0x48c17740218436 0xa7404880930042 0x120400281bb05e2 0xa4c07184c70992))) (q (q (w 0x60437e85130c36 0x384053832b0726 0x404e833e800b 0x4f41c98453000a) (w 0x11e41b880e10e0a 0x29c30d82fb0902 0x14068813c800b 0x8a41fd892a800b)) (q (w 0x193c42340218112 0x69c0ef40638556 0x1c3c43f871280cf 0x16f4390406b8e06) (w 0x2e0c1538b0080db 0x156452b89231732 0x18fc03fc5c5110a 0x1c0c38a857d00da)))) (q (q (q (w 0x1a9435684f280db 0x158c24b839e8107 0x3ac041408984ae 0x11ac04486a10226) (w 0x204140882304fa 0x2c38285070636 0x1c34387870307fa 0x2eda005c7130b7a)) (q (w 0x1fa438582b104d2 0x2c38380030012 0x1c4c2e2806d0b7a 0x642b9400b8e2a) (w 0x1c0a005c4170016 0x1b62e282bb10c2 0x15c45b283811125 0x9fc2b1806d0886))) (q (q (w 0x1c0c14e87a71292 0x6aa036c5c50576 0x1b438180918502 0x18fa036c2bb053a) (w 0xa7403689490ab2 0x25e45c85da80db 0x1c5204ec2b10df9 0x2d02036c06d0592)) (q (w 0x29e38786ed1276 0x2192068c2a50af1 0xd2a070c2ab004e 0x43c37e40e388d6) (w 0x79407a82f2821f 0x45623280328227 0x1bf2090c3cd1809 0x2bb4253413d82ba))))))) (q (q (q (q (q (q (w 0x576232875c829f 0x4620c0c50f0005 0xa08cc5590636 0x140400141a78a12) (w 0x7962858b588357 0x25c44b41e78922 0x84629686fc812f 0x1c2a10dc58d00f1)) (q (w 0x2c384425381de 0x2e2dc82cd0b7e 0x2c145c5b30e21 0xb1412a833e8017) (w 0xac629a86fc852f 0x64a162c4af0669 0x1c1824193800e 0xb8e282837e8593))) (q (q (w 0x77a159c5050565 0x6640ca425d84ba 0x2261908088832b 0x77a032c50700c9) (w 0x14cc37e419991c6 0x7ae0f586fc85cf 0x1bf2084c1090df9 0x7cc37e41f183e2)) (q (w 0xbd629b86fc83e7 0x1bf217dc5290df9 0x148437e43058a5e 0xcd629186fc8643) (w 0x1bf211ec23d0df9 0x17437e421f843e 0x15e02b86fc80bb 0x1bf211cc2390df9)))) (q (q (q (w 0x4cc37e41318262 0x4e609c86fc8267 0x1bf2085c10b0df9 0x91c37e4137826e) (w 0x5560aa86fc848f 0x45a0abc1570df9 0x50429c41178282 0x90e0a082428673)) (q (w 0x29c2126c1410499 0x165c5b241418282 0x43c271433d850a 0x137c0c781168687) (w 0x2ec42fc411789c6 0x8f4179418f8aca 0x21c0cb42f383e6 0xbb2043c4c3072e))) (q (q (w 0x54c4024197843e 0x152418784e682a7 0x188c17d859c8697 0x156c0fa435383e6) (w 0x208c22f84f083eb 0x2e438943578432 0xd5e14383568173 0x7f45bd85e10415)) (q (w 0x82e32b866d04e6 0x14ac1aec2bf0081 0x11407343618612 0x26bc5ce40458852) (w 0x2d7c26e40e793fa 0x3fc0e389a086d7 0x43c0fb436d82de 0x10dc12a81e086df))))) (q (q (q (q (w 0x6820f0c2a303f6 0x1afa12ac01f003a 0xe6c21042a384e6 0xbf41b443798846) (w 0xbf6278853d16f6 0x72e0e586d50b09 0x1a94000854d07d5 0x8217ec53d05fa)) (q (w 0xa9c12240218446 0x7cc16081968447 0x13e41b18324832f 0x169447086270d2e) (w 0x21c420382c70c56 0xa0c13886310202 0x916284809f0066 0xfc0b681090279))) (q (q (w 0x12240f241098266 0x6a2163c31b0ff2 0x226a1bfc293043e 0x128c370438f8246) (w 0x14034873e8727 0x43c52540698e9e 0x7ac2ce439785f6 0x1820f5c2fb0a96)) (q (w 0x4240aa40618266 0x1c345b587048213 0x1c4c50d87068267 0x9842548370873f) (w 0x133c23b8a9e874f 0xea6255843309a6 0x1c220b9c1731771 0x2d41d8c0030b6e)))) (q (q (q (w 0xee617c87ca876b 0x27ec0fa85d515c9 0x68c2ad8baa83eb 0x48453582d70a7e) (w 0x50c03941a383ae 0x68c02980a515ce 0x6c2e4827d0182 0x50e44b882d03c2)) (q (w 0x4840bd853f0e85 0x16fc38041a3879a 0xf5e28c871283c3 0x6821ecc0050e25) (w 0x95446280130022 0xed61da870687c7 0x1c1c3818a3103c1 0xfb65dd870a87d3))) (q (q (w 0xfb41fbc0090e11 0x14c422743ed87d2 0xfa638383e907da 0x118c25f8281010d) (w 0xfb629d84e0810f 0x21a206c7210761 0x64c389870b04a6 0x1c0c1f483b5081a)) (q (w 0x228417b84ec810f 0x43c389851508e2 0x994280877d0326 0x13fc2db80870012) (w 0x1c1c1f483b50762 0x6460778190810f 0x1760f8805d0279 0x38c0c9c7a90889)))))) (q (q (q (q (q (w 0xfa6206870684cb 0x16dc11fc23f0e11 0x18340cb440d8e0e 0x28941c484ac832f) (w 0x29dc275829b0aea 0x7cc0cb82930c1a 0x21c1f4840d0562 0x77c3844087876a)) (q (w 0x21e2da8086832f 0x11944f681af0385 0xe8c10e41af959a 0x1384271802d071a) (w 0xb610f851d021e 0x70c1e0848f0981 0x646077819104be 0x289a10ec38d14d9))) (q (q (w 0xf8c3fe425f863e 0xa6e287888304be 0xac6380800b0e05 0x21c2db81810e11) (w 0xde415686928713 0xdcc4348301091e 0xbdc4668851003a 0x16f43a3825d0802)) (q (w 0x142428984630f1e 0xfcc046878709fe 0x1df4004800303be 0x7604385b70712) (w 0x1c1a156c46712e5 0x59c189401d803a 0x4041e9430183f6 0x15602a814c86e7)))) (q (q (q (w 0x8ba1bcc2291741 0x5a2101c203010a 0x5fc2eb438983f6 0x1e141d843b58bb6) (w 0x8aa043c5b5010e 0x21c383417582ea 0xec6348856a810f 0x6921e0c9351529)) (q (w 0x2e2a0d2c0ef0502 0x1c121f4c1611126 0x1c12206c71312ce 0x2a9c449440f800e) (w 0x11943bb442190d6 0x109e23287068847 0x27c31880df0065 0x124c2e2842081bf))) (q (q (w 0x406f4421891a 0x197445184b50142 0x124c0a886a113aa 0x1c1c457830d091a) (w 0x1d42c440a18e0a 0x1c417c88c480eb 0x2e442c482d51526 0xca206fc2a90556)) (q (w 0x38406a82f90d3a 0x37a06ac5450842 0x12ec24682970bea 0x1c4a06fc5450792) (w 0xa7406a82f10c32 0x151407484b9052e 0x17d403a40d58e1e 0x4c44a24075853a))))) (q (q (q (q (w 0x4c607780a081c3 0x36605080d903c1 0x101c1fa82830b01 0x27c4388991052e) (w 0x3520a8c74d0a8a 0x225c1cc81f104d2 0x1c1404f87a901be 0x105c18680d902a2)) (q (w 0x1c1c09881e10142 0xbdc07e84e28143 0x119404f84070342 0x1c1c05081e109fe) (w 0x2b9412f81b08143 0x108c04f879b0f2a 0xbe40a940d58ed6 0x15142d083f504e2))) (q (q (w 0x307c4388033080e 0x3541e4809f08ca 0xbe40c7880481b3 0x2b942d083f504e2) (w 0x21c42a28033080e 0x1e3c232809f183e 0x13da06cc0d501b2 0x9142ac85a5024a)) (q (w 0x5743b2876310e2 0x28420b80d501b2 0x9c40a940d58b6e 0xcc2d083f5006a) (w 0x27c60f88710a8a 0x1c5427483c908ca 0x16dc050841701aa 0x52a01ac7050e1e)))) (q (q (q (w 0x1c0a050c04d024a 0x9a422780d58572 0x11945dd809f0066 0xc0c1ce4033806a) (w 0x1b3c08088930d22 0x5845c5837d16f6 0xd622b84670b8a 0xdc206cc51d09c1)) (q (w 0x185c1f380f10726 0x3c607e825a81bf 0x187c173805b0b85 0x496142820e80b7) (w 0x17fa098c1c50b11 0x128c014414b836e 0xc6424c4029893a 0x54e238870682a3))) (q (q (w 0x38611a80e105d9 0x57611e80bd0576 0x19c2070c23d01c1 0x224a0b0c273050a) (w 0x101c2eb83f505f2 0xa406f418f8806 0x28fa014c42b08fe 0x834031828304e2)) (q (w 0x27e0fd809f1322 0x53206fc2790fc9 0x3208fc11f032a 0x4fc09e41958482) (w 0x14ec06c413f82aa 0x6de28588f88363 0x1c120e2c60f0751 0x124438a420d83aa)))))))) (q (q (q (q (q (q (q (w 0x836106870e841f 0x1c32120c0df0e01 0x1c2438a85af041a 0x83638587110656) (w 0x1c42122c1d50e29 0x836106825b8b5a 0x170a14bc32b0e11 0xcec15e844b0876)) (q (w 0xae638882f503be 0xae406fc0df0e29 0xae418e87148573 0x1c0410787130076) (w 0x96c387820d052e 0x2ac438a420d8516 0x1c4438785ad1252 0x1762106c297041a))) (q (q (w 0x834385420f8b42 0x96e10885c2841b 0x1c0c389815b07ad 0x1c4c384808d00d2) (w 0x112c12d415b8656 0x52a12dc711086a 0x2ac3f784ab0582 0x23f438a88830297)) (q (w 0xc6c2d7862104b6 0x24a419587090e0a 0x239c383425b8e22 0xcac384870104b6) (w 0x295a0adc20d02b6 0x1c0a063c559018e 0x1c4438785b302b6 0x16b427a871482b7)))) (q (q (q (w 0xc6c49485030e02 0xcac38487111252 0x1c3c145870502b6 0xcac4d4857282b7) (w 0x96e0ad820d0e26 0x24c2145c5d30591 0x1c44145870711c6 0x56e12d820d02b6)) (q (w 0x20b2106c4531421 0x50421f425b820a 0x6b614e81ac8283 0x9841d3890706e1) (w 0x170a130c43507be 0x6b43d3428b8ca2 0x7cc1458713139e 0x1c440ad82e70e06))) (q (q (w 0xcac38484910896 0x1c4430f8702835b 0x1c1c38a81ad02b6 0x1c542d98240835b) (w 0x1c020d6c1ad0e22 0x124449485b303ca 0xcac38487110e2a 0x20fc27341ad835a)) (q (w 0x7ac085854b0776 0xabc1c5410b8636 0x1c442d681ac83d7 0x6b4207815a835b) (w 0x2fc38941ad8e0e 0x1c0413080e908c2 0x1c0c2d685b30e2a 0x10d40ad861d00b6))))) (q (q (q (q (w 0x1b8a02dc7110e16 0x3e438140bf8c3a 0x56c388861d04c2 0x56c0a0871081f3) (w 0x10d411080f9059a 0x22cc38840f98e22 0x6b4385805b01f2 0xcac11f405b8e0e)) (q (w 0x103c383405b80b6 0x506177870881f3 0x1c3438a81b116c9 0x6b641680fd02b7) (w 0xff40a0815b0171 0x56e02d882d01fa 0x157c0b080b90651 0xbdc34a81e90ac2))) (q (q (w 0x138c32a86590a76 0x5cc07e810509c2 0x1c3428e805b0792 0x36e06d816282c3) (w 0x1c541fe81610342 0x1c2c38783e30792 0x56c02d833b01ba 0xc019870882b7)) (q (w 0x56c06e870b0e0e 0x2c3a019c33b00b6 0x16c283819f126a 0x19641f18bbc82b7) (w 0xf8c12d80db0ce2 0xf245c886710cb2 0x1c542ac815b05b6 0xcc283870f0e16)))) (q (q (q (w 0x1c34444803380b6 0x56e0f0870881b7 0x1c2c38a80db03aa 0x44a019c0330e1e) (w 0x244c1468295056a 0x7045c2807881b7 0x44e2dd870880f3 0x230c389870d0076)) (q (w 0x225a0b0c70b0e2a 0xa7410180f510ce 0x93459b81230536 0x1c0c0ea85c10e02) (w 0x29f40dd85130b32 0x3120b1c05b0ab2 0x1564053816303aa 0x144c385871502c2))) (q (q (w 0xce387805b0066 0x29e15183230339 0x58618d885d0f65 0xca0b1c4570681) (w 0x5442741739826 0x14c5864015869a 0x1c427c8037028e 0x167c1a8855d132a)) (q (w 0x2a740ce85850b16 0x54233853d055a 0x1ec18d811d069a 0xf2405c816302e6) (w 0x374387870b0e12 0xcc00e85b707fa 0x27f200ac33b00b6 0x86c1df83c50a3e)))))) (q (q (q (q (q (w 0x7628682090b1a 0x542019c0690ee9 0xa945f98b9d0b96 0xb0451b40378ab2) (w 0x66c4a440698c1e 0x20417088f7100a 0xc6c283808903ba 0xf5a038c05b0546)) (q (w 0x10ac04b414787b2 0xa1c0d64097850e 0x222400a81470bde 0x54638681850e1a) (w 0x1c4c38680d11111 0x1c0c0a080d18076 0x546386818502a2 0x19d44fe86b9006d))) (q (q (w 0x7ec4f082a502fa 0x51c3818b830966 0x156419d80dd002a 0x16c38485b70e2a) (w 0x1c240f081510e1e 0x1c542e28096806f 0x7d444b40978b6e 0x25c3838099044e)) (q (w 0x61c16d81290ce2 0x2e6400a84b303f6 0x3742e288d11246 0x16dc38a85590676) (w 0x784387805b0e12 0x5443848037012f 0x1c043f58118806f 0xcec06e80c700fe)))) (q (q (q (w 0x1c3c0d580b90636 0x31e01b805b02a2 0x183c160814b02c1 0xcec06e84e9002a) (w 0x9ec0a1417380b6 0x7ec5d781730e06 0xcec06e80150966 0x1c3c0d580b90636)) (q (w 0x1c5401b805b02a2 0x31c38a8c0f018e 0x31e0698134806f 0x40413583fb015a) (w 0x7ec5b2882d0a7a 0x6141d282870b8a 0x1c3401b870f0e02 0x50e0a0803b0e26))) (q (q (w 0xd3c03c8b010511 0x16c2e288d101e6 0x30441fd80c682a3 0x139417b83eb00e6) (w 0x3f4080853b0a7a 0xa8c5bd8b8b033a 0xe942e2815103fa 0xdc387833b01ba)) (q (w 0x16c0a0803b0e26 0x19240a18221059a 0xa841ab40c78286 0xeb40c283a5054e) (w 0xdc38780c70e06 0x50401d87130e1a 0x2f41b681cc818f 0x170412184b3003a))))) (q (q (q (q (w 0x270c38081d311be 0x156453783c51706 0x31c38485b70e2a 0x51c381833b01ba) (w 0x1c3c02d8037002a 0x540d580b8802b 0x56063870f00b6 0x5406380970e11)) (q (w 0x1e8c1438aa4803b 0x2bac2ad859f0b4a 0x7e4091813312ca 0xdc19d80dd03f6) (w 0x16c387801509d2 0x25e063801d0636 0x23ac0cd808505f9 0x1c42ac8a5709fa))) (q (q (w 0x16c0d583a503ba 0x5400e86490636 0x3743878037018e 0x25c380805b0676) (w 0x7612b84b0802b 0x38201bc2fb1495 0x24d44ba4085984a 0x25e02d8b371236)) (q (w 0x25644e983bd0d41 0x38607780c792d2 0x2982080c7a9018d 0xd220a1c27702e2) (w 0xbfc20d8419003a 0x412a80130b56 0xa8c3388aab0d46 0x1f7c36981fb0342)))) (q (q (q (w 0x1714031820b0cc6 0x95400883488003 0x19c422c823304ae 0x18c61d84250962) (w 0x9a415b40118b8a 0xa7431181f305e2 0x1dc16d89491602 0x125c24885670e16)) (q (w 0x82c36980010022 0xc842be85c500c6 0x2224381803b0e26 0x9c0a080150e1a) (w 0x1c344448c130e2a 0x3440a0803b0e26 0xda000c7dd0282 0x1c4c0d0801181fa))) (q (q (w 0x1ed4189401d802a 0x16542ab812905b6 0xbec2a380950136 0x1c540008507002a) (w 0x62c00e805b03f6 0x1c4c30c81f303f6 0x1c543818001002a 0x1c0200ec7090b6e)) (q (w 0x1c4c30c801d02ba 0x5438181f30e12 0x16dc4618714803b 0xb2c00a40378e12) (w 0x2042b183d08077 0x1c1c04c831f0252 0x15f433886770076 0x16dc38a8a3d002a))))))) (q (q (q (q (q (q (w 0x98a01dc05b0a0e 0xec0ce8273019e 0x1c5401b870b1182 0x7438187090b6e) (w 0x7638481e10002 0x7438485b701bd 0x1c2400a80290e16 0xec51787068077)) (q (w 0x1c4c0f0801d03f6 0x10c40f0403b8e12 0x1c5400e803b00c7 0x5200ec7090b6e) (w 0xa0c41640118022 0x2f4042403b803a 0x1864008803b0e02 0x740b787090e26))) (q (q (w 0x4600a870303e6 0x1c54008802703c1 0x4600e87090b6e 0x4400e814303c1) (w 0x4638485b70e2a 0x204044806508e5 0x16c28381dd0636 0x1dc31182f2803b)) (q (w 0x1fac15d83170e16 0x2e400a801d0e02 0x428380110006 0x2c8200ec70300b6) (w 0xb040b080ad050e 0xc05c81fb175e 0x16c00085070022 0x1c5460780150c1a)))) (q (q (q (w 0xd4a00ec703003a 0xc5c2b5870b0776 0x1c043f5853b0d1a 0x2040ee8b650ce6) (w 0xc6c00a8089004e 0x2e400e82850e06 0x16c00085070006 0xe843d140278022)) (q (w 0x167c2d0807315c6 0xedc0e481030182 0x7ec5d7882d015a 0xa1402d85070636) (w 0xb040b08c0f0077 0x7401387150c1a 0xc05c80150e06 0x4402d80010a0e))) (q (q (w 0x18bc07581da803b 0x844aa887b05ae 0x22641d5801b151a 0x141c0fd8baf13c2) (w 0x1b5a00dc27b00b6 0x208c03886a11736 0xc6c044808103ba 0x8613d805b0a0e)) (q (w 0xf0c2338c41068d 0x1c040108648804f 0x2e400a857d0036 0x428380110006) (w 0x20d200dc01d00b6 0x1c2010c5c5087a 0xd440e4407181ae 0x303c18d81fb0076))))) (q (q (q (q (w 0x6c16f80710e2a 0x4400180b9003a 0x602d80010a0e 0x222400a80f11059) (w 0x36c08086748023 0x2cdc037824d0552 0x16dc38a85c10442 0x1c24177805b0002)) (q (w 0x1c240f080150c32 0x6e38981470e16 0x1c5417789c303c1 0x6c38180010b6e) (w 0xd40ce401b8e12 0x6a00ec05b0a26 0x1c242db87151186 0x188c03b81b4806b))) (q (q (w 0x1c2400a80350e16 0x6c2e9839f0e06 0x16dc38a801b00c6 0xa0c008401b8e12) (w 0x782008c7130036 0x6c07f80a10602 0x1c2402d80010a26 0x782008c0110e1a)) (q (w 0x1c2400d80110712 0x95c1a340118002 0x19fc44982f70466 0x208c29d838108be) (w 0x2e42be82870432 0x428980110006 0x6e386801500b6 0x7fc026804f025d)))) (q (q (q (w 0x57c19e838902ee 0x1c542e2801b0392 0x4400180b90b6a 0x1c3402d80010a26) (w 0xd9c00e86748037 0x7602d85130006 0xfa4028811f1009 0x16c28980810106)) (q (w 0x22404086a1003a 0x16c289800303ba 0xcc4228401d8636 0x16c00187cb0ad6) (w 0xd633b86930636 0xee4978abb036d 0x224c36780a50761 0x2e2c060827d06fa))) (q (q (w 0x16c2898003033a 0x48c607404d8636 0x5430682c1049e 0x16c00085130022) (w 0x14404140638036 0x20400e833d0042 0x144c00181dd0112 0xb5a00ec31b00b6)) (q (w 0x1e2a010c1bd0336 0x30436d85db0ad2 0x13401a867706c6 0x7418d805b0a26) (w 0x30b4316892a806b 0x71c05085a903fe 0x3fc092838902d2 0x1c0c13d8021006a)))))) (q (q (q (q (q (w 0xc6c00e871500c6 0x4400180b90036 0x542be80010a26 0xf3c098400180b6) (w 0x19ec1e781d88023 0x73433685850b0e 0x6e1828a40802b 0xf2a00ec0fd0a76)) (q (w 0x2e2a010ca110612 0x45a01acb7b16ea 0x96504851b004a 0x1360b485a311a1) (w 0x23c38388cf03c1 0x3e2031c0010e0a 0x1714000870f176e 0x18c38585b70e2a))) (q (q (w 0x1be000840e80c7 0x18e384828700c5 0x23c124889703c1 0x9e4038c0010e0a) (w 0x452039c1470e06 0x1bc040c7070492 0x1c3c03180730e16 0x9e406a406f8e12)) (q (w 0x9a438780630e26 0x16ec390406380de 0xb141d7800c80df 0x10141858911095e) (w 0x10b44bc841108f6 0x16fc3808a7b00e7 0x20401b8713081a 0x438280710e16)))) (q (q (q (w 0x1bc02d40378e12 0x1be031857d0e12 0x11a412a853b0705 0x41400b801b078e) (w 0x61c3198655002a 0x3f42dd870d0ab2 0x24c0fd806f0342 0x10342df80730e02)) (q (w 0x16dc38a80010e0a 0x1c2c38980630e12 0xbaa00ac703028e 0x1c0200bc2bb047a) (w 0x7c407a8017013e 0x166c2d0801f0dda 0x119431888ad080e 0x1c2c00a87070492))) (q (q (w 0x9e41418703028e 0xdc134828704e2 0x18c38485b70e2a 0x1c2c0038042802b) (w 0x16c20b80010e0a 0x171440d8017802a 0x6e00a813b0e26 0x7e38a840f010d)) (q (w 0x6e000805b0036 0x77c00183f30729 0x1c34000849101f2 0x16c00a80170036) (w 0x5e02d8001003e 0x13f429d830514f1 0x105c021870f0ab2 0x2405c80010e0a))))) (q (q (q (q (w 0x5c2de87210e1a 0x6e324805b002a 0x105c02180190041 0x1c1419a805b002a) (w 0x4aa00fc0170002 0x1c1420b8043041a 0x16c00480b90002 0x6c380801f0e1a)) (q (w 0x5400b870f0e16 0xc241aa84de8037 0x1c1419a801b003f 0x66438a40218002) (w 0x5401080870e0e 0x74224402180b6 0x1c14143846b064e 0x1c340d587070002))) (q (q (w 0x1c3c00d805b0042 0x2e200bc015002e 0x5400b801b83be 0x8dc381401580b6) (w 0x1c142dd870d1386 0x16dc38a80150002 0x220c4d888fa802f 0x16ec3868559063a)) (q (w 0x1c0400b870f0a1e 0x16dc21787150b7e 0x16c00a80010e0a 0x103c02140178e16) (w 0x4382805b002e 0xc24012401d8e16 0x5421982cf153e 0x1c1402d80170086)))) (q (q (q (w 0x66a010c70b0002 0x1fc1ea8079090a 0x13428785c514ae 0xc2405382cf153e) (w 0x1c2400d801d0e1e 0x5c0218433002a 0x1c2c000870500b6 0xc42012c0210e1a)) (q (w 0x59425582e3070e 0x10cc18480a7009a 0x9438a80210e1a 0x3a4381827b075a) (w 0x5400d870f00d6 0x1c1438580430032 0x16c00b87090002 0x1dc0e2401d803a))) (q (q (w 0x10c00e80250e2a 0x5c38580010e0a 0xa1c52a401d80b6 0x10cc184801d03f6) (w 0x5c38480430036 0x16c00087050e16 0x2f64576854e802f 0xfcc24885c50a12)) (q (w 0x1c1c38a825d0006 0x18c00d840f010e 0x16c00a80010e1e 0x21c4383401d802e) (w 0xc542d28429085a 0x13ec27b80ab0912 0x48c4418559063a 0x31438081130e1a))))))))) (q (q (q (q (q (q (q (q (w 0x1c1438485b70e2a 0x7428780170002 0x7a010c01500b6 0x5c00087050a36) (w 0x5400e81810e0e 0x7e02d80210036 0x7c3868ab10c91 0x7400b805b0036)) (q (w 0xd400d40258042 0x840c087070612 0x1c1400a805b003a 0x441b940358002) (w 0x25c4ba819f02ce 0x2ac459b8aeb006a 0x64400f870d0246 0x9438081fb028a))) (q (q (w 0x143c010801b009a 0x400a8017003a 0x3b4063400180b6 0xa94091836a8023) (w 0x71c02a862a802b 0x22c05982e50c8a 0x20a4118831f0402 0x158c0918b530aca)) (q (w 0x5e152851302b2 0xc24219851b06b9 0xc14271401d8002 0x7e000810f0612) (w 0x3843f283c105b9 0x1c0a010c2a504a6 0x2d4386802106fe 0x43c01485bb0e16)))) (q (q (q (w 0x7c38285b70e2a 0x8600080190e12 0xa9414c80ab01cd 0x25a40e140258ab2) (w 0x1c2c08881ed04a6 0x1c5438182a50e1e 0xd600c87090b6e 0xd4215802505dd)) (q (w 0x1c242db87150e06 0xb5201ac70f0032 0xb6c5c886750022 0x461e485590412) (w 0x8406e837f0069 0x1c4c00f8705021e 0x6438481e10002 0xb1420240218e26))) (q (q (w 0x1c14463802b085a 0x1e3a015c0010e26 0xde28785090b76 0x5c026c5110e05) (w 0x642be85bb0e1a 0x15600085b70e2a 0x14ec214840909bd 0x7a40558489062a)) (q (w 0x1564064831d07c2 0xcec2e0870d0672 0xa4c38785b70e2a 0x42898055006a) (w 0xac38981e10b76 0xd438040558042 0x1c2c0a385bf0052 0xac289871300aa))))) (q (q (q (q (w 0x1c4c00c87090042 0x1c42010c32b0033 0x184414540298032 0xae0008211048e) (w 0x1c3c0ea882f0e09 0x16b438587150056 0x43c123821109b2 0xae00085af0e1a)) (q (w 0x8ec01788430e05 0x149405f828b0e16 0xac2d7870d0c22 0x15dc459402b8002) (w 0xd62d7870d0922 0x250c26c82130371 0x185412840558002 0xaf43818293005e))) (q (q (w 0xac38781d5006a 0x16bc386801907fa 0xa402a870b0e12 0x24c400080210e26) (w 0x43c41740198052 0x62010c0010422 0x6cc3864029870a 0xa438480190b76)) (q (w 0x6a2014c703054a 0x11ac015c82304d2 0x18201ac0010032 0x55409f813d01f6) (w 0x7cc31181b502d6 0x7c08785bb05f6 0x65202ac001043e 0x11405d80b7068a)))) (q (q (q (w 0x295c14e8077094a 0x15438785bb0e1a 0x87c01a870b0856 0x64384801f0052) (w 0xa6000810f0442 0x1c3406c853b0659 0x252413f8065006b 0x6408785c5081e)) (q (w 0xd2022c001054a 0xa94022870f14ae 0x43c00c87110e06 0x2c201ac0010052) (w 0x2a7c02040458002 0xc2418282cf0866 0xe8c0d440418002 0x147406c8343071a))) (q (q (w 0xd7c2ac870d00ab 0x114387804101ba 0x87c38880cb0e16 0x640878029006a) (w 0x137404840298002 0x12241c2870b0856 0xa9400c857d0f4e 0xa9400c88730e12)) (q (w 0x144c5a68090806b 0xa9400c857d081e 0xb4c382405b806a 0x7419b82dd025a) (w 0x1e9c4a4870d0ac2 0x1c3c28781d31492 0xd4529870b00b6 0x174c3888703054a)))))) (q (q (q (q (q (w 0xd601480190b8a 0xc7c0458a750ce1 0x263c118822b0aca 0x16e09185131292) (w 0x52432c804f020d 0xaac4c486711236 0x4289812300b6 0xed44bf82ef009f)) (q (w 0x1714385846b06b6 0x103c2be8709059a 0x18638482cb0032 0x12340558b730e15) (w 0x8cc2d38a93045e 0x13dc244853f062a 0xc7427e88fb1732 0x17140918a570ab2))) (q (q (w 0x184387803705de 0x13e201bc0190e12 0xc6c091898f173e 0x186289870d0266) (w 0x134417b86530dd9 0x18e1ed8413019a 0x15bc26884410b25 0x18e289806307ba)) (q (w 0x19625484a10979 0x138c2c8840b09a5 0x84c10a82f1137a 0x188c022806500c6) (w 0xad4065870b00ee 0x103c03084db0a2e 0x401b8019000e 0x143c2ac835e80c3)))) (q (q (q (w 0x8b420c813480c7 0x12542e2807d0402 0x10740f180f280cb 0x14f454e834f16ca) (w 0x18c2e287a700ca 0x143c1af8561074a 0x16ac351880e80cb 0x34c1148225029a)) (q (w 0x3cc1a7807d07f2 0xd7c2b080650552 0x1c3400e8705074a 0x143c065870b00c6) (w 0x1c4401b80610e1e 0x17142e98029006a 0x87427140298032 0x642e9851d01b2))) (q (q (w 0x7da01ac001021e 0x55409e803f068a 0x408782fb03e6 0xdc0878054806f) (w 0x434013403f8002 0x66c2b486d30d02 0x24bc247848b131e 0x144c09181e50636)) (q (w 0x162c0e081ca804f 0x18618d829080ab 0x64a031c1a50031 0x1c0c183805d08d6) (w 0x103c182870f00c6 0x408780190e0a 0x18e031870a80cb 0x1c341e4835b00a5))))) (q (q (q (q (w 0xdc01f870f01ba 0xcec0318703060e 0x1c2400c870b00ca 0x1c4401487150b6e) (w 0x10438240658002 0xdc42b6816c8083 0x7bc2558a2507b6 0x1c3405a810b0e6a)) (q (w 0xbec305834b0b6a 0x1c24020833b021e 0x2cca035c0010b6e 0x157429f817b04de) (w 0x29ac09081a305ae 0x83a037c3cd03ae 0x2b9c5b6841f0afe 0xefc140805f08be))) (q (q (w 0xc6c0378053078a 0x16dc38484b307fa 0xcec06e870f0e2a 0x4e402b815680a7) (w 0x4840c484550dda 0x14ec1c68555065e 0x147406c80350686 0x1c3c06e80530e1a)) (q (w 0xcec08785d300d6 0x400c87150082 0xc6c43e81ea806b 0x183c06e870d0296) (w 0x1c0c1838037007e 0x194020833b006a 0xa438a85b70e12 0x5d201ac0010e22)))) (q (q (q (w 0x15ec15984f112ea 0xde41c7403f8246 0x92c35281c1163a 0x1b12020c50f100a) (w 0x122c2e384bf0906 0xfc1e3804107f2 0x1ec235897f0666 0x143c38a85b70e12)) (q (w 0x1641a28ac4807f 0x14ec1c882670dda 0x146c15f84df10a2 0x143c031803f0e1a) (w 0x1c1420783090e1e 0xa438580350ba6 0xfe00080190e22 0x1c242be80271825))) (q (q (w 0xdea013c7150b6e 0x4744b285830b3e 0x1061e4831b03ca 0xda45758a350299) (w 0x13c429e81c10236 0x11ac25b897f00aa 0x1c3c1e481630082 0xfc28981f9004e)) (q (w 0x1c2400c83fd0e16 0x1c4401487150b6e 0x2bc1e94027806a 0xd6418a84150f62) (w 0x5e448d804b0026 0x2bac382843303a6 0x1c542db87090246 0xc54161891a8027))))))) (q (q (q (q (q (q (w 0x52c07d87b11276 0x4c381860f038a 0x1c343908a9f0246 0x7416784330e1e) (w 0x174c382840f0612 0x1c32009c7150032 0x1c242da860b058e 0x22141bc8670803b)) (q (w 0x1a438181d3053e 0x263c2ab855d0b3e 0xc6c030813312ca 0x1c24289833b09d2) (w 0x743878c130b6e 0xd401380130a26 0x6438887150b6e 0x28c0fb40138052))) (q (q (w 0x7c382401d8002 0x8d409b8344803f 0x1c0411c836f00da 0x1762013c0010032) (w 0x169444f83a107ca 0x24ac01888eb06a2 0x9a41a287b30636 0xdbc055870d016a)) (q (w 0x9c2de8239013a 0x7c19d80190e02 0x7e00081e10e12 0x1c02013c01302b5) (w 0x11c01140298026 0x81c0068049007a 0x1922011c2b104b2 0x9c014870b0196)))) (q (q (q (w 0x2a7c01140318032 0xc24167843307e2 0x400c870500da 0x2e000800a8047) (w 0x46438780770305 0x1c0c12c85b90e2a 0x1c3428984b30016 0xc401180010b7a)) (q (w 0x4c00f80190052 0x1c3a005c711004e 0x4e380870d1492 0x4fa00fc4d50015) (w 0xc3c46d8a6d0b1e 0x6a42e184e309c2 0x174c08782470422 0x400585af0032))) (q (q (w 0xba410b81088047 0x412385c30352 0x133413487e4804f 0x1c2c1238211021e) (w 0x24c4000800b086a 0x2c16680230e02 0x3dc0e886ec8053 0x1c2c30e826101d2)) (q (w 0x64014801f14a6 0x16bc00940298016 0xa400c85c50016 0x4c498800a8027) (w 0xdc38140138e02 0xa6000800b048e 0x1c1401481e71261 0x4c494801f000e))))) (q (q (q (q (w 0x16b412240078016 0x2c49480210e0a 0xa601787028043 0xff415e83610e09) (w 0x2c2e080190ba6 0xb0401d40198002 0x75438a87030c12 0x8409185050032)) (q (w 0x7c49480070e1e 0x8a003c0130016 0x43c00e800d004e 0x2c108824702d6) (w 0xa421f400d8002 0x4005870b086a 0x16b447e8714803b 0x6418d8435001a))) (q (q (w 0x2c494870b0e1e 0x4c00f8007003a 0x1e00585b30e02 0x38c005c3ed10d5) (w 0x21c38a8a4b0e26 0xbec08780070e22 0x3bc0d7400d8002 0x21c38a82a503da)) (q (w 0x1c4438087070e1e 0x2762006c007001a 0x1eac2fc40138a12 0x124c4e982e506ea) (w 0x2294226826d0986 0xb644c68465115e 0x21c38a82a501de 0x15f438887010e0e)))) (q (q (q (w 0x210200cc00d000e 0x34387871503a6 0x1c0400c8007010e 0x38c015400d8e22) (w 0x1c183810f0e26 0x1c54000804d0002 0x1f2a00cc007010e 0xd9449a80d708ea)) (q (w 0x21ac0bf8b7d0026 0x14242e28bb704ea 0x138407e85bb0e1a 0x1c1c071886b0a76) (w 0x1c04387150e26 0x402685270afa 0x224c06b84748027 0x21ac1da848d031e))) (q (q (w 0x38c38280a90a8a 0x1c38985c50e0e 0x21c38a8013009a 0x1c0400c857d000e) (w 0x80c3fe40138002 0x32419f80199356 0x1514287825f0246 0x1740038264803b)) (q (w 0x4387810f060a 0x7c14981a8803f 0x1c3200fc001021e 0x1c1406e802d0022) (w 0x1c543808307003e 0x1c24009870f010e 0x4003800d0e06 0x8600384268023)))))) (q (q (q (q (q (w 0x1a5c4d582030c55 0xe42d283250806 0x32447d84f70926 0x143c2ac8123063a) (w 0x1c5419d802105de 0x1c0438480130e1e 0x8e0038707010e 0x1c14010801d05dd)) (q (w 0x1c1c38780110046 0x1c04387150026 0x1c4400687090e02 0x1c54529801a801b) (w 0x3400380870e02 0xbdc16840118e22 0x1743d488be8027 0x118c381810f060e))) (q (q (w 0x7600080070e0e 0x100443580130e19 0x118c1f9801d0a12 0x1c1400184ff0036) (w 0x1c1c043871500ce 0xc1c00f4003800e 0x1c14001870f0302 0x1c1c38a870300ce)) (q (w 0x1c040068007010e 0xe38880010022 0x1c38381df09a9 0x460038706801b) (w 0x1c0a006c00d0005 0xc19d800f0766 0x19c26a400d801a 0x3438280030e02)))) (q (q (q (w 0xc49880070e0e 0x1c5455881de801b 0x24a42d885ad0e12 0xe00680030022) (w 0xba006c001072d 0x4183400f8002 0x6e00081a88027 0x91a00ec0010409)) (q (w 0x4087401f8002 0x8e00082388043 0x1c3a000c00106dd 0x1c12006c713001a) (w 0x1c4400a842f002e 0x15cc0a385b10e06 0x1c4c00180070e16 0x36006801103be))) (q (q (w 0x1c4c003830d0ae5 0x224c56b400d801a 0x2c236845b0f42 0x25242b2856304fe) (w 0x1c04387150b8a 0x560a98a1e8017 0x1c5401082a50015 0xbec2d88711010e)) (q (w 0x2e008800d000e 0x4fc0a989c71115 0x4c31181f302aa 0x21c38a800b0e06) (w 0x13a400385b10e22 0x3438582fb0042 0x2b1c00e400b8006 0x24388861d003e))))) (q (q (q (q (w 0xbec385800b0e12 0x4400180070042 0x16a4100814e8017 0x20a4111823304fe) (w 0x17140918b53054a 0x25fc1dc40178a12 0x21ac1da8925023e 0xfbc22986ed1092)) (q (w 0x242438284cf0776 0x171403b8237094a 0x142400380870e2a 0x1c2c31185b10e22) (w 0x16c22d83b4804f 0x16a41008aed031a 0xa62e281230456 0xbc402881bb0299))) (q (q (w 0x208c1da8269009e 0xa74154807702a6 0x9c21787050052 0x171400b87030c46) (w 0x1c4404385090e2a 0x3400384170b62 0xc38581230022 0x1c00a40178016)) (q (w 0x16b400787030e2a 0x560048711087e 0x9e285831b16a5 0x9c381800f0089) (w 0x543e885ad0e2a 0x5c38480090e22 0x44001800b0e16 0xffc00d400b801a)))) (q (q (q (w 0x2e005870e801b 0x44a00ac0030e15 0x1c342d787110012 0x2600a800b0022) (w 0x1c02005c1bf0805 0x2c14740098012 0x13dc223839b0b4a 0x143c2ac831d07c2)) (q (w 0x1c3439080248017 0x242be8703085e 0x100200bc015000a 0xbe4365858517ea) (w 0x49c4028633078a 0x15442d085cb0632 0xa940e787b7173a 0x1c14381855905b6))) (q (q (w 0x5c0728015000a 0x44004857d0e26 0x1619585bb0e1a 0x1c8400483ed09f9) (w 0x1418280210afa 0xcac004870d0ab2 0x1d40f88940802f 0x54c411826905d6)) (q (w 0x4c52b829d00ee 0x156452689030e06 0xc00380e50e1a 0x5c00480050afa) (w 0x162dd85b10e22 0x169c18a89ad045d 0x4e25284f709f6 0x4a00bc2a510c5)))))))) (q (q (q (q (w 0x1c140918559085e 0x54002850f0e1a 0x4a400c40138012 0x48c2ac80c90016) (w 0x4c008850f0e1a 0x1400484170006 0x1d72001c32b0b76 0x541fb80070086)) (q (w 0x184c1bb40058006 0x7c2e184e30036 0x1d743b983050872 0x32005c021000e) (w 0x1c441828021003e 0xc3848705011a 0x15f400a80050016 0xfdc00840058012))) (q (q (w 0xca005c003002a 0x3c2e1400d8186 0x29243a7800f8c42 0x1564282800d0b8a) (w 0x13bc21c852b0246 0x36003875d0ee6 0x140068017032d 0xc0058009002a)) (q (w 0x2e0058710800b 0x10e4295800f0e05 0x1c1400280150016 0x84400f801c800b) (w 0xcec00380210016 0x24f4494400d800a 0x14006800b0e12 0x1c52001c0090006)))) (q (q (w 0xc3888007010e 0xe38080031262 0x239438440058b7e 0x440028196800f) (w 0x404980068013 0x8c0048011000a 0x69c38840018006 0x400185bd0e1a)) (q (w 0x16cc00180c50022 0x6 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h58 h59 h64 h76 h78 h79 h114 h122 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u14 := (R (R (R Z3918 u12 12) u76 76) u78 78)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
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
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2614025 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z1248 57),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3291⟩,⟨Z404,(R u14 Z1516 14),Z2369,Z3559⟩,⟨Z897,(R (R Z1735 u33 33) u50 50),Z2652,(R (R Z3924 u12 12) u76 76)⟩,⟨(R u21 Z1086 21),(R u37 Z1913 37),Z2863,Z4131⟩⟩,⟨⟨(R u65 Z62 65),Z1341,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3309⟩,⟨Z479,Z1557,(R u79 Z2412 79),Z3661⟩,⟨Z944,Z1782,Z2680,Z4025⟩,⟨(R u21 Z1143 21),(R u37 Z1972 37),(R u57 Z2924 57),Z4167⟩⟩,⟨⟨(R u65 Z118 65),Z1429,Z2276,Z3384⟩,⟨(R (R Z644 u5 5) u15 15),(R u79 Z1589 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3767⟩,⟨Z989,Z1822,Z2769,Z4055⟩,⟨Z1189,Z2019,Z3052,Z1189⟩⟩,⟨⟨(R Z189 u76 76),(R u21 Z1467 21),Z2340,Z3498⟩,⟨(R (R u14 Z696 14) u142 142),Z1633,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3866⟩,⟨(R u21 Z1046 21),Z1870,Z2815,Z4105⟩,⟨Z1214,Z2048,Z3198,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2154,Z3297⟩,⟨(R u1 Z417 1),(R u14 Z1520 14),Z2382,Z3612⟩,⟨Z920,(R u114 Z1752 114),Z2656,(R (R Z3930 u12 12) u76 76)⟩,⟨(R u85 Z1106 85),(R u101 Z1934 101),(R (R Z2884 u64 64) u184 184),Z4138⟩⟩,⟨⟨(R u65 Z68 65),Z1358,(R Z2218 u105 105),Z3318⟩,⟨(R (R Z507 u76 76) u78 78),Z1566,(R u79 Z2417 79),Z3668⟩,⟨Z956,(R Z1791 u33 33),(R u114 Z2686 114),Z4033⟩,⟨(R u85 Z1157 85),(R u101 Z1986 101),(R u57 Z2928 57),(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1438,(R u37 Z2290 37),Z3427⟩,⟨(R u14 Z672 14),(R u79 Z1598 79),Z2474,Z3794⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R Z1840 u44 44) u164 164),(R u114 Z2791 114),Z4063⟩,⟨Z1194,Z2028,(R u57 Z3112 57),Z1194⟩⟩,⟨⟨(R u79 Z334 79),Z1500,(R u14 Z2344 14),Z3505⟩,⟨Z777,Z1647,Z2594,Z3871⟩,⟨(R u85 Z1062 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2830 u53 53),Z4112⟩,⟨Z1219,Z2054,(R (R Z3207 u122 122) u125 125),Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1325,(R (R Z2167 u105 105) u122 122),Z3301⟩,⟨(R u65 Z443 65),Z1537,Z2388,Z3639⟩,⟨(R u114 Z925 114),(R u114 Z1758 114),Z2666,(R (R Z3937 u12 12) u76 76)⟩,⟨(R u85 Z1110 85),(R u101 Z1939 101),Z2901,Z4151⟩⟩,⟨⟨Z88,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2257,Z3322⟩,⟨(R (R Z533 u12 12) u15 15),(R Z1579 u15 15),(R u79 Z2428 79),Z3746⟩,⟨Z967,Z1800,Z2690,Z4043⟩,⟨(R u85 Z1167 85),(R u101 Z1996 101),(R u123 (R u121 Z3028 121) 123),(R u85 Z1167 85)⟩⟩,⟨⟨Z160,(R Z1446 u76 76),(R (R Z2325 u105 105) u125 125),Z3470⟩,⟨(R u14 Z681 14),Z1614,Z2485,Z3817⟩,⟨Z1026,Z1850,(R u114 Z2796 114),Z4069⟩,⟨Z1199,Z2033,(R Z3129 u53 53),Z1199⟩⟩,⟨⟨Z370,(R u14 Z1506 14),(R u14 Z2348 14),Z3521⟩,⟨Z797,Z1656,Z2610,Z3902⟩,⟨(R u21 Z1077 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2839,Z4120⟩,⟨Z1225,Z2060,Z3225,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1337 u89 89) u122 122),Z2183,Z3305⟩,⟨Z469,(R Z1547 u78 78),(R Z2404 u15 15),Z3645⟩,⟨Z936,Z1771,(R u114 Z2675 114),Z4018⟩,⟨(R u21 Z1133 21),(R u37 Z1961 37),Z2909,Z4163⟩⟩,⟨⟨(R u1 Z103 1),Z1422,Z2266,Z3328⟩,⟨(R u79 Z555 79),Z1584,Z2444,Z3755⟩,⟨Z972,(R Z1817 u97 97),Z2698,Z4049⟩,⟨Z1180,Z2009,(R u123 (R u121 Z3038 121) 123),Z1180⟩⟩,⟨⟨Z174,(R u21 Z1456 21),(R u14 Z2333 14),Z3491⟩,⟨(R u14 Z687 14),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u114 Z2579 114),Z3824⟩,⟨Z1039,Z1866,Z2811,Z4077⟩,⟨Z1203,Z2043,(R (R (R Z3180 u58 58) u64 64) u190 190),Z1203⟩⟩,⟨⟨(R Z377 u136 136),(R u14 Z1512 14),Z2358,Z3545⟩,⟨(R u79 Z813 79),Z1723,(R (R Z2618 u59 59) u179 179),Z3915⟩,⟨(R u21 Z1081 21),(R u37 Z1908 37),Z2852,Z4124⟩,⟨Z1231,(R u57 Z2076 57),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1231⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z1251 57),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3292⟩,⟨Z405,(R u14 Z1517 14),Z2372,Z3560⟩,⟨Z900,(R (R Z1737 u33 33) u50 50),Z2653,(R (R Z3925 u12 12) u76 76)⟩,⟨(R Z1102 u150 150),(R Z1931 u166 166),Z2869,Z4132⟩⟩,⟨⟨(R u65 Z63 65),Z1352,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3310⟩,⟨Z495,Z1558,Z2413,Z3663⟩,⟨Z945,Z1785,Z2683,Z4027⟩,⟨(R u21 Z1144 21),(R u37 Z1974 37),(R u57 Z2925 57),(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1431,(R u37 Z2278 37),Z3385⟩,⟨(R u79 Z657 79),(R u79 Z1591 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3769⟩,⟨Z990,Z1825,(R (R Z2776 u50 50) u53 53),Z4056⟩,⟨Z1191,Z2022,(R Z3104 u122 122),Z1191⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z1470 u157 157),Z2341,Z3500⟩,⟨(R u79 Z751 79),Z1637,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3867⟩,⟨(R u21 Z1050 21),(R u37 Z1873 37),Z2823,Z4107⟩,⟨Z1215,Z2049,Z3204,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2158,Z3298⟩,⟨(R u1 Z420 1),Z1527,Z2383,Z3613⟩,⟨(R u114 Z922 114),Z1753,Z2657,(R (R Z3931 u12 12) u76 76)⟩,⟨(R u85 Z1107 85),(R u101 Z1936 101),(R (R Z2885 u64 64) u184 184),Z4139⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2250,Z3319⟩,⟨Z512,Z1571,(R u79 Z2418 79),Z3670⟩,⟨(R Z957 u17 17),Z1796,(R u114 Z2687 114),Z4034⟩,⟨(R u85 Z1158 85),(R u101 Z1987 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u85 Z1158 85)⟩⟩,⟨⟨Z141,(R Z1441 u76 76),(R u37 Z2296 37),Z3430⟩,⟨(R u14 Z674 14),(R u79 Z1599 79),Z2482,Z3810⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R Z1842 u44 44) u164 164),(R u114 Z2792 114),Z4064⟩,⟨Z1195,Z2029,(R u57 Z3117 57),Z1195⟩⟩,⟨⟨(R u79 Z335 79),Z1501,(R u14 Z2345 14),Z3506⟩,⟨(R u14 Z791 14),Z1653,Z2600,Z3872⟩,⟨(R u85 Z1066 85),(R u101 Z1889 101),(R Z2832 u53 53),Z4113⟩,⟨Z1221,Z2055,(R (R Z3209 u122 122) u125 125),Z1221⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1326,(R (R Z2168 u105 105) u122 122),Z3302⟩,⟨Z459,Z1539,Z2390,Z3641⟩,⟨(R u114 Z927 114),(R Z1760 u97 97),Z2667,(R (R Z3938 u12 12) u76 76)⟩,⟨(R u85 Z1111 85),Z1958,Z2906,Z4152⟩⟩,⟨⟨(R u1 Z90 1),(R u123 Z1376 123),Z2260,Z3323⟩,⟨(R (R Z534 u12 12) u15 15),Z1580,Z2435,Z3752⟩,⟨Z968,Z1801,Z2691,Z4046⟩,⟨(R u85 Z1168 85),(R u101 Z1997 101),(R u123 (R u121 Z3029 121) 123),(R u85 Z1168 85)⟩⟩,⟨⟨(R Z162 u12 12),Z1447,Z2329,Z3471⟩,⟨(R u14 Z682 14),Z1620,Z2486,Z3820⟩,⟨Z1032,Z1851,(R u114 Z2797 114),Z4070⟩,⟨Z1200,Z2034,Z3158,Z1200⟩⟩,⟨⟨Z371,Z1507,(R u14 Z2349 14),Z3522⟩,⟨(R (R Z802 u12 12) u15 15),Z1657,Z2613,Z3903⟩,⟨(R u21 Z1078 21),Z1905,Z2840,Z4121⟩,⟨Z1226,(R u57 Z2067 57),Z3227,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1338 u89 89) u122 122),Z2185,Z3306⟩,⟨(R u14 Z476 14),(R Z1550 u78 78),(R Z2406 u15 15),Z3647⟩,⟨Z941,Z1773,(R u114 Z2676 114),Z4019⟩,⟨(R u21 Z1140 21),(R u37 Z1969 37),Z2910,Z4164⟩⟩,⟨⟨(R u1 Z104 1),Z1424,(R Z2271 u76 76),Z3351⟩,⟨(R u79 Z556 79),(R u79 Z1585 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3756⟩,⟨Z980,Z1818,Z2753,Z4050⟩,⟨Z1182,Z2011,(R u123 (R u121 Z3039 121) 123),Z1182⟩⟩,⟨⟨Z177,(R u21 Z1458 21),Z2335,Z3493⟩,⟨(R u14 Z690 14),(R (R Z1630 u64 64) u160 160),(R u114 Z2580 114),Z3825⟩,⟨Z1040,Z1867,Z2812,Z4078⟩,⟨Z1205,Z2044,(R (R (R Z3181 u58 58) u64 64) u190 190),Z1205⟩⟩,⟨⟨Z400,Z1513,Z2361,Z3546⟩,⟨Z823,Z1725,(R (R Z2619 u59 59) u179 179),Z3917⟩,⟨(R u21 Z1082 21),(R u37 Z1910 37),(R Z2855 u117 117),Z4126⟩,⟨(R u57 Z1239 57),(R u57 Z2080 57),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1256 u17 17),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3293⟩,⟨(R u1 Z408 1),Z1518,(R Z2377 u78 78),Z3608⟩,⟨(R (R Z906 u17 17) u50 50),Z1749,Z2654,(R (R Z3928 u12 12) u76 76)⟩,⟨(R u85 Z1103 85),(R u101 Z1932 101),(R (R Z2880 u64 64) u184 184),Z4134⟩⟩,⟨⟨(R u65 Z64 65),Z1353,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3315⟩,⟨Z505,Z1560,(R u79 Z2415 79),Z3665⟩,⟨Z946,(R Z1787 u33 33),(R u114 Z2684 114),Z4030⟩,⟨(R Z1154 u151 151),(R Z1983 u167 167),(R u57 Z2926 57),(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z127 65),Z1433,(R u37 Z2284 37),Z3424⟩,⟨(R u79 Z660 79),(R u79 Z1595 79),Z2462,Z3773⟩,⟨Z992,Z1831,(R (R Z2778 u50 50) u53 53),Z4058⟩,⟨Z1192,Z2023,(R u57 Z3106 57),Z1192⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u85 Z1475 85),(R u14 Z2342 14),Z3501⟩,⟨(R u79 Z774 79),Z1643,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3868⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1875 37),Z2824,Z4110⟩,⟨Z1216,Z2050,(R (R Z3205 u122 122) u125 125),Z1216⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2164 u105 105) u122 122),Z3299⟩,⟨(R Z429 u137 137),Z1530,Z2385,Z3632⟩,⟨Z923,(R u114 Z1754 114),Z2664,(R (R Z3933 u12 12) u76 76)⟩,⟨(R u85 Z1108 85),(R u101 Z1937 101),Z2889,Z4140⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2251,Z3320⟩,⟨Z528,(R Z1574 u15 15),(R u79 Z2424 79),Z3689⟩,⟨(R Z959 u17 17),Z1797,(R u114 Z2688 114),Z4035⟩,⟨(R u85 Z1159 85),(R u101 Z1988 101),(R u123 (R u121 Z3026 121) 123),(R u85 Z1159 85)⟩⟩,⟨⟨Z151,(R Z1444 u76 76),(R Z2299 u173 173),Z3445⟩,⟨(R u14 Z677 14),Z1606,Z2483,Z3813⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R Z1843 u44 44) u164 164),Z2793,Z4067⟩,⟨Z1196,Z2030,(R u57 Z3118 57),Z1196⟩⟩,⟨⟨Z336,(R u14 Z1503 14),Z2346,Z3517⟩,⟨(R u14 Z792 14),Z1654,Z2606,(R (R Z3895 u12 12) u76 76)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1891 101),Z2837,Z4115⟩,⟨Z1222,Z2056,(R Z3210 u122 122),Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1328,(R Z2169 u122 122),Z3303⟩,⟨(R u14 Z465 14),Z1541,Z2394,Z3642⟩,⟨(R u114 Z929 114),Z1765,(R Z2670 u50 50),(R (R Z3939 u12 12) u76 76)⟩,⟨(R u21 Z1130 21),(R u37 Z1959 37),Z2907,Z4153⟩⟩,⟨⟨(R u1 Z92 1),(R Z1388 u89 89),Z2261,Z3325⟩,⟨(R u79 Z550 79),(R u79 Z1582 79),Z2437,Z3753⟩,⟨Z969,Z1809,Z2692,Z4047⟩,⟨(R u85 Z1170 85),(R u101 Z1998 101),(R u123 (R u121 Z3036 121) 123),(R u85 Z1170 85)⟩⟩,⟨⟨(R Z163 u12 12),(R u21 Z1449 21),Z2330,Z3488⟩,⟨(R u14 Z683 14),(R (R Z1627 u28 28) u160 160),Z2487,Z3821⟩,⟨Z1037,Z1862,(R Z2803 u117 117),Z4072⟩,⟨Z1201,Z2035,Z3178,Z1201⟩⟩,⟨⟨(R Z375 u136 136),(R u14 Z1510 14),Z2350,Z3524⟩,⟨(R u79 Z811 79),Z1658,(R (R Z2615 u59 59) u179 179),Z3907⟩,⟨(R u21 Z1079 21),(R u37 Z1906 37),Z2841,Z4122⟩,⟨Z1228,(R u57 Z2070 57),Z3231,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1339 u89 89) u122 122),Z2188,Z3307⟩,⟨(R u14 Z477 14),Z1553,Z2409,Z3649⟩,⟨Z942,Z1774,(R u114 Z2677 114),Z4022⟩,⟨(R u21 Z1141 21),(R u37 Z1970 37),Z2911,Z4165⟩⟩,⟨⟨(R u65 Z116 65),Z1425,(R Z2273 u76 76),Z3352⟩,⟨(R u79 Z557 79),(R u79 Z1587 79),(R (R Z2457 u44 44) u176 176),Z3757⟩,⟨(R Z983 u81 81),Z1819,Z2767,Z4053⟩,⟨Z1187,Z2016,(R u123 (R u121 Z3040 121) 123),Z1187⟩⟩,⟨⟨Z186,(R u21 Z1461 21),(R u14 Z2336 14),Z3495⟩,⟨(R (R u14 Z692 14) u142 142),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u114 Z2586 114),Z3854⟩,⟨Z1041,Z1868,Z2813,Z4103⟩,⟨Z1206,Z2045,(R (R Z3183 u58 58) u190 190),Z1206⟩⟩,⟨⟨Z401,(R u14 Z1514 14),Z2366,Z3547⟩,⟨Z883,Z1727,(R Z2643 u113 113),(R (R Z3922 u12 12) u76 76)⟩,⟨(R u21 Z1083 21),(R u37 Z1911 37),Z2859,Z4129⟩,⟨(R u57 Z1242 57),Z2117,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1288,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3294⟩,⟨(R u1 Z414 1),(R u14 Z1519 14),(R Z2379 u78 78),Z3610⟩,⟨(R (R Z908 u17 17) u50 50),(R u114 Z1750 114),Z2655,(R (R Z3929 u12 12) u76 76)⟩,⟨(R u85 Z1104 85),(R u101 Z1933 101),(R (R Z2881 u64 64) u184 184),Z4137⟩⟩,⟨⟨(R u65 Z65 65),Z1355,Z2205,Z3317⟩,⟨(R (R Z506 u76 76) u78 78),Z1562,Z2416,Z3666⟩,⟨Z954,(R Z1788 u33 33),(R u114 Z2685 114),Z4031⟩,⟨(R u85 Z1156 85),(R u101 Z1985 101),(R u57 Z2927 57),(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1435,(R u37 Z2287 37),Z3425⟩,⟨(R (R Z669 u69 69) u78 78),(R u79 Z1596 79),Z2472,Z3774⟩,⟨Z995,(R (R Z1839 u44 44) u164 164),(R u114 Z2790 114),Z4061⟩,⟨Z1193,Z2025,(R u57 Z3111 57),Z1193⟩⟩,⟨⟨(R u79 Z331 79),(R u85 Z1481 85),Z2343,Z3503⟩,⟨(R u79 Z775 79),Z1644,(R (R u114 Z2593 114) u122 122),Z3870⟩,⟨(R u85 Z1060 85),(R u37 Z1879 37),(R Z2829 u53 53),Z4111⟩,⟨Z1217,Z2051,(R (R Z3206 u122 122) u125 125),Z1217⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2166 u105 105) u122 122),Z3300⟩,⟨(R u65 Z434 65),Z1533,Z2387,Z3635⟩,⟨(R u114 Z924 114),(R u114 Z1755 114),Z2665,(R (R Z3936 u12 12) u76 76)⟩,⟨(R u85 Z1109 85),(R u101 Z1938 101),Z2900,Z4150⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2254,Z3321⟩,⟨Z532,(R Z1577 u15 15),(R u79 Z2426 79),Z3690⟩,⟨(R Z962 u17 17),Z1798,(R u114 Z2689 114),Z4038⟩,⟨(R u85 Z1166 85),(R u101 Z1995 101),(R u123 (R u121 Z3027 121) 123),(R u85 Z1166 85)⟩⟩,⟨⟨Z157,(R Z1445 u76 76),(R u101 Z2304 101),Z3446⟩,⟨(R u14 Z678 14),Z1608,Z2484,Z3816⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R Z1844 u44 44) u164 164),Z2794,Z4068⟩,⟨Z1197,Z2031,(R u57 Z3124 57),Z1197⟩⟩,⟨⟨Z353,Z1504,(R u14 Z2347 14),Z3519⟩,⟨(R u14 Z793 14),Z1655,Z2607,Z3900⟩,⟨Z1076,(R u101 Z1895 101),Z2838,Z4117⟩,⟨Z1223,Z2057,Z3211,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1336 u89 89) u122 122),Z2170,Z3304⟩,⟨(R u14 Z466 14),Z1544,Z2399,Z3644⟩,⟨(R Z930 u81 81),Z1770,(R u114 Z2674 114),Z4017⟩,⟨(R u21 Z1131 21),(R u37 Z1960 37),Z2908,Z4162⟩⟩,⟨⟨(R u1 Z102 1),Z1421,Z2263,Z3327⟩,⟨(R u79 Z551 79),Z1583,Z2439,Z3754⟩,⟨Z970,(R Z1814 u97 97),Z2693,Z4048⟩,⟨(R u85 Z1171 85),(R u101 Z2000 101),(R u123 (R u121 Z3037 121) 123),(R u85 Z1171 85)⟩⟩,⟨⟨Z173,(R u21 Z1452 21),Z2332,Z3489⟩,⟨(R u14 Z684 14),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3823⟩,⟨Z1038,Z1865,Z2806,Z4075⟩,⟨Z1202,Z2042,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1202⟩⟩,⟨⟨(R Z376 u136 136),Z1511,Z2356,Z3525⟩,⟨(R u79 Z812 79),Z1712,(R (R Z2616 u59 59) u179 179),Z3908⟩,⟨(R u21 Z1080 21),(R u37 Z1907 37),Z2842,Z4123⟩,⟨Z1230,(R u57 Z2074 57),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1230⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1340 u122 122),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3308⟩,⟨(R u14 Z478 14),Z1554,Z2411,Z3651⟩,⟨Z943,Z1775,Z2679,Z4024⟩,⟨(R u21 Z1142 21),(R u37 Z1971 37),(R u57 Z2923 57),Z4166⟩⟩,⟨⟨(R u65 Z117 65),Z1427,(R Z2274 u76 76),Z3359⟩,⟨(R Z562 u76 76),Z1588,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3765⟩,⟨(R Z988 u81 81),Z1821,Z2768,Z4054⟩,⟨Z1188,Z2017,(R u123 (R u121 Z3041 121) 123),Z1188⟩⟩,⟨⟨(R Z188 u76 76),(R u21 Z1462 21),(R u14 Z2339 14),Z3496⟩,⟨(R (R u14 Z695 14) u142 142),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3865⟩,⟨(R u21 Z1044 21),Z1869,Z2814,Z4104⟩,⟨Z1213,Z2046,(R (R (R Z3184 u58 58) u64 64) u190 190),Z1213⟩⟩,⟨⟨Z403,Z1515,Z2367,Z3550⟩,⟨Z894,Z1730,Z2647,(R (R Z3923 u12 12) u76 76)⟩,⟨(R u21 Z1085 21),(R u37 Z1912 37),Z2862,Z4130⟩,⟨(R u57 Z1245 57),Z2135,(R Z3261 u125 125),(R u57 Z1245 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
