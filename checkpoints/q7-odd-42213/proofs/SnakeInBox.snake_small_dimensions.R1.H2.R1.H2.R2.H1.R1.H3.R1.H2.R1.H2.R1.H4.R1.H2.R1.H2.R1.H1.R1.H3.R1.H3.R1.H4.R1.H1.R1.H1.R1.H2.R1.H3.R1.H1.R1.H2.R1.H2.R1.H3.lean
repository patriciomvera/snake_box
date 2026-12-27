import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2684215 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 8389533805) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 53330676293661) (lf 3441021) (lf 53330676293661) (lf 53330676293661)) (node (lf 101716973740181) (lf 14362673192) (lf 101716973740181) (lf 101716973740181)) (lf 1794243)) (node (node (lf 11208302727) (lf 17181909224) (lf 11208302727) (lf 11208302727)) (node (lf 99517145063557) (lf 1884184) (lf 99517145063557) (lf 99517145063557)) (node (lf 136902151184565) (lf 1491011) (lf 136902151184565) (lf 136902151184565)) (lf 1794259)) (node (node (lf 12013707411) (lf 141303956119745) (lf 12013707411) (lf 12013707411)) (node (lf 101716705222823) (lf 12215107614) (lf 101716705222823) (lf 101716705222823)) (node (lf 1564735) (lf 1753283) (lf 1564735) (lf 1564735)) (lf 68725987057693)) (node (node (lf 100615985488007) (lf 3522869) (lf 100615985488007) (lf 100615985488007)) (node (lf 62125695688745) (lf 1753123) (lf 62125695688745) (lf 62125695688745)) (node (lf 1679557) (lf 1925350) (lf 1679557) (lf 1679557)) (lf 1044962122311188646))) (node (node (node (lf 1597575) (lf 132507192058063) (lf 1597575) (lf 1597575)) (node (lf 123705863938193) (lf 3539327) (lf 123705863938193) (lf 123705863938193)) (node (lf 846776247694688404) (lf 16644374568) (lf 846776247694688404) (lf 846776247694688404)) (lf 16040714439)) (node (node (lf 22541666164743) (lf 16980598971) (lf 22541666164743) (lf 22541666164743)) (node (lf 100617059377319) (lf 10940022812) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819341499) (lf 1884342) (lf 12819341499) (lf 12819341499)) (lf 1720516)) (node (node (lf 29138736029715) (lf 3449251) (lf 29138736029715) (lf 29138736029715)) (node (lf 1532077) (lf 15771877406) (lf 1532077) (lf 1532077)) (node (lf 106115691372703) (lf 2031811) (lf 106115691372703) (lf 106115691372703)) (lf 123710025162959)) (node (node (lf 10330320810210796666888) (lf 3522881) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 62125695639569) (lf 1884195) (lf 62125695639569) (lf 62125695639569)) (node (lf 15503843527) (lf 16108052592) (lf 15503843527) (lf 15503843527)) (lf 16175145191))) (node (node (node (lf 10000343173) (lf 13577312604388730732592) (lf 10000343173) (lf 10000343173)) (node (lf 1351843) (lf 14362476560) (lf 1351843) (lf 1351843)) (node (lf 828762948696850582) (lf 14362771508) (lf 828762948696850582) (lf 828762948696850582)) (lf 15101206735)) (node (node (lf 11342585993) (lf 208915598639164) (lf 11342585993) (lf 11342585993)) (node (lf 127005875298439) (lf 105563585773596) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738221977629) (lf 2031798) (lf 35738221977629) (lf 35738221977629)) (lf 1605780)) (node (node (lf 10537312389) (lf 3227943) (lf 10537312389) (lf 10537312389)) (node (lf 1532067) (lf 12080021539) (lf 1532067) (lf 1532067)) (node (lf 1441187619047702560) (lf 1925334) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 1843297)) (node (node (lf 1286173) (lf 3539301) (lf 1286173) (lf 1286173)) (node (lf 12148170899) (lf 16107462768) (lf 12148170899) (lf 12148170899)) (node (lf 127008023044231) (lf 138554572243056) (lf 127008023044231) (lf 127008023044231)) (lf 16712081641))) (node (node (node (lf 13221666949) (lf 1859763) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 1490968) (lf 1351717) (lf 1351717)) (node (lf 136901614297269) (lf 131953475846196) (lf 136901614297269) (lf 136901614297269)) (lf 16175079633)) (node (node (lf 7674638256168252850312) (lf 141304224751841) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 10920940892388331929636) (lf 15436316700) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 106115557187765) (lf 123158187999296) (lf 106115557187765) (lf 106115557187765)) (lf 122060220711062)) (node (node (lf 1237015) (lf 3244331) (lf 1237015) (lf 1237015)) (node (lf 3288719399) (lf 12885426211) (lf 3288719399) (lf 3288719399)) (node (lf 1630403) (lf 15436873824) (lf 1630403) (lf 1630403)) (lf 1603340847951675428)) (node (node (lf 53328528793625) (lf 3252619) (lf 53328528793625) (lf 53328528793625)) (node (lf 169328817643556) (lf 16912769148) (lf 169328817643556) (lf 169328817643556)) (lf 127556637982856) (lf 1958123)))) (node (node (node (node (lf 1335429) (lf 1080994218401956012) (lf 1335429) (lf 1335429)) (node (lf 35736342700049) (lf 3539325) (lf 35736342700049) (lf 35736342700049)) (node (lf 846777897163571364) (lf 123156577386536) (lf 846777897163571364) (lf 846777897163571364)) (lf 1053962173398220994)) (node (node (lf 13355786375) (lf 17181909176) (lf 13355786375) (lf 13355786375)) (node (lf 774711505958748292) (lf 1925144) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 136901614280873) (lf 1597622) (lf 136901614280873) (lf 136901614280873)) (lf 1728659)) (node (node (lf 14161191059) (lf 1157563658807279808) (lf 14161191059) (lf 14161191059)) (node (lf 101716168335497) (lf 14362591262) (lf 101716168335497) (lf 101716168335497)) (node (lf 4362592287) (lf 1884355) (lf 4362592287) (lf 4362592287)) (lf 6510338079)) (node (node (lf 118208171532423) (lf 3375425) (lf 118208171532423) (lf 118208171532423)) (node (lf 62125695672361) (lf 1753251) (lf 62125695672361) (lf 62125695672361)) (node (lf 13758931077) (lf 16108011632) (lf 13758931077) (lf 13758931077)) (lf 1071984270166769830))) (node (node (node (lf 1335443) (lf 1080995317913600174) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 92368640737296) (lf 1335331) (lf 1335331)) (node (lf 101717107859607) (lf 12215287860) (lf 101717107859607) (lf 101717107859607)) (lf 16040845519)) (node (node (lf 22541666164741) (lf 1135045110511911098) (lf 22541666164741) (lf 22541666164741)) (node (lf 100616656707719) (lf 92369446043676) (lf 100616656707719) (lf 100616656707719)) (node (lf 16845889723) (lf 1491051) (lf 16845889723) (lf 16845889723)) (lf 1720468)) (node (node (lf 29139004497941) (lf 3547567) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433763) (lf 16644292638) (lf 1433763) (lf 1433763)) (node (lf 105015911309471) (lf 16913031292) (lf 105015911309471) (lf 105015911309471)) (lf 122610245099679)) (node (node (lf 17044376608787) (lf 3547567) (lf 17044376608787) (lf 17044376608787)) (node (lf 62126769446929) (lf 1884323) (lf 62126769446929) (lf 62126769446929)) (node (lf 15503909063) (lf 2031851) (lf 15503909063) (lf 15503909063)) (lf 16712016103))) (node (node (node (lf 13221568645) (lf 141303419363537) (lf 13221568645) (lf 13221568645)) (node (lf 1368227) (lf 10603446296) (lf 1368227) (lf 1368227)) (node (lf 855784546461073558) (lf 123157382692916) (lf 855784546461073558) (lf 855784546461073558)) (lf 16174948559)) (node (node (lf 756683911430455428) (lf 139105000063164) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 6715398561535624495238) (lf 13087506460) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 68723839311925) (lf 16912924796) (lf 68723839311925) (lf 68723839311925)) (lf 122060220809414)) (node (node (lf 12147990677) (lf 3408169) (lf 12147990677) (lf 12147990677)) (node (lf 1925307) (lf 12080930868) (lf 1925307) (lf 1925307)) (node (lf 1441187619047604256) (lf 16107880560) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 123709957996704)) (node (node (lf 846764701413179532) (lf 3408241) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12282388627) (lf 2031651) (lf 12282388627) (lf 12282388627)) (node (lf 15637995717) (lf 16913465468) (lf 15637995717) (lf 15637995717)) (lf 136905372803241))) (node (node (node (lf 13221798021) (lf 1728691) (lf 13221798021) (lf 13221798021)) (node (lf 3020234789) (lf 12885426200) (lf 3020234789) (lf 3020234789)) (node (lf 136902151184567) (lf 16644472884) (lf 136902151184567) (lf 136902151184567)) (lf 15101206673)) (node (node (lf 7674638256168252833928) (lf 141304224751809) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 10920940888539839889416) (lf 16644276252) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 139100906021021) (lf 15772155968) (lf 139100906021021) (lf 139100906021021)) (lf 16846151899)) (node (node (lf 100615985488019) (lf 3391797) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702695) (lf 12886237248) (lf 11879702695) (lf 11879702695)) (node (lf 1728707) (lf 15772418144) (lf 1728707) (lf 1728707)) (lf 128108608413863)) (node (node (lf 53330676293663) (lf 3449251) (lf 53330676293663) (lf 53330676293663)) (node (lf 169328817643540) (lf 98967321215016) (lf 169328817643540) (lf 169328817643540)) (lf 127557309087880) (lf 1925347)))) (node (node (node (node (lf 1597573) (lf 1957999) (lf 1597573) (lf 1597573)) (node (lf 53330676293657) (lf 3359103) (lf 53330676293657) (lf 53330676293657)) (node (lf 846777897163571348) (lf 15436415016) (lf 846777897163571348) (lf 846777897163571348)) (lf 15906480325)) (node (node (lf 13356032135) (lf 16712007864) (lf 13356032135) (lf 13356032135)) (node (lf 1368103) (lf 2031640) (lf 1368103) (lf 1368103)) (node (lf 136902151184553) (lf 1753270) (lf 136902151184553) (lf 136902151184553)) (lf 14698602707)) (node (node (lf 7748434236364146507923) (lf 3227907) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 10994736881380318609442) (lf 123155906297886) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 106115691405495) (lf 1925315) (lf 106115691405495) (lf 106115691405495)) (lf 123710025195735)) (node (node (lf 118209782210711) (lf 3408193) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737416572945) (lf 15033172003) (lf 35737416572945) (lf 35737416572945)) (node (lf 1613957) (lf 2031846) (lf 1613957) (lf 1613957)) (lf 7584161833))) (node (node (node (lf 1597587) (lf 1974385) (lf 1597587) (lf 1597587)) (node (lf 303139) (lf 12214992912) (lf 303139) (lf 303139)) (node (lf 855785096552530086) (lf 105565196386356) (lf 855785096552530086) (lf 855785096552530086)) (lf 1712209)) (node (node (lf 22541666230281) (lf 2072701) (lf 22541666230281) (lf 22541666230281)) (node (lf 127005875314855) (lf 98966515908636) (lf 127005875314855) (lf 127005875314855)) (node (lf 1548349) (lf 1925302) (lf 1548349) (lf 1548349)) (lf 14094467220)) (node (node (lf 10537312403) (lf 3375385) (lf 10537312403) (lf 10537312403)) (node (lf 1532079) (lf 138549069316126) (lf 1532079) (lf 1532079)) (node (lf 864796144299262110) (lf 15034138720) (lf 864796144299262110) (lf 864796144299262110)) (lf 122609976598687)) (node (node (lf 32437673631771) (lf 3391845) (lf 32437673631771) (lf 32437673631771)) (node (lf 97318524493969) (lf 1925283) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430036103) (lf 16913358972) (lf 14430036103) (lf 14430036103)) (lf 136904835915945))) (node (node (node (lf 13221601413) (lf 2056419) (lf 13221601413) (lf 13221601413)) (node (lf 1466531) (lf 11274616856) (lf 1466531) (lf 1466531)) (node (lf 106115288719541) (lf 15436513332) (lf 106115288719541) (lf 106115288719541)) (lf 15101206733)) (node (node (lf 86321394720901) (lf 210014103650366) (lf 86321394720901) (lf 86321394720901)) (node (lf 8486285992611741450374) (lf 14362574876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 68723839311901) (lf 13087801408) (lf 68723839311901) (lf 68723839311901)) (lf 122060220809366)) (node (node (lf 12147925125) (lf 3424553) (lf 12147925125) (lf 12147925125)) (node (lf 1053944579064430754) (lf 1490979) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 1441187618913386528) (lf 2031830) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 1053968771877191842)) (node (node (lf 86441664369572614550798358) (lf 3441009) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 6863008549520194945170) (lf 2031779) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 13356277897) (lf 16712016041))) (node (node (node (lf 1105927) (lf 137454121795762) (lf 1105927) (lf 1105927)) (node (lf 3557105701) (lf 1753112) (lf 3557105701) (lf 3557105701)) (node (lf 136901614297257) (lf 138550545711156) (lf 136901614297257) (lf 136901614297257)) (lf 16174948497)) (node (node (lf 10134659219) (lf 141303956250849) (lf 10134659219) (lf 10134659219)) (node (lf 10920940892388331929608) (lf 138548935098396) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 106115557138605) (lf 131954281152576) (lf 106115557138605) (lf 106115557138605)) (lf 14967070875)) (node (node (lf 118208171532435) (lf 3424565) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226791) (lf 1597475) (lf 12819226791) (lf 12819226791)) (node (lf 1859779) (lf 16644833376) (lf 1859779) (lf 1859779)) (lf 1071984270166999238)) (node (node (lf 35736342732825) (lf 3391869) (lf 35736342732825) (lf 35736342732825)) (node (lf 169328347742228) (lf 12215189544) (lf 169328347742228) (lf 169328347742228)) (lf 127557309071496) (lf 2056427)))) (node (node (node (node (lf 1335431) (lf 7584210991) (lf 1335431) (lf 1335431)) (node (lf 123705863954577) (lf 3383707) (lf 123705863954577) (lf 123705863954577)) (node (lf 828761849185206420) (lf 15771959336) (lf 828761849185206420) (lf 828761849185206420)) (lf 14966989007)) (node (node (lf 1122313) (lf 16980599003) (lf 1122313) (lf 1122313)) (node (lf 1324083581831888902) (lf 10469269532) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 864792845495992488) (lf 15033876576) (lf 864792845495992488) (lf 864792845495992488)) (lf 14430134419)) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 1433773) (lf 15436333086) (lf 1433773) (lf 1433773)) (node (lf 106115691372719) (lf 16107724912) (lf 106115691372719) (lf 106115691372719)) (lf 123710025195679)) (node (node (lf 118209782145159) (lf 3440961) (lf 118209782145159) (lf 118209782145159)) (node (lf 62126769446953) (lf 15033720928) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430101703) (lf 16913318012) (lf 14430101703) (lf 14430101703)) (lf 136905372803303))) (node (node (node (lf 873787397950718084) (lf 13577312605488510992432) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 319523) (lf 105562780467216) (lf 319523) (lf 319523)) (node (lf 855785096552530070) (lf 13087703092) (lf 855785096552530070) (lf 855785096552530070)) (lf 62128917192721)) (node (node (lf 9731907719) (lf 208915598770236) (lf 9731907719) (lf 9731907719)) (node (lf 127004935774343) (lf 12215091228) (lf 127004935774343) (lf 127004935774343)) (node (lf 68723570860085) (lf 16107618416) (lf 68723570860085) (lf 68723570860085)) (lf 14094467220)) (node (node (lf 12147925139) (lf 3359007) (lf 12147925139) (lf 12147925139)) (node (lf 1925295) (lf 11274616867) (lf 1925295) (lf 1925295)) (node (lf 1441187619047702576) (lf 1884374) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1008928926708908190)) (node (node (lf 87421711769747) (lf 3457381) (lf 87421711769747) (lf 87421711769747)) (node (lf 12282405043) (lf 16107044899) (lf 12282405043) (lf 12282405043)) (node (lf 15503777927) (lf 16644964464) (lf 15503777927) (lf 15503777927)) (lf 15638257833))) (node (node (node (lf 11074183301) (lf 1859795) (lf 11074183301) (lf 11074183301)) (node (lf 1859747) (lf 12080021528) (lf 1859747) (lf 1859747)) (node (lf 101717107974313) (lf 15772057652) (lf 101717107974313) (lf 101717107974313)) (lf 16174948557)) (node (node (lf 96217938927759) (lf 141304224751857) (lf 96217938927759) (lf 96217938927759)) (node (lf 1384489) (lf 123155772080156) (lf 1384489) (lf 1384489)) (node (lf 68723570810909) (lf 14362869824) (lf 68723570810909) (lf 68723570810909)) (lf 118211594469526)) (node (node (lf 810733704834072708) (lf 3457321) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12684992677) (lf 1491107) (lf 12684992677) (lf 12684992677)) (node (lf 1614019) (lf 16913186940) (lf 1614019) (lf 1614019)) (lf 195720318353444)) (node (node (lf 35736342749209) (lf 3482023) (lf 35736342749209) (lf 35736342749209)) (node (lf 1482805) (lf 16912449571) (lf 1482805) (lf 1482805)) (lf 127557309087940) (lf 1941739))) (node (node (node (lf 10134560903) (lf 141303956185273) (lf 10134560903) (lf 10134560903)) (node (lf 2751766533) (lf 15033171992) (lf 2751766533) (lf 2751766533)) (node (lf 106115288703145) (lf 12886392896) (lf 106115288703145) (lf 106115288703145)) (lf 1761491)) (node (node (lf 10403094675) (lf 141303956250817) (lf 10403094675) (lf 10403094675)) (node (lf 10920940892388331913224) (lf 98966650126366) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 139100905906333) (lf 138551351017536) (lf 139100905906333) (lf 139100905906333)) (lf 1126021967331868826)) (node (node (lf 118209782145171) (lf 3473717) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040452263) (lf 1597603) (lf 16040452263) (lf 16040452263)) (node (lf 1613893) (lf 138553498501216) (lf 1613893) (lf 1613893)) (lf 1071984270166999206)) (node (node (lf 53328528777241) (lf 3416479) (lf 53328528777241) (lf 53328528777241)) (node (lf 1387141674136010772) (lf 105564391079976) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 1695939) (lf 1941613)))))
set_option maxRecDepth 65536 in
private def p2684215 : Prog := (q (q (q (q (q (q (q (q (w 0x9b21bac0ef021d 0xdde139826d84fe 0x3a1bcc27f04f9 0x6a40d58019009a) (w 0xdf6143828486f7 0x1541bfc1650359 0xe0e13f82648703 0x9721c2c1eb0449)) (q (w 0xe0c12d438784f6 0xe2e0b581b68713 0x98a1c6c1610351 0x5840d8438f850e) (w 0xe4e0fa82248723 0xe5602780f10209 0x6aa1cbc04f001d 0x9fc12d4399833e))) (q (q (w 0xbd41a4800e84b7 0xbd60b681b684ff 0x552142c38f0509 0x44416b43498712) (w 0xa021c7c093012a 0xe6e07d8387870e 0xe5a1cec3870461 0xd2407f439780aa)) (q (w 0xc921a4c09d01ce 0x704118439f815a 0x8dc1d1c3570743 0xcdc11d83a2874b) (w 0xa041d283530692 0x27407f825d0492 0xcda124c39f0602 0x4dc09883570476)))) (q (q (q (w 0xa0600b81b084bb 0xc44025825d0491 0x60a124c07f0442 0xe5c0d581a10722) (w 0x9261a880930492 0x3c0b080510361 0xdec0d081a30306 0x5ac1a88249056a)) (q (w 0x94049815902d2 0x76e0b5829d03b6 0x8aa124c19f0369 0x33e06780cd0376) (w 0x97614b81190531 0x54413ec38304f9 0x95413d8266852f 0x7041ce80f886f7))) (q (q (w 0x1ec1494383826e 0x96413c82448527 0x9ec12a43918002 0x35213ac27504ab) (w 0x35209dc13b027e 0x41c082814b01ae 0x87209fc0ef06ea 0xa5c118414b844e)) (q (w 0x9ee1c481508463 0x30405940fb81f6 0x9f411740b381b6 0x91c12280008183) (w 0x36e12582608003 0x312122c3910189 0x4e406a40c584b2 0x35e06b81048273))))) (q (q (q (q (w 0x2ca123c27704ad 0x46c19240b38126 0x11c0d5424b866e 0x68c079821c84af) (w 0x134037804484b3 0x98613d80f880df 0x55209cc13d0271 0xe213dc13500fa)) (q (w 0x9041114037806e 0x6940e281b28073 0xe460d381b6852f 0x67c0db439780be) (w 0xe7e02f827e873b 0x8ba0c4c1890415 0x9dc13743a38402 0x8e01181e084df))) (q (q (w 0x442094c1290299 0x376077837501ba 0x41a094c3750252 0x9ac13440d781ae) (w 0x37409f812884d3 0x41a06ec0ef020a 0x4d415741298146 0x25407a413f8666)) (q (w 0x8ae0fe822a81eb 0x2d20eac15d03a9 0x7e410540b58126 0x80e0fb82028417) (w 0x622051c0910145 0x23c053418983f2 0x9ae08e8392814f 0x942127c287049d)))) (q (q (q (w 0xd14007425184f2 0x5fe0bf800e84ef 0x3a0adc15b001d 0xb74007415782ae) (w 0x5660ac800e84f3 0x3a0aec15d001d 0xcd400741818302 0xb761a5800e850f)) (q (w 0x3a19ac347001d 0xc8c00743418682 0xd0e1a1800e8647 0x3a187c30f001d) (w 0x340c1400f8566 0xace16f8182801b 0x60a002c0050305 0xbb415940098012))) (q (q (w 0x9de17682768307 0x9e20eac09703a9 0x25c0ae408b8116 0x9e616d828682bb) (w 0xcd2143c2f905b9 0xb8c1a042b385e2 0xb7616b832285b7 0xc3a16fc2eb0685)) (q (w 0xaa400742ed85a6 0xaa604e80fc801f 0x3e2187c09d03b1 0xcd612d8323813a) (w 0x14004800d04fd 0x36c07c434186d6 0x274100822f0506 0x2fc13a821081f3)))))) (q (q (q (q (q (w 0x63e074802d031e 0x9d60aa833504c9 0xe8a00bc0170205 0x39c0aa826506f2) (w 0x99613681d68207 0x23e047808d0171 0x4540328149021d 0x14c0d5410f81de)) (q (w 0x7340e583408293 0x59c0e681b284db 0xd060b58364866b 0x6dc033838104fd) (w 0x67c1988341072e 0x3413c434186aa 0x75a1a1c0050012 0x67c0a441d7811a))) (q (q (w 0x67c0a482b0868b 0xbd603182f48293 0x18e02e806304fd 0x5221a3c067073d) (w 0x6ca0a4c08500fe 0xac05f434b82d6 0xd14157409f813e 0xd0e19d8342868b)) (q (w 0x2f21bac00d02b1 0x4a205ec15306f6 0xe04078804f01ae 0xde60b681b28253) (w 0xdee0b68067036d 0x8d21c9c26902a1 0x8ca142c153050a 0x9b40dc42298452)))) (q (q (q (w 0x5840d6439f80c6 0xd2e0cf834a874b 0xe9e0f4816b02f5 0x32c068814d0219) (w 0x4d4118414d8126 0x3040a841358382 0x8240b481e28183 0xea6023839882a3)) (q (w 0x3e0298055001d 0xdd60b3816d06e9 0xb021d5c1cf0365 0x4641a243ad8232) (w 0x2415943af8682 0x4d21d8c369001a 0x8dc18f83330286 0xa404d82448767))) (q (q (w 0x2f405c806d00d6 0x78c02c80a500ea 0x9540b5809f036e 0x98c1338329049e) (w 0xa140a98205040e 0x50c0e181e501ce 0xcbc190832b05aa 0x4640cf83b3063e)) (q (w 0xd041d783ad043e 0x1ae0cf83808053 0x6dc0de816106e9 0x17402281ad0492) (w 0x1ac0cf80f1009e 0x11417a82dc808b 0xb5c196819f00d6 0x176017817a808b))))) (q (q (q (q (w 0xa41a081190089 0xe64027800e8053 0x2540a58182801f 0x5ea036c15d02b2) (w 0x75203ac02f033a 0x4c0bb409b83f6 0x5fc1d5409f82f6 0x534094818102b2)) (q (w 0x1ac0cf80ef06f6 0x50c0e18284814b 0x74405283288173 0xa411281eb016e) (w 0x4a40ac40a58682 0xbd403281b7071e 0xa405b80a5008a 0x412014c06b033e))) (q (q (w 0x7ac1944017802e 0xa411082230232 0x5cc0d440298682 0x3440bf4045833e) (w 0x6cc0dd81cf0456 0xdec10e8045072e 0x1ac0cf80ef021e 0x11604d81d10652)) (q (w 0x1ae0b680670371 0x7ac111823b0089 0xd040148121044a 0x67c17a800e8053) (w 0x48411281eb058e 0xa403f80790292 0x7ac1a7400f8682 0xd041928119044a)))) (q (q (q (w 0x8dc110400f801e 0x11611d82228053 0x8aa03cc133045d 0x84011407f8256) (w 0x41c06b80a28043 0x7740ed81de8047 0x2960b581768147 0xe7205ec19f0351)) (q (w 0x5940d440d780ce 0x41609980f881e3 0x43e02881650361 0x5e2094c16903b9) (w 0x67c078412b82d6 0x5360b381b68293 0x8820a9c1eb0441 0x8f4110415d83ce))) (q (q (w 0x5fe0cf81b282e7 0xde20c0c1850405 0x67c1c64185833e 0x6f60d181aa8373) (w 0x78a0e7c19f0715 0x8820eac1ef02d6 0x7b4112420783e2 0x8be0d281b4843f)) (q (w 0x3bc08c8053020d 0x93e0428292848b 0x4ee06a813b0451 0x8a60c881950011) (w 0x9561b480050761 0x406020810101e9 0xba2131c1370741 0x99e08c822503d6))))))) (q (q (q (q (q (q (w 0xbca045c37b0115 0x75a133c2d504ce 0x49411241d78402 0x2bc0b781e0824b) (w 0xa4e08e8224850b 0x22a01bc0ed006d 0xa9c1cc80f1009a 0xbdc172838305aa)) (q (w 0x67c0468237047a 0x81c13382d105c2 0x3b602381ac8117 0xb820d6c23f040d) (w 0xb4404680fd0752 0x46c16a408d84ce 0xbbc07382d9008a 0x75c17b40458116))) (q (q (w 0x22c177808f008a 0x23412f826f048e 0x11604582ef03ca 0x114167829305a9) (w 0x11602282cf03ea 0x22e0e481670365 0x4d2022c04505e5 0x1ec05c408d8102)) (q (w 0x2e601e8390811f 0xa5a07ec237040d 0x85c0d7413582d6 0x60228000835f) (w 0xa4a022c0450189 0x27413040c583da 0x2b40ea41d78612 0xd541b2833103ae)))) (q (q (q (w 0x85c12b80fa815b 0xca207dc1ed0146 0x81405680fb04d6 0x50c03d81c3046a) (w 0x75604e830481f7 0x73c0b5810b03c5 0x91e04e830083af 0x75e0f581d70709)) (q (w 0x91c0eb809d05f9 0x2b407d826103aa 0x70c0a18235040a 0xe4c14440ad80f6) (w 0x1ee03d8143015a 0x2b60d3805f0369 0x56207dc23306d9 0x3ea00cc019007e))) (q (q (w 0x4b40fb81fd0266 0x3ee1c4814e807f 0x53e112811b0659 0xd6c091800f060d) (w 0x88411282a30472 0x34c08081aa834f 0xd240b280ec81a7 0x47412c830704ee)) (q (w 0x8dc1b482f501a6 0x67c10e82a3010a 0x8940fd81fd06a2 0xcec01f807b0592) (w 0xd6c0d38317029e 0xd8201fc2210472 0x34e0fc81fb0146 0x3b611281190659))))) (q (q (q (q (w 0x3e4183811d0659 0xcec07683170266 0xfc1b68225029e 0x34c1ad823d06d2) (w 0xfe1b081eb0442 0x68c079805b00dd 0xfe01f836a80b7 0x2ec05f80d9014d)) (q (w 0xb601680be80df 0x29e0f4819902ed 0x11205dc0b103c1 0x352022c0e301c2) (w 0xfc09c40d3807e 0x36601f80dc81ab 0x22002c03f0009 0xfc0064009807e))) (q (q (w 0x37601f8374801b 0x4ea070c03f0451 0x14176403f807e 0x3b6073821081c7) (w 0x406002800d05b9 0x384002800d050d 0xb7a09cc1950322 0x4ee002800d0012)) (q (w 0x38e006800901c5 0x24604a8091020d 0x34a080c0090201 0x112069c147028a) (w 0x1be03780bf04a2 0x2fe090811b0615 0x8ca090c2090251 0x9cc1074129844e)))) (q (q (q (w 0x51e0f48150828b 0x362090c1e90241 0x86c0d540918122 0x53e11c815281b3) (w 0x5720a8c11d0531 0x80c01f415d846e 0x51412d82a8807f 0x1340de414583ca)) (q (w 0xd40288072832b 0x1ce02682ec806b 0x5620ccc04d04fd 0x5840d181a10306) (w 0x6ac0b4816f02ca 0x69e0f5817b02fa 0x784010809302b5 0x4c0ba82170346))) (q (q (w 0x7ac0d381ab0362 0x860ab81a88027 0x15a07dc0fb0645 0x1840894175807a) (w 0xb6074802c80c3 0x3a610b81ef0509 0x302030c0b100c1 0x46c01c40c18266)) (q (w 0x1dc0a180c08073 0x69e0f581dc8183 0x6c61af823d06e1 0x7620dec1c703a5) (w 0x25c10e41c783ca 0x27c0ad4095812a 0x59c045806b015a 0x29a035c1c90322)))))) (q (q (q (q (q (w 0x95409d815701ba 0x29e004800d000a 0x55a056c1570179 0xe9209dc06700be) (w 0x4c403d41918436 0x756099807a83a7 0x5ac049809703c1 0x59c03641d985c6)) (q (w 0x1b600380030016 0x3e20f7c38704c5 0xd2c16f41f7826e 0xc005822b0376) (w 0x67c04a80d1000e 0x1c001800b05b6 0x62c0d382de81a3 0x2540d982270306))) (q (q (w 0xb6c0dc819f00da 0x25c00380030016 0x2c036c27f01a2 0x78204ac0070006) (w 0x24c10681df0312 0x24e0f580cb012e 0xb7a04bc1c902fd 0x1c001800b0126)) (q (w 0x3ac04181548127 0xc049827e8107 0x2b4001c0070016 0xc0ad8020800f) (w 0x77406f820a8017 0x14005402183c2 0x6c140409384aa 0x2b60e5822e8037)))) (q (q (q (w 0x3fa063c0c70415 0xc42065c04b026e 0x59c00240d182d6 0x50c11840dd81ba) (w 0x78c085830a81bf 0xc42047c08f040a 0x3740db40eb80ca 0x67c0dc82490396)) (q (w 0x49c16980eb0622 0xc4c04781ce81d7 0x53c0f580d10622 0x3ac15f8315063a) (w 0xc7407e831901ce 0x23e05f830d05f6 0x23c068c3850629 0x23c135830a811f))) (q (q (w 0xe3404580e2811f 0x35a045c135033e 0x2fc18d40d782e2 0x3ac068831a81d7) (w 0x77c01280b281a3 0x6ec10e402583ba 0x10601e8041036a 0x2ce0e181430469)) (q (w 0x38e0e581cd01c5 0xc2a075c171036d 0xc5207fc19f06f6 0x22c121415582a6) (w 0x23c116815501a2 0x144039408b862a 0x23415681ab00e7 0x6e407182bf0286))))) (q (q (q (q (w 0x344186819f01fe 0x554045823d0626 0x3c40ba408b811e 0x614124839900e6) (w 0x562039c19f0116 0x5fc0c28249007a 0x1ce039831a807b 0x660d48019037d)) (q (w 0x67c078803d0731 0x59409d81ce807b 0xa7402582b48117 0x5bc05d408f8622) (w 0x38e00582b281a3 0xbc205dc1710175 0x6940a540038006 0x440d780a281ff))) (q (q (w 0x5e40ce82130066 0xe12019c1e902ee 0x65c0be414b84ba 0x60c053415582c2) (w 0x454069810c814f 0x43609d81b681a7 0x7441b881b1040d 0x27c0868176822b)) (q (w 0x1ac0108139042e 0xbe40f5816b026a 0xd9c08a820d0666 0x4641c2402186ae) (w 0x436077811080d7 0x172039c0730621 0x7ac052405d82de 0x35606a8072814b)))) (q (q (q (w 0xcba075c0eb01c5 0x13407141118236 0xe141b1411580a2 0x1441bf41118222) (w 0x4460d681108273 0xdba065c1ef0195 0x17c071413b8222 0x59c04b405f80ce)) (q (w 0x38e0f481d8812f 0xd7a085c10b036d 0x7b4092415b8042 0xb0410280b2824b) (w 0x1c05782f503c6 0xdf41cc80f10172 0x2ce0b5819f049a 0x4a40f180c70301))) (q (q (w 0x1ec003812d015e 0x72c1cc82c10172 0x5ec0b281870202 0x2cc03480270256) (w 0x6e41a5805904ae 0xc940e7816b033e 0x7b414c8085065e 0x1cc092831f064e)) (q (w 0x90c062821f0246 0x1e09281ed0442 0xec00a81a302b1 0xc40cd817b02fa) (w 0x624012401581d2 0x66c00a803702f6 0x20c14680870062 0x30414182c104d2)))))))) (q (q (q (q (q (q (q (w 0xccc100813300f2 0x48c0a8823900e6 0xc10b821f0442 0x49418f832f03da) (w 0x40200ac007018a 0x5ec0b4838d037a 0xa3404380310336 0xa0c16082690106)) (q (w 0x540f683a30182 0x1cc099832f0402 0xccc092831f0246 0xe140628007029e) (w 0x9ea003c0c50532 0x4fc15783a304fa 0x9604e8264802b 0x9e08781950015))) (q (q (w 0x406d80490551 0x844187804504e2 0x5e40c6802b02be 0x5bc017805d00de) (w 0x94c1398027003a 0x4bc012828d055e 0x27407c818f026e 0xbf40f2832b0642)) (q (w 0x71a000c1eb0402 0x6340af80ed06ee 0xa34017805d02f2 0x9c0b781e5031e) (w 0x14c06c81090132 0x214081812d027e 0x403980bf063e 0x804116800705fa)))) (q (q (q (w 0x49a000c1eb065e 0x684070401d801e 0x14c01381ab0026 0xc7c09380e7002a) (w 0x54c00083270482 0x1c17e832f045a 0xc9c11d801c8003 0x1c17e814f02a6)) (q (w 0xe1414c80010666 0x4e07b814a8003 0x5611182410535 0x5600a811b0535) (w 0x1cc00a81050529 0x4e00380010026 0x9c00ac19b00b9 0x9a4041828b03d6))) (q (q (w 0x4cc08283a30506 0x2c0f58014803b 0x94c016828f006a 0x80407c812d004a) (w 0x740ca809d03ca 0x94a00ac0070026 0x224147802d004a 0x794100801d002a)) (q (w 0xe40038013013a 0xe417f40158002 0x4003801d002a 0x6c01140158026) (w 0x3bc08c824500a6 0x1c000801500e6 0x6e0358000802b 0x12c09b839b0745))))) (q (q (q (q (w 0x7dc039401d8556 0x41401c82b08047 0x400e80730046 0x1cc00a8013000e) (w 0x53c01040138036 0x22c05e40138026 0x4c001c00306a6 0x17c07540138002)) (q (w 0xe2a00ac19501e2 0x6e0cf814900be 0x200ec21701a1 0x1c18040038006) (w 0x9c00e81aa8043 0x46402381eb011e 0x8cc0ff8144803b 0x3440f18215040a))) (q (q (w 0xad401380b102de 0xd241ab812d0262 0x39c042801d020a 0x408c80730006) (w 0xa74125802103d6 0x560cf8014803b 0xe14000801b0039 0x7600780728037)) (q (w 0x86073827500e5 0x1f400ac015056d 0xd3408d8339053e 0x8409880148047) (w 0x1cc19c834d0046 0xc0c1c281190236 0x400980030036 0x84c0524001800e)))) (q (q (q (w 0x79c110808b03ae 0xd3419382e70002 0xe00081e702e6 0x402003c00f0531) (w 0x49a007c193032e 0x51c06182fd000e 0x2941d381610202 0x8340888003001e)) (q (w 0xc9400081e7044a 0x2341a28072800f 0x72c160814303aa 0xc7c001834b000e) (w 0x4192820d0222 0x1c0ae8332800f 0x76c08540078002 0x292007c0070006))) (q (q (w 0xd0c109827902c6 0x69405180bb0242 0x8fc00181e7042e 0x5ac1cb800102a6) (w 0x3c0f14013800e 0x9e404f8213044a 0x5ac1cb801306f6 0x54c11f800703ce)) (q (w 0x54c11f83370002 0x1ac003400f8002 0x38c04580328027 0x54c001816b01ae) (w 0x40f38225023a 0x39407d4015800e 0x5040b780750522 0xb6c068821900c2)))))) (q (q (q (q (q (w 0x32c15a805b021e 0x91c0ea81330586 0xc1ab829d0602 0x1cc0078153046e) (w 0x79c112811d0026 0x600a80070002 0xe640ca80510015 0x3400480928007)) (q (w 0x2e00082a0800f 0x3e11380190355 0x3d2009c01700e5 0x41c039401581ee) (w 0x6609e8072802f 0x1ca00dc0f700ad 0x1540394021809e 0x9608f80728047))) (q (q (w 0x1ca013c0a100e5 0x3bc039402b822e 0xbe07b8126805b 0x1ca018c0f702e9) (w 0x2440394033872a 0xde0698072806b 0xe7201cc10d00e5 0x43c0cc401f803e)) (q (w 0x29c10680068077 0x714175803c808b 0xe3404b8045026a 0x3c40184045833e) (w 0x12609d833c808f 0xc12025c0450671 0xa2027c3090002 0xd3a014c04f03e6)))) (q (q (q (w 0x3c06e40538002 0x3e0b6819f0372 0x93c1628077053d 0x15e135804e80ab) (w 0xda02cc06d02ad 0x10c0204037805a 0x10e0fa804e8083 0x13a012c025009d)) (q (w 0xac0274027804e 0x176054804e8057 0x2d2027c0ab009d 0x2dc017405f816e) (w 0x16602c80bc805f 0x3f419f406185b6 0xea024c0490222 0xcc40cf81ab06f6))) (q (q (w 0x182034c2bb0077 0x7a028c051009a 0x41ae401f82da 0x1441cc406b86b2) (w 0x1b6087806080a3 0x6406a805d006d 0x2400280608033 0x6c0c84005801a)) (q (w 0x19c01c400981e6 0xea006c02b009e 0x33401f40298052 0x1c07f80150192) (w 0x5b404d817b030e 0x7c0dc80570086 0x401e8051032a 0x1e04a803b0052))))) (q (q (q (q (w 0x3c4136800f073d 0xaec0e982cb0372 0x3e0038095033e 0x6e4002809b0081) (w 0x67c018801b029a 0x40cf839901e2 0x1e003800f002b 0xcc41bd805b00c1)) (q (w 0xaec0ea82cb021e 0x1c1b9819f0382 0x13417a8058801f 0x15c0cf82af0582) (w 0x7540cf839901e2 0xcca00fc00f0382 0x1c007801f00ae 0x18c0e78364800f))) (q (q (w 0xaec087807b0596 0xdec030400f8266 0xcd40e58004803f 0x2f40b081d5058e) (w 0x254000819f007a 0x73a007c1c1001e 0x1c40cf8399008e 0xca2014c06906ca)) (q (w 0x67c000800306f6 0x4c404082748007 0xd8c07380030572 0x3f401480070002) (w 0xa4000800f06ce 0xc022806a8007 0x540ca801e8007 0xc7a003c19f01e2)))) (q (q (q (w 0xc10680070222 0xe641bd81148007 0x540008329033e 0xe0148003000f) (w 0x67c02d837b00d9 0x5604a8018801f 0xca200cc057063d 0xa200fc00100ae)) (q (w 0x44400c4007800e 0x660148007041a 0xc609c819500c1 0x2741bd80cb0562) (w 0x7c40cf8225005e 0x6410680490222 0x4440258029000e 0x660148007041a))) (q (q (w 0x1fc067805f0225 0x4400d800904b2 0x2b400281ab02aa 0x19419a800f0492) (w 0xdec000809b01fa 0x4440f88225005e 0xaf2002c19f041a 0xdec16681d30062)) (q (w 0x7541634009833e 0x89401780050012 0x4440f880fd0002 0x37a004c01f041a) (w 0x11400282c500aa 0x2407e815b0266 0x1c0018019003e 0xe014800b0052))))))) (q (q (q (w 0xc029400586aa 0x1600b8003800a 0x8a003c0030041 0xc01640098006) (w 0x3e001801c8017 0xca008c0030025 0xc01a40138006 0x660018024802f)) (q (w 0xaa00dc003004d 0xc006401d8006 0xe0018014801b 0x18200ac05306a9) (w 0x12008c0130022 0x5a002c0090036 0x141a38061000e 0xa94007801d001a))) (q (w 0x1ac1aa83310016 0x340018010800b 0x1419880190016 0xa941ae800f06aa) (w 0xa82002c01f0007 0xc0028001001e 0xa804500d6 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2684215 : (runProg 5 (evenMask 217) (s2684215,get4 s2684215 0) p2684215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h50 h59 h63 h64 h76 h100 h106 h110 h122 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u60 := (R u63 (R u59 (R u57 Z3000 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3010 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3012 57) 59) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2684215 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u50 Z2764 50),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z793,Z3876,Z793,Z793⟩,⟨Z1317,(R Z4024 u43 43),Z1317,Z1317⟩,(R u101 Z1898 101)⟩,⟨⟨(R u65 Z117 65),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z923,(R (R Z3933 u51 51) u76 76),Z923,Z923⟩,⟨Z1433,(R Z4051 u27 27),Z1433,Z1433⟩,(R u121 (R u106 Z2096 106) 121)⟩,⟨⟨(R u65 Z440 65),Z3309,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1020,(R Z3965 u27 27),Z1020,Z1020⟩,⟨Z1553,(R Z4084 u43 43),Z1553,Z1553⟩,Z2345⟩,⟨⟨Z555,Z3570,Z555,Z555⟩,⟨Z1189,(R Z3997 u43 43),Z1189,Z1189⟩,⟨(R u106 (R u100 Z1749 100) 106),(R Z4149 u51 51),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2838,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z818,Z3886,Z818,Z818⟩,⟨(R Z1339 u122 122),(R Z4031 u60 60),(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R u101 Z1996 101)⟩,⟨⟨Z149,(R u121 Z3138 121),Z149,Z149⟩,⟨Z967,Z3942,Z967,Z967⟩,⟨(R u85 Z1475 85),(R (R Z4058 u27 27) u51 51),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122)⟩,⟨⟨Z462,Z3333,Z462,Z462⟩,⟨(R u85 Z1062 85),Z3976,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1585,(R Z4098 u60 60),Z1585,Z1585⟩,Z2413⟩,⟨⟨(R Z586 u28 28),Z3619,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1201,(R Z4003 u51 51),Z1201,Z1201⟩,⟨(R u100 Z1797 100),Z4155,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z2885 u64 64),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z3908 u43 43),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1391 u123 123),(R Z4040 u43 43),(R Z1391 u123 123),(R Z1391 u123 123)⟩,(R u100 Z2042 100)⟩,⟨⟨(R u100 Z186 100),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z982,Z3946,Z982,Z982⟩,⟨Z1512,(R (R Z4062 u27 27) u60 60),Z1512,Z1512⟩,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122)⟩,⟨⟨(R u106 Z503 106),Z3501,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u85 Z1069 85),Z3983,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z4128 u43 43),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,Z2435⟩,⟨⟨Z671,Z3783,Z671,Z671⟩,⟨(R u121 Z1271 121),Z4010,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1811,Z4163,Z1811,Z1811⟩,(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u121 Z2943 121),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z883,(R (R Z3924 u27 27) u76 76),Z883,Z883⟩,⟨Z1424,Z4046,Z1424,Z1424⟩,(R u100 Z2054 100)⟩,⟨⟨Z404,Z3302,Z404,Z404⟩,⟨(R Z1011 u28 28),(R Z3954 u51 51),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1527,Z4070,Z1527,Z1527⟩,(R (R Z2221 u108 108) u123 123)⟩,⟨⟨Z512,Z3521,Z512,Z512⟩,⟨(R u21 Z1130 21),Z3987,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z4134 u51 51),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R (R u50 Z2567 50) u58 58)⟩,⟨⟨Z784,Z3854,Z784,Z784⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),Z4014,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩,(R (R u100 Z1868 100) u108 108),(R u101 (R u85 Z2742 85) 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2802 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z794,Z3879,Z794,Z794⟩,⟨(R Z1336 u122 122),Z4025,(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R u101 (R Z1904 u69 69) 101)⟩,⟨⟨(R u65 Z118 65),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z932 u114 114),(R Z3935 u76 76),(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1435,(R Z4052 u27 27),Z1435,Z1435⟩,(R u121 (R u106 Z2100 106) 121)⟩,⟨⟨(R u65 Z441 65),(R Z3314 u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1023,(R Z3971 u43 43),Z1023,Z1023⟩,⟨(R u63 Z1563 63),(R Z4090 u51 51),(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u63 Z2392 63)⟩,⟨⟨Z556,Z3614,Z556,Z556⟩,⟨Z1195,(R Z3998 u43 43),Z1195,Z1195⟩,⟨(R u100 Z1751 100),(R Z4150 u51 51),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z2856 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z830,Z3900,Z830,Z830⟩,⟨Z1375,(R Z4034 u27 27),Z1375,Z1375⟩,(R u101 Z1998 101)⟩,⟨⟨Z155,(R Z3155 u127 127),Z155,Z155⟩,⟨Z970,Z3943,Z970,Z970⟩,⟨(R u85 Z1488 85),(R Z4059 u27 27),(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122)⟩,⟨⟨Z471,Z3339,Z471,Z471⟩,⟨(R u85 Z1065 85),(R Z3978 u60 60),(R u85 Z1065 85),(R u85 Z1065 85)⟩,⟨Z1591,Z4100,Z1591,Z1591⟩,Z2421⟩,⟨⟨Z619,Z3620,Z619,Z619⟩,⟨Z1202,(R Z4004 u51 51),Z1202,Z1202⟩,⟨(R u100 Z1799 100),(R Z4157 u60 60),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2893,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z3919 u76 76),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1393 u123 123),Z4041,(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R u100 Z2043 100)⟩,⟨⟨(R Z188 u76 76),(R (R Z3209 u110 110) u122 122),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z983,Z3948,Z983,Z983⟩,⟨Z1513,(R Z4063 u27 27),Z1513,Z1513⟩,(R (R Z2217 u108 108) u123 123)⟩,⟨⟨(R u106 Z504 106),Z3509,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u85 Z1073 85),Z3984,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z4129 u43 43),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R (R Z2483 u108 108) u110 110)⟩,⟨⟨(R Z723 u110 110),Z3827,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u121 Z1277 121),(R Z4011 u60 60),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 Z1847 100),(R Z4165 u60 60),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2691⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u121 Z2944 121),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u50 Z896 50),(R Z3925 u76 76),(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1427,(R Z4047 u60 60),Z1427,Z1427⟩,(R u100 Z2055 100)⟩,⟨⟨Z405,Z3303,Z405,Z405⟩,⟨(R Z1013 u28 28),(R Z3958 u60 60),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1536,Z4074,Z1536,Z1536⟩,(R u101 Z2316 101)⟩,⟨⟨Z550,Z3564,Z550,Z550⟩,⟨(R u85 Z1156 85),Z3988,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4136,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2630⟩,⟨⟨Z787,Z3861,Z787,Z787⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),Z4017,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,(R (R u100 Z1869 100) u108 108),(R u101 (R u85 Z2745 85) 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2806,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z796,Z3880,Z796,Z796⟩,⟨(R Z1337 u122 122),(R Z4027 u51 51),(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R u101 Z1937 101)⟩,⟨⟨(R u65 Z130 65),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z936,(R (R Z3937 u60 60) u76 76),Z936,Z936⟩,⟨Z1438,(R (R Z4055 u27 27) u43 43),Z1438,Z1438⟩,(R u121 Z2102 121)⟩,⟨⟨Z455,Z3321,Z455,Z455⟩,⟨(R u21 (R Z1059 u5 5) 21),Z3972,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1580,Z4094,Z1580,Z1580⟩,Z2409⟩,⟨⟨Z557,Z3615,Z557,Z557⟩,⟨Z1199,Z3999,Z1199,Z1199⟩,⟨(R u106 (R u100 Z1753 100) 106),(R (R Z4151 u51 51) u60 60),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,(R u50 Z2660 50)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z3902 u27 27),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1389 u123 123),Z4035,(R Z1389 u123 123),(R Z1389 u123 123)⟩,Z2011⟩,⟨⟨Z158,Z3158,Z158,Z158⟩,⟨Z971,Z3944,Z971,Z971⟩,⟨Z1500,(R Z4060 u27 27),Z1500,Z1500⟩,(R (R (R u106 Z2167 106) u108 108) u122 122)⟩,⟨⟨(R u106 Z492 106),Z3432,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u85 Z1066 85),Z3979,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R Z1603 u127 127),(R Z4124 u43 43),(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2426⟩,⟨⟨Z621,Z3776,Z621,Z621⟩,⟨Z1214,Z4008,Z1214,Z1214⟩,⟨(R u100 Z1800 100),Z4159,(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z2682⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u121 Z2939 121),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z3922 u76 76),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1421,(R Z4043 u51 51),Z1421,Z1421⟩,(R u100 Z2048 100)⟩,⟨⟨Z284,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z284,Z284⟩,⟨Z985,(R Z3951 u43 43),Z985,Z985⟩,⟨Z1516,Z4066,Z1516,Z1516⟩,(R (R Z2219 u108 108) u123 123)⟩,⟨⟨(R u106 Z505 106),Z3510,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z3985 u27 27),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z4130 u43 43) u60 60),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R Z2537 u114 114)⟩,⟨⟨Z747,Z3828,Z747,Z747⟩,⟨Z1282,(R Z4012 u60 60),Z1282,Z1282⟩,(R u100 Z1848 100),(R u100 Z2693 100)⟩⟩,⟨⟨⟨Z88,(R (R (R u121 Z2945 121) u122 122) u123 123),Z88,Z88⟩,⟨(R u50 Z898 50),(R (R Z3930 u43 43) u76 76),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1429,Z4048,Z1429,Z1429⟩,(R u100 Z2056 100)⟩,⟨⟨(R u65 Z434 65),Z3307,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1014 u28 28),Z3959,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1537,Z4075,Z1537,Z1537⟩,(R u101 Z2317 101)⟩,⟨⟨Z551,Z3566,Z551,Z551⟩,⟨(R u85 Z1166 85),Z3990,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z4138 u60 60),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2641 u123 123)⟩,⟨⟨Z789,Z3874,Z789,Z789⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z4018 u27 27),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,(R (R u100 Z1870 100) u108 108),(R u101 (R u85 Z2746 85) 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z2815 63),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z812,Z3881,Z812,Z812⟩,⟨(R Z1338 u122 122),Z4029,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u101 Z1986 101)⟩,⟨⟨Z141,(R u121 Z3137 121),Z141,Z141⟩,⟨(R (R Z962 u27 27) u51 51),Z3941,(R (R Z962 u27 27) u51 51),(R (R Z962 u27 27) u51 51)⟩,⟨(R Z1441 u76 76),(R Z4056 u27 27),(R Z1441 u76 76),(R Z1441 u76 76)⟩,(R u121 Z2106 121)⟩,⟨⟨Z459,Z3322,Z459,Z459⟩,⟨(R u85 Z1060 85),(R Z3974 u51 51),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1584,Z4096,Z1584,Z1584⟩,Z2412⟩,⟨⟨Z558,Z3616,Z558,Z558⟩,⟨Z1200,Z4000,Z1200,Z1200⟩,⟨(R u100 Z1796 100),(R Z4152 u51 51),(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2678⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2881 u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u21 (R u1 Z842 1) 21),Z3903,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1390 u123 123),Z4037,(R Z1390 u123 123),(R Z1390 u123 123)⟩,Z2031⟩,⟨⟨(R u100 Z174 100),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z972,(R Z3945 u27 27),Z972,Z972⟩,⟨Z1507,(R Z4061 u27 27),Z1507,Z1507⟩,(R (R (R u106 Z2168 106) u110 110) u122 122)⟩,⟨⟨(R u106 Z495 106),Z3460,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u85 Z1068 85),Z3981,(R u85 Z1068 85),(R u85 Z1068 85)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z4126 u43 43) u51 51),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R Z2432 u127 127)⟩,⟨⟨Z645,Z3780,Z645,Z645⟩,⟨(R u121 Z1265 121),Z4009,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u100 Z1801 100),(R Z4162 u60 60),(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u121 Z2942 121),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z3923 u76 76),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1422,Z4045,Z1422,Z1422⟩,(R u100 Z2049 100)⟩,⟨⟨Z334,Z3301,Z334,Z334⟩,⟨Z989,Z3952,Z989,Z989⟩,⟨Z1519,(R Z4069 u43 43),Z1519,Z1519⟩,(R (R Z2220 u108 108) u123 123)⟩,⟨⟨(R Z506 u76 76),Z3512,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u85 Z1107 85),(R Z3986 u27 27),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4131 u43 43),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R (R u50 (R Z2563 u49 49) 50) u58 58)⟩,⟨⟨Z783,Z3830,Z783,Z783⟩,⟨Z1288,Z4013,Z1288,Z1288⟩,(R (R u100 Z1865 100) u108 108),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3096,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u50 Z899 50),(R Z3931 u76 76),(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1431,(R Z4050 u27 27),Z1431,Z1431⟩,(R u121 (R u106 Z2093 106) 121)⟩,⟨⟨(R u65 Z437 65),Z3308,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1015 u28 28),Z3964,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1546,Z4077,Z1546,Z1546⟩,(R Z2325 u110 110)⟩,⟨⟨Z554,Z3568,Z554,Z554⟩,⟨(R u85 Z1168 85),Z3992,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1712,Z4139,Z1712,Z1712⟩,(R Z2642 u123 123)⟩,⟨⟨Z790,Z3875,Z790,Z790⟩,⟨(R (R Z1314 u28 28) u58 58),Z4019,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,(R u101 Z1894 101),Z2753⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2684215 ok2684215)
