import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2752569 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (lf 303139) (lf 13893165191) (lf 68726792429645)) (node (node (lf 10268778629) (lf 136350046027806) (lf 10268778629) (lf 10268778629)) (lf 368675) (lf 14966972615) (lf 140754200363192)) (node (node (lf 46732801155093) (lf 1597547) (lf 46732801155093) (lf 46732801155093)) (lf 7583703057) (lf 16846135515) (lf 3227925)) (node (lf 828750302635262088) (lf 1548349) (lf 1585320401457348688) (lf 3162443))) (node (node (node (lf 872488965) (lf 131951059927056) (lf 872488965) (lf 872488965)) (lf 88253503491431971867082756) (lf 127557309071496) (lf 8855504637150434525356)) (node (node (lf 112710479126669) (lf 15302156388) (lf 112710479126669) (lf 112710479126669)) (lf 3288703013) (lf 16174948559) (lf 1153060609606910140)) (node (node (lf 117110136316053) (lf 123159664394326) (lf 117110136316053) (lf 117110136316053)) (lf 1532083) (lf 68725718556749) (lf 3522847)) (node (lf 51131384569883) (lf 139100905971885) (lf 59930162274341) (lf 3539285))) (node (node (node (lf 13221798021) (lf 15771828248) (lf 13221798021) (lf 13221798021)) (lf 8412526037914533249156) (lf 1053962173398220994) (lf 13577312605488510795824)) (node (node (lf 44531361882121) (lf 117659019165736) (lf 44531361882121) (lf 44531361882121)) (lf 15906218149) (lf 14295916691) (lf 17249050849)) (node (node (lf 10256777031044682629126) (lf 15301697636) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 846776247694688404) (lf 121510330736797) (lf 3195179)) (node (lf 121506840682645) (lf 1564831) (lf 66527500755045) (lf 3457381))) (node (node (node (lf 1122313) (lf 10469859356) (lf 1122313) (lf 1122313)) (lf 10920940892388331929608) (lf 15906480325) (lf 2056371)) (node (node (lf 10403094675) (lf 12080472116) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 990909030104334484) (lf 3350935)) (node (node (lf 7895918115861830975622) (lf 136355548954736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16711622837) (lf 123710025195679) (lf 3211583)) (node (lf 8191210140627843104918) (lf 1613893) (lf 136905372803241) (lf 3539313)))) (node (node (node (node (lf 9518817198302440767492) (lf 86871082516496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1466531) (lf 14027382981) (lf 110016824868412175078228012)) (node (node (lf 11342585993) (lf 12080021539) (lf 11342585993) (lf 11342585993)) (lf 876603) (lf 16040714383) (lf 2056411)) (node (node (lf 83418980840616371454885892) (lf 16644595832) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 97318390276241) (lf 9224371956933029675162) (lf 3375385)) (node (lf 50029859676187) (lf 4094074925) (lf 123709890896033) (lf 3293515))) (node (node (node (lf 2483134469) (lf 10200834072) (lf 2483134469) (lf 2483134469)) (lf 95119098552453) (lf 745551) (lf 62129856897103)) (node (node (lf 918828891648401540) (lf 1335403) (lf 918828891648401540) (lf 918828891648401540)) (lf 4094009381) (lf 15101206733) (lf 17249034463)) (node (node (lf 117110136283269) (lf 15772336214) (lf 117110136283269) (lf 117110136283269)) (lf 1387141674136010772) (lf 139103322218715) (lf 3326245)) (node (lf 51131384569869) (lf 1135011022429913244) (lf 13134568226422339960868) (lf 3162463))) (node (node (node (lf 2617319431) (lf 86871887822876) (lf 2617319431) (lf 2617319431)) (lf 10847144907794593103878) (lf 7315529805) (lf 132507192107217)) (node (node (lf 10035389090457605734408) (lf 11275165736) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 8707709976289488437388) (lf 1744981) (lf 141304224751857)) (node (node (lf 10671562903) (lf 138553766936676) (lf 10671562903) (lf 10671562903)) (lf 12819308711) (lf 8265136760400524181660) (lf 3326251)) (node (lf 1302559) (lf 175926021685296) (lf 66527500754985) (lf 3178861))) (node (node (node (lf 22541666164741) (lf 138548935098396) (lf 22541666164741) (lf 22541666164741)) (lf 97318121808009) (lf 15906480269) (lf 137454121795762)) (node (node (lf 12013723795) (lf 138550545711156) (lf 12013723795) (lf 12013723795)) (lf 16040452239) (lf 122609976631447) (lf 3547567)) (node (lf 153933305790484) (lf 101716973658265) (lf 15101321423) (lf 3408193)) (node (lf 88521357631633) (lf 11953940561512599404548) (lf 893035) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 98965710602256) (lf 1597573) (lf 1597573)) (lf 55528357437477) (lf 14027382921) (lf 139104396091597)) (node (node (lf 24740957921293) (lf 1597603) (lf 24740957921293) (lf 24740957921293)) (lf 1532077) (lf 53331750412305) (lf 208915598770268)) (node (node (lf 99516339626131) (lf 123159530176596) (lf 99516339626131) (lf 99516339626131)) (lf 797232803100295312) (lf 53332555816989) (lf 3490073)) (node (lf 87421711769747) (lf 8389107757) (lf 1153045214564941984) (lf 3244369))) (node (node (node (lf 10000343173) (lf 10201096216) (lf 10000343173) (lf 10000343173)) (lf 125905424130181) (lf 1679555) (lf 16175194319)) (node (node (lf 43433863667727) (lf 16643981347) (lf 43433863667727) (lf 43433863667727)) (lf 7315234829) (lf 123709085556881) (lf 16040845503)) (node (node (lf 7822230220957683957892) (lf 125359358771296) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1387141674136010772) (lf 139103053766813) (lf 3309863)) (node (lf 10478164998020038606860) (lf 4228341791) (lf 1062977070778040516) (lf 3408225))) (node (node (node (lf 11208302727) (lf 98966515908636) (lf 11208302727) (lf 11208302727)) (lf 783718705347707014) (lf 5167947789) (lf 9445818464107210014928)) (node (node (lf 7674638256168252850316) (lf 138549740404776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228243495) (lf 186922681532436) (lf 1157563659344281824)) (node (node (lf 14429659287) (lf 16643981414) (lf 14429659287) (lf 14429659287)) (lf 12819161239) (lf 53332690034775) (lf 3424565)) (node (lf 10551960965571011592206) (lf 21475328048) (lf 66528037642281) (lf 3162479))) (node (node (node (lf 9731907719) (lf 98966650126366) (lf 9731907719) (lf 9731907719)) (lf 128105521160329) (lf 7449747535) (lf 2039929)) (node (node (lf 29138736029715) (lf 14362894422) (lf 29138736029715) (lf 29138736029715)) (lf 3288719377) (lf 118211594469526) (lf 3195149)) (node (lf 88520954929289) (lf 4228358203) (lf 14967070879) (lf 3522881)) (node (lf 123705863938201) (lf 15369674949) (lf 1925347) (lf 3539321)))) (node (node (node (node (lf 1335443) (lf 123154966773776) (lf 1335443) (lf 1335443)) (lf 29140078338053) (lf 114362498449544) (lf 139104127590573)) (node (node (lf 9887797121271134789636) (lf 14362632278) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1532067) (lf 62128917192721) (lf 1711436585126035516)) (node (node (lf 99516339658901) (lf 15772319828) (lf 99516339658901) (lf 99516339658901)) (lf 1080961228892078224) (lf 53332555767837) (lf 3391773)) (node (lf 120409073885339) (lf 103916399665309) (lf 1053967672365564066) (lf 3391829))) (node (node (node (lf 11074117765) (lf 123155503644696) (lf 11074117765) (lf 11074117765)) (lf 125906229436549) (lf 1794255) (lf 1974385)) (node (node (lf 113810124972175) (lf 98967321215016) (lf 113810124972175) (lf 113810124972175)) (lf 11879686285) (lf 16174948497) (lf 140753462083774)) (node (node (lf 47830433718291) (lf 131956428636256) (lf 47830433718291) (lf 47830433718291)) (lf 101716973625493) (lf 139103322218701) (lf 3457321)) (node (lf 103914654638235) (lf 1564859) (lf 1062977070777794724) (lf 3514795))) (node (node (node (lf 11208417415) (lf 117658213859356) (lf 11208417415) (lf 11208417415)) (lf 57727112224777) (lf 14832771277) (lf 9445818464106941382832)) (node (node (lf 1543675923) (lf 117659824472116) (lf 1543675923) (lf 1543675923)) (lf 11879702695) (lf 121510330671253) (lf 3252619)) (node (node (lf 10671546503) (lf 16643981419) (lf 10671546503) (lf 10671546503)) (lf 104465954029718) (lf 53332689936415) (lf 3178813)) (node (lf 88521357615255) (lf 1614019) (lf 16712016101) (lf 3441009))) (node (node (node (lf 84122371432581) (lf 125354929586206) (lf 84122371432581) (lf 84122371432581)) (lf 8560118005452542083208) (lf 14027448519) (lf 140754200363192)) (node (node (lf 29139004497941) (lf 15302418532) (lf 29139004497941) (lf 29139004497941)) (lf 7583703085) (lf 6376104027) (lf 3457297)) (node (lf 720660063086346376) (lf 12685107355) (lf 14966972575) (lf 3227973)) (node (lf 1008894837821505688) (lf 125908377182341) (lf 62129722662989) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (lf 319523) (lf 14430036103) (lf 68726792429613)) (node (node (lf 11342520453) (lf 138549069316126) (lf 11342520453) (lf 11342520453)) (lf 483373) (lf 16040714439) (lf 2072827)) (node (node (lf 46732801187861) (lf 16107044931) (lf 46732801187861) (lf 46732801187861)) (lf 97318524493969) (lf 14832853147) (lf 3277077)) (node (lf 1269787) (lf 4094124085) (lf 193520556818512) (lf 3195211))) (node (node (node (lf 2483101701) (lf 136349106503696) (lf 2483101701) (lf 2483101701)) (lf 88255274378863047984037892) (lf 647245) (lf 9298240007368015970476)) (node (node (lf 112711552868493) (lf 835619) (lf 112711552868493) (lf 112711552868493)) (lf 4094042157) (lf 14027448465) (lf 1153060609606779068)) (node (node (lf 99516339626117) (lf 125358687682646) (lf 99516339626117) (lf 99516339626117)) (lf 1466515) (lf 68725718556701) (lf 3178789)) (node (lf 33537050976269) (lf 139100905971869) (lf 1603340847951945796) (lf 3244381))) (node (node (node (lf 7231862348606289805445) (lf 131951596797976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1368103) (lf 1679437) (lf 13577312605488242360368)) (node (node (lf 44533509398541) (lf 123156577386536) (lf 44533509398541) (lf 44533509398541)) (lf 12684992653) (lf 14698602707) (lf 17249018097)) (node (node (lf 87421443301523) (lf 15772450916) (lf 87421443301523) (lf 87421443301523)) (lf 846777897163456660) (lf 139103053717661) (lf 3244331)) (node (lf 121508719763613) (lf 12819226783) (lf 57731273498665) (lf 3506533))) (node (node (node (lf 13745036271623) (lf 15771861020) (lf 13745036271623) (lf 13745036271623)) (lf 10920940892388331913224) (lf 13758931085) (lf 1859795)) (node (node (lf 12013707411) (lf 15772057652) (lf 12013707411) (lf 12013707411)) (lf 11745419407) (lf 120960574849172) (lf 3416479)) (node (node (lf 1253401) (lf 138554572243056) (lf 1253401) (lf 1253401)) (lf 12416524441) (lf 123710025162959) (lf 3277119)) (node (lf 8191210140627843072142) (lf 55531042086981) (lf 16175145129) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 9663963152) (lf 1106053) (lf 1106053)) (lf 1859747) (lf 15637995717) (lf 139104396091621)) (node (node (lf 11342651529) (lf 12080930868) (lf 11342651529) (lf 11342651529)) (lf 10994736881380318609442) (lf 8781650092566125265038) (lf 2056379)) (node (node (lf 86321931657363) (lf 16912449603) (lf 86321931657363) (lf 86321931657363)) (lf 132503030833321) (lf 1810525) (lf 3408153)) (node (lf 50031738724379) (lf 4094074909) (lf 141302345474209) (lf 3342667))) (node (node (node (lf 4630618117) (lf 10939990040) (lf 4630618117) (lf 4630618117)) (lf 125905692598437) (lf 876623) (lf 62129856897071)) (node (node (lf 918828892453707908) (lf 1925283) (lf 918828892453707908) (lf 918828892453707908)) (lf 3020201997) (lf 16174948557) (lf 17249034431)) (node (node (lf 6641530511650192507012) (lf 131955757547606) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 169328817643556) (lf 123709890977949) (lf 3211559)) (node (lf 10478020865789331144716) (lf 1135011022429847708) (lf 130307766132933) (lf 3211615))) (node (node (node (lf 2617434119) (lf 10469269532) (lf 2617434119) (lf 2617434119)) (lf 11745435815) (lf 5436448781) (lf 141303419363505)) (node (node (lf 97316511015053) (lf 15771959336) (lf 97316511015053) (lf 97316511015053)) (lf 1433647) (lf 51132995510293) (lf 141304224751841)) (node (node (lf 118208171548823) (lf 876646) (lf 118208171548823) (lf 118208171548823)) (lf 12819308695) (lf 9298167940976811278492) (lf 3391789)) (node (lf 34636696870935) (lf 21475344444) (lf 66528037642341) (lf 3195245))) (node (node (node (lf 22541666230281) (lf 10603487262) (lf 22541666230281) (lf 22541666230281)) (lf 101716168319113) (lf 8707854109071898083468) (lf 991335)) (node (node (lf 7748434236364146507923) (lf 14227767363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450033) (lf 118211661586583) (lf 3178761)) (node (lf 153933305790472) (lf 136901614280857) (lf 15101321375) (lf 3440961)) (node (lf 123705863954589) (lf 14295867589) (lf 909419) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 9664225296) (lf 1204359) (lf 1204359)) (lf 29139809902597) (lf 15637995657) (lf 139104396091565)) (node (node (lf 42333143965709) (lf 14227767331) (lf 42333143965709) (lf 42333143965709)) (lf 1925293) (lf 62127843434513) (lf 208915598770236)) (node (node (lf 117108525670547) (lf 125358553464916) (lf 117108525670547) (lf 117108525670547)) (lf 1080961229026328744) (lf 68725718605909) (lf 3522841)) (node (lf 102815008792731) (lf 8389107741) (lf 9445746397716005126304) (lf 3260753))) (node (node (node (lf 11074084997) (lf 13087473688) (lf 11074084997) (lf 11074084997)) (lf 99517413499013) (lf 1794253) (lf 16175194287)) (node (node (lf 87420906365063) (lf 16644333688) (lf 87420906365063) (lf 87420906365063)) (lf 90673421238059478307602444) (lf 132505178579089) (lf 140754267521246)) (node (node (lf 7822230220957885309060) (lf 15033221216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1387141674136010772) (lf 123709890928845) (lf 3326247)) (node (lf 10478164998020038557708) (lf 4228243487) (lf 1062977070778040484) (lf 3440993))) (node (node (node (lf 13355786375) (lf 10469531676) (lf 13355786375) (lf 13355786375)) (lf 1384489) (lf 7315628109) (lf 9445818464107210014896)) (node (node (lf 7674638256168252850312) (lf 12080144436) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449468967) (lf 1531274456545656852) (lf 3162371)) (node (node (lf 10671546515) (lf 16912449638) (lf 10671546515) (lf 10671546515)) (lf 104465954128038) (lf 53332690034719) (lf 3473717)) (node (lf 10551960982613777399830) (lf 1597507) (lf 136905372803301) (lf 3285391))) (node (node (node (lf 92919001325703) (lf 116558836432926) (lf 92919001325703) (lf 92919001325703)) (lf 6789194545579406164104) (lf 5436465167) (lf 25233924200)) (node (node (lf 46730922074131) (lf 15033172035) (lf 46730922074131) (lf 46730922074131)) (lf 7583703087) (lf 122060220711062) (lf 3244301)) (node (lf 101715094462601) (lf 4094124059) (lf 14967038159) (lf 3547567)) (node (lf 123705863938193) (lf 14295801989) (lf 2056427) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 125353990062096) (lf 1597587) (lf 1597587)) (lf 55528894341157) (lf 1044949476048404616) (lf 130307497500845)) (node (node (lf 86321394720901) (lf 15033172003) (lf 86321394720901) (lf 86321394720901)) (lf 1925307) (lf 12396644407632502292496) (lf 141304224768189)) (node (node (lf 117108525703317) (lf 131955623329876) (lf 117108525703317) (lf 117108525703317)) (lf 1482931) (lf 68725987057741) (lf 3490077)) (node (lf 837756402579759250) (lf 139100906021045) (lf 1876069) (lf 3424597))) (node (node (node (lf 13221601413) (lf 125354526933016) (lf 13221601413) (lf 13221601413)) (lf 6641602578041397330052) (lf 1925327) (lf 62129722499121)) (node (node (lf 927837190414786694) (lf 11274838056) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906250925) (lf 132506252353681) (lf 137454927200446)) (node (node (lf 17044108140551) (lf 136354475212896) (lf 17044108140551) (lf 17044108140551)) (lf 846777897163571364) (lf 123709890863261) (lf 3506473)) (node (lf 121506840682651) (lf 12819325087) (lf 13208364209916567142438) (lf 3539297))) (node (node (node (lf 13355901063) (lf 123155772080156) (lf 13355901063) (lf 13355901063)) (lf 10920688686960707141640) (lf 15906513101) (lf 9445818463007429755056)) (node (node (lf 1812111379) (lf 123157382692916) (lf 1812111379) (lf 1812111379)) (lf 12819243183) (lf 120960574963908) (lf 3260675)) (node (node (lf 118208171532423) (lf 16644923512) (lf 118208171532423) (lf 118208171532423)) (lf 104465551376534) (lf 12913148743045081579550) (lf 3277117)) (node (lf 105014166282395) (lf 1630403) (lf 136904835899561) (lf 3457393))) (node (node (node (lf 92918464454789) (lf 10604036126) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034123400) (lf 14966989007) (lf 17181909176)) (node (node (lf 46731190542357) (lf 835651) (lf 46731190542357) (lf 46731190542357)) (lf 3288670225) (lf 6376087579) (lf 3490065)) (node (lf 828750302635278484) (lf 12819325083) (lf 8265145767599913156766) (lf 3293509)) (node (lf 1008894837821505680) (lf 8412670172895966150788) (lf 62129722662957) (lf 3441021))))) (node (node (node (node (node (lf 286727) (lf 83572547584016) (lf 286727) (lf 286727)) (lf 1351843) (lf 118211393151111) (lf 110016382146554406048989228)) (node (node (lf 92919001391241) (lf 11274616867) (lf 92919001391241) (lf 92919001391241)) (lf 876589) (lf 13893165199) (lf 16980599003)) (node (node (lf 46732801122309) (lf 16107724912) (lf 46732801122309) (lf 46732801122309)) (lf 132503030849705) (lf 14967070931) (lf 3227927)) (node (lf 17044376608787) (lf 4094124061) (lf 193520556802128) (lf 3244363))) (node (node (node (lf 4630585349) (lf 138548129792016) (lf 4630585349) (lf 4630585349)) (lf 88255274414894044026257412) (lf 630851) (lf 9298226494919463764140)) (node (node (lf 112710479093893) (lf 1335398) (lf 112710479093893) (lf 112710479093893)) (lf 3288702989) (lf 132506252353743) (lf 1139548160517701820)) (node (node (lf 117108525670533) (lf 14362132566) (lf 117108525670533) (lf 117108525670533)) (lf 1482805) (lf 105181121517887267174711324) (lf 3227941)) (node (lf 51129237020685) (lf 139100905906333) (lf 1603340847951945764) (lf 3277149))) (node (node (node (lf 1105927) (lf 136349643374616) (lf 1105927) (lf 1105927)) (lf 56628003282983) (lf 5436448837) (lf 13577312604388730732592)) (node (node (lf 10035389073414974177288) (lf 125355600674856) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 15906349229) (lf 14430134419) (lf 17249018081)) (node (node (lf 10268893331) (lf 131956697071716) (lf 10268893331) (lf 10268893331)) (lf 12819308723) (lf 139103053652125) (lf 3260715)) (node (lf 8117414155484147122316) (lf 4228358193) (lf 66528037642343) (lf 3539301))) (node (node (node (lf 22541666164743) (lf 131951865233436) (lf 22541666164743) (lf 22541666164743)) (lf 92919941079177) (lf 15906611405) (lf 1859763)) (node (node (lf 14161191059) (lf 131953475846196) (lf 14161191059) (lf 14161191059)) (lf 16040452263) (lf 1761367) (lf 3449251)) (node (node (lf 1261021641035644936) (lf 138555109113976) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 16711622825) (lf 15101321431) (lf 3350935)) (node (lf 8191210140077751713934) (lf 55531042021381) (lf 16712016041) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 10939924496) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 13356277897) (lf 132507057823949)) (node (node (lf 6198790635083801870468) (lf 1597475) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1433773) (lf 1712209) (lf 2072701)) (node (node (lf 99516071190675) (lf 16913031292) (lf 99516071190675) (lf 99516071190675)) (lf 132503030833297) (lf 53332555817045) (lf 3424537)) (node (lf 10404369013426366930962) (lf 8389107765) (lf 1153045214564942032) (lf 3178833))) (node (node (node (lf 4630683653) (lf 92369177608216) (lf 4630683653) (lf 4630683653)) (lf 99517145063557) (lf 12175328519692063703106) (lf 13503521126143666798638)) (node (node (lf 1171471) (lf 16107044899) (lf 1171471) (lf 1171471)) (lf 7315234853) (lf 14027432081) (lf 17248936127)) (node (node (lf 7822122132367603810436) (lf 136353804124246) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 169328817643540) (lf 139103053766869) (lf 3227943)) (node (lf 10478164980977407000588) (lf 1135011022027194524) (lf 130307766132901) (lf 3293535))) (node (node (node (lf 9597689991) (lf 10940022812) (lf 9597689991) (lf 9597689991)) (lf 11342766215) (lf 6241755205) (lf 141303419347177)) (node (node (lf 7674566190327676371080) (lf 131952670539816) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4228259887) (lf 186923151433796) (lf 141304224686305)) (node (node (lf 10268893319) (lf 1925222) (lf 10268893319) (lf 10268893319)) (lf 12416508055) (lf 9298154428528259072156) (lf 3359023)) (node (lf 52231030431771) (lf 175926021685296) (lf 62129454227497) (lf 3309933))) (node (node (node (lf 9740061023700435124228) (lf 10940039198) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 128105521160357) (lf 1695823) (lf 991319)) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (lf 3288719401) (lf 122060220809414) (lf 3293449)) (node (lf 153933305774088) (lf 136901614182553) (lf 14967070935) (lf 3473729)) (node (lf 123705863954577) (lf 15369609413) (lf 1941739) (lf 3473785)))) (node (node (node (node (lf 1335431) (lf 13087408144) (lf 1335431) (lf 1335431)) (lf 55528894308389) (lf 15638077577) (lf 132507057627309)) (node (node (lf 9887797112474236461060) (lf 14228414548) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1433763) (lf 62128917192781) (lf 208915598639164)) (node (node (lf 117110136283283) (lf 14227914836) (lf 117110136283283) (lf 117110136283283)) (lf 1080961229026328720) (lf 53332555767885) (lf 3277083)) (node (lf 120407194837147) (lf 68723570810909) (lf 1153045214564843680) (lf 3293521))) (node (node (node (lf 13221568645) (lf 116558433779736) (lf 13221568645) (lf 13221568645)) (lf 125906229502117) (lf 1925325) (lf 16040714415)) (node (node (lf 113809185431687) (lf 16912449571) (lf 113809185431687) (lf 113809185431687)) (lf 11879686309) (lf 16175079633) (lf 140754267521214)) (node (node (lf 1237015) (lf 15033262176) (lf 1237015) (lf 1237015)) (lf 99517816152213) (lf 139103322218709) (lf 3408169)) (node (lf 88521223397525) (lf 1432179320012783646) (lf 1044961022799544484) (lf 3473761))) (node (node (node (lf 11208351879) (lf 13087506460) (lf 11208351879) (lf 11208351879)) (lf 26940786663433) (lf 7315496973) (lf 8892402629997261095088)) (node (node (lf 7674638256168252833928) (lf 13087703092) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449600047) (lf 1531274456545656852) (lf 3187075)) (node (node (lf 118208171532435) (lf 16107044971) (lf 118208171532435) (lf 118208171532435)) (lf 104465954128022) (lf 53332690001999) (lf 3506485)) (node (lf 10551960982613777399822) (lf 565315) (lf 16175145189) (lf 3342703))) (node (node (node (lf 10268778631) (lf 117658348077086) (lf 10268778631) (lf 10268778631)) (lf 8560118009301034123428) (lf 7449862223) (lf 141303956185273)) (node (node (lf 46732801122323) (lf 15033983072) (lf 46732801122323) (lf 46732801122323)) (lf 3288703017) (lf 999917328870719638) (lf 3293453)) (node (lf 101715631349909) (lf 4228341787) (lf 122609976598687) (lf 3178821)) (node (lf 123705863905425) (lf 15369543813) (lf 1941613) (lf 3219847)))) (node (node (node (node (lf 873787397950718084) (lf 9664512016) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528357404677) (lf 127556637982856) (lf 139104127393965)) (node (node (lf 95117487743109) (lf 15033720928) (lf 95117487743109) (lf 95117487743109)) (lf 1053944579064430754) (lf 12396716465226540220432) (lf 141304224522429)) (node (node (lf 99516071190661) (lf 136353669906516) (lf 99516071190661) (lf 99516071190661)) (lf 12550840499) (lf 53332555702301) (lf 3522845)) (node (lf 981886983952621714) (lf 139100906021021) (lf 59930430971973) (lf 3473749))) (node (node (node (lf 11074183301) (lf 10201382936) (lf 11074183301) (lf 11074183301)) (lf 8412526040113757855906) (lf 1794243) (lf 13577312605488510992464)) (node (node (lf 927837191354310790) (lf 13087604776) (lf 927837191354310790) (lf 927837191354310790)) (lf 12684992677) (lf 14430150867) (lf 17249050873)) (node (node (lf 47830836387863) (lf 138553498501216) (lf 47830836387863) (lf 47830836387863)) (lf 846777897163571348) (lf 139103322218653) (lf 3522857)) (node (lf 88521223348365) (lf 12819226783) (lf 1908841) (lf 3391845))) (node (node (node (lf 13356032135) (lf 125354795368476) (lf 13356032135) (lf 13356032135)) (lf 10920940892388331929636) (lf 14027432077) (lf 2056419)) (node (node (lf 1812127763) (lf 125356405981236) (lf 1812127763) (lf 1812127763)) (lf 11879702671) (lf 120960574963860) (lf 3293443)) (node (node (lf 14429708439) (lf 16912449643) (lf 14429708439) (lf 14429708439)) (lf 12416622761) (lf 123710025195735) (lf 3309885)) (node (lf 105014166282391) (lf 1728707) (lf 15638241449) (lf 3482023))) (node (node (node (lf 9731907717) (lf 15771877406) (lf 9731907717) (lf 9731907717)) (lf 8560118009301034107016) (lf 16040730831) (lf 16712007864)) (node (node (lf 29138736029701) (lf 1597542) (lf 29138736029701) (lf 29138736029701)) (lf 7583703081) (lf 14967087323) (lf 3522833)) (node (lf 828746454143238280) (lf 16845889723) (lf 1843297) (lf 3342661)) (node (lf 1008894837687255184) (lf 12027664488512300269574) (lf 68727060930637) (lf 3473789))))) (node (node (node (node (node (lf 286739) (lf 85771570872336) (lf 286739) (lf 286739)) (lf 1368227) (lf 963883583311200390) (lf 110016824881924623630434348)) (node (node (lf 10268844169) (lf 11275624488) (lf 10268844169) (lf 10268844169)) (lf 876591) (lf 16040845519) (lf 16980598971)) (node (node (lf 83417800140907063963435012) (lf 16643981379) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132503030849681) (lf 16846151899) (lf 3277079)) (node (lf 32437673631771) (lf 8389107771) (lf 123710025113761) (lf 3260747))) (node (node (node (lf 1409392645) (lf 85772107743256) (lf 1409392645) (lf 1409392645)) (lf 99517413531813) (lf 745549) (lf 1957999)) (node (node (lf 918820095555379332) (lf 1925155) (lf 918820095555379332) (lf 918820095555379332)) (lf 7315267629) (lf 132505178595473) (lf 1153060608667254972)) (node (node (lf 117110136348821) (lf 14362173526) (lf 117110136348821) (lf 117110136348821)) (lf 33538661720085) (lf 123709890978005) (lf 3309861)) (node (lf 51131384569877) (lf 851282596235411612) (lf 1603338648727093284) (lf 3293533))) (node (node (node (lf 1543577607) (lf 138548666662936) (lf 1543577607) (lf 1543577607)) (lf 56627600613383) (lf 6241787981) (lf 132507192107241)) (node (node (lf 10035389090457605750796) (lf 11275124776) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 15906218125) (lf 14698569875) (lf 17248952545)) (node (node (lf 118207768879251) (lf 136354743648356) (lf 118207768879251) (lf 118207768879251)) (lf 12416606359) (lf 9298167940976811344076) (lf 3309867)) (node (lf 8117414157133615890572) (lf 175926021685296) (lf 62129454243881) (lf 3359079))) (node (node (node (lf 13745036271621) (lf 136349911810076) (lf 13745036271621) (lf 13745036271621)) (lf 128104447402149) (lf 14832738445) (lf 1728691)) (node (node (lf 10403111059) (lf 136351522422836) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 122609976631495) (lf 3514795)) (node (lf 1261021641035644936) (lf 16711622809) (lf 123710025162911) (lf 3375425)) (node (lf 88521357631641) (lf 11953868503918561476612) (lf 1117024664621449384) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 92368640737296) (lf 1335429) (lf 1335429)) (lf 29140078370853) (lf 15638077639) (lf 132507057823917)) (node (node (lf 1155085) (lf 1335363) (lf 1155085) (lf 1155085)) (lf 1417379) (lf 62128917192783) (lf 68726792364093)) (node (node (lf 117108257235091) (lf 117661971955796) (lf 117108257235091) (lf 117108257235091)) (lf 132503030800529) (lf 68725987057755) (lf 3473689)) (node (lf 10404369013426501148690) (lf 4094009373) (lf 1013431976714698912) (lf 3211601))) (node (node (node (lf 4630814725) (lf 98966247473176) (lf 4630814725) (lf 4630814725)) (lf 125906229469349) (lf 1695949) (lf 13503516619794991923246)) (node (node (lf 25840603750407) (lf 16107462768) (lf 25840603750407) (lf 25840603750407)) (lf 7315365933) (lf 132506252353741) (lf 17248805055)) (node (node (lf 7822230220957885309074) (lf 138552827412566) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 169328347742228) (lf 121510733455517) (lf 3260711)) (node (lf 10478164998020038606868) (lf 1564735) (lf 128108474179749) (lf 3318163))) (node (node (node (lf 10134560903) (lf 92369446043676) (lf 10134560903) (lf 10134560903)) (lf 11745419399) (lf 7315497029) (lf 141303419347153)) (node (node (lf 7674638247921714299016) (lf 136350717116456) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288719375) (lf 186923151433748) (lf 141303956250849)) (node (node (lf 118207768879239) (lf 16107044966) (lf 118207768879239) (lf 118207768879239)) (lf 12013854871) (lf 1826911) (lf 3391797)) (node (lf 52231030431767) (lf 21475344432) (lf 66527500738601) (lf 3342701))) (node (node (node (lf 84122371432583) (lf 92369580261406) (lf 84122371432583) (lf 84122371432583)) (lf 128105521225897) (lf 6376005711) (lf 843863)) (node (node (lf 15944596496403) (lf 14362001475) (lf 15944596496403) (lf 15944596496403)) (lf 62125695688745) (lf 122060220809366) (lf 3178765)) (node (lf 88520954929301) (lf 1116994424494424216) (lf 122610245099679) (lf 3506497)) (node (lf 88521223381137) (lf 13758931077) (lf 1958123) (lf 3506553)))) (node (node (node (node (lf 1597575) (lf 116557896908816) (lf 1597575) (lf 1597575)) (lf 55528088969221) (lf 127557309087940) (lf 139104127590605)) (node (node (lf 9887797121270329483268) (lf 14362001443) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1532079) (lf 53331750395921) (lf 1711436585126035516)) (node (node (lf 86321931657349) (lf 14227955796) (lf 86321931657349) (lf 86321931657349)) (lf 1080961229026295952) (lf 68725987057749) (lf 3293467)) (node (lf 120407060603027) (lf 95509714816837451367415836) (lf 1153045214430625952) (lf 3342673))) (node (node (node (lf 10000375941) (lf 117657945423896) (lf 10000375941) (lf 10000375941)) (lf 125905692565637) (lf 1695939) (lf 1080995317913600174)) (node (node (lf 96217938927759) (lf 16912769148) (lf 96217938927759) (lf 96217938927759)) (lf 12685025453) (lf 15101206673) (lf 140754267390142)) (node (node (lf 17044108140563) (lf 15772418144) (lf 17044108140563) (lf 17044108140563)) (lf 103916265447573) (lf 123709890928797) (lf 3424553)) (node (lf 88521223397517) (lf 12819325087) (lf 1062975421309026468) (lf 3490145))) (node (node (node (lf 13355835527) (lf 116558702215196) (lf 13355835527) (lf 13355835527)) (lf 26940786647049) (lf 14027432133) (lf 9445818464107209818288)) (node (node (lf 1204243) (lf 116560312827956) (lf 1204243) (lf 1204243)) (lf 91277957943850287122137102) (lf 121510330785941) (lf 3227907)) (node (node (lf 14429642899) (lf 16108052592) (lf 14429642899) (lf 14429642899)) (lf 101167016493206) (lf 53332690001951) (lf 3522869)) (node (lf 10551960982613777367054) (lf 581699) (lf 132506789388457) (lf 3408241))) (node (node (node (lf 11342520455) (lf 123155906297886) (lf 11342520455) (lf 11342520455)) (lf 8560081976655523119240) (lf 6375989263) (lf 17181909224)) (node (node (lf 15944596496389) (lf 15301640259) (lf 15944596496389) (lf 15944596496389)) (lf 3288702993) (lf 1794139) (lf 3326221)) (node (lf 6789122479188201341064) (lf 12819341499) (lf 14967038111) (lf 3195205)) (node (lf 725166411895472272) (lf 125908377247941) (lf 68727060930661) (lf 3391869)))) (node (node (node (node (lf 1089541) (lf 15771762704) (lf 1089541) (lf 1089541)) (lf 55528894275589) (lf 127557309087880) (lf 9298240007368016167116)) (node (node (lf 95118293082253) (lf 15301640227) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 15101206735) (lf 1153060609606910172)) (node (node (lf 117108257235077) (lf 138552693194836) (lf 117108257235077) (lf 117108257235077)) (lf 12148170899) (lf 68725987057693) (lf 3359007)) (node (lf 1286173) (lf 103915996946589) (lf 57731139018789) (lf 3490133))) (node (node (node (lf 13221666949) (lf 10201423896) (lf 13221666949) (lf 13221666949)) (lf 8412490009117514285188) (lf 1925339) (lf 13577312605488510992432)) (node (node (lf 26939175837705) (lf 116559507521576) (lf 26939175837705) (lf 26939175837705)) (lf 11611185293) (lf 14698586323) (lf 17249050865)) (node (node (lf 47830433718279) (lf 15301656676) (lf 47830433718279) (lf 47830433718279)) (lf 828761849185206420) (lf 139103053717709) (lf 3162411)) (node (lf 103914654638229) (lf 1564847) (lf 62129454243941) (lf 3424613))) (node (node (node (lf 7305658333200028598407) (lf 10469818396) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10920940888539839889416) (lf 14832738501) (lf 2056403)) (node (node (lf 10134659219) (lf 12080431156) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 117112082825364) (lf 3326211)) (node (node (lf 14429642887) (lf 16913358972) (lf 14429642887) (lf 14429642887)) (lf 12416622745) (lf 15101321435) (lf 3326269)) (node (lf 8191075032088930599054) (lf 1859779) (lf 16712081641) (lf 3506545))) (node (node (node (lf 92919001325701) (lf 131951999451166) (lf 92919001325701) (lf 92919001325701)) (lf 385069) (lf 14027448463) (lf 140754200363192)) (node (node (lf 46730922074117) (lf 1925187) (lf 46730922074117) (lf 46730922074117)) (lf 62125695639569) (lf 14832853203) (lf 3178773)) (node (lf 828750302635278472) (lf 9224227824150620029082) (lf 193520556818524) (lf 3162439)) (node (lf 1335331) (lf 14430101703) (lf 68727060930605) (lf 3506557))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2c352854310cd 0x13a42bd49678702 0x13a6333850506b6 0x1c34282c7eb0f65) (w 0x8cc1cf83428af7 0xc6c1aa49698246 0x1b943fd869092d7 0x1ef24b6c7bf0dcb)) (q (w 0x25be3eb87bd8ff2 0xcb2054c4630151 0x15cc27649718202 0x25d63fc87f692e7) (w 0x25e634889778f62 0x2d4067497b8afe 0x1aca05ac4410156 0x197c26e497d8cbe))) (q (q (w 0x1a0c34f497f8d3e 0x260e0a584ee9303 0x26161a0826b0679 0x261e2b183ff09e5) (w 0x4a44c4c3f309bd 0xcb24c6c65f1317 0x1f4c397498f81f2 0x264635e89808e5f)) (q (w 0x1c624c9c8e711d2 0x48426e47198ff2 0x24741b58680932b 0x1fe43b44681932a) (w 0x26663fa8782932f 0x1a8a4cdc6830d45 0x267636086830742 0x1d424cfc6bd0ced)))) (q (q (q (w 0x171432147518fd6 0x268e201805e9343 0xd524d2c5e50cfd 0x1fe43cc49a78782) (w 0x21124d5c7b11353 0x16c24d6c83b0bb2 0x1ee43db49af8bba 0x160c4d8c76f0f6f)) (q (w 0x26d64cb874e9367 0x1602194c329078e 0x1d3c19749b78f62 0x1fac3cd49b98dc6) (w 0x26f61f584da9377 0x13ca4dfc6830d41 0x270e2bb89c18806 0x266a4e2c5651381))) (q (q (w 0x170449849c78d82 0x272e2ef867e9393 0x1a924e6c3eb09c5 0x19f24e7c50b0bea) (w 0x1b9c38d49d18bca 0x2394090891a8e37 0x1d1c3d7878893a7 0xa724eac28b085a)) (q (w 0xcf24ebc5ef0c66 0x724ecc115063e 0xe0435149db8806 0x6ae0d681ab0a16) (w 0x1d2614586e10e91 0x1a8a4eec4bd09b9 0x184c14e49df8746 0xf3a4f0c3b9077e))))) (q (q (q (q (w 0x15dc4c149e3875e 0x27960f381789307 0x1372382c7e30e09 0xd8c45c49e78a86) (w 0x115c20f49e986be 0xad414e49eb883a 0x27be3fc874e93db 0x242645989090039)) (q (w 0x15144f8c6110d4d 0x27d63dc875493e7 0x27e619789f78f3e 0x13c24fdc9ab0b09) (w 0x44c27149fd8806 0xcf24ffc3eb0a82 0xee414e4a018746 0x28164da83d09407))) (q (q (w 0x1e7a503c9fb09a9 0x145c4234a098f72 0x276e1ed89da9417 0x1dac506c7eb0fd1) (w 0x28462ae89c0941f 0xd5a3e3c8030f8d 0x1a142844a138cce 0x285e29c858c942b)) (q (w 0x271a3a3c7470515 0x14f44ef4a198a6a 0x131c0cb850893bf 0x286e28f81b2832f) (w 0x2876103820906ad 0x1fea500c31b1401 0x287e19687518ea2 0x147c1ca8a218d2a)))) (q (q (q (w 0x1fac3fd4a2381f2 0x289e3a88694944b 0x28141994a298666 0x28b610a82fd1457) (w 0x19a2517c51f0d29 0x15044e64a318a02 0x28d64da832c9467 0x235a51bc08702f1)) (q (w 0x20ba51cc83506d6 0x19a251dc36706c2 0x265c3fb4a3d8d52 0x1cd251fc3cb132f) (w 0xcaa520c74f0ff2 0x45c0c04a438ea2 0x1cdc3f5876a948b 0x292651a83d0948f))) (q (q (w 0x19f2525c3f10b69 0x83412e4a4d86c2 0x294628584da949f 0x1b5a529c6830d65) (w 0x243a18a558fc6 0x16d4160862294af 0xe8414e4a598b62 0x29763f5873694b7)) (q (w 0x298612e8a5f8fb2 0x1e121cdc39b14b5 0x2956216800914aa 0x296e37187f70d29) (w 0xe341954a638726 0x1b8c3fb869294cb 0x29a63f1878494cf 0x1332535c31b067d)))))) (q (q (q (q (q (w 0x14c42844a6d9356 0x185c2d84a6f832a 0xe741d2829c94e3 0x29d610a85a694e7) (w 0x133236fc6e10dbd 0x19a2370c6e30f32 0x1ec42bf4a778642 0x1fde34a87f70dc6)) (q (w 0x173453cc21504b9 0x29f6342866894f7 0x29fe28c8103099d 0xf2a4bbc9770b09) (w 0x25c2540c57f1362 0x26ac2bf4a83871a 0x1b9c3aa8a829357 0x40428b84cf0f3e))) (q (q (w 0x2a1e1c6832c950b 0x133c3cf86e70eaa 0x28fc34a46e78202 0x2a264da83ca947f) (w 0xe343fb4a8b865a 0x196415d8650951b 0xa72312c6510c4a 0x265c3494a8f8d16)) (q (w 0x2a4e1c683d11523 0x2a4a389c6e90e25 0x160a54ac2fd0bee 0x3ec4284a978932) (w 0x1ffc50484ce9533 0x2254ec6951537 0x288236bc6d90dae 0x17d434846d9871a)))) (q (q (q (w 0x2a860c981e0953f 0x1a42551c06b02d5 0xbac1e74aa5889e 0x2aa607684d4954f) (w 0x1cda555c31b0675 0x1ba439e45058a0a 0x1cf6080832e8e6f 0x1d5a556c1930539)) (q (w 0x295c14547578dd2 0x2abe11a8aaa94af 0x22e2558c36114d5 0x1e642674ab38dce) (w 0x2ad63d887998dc6 0x1e6a3a1c7430515 0x2a6c34846e58dca 0x2a6e2fb879b8a2e))) (q (q (w 0xa723c2c7850859 0x1a6255bc39f0732 0x1f743ed4ab9932e 0x191455dc7b50fb7) (w 0x1af44a44abd8b0a 0x1af43618962957f 0x2b0e030816c9583 0x2b163a787f90e15)) (q (w 0x1f8253dc2fd14f5 0x1ba63b886450dd2 0xcf2563c03d0679 0x40454c4ac9857a) (w 0x2b2e04f82c89533 0x1612566c3611555 0xd844b54acf8af6 0x2b4e30c85b295a3))))) (q (q (q (q (w 0x2256ac9a90e15 0x1c2a369c6d50da6 0x2b5e0b686d58f32 0x1c3c39cc7dd0e71) (w 0x2b6e28c857e95b3 0x2a3a56ec7570e79 0x296c3b44a8f8be6 0x5a2570c3d115bf)) (q (w 0x1cf2571c4cf15aa 0x153c2bf4ae58402 0x2ba61c9869495cf 0x1dac386c7eb0e19) (w 0xf3c576c16915d7 0x2bc6076816895df 0x1ad23ccc7990ed1 0xebc5444af38d06))) (q (q (w 0x12f42774a8992e2 0x1b8c3a7832c95eb 0x1d3e1fc85b48dc7 0x1a4a57bcaeb02d5) (w 0xbf45494af9871a 0x2bf61e086ba95f7 0xcb257fc0fd02d9 0x5a438889f593ea)) (q (w 0x34618680d09603 0x19a2581c3f909c5 0x2b82582c4c10646 0x1b0c4728b0785fa) (w 0xcb2584c51f0726 0x26c42c24b0b8eaa 0x2c3e1b3867c961b 0x29fa588c6bd14a5)))) (q (q (q (w 0x28824fdc51913f6 0x133a510c3950206 0x17dc3484b1381da 0x1e7e4fa879e962b) (w 0x156c21689990f55 0x2ee17180ba9333 0xf323cfc79f099d 0xbec1e849f58602)) (q (w 0x2c661b5867c962f 0xeaa58dc1631475 0xa441d64b1d857a 0x287c34943a98752) (w 0x287e080838d075b 0xd8433c4b1f8bee 0x16d423085b29643 0x297e52f82609647))) (q (q (w 0x137a576caed07a1 0xe4c1e84b25897a 0x28862918a20964f 0x1a4a372c6e50999) (w 0x1efc2d14b298bee 0x2a72595c7fb0fd6 0xb8c05e4b2d8a46 0x2cc629184ce965f)) (q (w 0x12dc20c4b3381f6 0x61c0c489d4966b 0x340058160966f 0x289651287be82c3) (w 0x2b1c5664b398d26 0x15742764ac78636 0x13142784b3b8986 0x242259fc157167b))))))) (q (q (q (q (q (q (w 0x15ac35b4b4182ae 0x1dde3fa87769687 0x176433e4b458f1e 0x2cb607d8b2c968f) (w 0xd5a5a4c1231211 0x16325a5c05b00ba 0x1fac3ec4b4d8a9a 0x2d3e17082508fb3)) (q (w 0x2d463338a1306aa 0xd5c1aa8b4b169d 0xcfa5a7c15109e2 0x2d4e08e81810066) (w 0xcc25aac96f0c7d 0x12a42cb4b57872a 0x1efa5adc53916b3 0x28942d247bf8fd6))) (q (q (w 0x1fae30182110d2e 0x6ba5aec5df12ad 0xac04b4b5f8312 0x2d860e681ae8057) (w 0x2d3c5b1c1511439 0x2d962ef891a969f 0x1a5a522c0811489 0x1f743e04697944a)) (q (w 0x5fc018817a8f83 0xcf41bb8b1c944b 0x64c1bf4b1d867e 0x2da630586a096cf) (w 0x137a4f6c2db13d9 0x199419d4b6b8242 0x2dbe25e8b6a96db 0x2dc62ea84b50cb1)))) (q (q (q (w 0x2cda36fc6df0011 0x2460d781b30122 0x16da59bc56509e5 0x173c4a24b738576) (w 0x2dc0f14b758ba2 0x2de605980d296ef 0xeaa501c3bf1405 0x8e419f4b7b852e)) (q (w 0x2dfe31386b496fb 0x1ad45c0c2e506a5 0xd5a5c1c683077e 0x2e1618d896b05c2) (w 0xcfa343c687053a 0x1f643f44ac99592 0x1fa62b284ee8fb3 0x20825c3c6270d75))) (q (q (w 0x2a425c4c2fd05f6 0x1dcc3b84b8b8bee 0x25aa5c6c3cd0ee3 0xad41894b8f9406) (w 0xc6c5c1839a9723 0x2e4e07286689707 0x13725cac05906a5 0xf840214b978a6a)) (q (w 0x2e6e0818b309733 0x137a5cec1cb035d 0x2ae41e64b9f806a 0x1dcc3904ba18bee) (w 0x2e8e50783ce8e43 0x1ae435b8633151d 0x254c1c9885e974b 0x10b45348778974f))))) (q (q (q (q (w 0x29a62fb85fd07d2 0x2ea618d8149134d 0x2a3c14e83bb0d6d 0xe415f823e9757) (w 0x2a601d80a8975b 0x2ea597c055165d 0x8145d640bb80aa 0x101e1ed8406975b)) (q (w 0x166231bc5ef0c6d 0xf641fd459987be 0x946103825087f7 0x188230fc5ed0c3d) (w 0x17b431146218bda 0x8fe102823e8c47 0x90211dc2050475 0x81411e4241840a))) (q (q (w 0x2ea61af8ba8847b 0x272a4f6c20513d9 0x17a43044baf8d9e 0x181e2f486068c13) (w 0x922302c5e90c09 0xf541f442498406 0xf5e1eb83fc87d3 0x18b2110c2010441)) (q (w 0xf541f343fd8bd6 0x18b62f5862e87cf 0x892111c2010445 0x56c4e142258402) (w 0x270e1b08ac68c5f 0x29a2563c36513a1 0x5c05a4a698bd2 0x1b7636e8008816b)))) (q (q (q (w 0xa2a004c6db0011 0x1d0414546db8e7e 0xa2e3a2828a8e7f 0xb5a159c74b0565) (w 0x1e0421642d78e9a 0x1d163c1842c8e83 0x10b23a5c7870859 0x1e2c216474d8f12)) (q (w 0x1c7e401871e885b 0xaca16bc80305ad 0x1f7437c42b38ff2 0x1bee3dc86fa8df3) (w 0x1c72388c7b90e21 0x1dcc37e471d8ee6 0x1dce3f9877e8dfb 0x1f423bfc7f30f51))) (q (q (w 0x1fcc36d47818fe6 0x1d063f987408db7 0x1f2a378c7f50de1 0x1fd439f47838fea) (w 0x1d163fa87448e7f 0x1c92380c7e30e01 0x1f8c39647258fc6 0x1de63f187788e5b)) (q (w 0x223c3c7d30f25 0x1f4c14540098fa6 0x1d2e3e9874a8517 0x1bd2376c7af0dd9) (w 0x1ebc38b46f58f5e 0x1dee3d7877a8e2f 0x1e9a3c4c7af0f29 0x1ebc3d6478b8f5e)))))) (q (q (q (q (q (w 0x1b763d786dc8f27 0x1ca23a6c7af0e99 0x1d9439947298eca 0x1d7e3b2875e8e67) (w 0x7237bc7650ded 0xf7400e4437886e 0xf661ec801c87bb 0x723b2c88d0039)) (q (w 0xf4c00e47959202 0xf6e1ed801c87a7 0x721efc3df0039 0x10f400e44318862) (w 0x1e9e45e801c887b 0x723d4c8f90039 0x243400e47ad91da 0x1ee6482801c8f5f))) (q (q (w 0x723e5c8f10039 0x20cc00e47d191fa 0x1f7647a801c8fa7 0x723f1c8d50039) (w 0x215400e47f3902a 0x6e00d8440803b 0x11023fac8910881 0x5c22040118022)) (q (w 0x110645587f4802f 0x1d922ccc20b0b31 0x22a43ca476583fe 0xf4e44783d28f2b) (w 0x1e9a1efc20b07bd 0x22843d447a7910e 0x1eb644a87ac8f53 0x1ee23d7c8b70f5d)))) (q (q (q (w 0x22643e547b9915e 0x1f4645287d08f97 0x1f723e9c82b0fa5 0x222c3f147dd913a) (w 0x1fce40687f28fc7 0x29a200ec84d0039 0x2c05a47f587aa 0x1fe610a832e816b)) (q (w 0x200e00b801107b9 0x2036260897d0c62 0x200a40ac2150655 0x17b4308880d0ad2) (w 0x13744bf84c1097e 0xfcc1ee48038a6a 0x14d426e84e30982 0xe2c1c68868901b))) (q (q (w 0x17541f884209067 0xcc11f4855896a 0x2052446c33f1592 0x6c484489193de) (w 0x22f64ad8011002e 0x108246ac7bd0b49 0x23b62ea84b507ea 0x23c60a6814507b1)) (q (w 0x23d6081838b1491 0x23e60a681451211 0x8542fb8a430d25 0x157c2b4801691fb) (w 0x241616286a29203 0x118432f890d8c42 0x14d44bf84dd09c6 0x2b241d5833c9487))))) (q (q (q (q (w 0xd52524c6610d16 0x283c1e54a699406 0x43c08f87a6941f 0xa9c22789d49763) (w 0x2ece2d285a70bd2 0x53447883db0839 0x8b419f4bb5828a 0x17042e5894e976f)) (q (w 0xe341c988509773 0x284c12683dc9777 0x2436486869e977b 0x15a45dfc4a50b19) (w 0x136c230890c9783 0x2f164ba8b289787 0x2f1e0a681450fc5 0x13825e4ca050655))) (q (q (w 0xf419d4bcb87c2 0x2f3e3ba83e6979b 0x2f4617e8b8b07a1 0x2f4e1a18bad038d) (w 0x14645eac0fb099d 0x281e07d8a0697af 0x1e842674bd98a32 0x17e424a8abc97b7)) (q (w 0x9141238a5697bb 0x2f8634186b697bf 0x2eb4131806101a9 0x10b25f1c253041a) (w 0x1eb25f2c48f092a 0x19843524be78222 0x2841a0862117d3 0x2fae0e38bad013e)))) (q (q (q (w 0x19125f6c0f702d9 0x15fa4e7c585139e 0xed42888bef8aa6 0x2f943ac8761072e) (w 0xdc43a486db0e7e 0x17ec10885a497e3 0x24525facbf117e7 0x2fe648e8bf78cd6)) (q (w 0xf425fdc31d16cd 0x2ffe1c08bfd85fa 0x30062f485eb0c7d 0x300e101820104b9) (w 0x64418f868506fd 0x2dc48488bd053a 0x28404f80b30172 0x22cc06a80d30136))) (q (q (w 0x130c537437f92b6 0x3aa537c6850ade 0x64418f84c502aa 0x1c448440eb8222) (w 0xdfe246837f00fa 0x301604d80eb0f51 0x1c1a1bfc0eb06fd 0x12c383c1410012)) (q (w 0x5ac13080ff01e6 0x1cdc601871302da 0x1d343e68608980f 0x3cc09d86de9813) (w 0x5b40b58c0701fe 0x1ce43f64c0b8e26 0x30364588c030ce6 0x30043ecc7d90ce5)))))))) (q (q (q (q (q (q (q (w 0x17344a34c0f92b2 0x14342664c118ba2 0x3056124825c9827 0x2fba60bc57717c1) (w 0x4dc0b44c198a1a 0x1b7c60ec0f31837 0x308655a857e983f 0x15b445e4c238a16)) (q (w 0x2bcc5f08487184b 0x30a63358248984f 0x1b7412e873105a2 0x133c26680f30b42) (w 0x18fc2fa86a50a16 0x1f9c4d487f10e6e 0x1cc633987ed0fb6 0x1cc416a8bf507a1))) (q (q (w 0xc94603806900ca 0x1ef43f887710d1a 0x1fbc3db89cf0fce 0x1a0c33987ed0fb6) (w 0x19460e86d697eb 0x1e145f28c0b00d2 0x125424787131832 0x48c11983409857)) (q (w 0x2cc05b87a9053a 0x3ac0f081e30326 0x15dc18d815d03d2 0x250c43c881b10ba) (w 0x2f5c6158bf51142 0x12643f389a90fe2 0x1f6c3f787b7139e 0xebc34186730fda)))) (q (q (q (w 0x3b4106834097eb 0x169c617c31b185b 0x30c61ea88f709a2 0x30c43b88bf5079d) (w 0x1fc43f389a90f7a 0x14342bf4bf58ce6 0x1aec3b0854f0e8a 0xdc431382d5076a)) (q (w 0xf3c1e883c10e62 0x1945fa892310ea 0x30c46158c0700d2 0x1a0c4e7848f092a) (w 0x1fc43b88c0f181a 0x1edc3f387bd1352 0x19cc3f687db0fde 0xd02398cc1117f2))) (q (q (w 0x78c5c880b31692 0x18e40f480eb06fe 0xd6c17284991046 0xc6c2bb815d0d76) (w 0x2fcc3a4437f8d06 0x30646158be50f8a 0xe5c145875a9693 0x1ef41e88bf317eb)) (q (w 0x303e3dd87b10ee2 0x22041d883b31692 0xc945eb886706fe 0x2564458868d04a6) (w 0x2d261d7892d120e 0x7a448480b303c5 0xd0443381230222 0x161410688230a32))))) (q (q (q (q (w 0x301c3db825d00d6 0x190c3f087df0e6e 0x1aec1ad86270486 0x241c0e4857702ba) (w 0x1b7a618c31b125a 0x5a4034806501e6 0x10b40e787131816 0x273c60c85830fc2)) (q (w 0x1a0c3468bd7181e 0x3052605c3b30762 0x2f640b485a10276 0x1cb43ac839701f6) (w 0x190c3a186db0c52 0x1f6c1e88bf30c8a 0x1dc438987370f7a 0x160c3dd87b10f6a))) (q (q (w 0x14545ee472d8ab2 0xecc3968c0a97b3 0x2d2461888810762 0x22c43468325075e) (w 0x2f64341890712b2 0x5b461682628e5b 0x2f925a4ca5d0e1a 0xdfa5eecc19183e)) (q (w 0x1945ee88810782 0x2f5c4338b4900d2 0x1c343ed87b7139e 0xf3c3b5876d0ede) (w 0x256445882530e5a 0x1a0c18d892d120e 0x18e421786368e5b 0x152421c86369693)))) (q (q (q (w 0x18fc2fa86a51692 0xdfc16582d50d76 0x2fcc4408bf10aee 0xf444e783af1856) (w 0x1f043ed87b1079e 0x1e843ce89a90ee2 0x251c49686830e5a 0x1cc44588959120e)) (q (w 0x94c192857d17f2 0xdfe3468c110c72 0x13845f582c70151 0x150c09386a5038e) (w 0x1cb62cc86688153 0x2eb41a04731897a 0x2d262a18127038e 0x2a65a486610151))) (q (q (w 0xf62381c0090e05 0x2d2618f84ef02b6 0xd045f182b5047d 0xfcc2bf854f1692) (w 0x94c26e84df0a16 0x1edc3f88737097a 0x4d44fe4b498fde 0x169410b83e697c7)) (q (w 0x49c26e4beb8b46 0x1cb2607c5431817 0x1a0c431872d8636 0x94c31c84bd0152) (w 0x17bc18d87308153 0x15dc1e783af0d76 0x1cb2398c7f10ee2 0xc945f883b310fa)))))) (q (q (q (q (q (w 0x12f46008c030d1a 0xe3c1e7872d939e 0x1dc4054873107a2 0x1edc34187f10e6e) (w 0x19cc3f687db0fde 0x2fd2054cc1106fe 0x5742774731855e 0x188243ec4bd0aee)) (q (w 0x13843968461053e 0x49c1e783d10d4a 0x58c43e81f90a86 0x1a0c25e86390afa) (w 0x1edc3b880a91822 0x1f6c3f887370fde 0xdfc60886730fda 0x5a45f183d28153))) (q (q (w 0xd0407681150252 0x23dc2d3820d0636 0xdfc25e80a907aa 0x1f9c3de87f10e26) (w 0x1062054cc110ce6 0x1f2c00b81f98802 0x4a429f852d09b2 0x17d41a086a5022a)) (q (w 0x98431f820d00c2 0x24a416882d504ba 0xabc15485a48e5b 0x12343968bf117c7) (w 0xf3c1e88683139e 0x2a447789230636 0x1edc3ed8c031802 0x1fb43b887370f7a)))) (q (q (q (w 0x19cc3f887e70fde 0xdfc3468c11064a 0x1cb623286a28153 0x273e34189bf184e) (w 0x26f25f8c3ff12e5 0x4a44ed49bd8a7e 0x142426e84ed01c2 0x26f445e852d0ada)) (q (w 0x1a0c25e88b317e2 0x307e09484dc982b 0x15be2ba856f1179 0xdfc0548c151259) (w 0xdfe3b883d08153 0x30c63398c278fe2 0x30ce05483811822 0x26a45eb8c151239))) (q (q (w 0x24b443383d10ed2 0x2a41c083a31866 0x26c03e80d48153 0x2de60388b78982b) (w 0x942619c4950b09 0xd6c0f180b305c6 0x30d60ae85770782 0x30de032813b02d5)) (q (w 0x30e610085a5113d 0x168a054c2fd0151 0xf5447b890b0bee 0x30f628b85849877) (w 0x227c45a85f711a9 0x11941644c3f8402 0x4409181c70466 0x64c3d48c05053a))))) (q (q (q (q (w 0x2cc05c80b7032a 0x250c45081e303c2 0x11d42c141c781d6 0x30045f2842d0c86) (w 0x26c1198042980b 0x1ebc14e80ed07c2 0x2dc0c984cf099a 0x1840f181e10166)) (q (w 0x301c075815d03d2 0x126461588251106 0x300c2bf85850a9e 0x64e4af88b70e6e) (w 0x30143af8bf3072d 0x2f6419281930a1a 0xdc46008bd710d2 0x25241e883cf075e))) (q (q (w 0x1fbc3db89a90ee2 0x1fc43f387bd1876 0x64e33987ed0fb6 0x145c119c9751629) (w 0x1ea40768b9897e7 0x2cc26784cd1722 0x71c0f180cb05ba 0x3ac0ae81e900c2)) (q (w 0x94c6158879180e 0x206c2bf854f0c72 0x300c5eb885d0932 0xf441c085850e6e) (w 0x2fcc3b883cf075e 0x1edc4d481930a2e 0x1f9c3de8c3b0fde 0x1fb43ed8c010fe2)))) (q (q (q (w 0x143c60240cb8ce6 0x125416a87490d22 0x191431f83870722 0x244c2fb83d1079e) (w 0x300c60080cb123e 0x1fc439b877105fa 0x1f6c3f787b712ea 0x1f9c3de8c3b0fda)) (q (w 0x32e60880a90ce6 0x21720c9c66b12a5 0x142c28f84dd024e 0x16a403483e685bb) (w 0x1dd45f54b9184c6 0x1a4428787411733 0x17dc322848f092a 0x30043f389750f7a))) (q (q (w 0x30ae33987ed0fb6 0x2d222bac57509e5 0x154c5a4c87903d2 0xe1c1c08749180a) (w 0x1cdc601877107a2 0x22843f687db1802 0x1254246857f0fe2 0x1edc2c284991036)) (q (w 0x217409386730fde 0xf3c1d98b489883 0x49c62082cb156e 0x250c450877110ba) (w 0x126440d848d0fe2 0x19cc3f787b70b0a 0x19cc53187e69693 0x298e2648c2b1692))))))) (q (q (q (q (q (q (w 0x298c2ff83910d31 0x32c17e819312ea 0x19cc3f387bd1876 0x30ac16e8c110152) (w 0x132425e82fd0326 0x1f9c3de8c3b0196 0x32e60880a90ce6 0x24bc17e8bf31855)) (q (w 0x1ef461d80cb1246 0x2a460886730fce 0x30545bc89088197 0x298e58a896485bb) (w 0x1b441e783af0d71 0x18fc2bf86270a9e 0x1ffc3b887db0f6e 0x15f453188010ffa))) (q (q (w 0x298e4b285f70c72 0x2fc429785411179 0x2d2609384bd09ba 0x2de60aa815b1211) (w 0x298a5a0c15f1681 0x2a406589471822 0x12f46054a6385fa 0x147c48e886717e7)) (q (w 0x298c615c50b0a2e 0x2a4065892d12ca 0x32e1ea84cc8153 0x97c101804b0da5) (w 0x3fc07985a102d6 0x127426784cd00d6 0x181c3e487cd0f12 0x16142bf844908de)))) (q (q (q (w 0x1cdc38982a70196 0x1edc3f389a90fe2 0x5b2531c6730fde 0x83412b834101da) (w 0xa241438bb30636 0x1fc4389878f0e8a 0x1272144c7e70f7a 0xa261448c4185f6)) (q (w 0x97a621c31b0681 0x1c4c032816b0096 0x1e5c6204c458e6e 0x310c1068c450dbe) (w 0xe8c26780ed01e6 0x30e44d480cb0fe2 0x1b841f283e30f7a 0x15fc23787e714c6))) (q (q (w 0x1fbc3db80a90b0a 0x3ec0d94c418ce6 0x1d141428861012e 0xe0424e878f0de2) (w 0x26a4065871d0512 0xa163f882fb0fce 0x1afc144c3c117c1 0x2f5c43288490de3)) (q (w 0x11bc62082851832 0x1edc2c2857f0a9e 0x1ef461c89a90fde 0x298c37083e507c6) (w 0xa1633987e70152 0x220c18d81e91869 0x12743c787451832 0x2f5c43482fb104a))))) (q (q (q (q (w 0x25742c2857f08de 0x94c37083e3050a 0x32c3f787b70152 0xa1633987e71352) (w 0x298e3a087c90c0d 0x298a620c06904bd 0x1d043c64a638bd2 0x1ddc5f54c47893a)) (q (w 0x181a624c49d0f1e 0x1b7c3be4c4b854e 0x31361ea802d07ce 0x1e3c3c18c4b1891) (w 0x2bd448a4c4f893a 0x111422485a298a3 0x19cc3f387bd189e 0x294a627c46f05f6))) (q (q (w 0x1bc448d4c538d7e 0x5b262ac15d15ea 0x2a4627402d805a 0x1edc2bf8585050a) (w 0x2f82142c6730fde 0xb941cd4c4f8d7e 0x1eba62bc2070bde 0x262c62cc15f02ae)) (q (w 0x1a4262dc4bd15ea 0xa8c34c4c5d8bd2 0x1b82630c60318bf 0x1e2424e4c6387c6) (w 0x1a541c38c658e8e 0x1a52633c46f18ba 0x319c2c24c69870e 0xff42dd88a298cf)))) (q (q (q (w 0x1e343b9878107ae 0x319c1018005093a 0x31843f287c705da 0x1edc2c2846f12ea) (w 0x19cc3f38c630fde 0x1804348400585f6 0x11bc62e8c6487af 0x1fbc3db858507ae)) (q (w 0x19cc3f3897518d2 0x16ee5a2849c87fb 0xc10085a707ce 0x11bc63082ed07fa) (w 0x1fbc3db858507ae 0x19cc3f387bd12ea 0x1c0e38181088ee7 0x2a400282fb0ee5))) (q (q (w 0x8346214005850a 0x1edc002857e850b 0x5b2002c6730fde 0xb23b9c06901fe) (w 0x36436f402d80d2 0x95c10b816d02d6 0x1e3638987f08f03 0x1a0c1e085770d6d)) (q (w 0x1f962bb88828f8f 0x31025a2c44507cd 0x1f243e786d30f02 0x10a4213849c8f03) (w 0x318622580969883 0x1694141845314c5 0x114c2d442839766 0x3bc2924453889a)))))) (q (q (q (q (q (w 0x1b5c3d28a6381e6 0x168a3a5c7850e96 0x1a8a3d2cbeb0996 0x1f3a5d9c3410cc2) (w 0x1dfc2ad4beb8e92 0x1c0c084813b0dfe 0x13e421185150a3a 0x132c626410981b2)) (q (w 0xb3416781d68dff 0x1e363c68672859f 0x3bc3bc87a30a49 0xf9e26586ff07ce) (w 0xd041d186bf10c9 0x1de628c8c508dff 0x3b418d89530dfe 0x2ecc1d1885e8dff))) (q (q (w 0x31361e088828f47 0x1bfc4a987790f45 0x142c054854f0cd6 0x3b409a820d000a) (w 0x1c4c12b816b02da 0x1e923bcc6730fe2 0x1e3c3bb87831896 0x15dc43f4777893a)) (q (w 0x315c35f86bb0f47 0xf2c1d7831b06b6 0x1a6e62183810d36 0xebc1ad8c5715e5) (w 0x2ecc3d2c3810796 0x4d433589530636 0x1ef417d87769767 0x1c4c12b816d0fce)))) (q (q (q (w 0x1bfa62bc6730fe2 0x4d4335869b0fca 0xdcc0ea469b81da 0x1b5c3a183b10796) (w 0x1a6c5d94373986e 0x315c215847306e6 0x142c05487790b06 0x1dc417a82ed000a)) (q (w 0x8343f787b70e42 0x5b406c80ed042e 0x1fc4389825702d6 0x4242c1469b8ce6) (w 0x5ac0b6869b088e 0x141928257042e 0x1fbc3db87f10e26 0x13e414141098ce6))) (q (q (w 0xa0c3bb85828507 0x1ef422987ef0f6e 0x1fc438981690fce 0x1e2c531469b8ce6) (w 0x16a462587cd0f02 0x95434d842907ce 0x1c4c0b5816900d2 0x114c3f88c450e6e)) (q (w 0x95633987e70f7a 0x1e3c3c18c4b0b49 0xa0c2c18453093a 0x30d40f488648507) (w 0x21fc4108c550a32 0xf9e4a9831b0d7e 0x1a8c1d783810795 0xf9c4a9868317c2))))) (q (q (q (q (w 0x142c2a785590cd6 0x10a633987f10ee2 0x1e8a34dc3730e0d 0xf9e1f387e50d7e) (w 0x254c34187a50d45 0x1a6c09b831b07ce 0x10a42c184730cd6 0x142c12982830856)) (q (w 0x1c84389877105ea 0x1fc462287ef0f6e 0x4d433987e70f7a 0x95617d82ed04aa) (w 0x954016c02d0b4d 0x1c4c00280a90212 0x19cc3f387bd0fe2 0x95635f8c168213))) (q (q (w 0x1afc34185f50d3d 0x22d44568c390507 0x240c14185a287cf 0xf9c08483d51216) (w 0x2a433987e70f7a 0x1692084c0050a16 0x2fcc42942838bd2 0x49c5e543e791d6)) (q (w 0x212c2d38429897a 0x21ca215c2011126 0x145c628857713ba 0x1c0c09d866b0a16) (w 0x5b409a80ed01b2 0xc9412b821702d6 0x1ef421587f10e26 0x147c33983e70fce)))) (q (q (q (w 0x160a12bc50b0a2e 0x15641b9869b88e6 0x1bfe36f8707085a 0x21223bbc05d09e5) (w 0x31423bcc87317e6 0x19ac3c0c7790aee 0x143c28d86ff026e 0x1edc39087130ee2)) (q (w 0x147c21587ef07ce 0x1ef4141850b0a2e 0x19cc3f88c450fce 0x1ef4389802d026a) (w 0xb633987f10fce 0x147c3bc815d0f01 0xf2a3c0c50b0a2e 0x7423c1c3870762))) (q (q (w 0x27542ac858308e6 0x19ac3c041d18f06 0x1a438180db03a2 0xc94016816b02d2) (w 0x1c4c3b8850f0a36 0x1fbc1f387b70e42 0x142c28b851f0856 0x31143f387bd0506)) (q (w 0xbb417a86730fe2 0x16002810904ae 0x147c4898bf310b9 0xb628580050a2e) (w 0x137420181150f51 0x4d425e84f11316 0x5a407684dc8213 0x1c4c084c109097a))))))))) (q (q (q (q (q (q (q (q (w 0x74628586730fe2 0x305406980b30f51 0x5b443c806103d2 0x95e06b80f3026e) (w 0x1946228c2d02d9 0x12e412b442b8e26 0x23dc44f89410dfe 0x15641b942578ee6)) (q (w 0x33c0f480ad10f2 0xd0425c8bad01aa 0x184076874b01e6 0x10ac12b816b02d2) (w 0x1c4c39087b70ee6 0x206c3f887ef0ee2 0xbec17682f50ce6 0x227c4a082eb04a6))) (q (q (w 0xe8c286851511ee 0xc6c4a4851910ba 0x251401681d11226 0x1ea2016c0a9000a) (w 0x12f40af81571316 0x133a056c91315ea 0x89462241d181e6 0x1d1c3a186dd0e4a)) (q (w 0x2f844f086a084af 0xf2c34186bf0702 0x153c4a188a1039e 0xe8c07d885c86e7) (w 0x1c1c032842b02da 0x95c634894906e6 0x227c4a0832503a2 0x1c4c3b9877111ee)))) (q (q (q (w 0x111426643738636 0x3cc36b8791093a 0xdcc0b5816900ca 0xbec4a288f7113e) (w 0x1dcc23782f505da 0x16142a780ad0e26 0x26a44ba87b70afe 0x19cc3f887e70fde)) (q (w 0x6c00b87a8815b 0xa9c62f43738022 0x1401680ac854f 0x1b6c5cc40058152) (w 0x300c016c7e70f7a 0xf441e783710e6e 0x2b633987f10ee2 0xc6c1ad877704a1))) (q (q (w 0xecc3bc842b8aee 0x94c09a80ad0596 0x1fc43b883cf075e 0xb433940ad8ce6) (w 0xb44142825c805b 0x2b40b480ed005a 0xe0439b8c030e26 0xf441c883cf06e2)) (q (w 0xb633987f10ee2 0x245c43084290b45 0x146c28f868f005a 0xf443f387bd0a16) (w 0xb633987f10ee2 0x84412e8c451851 0x1d843b1873f0e5e 0xdc41da87371806))))) (q (q (q (q (w 0x1fc43b883cf07a2 0x1ccc3be40ad8ce6 0x98a142cb910492 0x306a214c21700d2) (w 0x1d6436e839701de 0xa12077c6db0e8e 0xabc12e84530cd6 0x2b461b80ef0422)) (q (w 0x300c3f387bd0e26 0x1dc41e883cf06e2 0x19cc3f887370852 0x12f41f084da815b) (w 0x3be2f489170b46 0xa1627c8c410b05 0x108c223855b0b05 0x1e1c3c582850a4a))) (q (q (w 0x1d643ad875d0efe 0x316c48f4285872e 0x1afc0d544238fca 0x31520d5c4230d06) (w 0x6aa229c87f0aee 0x108c22981a70342 0x98403582850352 0xc9413f83b305a2)) (q (w 0x1fbc3db871d0e6e 0x1dc41e883cf06e2 0x181a0d0c6730fe2 0xf9c2d1838f17d6) (w 0x68405683d5084a 0x142c192802d01de 0x1cdc60187e70f7a 0x1dc41e883cf06e2)))) (q (q (q (w 0x253a016c6730fe2 0x254c34186a30d7e 0xf441c0850b0cd6 0x145c33987f10ee2) (w 0xb60548005005a 0x1eba056c71102d1 0x98a077c91f0252 0x98a0d0c16d15b2)) (q (w 0x13820d5c16d185e 0x30c213fc4bd024e 0x5741ad42858702 0x1c4c39b81aa87cf) (w 0x3cc36b87908357 0x19403584cf093a 0x111437044238196 0x108c14281aa88a7))) (q (q (w 0x11bc22987130ee6 0x26a43db85850afe 0x30343f887e70fde 0x1a42142c0a90ce6) (w 0x108c13184cd0b42 0x21ca270c46f0ee6 0x310a215caf50856 0x10ac09a816901da)) (q (w 0xb2c168825d041a 0xe041c883af0e7e 0x94c61883cf18d2 0x1cdc60187130ee2) (w 0x1edc2bf854f0fe2 0x1f9c4ba8c5d0fde 0x12743c780050ce6 0x11bc3f3897507ae)))))) (q (q (q (q (q (w 0x1fbc3db85850afe 0x10ae054802d0ce6 0x10aa292c3931861 0xecc1e7442b80d6) (w 0x312430183fd0dff 0x1dc4054806b0856 0x143f887371806 0x16141eb857f08de)) (q (w 0x1ef44ba87ef0f6e 0xff601686730fce 0xb443a187050281 0x300c3b883cf18d2) (w 0x1cdc130804b18ba 0x1c4c0b5816d01b2 0x1f9c4ba87f10097 0x73c1e741418ce6))) (q (q (w 0x5ac13182110282 0x1fc439b87130ee2 0x19cc3f787b70afe 0x506016800507fa) (w 0xff65a284450b75 0xa0c2d482d10e61 0x300c3f387bd04ba 0x10ae1b887f10e6e)) (q (w 0x1dfc3c38c410ab5 0x8441cb87590eb6 0x10ae1b8846f0856 0x25c24e86f70f2d) (w 0x109424e44458896 0x63c38a87870012 0x11140d680dd09f6 0x83462180ed02d2)))) (q (q (q (w 0xff4215838f0b4e 0xdc40d5806500d6 0xc9461883cf0702 0x1ef438e87130ee2) (w 0x1cdc2148c030fce 0x16142bf846f0fe2 0x6b633987ef0f6e 0xff4621820d0b4d)) (q (w 0x6ac0b4806b01da 0x30c41e78381039e 0x10a43f387bd0ee2 0x1fc4389846f0e6e) (w 0x1405481ad0ce6 0x1fbc3db857f0b0a 0x5060a0802d0ce6 0x6ae26f845f0a95))) (q (q (w 0x26fa0d6c63114a5 0xa121fec3a10c26 0xb60a0802d000a 0x1dcc60e83b304ad) (w 0x56c3d441418e26 0x7a407581c7182a 0x2e9432586ba82b7 0x56c1868307151e)) (q (w 0x21e4025806b1036 0x2174246854f0282 0x14941c885850afe 0x250445083250a2e) (w 0x25d41c088f7113e 0xebc3f787b70fce 0x1fc43b883cf06e2 0x266a0a0cc310ce6))))) (q (q (q (q (w 0x504489415b8d7e 0x19cc3f887130212 0x30c41c0815b1292 0x71e00d83da8213) (w 0x262c5f884ed002e 0x244c25e852f0a82 0x2284292814110ba 0x142c2bf854f1286)) (q (w 0x19cc3f787b70212 0x50462789488283 0x424285857f0a9e 0x1fbc3db80a9128a) (w 0x1fc43b883cf075e 0x1601680050ce6 0x2952016c4490d21 0x1dcc60c8c37183a))) (q (q (w 0x30dc60e8a568213 0x1dc438987830ee6 0x27520a0c2f505da 0x3064634802d08de) (w 0x1eec40085850afe 0x145c17a82ed0282 0xecc1c88a568283 0x1e0c3b98c37183a)) (q (w 0x1dc438983cf07a2 0x95e28b857f0f76 0xa162e785c9127d 0x19ac4924005800a) (w 0x10ae319839a884b 0x149617682f50e8d 0xff2002c0050849 0x5c3e545a98d7e)))) (q (q (q (w 0x16ee494801b0022 0x24b2301c0bd019d 0xb72325c0051856 0x50444080eb03d2) (w 0x22c425c8b49123a 0x208c175890712b2 0x2ba4433470585f6 0x16143d889750e0a)) (q (w 0x31a44cb87828e5f 0x1cce4ea89990e63 0x24b4054870512c1 0x2f5c48e474b800a) (w 0x1fec0ae89bb15ea 0x1ccc2a986951102 0x24b448389591162 0x14923adc3930a9e))) (q (q (w 0x7341ba855b0f26 0x1dc438e83cb0362 0x180422586991002 0x1d6c1c9846f084e) (w 0x1cbc237874b10ce 0x256445882ed05ea 0x251c0548961125a 0xc1c55641b1800a)) (q (w 0x7a416e81e1061a 0x57403588230972 0x22cc440804b01d6 0x1ec44ba892d12b6) (w 0x219c1e783af0722 0x1eec3b883d10726 0x15641d989d48097 0x2474631804b0aa6))))))) (q (q (q (q (q (q (w 0x241c4ac88b11692 0x31a41e7854f125a 0x219c1c887b112ea 0x1eec3b883d10726) (w 0x1cca3a5c5850e5f 0xf441e783910766 0x2664084870d0ed6 0x1fec634873e8213)) (q (w 0x108c24e89bb0f1e 0xed2211c06900d6 0xa2c1e783b58ec6 0x200439c8c690eda) (w 0x108e2118c0704c2 0xb740f0830d1559 0x7864ad88b303d2 0x3cc388870702d5))) (q (q (w 0x98456b873b01fe 0x944411804500d6 0x241c458825303c2 0x90c496888102ba) (w 0x108c1c887ea808b 0xd6c12180450596 0x2204075815d0782 0x256445881090aa6)) (q (w 0x12342a7831b120e 0x2584397874b08de 0x1164968b49123a 0x1eac0f082cb0e7d) (w 0x22042ad80eb02ba 0x153c49689591162 0x295a0f0c46f091a 0x78461b8c1d0766)))) (q (q (q (w 0x1dcc1c38391075e 0x1da438583d1079e 0x109c24b8c631046 0x22c45a4891d008a) (w 0x1d2c496890712b2 0x262c5a0404592c2 0x138448e84bd15ea 0x25d43868a5d07ae)) (q (w 0xf443b4876b1352 0x22c402288670726 0x25843a5854f125a 0x1405489470362) (w 0xe4c3828866808b 0x2a44b0892d0fee 0x12a0d8c005008a 0x247412b88810aee))) (q (q (w 0x241c4ac88b11692 0xf441c98867125a 0x6c42bf87bb0ee2 0x140548961008a) (w 0x197435d40458c96 0x251c2e189508097 0x13ba022c005008a 0x57c27841b19682)) (q (w 0xfac20c41e18806 0x15b402788bd0956 0x12f45f884ed09e2 0x280c35b42dd8806) (w 0x108e34186bf07fa 0x280c579842b139d 0x256c45986bf07fa 0x1dac1e5442b92ca))))) (q (q (q (q (w 0x14c445e44e18e1a 0x114215455b8a8a 0x1449680a912c2 0x128425588bc800b) (w 0x2a60a08256808b 0x1a42215c6c30ced 0x26a44ba84cd0b3a 0x294c1738baa8b3b)) (q (w 0x19a21fec3fd17c2 0x1b843b4464b8d06 0x2aac4e1823e8e0b 0x1edc084472f86c2) (w 0x30743b986d68213 0xf0c5d24733986e 0x147c1c98a3e8e97 0x1d7654883ca8eb7))) (q (q (w 0x15fa3b0c57710e5 0x5744d347639362 0x1dfe35e89be8ef3 0x2f823c0cad902d5) (w 0x17dc32247878d7a 0x1e4e38681648f17 0x16123d1c5170afd 0x147c2bf4497892e)) (q (w 0x1eae2f986b28f4b 0x1fae10482050675 0xcfa3d5c5ef0f55 0x15ec2c148a18cc2) (w 0x1b824e7c16d1363 0x4a400e46e18a2e 0x100c0e349e1824e 0xe4c5e841c787fe)))) (q (q (q (w 0x6c00b87b8947f 0x2f742c24a5592ae 0x1ffc38987b7186e 0x30646024a579002) (w 0x2ab65f2858494c7 0x160256bc11507b5 0x262a56cc6451576 0xfbc2104ae9897a)) (q (w 0xf425c8c4ad1693 0xe442ff8ab99572 0x2b5656a8b309733 0x17dc28f83931571) (w 0x27ac1fd841c9573 0x2cc608a89e093d7 0x741ed852f0881 0x2e4603e8b90975b))) (q (q (w 0x105a2ccc5f10b31 0x105a5d9c41f006a 0xd840024bcb87f6 0x13b41ef8a3c97af) (w 0x28fc3dc4bdd967e 0x4544f080ef0f52 0x7845ee840b09be 0x2ba425e84c90636)) (q (w 0x2f5c33e85df0d7a 0x45426f40ef800a 0x28f651e84ec93c3 0x246c43f81411581) (w 0xbf44818955115a 0x1dbc63181088283 0x270c1c083d10ed2 0x1564279815f0f72)))))) (q (q (q (q (q (w 0x145c054854f0aa6 0x22b448d887f1582 0x2cfc4a2890312aa 0x270a054c0050282) (w 0x247c3d68bd10702 0x2fae1c08bd08213 0x1fae1ee87af0fd6 0x19444186df14c5)) (q (w 0x1edc61d816b17a2 0x1ef461f870d0fb6 0x1dac3b6876f01e6 0xe041e88aed0ed2) (w 0x2f643f5801f1386 0x42609a815f0212 0x1fae27986af15a1 0x1a641e887f50e09))) (q (q (w 0x154c2ac8a570702 0x145c12b801f1386 0x244c55f88790f52 0x4244a0889f11ee) (w 0x177c2de81410152 0x28f459f87790d7a 0x57c33e85990636 0x2f5c07780050fd6)) (q (w 0x2ac452e8a4e8153 0xeac1e881230ed6 0xf6c14689c30702 0x55c121820704a2) (w 0x1a2c35584ef06a6 0x16f412986690d52 0x42635e831b0cfa 0x95e2758a1d16a1)))) (q (q (q (w 0x1de42cc81410211 0x100c12982570636 0x19f407785df0152 0xcf2054c00517ae) (w 0x27841ed40ef979a 0x2ba425e84030816 0x5061b0867a8213 0x294c1d5c2e70c6d)) (q (w 0x1cb43bf468b97c2 0x1405481408d53 0x100c0af84f28153 0x1c1618d87788d57) (w 0x2602312c6310c49 0x1cba3bcc6110a7e 0xcf2397c3611706 0x243a3f5c127156e))) (q (q (w 0xcf407681271536 0x28fc5e888590702 0xc6c52685df1256 0x2a4491892f06c2) (w 0xb0456647f5800a 0x1a0c5c1872f0d42 0x2264397c3610d7a 0x2a412980051252)) (q (w 0x42427640058fea 0xbc437f40a9897a 0x1fd606588ea8213 0x28f61f4877b0f99) (w 0xbdc1e84a4f8c0a 0x180630086e494af 0xd4a372c5590b05 0x15b42764a638496))))) (q (q (q (q (w 0x2f360e7857e9537 0x1ecc506859d0ce5 0x1edc3f74bd78f62 0x2fce24f859497b3) (w 0x19ea602c6cb0cf5 0x12042034c078d8a 0x20408e8180981b 0x30a629a84e29837)) (q (w 0x2432615c60b0d3d 0x28242694c2d8b56 0x30be306865a89a7 0x30d61ab805102f9) (w 0x17dc595cb2b0d31 0x5442774c37871a 0x147c1ca87f6987f 0x23142e588cc9883))) (q (q (w 0x2e6e4d48b9a8b97 0x13c2622c0790301 0x18da624c1511426 0x12643224c4b8906) (w 0x315637b809698a3 0x2af262bc07507b9 0x161262dc3010932 0x60262fc6431576)) (q (w 0xfa2631c17b009e 0x1a623bac6d30eea 0x2b2411f497792ee 0x18643524c65867e) (w 0x183c11a85b298cf 0x42c08b87a698d7 0x31be2ab858298db 0x1b0c638c5d30cf1)))) (q (q (q (w 0x2e061738b8098e7 0x1e9a63ac4bd09e1 0x2b4263bc129022a 0x31c25cac31b172a) (w 0x17dc4bc4c718d92 0x31e6217854892f3 0x2a3a63dc4bd09b5 0x280c35c86b71702)) (q (w 0x31fe1f884da98fb 0x2aba640c4b50cb5 0x48c5be4aaf873e 0x32160af8c749907) (w 0xf42643c5bf0b49 0x1652153c391054e 0x13e42674c89896a 0x2b605687549917))) (q (q (w 0x323626d803f09b9 0x32a647c6bd0cf5 0x134c5854c918a2e 0x324e29180ca89a7) (w 0x163264ac6330d71 0xfcc2714c97896a 0x173c2d34c99824a 0x18c42b486b89937)) (q (w 0x6c00883d2993b 0x32861fa8418993f 0x326a651c1030659 0x8ea64dc3d5042a) (w 0x22c0be4ca58582 0x32a61f884de994f 0x1ae2655c66b11f5 0x1a92656c6310af2)))))))) (q (q (q (q (q (q (q (w 0x2ecc5e54caf8a86 0x277e34189de9797 0x29d24e8c36d13a1 0x176447b4cb187aa) (w 0x13343ce87c11962 0x1a8a3cec5bd07aa 0xe04658c6830d7a 0x32d63ab87c49967)) (q (w 0x32de277848109e1 0x10aa65cc36b0679 0x40c2694cbb8bbe 0x137422f84de89a7) (w 0x6ae0d584dc997b 0x1a5265fccb50655 0xbec1e74cc19002 0x331636286769987))) (q (q (w 0x1652663c7710f89 0x16c2774cc983da 0x11843104ccb89da 0x101620284f2999b) (w 0x2a0a667c4bd1995 0x1b3c33b4cd18eae 0x335602c84f099a7 0x335e45d8a9511a5)) (q (w 0x33661ea810109a1 0x25fc61485ab0ced 0x1acc1d586b68b57 0x336e076832c9853) (w 0x138c333869d0679 0x26f234ec12116d6 0x46c4f34cdd897a 0x1082670c4bd19bf)))) (q (q (q (w 0x9b41a04ce38942 0x197c665426d867a 0x46c1ca885299cb 0x33a6254858e99cf) (w 0x33ae25483ed0831 0x33b628585370fe9 0x484677c3f109c5 0x261c508801699e3)) (q (w 0x33ce2b2858c9423 0x327a67ac4c109b9 0x195a64fc8ff002e 0x53c2024cf785b6) (w 0x33e604088ec880b 0x53c2018ceb1421 0xb1c3114a1180ea 0x33ee2608ca899d7))) (q (q (w 0x327a50ac55d1429 0x1ae267ec55d0ac6 0x1a7a67fc47b08fa 0x115c22d84db0cbe) (w 0x34061b5867a88af 0x188a664c56b1991 0xdb433d4d03858a 0x341e17e86429a0b)) (q (w 0x23ea684c38d0d31 0x22c4464d0b8cde 0x34362ef8676911b 0x46c4ee4d0f8d92) (w 0x12cc05080d49a23 0x1a0c1d18b689a27 0xff635f83fc9a2b 0x12842ea83f1082d))))) (q (q (q (q (w 0x11ec20c4d1787fe 0x34660a784f300ea 0x277268dc5570afd 0xfc463d4d1d8242) (w 0x348665589069a3f 0x130c2774d23961e 0x33f664f8cfd1a4b 0x349e261856d09dd)) (q (w 0xd5a694c6630b61 0x32942d84d2b8636 0x34b63318ca58b6a 0x33ea697c4b50841) (w 0x1d40bf4d31821e 0x30d60a68c349a67 0x348a69ac66f11dd 0x1a7a691cd210bb2))) (q (q (w 0x34de341860b0d7e 0x19e269cc5bd0cf9 0x1f9c3394d3b8d92 0x173c64d87bd1a7b) (w 0x234c48388bb1a7f 0x35061af836706c6 0x327c29f8a8d1215 0x120426d850b09fa)) (q (w 0x13bc27888d30a9e 0x23bc0a884bd16de 0x170447d4b6f9a16 0x34f64d48d3c993f) (w 0x1ef40458c9b1175 0x280446986730fce 0x3b4485885302fa 0x1fd42688c910a32)))) (q (q (q (w 0x5441ea8c9f1a7a 0x23bc5b788eb1a82 0x280669188f71a16 0x1e7408b851910a5) (w 0xf4c20988bb02fa 0x19f4278805d0bca 0x2b44333832311a6 0x1e760a8835906aa)) (q (w 0x327e12886af0d55 0x1e7433d82e113a2 0x3504500890711d6 0x342c4778d2311ee) (w 0x34f6357867a85c3 0x1e741708a1309de 0x23dc6a0815111d6 0x23bc50089071a46))) (q (q (w 0x23ca170cb6f1a16 0xb861b382e1180e 0x28060bd81f110a5 0x32fa170c2e11a41) (w 0x22ec1c68c9b042a 0x326e29a84da96df 0x32fe29a86c11301 0x5f2691c121067d)) (q (w 0x31226a0c035007e 0x2c3a6a1c05100a6 0xb826a2cb3f0816 0x339c4694d4787e2) (w 0x23ba673cd1d13ba 0x1a442858ce71a16 0x1f043fe85f71652 0x241c33e85bd1876)))))) (q (q (q (q (q (w 0x351c47b868d1956 0xd7c1b18cd69653 0x2ca66a388f71652 0xd8c4698b6f120d) (w 0x19f25b7c35f06ce 0x34fc4838cd78bbe 0x339e5b78b291206 0x22ec69085e10cf9)) (q (w 0x2dbc594890319ce 0x4845648b8e9653 0x223c59488d30636 0x23da47fcb6f11fe) (w 0x336a47fc8ff1a8e 0xd9c6474b29871a 0x242c655890716df 0xfcc47848ff91fe))) (q (q (w 0x223e170888f11fe 0x1e741e98d3d0d55 0x223c47588f31a8a 0xf4e17081511a82) (w 0x134464980ed1401 0xfb461d87c31412 0x261c485890319fa 0x5441e98c05175e)) (q (w 0x223c47582e107aa 0x176458742e19a6a 0x34e417088fa87a7 0x1e76045817e85c3) (w 0x5f2170c2e11a41 0x15a40d647c3911a 0xb841b38d20835b 0xafe15f823a85c3)))) (q (q (q (w 0x29aa446c3c106b5 0xd02447c35d045e 0xe341e548ff8746 0x2ebe03e84189403) (w 0x324e491866f127d 0x1b1c21784a50c49 0xeee1dd8bfa8c4b 0x2fee086811d0f59)) (q (w 0x336e117831d0675 0xfee01f84d907f5 0x26ae28c89ab14fd 0x1f4a673c3651349) (w 0x210400880170036 0x14a42618a1499fb 0x197c3608b42942b 0x127c25480169a3b))) (q (q (w 0x34d65018af29a43 0x1a7c16283770539 0x4452a4d398d46 0x15042978a5592ae) (w 0x2a6e2618a9a9a7b 0x2b22517c395145d 0x5442794d3f823a 0xba424486369a83)) (q (w 0x29961008a6485d3 0x22126a2c25b1109 0xc0417e880b010a 0x176c52e8d44810b) (w 0x2ae41e8889f0ed6 0x2ae610082030726 0x32432284550131 0x1cec39b86fb0fc2))))) (q (q (q (q (w 0x299204cc2810006 0xa06444838d140a 0xe3408344559632 0x1db437983d10e02) (w 0x126412d87390132 0x7bc045880b110a 0x11542de8ab91096 0x1c001820302f6)) (q (w 0x22d40b180ed0402 0x2992001c08500c2 0x2224442825b1482 0x804101836b06da) (w 0x22b403080850006 0xe35e88b50d86 0x1e0be836b0501 0xbf4442836d02f9))) (q (q (w 0x22b445a8003000e 0xe07686c30d7a 0xe00186c51135 0x126412d850518dd) (w 0x1e403f880b110a 0x80410181450eca 0x524435804f00c2 0x1c0a88896800f)) (q (w 0x1b1444d86c3115a 0x26636188ac800f 0x300a003c007010a 0x21617e83cf148e) (w 0x147c34c863b0b01 0xc0440581ef1096 0x1b0c44d88ad0aae 0x1da440083d10d8a)))) (q (q (q (w 0x1d544f787570f6e 0x1af445a8a65071a 0x1c0c08151112e 0x1e0a4886b06ce) (w 0x32e444f8beb1109 0xc6c3b28239045a 0x2640a681451562 0x1af445a80071112)) (q (w 0x226a001c0ed0006 0x22140028007980e 0x55c3b28b7d045a 0xc6c558889702be) (w 0xbf4601410786c2 0xcf406f87648407 0xd4c125839b1386 0x229c0ff8ad1172a))) (q (q (w 0x228a12dc3610636 0x4745be42818cde 0xc6c0a681450eca 0x280c113872e88ab) (w 0x229c1df839b0676 0x18ee1b0831b03fe 0x1d942cc837d1725 0x7fc113824d053a)) (q (w 0x280a1bec31b114e 0xe6c19d863b046a 0xc6c45381ff077e 0xbf4576463b86c2) (w 0x37c3b289c30702 0x221409a8b9501da 0x20a463888ad04b6 0xd8431d8ad108aa))))))) (q (q (q (q (q (q (w 0x228c33781068de7 0x2b4422a88290de6 0x7fc39783610c76 0x41e31d825b114e) (w 0x26a42678517000d 0x49c44981690e16 0x4d408388b506c2 0x13840b4400781da)) (q (w 0x212c1c980ed026a 0xebc08388b5000e 0x5a212dc361172a 0x1d94094889315aa) (w 0x37c003884b04b6 0x4d408388b501da 0x96e1b08c06800f 0x227c4428bd11159))) (q (q (w 0x19f42ec85e50bbe 0x1c19e84558702 0x41c45a83610636 0x41c22a88b4800f) (w 0x214456445586c2 0x99c44285bd0bbe 0x99e117837c810b 0x229c0ff8235171d)) (q (w 0xd8418d84550676 0x331c61c437d800e 0xbf42fb85cd079e 0x19e41be8099113e) (w 0xebc08388b5010a 0xcec1ab8267110a 0xc6c22a833d1386 0x1c5688361170a)))) (q (q (q (w 0x2d2c5de8256800f 0x34fc27984ef021a 0x2b445c786af1592 0xc6c45381ff02a2) (w 0x504003882906c2 0x1c1408896800f 0x17dc4b68c38800f 0x5442784085913e)) (q (w 0x41e0948bb68133 0x7fe458866b1145 0x15946a04007800e 0xcee3c6816884cf) (w 0xcfa1bec06b02d9 0x1b0433b44558cce 0x18ee25e8ca889c3 0x1a9233cc6631495))) (q (q (w 0x30c428585f50702 0xc0424c85850c8a 0x80e10188848de7 0x1bee35d865f09e9) (w 0x133a380c8d50e69 0x27bc53247658a2e 0x22b2405c0071112 0x178444f8c390bee)) (q (w 0x2222435c5bd0bb6 0x22b244dc00714ca 0x227e60182fd1976 0x19f2453c45b0b61) (w 0x145461948b186ca 0xcbc001882892db 0x1c444820115ca 0x270e1b38c048007))))) (q (q (q (q (w 0x165a502c53d0d45 0xc845b34ab988f6 0x2d9e4fb84ce95ab 0x150c45a85d90109) (w 0x3e426e884b0a16 0x22b4003888901da 0xa0444b84bd1976 0x80433b832f0b7a)) (q (w 0x22d435e80071112 0x1ce444f40859136 0x228a042c0850ea6 0x22b4042889f8b8e) (w 0x22c444240859976 0x21aa5c9c0851147 0x1af445a889b196a 0x2144428b9319ce))) (q (q (w 0x20a435e8d04810b 0x1d4c1954b93810a 0xbf41c58c030e72 0x337c4258b93110a) (w 0x22b400388890402 0xa0444b84bd1976 0xa062de80851052 0x212e140889b1169)) (q (w 0x1d4c3e0886b0405 0x22b440587351096 0xa0445a85bd1976 0x2160428829161e) (w 0x22b417e889f1805 0x80e3a987391976 0x80c44285e51146 0x21400188928407)))) (q (q (q (w 0x2b9444440038406 0x80c0428893000e 0x1ef42ec8c38810b 0xe043bf87350bea) (w 0x221417e832b1806 0x32ec45682011a0a 0x16f410180071112 0x21604288290006)) (q (w 0x22240428a651169 0x19da003c203000e 0x1652001c0070006 0x7fa003c1f50976) (w 0xb8441840038006 0x7d62348cea810b 0x2e520ffc45f07f5 0x3364042420186c2))) (q (q (w 0xa060908bfa8407 0x32da170c6c71781 0x116422b432b897a 0x115e35f8d1487f7) (w 0x1aa225dc6831491 0x10ec31246a98d06 0x189636388028877 0x2e62401c5e91811)) (q (w 0xa3418c480b85f2 0x340994317862e 0x1af4354400d825e 0x4ce2238452825f) (w 0xb218cc44707ad 0xfc4f5402d8a42 0x22441143d7883a 0x1dc4844453919e)))))) (q (q (q (q (q (w 0x37c59e46a9919e 0x13c450e8bbc9053 0x14542164831967e 0x87c197484b8a1a) (w 0x91c032825e843f 0x97e0018774848f 0x196a3bac6c114a5 0x27dc199486b861a)) (q (w 0x1a842858381099e 0x166433448858d3e 0x1f363c487cc9113 0x169a449c4b70b2d) (w 0x25422d3c32f196a 0x226e33688978cde 0x1a1b9c94306e5 0x2c09840078aca))) (q (q (w 0x17e42d141318026 0x228e0948ad6913f 0x130c27a48ad89ba 0x10b428984cc916b) (w 0x27ae00186df04be 0x26a42908aa50999 0x4746224a4992ea 0x51c086817a94a7)) (q (w 0x1a5e34b8c8694cb 0x164a55ccab90b21 0x1a5256bc4af0a76 0x1643bb4ae58722) (w 0x13c02984f280b3 0x2cf61f98bae8eef 0x1a7a5c9c6c10511 0x15fa5cac90d0c32)))) (q (q (q (w 0x2425ccc583088e 0xc5ef40918006 0x1b4e00186d2975f 0x1b7a004c0030011) (w 0xc36b46df8006 0x1b7600186dc8daf 0x1d223a3c0030e8d 0xc3a147498006)) (q (w 0x1b6e00186da8e87 0xa2a39fc0030e7d 0xc383428b8006 0x275600189d48e0f) (w 0x2fd2292c0030a49 0xc3994bb78006 0xe00187028e67 0x1c0e08581171211))) (q (q (w 0x36606c80db03a5 0x36e62382f713a9 0x74e16082b50ca9 0xbde03686d30dd5) (w 0x1bae2a8850d1841 0x6c00880170fb9 0x12ac3284bbd926e 0x14c467e4bc18c22)) (q (w 0x55c2774bdf8a8a 0x182c32d4bf5898a 0x300e22c841897f7 0xfac65e8c8d0062) (w 0x40407c88569813 0x30e61af8b849843 0x16e2622c15115e9 0xa5c1d34c71846e))))) (q (q (w 0xd745554cb9851a 0x15542a8878499b3 0x4741af8b7c99bf 0x33ae50186ba96fb) (w 0x138a651c38b1945 0x1062682c3f3023e 0x34561f984e30062 0xd5a083c35d020d)) (w 0xd3f82a2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,207993875794555023565875363844),(2,8412530502476195242009),(3,9445818456958974501009),(4,1805979735667294212),(6,954862087519273109),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(21,9887797135016103903245),(22,1711436583582441549),(34,1117025213370474616),(37,130857119236286),(44,122060220457095),(66,548888),(72,3166850113202627131669033295454382120826470417),(76,118211594469529),(84,8597182655677722960034),(86,169876224393236),(90,38884340957047103400135936313234882695),(93,113260906021007),(101,186923151433795),(104,72845455256526777146785932),(108,10551960982613777358867),(109,18611342099260499994968268333337944110),(117,968373436358566035),(119,846777897163571333),(131,959366238378991749),(132,175925014814737),(151,139104932700348),(152,954862087519248519),(153,229253879308365),(160,17181909173),(173,139104395952316),(176,963857191877664901),(201,16912449657),(203,9224371956933029240979),(208,31433842382078812268691464),(213,76170591758968490734878868),(214,1153060609002840271),(216,9150584977888807780472),(227,70730204196258027511496836),(232,1531274456545304595),(233,8892402627796626940069),(240,14430126215),(250,138554573168781),(252,936862535100989575),(255,125359158239381),(256,136901949825159),(257,186922681524277),(271,1387164214124249093),(272,10773132750418941878276),(273,10773348923201055662084),(274,10773348927599370608644),(281,1878069771674361948),(285,810742502202318980),(286,1026919682631073957),(287,1026915284316102788),(288,1026919682362613892),(291,89464348038143194538647559),(292,1324114368627269638),(296,95668787273862),(298,1139543211305844895),(299,7933050320630238740614),(301,16711950517),(303,30225949706249592599789572),(307,123709488152729),(310,8597029514596345782420),(319,8117535783463230546077),(320,815235655193903188),(321,1603340298196131876),(322,125352446599209),(324,140754468716703),(325,1806001728584532012),(339,1711543788650594349),(345,126034501461787381667758092),(351,810740302977540228),(359,10551960975468025602070),(363,124825649438156246720233486),(366,9150670546281929171064),(368,132506252443855),(372,16108085391),(379,19948751844240868136501252),(395,131953274978448),(396,1711436584656183373),(404,2287666510257906286612),(405,118211795869846),(413,544992731194376212),(441,1026940575633997924),(446,1261030437329993745),(447,29058629680),(461,9335106447525834768546),(468,138551150149788),(469,131957436039359),(470,563009331076177940),(474,1801474489457164318),(477,9224218816401206665373),(489,16711983257),(491,8560316187477793742984),(492,887298196832829572),(493,896305396087570564),(494,950348591616016516),(495,124804368744580),(499,968378385436033183),(500,1459221259950268420),(509,1153060607123661005),(510,76473450475233194047455391),(514,999917328669024391),(515,117661570228358),(529,9335137997464989507746),(530,14362288214),(532,89464348029139843910148101),(533,16712081640),(534,15053020595190753755202),(536,923326993851793540),(539,932334193106534532),(541,9298244508218461790415),(542,986377388634980484),(544,119860593524899),(546,33852911673054519103692804),(553,1116968032187777040),(554,950360688592978068),(555,1139543212245295261),(587,1585320401323008017),(605,1130504673687732372),(617,3394583752918306299933),(624,139104932921569),(628,67708074096648892068446366),(642,2892073),(658,1819512527466668073),(685,9335169515514481582200),(695,9150589481488032718968),(698,968387732626989206),(701,2892057),(716,1868003),(718,15385147565158326566997),(723,3837377668280903565332),(724,139104395632813),(725,633901773859715322775500136596),(733,981902380337037398),(741,8855464068462723014696),(768,4612140932572992086084),(769,4219251282054889266484086431613062),(770,13429734148748914294828),(771,13429788193594314162220),(772,13429788191944442740780),(783,1135039063399366860),(784,1080994217999302828),(785,1135039063399170220),(786,9335137992516583047316),(790,1648378493358686254),(791,14429708423),(795,131957436039342),(797,125908511531156),(805,139103389237426),(828,1044961021927252132),(832,633895425929165597110506029140),(835,626473528607488225424522363030),(837,1153060608935706830),(843,309519165960709828213360525348),(845,1585320401457242127),(846,77682818922115706626941081),(852,9150242661430939549736),(853,14899929223),(873,1751936540138848260),(874,154487558414356),(875,1787965337157812228),(876,68725651185684),(877,1751958533056086060),(878,1823994134176776196),(879,1842008532686258180),(880,1878069770600489028),(881,229252201357332),(882,1585320400517718047),(883,563000536660877337),(884,11843318661460032880688),(885,436899197473169428),(886,3318025),(888,139104395968671),(889,7464798320405253631385951831597073),(890,3318029),(891,3350797),(892,3481873),(893,8781650096413811916950),(894,3547409),(895,175925082054687),(896,1337628469937086500),(897,9150292209824074612856),(898,118209849499807),(899,25994340227052891329839108),(902,3449113),(904,3514649),(905,3547417),(907,3318043),(908,3416349),(909,3514653),(910,3547421),(911,3383583),(912,3547423),(914,3252517),(916,3350821),(918,9445872513899875115196),(919,76473745623141671935213730),(920,68725651234847),(921,119996218156275477900419097),(923,3547433),(924,3481897),(926,1387155418031357977),(927,1769972931565568044),(928,14352044320389790793794),(929,1783483730447679532),(930,14499618272979467206722),(931,1819512527466643500),(932,1842030525603495980),(933,77380144785875131272806559),(934,14942340130748496445506),(935,8560320698775009263749),(936,3121461),(939,3547445),(941,68725986803741),(942,68726725001276),(943,3350845),(944,1004420928631373854),(945,176478126587996),(946,1531292599292960788),(952,3547457),(953,1261054627659587589),(954,139104194666718),(955,122060220211335),(956,1153060609002741965),(957,3318085),(959,139104932954300),(960,163279154626568),(961,175930249535519),(962,14610298737421724516418),(963,139104932839614),(964,3318097),(965,111225787599528250737033264),(966,18858582120),(969,1896029188494884872),(970,80273342496875),(972,176477790969876),(973,563009333559468052),(974,828755250907390102),(975,414377898989232148),(977,1585335794821480533),(978,1585335794821480477),(979,756685010740740136),(980,1026900988382969956),(981,17181794526),(982,954843394345042004),(983,1134987379439861884),(987,3514721),(988,1080944183911415920),(990,3416421),(991,3449189),(992,3481957),(993,68915560935102387431063700),(995,140754468659359),(997,963850593599782998),(998,2990417),(1000,80273342496870),(1001,684627416702812184),(1004,24764162152),(1005,3481969),(1006,1008886589873487968),(1009,810728206269186100),(1010,1135029716073283614),(1012,123709488251030),(1013,579420320474669516182225436829),(1017,657604719426961424),(1018,186931204554819),(1019,563003286044246076),(1020,1387164214124421140),(1025,307042076661112988414421516332),(1029,68727060791341),(1030,9335065928322052685958),(1034,1387164214594281513),(1044,118210788761747),(1048,7932991765587738935428),(1049,138548934582325),(1061,123314344747336099095494722),(1066,1085493419378909320),(1077,77380144848956864553394321),(1086,14430150815),(1090,633901773896640259143288258580),(1092,137454256013490),(1094,97867676246166),(1095,125906229469332),(1096,1878056573977665577),(1097,1153045214430232721),(1099,16643981399),(1101,2031703),(1103,13134590744420476887108),(1104,1130504673687797908),(1105,7859209291242790887558),(1107,8560320698774741164228),(1110,66498779337645340180627590),(1112,16712007849),(1114,999919528229519510),(1118,1117012568181407864),(1130,1878060425221546020),(1142,1085493419378278533),(1144,887298197302730884),(1146,46732801343517),(1148,1116976830361927800),(1150,4612194980714644938793),(1151,9334867750697129189524),(1152,1053966022829768839),(1154,9445872513899875238061),(1156,1116972980930379896),(1158,77380587633869427754893516),(1203,626473226892776360600414953525),(1204,828761848849604741),(1205,104465954152598),(1206,1585329197751640141),(1207,3023205),(1208,1387155418501259289),(1209,118211594543302),(1210,3416445),(1211,4612172460519632535612),(1212,1589839395522650204),(1213,563009333559541852),(1214,140753462083795),(1215,9445872506202152935572),(1216,140754468831452),(1217,118211594150041),(1218,6936791021115222950025),(1219,123709488226454),(1220,117112082432133),(1221,117112082702469),(1222,138003004956805),(1223,1387141674135953433),(1224,139104932954332),(1225,8707854093673298853940),(1226,990909030104211609),(1227,3121473),(1228,262472003637517751443241058334),(1229,140754468700348),(1230,1139534415548293293),(1231,16980582632),(1232,111225640025578959729721392),(1233,7932847631706153353351),(1234,140754199969961),(1235,101167016435862),(1236,3416405),(1237,436900846606131229),(1238,1049422284114919448),(1239,1062975421309026473),(1240,154487894032464),(1241,176478126587984),(1242,2629941),(1243,1873550777609060432),(1244,229251731456020),(1245,3449173),(1246,139102516822221),(1247,140754468831420),(1248,122060220317831),(1249,139104932864153),(1250,123709487759495),(1251,139103322210492),(1252,8412724170455587283040),(1253,140754200436920),(1254,120960574922900),(1255,3579091732646768836616),(1256,16711491737),(1257,8855126288044705611828),(1258,262470492037476332793191841836),(1259,1085498914319466658),(1260,959370087072440467),(1261,968383332164452484),(1262,120960709206164),(1263,1153060607928737949),(1264,959382182505652371),(1265,21476401200),(1266,5866771764703841648776),(1267,1139527817807241364),(1268,101715093651496),(1269,462804790350093481308189430282135533568004),(1270,1053947328648847525),(1271,3416373),(1272,9445872508950931939516),(1273,9445872508949925167261),(1274,1441214007326769169),(1275,2793781),(1276,187470289600532),(1277,436895898468261917),(1278,118211594076295),(1279,117111746961555),(1280,175930249560117),(1281,128655679652002),(1282,9445872513899069669533),(1283,29319845709414273399365657),(1284,3514709),(1285,9297843613625530097688),(1286,3449209),(1287,25300549692),(1288,8634107674520225783943),(1289,116010826121366),(1290,1139534415481462938),(1291,9445872500154973159629),(1292,139103322153148),(1293,85838345315539249942134796),(1294,12349366422),(1295,563009332753899545),(1296,68725181423645),(1297,563003283292266521),(1298,828750302635278469),(1299,169882935853116),(1300,4612100382582011887636),(1301,270245117921886228),(1302,4169419057209629024276),(1303,1711436584387518493),(1304,1017935026519163058),(1305,117111746961556),(1306,176475643224084),(1307,720660063086346385),(1308,9187433413538822389784),(1309,136901613223960),(1310,1643868844672458756),(1311,563012082606612509),(1312,2531625),(1313,77380587588826834210037908),(1314,828750302903738501),(1315,2629929),(1316,229256563695693),(1317,1044961022799683748),(1318,16712007861),(1319,33853944789819434383802372),(1320,117112082825309),(1321,6789217058628868120709),(1322,1080983771162443888),(1323,175925887344657),(1324,623994323983129723818510745796),(1325,229256563753020),(1326,3449129),(1327,13614165527149926465544),(1328,13614165527149926465572),(1329,855785096216961193),(1330,7932928713543084351635),(1331,229256563884092),(1332,8633904986695585251478),(1333,101167217803412),(1334,194069977014340),(1335,1139531116677685405),(1336,9335097462319832735940),(1337,9335106447525364908189),(1338,13134550210372348321833),(1339,137454121795771),(1340,89464348029142593159110694),(1341,10920981453922841731110),(1342,1139534965237235890),(1343,1531277205324603421),(1344,436900847075967036),(1345,1387177410411536409),(1346,563003285439946777),(1347,169333179719700),(1348,860234262098911257),(1349,34088887427092),(1350,563003286044246069),(1351,138000387637410),(1352,176480005750844),(1353,68726724927536),(1354,563012082606710825),(1355,1585329197751713809),(1356,810733700538114069),(1357,14698602694),(1358,563000536660934676),(1359,208923115102300),(1360,67102393593621030745907350),(1361,1261030437330010129),(1362,1711436584052170821),(1363,21476286526),(1364,1531305793096949828),(1365,103366442524836),(1366,1010265461698437987236408148034),(1367,1031425481885720733),(1368,136901345706132),(1369,54407860551667615931891737),(1370,194069977014292),(1371,8633927506343123763357),(1372,1153045214430617760),(1373,3023201),(1374,34156139369260889183748144),(1375,1157562008733712484),(1376,141303955292272),(1377,153940822007828),(1378,2531609),(1379,2039977),(1380,828761849185280148),(1381,71333560125763489279221905),(1382,136901815607460),(1383,154487894016080),(1384,136901949825174),(1385,9335097462319832473764),(1386,9224227824150619873437),(1387,77380144799411770892746909),(1388,279807093712985205293581991984),(1389,1585320401457291293),(1390,1950105371452669977),(1391,176480005619772),(1392,68725651243056),(1393,414377896640167956),(1394,208915598639149),(1395,193529012559964),(1396,118211795656837),(1397,2629913),(1398,270242367599198228),(1399,279249566853939220),(1400,153941627314198),(1401,140754468847806),(1402,122060220833942),(1403,176473294159880),(1404,208915598770229),(1405,563012083076472873),(1406,137454927200415),(1407,1261037034399662085),(1408,270245116378267668),(1409,1031445275242299525),(1410,137454121820307),(1411,563012082002788393),(1412,636376442466347341782939148317),(1413,235299515310100),(1414,176478126571600),(1415,16712007833),(1416,139104932970718),(1417,186926976696405),(1418,1711436585461653596),(1419,175925887311889),(1420,136904768397465),(1421,136901614051380),(1422,76169374120719644240347284),(1423,4612194980716322660377),(1424,140754200363189),(1425,1044961022799618212),(1426,118211795779732),(1427,175930249445405),(1428,169334790922293),(1429,37782916828106975731023932),(1430,562996686692261913),(1431,113260906135695),(1432,959366236432547868),(1433,1531292598487195673),(1434,1013418780964036744),(1435,123709488152726),(1436,196271215050812),(1437,123709756727494),(1438,959381083127947397),(1439,14430027923),(1440,1117010915222388856),(1441,1153058958661370015),(1442,1459212464192790532),(1443,16711983288),(1444,1044949476517675141),(1445,109413756452999),(1446,5192920848324896149781944565596316),(1447,7933045808783871508633),(1448,7785354753806716551302),(1449,6789217068524942598277),(1450,13171484235866900856880),(1451,11363757328497979400212),(1452,1153045214430601376),(1453,1153060607928934560),(1454,136904970150000),(1455,85837127803408787481796628),(1456,703178657696796512912113115156),(1457,118209849352345),(1458,1121524414547886164),(1459,169880721203220),(1460,9445872513900143747260),(1461,959382182505652377),(1462,1022420481855627428),(1463,16980582553),(1464,9445818464106740195504),(1465,8449626707038779580580),(1466,1080989263015518249),(1467,67102393539577835217404049),(1468,9150553421901131186296),(1469,1135011021691650204),(1470,1031423832416788613),(1471,140754267127919),(1472,131403989008559),(1473,77380587561783793217347746),(1474,101167217893526),(1475,137453853196399),(1476,131951059410985),(1477,1445724207446794300),(1478,238048428654640),(1479,8633904988344852693142),(1480,127557107327109),(1481,139103322226847),(1482,77380587633869427217891501),(1483,1139534415078768788),(1484,193520556818509),(1485,1878069769794920477),(1486,703177749932507118923143110676),(1487,959382179284066437),(1488,37783101282031964128772144),(1489,25300549680),(1490,9445818455308029493410),(1491,138548934918205),(1492,12148007065),(1493,77379886531457549583270047),(1494,4482939947130961613721524744781852),(1495,2150190453584585897409895756611588),(1496,7859069664260307075112),(1497,127557309087877),(1498,8560018917463640047748),(1499,307041168527758110209454997532),(1500,131949516365925),(1501,98966516506685),(1502,1008926177124515936),(1503,9445818456959444811983),(1504,9445872508952140120269),(1505,5192923331761425261497770068058322),(1506,1878069771674361916),(1507,810732055700734004),(1508,32988905996324),(1509,8560316187478465282246),(1510,12986944727637142265879),(1511,1747442840008957956),(1512,563012082606768169),(1513,4624934140076169162931527503552660),(1514,1531274456545337369),(1515,13023964332519596982357),(1516,3088737),(1517,237500686311444),(1518,77681416956056404927496324),(1519,9335047910074916995096),(1520,140754468716734),(1521,1603338648727035949),(1522,123314603042287727034376258),(1523,64079746868077093224218708),(1524,1139540462862303411),(1525,851249056633888809),(1526,1261023840260128773),(1527,1585320401323122719),(1528,14430126287),(1529,1153045214564835488),(1530,14899929235),(1531,14228070484),(1532,16644735060),(1533,77380587593332633129058480),(1534,175929444237353),(1535,175934544945193),(1536,1657386792460812336),(1537,995408230879887496),(1538,139104932864184),(1539,16711950520),(1540,959382183109771397),(1541,990909030104211613),(1542,122609909424262),(1543,1139527817807437981),(1544,1117018059497611305),(1545,1531277205727518788),(1546,7674638256169058181253),(1547,1153060607257723039),(1548,1585320401255964703),(1549,828761847977156741),(1550,1261054626988498963),(1551,990909030104211589),(1552,954848886466486293),(1553,995348850271756308),(1554,9150589481488167305336),(1555,25300533296),(1556,1153058959668265166),(1557,9445872513900143747292),(1558,5192923331761425261500518847054021),(1559,77380144830940816776732848),(1560,66527433293872),(1561,1585329197751697485),(1562,828760198239912071),(1563,37783101295547712826540085),(1564,99517547618454),(1565,13135216812939207835715),(1566,1585335794821406800),(1567,122060220809369),(1568,563003286043926557),(1569,103366241058964),(1570,122060220833945),(1571,277330608654923736974124138512),(1572,968382783885197465),(1573,131957435981998),(1574,138551283908638),(1575,139104395968702),(1576,111225344855152483302244369),(1577,139104396099806),(1578,15089778950056423038980),(1579,7785255666367503343748),(1580,1135025313731870844),(1581,4169450606599229636625),(1582,208915598762076),(1583,34156213156237184021954608),(1584,9887819639268466335748),(1585,828750302635262087),(1586,68915560935102388437680260),(1587,9335178527112722612397),(1588,208915598639163),(1589,8892375604550803300525),(1590,6198813158030546354216),(1591,1585320400987488287),(1592,8707908163811694452869),(1593,136905372770488),(1594,118211795796118),(1595,7859128219301800099880),(1596,8265136760400524206236),(1597,120960709206212),(1598,77379886531463047544144034),(1599,125908847075538),(1600,9445818463007429894320),(1601,8449437547608159789189),(1602,118211795796103),(1603,13134590746619634556964),(1604,1153054010859307168),(1605,1531276106215890964),(1606,120960574963845),(1607,16980582584),(1608,1531292599292960835),(1609,15302574180),(1610,1153054010657718447),(1611,1153054010859307228),(1612,120960574529669),(1613,1139534415078768836),(1614,1153054010859184318),(1615,9482594832821632958631),(1616,1031438677165801605),(1617,169330495365149),(1618,70126147164355531113824388),(1619,828755250437603476),(1620,125908377288852),(1621,991299),(1622,1153054009651085471),(1623,9335178530960543547549),(1624,139104932823228),(1625,139104932823101),(1626,2924853),(1627,118211594543254),(1628,103915929854108),(1629,2040049),(1630,117112082899092),(1631,139104060448981),(1632,237502900961340),(1633,175926021529617),(1634,16712007905),(1635,2924865),(1636,1153045213624918161),(1637,122060220809351),(1638,1080994217999245484),(1639,122060220833927),(1640,1950127363832848409),(1641,136905372795105),(1642,968389381894496391),(1643,16712081592),(1644,103366241099940),(1645,8449455565305607004329),(1646,139102651064525),(1647,119687567288493311217205314),(1648,1139528917520195737),(1649,1085495067438252168),(1650,138003609215111),(1651,17181909161),(1652,1013431976714674336),(1653,9224444022223850012834),(1654,1531347583196438595),(1655,125908847075476),(1656,1031445275242569881),(1657,1153045214430683344),(1658,120960574455955),(1659,77380144857966262831538351),(1660,1085493419378417797),(1661,125908376780947),(1662,981897982155882520),(1663,140751515803838),(1664,140754199945369),(1665,1135039063399170237),(1666,120960574496901),(1667,13577312605488242360361),(1668,1711436585126035509),(1669,712771),(1670,17181909233),(1671,16980582641),(1672,990910129816969369),(1673,72845344589573134576918664),(1674,990909029970133125),(1675,1085493418707820751),(1676,7933032305682778628231),(1677,1585320401323089951),(1678,1139534414944387231),(1679,125908847091925),(1680,1053966022494265479),(1681,7859141737249454194841),(1682,122060489285782),(1683,14698602646),(1684,1062977070777917636),(1685,101167217819798),(1686,70126147096801536703266948),(1687,1085495068646211720),(1688,125908376821907),(1689,828750302635278471),(1690,9445872507302603751586),(1691,139104396026076),(1692,633901773896631326170330546338),(1693,1139547611097530552),(1694,8855432568010047725680),(1695,968375086901149849),(1697,968375085223190663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752569,get4 s2752569 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752569 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35060bf80df0301 0x17c42f683f10b61 0x35162ff89d48be3 0x238a6a3c06b04c1) (w 0x43c0be4d49800a 0x5440bf4d4b828e 0xfc07083da9a9b 0x45c08583da807f)) (q (w 0x19ca070c1ef02f2 0x12f46464ba39746 0x13ba6a8c5351a9f 0xe243a44a139426) (w 0x19bc4944d538706 0x3556043841e9253 0x27526abc2151791 0x19ac4ad4d598722))) (q (q (w 0x356e392874292b7 0x2d0a6aec5130d21 0x17466a4d5f8782 0x1f563a487d499ab) (w 0x25326b0c62b13a9 0xc9c1e849299252 0x358e1b3867a864f 0x238c54a83651195)) (q (w 0x19f44cf895f149a 0x255e33b86c312ae 0x238c54285f11231 0x24dc4ab8943149a) (w 0x21044cf895f0d8a 0x218a2f8c677161e 0x145c28f89191a22 0x17942f849198a16)))) (q (q (q (w 0x17c2688c8cb12af 0x1d8c1e84b5d96ba 0x35962fb897a8ec7 0x35264a18a951a91) (w 0x4640f7854717a5 0xe4c47188630152 0xebc5d08381071a 0x153c24c86bb103e)) (q (w 0x210448c8d65157a 0x1af44af85f71a92 0x10d445585ef0be6 0xbf412985bd087e) (w 0x17644a1857d1a22 0x24a433d84e50be2 0x17e44ea40a996ba 0x301c49b44358bf6))) (q (q (w 0x14f434f40a98152 0x2a0221fc5ed0be6 0x1ad41d787ab0a9e 0x142c4df83810bde) (w 0x19d42f985ed0d3e 0xe9a2f7c5f10152 0x17bc49b843f06c2 0x17b414d8293137e)) (q (w 0xa4e2f880a90cea 0x250c54a836111c5 0x255c465829312be 0x17c42ec80a916ba) (w 0x1b6c3e440a992b6 0x84417a82628527 0x2a6054894c8537 0x1c1a21fc3811719))))) (q (q (q (q (w 0xb446a345ed83a2 0x17c6035849a8bdf 0x2f922f9c4b70b1d 0xbf432245f98e92) (w 0x1eae17e83c88bf7 0x15fc2c1850f17c9 0x4e409f86de903f 0x218e36886b29083)) (q (w 0x2c0a455c0bb03c5 0x10342dc48cb824a 0x90c53d440d8826 0x125e28d849691c7) (w 0x5f248cca0f0ce5 0x12444ea4929823e 0xabc32244918212 0x250e02b81de926f))) (q (q (w 0x190a4a6c7571945 0x2e4a23ac47508de 0x1b045f049578ad6 0x257e035826292b7) (w 0x2be2507cbaf14f5 0xe2c1994a818bd2 0x86c1994abd842a 0x1b044ef421b8712)) (q (w 0x2c0e5d4887693bf 0x9725aec35f06ad 0xe1c3494b8d844a 0x2e4e17e8c008d27) (w 0x2d72343c0a90d0d 0xe241994b5d8636 0x18642db4bd3841e 0x148428987849a23)))) (q (q (q (w 0x182c2ea85b89a93 0xec41d987429acb 0x78c24486ba9acf 0x35ae22786449ad3) (w 0xafe2db8039057d 0x35ae5f28d6b0859 0x1c9e1f4877b0e4d 0x8ea581cb031071)) (q (w 0x2a414e4d6d8c32 0x2d605480b4853b 0x2ada539c0a914e5 0x2a452c4ab78152) (w 0x27b605489ec94b3 0xe6a501c0a91405 0x2a45d5439b8152 0x2e0e0548b829757))) (q (q (w 0x29a25c7c0a9171d 0x2a40084a698152 0x5e05480168023 0x240200dc0a90035) (w 0x2a421149018152 0xff605483fc8847 0x1cba3f5c0a90fd5 0x2a40e3472f8152)) (q (w 0x31f60548c7c838f 0x34e2508c0a91421 0x2a469a4d398152 0x34860548d209a6b) (w 0x892054c0a919d5 0x2c0c46d42ad855a 0x33ae00887e29607 0x446b7c01b0f5d)))))) (q (q (q (q (q (w 0x35c6254849f1a42 0x4400d80170fa1 0x2dc63198b709ae7 0x33ae00d801719d5) (w 0x35d61048205067d 0x35de008801b0f4d 0x10a64ac3c31929 0x5c6b74d798136)) (q (w 0xe243a34d6f8022 0xe4c4274d7b8706 0x20e408088da9afb 0x3606319839a9aff) (w 0x23926c1c6190d41 0x20ba6c2c8430202 0x2a6654c88270206 0x27526c3c1011075))) (q (q (w 0x280c5314d898712 0x1b04539899a94c7 0x1adc1df8d389337 0x36363608d8b8d06) (w 0x33626c7c3b313a9 0xedc14e4cd9845e 0x1aca6c8c3bd076f 0x364e20384810906)) (q (w 0xe6a6cac6131301 0x2f04350865b05be 0x3652350c6110956 0x48c3e94bc18d7e) (w 0x35da6cac8270222 0x18ac3214d77802e 0x3cc07f86de9b2f 0x3666252859281e7)))) (q (q (q (w 0x2a866c88aa10539 0xcbc19682a90445 0x366e33788de8447 0x367643380fb1089) (w 0x7d62dc81f50085 0x280a6cfcabb0c85 0x23e45c74da1856e 0x2e1e2a78b869b47)) (q (w 0x28126d2c66f12a5 0x14ac45e4a058d96 0xa7454783ba9b4f 0x2a3e3668c2a8777) (w 0x336c5b68ad30539 0x9e413e82d90736 0xb66117808b0bba 0x253a569c7710fc1))) (q (q (w 0x145c5714cdb8cde 0x35162fe8d449b53 0x36ae295853b0035 0x18fa4a1c05b1285) (w 0x13426d6c64508e2 0x9bc0694daf804a 0x18d435d426f84e2 0x1d2e3a58baa84e3)) (q (w 0x16e26d3c53b1b4d 0x22f26d8c60d07da 0x15226d9c55f0ad2 0x5a6dac46509fa) (w 0x11e42034db78802 0x1aea6dcc41d0842 0x2c026ddc1e305d2 0x155c3fb4b01827a))))) (q (q (q (q (w 0x36fe33789329b7b 0x27526e0cb4b07b5 0x1812290c5210a26 0x12642c242938526) (w 0x371636b8d669b87 0x196a1dec3bd06b5 0x5141ab4dc78956 0x81410382749b93)) (q (w 0x373624c86429b97 0xa726e7c301079d 0x373a181c3090606 0x1e826e8c4991366) (w 0xbcc31f4add95ba 0x37561808c509ba7 0x5a24cdc53d1335 0x2aec2c14dd7827a))) (q (q (w 0x27e4267463d8c7a 0x121c5f049f9842a 0x1fe26ecc6830d6a 0xb941ac4ddb8eae) (w 0x377e2ec86769bbb 0x8ea2cfc59f09a1 0x13f445e4de1857a 0x16c46b685b49bc7)) (q (w 0x379603a89089adb 0x379e1fa82390b69 0x26fa2e5cb750b95 0x24c0484b759b6a) (w 0x27bc3fc40918366 0x36d601e82408127 0x24fa562cac50665 0x29c26f4c9450b8a)))) (q (q (q (w 0x2b742674a7187da 0x379256ec2150202 0x2b5414e4de58102 0xe943198d3495ab) (w 0x170c2d24deb94e6 0x17d46f7c7c11bdb 0x85419988850ea6 0x18c46f186b6910b)) (q (w 0x184c3088d351406 0x1a0c45989bf0d46 0x191c69a4de38d7e 0x37c665d889a8c8f) (w 0x191a6f9c66f118d 0x19bc42f46478c26 0x37de25180cc9beb 0x1a0c4428a2d129d))) (q (q (w 0x37e63eb863e910b 0x142c35183811109 0x139464989f90d06 0x4046b1883c910b) (w 0x22166f8866f110a 0x321a649c63715e5 0x22146f94b5596aa 0x37ee03581a0910b)) (q (w 0x22126fec7690791 0x2b52442cddf0d7a 0x186635286191b22 0x1a7a442c6bd1109) (w 0x267a56ac6170a8a 0x22146cd4dff8bb2 0x3806032816a910b 0x7bc5228bc702fd))))))) (q (q (q (q (q (q (w 0x380e22d890c978f 0xe9a649cdd91925 0x380c34f4e0586ee 0x25be4b785fa9c07) (w 0x3582703c2f31af5 0x5246dd4d618c52 0x2842354e098782 0x185c1f68545095a)) (q (w 0x26ce4d983d09c17 0x17ea706cdd11045 0x15b445a4e0f8fb6 0x41e18d8106916b) (w 0x36c25bec31b16f9 0x1b040d64db18baa 0x29d62e18a74835b 0x2e4a003c6c7000d))) (q (q (w 0x15dc1fe4b938ba2 0x97e1ea825e87fb 0xb621ddcab70775 0x1afc6f542d986d2) (w 0x191e32686469bd7 0x10d2326c5e91a89 0x17ac6b044358bd2 0x2d562df8b549a8b)) (q (w 0x18626b0c3d51ad5 0x30046b0461994e6 0x22141b08c8e9ac3 0x34ee2ef8d3a910b) (w 0x26961b286bd1349 0x37bc3a94885910a 0x37be4d68cc49ad7 0x226a502c3811409)))) (q (q (q (w 0x19841ad4885910a 0x384e2df89509c23 0x2a8270ac2af0c7d 0x34d2550cd9116ee) (w 0x1afc4598de31b02 0x1cb44df4b778b52 0x1aec1d78cc28e5b 0x18b63ea862c9b03)) (q (w 0x21323eac56917e5 0x373a426c82b01f6 0x9c2586c499161a 0x1ae2138c5790786) (w 0x194c2a482db09fa 0x30ac30585d50d42 0x2da41cd863308ae 0x368a16dc6bf0d06))) (q (q (w 0xd7c18d8b7d1592 0x2e46fb44579166 0x20b407d884e8ca7 0x30ae081885e8d43) (w 0x368e41e80fb10bd 0x378e17c82f30e91 0x12d41cd86330ca1 0x1a0c35f82db16d2)) (q (w 0x19941aa42db8c16 0x27264e489329bef 0x385e41d85c11079 0xf7a70cc5c110b9) (w 0x386e00b801b0022 0x37e26f4cbb91bd1 0x9226fcc5cd0126 0xb4439f872b0092))))) (q (q (q (q (w 0x2432024c3830712 0x367c2c142498d0a 0x1cfe01e84e28e57 0x5b23a7c3f90e9e) (w 0x24144c0478d8f1a 0xe0c29249058d06 0x367e3fc8944921b 0x381e1e58e07079d)) (q (w 0x22f2145c28b0769 0x10821dac52d0a7e 0x44c3f14e1d8952 0x388608989089c3f) (w 0xe2419982a107a1 0x5c00d83d88543 0xfe61fc83f70882 0x1bf606486fd0f75))) (q (q (w 0x98a700c13f1c01 0x33bc5214327864e 0x37ac4f94e238a6a 0x1dc439b83269c4b) (w 0xec01a80cc864f 0x389e33688448077 0x38a617e8301101d 0x29061318a410665)) (q (w 0xfc42ea8d291951 0x12fc26d4d298c16 0xf0c69c4e2b8a5a 0x2b43fc43c38d06) (w 0x2b140b640ad81f2 0x38b665a8332958b 0x107a64ac5791929 0x127c2c64e2f8942)))) (q (q (q (w 0x38ce06f812a9c63 0x16aa71ac4a90b19 0x11041ee45ab8a6a 0x32b464a83b69c6f) (w 0x147628e8584876f 0x30c2183c3070539 0x147264ac2fd0ba2 0x1a4420451d892a)) (q (w 0x2fb60348bec995b 0x255257fc06915fd 0xbd41e84b939726 0x46c271438f871e) (w 0x12b42518d769c73 0x15fc2888be49c77 0x177421045118b06 0x19ca71ec3f10116))) (q (q (w 0x198c5384bd997b2 0x3f407886de9c7f 0x17741f8841a9c83 0xe84531839a8837) (w 0x292a531c31b06ba 0x17144214e438bba 0x38fc4de4e45907a 0x107423c8407002e)) (q (w 0xfc40458e3d1c56 0x217c2e288649c7f 0x392600883dc9c8f 0x3472725c11f1a59) (w 0x105a1e1c6c10786 0x26fa029c42100a6 0x4a43e94d1d8702 0x128425580109c9b)))))) (q (q (q (q (q (w 0x17ce0f985f29c9f 0x2eda4afc2ff12bd 0x25bc6434be397c6 0x26d440a496f8b86) (w 0x39461c58d56936b 0x384427a82e51895 0x394e35b86b90cbe 0x255272ac56509d9)) (q (w 0x1af4361895d15f6 0xd2c35b4e578bd2 0x19fe2b2867f1cb3 0x4400b801b1759) (w 0x137465e856d09e2 0x245c57a832b097a 0xcae076810101f2 0x24c3eb82fd0c7d))) (q (q (w 0x24e2f585e90b9a 0x197c35b834b180d 0x2be25d6c6c50bd7 0x85414187c10ffa) (w 0x327c5684af98bd2 0x2be44708b5d1872 0x2b1c46485c30cf6 0x25740a883d31282)) (q (w 0x24a264fc367191e 0x177c4aa49298102 0x25745498cc505fa 0x17a43f4834b0f0e) (w 0x23841b288c90aca 0x19ac4a54e5b86c2 0xbf456388c89cbb 0x1b0c4ae89551526)))) (q (q (q (w 0x397e2f4867b191e 0x2d1c56380051191 0xb0432386209cc3 0x2b343bf812f0b5a) (w 0x23822d6cb211706 0x301c49a8e5f1cc2 0x2552310ce5d12b2 0x17642ef89410126)) (q (w 0x404542895d133e 0x1f141958dda8127 0x8543258283068e 0xd9446489410b32) (w 0x2572141c36111c2 0x17644a0828315f2 0x245c25e86770b7a 0x23244708e570126))) (q (q (w 0x2562049c36506c2 0x249c04982838cd6 0x24e41f86211296 0x14e400b80110f29) (w 0x22a45fa8d251a72 0xefc2b28be10d06 0x1dd43608be10906 0xa0a195cb370aca)) (q (w 0x287c470464786c2 0x245c195895d0c8e 0x24d42b285e915ea 0x13ac72d82828657) (w 0x191e25e84ec89d7 0x13ac2768bad0505 0x24c49a832b0aca 0x252c493883f0c42))))) (q (q (q (q (w 0x19ac64f89588127 0x24e493894b0126 0x1602141c10102d1 0x1602195c74917ca) (w 0x2c2445c44eb8ab2 0x236a310c36b06da 0x214447486210d8a 0x3314461462186d6)) (q (w 0x138c72584da8eff 0x20fe17e8e508f2b 0x18fa454c66f1229 0x1a2a493c5f70b9a) (w 0x6e40cd49358d82 0x1a8c0ec80e706f2 0x12d463f8e0281cf 0x34920cdc5290d0a))) (q (q (w 0x66a073ca1501ce 0x287e48e819b897e 0x24b450a81d91a49 0x16442c68a1f110a) (w 0x377c70141d98a52 0x2be63428529096a 0x766294858d03b2 0x14a42c881db1685)) (q (w 0x22641e141db8d0a 0x1a140ed8a150a12 0x76629481d90cda 0x19ac0dc8a151249) (w 0x164434281f70d46 0x163425b888503b2 0x1a1407341db8a52 0x2f82073c5290b22)))) (q (q (q (w 0x1744374437786ee 0xe9c16c88c107a2 0x2e541c085f506ee 0xc04351869f1c06) (w 0x7c407388991256 0x1644342843303b6 0x163425a8885091a 0x19ac40e41db8a52)) (q (w 0x14a40ed858d096e 0x39c57c892c83b7 0x76c44285290b1a 0x7dc34083a681cf) (w 0x1a8c25b8a1f0bb2 0x14a42198b951c06 0x383a0edc4b50d0a 0xf4445f876d0ba2))) (q (q (w 0x7dc1d3830105b2 0x76c1c08895102e 0x164428483790372 0x66c48d81d9091a) (w 0x2e5470180e7096e 0x1a8c2c684b50866 0x1a14294869f0bea 0x243c3368a1e83b3)) (q (w 0x380c0ec84c31bbe 0x163425a819b0d0a 0x19a2073c0e70a52 0xd6a0cdc2090416) (w 0x221446c41d980ba 0x19b444c41db91ae 0xdde1ff84ec85b3 0xdda1bcc5631c61)))))))) (q (q (q (q (q (q (q (w 0x2ecc1ee43778ac6 0xffc1bb86ab17ea 0x2fca1d3c563093e 0x157407343c38ac6) (w 0x5b401284d48d03 0x26a43dd871301fe 0x17742dc40258f62 0x55c1ec46e987e2)) (q (w 0xe544c74a1f82be 0xa9c6348742931f 0x2c26600895495f3 0x1a924adc56512b5) (w 0xbcc6234b438d06 0xf7427642f185e2 0x9fc00e4bad87b6 0x142c28b851f0f5a))) (q (q (w 0x1d243e78608803b 0x2fce1b38c0684ff 0x19ec14086af00b1 0xc6c0a8835715a2) (w 0x2b24501405986ce 0x243c0a88ad100b2 0x22a418d8367112a 0xa061ca88fc80b3)) (q (w 0x335a568ca95123d 0xf4c4894c9f86ce 0xd9c647891f152a 0x274445f805911ae) (w 0xf2202ccc9f1236 0x15b467543c9871a 0x174c6524ddb8ae6 0x11062958440994b)))) (q (q (q (w 0x22625b1c36716c5 0x2d8e4598b630cde 0x20aa707c6bd1925 0x66a415c8a516c6) (w 0x14ec220419b897a 0x66e341819a8883 0x24623bac5650ee9 0x19ac4524b638726)) (q (w 0x1a0c35f8b689c97 0x33a629d8ce89ca3 0x78c24284890df5 0x1bee725882a8913) (w 0x82c10285d51495 0x1d463a88a2e9057 0x2c8a517c53316b1 0x16cc311820b040a))) (q (q (w 0x82e1058205051e 0x40442688ff1115 0x58c102820901da 0x3c72589088413) (w 0x1a42426c0150032 0x19ac3e848ff8a1e 0x82a5acc9091647 0x22418a420b8bb2)) (q (w 0x81414782791b96 0x682147c295040e 0x2b34445431585fa 0x2b361028381071a) (w 0x221c2f28365051d 0x1ea445b8acd17a2 0x6431c884d0416 0x1fca105c015001e))))) (q (q (q (q (w 0xbac18082770112 0x81400a800f0032 0xbf444385e5040e 0x8243fc4207909a) (w 0x1e9c44a87a90fc6 0x2b1c0cd8ddf0282 0x27bc33787cb0d7a 0x81c42683cf0ed2)) (q (w 0x54007820b0fa2 0xebc707419b8032 0xa5431c820b0336 0x2bd20cdc6fb109a) (w 0xd9460342078aca 0x82e0ae888c8413 0x2a82147c30107a1 0x66c5d6429582ba))) (q (q (w 0x16f44cf47a98aca 0xf741ed80988fe7 0x2962426c19b0133 0x28341b986730b7a) (w 0x2f721b9c7b312f2 0x2eb23d9c1410636 0x306455648958aee 0x283618d864a92f3)) (q (w 0x153c48483730afd 0x1ebc00e84ed0f66 0xf6c1ec83df141a 0x10dc3d48bbd07ba) (w 0x18e40cd843d0862 0xf645288a8c803b 0x2a143d6819b07ba 0x13c42a781510fa6)))) (q (q (q (w 0x2ef41ee83db09da 0x10f421884370f52 0xdce00e87e30336 0x1eb23d4c5c50fa1) (w 0xcec076810109be 0xd1c64789090f52 0xf641ef81350cd2 0x1ebc341819b07ba)) (q (w 0x13c400e87e306e6 0x1f4c0cd83dd07b6 0x176452c401d909a 0x7433785ba86e7) (w 0x66c2188437087a 0xad45b9401d8fa2 0x16c501835a856b 0x1ea636080e687b3))) (q (q (w 0x1eb620b88a714b1 0x1f2a3d9c11f09bd 0x1f2a3e8c10d023a 0xcf23e5c145029a) (w 0x4400e484d8242 0x348400d88a794aa 0x165c2af8a518952 0x295636285911572)) (q (w 0x2ff2546c1011601 0xe4c4cbc699132e 0x16ae2d58a42955b 0x197c2308c2d0ced) (w 0x118626e84e312fe 0x16123c0c78104c5 0x16bc120497f8a36 0xfc41204acd8082)))))) (q (q (q (q (q (w 0x2dce5fe8ac09603 0x2c0626d8c8d1601 0x2b342ec8db509c5 0x1cfe020873e959b) (w 0x2b345eec3f11a59 0x2b3639f82411602 0xf22580cbdd1951 0x38b464343c985fa)) (q (w 0x17dc4008d0897bb 0x10401e84de985b 0x121c2794db5897a 0x14bc00844878906) (w 0xda46534dcb8a82 0x2d5e07c8b56994f 0x12724f0c4c113c1 0x396e2c2857f08de))) (q (q (w 0x34922d3c2150b4d 0x1b3c2c64e5d8aba 0xfcc3d94e5f894a 0x398629784dc8f67) (w 0x176465486630b69 0x14dc2c74e6387e2 0x130408a84dc9ccb 0x25364a687ba9ccf)) (q (w 0x744032845104bd 0x2fb40b681b309aa 0x3ec388871b1412 0xf407183da83a3) (w 0x39a6005840689ab 0x14ec735cbbb132d 0x23742c685f70a16 0x176420788e519d6)))) (q (q (q (w 0xd2c35c8d0d0906 0x1a0c3f48e5511d2 0x1594362865f0d12 0x343660382091172) (w 0xd2c24385df0c6d 0x343435b86b3077e 0x33142b286c5180e 0x359c17683ce9a1b)) (q (w 0x1e0c15387330e86 0x1ec43b8871312ea 0x15dc3d188710f76 0x145c47088d30a9e) (w 0x1a4457286049cdb 0x39c66b383ce9cdf 0xb42c28aa514d9 0x18546e34a6d8a2e))) (q (q (w 0x39ce0a384f0954b 0x39d621784390a95 0x71e0e383ff0021 0x13f423d845919d5) (w 0x39e608b81789cef 0x23a273dc66f11b1 0xd144444e7d9bfe 0x23a435e867b0d06)) (q (w 0x33aa1a2ce7d097a 0x1e1c6ec856d19ba 0xd1647486bd068a 0xd1473fcd9b11b1) (w 0x7760ee8594868b 0x23a41a28d0d03b5 0x3a0e4d288e89d03 0x19ec1a584871851))))) (q (q (q (q (w 0x76c35e86831622 0x1eea742c8e9068a 0x376c2bf812f087e 0xd140ed8e850a9e) (w 0x239417e83af11d2 0x3a0446d8e831172 0x222c3418d390a16 0x23a468788e90d7a)) (q (w 0x343c649443f877e 0x34e6474843f0d7a 0xbf45fe8ad30c7d 0x264c2fa89a51172) (w 0x239446f85450b7e 0xe0469c86331972 0x2bcc6ed8627025e 0x39f446e843f0f0e))) (q (q (w 0x19c435e834503b6 0x2c09541db91d2 0x85c07f81a0868b 0x10fe2918aac8343) (w 0x21445dd8a91164d 0x26962df85a29327 0x12644d84d398bee 0x1c0421449b19546)) (q (w 0x312c2764217842e 0x235a380c6b70cbe 0x1d244bc4e7d987a 0x351e17f8d4692f3) (w 0x30ba740cb1511b9 0x141c3344c2f8956 0x37c07184ef0a0f 0x3a607486689d07)))) (q (q (q (w 0x2352742c66b11bd 0x235639285f70442 0x34925eccbd90b09 0x25f44b94e8782a2) (w 0x2a6454e81da92e7 0x149c29588d71776 0x236c5f981db0a16 0x33aa54ece8511ce)) (q (w 0x236c22c8a9d093e 0x11f423c8972953b 0x239c20786769d13 0x3a2e73f8a9b1d0a) (w 0x19c062802702d9 0x3a2c2518cea804f 0x17dc6ea406788b2 0x12842ec88e511ba))) (q (q (w 0x19dc2de80671022 0x33ac2c287b50fb6 0x123428584591d16 0x3a1447381db153a) (w 0x3160438bc680cf 0x32a41f8866306e5 0x11e43238546978f 0x34922a3c4590872)) (q (w 0x23642a38ceb02ba 0x1a3454e857d1b36 0x39dc74288e703b6 0x2d841e54e8b88b2) (w 0x2c944288bbb01da 0x39f40ed850b0a5e 0x1dc438e87b70b02 0x76c28588010ffe))))))) (q (q (q (q (q (q (w 0xd9445c4b6191ce 0x39f647383cf05fa 0x28ec45887331171 0x234c3898e7d1ace) (w 0x30f2458c8e711c2 0x239c0ed88b10f76 0x1dbc3db8c3c9163 0x239c0ed880b1162)) (q (w 0x22c45a38e809163 0x239c0ed86c311ca 0x17dc2dc88dc9cfb 0x38cc01e86990bea) (w 0x19f45928bbb0c42 0x2d8473e88d70a5e 0x3a2c43886c311ca 0x13b4692840f0812))) (q (q (w 0x23642a38ceb09fe 0x2a742be80671b36 0x3a1447381db0d1a 0x12342858e7708b2) (w 0x102633588e680cf 0x222c0e38e2f19d5 0x188674288e689ff 0x2d863468a9d83b6)) (q (w 0xd3e333834f09e9 0x13ca573c50b15cd 0x1d420c4ceb838e 0x38be25b8cc89b37) (w 0x315a49ac5651269 0x15cc6294c578102 0x7a414a4c538c62 0xc8c0ab8356852b)))) (q (q (q (w 0x1dc200841a9cef 0x27f625e89fc8837 0xfac20c806709b5 0x27f40278ccb1bb6) (w 0x2e7a4fec4bd0806 0x49470f4b9f823e 0x2bd406f83da9c3f 0xd12667c647199e)) (q (w 0xfc28443458026 0x1a24614403f89b6 0xfac70f84e29cfb 0x11cc4ea4e8193fa) (w 0x214428f88e888e7 0x376c2858e8116c2 0x35625b0c56511b6 0x1e0c1e783d10766))) (q (q (w 0x1de635f87789ab3 0x12f46468ccf13b9 0x3a2e35f8d8a9d03 0x3a024ebc9d70151) (w 0x2d865b0888b0a16 0x11aa746c41309e1 0x3e442c42bf857e 0x389c41b4e8f906e)) (q (w 0x4dc09d8dc49d23 0x4dc09d86d69b8b 0xecc1d886da9d27 0x7cc29b88929d2b) (w 0x133c226825e9127 0x131c518425f89a2 0x66c41588ae889b 0x1ee600e87b8898f))))) (q (q (q (q (w 0x29f20cdc19b115d 0x2bdc5fe482b8986 0xd7c6e48dc0915f 0x2582518c31b16fa) (w 0xe841a04a7d8cda 0x14fc3524af7846a 0xc6c5648a689b93 0x44409187b89d2f)) (q (w 0x20d444288369d33 0x22fc44288c09d37 0x344611a8d109d3b 0x213a1fcc3f90b61) (w 0x3a7e45f88d11442 0x24744b28a2110cd 0x2474442892c9d43 0x118c22e82be9d47))) (q (q (w 0xd12231c46708d2 0x12fc26f84db0a5e 0x43c08f843688d3 0x27b619089ec821f) (w 0x2c9a726c1151c99 0x12ac2104ea585f6 0x2752754c3eb1d4f 0xf2c34c82cd0892)) (q (w 0xb361538c6907a2 0x2be657c82f31b2d 0x3aae29385331179 0x1ea23e5c1510f95) (w 0x81426a47a98abe 0x13560938e1e840b 0x38d270fc1211c99 0x17546174e358a66)))) (q (q (q (w 0x16ae36585aa985f 0x3a22726c4c51ce5 0x1af42d64e738ae6 0x12262bc84888b5b) (w 0x25ca13fc5e904fd 0x11ec2a349738ae6 0x2a860f48aa08a8f 0x169a16dc5d505b5)) (q (w 0x35d474b45a78b86 0x37be6f788449aeb 0xbc26fdc2fb1bf5 0x1a40d04287850e) (w 0x36e14380da8343 0x21e2143cc5d0599 0x2522166c87b0b82 0x254a178c9530b82))) (q (q (w 0x171443f4e898b8a 0x4044744e9790f6 0x132c52d48e9908e 0x3a244b14a5b871a) (w 0x3ab65018ba49d13 0x280a52bc39114ad 0xa345bd4e4b9c96 0x13e627c869496f7)) (q (w 0x244a34ac5651b19 0x2a26c6c923110a 0xa5e14882970c6e 0x3abe0a3814f0fb9) (w 0x35ca67ac11319e9 0x1b2c29e8ab90f52 0x3ac6492866d12a2 0x161c073849f1ae5)))))) (q (q (q (q (q (w 0x254436583fb1d62 0x249444289150cda 0x165c0df89c687f7 0x254429e86cb07f6) (w 0x16aa0dfc9250cda 0x24544a881bf1a1e 0x6fe49288850cda 0x12bc49a43fb8aca)) (q (w 0x14f421783fb0b1a 0xde46b943fb837e 0x6fc29e868107f6 0x177c66941bf8d82) (w 0x1a24207867e87f7 0x39cc6b78d251676 0x161e36285650b1a 0x395233fc65f1cb1))) (q (q (w 0x159436284f30bd6 0x271e5f988468bd7 0x15943628cbb1851 0xa3411e4b3b885e) (w 0x1ebc35c87010086 0x5045fa834b001a 0x104c2c6853b08ce 0x38d46b883fb0816)) (q (w 0x271c0b186c51bbe 0x197c3f48c070866 0x2cec6728cc50bca 0xdda11ec5eb0aca) (w 0x301c2b289870cfe 0x102e2958d6f0d8a 0x17ae57a8e5d0a99 0x197c34481c709d9)))) (q (q (q (w 0x1b14603834b0d6e 0x22dc20585eb0aca 0x8f611e85870aca 0x102e4a9866f125d) (w 0x20473c423d847a 0x105c22f8bca8b0f 0x19fe3628d5e8bd7 0x3312380c6c51c5d)) (q (w 0x33a40e349c78bb2 0x65429585089677 0x12fc2938c7e832b 0x334e35783549797) (w 0x199c33a8b510d56 0x1a242b886b68ceb 0x2e7c3338b528ae3 0x144666f851096a3))) (q (q (w 0x2e7e00186d70dbe 0x33960a781470f5d 0x265625f85271329 0xc6c08e810d1b81) (w 0x35c62ac874c9adf 0x4343d784031061 0x329a1b4cce506d2 0x20c66d2892f02a2)) (q (w 0x3694497811d06d1 0x53c69943699062 0x329e2ac87849063 0x51e0a384c50fd1) (w 0x54418d8675169d 0x34041b58369116e 0x25946d2892f1632 0x100420f43698326))))) (q (q (q (q (w 0xe04106869686d7 0x1a5e2fb833d067e 0x23945dd82fd0ec5 0x32f44fe8cbb09aa) (w 0x188457a854f1bb6 0x4d446b84bd16c2 0x5a4656816c916f 0x32b665d88e69777)) (q (w 0x15442168be512fd 0x71a40fc81f0aaa 0x3b432384f7197a 0x16140b4854f17ca) (w 0x1edc3b5870d0afe 0x2d8444584bd0ede 0x1dbc3db881f11b2 0x22dc46b88e111a6))) (q (q (w 0x1dbc3db881f11b2 0xfa246cc8e111a6 0x25b45f28c13162a 0x236428b8773187a) (w 0x26a43be88d311c2 0x1dac386876912ea 0x32b246cc76f0f6e 0x325a4bfc8e51d0a)) (q (w 0xc045934ce58d8e 0x1d063a08bce9a03 0x359a5e7c7331ce1 0xbf44c94d338e66) (w 0x145c71c88d69327 0x28ec0624e2f8a16 0x375440881631326 0x236c2e68a9d0bee)))) (q (q (q (w 0x31674288e717e6 0x264e428851f1cd5 0xf844c98e2f1629 0x17342fb87bd0b46) (w 0x3a144738bf311b6 0x2a7406287d712ea 0x235c5b08e7a818b 0x2c5454e88df0a2e)) (q (w 0x264e6638bfc91cf 0x2d1251dcd0d1cfd 0x1edc2fd8d611832 0xbf43fe87ff0fb6) (w 0x1f5c4ba88e6968b 0x28ec20448e7924e 0x2d8446b440991be 0x239c54e4b618a2e))) (q (q (w 0x239e20488db05fa 0x23fc58a851b1a89 0x2d1414548ff8bee 0x17343fd87bf0b46) (w 0x1d1c3bd87490bee 0x1d2446c83cf11fe 0xe4447386290c56 0x102446d8bd1070e)) (q (w 0xbf410b88d311c2 0x17dc46f80c5105e 0x237410bca9d0b9a 0xc1a204c8e50bb2) (w 0x198c3d64307861a 0x2d840ed477b89da 0x23923d6ca3b11b6 0x39b40ed48d3842e))))))))) (q (q (q (q (q (q (q (q (w 0x32f246cca3b11b6 0x235c45b84bd15e2 0x2b1c45c882f11b2 0x376c2bf87bb0e26) (w 0x1eb42a78a3b11b6 0x334c6b148e183b6 0xd9c278866711cf 0x2372470c8e102a2)) (q (w 0x1b0c47280c507a6 0x31656388b91ac6 0x10843b580610f25 0x214403385d9164e) (w 0xbf426a84db11ba 0x25fc4fe83eb042e 0x235c45b8cbd01da 0x376c062882f11b2))) (q (q (w 0x22e40ed8a3b11b6 0x31647084e7158e 0x386201808701c1 0x123445844d589e6) (w 0x1f8c2558b4889cf 0x131462b8403038e 0x222c27784f31a4a 0x85c47285df02a2)) (q (w 0x2b1c45c83d311ba 0x19c465646c3818a 0xfd45fa87e28f27 0x1e4c472821711ba) (w 0x31456388b90806 0x237427f88d28f27 0x287c1fa803507de 0x1e4c27684f30986)))) (q (q (q (w 0x31456388b91116 0x235c273842089ff 0x188c2dc8db50066 0x21c435d8637051a) (w 0x1974692815d0696 0x1eb44458373038e 0x1f8c1ff8a3b11b6 0x19c45a38bf50806)) (q (w 0x239410b88dd0ef6 0x31427f8ac71172 0x257a1b9c1db0d1a 0x235c1068c3d0a0a) (w 0x19c22d8d1f0b72 0x126410b88dd03b6 0x316a033ca3b11b6 0x1084019840d0bea))) (q (q (w 0xdcc5c8881100ce 0x2fd43f188df0b8e 0x85c46e877b0806 0x236c0ed868d11ca) (w 0x31445c87ad1476 0x13fc56386c3105e 0x177c20440679976 0x39fc56388b900ce)) (q (w 0x136c566867880cf 0x34b40198a4a818b 0x174c21541db8cc6 0xdce307886a842f) (w 0x1f3c21686051ab9 0x34604f80d08813 0x1612206c7330f09 0xbb43a144e78a3e))))) (q (q (q (q (w 0x19e033862089ff 0x311a143c2870b09 0x17c41304505805a 0x188621c8e7c8be3) (w 0x19e65be87cb12d5 0x129435c8da10cad 0x14e42dd85690c62 0x2a3c3058b690a52)) (q (w 0x3662361c6831132 0x15a42dd477b8ad2 0x146448f47938abe 0x1f8e3668a168f5b) (w 0x33a408c35f1ae9 0x15cc612409b8136 0x12ee25d8066905f 0x348a0b8c17116a1))) (q (q (w 0x1882428c31b06be 0x44c3dc486b8ada 0x4944c44871824a 0x1d463a88b569117) (w 0x276a0cac5610329 0x65e344856d032e 0x15862d0844f149d 0x4842d0c5331399)) (q (w 0x22de20084169163 0x326245cc66b129d 0x32145f887b91a7a 0x2d3a469c4bd167e) (w 0x28943dc8323098a 0x1e760a888310f3a 0x235e02e80510831 0x23660af81570f71)))) (q (q (q (w 0x153246dc5651d59 0xffc2b183790c8e 0x10921bcc42f0872 0x175464048dd8cda) (w 0x15762ae8c9691bf 0x1812470c66d1249 0x1126224849d0f9a 0x215a1b4c369108d)) (q (w 0x248224ec5170a3e 0x7443b746058cda 0x25c2472cbfd0f9b 0x16441a48ff8706) (w 0x1ab6356835480b3 0x246a4bfcb0f108d 0x26264218963150a 0x2a4a4e6c23d1279))) (q (q (w 0x33d400e49fd85d6 0x12c42cb4a179932 0x165e2a8897a8963 0x19a3a4c3910e91) (w 0x2a5442e425b84b6 0x215c442885892f7 0x2a3e1c688909477 0x37e240fcbbb103d)) (q (w 0x1241314a9d8bea 0x1cd45fe83cf14f6 0xbf42e682150ed2 0x1cd656889128093) (w 0x19a53dc6bd0f8d 0x14033472f8e5e 0x2b1e54a892e800b 0x318c0a280790039)))))) (q (q (q (q (q (w 0x2ab200ec17b0302 0x2a5449840798a3e 0xe2c07c8a2c959b 0x14ec295801095a3) (w 0x2cfe5428004962b 0x215e42b812317cd 0x27525a2c2fd124d 0x1d946d24b4f805a)) (q (w 0x4541a04b51910a 0xc044d94b61863e 0x15d60a585749367 0x23125b4c4bf1cc1) (w 0x362a3aec75d0bee 0x150c42c4b918d7a 0x2c546d583da97a3 0x2cb61c98b2c97cf))) (q (q (w 0x12a424f8d211c91 0x32b60088e36984b 0x2182663cd7d11a1 0x17a44ae895500f2) (w 0x255617e8b2690c3 0x11525d5c2c91755 0x307e60f81290e7e 0x2aa669c39310b1)) (q (w 0x2ae06980cd0572 0x14ac15cc017114d 0xae2453c53b1b56 0x7cc25842b98036) (w 0x18061f186008963 0x2c9a656c0171959 0xae23e6c3930f9a 0x1af409786a309fa)))) (q (q (q (w 0x151415c4d0d8d06 0xe0c54545458a62 0x14b429f82b89a47 0x3496542890e8a7f) (w 0x248269ec7351235 0x15ec6e14d259a4a 0xe541d64d6186fa 0x2ae42af82b89afb)) (q (w 0x35f255cc4b10b22 0x1f544534d7d81f2 0x121a3eac6c514aa 0x24d43ba8e7303ba) (w 0x11f45a641dd8aca 0x188461486b3085e 0x19142238d44914f 0x16fc61b44478c7e))) (q (q (w 0x13140aa84ee94ab 0xe54513898e82ab 0x34841b5498f8a46 0xf844d2436b8572) (w 0x36e40058b00969b 0x176426f8c571632 0x36e258ccd3107e2 0x150c64c4c3787e6)) (q (w 0x31c615d8c709b33 0x1a14296803f09b9 0x1a162b68d76807f 0xdda4a1c943080d) (w 0x10cc1244dab897a 0x376e2af86208493 0x366a124c52d0491 0x136c5d884590806))))) (q (q (q (q (w 0x366e1f584bd0356 0x28ca54fca9f0cad 0x3bc0334df98236 0x15e62bc8d6881df) (w 0x15d26b4c65f09bd 0xffc68c457587fe 0x38be33588c69a33 0x1e9a3cac3f10f29)) (q (w 0x12f465e8c091052 0x136c0278c029053 0x35dc63a83eb1052 0x20a654d84bd17e2) (w 0xe34093c12700cd 0x35da601c68d198e 0x2302604cd27196e 0x19bc4604e379be6))) (q (q (w 0x39562b18e5e9c93 0x1ad23f1c4af0fc5 0x1d2a67bc63319ee 0x235457c474b8aee) (w 0x29345a385bd118a 0x2a1446388c906c2 0x1dc4012880b1566 0x1f6c3d889750f76)) (q (w 0x22fc28b85850f6a 0x23564688cbb119a 0x374023802105ed 0x286c0d7816902da) (w 0x2cca57cc7130e3a 0x331c3508af90f42 0x234428b88bb109e 0x57c33a46a182c6)))) (q (q (q (w 0x231434b8e9903c2 0xd84526831b168e 0x235424c86a10282 0x32ec46688c7110e) (w 0x22fc46885171566 0x7bc1b3801c8ceb 0x95a00ec7631c52 0x30fc50984f300ba)) (q (w 0x31b400e405d82a2 0x199c66a838d1d3e 0x25ac1aa835900ce 0x54402e854f0d5e) (w 0x234445f851706ce 0x32ec4668d63105a 0x19a00ec675105a 0x46c6cd42578d2e))) (q (q (w 0x12f465e84330afa 0x288c4274433803a 0x19d61f58c7b0a82 0x19c63b84031051) (w 0x32f4219882d0cea 0x3924468801d097a 0x8436b4433918e 0x286c09f813919be)) (q (w 0x1c6c0b4816d0f4a 0x1b8c585870b0f62 0x464033467581f2 0x53c65b86848233) (w 0x22fc25e8bb11996 0x35dc2b984048d0b 0x4343d3814f1a4e 0x145c36c8067023a))))))) (q (q (q (q (q (q (w 0x23446f988c10d0a 0x33aa202c0ed0866 0x221c6938d770ae6 0x1a5e4d487648d0b) (w 0x234434281351b51 0x101441680ed0866 0xecc0e6832a880b 0x1e0c1e881af05f2)) (q (w 0x1ec438d88cd1402 0x1b8c5858cbb0ed2 0x213c2a5850b09ee 0x1e9c0338125191a) (w 0x22ec06f815f18ee 0x12f4076857d1192 0x10cc43e886f1806 0x30244688405117e))) (q (q (w 0x10cc20288bf097a 0x7940da81e2824b 0x4960928e36836b 0xcae24a85fd12ed) (w 0x1a2469380e90f4d 0x20a42cc8d770806 0x12f431d8bf107e6 0x49400e8b250866)) (q (w 0x3a618f8066803b 0x115433e85af18c9 0x137433384e3183e 0xc7e28787f6824b) (w 0x1016463801d1c91 0x15c202ec36700b9 0x277c03344338782 0x148c1c98cc089ef)))) (q (q (q (w 0x39406f87e88b5f 0xdd40e5828a8bfb 0x2c9c1e5816905e6 0x6bc38987711016) (w 0x6ca342c3930e3a 0x1a862918cc10e3a 0x19a1cfc39f00cd 0xcfc0334227844e)) (q (w 0x1d964b48066867f 0x19a3d2c96b00cd 0xd84033433d867a 0x486090806686c3) (w 0x19a1a0c34100cd 0xc9409543438686 0x48e09180668257 0x19a088c11100cd))) (q (q (w 0x454033410d821a 0x47608e8066822b 0x19a19bc33700cd 0xce403341298252) (w 0x8b611680668673 0x19a46ac98500cd 0xd7c033435d86ba 0xc6e18d806686bf)) (q (w 0x19a19ac33500cd 0xe64033431d863a 0x8be11780668733 0x19a11ac23500cd) (w 0x263403342398472 0xdbe192836e92d3 0x90211dc3250475 0xc941d44241864a))))) (q (q (q (q (w 0xe8e1d180668753 0x19a1d0c3a100cd 0x2aac033496b933a 0x261655b806692ef) (w 0x19a4c6cab100cd 0x2ea4033499d9642 0x28065b5806693bf 0x19a509cac900cd)) (q (w 0xe6c0334a4d963a 0x2aae5c180668737 0x19a558cb8f00cd 0x2d4c0334ab3970a) (w 0x2b265b68066956f 0x19a57ccc0f00cd 0x108c03340eb81d6 0x16a62d480668847))) (q (q (w 0x19a1fec3fd00cd 0x262c0334b1d9886 0x1fae3f580669317 0x19a590cb3100cd) (w 0x306c03342018402 0x1c1638280669663 0x19a5a9ccf100cd 0x1a740334aaf955e)) (q (w 0x2dae64180668d3b 0x34b23e1c7c300cd 0x2ba40334b6d864a 0x223e447806695d3) (w 0x19a535ca6b00cd 0x299403348ad915a 0x294e529806694cb 0x4c2451c8a300cd)))) (q (q (q (w 0xc940064131864a 0x41e0838066801b 0x19a5c1cc3900cd 0xc9465c4b7d96fa) (w 0x1a1e3438066970b 0x35fa5aecb5d00cd 0xc9454c4b8f864a 0x2ea66ca80669533)) (q (w 0x36121ddc3bb00cd 0x33640334bb1864a 0x2dde5bb80669807 0x19a604c3251ad9) (w 0x379c033445788ae 0xb6e16d8066981f 0x19a60dc3251c09 0x298c033426d84da))) (q (q (w 0x16b62d6806694c7 0x32920a0c14100cd 0xc947194c39864a 0x213642680669887) (w 0x3782632ce6700cd 0x27840334c6d864a 0x27664ec806693c3 0x23a2506ca0d00cd)) (q (w 0x35d403348e9864a 0x118e192846298ef 0xafa635cc6b00cd 0x2bdc03342bf864a) (w 0x11a6192846895ef 0x19a641ce1f00cd 0xc941a24ca59d32 0x28c65188066868b)))))) (q (q (q (q (q (w 0x19a65ccd1100cd 0x34ac0334995932a 0x2286450806699ab 0x76a062c3250189) (w 0x115403341db864a 0x33666b7806688ab 0x19a33cc67900cd 0xda4033485190a2)) (q (w 0x1f463e8806686d3 0x19a408c81100cd 0x5c40334b6196c2 0x215e42b806682e3) (w 0x19a580c3251601 0x307c03348b19162 0x302e6058066983f 0x19a192c3250f29))) (q (q (w 0x17d41d64067824a 0x5fc03a87d0824b 0x150415c43ad82f6 0x2ab441347958a5e) (w 0x38c42fb850b0a6e 0x16ac67e88470ad2 0x20b46ed88430b42 0x1b146ef883b0412)) (q (w 0x20b454a825a99bf 0x377c41d88430412 0xd2c4c34cf18d8a 0x3a6c67ec95b126a) (w 0x337c678823d180a 0x375c43f4cdf908a 0x1d5417e87111256 0xe2c10a8abd0652)))) (q (q (q (w 0x28ec502832899e3 0x4044958cf105fa 0x2242502c215110a 0x1ef464385f51a3a) (w 0x245417e83cf0ed2 0x1a0c3628a0516ca 0x28161048e9d042a 0x17d46f6837f0f89)) (q (w 0x12c40df89911712 0xae41c08b850a72 0x2f846498dd91a1a 0x363410a8a05075e) (w 0x5046af8cfd1d3a 0x8243628ddb1bbe 0xdfe3418c0509c2 0x12c648a88851249))) (q (q (w 0x337c11e85ab06fd 0xfd418185e689c3 0x1f404e8419019e 0xe9c1dc8a0303ee) (w 0x120c4c3899b11b2 0x774174849f0786 0x256c3ba82e7126a 0x388c360819b1d46)) (q (w 0x77627089650d82 0xc0e0388b3d1211 0x17744678393160d 0x198c4b0886714b2) (w 0x32a45e3850b0a6e 0x77434683f119de 0x11544c544e18b42 0x108407c85e704de))))) (q (q (q (q (w 0x23c01d80390366 0x233a01cc0cd0156 0x2d3420c403b97fa 0x258401c848512a2) (w 0x208a01cc867128e 0x1c743df80391a02 0x1a6440087fb0ee2 0x16842c7850b1d56)) (q (w 0xe4c4b089470bee 0x1da4680403990ce 0x219c1c98bc5011f 0x226c49640ab9046) (w 0x12fc1f981b1019b 0x168475588bd09c6 0x17dc59c89a48363 0x25f426f426f8726))) (q (q (w 0x138c20c858b0906 0x25440d8826f07c2 0x36cc4b08cdf0072 0x219c27089470b42) (w 0x2e2c01d403983ba 0x251c05589470112 0x2aa0d8c8670726 0x251c0d88039096e)) (q (w 0xe60ee896109c2 0x2ae5e28769051d 0x36cc29b85f31046 0x2d544a841b18b42) (w 0x9b42f344858c4e 0x1214245804d06d6 0x5c1a08401041a 0x285c5b48667184a)))) (q (q (q (w 0xe041c68c6509ba 0x17cc41183010362 0x36cc0cd80390a6e 0x13844a385f70b42) (w 0x1ee201cc1dd12c2 0x120c59e841900e2 0x9045d5404d92fa 0x1ae41f98635014e)) (q (w 0xc5c33f83c11ad2 0x1654104819b03ee 0x15a47188537093e 0x5042d08ddb0572) (w 0x9bc42740a78d8a 0x2ff20d8c8c7118a 0x9be07c826d946a 0x6c44bd836b872a))) (q (q (w 0x29d465a8b568363 0x25144a78865042a 0x6c61f081b1119a 0x6c426f84c10099) (w 0x14dc0a083a9014e 0xae42b4849f1c62 0xe436282091bb6 0x337c2d084e10c3e)) (q (w 0x9b201cc1dd0d1a 0x30844bd804d872a 0x1a3466386e2814f 0x29c571891a8363) (w 0x4d40b2870b0362 0xb94067835b00c2 0xba41d5863705be 0x4f457143a99842)))))))) (q (q (q (q (q (q (q (w 0x1216495887f1236 0x12140538cc70eb9 0x1ae41d7834b09de 0x308410487010752) (w 0x301c330865f0282 0x119c217850b114e 0x1a346ed854d0952 0x127c52843a98d8a)) (q (w 0x6c40538d9e88cf 0x1840b2870b13de 0x4d40ac84070832 0x18dc17283e7111a) (w 0x117c0fb83c10d72 0x16542a683a9085e 0x1a3445386610b1a 0x30846ed84670412))) (q (q (w 0x22fa0acc6c50282 0x6c643788c1151a 0x1a3424280a7198e 0x2a3448d40a79842) (w 0x1cd21d4c92b10fe 0x20cc1d4897b0a46 0x29c41981b10d1a 0x5040ac856b0aca)) (q (w 0x29e10486c50d1a 0x5060ee803919be 0x4040acc38d04d9 0x170c0358a408363) (w 0x25144a78821042a 0x4041c68b890362 0x2314055880e8363 0x2ae1c681b1119a)))) (q (q (q (w 0x1a340558d3d117d 0x5043ea81f304b6 0x77401c8cdf0412 0x50610683428157) (w 0x6c63a187330515 0x2d141c3839105aa 0x1c2c3eb803b079e 0xbf448389590ed2)) (q (w 0x258448e8947119e 0x337c0ee80390156 0x11c418c89d48077 0x17dc5a285fb05aa) (w 0x27541f18d388753 0x8ca1f3c2d50c5a 0x83458e42338a42 0x233c17e82d104ba))) (q (q (w 0x1c4c39b81b112c2 0x241c4ac83a90fc2 0x337c4678a951822 0xec4ba8d5d0d26) (w 0x251c2fb8039123a 0x2ac1c8838112c2 0x1e3c2f841b183ba 0xc64119874505a6)) (q (w 0x1f6c5a285fb08e2 0xf3c3b5876d14ba 0x337c2be83910362 0xbf4608890712b2) (w 0x25d46ae8693119e 0x17dc01c891d0076 0x7740558961128e 0x251c2fb803b14ce))))) (q (q (q (q (w 0xee055896103ba 0x16ba0d8c3011525 0xe641a041dd8ee2 0x18842334233863a) (w 0xb4e2b285951912 0x2e5c06f8ccb1759 0x81c2b284bd1aa2 0xc761c387488633)) (q (w 0x17dc2ff8d5b0559 0xe6628d832a855b 0xea620c804f18e9 0x45457489090806) (w 0x337422c89651446 0x24b441784d9125a 0x117c65e882e88bf 0x11c6433892d097a))) (q (q (w 0x121627e84591179 0x136a24fcc991c41 0x10741ff84bd090a 0x12a625e8bf0890b) (w 0x16da26cc35f0f49 0x138c331811f18da 0x306c67f411f89b6 0x16344828617117a)) (q (w 0x1b0450c8cbf0f52 0x13862b28ce489bf 0x148664c81130861 0x1f4a2c5c56517e9) (w 0x1ee204cc6fb0132 0x12f40f08d4f09c2 0x323462144e18b16 0x12f41bb82b88b17)))) (q (q (q (w 0xdde27085330a4e 0x36ac755866b1ae5 0x149c299837707f6 0x14e40e3437789c2) (w 0x7ac56b44e18a52 0x1a242b686b28b5f 0x1b5c5cc87848be3 0x22146d245fb81fa)) (q (w 0x187e0a888108bff 0xfb430685d50b61 0x45c08584308c1b 0x19fe3af87ce8c5b) (w 0xe341c58bd1125d 0x9b465d892a8e03 0x2304076890f0e02 0x243c2ec83f1018a))) (q (q (w 0x2c0198db8818b 0x17640628b011cc6 0x28b2019c90f07e2 0x31638085431d1e) (w 0x1c062ee822f0b71 0x109e2138a4f1ab9 0x1cd62ea8e4f0841 0x24b23a2cbf31259)) (q (w 0x2dbc497474993a2 0x2d1c491475d925a 0x23043ae868d158e 0x1f2a3afc92d0e92) (w 0x1e3e0908c7716fa 0x1e3c491831b04ad 0x249409080670a16 0x2e82033c92d0e92)))))) (q (q (q (q (q (w 0x4641aa8cd3075e 0x249418d825702de 0x145c3a488c105fa 0x1d743af8067121e) (w 0x24b2033c7451242 0xd9c033892307a6 0x327c4954067925a 0x24b2033c92d00ce)) (q (w 0x327c496474596de 0x23044918ac71256 0x1b823a2c7490e8a 0x1d2628b86d914b6) (w 0x1d1649683d30e89 0x19c1d68b310f95 0x19e49687451636 0x32a21d6c8990b59))) (q (q (w 0xb1c02147458236 0x2a411bc2370b6e 0x43c1ed8663058f 0x106424184010902) (w 0x197c6988c5707e2 0x235c518410f898e 0x106425e810f080e 0x34c42638c5707e2)) (q (w 0x33c44681fa8ebb 0x5e42db823b056a 0x135c2a0853308ca 0x16c46b8e690cce) (w 0x106425e840700ae 0x118c2638c5707e2 0x12fc0878cad0eba 0x5e671e86631a62)))) (q (q (q (w 0x259215ac3d9080d 0xf66467896115f6 0x5e415f861b0569 0x32b420388d70eba) (w 0xfc471e8419021e 0x12f425f86630cce 0x43e69884c718ae 0x25820bcc4590a95)) (q (w 0x233c4b28867009a 0x3b419285d90baa 0x43c612817919de 0xad62638d31097e) (w 0x8ac022845b0c45 0xfc472189d1135e 0xc9608784bf0cc6 0x233c231cadf162d))) (q (q (w 0x25942518823071a 0x28cc58c850b195a 0xfc415a811b1c72 0x34c425f84c7021e) (w 0x4215ac325097a 0x12f446e432588f2 0xbbc6cb42b5856a 0x1d761ca86e28c37)) (q (w 0x107422d84791959 0x198c1f885dd135e 0x34c42638c57097e 0x29c4192475f821e) (w 0xc96331841d16da 0x14fc22d811f1b91 0x116e25f865f195a 0x17a08fc11f0d49))))) (q (q (q (q (w 0x297412e8243029a 0xbfc4b38b170ed6 0xb1c32f83dd12c2 0x12f446e88cf1046) (w 0x135c33185b7041a 0x360202fc65f023e 0xbfc32287e10ee2 0x237446789611046)) (q (w 0x128c23d805f0bea 0x103c22d847d08fe 0xc942de85d90baa 0x12f432f83f1056a) (w 0x131c087848d18ae 0x17e3af8d31097e 0x11ec4318cb90151 0x2c6465684a108fa))) (q (q (w 0x17c5a9812108b2 0x12f40878c250ebe 0x131c32f8663097e 0xae202fcd3107e2) (w 0x2f2c2998d2103f2 0x1ee403a8c7f07e2 0x43e02f87b31a62 0x106429f84fd02f1)) (q (w 0x53c2018d1909e6 0x43c46e811f80ea 0x31fc3d98d310f72 0xad61f8805f0e8a) (w 0x2744163c6d10c41 0x38fc71e817909fa 0x1ee4087811f0bba 0x1d1463f87b31a62)))) (q (q (q (w 0x26da192c3f100be 0x2594440875d0aae 0xd9c207c93b10ce 0x19c076817503be) (w 0x77c5a382c683bf 0x14fc15c84fd0a06 0x280423c805b00ae 0x43c08f850b1952)) (q (w 0x1d143d98d310f72 0x116424682b507e2 0x25920efc05f18fe 0x258429f804d809a) (w 0x24222dc8cf10ce 0x1c743ed861b0716 0x155c2c087bb0f6a 0x2bf4440409192b2))) (q (q (w 0x11f441186830122 0x11b4251847b1cea 0x254443388cf08b6 0x16f42ec893b12c2) (w 0x21424681df083a 0x32a40768a0102c6 0xad403380750a16 0x34c43dc810f023e)) (q (w 0x17c3a28c7f0f66 0x116a048c32507e2 0x108420c85d90802 0x1d415a83250122) (w 0xfc45008d310f72 0x32a407687b30e8a 0xf6a048c05f18fe 0x43e210841700ea))))))) (q (q (q (q (q (q (w 0xf7c20e808b1871 0x34c426383db1212 0x17c3d983f11402 0x2c3a08fc0910baa) (w 0x103a0efc0910baa 0x19c07681751286 0x7941d7875a82eb 0x24ec0ba817f03f6)) (q (w 0x15c0ef896510ce 0x140c296840300b6 0x1d400b841d09fa 0x32a43a28a01023e) (w 0x31fc22c848d0a16 0x43c25084b9096a 0x34c402f87b30baa 0x15e04884c707e2))) (q (q (w 0x1d420e840311b9 0xfc402b80910baa 0x152c0458c0880af 0xf6c21e83df083a) (w 0x43c22c84b500ae 0x31fc3d980910baa 0x34c402f8a010e8a 0xfe202bc3f1098e)) (q (w 0x17e2a58e1b0c16 0x246324864f0d65 0x1ba4135826506ad 0x23462180e30122) (w 0x140465480310256 0x128402f84bf09fa 0x105c22c84b50972 0x175402b83f1083a)))) (q (q (q (w 0x43e73a84068123 0x20f208fc66b10bd 0x77e51181758cd6 0x38ac02f426580ae) (w 0x345c2ea83f119ba 0x47c1328193056b 0x1812132c8dd0afa 0x76c65443258a6a)) (q (w 0x76e1f880830062 0x24ca1fcc2690475 0x23741bb840f8cd6 0x35f4433426584ca) (w 0x193c33b884512ca 0xf421085b90bea 0x175402b83f10062 0x18ec2638ccf0c76))) (q (q (w 0x36c4106875088b7 0xddc15a84fd0a96 0x21144b288671276 0xddc15a845b1976) (w 0x342215ac26500ae 0x1d5c32a88010bea 0x74c11d8b5704d2 0x101c20881db0906)) (q (w 0x142c2ea83f11b72 0x15c42282b50122 0x9944b2820d10ce 0x74c1fc865484d3) (w 0x11401e84831b72 0x38ac694860b076a 0x2442ea83f104d2 0x27f201ec2b504ca))))) (q (q (q (q (w 0x120c36386590bea 0x101c4b284111cea 0xf46b285b91b72 0x99404885d507e2) (w 0x1b24328403d856a 0x120c1fd8e750c16 0xf46dc84070822 0x17541f88091056a)) (q (w 0x183442a854a807b 0x34a4580866300ee 0x2c1a284691952 0x175402b83f1007a) (w 0x13043a7812a807b 0xf426d84e30cc6 0xf62ea805707e2 0x183403b8ce3002d))) (q (q (w 0x198c25f8b6d07ba 0x131c26d88cb19ea 0x24601e85d507e2 0x2db41ee84a10835) (w 0xfc426384c1195a 0x128445b42658baa 0x272c5ac4269802e 0x12e4327808d04d6)) (q (w 0x107420b8a4b0b62 0x32a408983db07be 0x9a402b84c704ca 0xf404885410a5e) (w 0x1cd2046c3f10baa 0x244297808d03b6 0xf62ea83f1007a 0x32b41348c0f086d)))) (q (q (q (w 0x28cc6548b690cc6 0x27842ea84c7024e 0x17a046c3f1007a 0xf7420b84db096a) (w 0x131c1ed8431086e 0xfc401e89e10baa 0x12ac029405f811a 0x198c4c5408d84d2)) (q (w 0x23402f4091981e 0x175401e809107e2 0x16e419c8dc080bf 0x2443328ca9011b) (w 0xf44f084c70baa 0x76e02f84bf07e2 0x14040ed86490d65 0x1754048843d00a6))) (q (q (w 0x136c27e89e1098e 0x17c25f83f1007a 0x76c327808c83b7 0x10f433280531952) (w 0x278426385d50122 0x17c25f83f1007a 0x193c19c85b8811b 0xdf20edc6770cfa)) (q (w 0x211449d8823159e 0x23420e88dd0d52 0x2f2c02b8ccb03b6 0x13f42858ca901da) (w 0x12e424684bf09b6 0x24402f843d00a6 0x175401e89e1098e 0xcd4334408d87e2)))))) (q (q (q (q (q (w 0x136c280808d1496 0xf402f84bf1952 0x32b201ec5d507e2 0x76202fc4c1097e) (w 0x8d42dc405b80b6 0x19bc496408d8c1e 0x41c08a89088123 0x280c35a4107911e)) (q (w 0x76e0898cfa83b3 0x150c132c15912c9 0x222c26d80ed0d52 0xfc433181db1952) (w 0x208a134c03d12c2 0x233c181826b88c6 0xe3420a85dd0826 0x15042a1896514b2))) (q (q (w 0x9a401e83f10a16 0xdbc1ab426983b6 0x199c027807700a2 0xfc413484db142e) (w 0x9a602b803d12c2 0xfc43808d0311a9 0xebc5bf42b5807a 0x208c24c8b0d18be)) (q (w 0x104c467830305fa 0x1b4415a85bd082a 0x199c331893b14b2 0x28cc28585370a86) (w 0x76c2718ca91ad2 0x25841f88269024e 0xba40f241db807a 0xad6401864484d3)))) (q (q (q (w 0xe2c5fe828f08a5 0x3e40b687110ede 0x21140ed886700c2 0xc0e01e896100ae) (w 0x41e4678077020d 0xdf406481a51b85 0x1dbc38686f90f6e 0x126417e876b0eda)) (q (w 0x68c37e8dc2834b 0x3220d1c499034e 0x358438781a90df2 0x69414781a302da) (w 0x2e7a064c2fd0932 0x4fc3db81a38a3a 0x98c3c080f70e76 0x8344a885c7062a))) (q (q (w 0x256448384c916c2 0x3de06b82fd108a 0x2fb40b68e010345 0x1dac3b7870d0f6e) (w 0x35c07b838117fa 0x208c03e80711212 0x241c26481070192 0x76c433806112b2)) (q (w 0xf44b08057108a 0x288c4b240c98606 0x117c27983ff076a 0x1aa44f080df125a) (w 0x219c02b884507e2 0x18ec0188d1f03b6 0x13206bc0c9125a 0x278406f8cb7076a))))) (w 0x219c01e896107e2 0x3b425e8d1f03b6 0x35c064892d0c76 0x9b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,207993875794555023565875363844),(2,8412152194057900466201),(3,1085491219684073617),(4,1805979735667294212),(6,954848893111279669),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,9298280527665604337704),(18,1589821251701121029),(19,84634842762101855451463685),(21,9887797135016103903245),(22,1711436583582441549),(25,75264081843659110106169397),(28,8855450582404933255288),(29,72543961905577647374762104),(30,16175112405),(31,626464763342024317485643481222),(34,1117025213370474616),(36,125732454681519734900826153),(37,130857119236286),(38,74961850384240311735877729),(41,127557309071495),(43,15369674905),(44,136903425425432),(45,109414159106183),(46,1121518367435718809),(47,117112150016204),(51,117658012811350),(60,4612194984565418565661),(66,548888),(70,8892375604548789968948),(71,1873566172046401553),(72,136353804124263),(73,876630),(76,968354193227153432),(77,62870636581019528467644549),(83,5050914271445196625810742517407769),(84,1126030763625906338),(85,75264487735110467010592888),(86,3726481016211514794006),(90,4422080338314117699579800034803847),(93,113260906021007),(98,42041318309123089222102987980983935017),(100,74961850384234813036699735),(101,186923151433795),(102,16644751480),(104,72845455256526777952116878),(108,10551960982613777358867),(109,2271892346101135253292024943034417),(112,64987105338097116107686033),(115,1153060607929073883),(116,12013690932),(117,968361341596360756),(119,846777896961876020),(121,15089819494548301324294),(132,175925014814737),(134,84122639949876),(135,76170591772479838634606726),(136,86321663205428),(138,117107988783156),(140,86321931657268),(142,84122639835188),(143,10469974044),(144,117108257234996),(145,86321663090740),(146,1067421835190509588),(147,117108525670452),(148,117107988668468),(149,5756068780064155664437),(151,139104932700348),(152,954848892909838389),(153,229253879308365),(160,846777894947946533),(163,123709487784083),(170,122060220391571),(172,563012079385387028),(173,139104395952316),(176,963857191877664901),(184,64382088985431893978685492),(186,10201538584),(188,9298167940976811319452),(201,16912449657),(202,9224385467181551575197),(203,66499000721092221556990084),(205,1966243),(208,31435797935115607229014021),(213,76170591758968490734878868),(214,139104395993295),(216,563012083076472849),(218,67102393467518591308046478),(223,139103321694310),(227,981902929958592674),(232,1062182780246930390111800762393),(233,8892402627796626940069),(236,1153058959533637794),(237,9150616501983131017336),(238,176480005562397),(239,5608373214888088477725),(240,14430126215),(250,5111761501465224958596606862622853),(252,936862535100989575),(255,125359158239381),(256,136901949448244),(257,186922681524277),(258,896314743211597958),(259,123709488275606),(260,16711950505),(261,118209446723743),(267,16712081637),(269,1387164214124453908),(271,1387164214124249093),(272,10773132750418941878276),(273,93098061459254595310223364),(274,10773348927599370608644),(275,95119098552372),(278,92919806599220),(279,125905424130100),(281,842263300809064500),(282,125905692565556),(283,69219341984059481622904965),(284,125905155432500),(285,774711505958502453),(286,138555177050236),(287,1026915284316102788),(288,1026913085091250229),(291,89464348038143194538647559),(292,9445872508401713111253),(296,95668787273862),(298,1139543211305844895),(299,3732404118460760474107254697328692),(301,16711950388),(303,102762384398875186411126788),(306,76171476761276279192625172),(307,123709488152729),(308,72544367720448565200502934),(309,74958714041416167476133929),(310,508939746798805012),(311,4169234405775810732057),(312,137452846440607),(319,37480722248663321169739820),(320,4612194980714175078429),(321,1261054628464893974),(322,125352446599209),(323,63145470000283397004509128841547497532),(324,140754468716703),(325,3910993502291873857566),(327,175929444237329),(329,277331515939669825596911108140),(330,67103315863271821324558481),(331,9224453022824961368226),(333,10920940921525658525704),(334,102266259734690),(336,1441321209106374676),(339,1711543788650594349),(342,2535581007852476854415173825634308),(345,126034501461787381667758092),(346,4103505915361082502196378114310708401317216300),(348,131956026753228),(351,4787215711312213236697871265628213),(355,9298276037813631434971),(358,1026907584580100126),(359,10551960975468025602070),(361,140752589611168),(363,124825649438156246720233486),(364,14362632313),(365,9335137994715539193908),(366,9150670546281929171064),(368,132506252443855),(372,16108085391),(376,1135032458745421929),(379,19948751844240868136501252),(387,1085469776657268881),(395,131953274978448),(396,1139534415213011106),(397,1466420),(398,1842040974185308206),(399,563003286044237884),(402,9335047914476721348704),(403,130870057134768111030018056),(404,2287666510257906286612),(405,4612194978517769363516),(411,103916265185332),(412,101715899752500),(413,544992731194376212),(414,846777896961998900),(415,828760198978109492),(416,846774597487591476),(417,846777896022474804),(418,702645114753835061),(423,999917328065257639),(430,12416524340),(431,12416393268),(432,16711622708),(436,138546787024920),(437,4612194954325090607129),(439,1116994423688986677),(441,77380144830940816776470673),(443,15101255893),(444,9445867996554876018844),(446,1261030437329993745),(447,9335174029560744935449),(455,175924880678941),(460,563012082338471996),(461,1139514621251829812),(463,103915459944500),(464,139100905906228),(465,139100905775156),(467,1044958823038181538),(468,7933059332778235560071),(469,131957436039359),(470,9335174015264341278772),(474,9335169515514951745656),(475,9445818447060484243615),(477,6420241645857945133108),(478,801736952080752790),(481,1153045214095073440),(484,11806479219254102499369),(489,16711983257),(491,8560316187477793742984),(492,76171477301738475543691317),(494,950348591616016516),(499,32519805381013573130869543782491151484743605239852),(500,1459221259950268420),(509,16712081633),(510,9335137987015602331700),(514,1135044006570106920),(516,555403963680349886941672969790262272868396),(517,16913186940),(518,46525130010744942251767831227258888217),(519,15033376864),(529,1139543211775377460),(530,14362288214),(531,7707625168251068814067339037605892),(532,89464348029139843910148101),(533,16712081640),(534,15053020595190753755202),(537,17181663391),(538,279807395833728110513388732462),(541,9298244508218461790415),(543,4612194984564613259293),(544,1013431426018992285),(546,33852911673054519103692804),(547,500914421643819640010615308132436888911916),(548,33853944789822183766851600),(550,1017935026518900883),(553,1116968032187777040),(554,950360687451996212),(555,9150616468997178064948),(560,77380587629365827590594708),(563,131956496613585),(568,5030589769764146094052704577568793),(569,2150158271677700482952799449350159),(570,13577312602189103489072),(578,5030612053289390184435375859105912),(579,131406069620886),(580,7933032301282316247190),(584,435579043897361968613270922093486078681105),(587,1585335794821341201),(590,954848891298914397),(591,74961518342852483327508600),(596,14430150863),(600,139102583947366),(605,1130504672009945140),(617,3394583752918306299933),(618,67103315818233075869073553),(620,104463873523764),(623,42041865971324218356250803748081696821),(624,9335065932723656384674),(627,1585335794821365789),(628,67708074096648892068446366),(629,12986944727638283509791),(635,139103321694260),(636,1711436584253612092),(639,14610298719827592052777),(642,63140865378314569076675581791762399248),(643,1017936126030790834),(648,67798660490777699302040510613112242205),(654,1585329197751574557),(656,66498779315106999467942022),(658,1819512527466668073),(674,1139542661952815261),(675,9298167940976609992911),(685,9335169515514481582200),(686,9445818456959310586071),(688,4132561602806427197444),(695,9150589481488032718968),(696,140752186753183),(698,118211392823449),(700,9224304386441984860310),(701,2892057),(707,720662262310944901),(709,544758000333796956032067608629),(715,4612172460519632625751),(716,1868003),(718,15385147565158326566997),(719,12544258903614410760212),(720,123709353992340),(723,3800484180133484503060),(724,139104395567156),(725,9335174029560744943764),(726,1139547607271751732),(727,77380144799411770892738717),(733,981902380337037398),(741,1080989266169765993),(757,8560316192426536075462),(758,56494056015493839417948360825565659140),(759,732891937652761055009616109585),(760,140753462059223),(761,1013431976714281105),(764,2292174757820739162940200808988716),(765,3925075450783760369066426662858031348259635206),(766,123709487751315),(767,8322211925),(768,563005484933226573),(769,4219251282054889266484086431613062),(771,13429788193594314162220),(772,13429788191944442740780),(774,132506520928461),(780,626473226191728006767756697757),(781,111225344837137533896089641),(783,118207768854580),(784,140753596301531),(785,1135039063399170220),(786,9335137992516583047316),(790,7563894739682481840262),(791,14429708423),(795,131957436039342),(797,125908511531156),(798,34156213174255431157792848),(803,122060220833990),(805,139103389237426),(806,309519165997544756919495245870),(809,7637672709877039988872),(826,20771337609743962153329685008660799513),(828,8449464570853513150516),(831,2990397),(832,1153060607929049303),(834,1072093857122443868022692323348),(835,76473819184907197804101684),(837,1153060608935706830),(841,208915598770235),(842,1139534415548571810),(843,1878069770600488980),(845,1585320401457242127),(846,77682818922115706626711604),(848,4612068857383009550348),(852,9150242661430939549736),(853,14899929223),(854,1157556508223226006),(865,77380587593330983593230422),(873,1751936540138848260),(874,154487558414356),(875,1787965337157812228),(876,68725651185684),(877,1751958533056086060),(878,1823994134176776196),(879,1842008532686258180),(880,1878069770600489028),(881,229252201357332),(882,1585320400517718047),(883,563000536660877337),(885,436899197473169428),(886,3318025),(888,139104395968671),(889,7464798320405253631385951831597073),(890,3318029),(891,3350797),(892,3481873),(893,1335320),(895,175925082054687),(897,9150292209824074612856),(898,118209849319476),(899,25994340227052891329839108),(902,3449113),(904,3514649),(905,3547417),(907,3318043),(908,3416349),(909,3514653),(910,3547421),(911,3383583),(912,3547423),(914,3252517),(915,1319609671501783044),(916,3350821),(917,34156213156237184156172336),(918,1153060609606656188),(919,9335174022959849553972),(920,68725651234847),(921,119996218156275477900419097),(923,3547433),(924,3481897),(926,1387155418031357977),(927,120960574595205),(928,262470492258846274375257702404),(929,1783483730447679532),(931,1819512527466643500),(932,1878069770600489013),(933,9445818451458530754719),(934,14942340130748496445506),(939,3547445),(941,68725986803741),(942,1878069767647240212),(944,1004420928631373854),(945,436900847075950640),(946,828757449729155124),(952,3547457),(953,1261054627659587589),(954,139104194666711),(955,122060220211335),(956,139104395894989),(957,9445818456959310487712),(959,1121523861839151144),(960,31433842382078812268707848),(961,175930249535519),(962,14610298737421724516418),(963,139104932839614),(964,3318097),(965,111225787599528250737033264),(966,544992731194359816),(969,1013432526067826774),(970,1080985420899664029),(972,176477790969876),(973,563009333559468052),(974,1080982120418246809),(975,414377898989232148),(977,1585335794821480533),(978,104465953898548),(979,756685010740740136),(980,16980386011),(981,1441214007326769193),(982,9298113844446847803421),(983,1134987379439861884),(987,3514721),(988,131951194325124),(990,3416421),(991,3449189),(992,3481957),(993,68915560921577844452261940),(995,140754468659359),(998,309515236361419176376063467545),(1000,7895895596213285339188),(1002,1121528263711391901),(1004,24764162152),(1005,3481969),(1006,1008886589873487968),(1009,1139543211977195725),(1010,1135029716073283614),(1012,123709488251030),(1013,64382089098034530724585524),(1017,16980582505),(1018,186931204554819),(1019,563003286044246076),(1020,1387164214124421140),(1025,307042076661112988414421516332),(1029,68727060791341),(1030,9335065928322052685958),(1032,84122707066932),(1034,1387164214594281513),(1039,479164098140114835557433659434000065962004),(1044,968391031161946152),(1045,1139534965237276850),(1047,1117015317564457080),(1048,968375085693083783),(1049,138548934582325),(1055,508962286787174429),(1056,15089828501747556081668),(1061,123314344747336099095494722),(1062,7859159753297231028276),(1064,117108995465268),(1067,7822090597270244720668),(1072,9298239962829271343145),(1077,140753596276951),(1080,1080981019094589574),(1086,14430150815),(1090,16979255381),(1092,137454256013490),(1094,97867676246166),(1096,1878056573977665577),(1097,1153045213960446097),(1098,7932829622255714615428),(1099,16643981399),(1101,2031703),(1103,13134590744420476887108),(1104,1130504672546816052),(1105,7859209280796557885492),(1108,14227791956),(1109,549707644132933932576710770832),(1110,66498779337645338905329716),(1111,4169234399177667166216),(1112,1013427027905290292),(1114,120410953269398),(1116,16107118704),(1118,1117012568181407864),(1129,8855405546411746631792),(1132,131955824976004),(1133,9445818456958974656674),(1134,1753209),(1135,9445818463007228567728),(1136,14362288230),(1137,10921224654903010828329),(1138,279804675418570056375554252825),(1139,9187482952591276712086),(1140,9297843628468399939605),(1142,1085493419378278533),(1144,887298197302730884),(1146,46732801343517),(1148,1116976830361927800),(1150,4612194980714644938793),(1151,1387155418434150425),(1152,123710025072775),(1154,140754468700333),(1156,1116972980930379896),(1158,14905446626656480796713),(1164,66527433310268),(1171,111225787599531549271654441),(1172,959367885968556165),(1178,1139542662221324494),(1179,111225344837124888237309997),(1190,194069506990109),(1194,1441220607818932253),(1195,16980385951),(1197,139103322169534),(1199,89464680084040120937947153),(1204,138003004563508),(1205,1139534415548227636),(1206,1585329197751640141),(1207,34156139364759487774007332),(1208,1387155418501259289),(1209,1153052360920654022),(1210,3416445),(1211,103366442385460),(1212,479136350120297424656264737148861141057567),(1215,1135044010865295384),(1216,140754468831452),(1217,118211594150041),(1218,851275997957562420),(1219,123709488226454),(1220,76171182027723709994508341),(1221,117112082309172),(1222,136900204724276),(1223,562996686222499865),(1224,139104932954332),(1225,196270409351209),(1226,1013430326977044532),(1227,4612194984565083177001),(1228,262472003637517751443241058334),(1230,140754200363060),(1231,16980582632),(1232,111225640025578959729721392),(1233,7932847631706153353351),(1235,101167016435862),(1236,3416405),(1237,436900846606131229),(1238,1049422284114919448),(1240,34155733495824480477560849),(1241,4169401061504629309457),(1242,1445711009750097961),(1244,229251731456020),(1245,3449173),(1246,139102516822221),(1247,140754468831420),(1248,122060220317831),(1249,139104932864153),(1250,123709487759495),(1251,16711983329),(1252,1026943868463816800),(1254,138555176222816),(1255,3579091732646768836616),(1257,8855126288044705611828),(1258,262470492037476332793191841836),(1259,9224457526423246438562),(1260,959370087072161844),(1261,968383332164452484),(1262,120960709206164),(1263,10671562804),(1264,117111142899764),(1265,21476401200),(1266,5866771764703841648776),(1267,1139527817807241364),(1268,101715093651496),(1269,462804790350093481308189430282135533568004),(1270,105015374389413),(1271,3416373),(1272,9445872508950931939516),(1273,9445872508949925167261),(1274,1441214007326769169),(1275,2793781),(1276,3726656680787848798228),(1277,436895898468261917),(1279,117111746961555),(1281,12819202210),(1283,29319845709414273399365657),(1284,3514709),(1285,9297843613625530097688),(1286,139103389237300),(1287,3300664114626740771555920539435111211285495812),(1288,1031448024155627655),(1289,828760199582089268),(1290,1139534415481462938),(1291,990909026547056753),(1292,139103322153148),(1293,85838345315539249942134796),(1294,12349366422),(1295,968382232652865668),(1296,68725181423645),(1297,563003283292266521),(1298,828750302635278469),(1299,169882935853116),(1300,4612100382582011887636),(1301,270245117921886228),(1302,4169419057209629024276),(1303,1153045213960839328),(1305,117111746961556),(1307,720660063086346385),(1308,9187433413538822389784),(1310,1643868844672458756),(1311,563012082606612509),(1313,77380587588826834210037908),(1314,828750302903738501),(1315,2629929),(1316,229256563695693),(1318,76169374120717993496444980),(1321,6789122479187865673780),(1322,37783101291044113199169589),(1323,175930249420817),(1326,3449129),(1327,13614165527149926465544),(1328,13614165527149926465572),(1329,1139514620916285492),(1330,7932928701997742448692),(1332,828760199515095190),(1333,101166076821556),(1334,1711436584387780685),(1335,1139531116677685405),(1337,1139514621251829917),(1338,13134545706772720951337),(1339,137454121795771),(1340,89464348029142593159110694),(1341,139104932782239),(1342,136355548889175),(1343,1531277205324603421),(1344,208915598762037),(1345,1387177410411536409),(1346,563003285439946777),(1347,169333179719700),(1348,860234262098911257),(1349,34088887427092),(1351,1878069770868662313),(1352,176480005750844),(1354,563012082606710825),(1355,1585329197751713809),(1356,702645110458195989),(1357,14698602694),(1358,586817734834412952495115804692),(1359,940911810001746959790855135324),(1360,67101729398243836627697809),(1361,1261030437330010129),(1362,9445818460806594298029),(1363,21476286526),(1364,1531305793096949828),(1365,9445872480361213345844),(1366,4612194984565083021341),(1367,1031425481348718644),(1368,828756900309024820),(1369,101166815035444),(1370,194069977014292),(1371,6789203547829985910836),(1372,77380107905922520942092433),(1373,3023201),(1374,11363649242107258052628),(1375,1157562008733712484),(1376,141303955292272),(1377,153940822007828),(1378,2213847999418284015624),(1379,76170222351147474696445993),(1380,1022420481855488052),(1381,71333560125763489279221905),(1382,68917036422390967108542505),(1384,4169419053360532922393),(1385,3023169),(1386,9445872513899338244253),(1388,279807093712985205293581991984),(1389,1585320401457291293),(1390,3726656680787848798233),(1391,176480005619772),(1392,68725651243056),(1394,208915598639149),(1395,193529013575777),(1396,118211795263540),(1397,2629913),(1398,270242367599198228),(1399,279249566853939220),(1400,153941627314198),(1401,140754468847806),(1402,122060220833942),(1403,9335083923479846879284),(1404,1139527817807241268),(1406,137454927200415),(1407,1261037035473543173),(1409,1008859096579031064),(1410,137454121820307),(1411,563012082002788393),(1412,1657456611449176112),(1413,235299515310100),(1415,16712007833),(1416,139104932970718),(1417,186926976696405),(1418,1013431426018943109),(1419,175925887311889),(1423,4612194980716322660377),(1424,959348643239198748),(1425,80273342496889),(1426,118211795779732),(1427,175930249445405),(1428,169334790922293),(1429,37782916828106975731023932),(1430,68725181227033),(1431,113260906135695),(1432,828750302635139124),(1433,1531292598487195673),(1434,1013418780964036744),(1435,123709488152726),(1437,557140121105158535093331165341),(1438,959381083127947397),(1439,68913383840948738905677849),(1440,1117010915222388856),(1441,139104060407996),(1442,13577366650333441073193),(1443,16711983288),(1444,1044949476517675141),(1445,109413756452999),(1447,517249969057418876661654349337364661649452),(1448,1531277205459083284),(1451,11363757328497979400217),(1452,136349240836228),(1453,1153060607928934560),(1454,91269733990452),(1455,85837127803408787481796628),(1457,563016480854622237),(1458,1121524414547886164),(1459,169880721203220),(1461,8449437545957482864692),(1463,16980582553),(1464,9445818459158669033647),(1465,11807073769175866900521),(1466,633901772937351095292698001564),(1467,1139547061340799028),(1468,9150553421901131186296),(1469,138551150108828),(1470,125904350126132),(1472,131403989008559),(1473,96217536315444),(1474,103915594154037),(1475,137451705065567),(1476,131951059410985),(1478,49187358565167906820731697376048496644),(1479,8264825944947502260245),(1480,1139547609822363810),(1481,1657456612388724777),(1482,77380587633869427217891501),(1485,1878069769794920477),(1486,703177749932507118923143110676),(1488,37783101282031964128772144),(1489,66527433310256),(1490,9445818455308029493410),(1491,138548934918205),(1492,5608481308422950846488),(1495,2150190453584585897409895756611588),(1496,8855121764102300934165),(1497,127557309087877),(1498,8560018917463640047748),(1499,307041168527758110209454997532),(1500,131949516365925),(1501,123622995624126564679229460),(1502,1008926177124515936),(1503,9445818456959444811983),(1504,139104395952301),(1505,5192923331761425261497770068058322),(1506,1878069771674361916),(1507,76171514195260164309352596),(1508,32988905996324),(1509,125909182669013),(1510,12986944727637142265879),(1511,53174799168554637821224831493932834841),(1513,1387137825308483604),(1514,1531274456545337369),(1515,13023964332519596982357),(1516,544992736026787920),(1517,237500686311444),(1518,279807093676109712850357092372),(1519,9335047910074916995096),(1521,59153161093694333277679636634717765660),(1522,123314603042287727034376258),(1523,68010231742054406217244806),(1524,1139540462862303411),(1525,851249056633888809),(1526,1261030437598470149),(1527,1585320401323122719),(1528,14430126287),(1529,16711950489),(1530,14899929235),(1531,14228070484),(1532,16644735060),(1533,77380587593332633129058480),(1534,175929444237353),(1535,175934544945193),(1536,1657386792460812336),(1537,125906699231284),(1538,139104932864184),(1541,990909030104014900),(1542,122609909424262),(1543,1044961022799028276),(1545,1531277205727518788),(1546,7674638256169058181253),(1547,1153060607257723039),(1548,1585320401255964703),(1549,860291444220592181),(1550,1261054626988498963),(1551,990909028358987828),(1553,995348850271756308),(1555,25300533296),(1556,1153058959668265166),(1557,702617622667501589),(1558,15938549891767659626549),(1559,1153054011127603376),(1560,66527433293872),(1561,1585329197751697485),(1562,828760198239912071),(1563,8560253137628605497477),(1565,13135216812939207835715),(1566,1585335794821406800),(1567,122060220809369),(1568,563003286043926557),(1569,5756068781163868618805),(1570,122060220833945),(1571,277330608654923736974124138512),(1572,968382783885197465),(1573,131957435981998),(1574,138551283908638),(1575,139104395968702),(1576,111225344855152483302244369),(1577,139104395911375),(1578,15089778950056423038980),(1579,950348592085876873),(1580,1135025313731870844),(1581,4169450606599229636625),(1582,208915598762076),(1584,9887819639268466335748),(1585,828750302635262087),(1587,9335178527112722612397),(1588,208915598639163),(1589,8892375604550803234868),(1591,1585320400987488287),(1592,8560320682279919001733),(1593,136905372770488),(1594,118211795796118),(1595,101165137297460),(1596,8265136760400524206236),(1597,120960709206212),(1598,9445732866023583219874),(1599,125908847075538),(1600,9445818463007429894320),(1601,959348643239198744),(1602,118211795796103),(1603,13134590746619634556964),(1605,1531276106215890964),(1606,120960574963845),(1607,16980582584),(1608,1531292599292960835),(1609,1153060608935444654),(1610,66528037273641),(1611,1153054010859307228),(1612,120960574529669),(1613,1139534415078768836),(1614,1153054010859184318),(1616,1031438677165801605),(1617,169330495365149),(1618,1080950232232017972),(1619,980480551227337207140613373983),(1621,991299),(1623,9335178530960543547549),(1624,139104932823228),(1625,139104932823101),(1627,118211594543254),(1629,2040049),(1630,117112082899092),(1631,139104060448981),(1632,237502900961340),(1633,175926021529617),(1634,16712007905),(1636,1153045213624918161),(1637,122060220809351),(1638,1080994217999245484),(1640,1950127363832848409),(1641,963856090553565245),(1642,101166211055668),(1643,16712081592),(1644,7342632892738548441140),(1645,16107044951),(1646,139102651064525),(1648,1139528917520195737),(1650,132506252460252),(1651,17181909161),(1652,1013431975707672733),(1653,8191336271656999207062),(1654,1531347583196438595),(1655,125908847075476),(1657,1153045214430683344),(1659,9445858998153123594415),(1660,1085493419378417797),(1662,1139542662221324473),(1666,120960574496901),(1667,13577312605488242360361),(1668,1711436585126035509),(1669,712771),(1670,9335174029560610668732),(1671,16980582641),(1673,72845344589573134576918664),(1674,990909029970133125),(1677,1585320401323089951),(1679,125908847091925),(1681,34088820318228),(1682,67707742059714627722715161),(1683,14698602646),(1687,1085495068646211720),(1689,5679337158002905140103077129609241),(1690,1153060608801079458),(1691,139104396026076),(1693,139104932995256),(1695,968375086901149849),(1696,828750302635253896),(1697,968375085223190663),(1698,279808000370424893023302664236),(1699,89464680084040121072164881),(1700,119688268305299409180672066),(1701,7933059319581075726472),(1702,968375085693083784),(1705,1842030525804879918),(1706,1044949476048052369),(1707,454896551270416425),(1708,6490680590218210865775342847918111),(1710,1711436585126027349),(1712,34155733486817281222803473),(1713,17181909145),(1715,1783483730783207455),(1716,138003005079700),(1717,11400574282943886073892),(1720,1002763471934474052088797610015),(1723,981897982156013608),(1724,59243416400319521383055493),(1725,1819512527668027438),(1729,9445872513899338105005),(1731,8412399899736201928725),(1732,2150158270771006118243477641142318),(1733,1153060607727730850),(1734,1139536064413335652),(1735,2150158270771006118244577152696351),(1736,105014904504479),(1737,1153058957923246214),(1740,139102516387973),(1742,9150287705672744869909),(1744,105016045478050),(1745,702645111599308821),(1746,16912449623),(1747,9150598491985956544632),(1750,13577312604388730724400),(1751,1531270603892400133),(1752,132506520756388),(1753,1117016417612955768),(1754,118211795525765),(1755,119860459266183),(1757,75566719162973285623521430),(1758,4612122918174616682527),(1759,15033172055),(1760,7342632901535245418628),(1761,1585329197751697425),(1762,262463237929012188375112933380),(1763,9445818463007429730480),(1765,995412629462950021),(1766,111225344864159682556985361),(1767,175929444253713),(1768,508960090515554321),(1769,13577312605488510992431),(1770,13577312604388730871825),(1772,140754468593854),(1773,140753596326107),(1774,1076464776895651990),(1775,17181909221),(1777,1842034377115516977),(1778,1116976830026424440),(1780,131956697145449),(1781,1139543209560785053),(1782,13134568225872583925796),(1783,1013393487095955480),(1784,1974359),(1785,11275001896),(1786,10469695516),(1787,124807321944214),(1788,117111746961561),(1789,3837107434709196111889),(1790,228702579818544),(1791,16980582629),(1792,1261055727171215367),(1793,77380587633869427754893521),(1795,14906410425567597281333),(1796,9224453022821874131097),(1797,1139536613564719249),(1798,74958714018894321384407102),(1799,1139547611030077614),(1800,138001461330070),(1801,1116958685869711461),(1802,111225344864159680141066285),(1803,1026904286045216792),(1804,8412417925680926089244),(1806,1044958822367002760),(1810,9445872508949924954269),(1811,136349643104280),(1812,92368641335345),(1814,1607818055877165076),(1815,11275280424),(1818,1153045214564884685),(1819,14362673192),(1821,981899629007347752),(1824,15089733919008555704326),(1826,1080947481573662744),(1827,1080949680596918300),(1828,117659019305000),(1829,12819202169),(1830,118210788794515),(1831,132505782591621),(1832,139104396026044),(1833,9445813951710079991958),(1834,9187564039927376830671),(1835,1157562000612958249),(1837,106397868842561390946910224),(1838,123709756727446),(1842,8302034749398522790045),(1847,114861382656086964934770764),(1851,118209849376915),(1856,999920077985456290),(1857,8338914727846705537171),(1859,122060489285785),(1860,1135039055815188585),(1861,1139543211775852706),(1862,1049456924771401865),(1863,7895909108658213396501),(1864,136353804386328),(1865,14647012049144898576388),(1866,1751958533391613983),(1867,1080950780108546078),(1869,1139528367697231896),(1872,9298276022415904407605),(1873,1139547059529613432),(1874,1441220602986995729),(1875,1085495067304034440),(1876,1085495067840979080),(1877,9150598491986426708088),(1878,1153054010657570978),(1879,8265109703064537825376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752569 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1343dc84710eed 0x24b431d8d1f0062 0x15c422803d0192 0xf04440404d83b6) (w 0x1dac3868165027a 0xc6c1ad83af1986 0x1c402780511046 0xc409586a90f72)) (q (w 0x18402b884501da 0xddc496803d03b6 0x15c01c804d1276 0x326026893b007a) (w 0xf44b086e3011d 0xe5402b884501f2 0x219c2608c9b12ca 0xfc406489e103b6))) (q (q (w 0x114a047c04d1276 0xf44b0808f04da 0xe5402b884501f2 0x219c2608c9b12ca) (w 0xfc406489e103b6 0x1ee2026c04d1276 0xf431d8ae9022a 0x32668f80cc811f)) (q (w 0x23a06bc4bd0199 0x35c44b892d03c2 0x185c2fa83d881af 0x137c1ec40df857e) (w 0x1ee439f85b70bea 0x17c2008481093e 0x33bc33184c101be 0x177420c80d718fe)))) (q (q (q (w 0x24ec5e584670842 0x37e1f8804d007a 0x14d4433836b12c9 0x177446780df0a6e) (w 0x24ec5e584670842 0x211401e896107e2 0x37e06b804d00ae 0x3de4b2836b119d)) (q (w 0x108424282c702f1 0x15f4026803d07e2 0x19d2026c5dd01be 0x13449641078656) (w 0xf44b080f7020e 0x256402b8845120e 0x142c4b280df01ae 0x12a4066404d833e))) (q (q (w 0xf402688670f2a 0x2eec7008e40809b 0x25941c6804c81bf 0xed2026c0c901ae) (w 0x3340268d1f0952 0x3261b085ac809b 0xd0207bc6c71939 0x15b401f4107846a)) (q (w 0x221c4148403038e 0x230a0d1c4bd137a 0x233c0d1801d06ee 0x764638e491c5e) (w 0xe8a0d1c4670b19 0x1fc20d2c38112e2 0x53c0bb41a799a2 0x36c6ac406f80de))))) (q (q (q (q (w 0x6a63428cc082ef 0x233a0edc2390681 0x55c27a42639c5e 0x2aa41a042bf898a) (w 0x233c6ff8404858f 0x17643bf43039c5e 0xc0e1818e2f119e 0x5442c381470f4d)) (q (w 0x53c4e2431583e2 0x33dc5394315862a 0xcae255861113e6 0x230c1318b6f0809) (w 0x156421a4315862a 0x42454b8dd50762 0x1dc43db87db1b9e 0x1fc43f787ed0a1a))) (q (q (w 0x172c24c867317b2 0xc0c46288bb119a 0x101219ac01d117e 0x38bc467836b9a1e) (w 0x71c318897287b3 0x14ec2958d7707b7 0x12d42b286c70b1a 0xf6644383d91186)) (q (w 0x19c43ea81c10075 0x14ac0e385eb0bce 0xc0c00e88870a76 0x18fa01dc3d9062a) (w 0x295c6ae8dad07ce 0x25d43ed8783079e 0x1f9c3f687710f7a 0x17dc2e586730fe2)))) (q (q (q (w 0x7ac46888cf10de 0x1b04362880f1c52 0xec2c685f30b1e 0x7445f88bb1192) (w 0xf644668303118a 0x1f64467403b8aca 0x16fc36285f70c8a 0x1ea4463862111a2)) (q (w 0x123425b84671c52 0xc0c46285650076 0x10d201dc3d9119a 0x190c23a82d506e2) (w 0x1dc41e78c310c8a 0x160c3f687db0fe2 0xf7e33987ef0f6e 0x4d414185991419))) (q (q (w 0x38a471d84c31a4e 0x1fc4468871307be 0x2f6433985170a1a 0xc0c46288bb0b96) (w 0xec46183d9119a 0xc54416801d117e 0x11f41d54315891a 0xeae20287871622)) (q (w 0xf641d58315119d 0x101218ac03b1186 0xa3c4678381025e 0x1eec4078771066a) (w 0x160c4378d771c76 0x153c2b985770ada 0xf64466848d062a 0x26a18ac03b1186)))))) (q (q (q (q (q (w 0xd1c3d3880f1d1a 0x19a40f084990646 0xb9416f84e90c7a 0xb9c2fa862705d2) (w 0xe9453989911a6a 0x15cc2bb8d0d0a8a 0xf6446688870a9e 0x166435e867b062a)) (q (w 0x267c2de86830606 0x26e01d88c3080a 0x121a16fc0ed0681 0x1e1c588868b0696) (w 0x101435e867b0136 0x98c01d88c307b2 0x26e3ab81a48077 0x38da0d2c105043d))) (q (q (w 0x376c0d1403b8076 0x2ac3ea86c50382 0x23042b2805c843f 0xc0c053405d9be6) (w 0x174416803b003a 0x29c1bf88d0814f 0x17602e882d003a 0x21ac3458c791721)) (q (w 0x74443854f0d7a 0x10146f988c10076 0x1cba053c05d1186 0xc0c443857f129a) (w 0x7445f8519080a 0x230c053803b109e 0xfec461401d80ba 0x76131801d06d6)))) (q (q (q (w 0x159436087a90345 0x17629c89f08077 0x2042053c6170571 0x48439f84e311e2) (w 0x2e1435141a390a2 0x2702131c6831926 0xe345fe414f829e 0x29a2181c843108e)) (q (w 0x25dc077822711b2 0xef218ac31b14c6 0x2c92127c15f049e 0x2cec27943358062) (w 0xdae1c68bc4868f 0x2a7a1d5cc030039 0x1eb443443bd8a16 0xd841d643d9893a))) (q (q (w 0x3f40348ac4875b 0xf9e5b3897087bf 0xfe621784390a91 0x11841c080ed1459) (w 0xcc49180c51962 0x343c495867100ce 0xce48786bd003a 0x1512062cc8f06c2)) (q (w 0xebc42c8cb11bb2 0x2ff41e78ca30702 0xbf43f087710eae 0x1af4687892b003a) (w 0x142c3cc8bfc8803 0x1af44df89910702 0x2e542a78c22880b 0x189c0ec8b110c3a))))) (q (q (q (q (w 0x100420285f50c7e 0x1a0c35e80c50202 0x171c44c8c8f06c2 0x343c49582fd124a) (w 0x743388067106e 0x2484687837e818b 0x19c41b84c9018a 0x339c1d680330ce2)) (q (w 0x1b3436140338d7a 0x76646e8066818b 0x25d43f88771050d 0xa1e3f787b70fce) (w 0x721bfce4f0831 0x8bc00e427d84fa 0x20c45328908845f 0x10060a88b82875b))) (q (q (w 0x2472202c5f508d5 0x1cc00e440780b2 0x10465e1869e80e7 0x82610488fd0039) (w 0x2ac213cc2790039 0x71a209c15106be 0x100c25e8cdd007e 0x10563088bbc807f)) (q (w 0x106e27e84650b75 0xc5220ec5c510f5 0x1e9218ac63910da 0xf3c07783af11b2) (w 0x7464a82fd0702 0x19cc3f88771062a 0xc5631c831b083a 0x21b418a85ad1101)))) (q (q (q (w 0x1076335887a862b 0xc541b084319102 0x32444043159106 0x220c18a88750cda) (w 0xd8469d431590da 0x220c18a887f0862 0x26fc6ec841a862b 0x392c0ad86bf0846)) (q (w 0x105216cc5a905b2 0x26fc4ad856d000a 0x392c35f8c4f1ca2 0x105627285a918a6) (w 0x17220dc7330e85 0x1a0c396405d8d9a 0x27543138e148863 0x15fc2a785530d76))) (q (q (w 0x123c24a87b70fb6 0x19cc5ec87ef0fda 0x15b42b982b8886b 0x27545f286e4886f) (w 0x76a21ec3891aa6 0x1b1c67941db8246 0xc7e27c831e88b7 0x2d6222fccbb0f71)) (q (w 0x11863d787b91a1e 0x56a231c5e30039 0x12d423344658a16 0x11a600c846088cf) (w 0x1e4a235cb2110ad 0x1b146ed44718aca 0x11e6363877a88eb 0x2f9a0b8c17302e1))))))) (q (q (q (q (q (q (w 0xf416d41738882 0x110601e8bc685b7 0x19e223dc35f19b1 0x1b1c46d447f86be) (w 0xa4e2f482928903 0x3a0a241c5c70c35 0xa6414b448581ca 0xa661ea8740852f)) (q (w 0xab21eac1f31571 0x143c2cb42ad8bd2 0x127624c89b2890f 0x36ba055c6710155) (w 0xe5426944a181fe 0x134e50e8a68898f 0xdb400e44d78636 0x137e2f0801c86db))) (q (q (w 0x72184c3090039 0x8a400e430b8616 0x89e113801c8453 0x72274c5db0039) (w 0x175c00e44fd8bca 0x140e2ee801c8a03 0x721b2c3650039 0xc1400e430f861e)) (q (w 0x226044801c860b 0x72045c08b0039 0x1ec00e407f80fe 0x1de03b801c80f7) (w 0x72116c22d0039 0xd7400e436386c6 0x92e125801c86bb 0x72115c22b0039)))) (q (q (q (w 0x20c00e42318462 0x936126801c8107 0x7213ac2750039 0x9ec00e427384e6) (w 0x7613b801c84f7 0x8fa128c25304a1 0x94c11d423f84a6 0x90612982408477)) (q (w 0xc4213bc253062d 0x94c189431184a6 0xc5e12985e68627 0xb7a129c25306dd) (w 0x143c5f742df841a 0x8ea299c78506df 0x8ee2d885b50582 0x30f229fc36d0cf9))) (q (q (w 0x21322a2c51717ae 0x10aa2a4c31b06be 0x117c5ac442b89be 0x25d427c82868a97) (w 0x1edc2c2846f0fce 0xd8c69f42878fde 0xf0424488aa89f3 0x152a2c3c15d111a)) (q (w 0x199c277458f849a 0xfb42b784ee8b2f 0x16e41fa8b790b72 0x219c6ce8b5e8b5b) (w 0x112c2288a068b63 0x11461c085150366 0xb2c3a382a507a1 0x25640c589710736))))) (q (q (q (q (w 0x1b743ab87711166 0x6bc06e81b30042 0x219c28c83810e3a 0x36740b4816d008e) (w 0x62e38981630136 0x1dc40c783750795 0x6cc01080090e2a 0xe0438e81af01ba)) (q (w 0x5b402388670a32 0x58c04d8d9d02d2 0xf1a004c18b0e26 0x841c08097017e) (w 0x25c15283c6812f 0x1bbc00481cb08a2 0x6bc01080dd0da6 0x5a402385190366))) (q (q (w 0x26c4338d9d02da 0x58c3b887130e3a 0xc1414e40098702 0x22cc67540978616) (w 0x342204dc439085e 0x20bc26a40dd8a2e 0x934624418b9c16 0x5f43818403031f)) (q (w 0xc161b1808b02a2 0x22521bac48f09d5 0x3a8c4c1862f098a 0xf1e4b288b30992) (w 0x45c040814b13c9 0x14641e38ea310ce 0x7d21e3c9650992 0x30da0fac23107ea)))) (q (q (q (w 0x118c20f44398016 0x78424f44518116 0x135625e854313ce 0x2bbc2c182cf08e5) (w 0x38920ebc1d71832 0xecc2fc42cf8d7e 0xb3c15081d712c2 0x20bc2218c190b06)) (q (w 0x1c7c3b787bb11fe 0x1c24388871313de 0x256445982830e16 0x11ce080854f120e) (w 0xecc1d8843d1455 0xd7426b44eb9832 0x251c10e84eb000a 0x3cc705829f05f2))) (q (q (w 0x2f9441189d50dbe 0x160c60c8a97091e 0x2584221890712b2 0x4ec09a88b3059e) (w 0x3ce1d983b1026e 0x2d0c1ae86170009 0xbe41e8838909ae 0x8764b0893b053e)) (q (w 0x8c4dc835d0f49 0x371407f877302da 0x1dc43898009043a 0xebc07987bb0f62) (w 0x10bc2ad890712b2 0x24ec09a88b3059e 0x75c2478d8e8013 0x3064384871f0b06)))))) (q (q (q (q (q (w 0x3ce0b487130f76 0x152a07fc0b304a1 0x75e6a0817f029a 0x75e0eb80730a95) (w 0x152a10ec10b0a95 0x350c10e41138226 0x28940a8817f02f6 0x78408984e2843b)) (q (w 0x3c41974113897a 0x2ba44f087dc85f3 0xc8c28381c6865f 0x13bc3ee8c750b32) (w 0x22741f983eb143e 0x3262275c4bd03c2 0x14bc0cb45079b96 0x65e25485071536))) (q (q (w 0x39dc1aa83bf04a1 0x1d42a583230b6f 0x5440be80810116 0x161e2bb858680eb) (w 0x276c279836711cd 0x227426286671d5e 0x5441b3817c8b77 0x315c2dd85cb822e)) (q (w 0x172a2ddc89d098a 0xd9c03a40818102 0x13c45de84030c5a 0x2fc40408eaf1a4e) (w 0x20649d889d0b76 0x3b4080863b1221 0x16ee35582508807 0x172e2a083f709c5)))) (q (q (q (w 0x29345bd825106a5 0xd7c18d8549186a 0x13a429f45d78242 0x176e27e8b0e8a7f) (w 0x33a2eec40f1276 0xc3c13e45e18966 0x6ac2cc844c861f 0x13ac19740e981d2)) (q (w 0x9ec19080968357 0x63a197c36309f2 0x1754753418f93b6 0x32142a5444d87da) (w 0x36d44c644eb9b82 0x13f433e44f98252 0x78404781aa8bc7 0xd942f141ab897a))) (q (q (w 0x8ee331823a8bc7 0x16da01ac0350669 0x9ea191c32302ae 0x9ee1ac835713da) (w 0xc841ac824b0539 0x9f2190ca691406 0x8bc53543358616 0x17962e78a788b6f)) (q (w 0x93403b827b04f1 0xd4c6d0827484f3 0x1ee03d830e84eb 0x17641f8823b09b5) (w 0x171401e89388477 0x33da13dc9331392 0x10c434f839b08b2 0x362a187c6830c22))))) (q (q (q (q (w 0x11a2218c56d0a62 0x3a1a22cc00f002a 0x141b444698ada 0x179e01e82f08a63) (w 0x1854164845d0cad 0x17a62318dc688bb 0x4400b801b0a95 0x5e29c85290023)) (q (w 0x187a00dc563177d 0x1384133452988f6 0x116634684590076 0x1404307830b0cb5) (w 0x33e4508854a8a73 0xfbc234854c8ac7 0x114404589db1a5e 0x7c40a384b508c6))) (q (q (w 0x3c00a854a88a3 0x2dc07f400f8032 0x16442938466802b 0x2de2b480108033) (w 0x4200cc0190b29 0x28bc00c85690abe 0x3fe2bb8e088033 0x1ce039807f0a95)) (q (w 0x1fe15d82c104f9 0x31da15dc22712ed 0x75a0a2c145021a 0x75e18d89e9156e) (w 0x31dc5ae811d0b1d 0xcfa234c9e9028a 0xf046dd4527845a 0x57c66a454d8aee)))) (q (q (q (w 0xaea0afc35d049a 0x381a15dc35d0742 0x36fc49043a1875e 0xf040ae8e528ad3) (w 0x378c216458f8aee 0xa8e15189368b23 0xe3428b82870fed 0x5bc0eb45f98ce6)) (q (w 0xd8c2db8469028a 0x75e187801082df 0x1b82234c35d0e09 0x2a140ba460587c2) (w 0x18561b18d4c8c17 0x1dd429e847d0b25 0x164e2b286c1126a 0x254c30dc1bf10bd))) (q (q (w 0x188633383408c3f 0x18b60f981eb1011 0x57c1ae8ca50b6d 0x19263f180108c7b) (w 0x42327c1ad002d 0x5c35346518c22 0x5e3638c530c26 0x4414e837b1429)) (q (w 0x314c02e80170c66 0x4200bc95b0eea 0x1b1c07b805d8ae2 0x1a24261819486f7) (w 0x18c41de8478832b 0x16bc0ca8011094a 0x6562b286c703d6 0x314c218832b0021)))))))) (q (q (q (q (q (q (q (w 0x2c8a195c6830d7e 0x1d40858117031e 0x3c651811f06c6 0x63e33987f10eae) (w 0xfd40e38e4d1645 0x8ae11585b907da 0x2a9410286ad03a5 0xc2c0e3827d0956)) (q (w 0x1fc1158de907ae 0x9e403a83211a4e 0x63c2de836302a2 0x420c7c08b001e) (w 0x52e2ba814b1a4e 0xf420e9c48f0dc9 0xecc1d8843d0b22 0x25b40e9874d1c0e))) (q (q (w 0x26a410187f10ee2 0x1fbc3db8c190fce 0xbdc0848746840b 0xa8409d84a10dba) (w 0x23fc1418c1d0f1a 0x1dc410288431762 0x80c3f887570e26 0x107433987e71352)) (q (w 0xc046e6422b8126 0x5740f4854c84f3 0x11c03643bd900a 0x381c3c686ed0942) (w 0x373c1de81010506 0x1c4c3b884e50126 0x19cc3f389a90fe2 0x15340f4881c80db)))) (q (q (q (w 0x1aec313815d04f2 0x1f6c03683af0cd6 0x1b62bb86730fda 0x10c230824d1345) (w 0xbe410684d107c2 0x7943838191036e 0x1842508047036a 0x2bf43c6854d05d2)) (q (w 0x2ec414183c102ba 0x1a34341806d1086 0x1fc43ab871309ca 0x19cc3f389a90406) (w 0x163a021c5770392 0x10c08f406d8da2 0x19c4651822b00da 0x19cc3f8875709ca))) (q (q (w 0x3ab2021c40f031e 0x44353856d0c26 0x37ac35f8c5317be 0x1d0a036c847059e) (w 0x4ec74982f70212 0x6644eb4191983a 0x2f042b684c30a12 0x1a0c629850b0022)) (q (w 0x64444184cf059e 0xa0c3c682a10942 0x3c036810111fe 0x1c4c3b884e50126) (w 0x80c2fc87f10eae 0x66633987e71352 0x23fc0dbc4a10321 0xcec424878d0542))))) (q (q (q (q (w 0x24c0cc8a99104e 0x80c389877109ca 0x26a43f887571946 0x1b20ccc6730fce) (w 0x88a115c00f0e92 0xcac0c942f78e4e 0x1f9c007822b150a 0x1bc40c9422b8ce6)) (q (w 0x15dc1158827150a 0x1fc43ab8ca30332 0x63c021840f0ce6 0x145401782f68087) (w 0x642017c4cf09a2 0x1c4c141816d0046 0xaa401787a10ee2 0x171447d873d065a))) (q (q (w 0x2ee445c88ff0202 0x4ec6d7825e805f 0x2824141816d183a 0x2ee401787550e22) (w 0x18d4053402f8202 0x6ec0dc86191686 0x1a0c2bb8afd14de 0x6bc38e8bda814f)) (q (w 0x29c723838b0a32 0x2bf417481e50306 0x15dc1e0815d0a9a 0x3a24341802f1d2e) (w 0x39146f48101150a 0x80c0db402f801e 0x60e08082a111fe 0x6464a9832b10bd)))) (q (q (q (w 0x3c33581999946 0x19ac53f8190836f 0x6dc00787551412 0x24c0178175150a) (w 0x63c021840f09ca 0x142c54c84ce805f 0x7d2021c03b0a7a 0x2c8c28180831652)) (q (w 0xdac3558bf51076 0x64a0dbc843108e 0x15940db81a7834e 0x26a402187f10eae) (w 0x209a021c6730fce 0xe9c5108099162a 0x3c42386ab17ea 0x193c2318673034e))) (q (q (w 0x10c2b286c7192e 0x16e41c681248087 0x24d41fa82311d12 0x1aac5fa83a71646) (w 0x37a42de8565001e 0x64a04cce450202 0x15943638c970c9e 0x385c29c8480824b)) (q (w 0x12d400781250dce 0x15943638c970a16 0xbc0c780430132 0x12d42288594805f) (w 0x15943638c970c9e 0x205c31382788087 0x21cc3b081e915fa 0xbe0178bf68133)))))) (q (q (q (q (q (w 0x17fc2058e511245 0x35e20c7c381071a 0xbc46e41a787ea 0x3bc125839a805f) (w 0x29a472588d906a6 0x6de18d835d0576 0xe041138b130685 0x15fc2a7828718fa)) (q (w 0x18e40cd8c910a2e 0x1fbc3db87e71352 0x216a0fac35d0636 0x7d4339422b965a) (w 0x24cc0db89530da2 0x19c431c819b0cd6 0xc6c41541f5805e 0xc3c2cc825f8022))) (q (q (w 0xa1e62986bf05b6 0x5bc03a847b07ad 0xcd20b7c35d0116 0x11bc0bb42f7844e) (w 0x1e0c3d18c19065b 0x1fbc3b88a490f6e 0x19cc5ec87f10fce 0x11a44a9887b0a2e)) (q (w 0x253c47d88a5050e 0xbc0fa866b1266 0x227a0fac66d0126 0x7d446e433587c6) (w 0xdae00781b683eb 0x2cea1f6c52904cd 0x17cc0f9841f0a56 0x10c600784b70112)))) (q (q (q (w 0x12a1f6c00f07d9 0x140c60783a70c6e 0xd4c125800f0aca 0x20f2025c31b06ba) (w 0x7d4017866b07da 0x12c6d0827c88a3 0xd7400785030756 0x111a025c22d0106)) (q (w 0x1912223c5130d1e 0x11866ae8dad169e 0x16cc1f08665058d 0x12c2a542c78b72) (w 0x12e2b2815f17ea 0xd0c0548b811309 0xc6c65287651142 0x2c8c116811f08f3))) (q (q (w 0x2cb40af835d17ea 0x18e400785650326 0x7d431c836b08a2 0xa1c1b54451805e) (w 0x210a1b5c00f005e 0x1ec0fb44a587da 0x10ec2f58dc102e6 0x89c29c84b508c6)) (q (w 0x11a4240835d17ea 0x325c169815f0636 0x129402184b50d8e 0xbc1b5800f0aca) (w 0x2c8c116847882e7 0x21940af835d17ea 0x3c2b28963165a 0x14ac1ed801088f3))))) (q (q (q (q (w 0x1b1c64b800f0a76 0x1ec59143db8aca 0xd745fa81f7044e 0x15940af84690902) (w 0x2f5443444a5801e 0xb4c1ed84a48a13 0x11e423184a58d8e 0x11441b5817302c6)) (q (w 0x26120b9c1f5005e 0x8bc1d582750496 0x7d61ae831b0a06 0x5ba0b9c17311b9) (w 0xbc0b9819b0b7a 0x18e431e8de886d7 0x3a245d381a888a3 0x391c6d18519036e))) (q (q (w 0x252c1b58e4508a2 0x18e42e2819b1266 0x5d20d4c173005e 0x1bec0b985bd02de) (w 0x18040bb416f805e 0x11bc2ce87690f06 0x2f5c2a28c190f46 0x145c33588fb127e)) (q (w 0x24c16689c905e2 0x1394143846903ea 0xbc0b981a91172 0xf2c5ce816882ef) (w 0x33043b887130e3a 0x2e9c6d1887b0a2e 0x64c335893310be 0xa1c0b1817708d2)))) (q (q (q (w 0x3c0d4816f1172 0x12c6f4416f805e 0x12c02184a48097 0x3c0b985bd005e) (w 0x1704491402f82de 0x3c44288e105b6 0xbe01788dc8097 0x5be1a88da104e5)) (q (w 0x42017c02f17ed 0x50c03941738ada 0x17c400841438302 0x5de62986bf061e) (w 0x7a404f830901a9 0x1b1c0d681d68303 0xefc6ee80a88353 0x243448c41b7851a))) (q (q (w 0x312c1a741d79746 0x7d61ac83550d76 0x19ca07fc1e701fd 0x22e4102c5d1040a) (w 0xb364428093005e 0x217a178c31707ad 0x1a0c335887b01fe 0x1fc43ab8ca3059a)) (q (w 0x3fe01785d10ce6 0x15dc0fac1b703e9 0x94c20e83c102ba 0xbc007867101fe) (w 0x103c45c82cd0d06 0xb362a78dba81ff 0x17e207fc0ff11b9 0x240c4a789630b92))))))) (q (q (q (q (q (q (w 0x1d244414205840a 0x174433987e70b1e 0x24c10286710da2 0x163c43f434f89ca) (w 0x13940498205069e 0xbc46e86710da2 0x7d207fc40f01fe 0x5405d42058cc2)) (q (w 0x153424481e31c22 0x3d426740bb82ba 0x2ee1e080ba869f 0x1aec1ad82e504a1) (w 0xe2c30d435980b6 0xebc1e487ab12a6 0x54432f866706b2 0x253c2b28267187e))) (q (q (w 0x2a0c651861e84cf 0x1dc43ab8267107a 0x253c2e886730fe2 0x237407f802f0cd6) (w 0x1b041e1893481ff 0xdae333835884cf 0x2f4c5e743c38cbe 0x359c0eb43c985fa)) (q (w 0x1d5c36b86dd0542 0x4dc09d80690ee2 0x19cc19d878d0fe2 0x5444f1835483af) (w 0x1dc417e831b06be 0xbc2e886730fe2 0xecc18a445181fe 0x189c31f82af176e)))) (q (q (q (w 0xf3c1d783710d76 0x1fc43b882fd17fa 0x174433987ed0fb6 0x182433f839688d3) (w 0x1aec313863f055e 0x25b41e783af06e2 0x209a23cc2fd17fa 0x11e42cd8005077a)) (q (w 0x1dc422884e508d2 0x1f6c3798b930fe2 0x19cc3f787b70fda 0x1a0c07f802f0ba2) (w 0xb2c21a828a877b 0x17d435283f90c6e 0xebc35d86270c7e 0xe3c1e78381070a))) (q (q (w 0x67c28c87f517fa 0x1fc43b882fd077a 0x1f6c5c987e71352 0xbc2e886730fda) (w 0x2f8a1c2c40f0d06 0x18fc002883b05aa 0x142c5a185f50c2e 0x1edc3f387bd0afe)) (q (w 0x1fb43ed8b930fde 0xbf41e783710702 0x19cc3f8877117fa 0x36b424d43bd8ba2) (w 0xaa4157879112be 0x21dc5e787330546 0x1c4c17e88f31072 0x2ff43f687db0e6e))))) (q (q (q (q (w 0x174433987f10ee2 0xa8c56d83bc8547 0x153c2bb84370886 0x114427280ff070a) (w 0x1f6c5c987ef0f6e 0xbc2e886730fda 0x182451e8c128547 0x18fc24782af1006)) (q (w 0x306420642af9342 0x18a435c87e5070b 0x25b41d782af0c4e 0x30c41e787730b36) (w 0x254c48586d1000a 0x2e4c151893d108e 0x1c4c4d487b70fb6 0x1f9c3f787ed0ee2))) (q (q (w 0x19c417e86730fe2 0xbc2e884e501fe 0x74c1c242a388a2 0xecc32642af92da) (w 0xb7c64543859832 0x266414582d104ba 0x1adc3308691070a 0xe041d7854f08de)) (q (w 0x2ff41e7857f17b2 0xbf4272880b14da 0x1edc3f887370ee2 0x31744d48c910fde) (w 0x19cc3f3897518d2 0x19c436885170ba2 0x3fc01782a30d1a 0x1aac08e83dc8547)))) (q (q (q (w 0xd7c61f807517ea 0xa8e151840e85bf 0x2ff41e783911acd 0x41a1c2c2fd0e66) (w 0x349c1a34107873e 0x33b42f943478aca 0x5d41c28aa31026 0x1f9c3b887131352)) (q (w 0x15942e886730fe2 0xd1c09a84e50126 0xbc00785930326 0xcea1cfc4510546) (w 0x2fb41c783cf1b8a 0x242c43482fd01f6 0x19cc3f887130ee2 0xe121dec02f0ba2))) (q (q (w 0x1c4c3b88b2d10a6 0xef42e886730fe2 0xa8c017826702ea 0xe7c272809308a2) (w 0x99c05d841c84cf 0x99e01782a30aca 0x1fa459b865f06b1 0x5d21dec565073f)) (q (w 0xaa46b343dd88a2 0x2ff41e7873312be 0xc564858825062a 0x1dc43898cab0709) (w 0xe162e886730fe2 0xe1431685ef0515 0x2ff41e783870722 0x19cc3f887370ee2)))))) (q (q (q (q (q (w 0x13dc5c483150ba2 0x1c4c3b881eb03e6 0x174433987f10e6e 0xef20f9c4e50126) (w 0x3ec18d8169026a 0xf3c1d7895b10d2 0x1fc4389877105fa 0xf740f985d10ce6)) (q (w 0xbc07f82a304ce 0x2ff43358ba681f7 0x174433987f10ee2 0x3fc0f980fb0d1a) (w 0xbc15183dd04ce 0x3fe0f480ba81f7 0x1f40d341f38aee 0x29c13441a78472))) (q (q (w 0x237407d88b8814f 0x1f440a0825c81f7 0x1e941a9814d0486 0x16520a0c31b06be) (w 0x1ea45ad846708e2 0x3ec5fb42678d82 0x9a603286d681f7 0x75c6b380f1064e)) (q (w 0x1c4c57f8771079e 0x30c41c486730fe2 0x30fc1b584f283af 0x146c61942a382a2) (w 0xc5c03e8ca0862b 0x14f42708bb303ee 0x1ea4133803b08ce 0x1aac3dc84e512ae)))) (q (q (q (w 0xfa2133c56517ea 0xd3c26887f90a2a 0x1fc43ab800101ea 0x254a000c7e71352) (w 0xcac4a94327989e 0x19ac07d800f1856 0xdae142802e869f 0xc9c2a789ab0321)) (q (w 0x19ac0c8c933124a 0x17fc1d780fb001e 0xe1662780fa864f 0x1edc6188adb072d) (w 0xe5e339840f0fde 0xe5c025c2870095 0x3c1b483850a9e 0x3a543ac832701f6))) (q (q (w 0xec42ff8093075e 0xe241078bc8864f 0xe042324397805e 0x1fbc3db8c310afe) (w 0x12c07d8673081e 0xe5c1b483850a9e 0xebc07d800f064e 0x1f9c4d482028097)) (q (w 0x75e017867303ae 0x3c0eb85c90321 0xbc2ff809301f6 0x23cc28c80ca8323) (w 0x26a43898bcf176e 0x1fc43b883d10fce 0xd6c0ed8c588197 0x394420588690636))))) (q (q (q (q (w 0x248420a893c83af 0x97412181d7000a 0xe04065838f0552 0x1fc43b8873707a2) (w 0x17fc04980fb0ce6 0x254a065c191005e 0x17241b581d785b6 0xecc02581910196)) (q (w 0x3ec017800f0762 0xcac424404b875e 0x942065c6bf182e 0x1aec105863300aa) (w 0x78c61f865f0cce 0x21a4423815103ce 0x64606587e51106 0x79c2bc84330021))) (q (q (w 0x1a0c35f82cf0292 0x102c41b885910ea 0x30c20a4c00f0322 0x1afc3e341918716) (w 0x1724492895310f6 0x76e2ff80fb005e 0x25246fb85d50b69 0x8340c783e10196)) (q (w 0xb4417c85e509a2 0xa2c09a80470e0e 0xa0c0b6820304a6 0x40461882a10ee6) (w 0x1d5c4d4816311fe 0x5243b887130e6e 0x19cc0c887f10fce 0x3ec007867103b6)))) (q (q (q (w 0xbc2ff8093075e 0x2dd40ad40cb8096 0xe142a787630702 0xda428c819f0d7e) (w 0x17fc07d8b030292 0x39440c9415b805e 0x3ec0028c310702 0x21da0c7c02f0bfe)) (q (w 0x646490893d07fa 0x140c785c903ad 0x12c065815b0322 0xebc07d802f001e) (w 0xe34618404b8bfe 0x145c57040cb8096 0x1724499415b871a 0x12c017815b0196))) (q (q (w 0x1e8c1b78d708197 0x1edc3a38c9114da 0x1fbc1c889a912ea 0x56e3398c310fce) (w 0x172441e847f0509 0x16120c7c02f09ca 0x29b43d1836f065a 0x1c4c4ba876f0f76)) (q (w 0x359c399870b0e22 0x63c47d8ae10722 0xec41d9815b0b92 0xbc1d780fb0c72) (w 0x64627280930a2e 0x102416887291719 0xe44536846f0516 0x1dcc61e87a30b36))))))))) (q (q (q (q (q (q (q (q (w 0x1c4c0498b3f1862 0x1fbc3db87f10e6e 0x25d463489a91922 0x75e28b86730fce) (w 0x304c6ae80230ac1 0xb444cc825d04c2 0x29b42bf828b08de 0x32446348bd9054e)) (q (w 0x1cdc4d489750f6e 0x1fc43f387ef0ee2 0xbc07d86390ce6 0x64427280930a2e) (w 0x41a011c04b0196 0x9441dd8055036a 0x15dc0ae820b0596 0xe1c43d8ba70516))) (q (q (w 0x63c5708b3f0722 0x64401185c90636 0xebc00784e50126 0x145c065802f0d1a) (w 0x172449240238096 0xecc336809302b6 0x1834008415b8762 0x21d44ef88368323)) (q (w 0x3ec31c866d03ae 0x23820adc02f02b6 0x8c0ad802f0b92 0x8e20780cb0096) (w 0x1e8c536836f194d 0x1362025cc910e66 0x95443d40cb82a2 0xc3c0b9415b92a6)))) (q (q (q (w 0x5ce35f8c4f18a6 0x64a0ebc44f0525 0x109401183af12b6 0x142c64b41db8cda) (w 0x19ac61f883c84ab 0x359c12a87f50e66 0x1fc4389866d0126 0x95633987e71352)) (q (w 0x19ac5d385af10f5 0x1a343398c2704aa 0x1adc32f86890022 0x3dc01786c70aca) (w 0x76c1d780fb0046 0x504399883684ab 0x309a0a0c381071a 0x15ac1bd85af19a6))) (q (q (w 0xebc0a042a790ea 0x24c6b383d111de 0x1dc43898737054e 0x1b1c1d786730fe2) (w 0x76c12a802f01f6 0x6420a0c0230cda 0x1adc142865d0d12 0x3dc363802f0aca)) (q (w 0xbc2e488e101f6 0x1b1c2b28ba48323 0x248c54c821a83b7 0x3140ec81a9059e) (w 0x1b1c75684710abe 0xe441e841a9853e 0x1dc43ab81a90816 0x6440a0829f03b6))))) (q (q (q (q (w 0x3ec1d780230cda 0x64433987f1001e 0x2e8c011c3af0046 0x6b407386488283) (w 0x37f2073c5650d8e 0x2a2a0d4c749071a 0x254c1a78e510702 0xa1401180fb0352)) (q (w 0xbc0a085c91266 0x11bc2138998835b 0x133402587730b0a 0x1c343db8ae50afe) (w 0x145c4d489751492 0x254c3b4876b0ede 0x6b40c78173079e 0x173c0118639001e))) (q (q (w 0x24cc272809301f6 0xbc0a085c911f6 0x63e0d481988097 0xa1c046860512a5) (w 0xf3c3b489ef031e 0x3ec00782851266 0x5042e485bd0046 0x3c0258a03005e)) (q (w 0x1f4476402391ba 0x2fd42b1854b03ee 0xf6c16983c10d56 0x172447082850aca) (w 0x64407d86c7005e 0x158a011c0230282 0x2b9c69b404b828e 0x3846aa408d989e)))) (q (q (q (w 0x2340c9414182a2 0x19cc3f787b7081e 0x31a40eb408d81f6 0x25d428b80dd0dc2) (w 0xbb42cd8639081e 0x37633987e705ea 0xf04424832b1899 0x12e40a0806c828f)) (q (w 0x21a441287330baa 0xe041c18e510e86 0x328c1d781471232 0x3c10180dd011a) (w 0xbec336809301f6 0x1c4c01182f505da 0x1f9c4d487f10eae 0x152a036c02f0ce6))) (q (q (w 0xa540688c150166 0x23625c80eb03d2 0x1c842ac869b03a9 0x2ce3f787b70fe2) (w 0x1b400781730325 0xf6416340d181f6 0x209416485d5013e 0x183c2d482350702)) (q (w 0x3441d78a031232 0xbac07d800f081e 0x1f9c4d4802305f6 0x346036802f0ce6) (w 0x1e2406eca6d1cb5 0x25d428b8c690e8e 0x3c2bb808c82e7 0x6463c1841a831f)))))) (q (q (q (q (q (w 0x20e4115818f10ee 0x19b4175847f031f 0x23cc3f887130ee2 0x1fbc3db81731032) (w 0xbb417a86730fce 0xbc17d80fb0c72 0xe0456541998046 0x2464307823510b6)) (q (w 0x6641d78a0316c6 0x1b406881731032 0x19cc3f387ef0f6e 0x3c17d82ed05ea) (w 0xbac07d8639005e 0x1b633680930046 0x3464a4832b10b9 0x1d3442581330b09))) (q (q (w 0x1f9c60c818d0166 0x2ce38b87ef0f6e 0x2cc0a4824702b5 0x328c39b80010dba) (w 0x8544d481a50406 0x1df46bd8383078a 0x1fc43ab88151aa6 0xbb407d86730fce)) (q (w 0x19b40498023005e 0x51c00080b28267 0x354c6bd877d0266 0x34440a83c50706) (w 0x3ec0078ca30406 0x8c176866d0126 0x1f9c4d487f10eae 0x97a000c02f0ce6)))) (q (q (q (w 0xda435f8c53061e 0x3c2078001000a 0x166433680fb005e 0x24c0b9400180da) (w 0xbd417682fb0cda 0x19cc3f787b70fce 0x4ce54789308167 0xbac07d80cb031d)) (q (w 0x1c4c3b882f505da 0x206447986730fe2 0x51e011802f05f6 0x7bc5ae806f04a1) (w 0x20e40a8811906be 0x2d8c43b885b0322 0x51c1d783c1077e 0x2cc47988190266))) (q (q (w 0x1f9c3b887130002 0xbb417a86730fe2 0x3ec31c802f05f6 0x1b433680930046) (w 0x1afc5fd400191ba 0x182c0a0885e80db 0xa4c348406f9442 0x2ce4ba8a4918d2)) (q (w 0x368c0c8808d10f5 0x112416f879b107a 0x16142bf846f0a9e 0x3c3b4870b0f62) (w 0x252c17580fb0c72 0x207417a82ed11f6 0x145c011802f05f6 0x2ce28b80b2811b))))) (q (q (q (q (w 0x2cc46e806f0119 0x207425c806d12a6 0x24cc17d82ed05ea 0x16f42e485cf050a) (w 0x18e4017800f0002 0x601182eb01f6 0x39440bb86330735 0x409280fa80db)) (q (w 0x248c062840a80df 0x433680fb00de 0x5c1ed886880df 0x1d5c40a83810716) (w 0x142c28440178fe2 0x108c1b483db192e 0x3c3f389a9002e 0x1bc01780fb0d8e))) (q (q (w 0x5e33980010aca 0x246447f838105b1 0x1d5c3998d330e86 0x21d433987f10e26) (w 0x102c0ec89571d36 0xbb417a801711de 0x24c01780fb0046 0x34da00bc0010cda)) (q (w 0x173c4a9893f0c9e 0x3ec01780170b92 0x183c46f40178002 0x12041ed885d00df) (w 0x8c175800f1442 0x400b80fb0d8e 0x201c5968804811b 0x1204363806e8167)))) (q (q (q (w 0x8c1758001001e 0x65443c40c581f6 0x20ec596819110ba 0x2341f680c511ee) (w 0x1f9c3b8871312ea 0xbac07d86730fe2 0x8c17a82ed002e 0x43368093005e)) (q (w 0x27403e8602811b 0x2cc5fa854b1992 0xf6c25a86ab06f2 0x2a3c24083ed051a) (w 0xbac00786730fce 0x5c34680fb0d8e 0x1594011802f05f6 0x120200bc08d0002))) (q (q (w 0x17242e7893f00de 0xbac017800f002e 0x3ec00086c70046 0x191a000cbf711ba) (w 0x66c66e8437007e 0x4d45788d68802f 0xae41f58af51852 0x1062011c4a910d6)) (q (w 0x5e44ed87b900ee 0x2ba426d89e10f2a 0xae41f5819b097a 0x211c3ae8826805f) (w 0x16f4339833b0fce 0xd407681790842 0x23646b48507191a 0x2bd46228c29026a))))))) (q (q (q (q (q (q (w 0x21ac15c83eb097a 0x12a433880170da2 0x352c4ed40358002 0x544045892909e2) (w 0x44a037c4bd06c6 0x1fdc413850b1932 0x20e4423838d1882 0x64c511811e811b)) (q (w 0x15fc28584e30a42 0x78433987ef0f6e 0x391a059c3eb097a 0x37a45118d1f0f2a) (w 0x23405980c59d12 0xd42a7819b00de 0x21ac01782b907d6 0x5c25486710da2))) (q (q (w 0x42017c40f0002 0x1de46298e8b0a5a 0x3c1028354811b 0x41bb802e8167) (w 0x140c118827c8227 0x27fc0e341258106 0x12a4283819713b6 0x386442f4133801e)) (q (w 0x385c0a0c1331446 0x179c25e803d09da 0x51e0078001011a 0x1c4c2718af1104d) (w 0x2f643f8850b0a3e 0x12340008c450ce6 0x20c2108193081e 0x4d42a5813307e6)))) (q (q (q (w 0x2bd466584ed17ea 0x44c04684bd08c6 0x9ea0a4c00f0002 0x46228113028e) (w 0x228c27a41138292 0x51e00784bd18ee 0x55c2a581290a4d 0xc6c1ae815f028e)) (q (w 0x41bb80010226 0x51e0ae80b28227 0x4cc0c981df023d 0x12f462284ed0293) (w 0x3c0008035011a 0xfc2984035881e 0x139466584ed011e 0xd40898001097a))) (q (q (w 0x3a4456403f801e 0x276c04781331146 0x12f45748ccb09da 0x74c6ac408f801e) (w 0x3a61b782fd062a 0x401f868d011d 0x401a81ab006a 0xfe0078318806b)) (q (w 0xd600083770069 0x17ea047c1ef1a25 0x5b40b580f10276 0x24f4670885a8227) (w 0x64a09dc38d0716 0x15cc2b6801119ba 0x47a0adc001006a 0x37e40ad854f1882))))) (q (q (q (q (w 0xd42b9856d0022 0xea208fc1750002 0x49c64189db02f2 0xfac65e89e109b6) (w 0x12f408f8ae919ba 0x15b400885650002 0x47e00780350ae6 0x1842108463005d)) (q (w 0x123427180ed0f1a 0x1edc2bf85830a16 0x47c2a786730fde 0x15b400883eb0aca) (w 0xbe00080350ae6 0xf42f38141082d 0xbc2de80c50956 0x440008cdd07d6))) (q (q (w 0x47c01a85730ada 0x4d40a484f0805f 0x142c27180ed0676 0x19cc3f787b70afe) (w 0x47c0b1854f097a 0x15b400883eb19ba 0x50600080350ae6 0x4466e80c5023d)) (q (w 0x401a85730ada 0x31401e8284818b 0xbe000802f0282 0x5e44ed83a90a95) (w 0x32f426d89e1024e 0xbc5748cdd07d6 0x442b28001097a 0x3c01a85730ada)))) (q (q (q (w 0xbe01a8565081e 0x220a01ac2310b71 0xf662687e5028e 0x15dc34181e91b75) (w 0x9e2062c3c102ba 0x208c08fcdcf15a6 0x15dc57e8627018a 0x5062f188810d06)) (q (w 0x1d5c4d481830505 0x1eec3d887710e26 0x51e0808583139e 0x26a438684a102d9) (w 0x2bbc3b4876b1d26 0x1d343c285911c0e 0x51a0a4c1011a46 0x5040a48559091e))) (q (q (w 0x178c48384e50126 0xa2c16586368283 0x1d5c23688ff0542 0x1cac3f089990ee2) (w 0x189c180849904f2 0x15dc06286bb1046 0x241c27280931102 0xebc08085e30d06)) (q (w 0x864198415b8282 0x2bb43b48e9313de 0x16444ea8d5307a2 0x4042478be50f0a) (w 0x16446a98aec82e7 0x51c2ac81cf1096 0xec41d9817582e6 0x1434080814102b6)))))) (q (q (q (q (q (w 0x241c27280930a2a 0x178c18288450bc6 0x178c18288448283 0x5042f1896082b7) (w 0x5de27e899e8283 0x2843b88aa701a9 0x208c3dd81e9095a 0x2866e8858308a6)) (q (w 0x50206ac559028d 0x2a2a0a0c00f0656 0xcaa0a3c84b1aa6 0x13142a54179801e) (w 0xbe42cf827e831b 0x190403187070562 0x1f6c0b68027018e 0x27bc4d4870d0df2))) (q (q (w 0x2bbc3b4876b0eda 0x2841808dcf08ee 0x2bf445e88230c4e 0x22042bb8a6f018a) (w 0x348c236848f01aa 0x13940ad8101028e 0x25640a085150d1a 0x1a0c0bc8961120e)) (q (w 0x14341d88174804f 0x1532031c1010a2a 0x25442df8947014e 0x15dc3418afd12c2) (w 0x286440800f02ba 0x9c1d7815b00c6 0x258448389590282 0x4dc369402782f2)))) (q (q (q (w 0x88c30c87231102 0x3c0808907128e 0x5b425080471c26 0x1dac4f789a90e1a) (w 0x1a0c1e78aef0ed2 0x282031c15b0202 0xbcc03183af0766 0x50428580270596)) (q (w 0x5043f9817912c2 0x3a2c3bc882e804f 0x24742858063801e 0x5c48e40a1804e) (w 0x9e0bb80a1004e 0x2474050c063002d 0x9c28588670a32 0x3c2bb8b90814f))) (q (q (w 0x2e442b68650818b 0x31e0078c531322 0x187460d40d58a16 0x32c435e843704c6) (w 0x4de00789911722 0x29c013850b01aa 0x29e0638136804f 0x4de00885990909)) (q (w 0x65c24f8a331179 0x3c25e82dd17e2 0x4cc5a08c748283 0x51e48e88671932) (w 0x142c4b285170a3e 0xfac21b4027804e 0x9a0adce8118f6 0x38b453a40278bc6))))) (q (q (q (q (w 0x32ec21b4175842a 0x63e7408c7b07d6 0x32ec4c44191801e 0x1e120c9c68d152a) (w 0x3c40e9811304d2 0x245c2a78a8701fa 0x1c343b489ef11d6 0x2ff43b787b70ed6)) (q (w 0x64c48982171236 0x143c0c8851702c6 0x3f61c6850b0a36 0x3a4c36b8065115d) (w 0x2a1c07881d30f0a 0x1aac5fa854b003e 0x1dbc4f787b701fa 0x85c48d8bfd0ed2))) (q (q (w 0x58c1c681931226 0x143c0c888eb122e 0x3c628b850b0a36 0x2ec277865f0131) (w 0x171c3b687db02ba 0x15dc1c6891b17fa 0x24540788cbb10e6 0x51c346819107b2)) (q (w 0x142c01385170a3e 0x217c08d883c8133 0x20ec08d885c81e3 0xfdc10b843681fb) (w 0x3c40ba80fd0227 0x31ec4ee83e101da 0x101c007838d1d02 0x145c28f81470132)))) (q (q (q (w 0x28204cc0270a16 0x28604c89650a16 0xecc0e78d7b15d9 0x4042ac874d0292) (w 0x4d4389828281e3 0x123c0a440fd8fc2 0x3cc6a28dc50e56 0x28b40d083890706)) (q (w 0x3ce2e382fd0202 0x29cc5768135036d 0x51e00786830702 0x189c0fa80fd0c7d) (w 0x2d0c0548a030bea 0x1a0c080814718ce 0x2470640a9801e 0x2a441784731c16))) (q (q (w 0x15f427280f3128e 0x58c129890712b2 0x264b085c705fa 0x8546fd80ff1045) (w 0x15dc4b085c70202 0x3f4054894681fb 0x2444085770153 0x14340b182530a16)) (q (w 0x259428c88670a2a 0x25842e382fd0132 0x9c0508951123a 0x3c405488808013) (w 0xbf42e380090a9e 0x241c4ac850b12c2 0x58c129809912ca 0x219c28a850d004e)))))))) (q (q (q (q (q (w 0x2544050891d0a32 0x14640bc88668013 0x2644b280a1123a 0x1344a340098012) (w 0x219c1c583e102ea 0x3b44a8896519c2 0x247425e84dd09b6 0x211404c80270a16)) (q (w 0x2f4c15a40a18012 0x1da43b689ef0fb6 0xf1c44040a985fa 0x51e0bc896481fb) (w 0xe241c18737141d 0xbf453a8d570f8a 0x64e0f78a368323 0xe241c18d450e55))) (q (q (w 0x8da0cac499093a 0x152c0088a0307de 0xa8c5fa866318ae 0x153c61f814f0136) (w 0x251c0c98823032a 0x5443418d270322 0x171c17e890712b2 0x3d408284cb001e)) (q (w 0x2644b2802701da 0x146443385150a1a 0x21144b089510142 0x351454e41998012) (w 0xe041c483830d4a 0x62a0cdc2fd145a 0x2a41d0418b801e 0x153c2ac82a30e9a)))) (q (q (q (w 0x62c4118499032a 0x241c4ac819b128e 0xbf434181510b8e 0x18a4683419592ca) (w 0x171c3b680a90fb6 0x26428581948153 0x146443385150a1a 0x9c4b089510142)) (q (w 0x3f40cc8009108a 0x28400488450132 0x26419589648013 0x24050851910ce) (w 0x2b5421b4009801e 0x3c3418b910d7a 0x3f61b3821c8143 0x2841c08d57127d))) (q (q (w 0x253c17e89531962 0x245428c885f0a16 0x2644a98027002e 0x2644a980d50012) (w 0x264c64340d58012 0x17d41c08913042a 0x246c4c88cb10142 0x29c07689dd032b)) (q (w 0x142c07689dd123e 0x3540048099004e 0x3c0c7891e8333 0x1af40508410831f) (w 0x6540cdc4bd0d06 0x25220c7c50b031e 0x20cc63d8a2d07e2 0x63c2858963123e))))) (q (q (q (q (w 0x142c0cc818f014e 0x3540048099004e 0x258c4ae8190831f 0x6541e98948832b) (w 0x132c08280f511d2 0x6420cac101010a 0x29d43de87d71612 0x214265810501ea)) (q (w 0x3d62e382fd0202 0x4166c38abf1ac5 0x41207ec15101f9 0x65428580f50142) (w 0x210c5608d6281eb 0x3d608080f5020b 0x3d40c8c0a707b1 0x3ca07ac4c90a16))) (q (q (w 0x3fa079c2fd01e2 0x209407988830fca 0x24c10a85c71bf6 0x10f2079c90b09ca) (w 0x47c3ef83b30f6e 0xe0c24c8d451a0e 0x7bc51688250712 0x211c1b380fd007a)) (q (w 0x1454286890b01e6 0x139407a80930b8e 0xf46598a2c807b 0x5ca01ec0f50a16) (w 0x123c0a483b30762 0x18a41d88d8881e7 0x1cac1e78bfd0c56 0xbf407880f30152)))) (q (q (q (w 0x257448580a98b8e 0x13cc1e184ee81e3 0x220c3f28c4d02ba 0x25241e9884701e2) (w 0xf407a85150a1a 0x316062887881e3 0x23da07fc0a11075 0x2a406241498142)) (q (w 0x52407f80a11282 0x3d401e80f116de 0xf6285850d0a2a 0x251410a8d6b0665) (w 0x32c405085f50702 0x142c01e89631322 0x63c264819101ea 0x2404c80270a16))) (q (q (w 0x31c48f402781aa 0x174c2d380d0807b 0x277433b83e101da 0x18e4560803d18f6) (w 0x9a01ec00f033e 0xf2004c0091976 0x6fc49940278d1a 0x9c26f8676807b)) (q (w 0x2e42013c03d0d92 0x66c48880998aca 0x242858027001e 0x2a610b8930804f) (w 0xfec49940c58aca 0xf8407680c502ea 0xe347408c7b13ba 0xc5801e))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1736825),(1,207993875794555023565875363844),(2,8412152194057900466201),(3,1085491219684073617),(4,968339897092644917),(6,954848893111279669),(7,163),(8,14631420108),(10,752188558677237801),(11,139104328802517),(12,140752589594784),(13,9445818456959310553295),(14,8560081975006121230376),(17,84634253186975752309612569),(18,1589821251701121029),(19,626472923443480512578626158645),(21,9887797135016103903245),(22,1711436583582441549),(23,1761401),(25,139104932773974),(26,8707908163811694125096),(28,8855450582404933255288),(29,1139542662221365463),(30,139098757840992),(31,139103322169557),(33,72846082635005056064364584),(34,1117025213370474616),(36,125732454681519734900826153),(37,1085493419378925721),(38,136354811519096),(41,127557309071495),(43,15369674905),(44,136903425425432),(45,109414159106183),(46,1153034767996272799),(47,117112150016204),(49,76473708761174326143262840),(51,117658012811350),(54,9335137994715740520500),(55,968391028745904168),(57,84122438541352),(58,118209849270420),(59,9195020328),(60,4612194984565418565661),(61,72846340749784110129520680),(63,8744801627218558124072),(64,8265109705263695200352),(65,9195003944),(66,548888),(68,9731907624),(69,10268778536),(70,9335137990867450241186),(71,72845344589571485041041544),(72,136353804124263),(73,876630),(75,1085469776657268776),(76,9335174021314072207522),(77,9150584977888606601336),(80,76473745650163822072881309),(83,9335174018564957110325),(84,1121528813399605344),(85,9187559537977351930004),(86,3726481016211514794006),(89,8855437072708113203350),(90,4422080338314117699579800034803847),(91,123710025187532),(93,8855437072706099732521),(98,5050916744907054626947113213665321),(99,1139547611097432279),(100,139104932347956),(101,118210251923508),(102,16644751480),(107,1117018615964434484),(108,10551960982613777358867),(109,2271892346101135253292024943034417),(110,7708187260729672706917253289517072),(111,123622995624126565484666905),(112,64987105338097116107686033),(115,139104395993303),(116,7140200499893631937158079205154847),(117,968361341596360756),(119,846777896961876020),(121,153825244086824922074707079235743194013721),(123,132506252337342),(125,16107864185),(126,1121514515453943961),(130,1121528256933003288),(131,8449410521610939695156),(132,175925014814737),(134,84122639949876),(135,76170591772479838634606726),(136,86321663205428),(137,9187509995632001196229),(138,117107988783156),(140,86321931657268),(142,84122639835188),(143,4169459613798484131857),(144,117108257234996),(145,86321663090740),(146,1031425481549848616),(147,117108525670452),(148,117107988668468),(149,5756068780064155664437),(151,139104932700348),(152,954848892909838389),(153,118211795804317),(155,8412683684794829283475),(157,67707778957721768603131957),(160,74962293137660666652631160),(161,55616491376532992619085864),(162,101165338615860),(163,9150670546278170984568),(165,118211191496857),(167,122060220342407),(170,122060220391571),(172,563012079385387028),(173,1080984871278125218),(175,118206560108584),(176,963857191877664901),(183,472950223541132554774550478888),(184,7859002109165579575348),(186,31133566403657354145243156),(187,16980582440),(188,139104395911325),(192,62870525909568882736169000),(193,3791562296360821910171568758065473161472958473),(197,5132063717202294145913484104310904),(198,118211661054084),(201,707149264204234897),(203,986406530189639837),(209,990909026882756660),(211,8449315932274064138292),(213,1008924528325951540),(216,563012083076472849),(218,67102393467518591308046478),(227,981902929958592674),(232,1062182780246930390111800762393),(238,176480005562397),(240,14430126215),(249,8855405516722181120041),(252,936862535100989575),(255,125359158239381),(256,136901949448244),(259,123709488275606),(260,75263933868855918030454837),(261,118209446723743),(271,616566683526024984234288152696),(272,10773132750418941878276),(274,10773348927599370608644),(275,95118829191208),(276,95118829854760),(278,90718635196456),(279,125905154768936),(280,125905155432488),(281,842263300809064500),(282,125905692565556),(284,125905155432500),(285,75264081870705449968771113),(286,138555177050236),(287,1026915284114505769),(288,1026911433608568873),(292,9445872508401713111253),(293,11745419304),(294,11208286248),(295,968371788164882567),(296,95668719894569),(299,3732404118460760474107254697328692),(301,16711950388),(306,76171476761276279192625172),(307,626472622134669109612904644649),(309,74958714041416167476133929),(310,508939746798805012),(311,4169234405775810732057),(312,137452846440607),(313,6789194543930004275240),(314,574461306762596789910957735976),(315,131953274781737),(318,8560118009300698333224),(319,37480722248663321169739820),(320,4612194980714175078429),(321,1261054628464893974),(324,140754468716703),(325,3910993502291873857566),(327,175929444237329),(331,1126031863137812667),(332,32039855012066195602448388),(333,10920940921525658525704),(334,102266259734690),(337,9224371954182303981609),(342,309519165997400627436425879556),(343,58491711169031809867253138237641973785),(345,126034501461787381667758092),(349,139099831173160),(351,122060220711059),(358,75566719018841604806066271),(361,140752589611168),(363,124825649438156246720233486),(368,132506252443855),(372,16108085391),(376,614090803447395663694657552425),(379,72846340749789057327202344),(385,96723363809130960600244248),(386,9150553420801753677864),(387,1085469776657268881),(388,97318390079528),(389,132503030833192),(392,797232803100098601),(393,1080961229026328617),(394,1585335795895246925),(395,1117024664621449257),(397,1466420),(398,1842040974185308206),(399,1711436584387829820),(400,828756900309024808),(401,968375084820512809),(402,9335047914476721348704),(404,2287666510257906286612),(407,596757224565938579297472151592),(410,13134590744420476952653),(411,103916265185332),(412,101715899752500),(414,846777896961998900),(415,828760198978109492),(416,846774597487591476),(417,846777896022474804),(418,702645114753835061),(419,8302003196160363438230),(428,75566054976603841858027561),(430,12415565864),(431,12416393268),(432,16711622708),(433,12416393256),(434,16711622696),(436,138546787024920),(438,136901614051368),(439,1585335794821455903),(441,77380144830940816776470673),(442,12987016787981905813535),(443,15101255893),(444,9445867996554876018844),(446,1261030437329993745),(447,8892312537111576248453),(455,175924880678941),(460,563012082338471996),(461,1139514621251829812),(463,68010268676070003554041897),(465,139100905775156),(467,1044958823038181538),(469,125906698272808),(470,614083246037475381855099224116),(474,9335169515514951745656),(475,9445818447060484243615),(477,6420241645857945133108),(478,8302003211554734129193),(484,3568538506166218326058950428907607129158000660),(489,16711983257),(490,9445813953359682707601),(491,8560316187477793742984),(493,132506252402845),(495,2213848002167801323525),(499,3394583748519789797396),(502,123709487783988),(512,118209245290548),(513,69219268282609242130817045),(514,8117504253867792105581),(519,15033376864),(521,968368488757534772),(530,14362288214),(532,89464348029139843910148101),(533,16712081448),(534,15053020595190753755202),(536,70125999572398986744700968),(537,17181663391),(540,1044952775589429381),(541,9298244508218461790415),(543,4612194984564613259293),(544,9298280535365206507668),(546,33852911673054519103692804),(547,4103507276490550193378779082299520044358828076),(550,132506520756360),(553,1116968032187777040),(554,950360687451996212),(555,9150616468997178064948),(556,1139542662221324441),(557,1085491220020125904),(558,633898146676320002531390759076),(559,136898996650116),(560,34714767393885434938667962935482419152891448508460),(561,16175145000),(563,15101280465),(565,671110017394835484),(570,136905305628891),(573,896305396557455412),(576,1085491219684229282),(577,13577312601638340780073),(579,563009333559517271),(584,435579043897361968613270922093486078681105),(587,1585335794821341201),(590,508960090515537937),(596,14430150863),(600,139102583947366),(605,1130504672009945140),(611,4612100396326914007069),(617,101167016542358),(618,9335169512216416460920),(619,101166613708852),(627,1585335794821365789),(628,136904835899432),(629,64987621946021917253320836),(636,1121514519010517044),(638,16712015912),(639,14610298719827592052777),(640,132506789388328),(641,15638241320),(642,63140865378314569076675581791762399248),(648,67798660490777699302040510613112242205),(654,1585329197751574557),(658,1819512527466668073),(665,8032705750616561405189478536462367),(668,9445818459157528158248),(671,136904566841384),(675,9298167940976609992911),(676,117110606078004),(677,9798992004),(685,9335169515514481582200),(686,9445818456959310586071),(692,15034138720),(695,9150589481488032718968),(701,2892057),(707,968371787158249616),(709,544758000333796956032067608629),(711,140753596244127),(712,279806488733480985624857493553),(715,122060220555414),(716,1868003),(720,123709353992340),(725,9335174029560744943764),(726,5030621959530304079452301425893496),(728,47192624274229454968167250124931039263),(731,1031425479670136872),(733,999917326454546473),(741,1031441426414805140),(747,9298118365642418978857),(749,16711360552),(750,123155570753576),(752,72845344589564887233036424),(753,2039848),(756,9445818463005617553448),(758,56494056015493839417948360825565659140),(761,1013431976714281105),(766,123709487751315),(767,8322211925),(771,13429788193594314162220),(774,132506520928461),(778,968361891083649064),(780,626473226191728006767756697757),(784,950362886475251764),(785,1135039063399170220),(786,9335137992516583047316),(791,14429708423),(795,131957436039342),(797,125908511531156),(805,139103389237426),(806,309519165997544756919495245870),(809,7637672709877039988872),(832,1153060607929049303),(834,1072093857122443868022692323348),(835,76473819184907197804101684),(837,1153060608935706830),(841,208915598770235),(842,1139534415548571810),(843,1878069770600488980),(846,77682818922115706626711604),(848,4612068857383009550348),(853,14899929223),(874,154487558414356),(875,1787965337157812228),(876,68725651185684),(877,1751958533056086060),(881,229252201357332),(883,563000536660877337),(885,436899197473169428),(890,3318029),(891,3350797),(895,175925082054687),(897,9150292209824074612856),(898,118209849319476),(902,3449113),(904,3514649),(905,3547417),(908,3416349),(909,3514653),(910,3547421),(911,3383583),(914,3252517),(920,68725651234847),(921,119996218156275477900419097),(923,3547433),(924,3481897),(929,1783483730447679532),(931,1819512527466643500),(933,9445818451458530754719),(939,3547445),(941,68725986803741),(942,1878069767647240212),(945,436900847075950640),(952,3547457),(953,1261054627659587589),(956,139104395894989),(960,31433842382078812268707848),(961,175930249535519),(964,3318097),(965,111225787599528250737033264),(970,1080985420899664029),(974,1080982120418246809),(975,414377898989232148),(977,1585335794821480533),(978,104465953898548),(987,3514721),(990,3416421),(991,3449189),(992,3481957),(993,68915560921577844452261940),(998,309515236361419176376063467545),(1002,1121528263711391901),(1005,3481969),(1012,123709488251030),(1013,64382089098034530724585524),(1019,563003286044246076),(1029,68727060791341),(1030,9335065928322052685958),(1039,479164098140114835557433659434000065962004),(1047,1117015317564457080),(1049,138548934582325),(1055,508962286787174429),(1056,15089828501747556081668),(1064,117108995465268),(1072,9298239962829271343145),(1077,140753596276951),(1080,1080981019094589574),(1086,14430150815),(1090,16979255381),(1092,137454256013490),(1096,1878056573977665577),(1097,1153045213960446097),(1101,2031703),(1108,14227791956),(1112,1013427027905290292),(1114,120410953269398),(1118,1117012568181407864),(1129,8855405546411746631792),(1132,131955824976004),(1134,1753209),(1136,14362288230),(1137,10921224654903010828329),(1138,279804675418570056375554252825),(1146,46732801343517),(1148,1116976830361927800),(1152,123710025072775),(1154,140754468700333),(1156,1116972980930379896),(1171,111225787599531549271654441),(1178,1139542662221324494),(1194,1441220607818932253),(1195,16980385951),(1197,139103322169534),(1199,89464680084040120937947153),(1204,138003004563508),(1205,1139534415548227636),(1206,1585329197751640141),(1207,34156139364759487774007332),(1210,3416445),(1211,103366442385460),(1212,479136350120297424656264737148861141057567),(1215,1135044010865295384),(1216,140754468831452),(1217,118211594150041),(1218,851275997957562420),(1219,123709488226454),(1220,76171182027723709994508341),(1221,117112082309172),(1223,562996686222499865),(1224,139104932954332),(1226,1013430326977044532),(1227,4612194984565083177001),(1228,262472003637517751443241058334),(1230,140754200363060),(1231,16980582632),(1235,101167016435862),(1236,3416405),(1238,1049422284114919448),(1240,34155733495824480477560849),(1242,1445711009750097961),(1245,3449173),(1249,139104932864153),(1250,123709487759495),(1251,16711983329),(1254,138555176222816),(1257,8855126288044705611828),(1258,262470492037476332793191841836),(1260,959370087072161844),(1261,968383332164452484),(1262,120960709206164),(1263,10671562804),(1269,462804790350093481308189430282135533568004),(1271,3416373),(1273,9445872508949925167261),(1274,1441214007326769169),(1275,2793781),(1276,3726656680787848798228),(1277,436895898468261917),(1281,12819202210),(1284,3514709),(1285,9297843613625530097688),(1286,139103389237300),(1289,828760199582089268),(1291,990909026547056753),(1292,139103322153148),(1293,85838345315539249942134796),(1299,169882935853116),(1300,4612100382582011887636),(1302,4169419057209629024276),(1308,9187433413538822389784),(1311,563012082606612509),(1313,77380587588826834210037908),(1314,828750302903738501),(1315,2629929),(1318,76169374120717993496444980),(1321,6789122479187865673780),(1322,37783101291044113199169589),(1323,175930249420817),(1326,3449129),(1327,13614165527149926465544),(1328,13614165527149926465572),(1335,1139531116677685405),(1339,137454121795771),(1340,89464348029142593159110694),(1341,139104932782239),(1342,136355548889175),(1344,208915598762037),(1346,563003285439946777),(1348,860234262098911257),(1352,176480005750844),(1354,563012082606710825),(1360,67101729398243836627697809),(1361,1261030437330010129),(1362,9445818460806594298029),(1365,9445872480361213345844),(1366,4612194984565083021341),(1367,1031425481348718644),(1369,101166815035444),(1370,194069977014292),(1371,6789203547829985910836),(1373,3023201),(1374,11363649242107258052628),(1376,141303955292272),(1377,153940822007828),(1379,76170222351147474696445993),(1380,1022420481855488052),(1382,68917036422390967108542505),(1384,4169419053360532922393),(1388,279807093712985205293581991984),(1390,3726656680787848798233),(1391,176480005619772),(1397,2629913),(1398,270242367599198228),(1399,279249566853939220),(1401,140754468847806),(1402,122060220833942),(1403,9335083923479846879284),(1404,1139527817807241268),(1406,137454927200415),(1410,137454121820307),(1411,563012082002788393),(1413,235299515310100),(1418,1013431426018943109),(1419,175925887311889),(1423,4612194980716322660377),(1427,175930249445405),(1429,37782916828106975731023932),(1431,113260906135695),(1432,828750302635139124),(1433,1531292598487195673),(1434,1013418780964036744),(1438,959381083127947397),(1439,68913383840948738905677849),(1440,1117010915222388856),(1442,13577366650333441073193),(1443,16711983288),(1444,1044949476517675141),(1445,109413756452999),(1448,1531277205459083284),(1451,11363757328497979400217),(1454,91269733990452),(1458,1121524414547886164),(1461,8449437545957482864692),(1463,16980582553),(1464,9445818459158669033647),(1465,11807073769175866900521),(1467,1139547061340799028),(1469,138551150108828),(1470,125904350126132),(1474,103915594154037),(1475,137451705065567),(1479,8264825944947502260245),(1485,1878069769794920477),(1488,37783101282031964128772144),(1491,138548934918205),(1492,5608481308422950846488),(1495,2150190453584585897409895756611588),(1496,8855121764102300934165),(1498,8560018917463640047748),(1510,12986944727637142265879),(1511,53174799168554637821224831493932834841),(1518,279807093676109712850357092372),(1522,123314603042287727034376258),(1524,1139540462862303411),(1525,851249056633888809),(1529,16711950489),(1530,14899929235),(1532,16644735060),(1534,175929444237353),(1535,175934544945193),(1536,1657386792460812336),(1538,139104932864184),(1541,990909030104014900),(1542,122609909424262),(1543,1044961022799028276),(1548,1585320401255964703),(1550,1261054626988498963),(1551,990909028358987828),(1558,15938549891767659626549),(1559,1153054011127603376),(1565,13135216812939207835715),(1566,1585335794821406800),(1567,122060220809369),(1569,5756068781163868618805),(1570,122060220833945),(1571,277330608654923736974124138512),(1574,138551283908638),(1576,111225344855152483302244369),(1577,139104395911375),(1578,15089778950056423038980),(1579,950348592085876873),(1581,4169450606599229636625),(1584,9887819639268466335748),(1585,828750302635262087),(1588,208915598639163),(1589,8892375604550803234868),(1591,1585320400987488287),(1592,8560320682279919001733),(1593,136905372770488),(1595,101165137297460),(1597,120960709206212),(1598,9445732866023583219874),(1600,9445818463007429894320),(1606,120960574963845),(1607,16980582584),(1612,120960574529669),(1613,1139534415078768836),(1617,169330495365149),(1618,1080950232232017972),(1623,9335178530960543547549),(1624,139104932823228),(1625,139104932823101),(1627,118211594543254),(1629,2040049),(1631,139104060448981),(1632,237502900961340),(1633,175926021529617),(1634,16712007905),(1638,1080994217999245484),(1642,101166211055668),(1643,16712081592),(1645,16107044951),(1648,1139528917520195737),(1650,132506252460252),(1652,1013431975707672733),(1659,9445858998153123594415),(1662,1139542662221324473),(1666,120960574496901),(1668,1711436585126035509),(1669,712771),(1670,9335174029560610668732),(1674,990909029970133125),(1677,1585320401323089951),(1679,125908847091925),(1682,67707742059714627722715161),(1683,14698602646),(1689,5679337158002905140103077129609241),(1691,139104396026076),(1698,279808000370424893023302664236),(1699,89464680084040121072164881),(1700,119688268305299409180672066),(1708,6490680590218210865775342847918111),(1710,1711436585126027349),(1712,34155733486817281222803473),(1713,17181909145),(1715,1783483730783207455),(1716,138003005079700),(1729,9445872513899338105005),(1734,1139536064413335652),(1736,105014904504479),(1737,1153058957923246214),(1740,139102516387973),(1742,9150287705672744869909),(1744,105016045478050),(1746,16912449623),(1747,9150598491985956544632),(1750,13577312604388730724400),(1752,132506520756388),(1753,1117016417612955768),(1755,119860459266183),(1758,4612122918174616682527),(1760,7342632901535245418628),(1761,1585329197751697425),(1768,508960090515554321),(1769,13577312605488510992431),(1772,140754468593854),(1775,17181909221),(1778,1116976830026424440),(1782,13134568225872583925796),(1783,1013393487095955480),(1784,1974359),(1786,10469695516),(1789,3837107434709196111889),(1793,77380587633869427754893521),(1797,1139536613564719249),(1799,1139547611030077614),(1806,1044958822367002760),(1811,136349643104280),(1818,1153045214564884685),(1832,139104396026044),(1834,9187564039927376830671),(1835,1157562000612958249),(1838,123709756727446),(1842,8302034749398522790045),(1847,114861382656086964934770764),(1856,999920077985456290),(1863,7895909108658213396501),(1864,136353804386328),(1866,1751958533391613983),(1872,9298276022415904407605),(1874,1441220602986995729),(1876,1085495067840979080),(1877,9150598491986426708088),(1878,1153054010657570978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752569 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x116a068c6cf0ab9 0x39540688011095e 0x10ac062891101a3 0x356007815a818b) (w 0x11d42b284670b19 0x35448880f18d8a 0x142c01389cd018a 0x8545ee40278012)) (q (w 0x2842fa83811262 0x24e401e89911962 0x5dc5c7850b018e 0xf600480270102) (w 0x142c01e800f0131 0xdf45758b16807b 0x1c4456184208133 0x20643aa85df0972))) (q (q (w 0x5d46fd833307c2 0xe3405482150b86 0x20e45c78933139a 0x4e00983228143) (w 0x28649c80a10855 0x562054c5770175 0x2d1a05dc9cd171e 0x2c7c49880c586ca)) (q (w 0x273441c80a10176 0x2040048027007a 0x34407840278012 0x9e2858027007b) (w 0x32dc68f83eb026d 0x27746468c430256 0x2442040c4bd18f6 0x2732040c081007a)))) (q (q (q (w 0x142c42d8523014e 0x142c04080a1807a 0x24c2040c0270012 0x4ec49981750226) (w 0x277407685dd07c2 0x3c4888e8118f6 0x9c04080a1007a 0x2472013c0090a16)) (q (w 0x24013893b06ee 0xe7404b85e88103 0x6c45e89f30c22 0x6e00786cd0d02) (w 0x2584080803b04c9 0x24ec1ed803a8143 0x29e013850b0012 0x17d428183f50069))) (q (q (w 0x152c58f81b1128e 0x17cc3558bf51046 0x258405080a712ca 0x2114040856507b6) (w 0x9c004893b0a16 0x7c40a88346806b 0x24ec01a8081801e 0x247201ac009004e)) (q (w 0x162c26e40a19946 0x256c544891c814f 0x81a01fc38b007e 0x148c48e84bd014e) (w 0x142c422803f12ca 0xd443380091276 0x3c34a40a7804e 0x148c622891c8177))))) (q (q (q (q (w 0x29c2b280bb12ca 0x9c49d803510ce 0x2452004c50b0012 0xaba013c9530a2e) (w 0x282c41a40358f6e 0x15042978010814f 0x65c2a080108177 0x31e00781410952)) (q (w 0x30b2068c01712c9 0x251c00b89650d0a 0x25844ac8009009a 0x247206ac84501f2) (w 0xe2c07c80d507ce 0x8a06ac8450012 0x1c4c3db857f0a9e 0x17dc68488010ffe))) (q (q (w 0x1344b286d1128e 0x24ec4b0800909aa 0x944d485ec8047 0x60455040258f62) (w 0x370c2c28823091a 0x5b40238061004a 0x5742bb86d50506 0x241c00484e50392)) (q (w 0x3ca012c00f0202 0x11e4b685851832 0x26a4141818302d9 0x1ec43b887130eae) (w 0x9444080470f76 0x219c011891d0202 0x2564004896101aa 0x8e49d8845120e)))) (q (q (q (w 0x9662983b500c5 0x25942bf854f0119 0x1c2c389875d0f76 0x20ba031c00f0012) (w 0x4d40308af51d52 0x3e4031816902da 0x18c3cf891c80c7 0x18e07c838b0012)) (q (w 0x31c433408d88c6 0x2a140a340d5811a 0x219c06a891d01e3 0x24ec4228023011a) (w 0x251c14080d08047 0x2a544b2408d809a 0x25840268017128e 0x2b4447240d18046))) (q (q (w 0xb9c18940d58716 0x194c0f180d3013e 0x71c05c84a30916 0x3c0f488bd0ade) (w 0x382c4fc8946813f 0x2e4537809e8173 0xa0c0b6813500c2 0x4046b088230daa)) (q (w 0x244b080d510ce 0x247454289650046 0x18649d884501a2 0x1dc438987570791) (w 0x220404fc0470f76 0x34448e810100c2 0x241c4ac800912c2 0x186011893b108a)))))) (q (q (q (q (q (w 0x289c5ab40b9804a 0x2e44b2839501a3 0x219c0268947042a 0x13601188450012) (w 0x13602680c700c1 0x251c26789f71579 0x8c00480630baa 0x2474080893b00c2)) (q (w 0x219a011c845009a 0x13448e802301e2 0x8e49d884500c2 0x1364c38e5d0021) (w 0x4942dc8c710c45 0x3c14e40618a06 0x2e6007898480c7 0xe6a063c00f1405))) (q (q (w 0x3c55540d3801e 0x3ce0078bb481e3 0x203207ac00f0c49 0x3c3f540ff801e) (w 0x4960078c7c8227 0xeea09bc00f0d0d 0x3c30c413b801e 0x51e00783a68283)) (q (w 0x3642064c00f0191 0x3c62b4149801e 0x5ce0078da082b7 0x37020c0c00f1d59) (w 0x3c1834183801e 0x38600780e0831f 0x12020c8c00f08f5 0x3c3a54195801e)))) (q (q (q (w 0x66600789da832f 0x68a0cdc00f076d 0x3c209419f801e 0x10e00780428343) (w 0xcba0d1c00f09d5 0x3c0b741a5801e 0x25e007809682df 0xc820d4c00f04e9)) (q (w 0x3c13341ad801e 0x1b6007806c836f 0x8a007c00f00dd 0xfe4338845007e) (w 0x8a4044835104e5 0x7dc4c3854b0612 0x1aac5fa80c719fa 0x256c169893512ae))) (q (q (w 0x39c01185650d82 0x263c4b2406f8046 0xddc48e886700de 0xea037c8450046) (w 0x1bc011803b8a7a 0x10641f08a548113 0x369c28183ff128e 0x15942f9843112a2)) (q (w 0xa3c4118453096e 0x25941c686e30ed2 0x40400489610112 0x21140118377123a) (w 0x14f400d408980de 0x6e044806f0046 0x2400d86d912c9 0x8c1bb891d0202))))) (q (q (q (q (w 0x263c422401b908a 0x219c0118377123a 0x33a01fc03f12ca 0x404132406f861a) (w 0x21140118377123a 0x8c01d89610036 0x8c01f83db007e 0x15dc1e080b28037)) (q (w 0xee2b9809a8047 0x2f405184ad019d 0x7ec184803b117a 0x6b4693828d0046) (w 0x1e74007817d0262 0x6c0a8808b06c6 0x260c32f82a2801f 0x2582011c5770782))) (q (q (w 0x1da44f780a1011a 0x258400782fd07a2 0x3a82007c8670716 0x3c1bb801b08b2) (w 0xc2c05185e0801f 0xd8c30a81ad03f6 0x2d24484403f82a2 0x18bc0a581550956)) (q (w 0x22604584630aee 0x349c597803f1179 0x2240a881a50076 0x6c00784630116) (w 0x153c3fb8964807f 0x6c0048c45004a 0x96433838b001e 0x30bc04382bd0621)))) (q (q (q (w 0x1afc2268db11ca2 0x1b6c1768a788113 0x61c0c287c9175e 0x6bc0d982b10c0e) (w 0x1ce43e0871b1bda 0x5d43a9875507ca 0x251c10a85c3157a 0x1afc3088cf70112)) (q (w 0x2564483868d0d06 0x40c221838b0c72 0x6cc37a802a8113 0x1c6c58b838f0e8e) (w 0x2c2c3b483b10766 0x25942638b9b0eb6 0x9448e81030112 0x220402288bd0886))) (q (q (w 0x544011803b1a4e 0x244a8838b007e 0x6c007886712b2 0x199c1de40259276) (w 0xca40a88c3f075e 0x251c1c682fb042a 0x10c02589651046 0x6c0738565000e)) (q (w 0xddc48e8103001e 0x1ca003c867004a 0x3e0bf817b0216 0x251c62285cb105d) (w 0x338408d8965152a 0x96003801b123a 0xae00d8305000d 0x120c2c085530c99))))))) (q (q (q (q (q (q (w 0xbfc24c8c5106ea 0xe940e2403f8b8e 0x664063819d014a 0x13cc5fa82a3052e) (w 0x1a0c0a88d270046 0x9fc471835a8087 0xec41c0838917d2 0x330c5fe81090d5e)) (q (w 0x17d43b887371302 0x153c2c08ad90f76 0x10a022c49905fa 0x349c45e814f0e06) (w 0x10e0a8803b0ab6 0x62c0c980e105e1 0x10c0228823010e 0x1c00489650ab6))) (q (q (w 0x258401284c90b8e 0x110c01580231102 0x54401d8d27117a 0x9600d89511276) (w 0x1edc4118c69007d 0x1dbc0c989750fb6 0xf4407687690eda 0x2204012838d04da)) (q (w 0xac17e81510046 0x1c483800912c2 0x8e00d893b12a2 0xf4441182eb011d) (w 0x251c4488769162e 0x9aa012c38d089a 0x1c0048025010e 0x22f2012c38d0036)))) (q (q (q (w 0x54401fc03b1a4e 0xac0bc8965004a 0x204003801b0046 0x2c1a003c01b000e) (w 0x40455a401b871a 0xbbc1228a5e8047 0x7bc07e40258906 0x1a015c82510d2)) (q (w 0x1e5450b40438bc6 0x21c42a38052808b 0xfc431d85d90f2a 0x2ec44fc404b9a3e) (w 0x2061c68a2880e7 0x191431f84951a89 0x83410785b90bea 0x70400640878b8e))) (q (q (w 0x2ac01e86c505a6 0x61c0c48086807b 0x27bc3ed81af0666 0xbf43b4876d0e32) (w 0x242c434888316e6 0x21e419895312c6 0x1604377806918c1 0x72c0e68e9502ca)) (q (w 0x286c0d7838f1d4a 0x1c6c3db87690eb6 0x1b8c432887f0e22 0x20cc043826d1616) (w 0xfc4025887d01da 0x1af42ec857d0c76 0x220a025cddf1cae 0x21a441281f3013e))))) (q (q (q (q (w 0x247c08080d51ac2 0x6c043c9891216 0x1af472b804b1312 0x1e5442e401b9bbe) (w 0x9b407680f913ba 0x244a025c38d152a 0x21a2044ca95167e 0x258c4a48ad1008a)) (q (w 0xe3410a80d0808b 0x219409988d2811b 0x1140258945011a 0x12a425e801703c2) (w 0x21e40118046808b 0x13ca011c8f71226 0xffc2b98dd90696 0x2ff44da8022808f))) (q (q (w 0x25140398b648047 0x1a2c68683810046 0x267c6478a7b008e 0x11427280930d7a) (w 0x22404340238036 0x24c02280231312 0x24e200dc4e50036 0x2732011c377159a)) (q (w 0x271c20186bd0db2 0x2442022c01b1bbe 0x323c67e893115ba 0x12e022801b002e) (w 0x8c54a803d1261 0x11400d804b139a 0x24e41bb803c8047 0x6e00d80450046)))) (q (q (q (w 0x25fc1c68adf0605 0x6c6ef85d90d7a 0x153c1c087628047 0x11c008868b025e) (w 0x211c35e8c8f10d6 0xbf4011883b152a 0x32011c01b1086 0x271c2b280ab043e)) (q (w 0x6c011883906ee 0x3600380090086 0x254a00dc00707a6 0x253c49f8a9516de) (w 0x199c16484d28047 0x9dc4b781e10bea 0x7bc24c824108be 0x20cc0158117037a))) (q (q (w 0x85451683810716 0x323c07681591292 0xd9c03a879d0026 0x8e2ed802302a2) (w 0x2732015cbf31261 0x8c0158a9516de 0x2044b140238bb6 0xd9c03a8c8f01da)) (q (w 0x8c4a285db042a 0x1c004800d0036 0x245454289528013 0x2465d8006801b) (w 0xd3400a81e2800f 0x254400380908013 0x6e09e80ac802b 0x7434483490d6d)))))) (q (q (q (q (q (w 0x10ec160807f117a 0xc2c29c8c81154a 0x1b1c0c084b508c6 0x2c5c5758aa2803b) (w 0x166453b80628047 0x17c3198d37120a 0x1a0c6ec8af3076a 0x2cf2015c7790d7e)) (q (w 0xf625c8d05021e 0xfd41188e1d00c1 0x19bc03340438a06 0x11e6fa8858808b) (w 0x9b42f1404b800e 0xcc4978395002a 0x1c49580671d1e 0x84c1ef4061802a))) (q (q (w 0x211c02b894880e7 0x210436b85108103 0x21e28e813f0272 0x15e41e8057127d) (w 0x383c6ec8b851a19 0x21a044c3c10512 0x5b412c8c011a16 0x1c343ed87b70666)) (q (w 0x1dac3b6876f13de 0xbf45fe8aed0ed2 0x1ce1c5807301f2 0x251400d808910fd) (w 0x178c4b18ac11bbe 0x6e00a85e300e6 0x1af44cf8d631359 0x412040c0590102)))) (q (q (q (w 0x178c00d8081107e 0x6e03085ff002a 0x2f9401482ab18a9 0x1a845148499092a) (w 0xe5408189fb0dd6 0x1cc2f140298a3e 0xa940108555088a 0x15fc2738a1b017e)) (q (w 0x1ec438d8b2702da 0x1d7458587690e16 0x8628f839501f2 0xa450487ff1501) (w 0x15a014c10316a2 0x178c039ca950cde 0x336c042802900b2 0x6c03080150042))) (q (q (w 0x1c2b48007008e 0x8603388368037 0xa64a7866f1255 0x4ac07180e50c95) (w 0x119c2c68c0d1a2a 0x14d42d58249068a 0x377c2cc89c3000e 0x11e00d80150d96)) (q (w 0x11c02c8ad11b19 0xcc4428ddf0bc6 0x15f44e686cb000e 0x4aa023c01b002a) (w 0x326c60684c11a2a 0x270c1f0858d068a 0x2514124817508ce 0x19dc07685d909fa))))) (q (q (q (q (w 0x253c48d85350b56 0x2214365838b008e 0x15f400389cd0066 0x6a023c01b002a) (w 0x6e00a84fd198a 0x18600388f5121d 0x1c0338e8f04d9 0x9bc02b4067872a)) (q (w 0x19c3378a95072a 0x20f202bc01b008e 0x24fc29183d30dce 0x15c030866f122a) (w 0x6c02382fd152a 0x12c0038029002a 0xce019892e8037 0xcc337817712a5))) (q (q (w 0x42023c007002a 0x50c007404b8946 0x32cc448400f83ce 0x366411d893f0092) (w 0x6c33785431296 0x11c00a80070066 0x1c6d28032808f 0x326411d4049802a)) (q (w 0x11e023804880af 0x17fc48f866f0961 0x11c00380150066 0x1c66d8032808f) (w 0x152a023c015008e 0x52024c08300ee 0x3b40ac40618bc6 0x248c02b85410882)))) (q (q (q (w 0x6c00a8007158e 0x37a033c0470d1a 0xe643b5842d0e1a 0x15442aa838d17fa) (w 0x15a03bc94b11f6 0x2a543b1893f0a16 0x19bc03b838d05fa 0x11c00d801500ce)) (q (w 0x1c2b4406780c2 0x1c014406780ce 0x82033c06700ef 0x1cc02340818cde) (w 0x1c033802100c2 0x1c033802119b6 0x19e27e8cc480c3 0x6c2039c01500c2))) (q (q (w 0x6f440d83eb080a 0xe444984671202 0x1b1423a821f0032 0x58c0398057152a) (w 0x14dc00a8a17008e 0x1f52042c01b00c2 0x15c41d808783e2 0x2141c6820900e6)) (q (w 0x18429b8015008e 0x15e00380290036 0x1a34337800d1265 0x1c02380571a4a) (w 0x8402b88a8801b 0x3c43d4061800e 0x1edc5a88d1b01da 0x34243fd87ff1376)))))))) (q (q (q (q (q (q (q (w 0xdb429f893f0bee 0xf4c49f400f8a2e 0x19bc41e800f152a 0x18400a801b008e) (w 0x3400385690042 0x21c6f7400d80ee 0x340338014801f 0x19e4e3891280c3)) (q (w 0x1b141ea8ddf1035 0x1b9c080850b0132 0xe3402b801b00ce 0x540238061152a) (w 0x18454a800f001a 0x34023801b002a 0x5465d80070052 0x362598010800f))) (q (q (w 0x1a007c24b06a5 0xbc41b4015805e 0xa6017892e8037 0x246a023c02f1241) (w 0x12b4025405786ee 0x1c00a88e08097 0x132003c0070cd6 0x237200ac15d19d2)) (q (w 0x3dc008404d86ee 0x15ac21983c11c6a 0xb8402f40118d8e 0x1c1d18cae80bf) (w 0xe8c3108af880c3 0x2372033c007024e 0x4c0d14073805e 0x1c03980d68027)))) (q (q (q (w 0x21656485b280ef 0x6aa02bc0571255 0x302a043c00706ee 0x1da044c0070a6e) (w 0x8042a5408d968e 0xc6c1e089a702a6 0x232047c00706c2 0x1de003807706c2)) (q (w 0x1c1b0831b0025 0xadc03f80848027 0x1fe003822f04fa 0x19a2042c6630b59) (w 0x2360038c0f031a 0x17201ac7110069 0x183463581490336 0x294c2a5405d800e))) (q (q (w 0x1c08c81ef18c6 0x26600381a68123 0x152a019c5ff0065 0x2f3a03ec07100fa) (w 0xd43b780e90af6 0x26e28b880b05fa 0x1e9204fc007067d 0x1c19e40a1800e)) (q (w 0x2ae0038340814b 0x49a056c0070685 0x1c08640b3800e 0x3460038114817f) (w 0xcda06ac0070239 0x1c09440d7800e 0x386003833881bf 0xc6a071c0070441))))) (q (q (q (q (w 0x1c11240e5800e 0x3a6003823481cf 0x25a207bc0070471 0x1c4b540f9800e) (w 0x40600389d281fb 0x28e2081c00712ed 0x1c05c4105800e 0x426003899c8173)) (q (w 0x284a085c00713bd 0x1c526410d800e 0x34e00380d2821f 0x2aca078c00701e1) (w 0x1c55b4115800e 0x3ae00380ea822f 0xa08dc0070975 0x1c0024003800e))) (q (q (w 0x44e0038112800b 0x2cc208ec0070401 0x1c0774127800e 0x4a6003870481df) (w 0x1a72095c007155d 0x1c5b5412f800e 0x4ce00387c28263 0x2df209cc0071315)) (q (w 0x1c09b413f800e 0x50e0038b5c826f 0x4ea0a4c0071751 0x1c5bb413b800e) (w 0x53e00384568297 0x2762064c0070191 0x1c5064153800e 0x566003825a82ab)))) (q (q (q (w 0x2bda0b2c00718ed 0x1c66a416d800e 0x5de003825682eb 0x6420bcc00708a9) (w 0x1c428417b800e 0x616003836882ff 0x11aa0b8c00702e1 0x1c4584189800e)) (q (w 0x63600389948317 0xd7a088c0070221 0x1c1b04191800e 0x46600381188327) (w 0x307a090c0070241 0x1c6524199800e 0x48e00381228337 0xab20cec0070465))) (q (q (w 0x1c11741a3800e 0x69e00383ac834b 0x67a0d5c0070459 0x1c26b419f800e) (w 0x68600381a08363 0x89a0dec00706b9 0x1c20041bf800e 0x71600383aa8383)) (q (w 0x15220e3c0070b6d 0x1c0a241c9800e 0x72e00382ba828b 0x175a0e7c00705ed) (w 0x1c0af41d3800e 0x75600384f882bf 0x41a036c00700d9 0x1c1f64107800e)))))) (q (q (q (q (q (w 0x1e00380ca83af 0x212065c1230a95 0x65c02e80e90c1e 0x2dc4031405d8baa) (w 0x12d43638539012e 0x10b42898e6e810b 0x27344b240978f9e 0x766023893a832f)) (q (w 0x165c32f86630119 0x159428189c50fd2 0x76e000892c811b 0x6a207dc0fb1275) (w 0x259428080d30496 0x6f40d280e512c2 0x2b0408441df838a 0x42603981df09d2))) (q (q (w 0x1dc0398c731239 0x77e03b891b037a 0x7340c380db0799 0x11bc22584fb1332) (w 0x1c7427387a3035e 0x1a8466087690f62 0x24ec43385170d2e 0x71c0768381120e)) (q (w 0x24c039810903be 0x6a412580b909ca 0x3940de81a50a02 0x36e0de8c73038a) (w 0x6f406d8b4712c1 0xa4404240db80e6 0x36c0628961032a 0x31cc066408580e6)))) (q (q (q (w 0x2160428073037a 0x1cc04280c512c1 0x4c4088854a810b 0x36e0de81c701ca) (w 0x1dc03980c51239 0x2d04018816e8213 0x34c125811506a6 0x694072807312ca)) (q (w 0xc60de81c7038a 0x153c229807f0249 0x1ec428187a31b86 0x24ec43385190d2e) (w 0xc434686d100e6 0x6f40e380ed01ca 0x57c06d80850c72 0x1fe0de8b470212))) (q (q (w 0x10a06dc07717f1 0x2342fe8b410092 0x21431c81bd038e 0xc43468073018a) (w 0x332018c07f018a 0x314018804380e6 0x1260f680088063 0x36c03fc193168d)) (q (w 0x34c0748102810b 0x25840368964811b 0x2340d0406d80e6 0x25e2046c1910382) (w 0x1c4c28c838f0f76 0x3b4091816910ce 0x4d446c80f70156 0xdc437f863901ca))))) (q (q (q (q (w 0x2ff41c082fd079e 0x24c48380350ede 0x2114036808509ca 0xc40398965011a) (w 0x39c3928d66818b 0x98412e80690552 0xebc062835b0486 0x1dbc39d83cf17fa)) (q (w 0x24c072859b006a 0x241c17e808509ca 0x1b401889510b8e 0x1cc4b2808d108a) (w 0x3160dd8140806b 0x7f40b683130169 0x10bc23e80c5025a 0x94431b800b00a2))) (q (q (w 0xb9445a82bf03ca 0x2a457e835905d2 0x5741e0820b0aee 0x1dc07d80351102) (w 0x1b431c803101ca 0x1cc4b2808d0d06 0x31c0698d828017 0x2c360895b077e)) (q (w 0x2e03989650d06 0x1ccc3c184ff079d 0x12401840359a66 0x33c253800c8093) (w 0xf3434b8768801b 0xb0c006882305f6 0x219c081839302e6 0x3a445a805500a2)))) (q (q (q (w 0x50c2a580ed0232 0x5140a781a10306 0x4fc0c888f9000e 0x24ec042803101ca) (w 0x372006c00b00e6 0x1c2c38989750f76 0x1d0c3c4873300a3 0xbd417685170a4a)) (q (w 0x1b628b873105f6 0xe4c0e8876f0795 0x23601885170b36 0xf0410585770011) (w 0x208c44081e90252 0xc407282fb00da 0x2c04284e50126 0x14ca054c073120e))) (q (q (w 0xc7404b40b58e66 0x266409d831f0596 0x3b408380b51102 0x15fc237802d099e) (w 0x25d438687b7187a 0x1da43b5876f1352 0x23443380a9079e 0x3942cd800d108a)) (q (w 0x241c27280930062 0x1cc49d851712c2 0x1ffa006c0850016 0xa2c4338c6903a2) (w 0xbd403680a9078a 0x1394049859b05da 0x2c49d8517120e 0xebc00388450062))))))) (q (q (q (q (q (q (w 0x1b60428073001a 0x30f41b784970921 0x295c01a87130f76 0x1edc5e68aa2811b) (w 0x2343b5876f0e1a 0x142046c3b10a2e 0xe4418e8bcf0f2e 0x1412028c51707a2)) (q (w 0x30f42bf836f08de 0x1da43b789750f6e 0x145c1d9808d00a2 0x1540da810680a3) (w 0xc407282510276 0x3dc0dc80aa80ab 0xb8c2a581b503ca 0x7f40758055049e))) (q (q (w 0x82c0ae80070b0e 0x219a02ac57701ca 0x15400481e90f9a 0x2204094820b0aee) (w 0x1c422806d00a2 0x24ec28b800d075e 0x24c01880e50b36 0x241c042800b09ca)) (q (w 0xdcc0fb400980e6 0xf6c2ea84b505a6 0x1740ca86c703ae 0x1cc4b080090d8e) (w 0xe4c0ee83cc8013 0x68409583af10ce 0x26c4228191000e 0x3ec368858f1102)))) (q (q (q (w 0x1a34272809300ee 0xbf431c8907010a 0xc403980090016 0x257c0d18996801b) (w 0x18c41183810596 0x67408380990156 0x171c31c80e50336 0x3dc00f803112a2)) (q (w 0x17cc249882280a3 0x352443386290c86 0xbf4483850b0a46 0x1563b687db0b8e) (w 0x2c4057802d13d5 0x2ebc31582d70906 0x1544058c690e86 0x166c3b98733183a))) (q (q (w 0x241c04284e50126 0x75c422856512a2 0x25d44d4876700e6 0x1f6c3b5870d0ed2) (w 0x2c00683cf0eda 0xb6018800905fa 0x90c0248d471045 0x220409483c10416)) (q (w 0xf3c3b58a5d005a 0x242e382fd01ca 0x21142b2803112a2 0xb6039800d03ae) (w 0x1aac5fa80510a95 0x21142b280090016 0x111c039800d03ae 0xd438787390fb6))))) (q (q (q (q (w 0x2ff44aa839110ce 0x241c04284e50126 0x242e3800b05fa 0x75c422803112a2) (w 0xb41d88073001a 0x1ccc02a880a806b 0xd43b5870d1a66 0x21400584e50126)) (q (w 0xc40048951120e 0x340eb88450aca 0xe7a004c02d00e6 0xebc004888102ba) (w 0x1cc0068565005a 0x258a004c03101ca 0x1fc004400b8192 0x1f6c23040098086))) (q (q (w 0x1fc004400d92ea 0xb65bd82508013 0xc60a980ef0a95 0xd606880df0a95) (w 0x10e06f81ab013d 0x5f405f80d50a95 0x57c0de81510116 0x7042dd81748093)) (q (w 0x44406540518322 0x176002883680ab 0x18e52281c30331 0x2222036c10d047d) (w 0x152c2628157026e 0x6f40af81cb01de 0x3fa03bc00901ca 0x159c00a407f806a)))) (q (q (q (w 0x1b404f401583d6 0x291c1c7406d8012 0xb401840858536 0x64c072811d06a6) (w 0x1b6c39180e2805b 0x152c08d8b048063 0x3941df800e8117 0xd4045400f837a)) (q (w 0x6fc0b781028117 0xd5c1a9804f018e 0x10c089808b049a 0x10e00781bd01ca) (w 0x2112027c0d300ed 0x6b2024c66b0092 0x6f40df81ab1682 0x15405c80ac80ef))) (q (q (w 0x61c2c88c468117 0x6bc2ac844b0186 0xf343d18c19187a 0x1a843b487b10e3a) (w 0x148c1c986971982 0x2343f481d8811b 0x28426283af0127 0x241c4ac8b410a96)) (q (w 0x58c6ce81291102 0x1dc04588670092 0x13c4b281bd02be 0x10c5fc800f03b6) (w 0x25e00485990cd6 0x1dc44b089f51045 0x1e8400e80bd019e 0xdc2b28987056e)))))) (q (q (q (q (q (w 0x7640818b3308ce 0x24c04684c302f2 0x220448389590106 0x58c5fc8d9d0252) (w 0x22c43383930092 0x13c4b2815f00ee 0x3c2cc804303b6 0x2841d781b1012e)) (q (w 0x76004866b037a 0xaac0188d451ba5 0x6bc0d985a5030e 0x1c743df87db0b62) (w 0x20043fd87fd07c6 0x16fc2fb86991656 0x251c483895912c2 0x58c6ce81291102))) (q (q (w 0x219c29183930092 0x6f40af80770116 0x3c0ed804f12ca 0x1664335804317f2) (w 0x7e0048097003e 0x1ec40b380c11879 0x76434b86a10e16 0x1ec0e78823032a)) (q (w 0x2fe46ce808308c6 0x219c1c9804902c6 0x6f40af80770116 0x10c0ed804f12ca) (w 0x25c335800f0b32 0x2400f801d026a 0x10c000400f8cde 0x3c4a880090b32)))) (q (q (q (w 0x138c13880ba801f 0x178c007401d9ad2 0x16240fc8eaa801f 0x246c0828cd6803f) (w 0x6c422403197f2 0xf40978d928037 0x12fc0e1837f03f6 0x4e40938d0501f2)) (q (w 0x5340a881711256 0x5fc0b2806d0082 0x4840c8810b0392 0x6e00d800f01ca) (w 0x7ea01bc0310cda 0xac08b8063007a 0x534063803712c2 0x7240b2806d021a))) (q (q (w 0x39409081910216 0x3c018801b09ca 0x6e018801b1c4e 0x7240e9806300d9) (w 0x177c42181010057 0x6c0c980c90cfa 0x6e007803101ca 0x62c23380b71cc9)) (q (w 0x74a01bc1f1031a 0xdc017819f064a 0xbe007801b0afa 0x2fcc4b080f503a5) (w 0x6c0908037005e 0x32ec748402f801e 0x6c017884306ee 0x19b4002401b8062))))) (q (q (q (q (w 0x24ec65d8938805f 0x3c017801a8063 0x2592017c40f0012 0x258201eccbb0296) (w 0x12005c03d0016 0x24007801b1be2 0xfcc00e8160807b 0x2cc089806d02ca)) (q (w 0x21fa00ec00f01ca 0x147c1c983c11b7a 0x64c00e8865005a 0x14272803d12c2) (w 0x2c346801b02c6 0xc4004800f005e 0x168402f400b805e 0xbe05985370112))) (q (q (w 0x2aa018c04d0015 0x18c432b82c1058a 0x33940c08eab061a 0x56407285a11b66) (w 0x339201ec4b50d8e 0x241f581ff1b66 0x1ac40c7845c8083 0x31c06b80e11b66)) (q (w 0x16c5a58ce50772 0x1c40208b35003e 0x7dc018803d006a 0x1b1c00c802f0022) (w 0x564072801b02c6 0x29f402b40118016 0x2e00581590022 0x2c5fc8cbb1235)))) (q (q (q (w 0x3c0ea80128017 0x2fe45f988348023 0x17342e3893e8027 0x3ca00cc009001e) (w 0x4840c881330872 0x211418b8b0502b6 0x324341801702aa 0x3c004859901ca)) (q (w 0x4840c8802a8037 0x2e8200fc00f01ca 0x209c1d7851f0726 0x64c008801d005a) (w 0x7c41d8839108a 0xbf431c801b030a 0x2c0398009001e 0x4402c8bf88023))) (q (q (w 0x380c66680528023 0x32fc03f868301fa 0x6e00486c10a6a 0x48406b8c051c4d) (w 0x6143608a191486 0xddc040401f8012 0x219a015c01100e6 0x2fcc01b8947147e)) (q (w 0xac41e8009001e 0x1cc1bb8021003e 0x4c008800b0c72 0x1402340118022) (w 0x44336800f0012 0x248400b893c8027 0x5e0078009000a 0x43c09e80ed15dd))))))))) (q (q (q (q (q (q (w 0x7401683af189a 0xbf44b280e50326 0x5c272801302c6 0x3c008800b0c72) (w 0xfac6db854a803f 0x12c20f842107e6 0x55458284bf00fa 0x3243418599062e)) (q (w 0x8fa010c009001e 0x19c6cc80610582 0x208a015c009001e 0x155c09e89b10042) (w 0x3c064893b0c72 0x47c5c38dd0805f 0x4d416640318032 0xa2c1b88023093a))) (q (q (w 0x126404280250062 0x8441181fd00d6 0x24ec0b180190c72 0xac433894712b2) (w 0x32444083c10d06 0xbc4a88009001e 0x2ffc05540218192 0x1e04388820d0ede)) (q (w 0x3c17e801902d6 0x4c010801e8047 0x440058639002e 0xc38f80d8802f) (w 0xbf41e78aef0ece 0x1409e85570016 0xaca001c00f0012 0xc743b48211012a)))) (q (q (q (w 0x2f946ac89d50dee 0x1e417e848f092a 0x31ba00fc00f0bee 0xec400f878b1576) (w 0x19403480030766 0x155c09e89b10046 0x1e407282fd0032 0x2c2fb8005090e)) (q (w 0x168a001c009001e 0x10a46d683150532 0x1ef452e87db0f6e 0x1da43b5876d0ede) (w 0x17dc00284870032 0x7e004800f0016 0xb541688a61124d 0xe44055828b041a))) (q (q (w 0x2ff41e7838106e2 0x219c0598003003e 0x251c48385f700f2 0x4c17e801912b2) (w 0x44072800b002e 0x207a001c009001e 0x1ef438687b71876 0x3b43b4876b0ede)) (q (w 0xb41d7810f079e 0xc0c9801d10c2 0x6431c800509ca 0x1a34008816305fa) (w 0x3c072800b002e 0x28fc42d40038012 0x24ec0438193003a 0x440b180031262))))) (q (q (q (q (w 0x3c00580170026 0xc5c00d40038012 0x19b4004800f0052 0x4e001800b0c72) (w 0x1b0450c80d701e1 0x4c2be81970072 0x4400181630c72 0x64c60240138016)) (q (w 0x4e0018013047a 0x219c1c98a9112a9 0x251c01c85f70166 0x24b41bb8424802f) (w 0x19b400b401b86ee 0x440b186390036 0x3c00580130006 0xe00181590012))) (q (q (w 0x4e00180c917f1 0x64c08e81890149 0x2ff41d7838101ca 0x247c51f801f079e) (w 0x2c17e89110026 0x2fe448989170022 0x564004800f0006 0x762001c00317f2)) (q (w 0x2e0078009000a 0xc5a008c4c90005 0xf5c05184ad00de 0x2cbc0d38de503f6) (w 0x46406a817b017e 0x1d40ba803f0076 0x64408581510342 0x4496800b108a)))) (q (q (q (w 0x226c0088009001e 0x27403e806e8017 0x94410581f7017a 0x1b1c1bc828d05a6) (w 0x12d40a583db032a 0x152c0eb80e50002 0x2c2b286ab17ea 0x2d12009c011001e)) (q (w 0x1a4c6ae829b1a8a 0x25d452e87db066a 0x1da43b5876d0f7a 0xc00785f70032) (w 0x1c2c006870e802f 0x1e0c37f8a571a66 0x208c0358017079e 0xc5c0a38b150be6))) (q (q (w 0x152c483895912a2 0x642b286ab17ea 0x219c00a888105fa 0x25844a385f7087e) (w 0xc00081d7108a 0x65c0088009001e 0x15f40eb8013036e 0x4400780010016)) (q (w 0x444d81da8003 0x2fac05240018022 0x2e007819301ca 0x142006ccbb0001) (w 0x358c0a880070d5e 0x1abc08e4007801e 0x524009c67b0d56 0x29c2fb8177155a)))))) (q (q (q (w 0x61441d8843107a 0x64c07284e5000a 0x4400780070192 0x4c02a40058012) (w 0x65c51f800b10b6 0x19c400289311272 0x2400781930192 0x40ac8001001a)) (q (w 0x143388044800b 0x2402e40078002 0x4e002866f001e 0x15a200ac123011d) (w 0x1e00280070026 0x24443d8ba71b79 0x20740c981450216 0x249449f85f718b6))) (q (q (w 0x1a34013894f0032 0x4400080050066 0x217a008c0090006 0x1e4005887b002a) (w 0x17dc008883d0136 0x24cc4a5893f129e 0x14019800711f6 0xc007800d0002)) (q (w 0x56400040038012 0x6 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h32 h44 h58 h59 h64 h91 h100 h108 h115 h122 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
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
  have good : Claims4 f s2752569 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R u1 Z836 1) 21),(R u100 Z1798 100),Z2770⟩,⟨⟨(R u100 Z182 100),Z3978,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1045 21),(R u101 Z1995 101),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z475,Z4093,Z475,Z475⟩,(R u32 Z1202 32),(R u101 Z2310 101),Z3415⟩,⟨(R Z617 u108 108),Z1500,(R (R Z2459 u16 16) u64 64),Z3661⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3914,(R u1 Z36 1),(R u1 Z36 1)⟩,Z904,(R (R u100 Z1870 100) u108 108),Z2802⟩,⟨⟨Z288,Z4002,Z288,Z288⟩,(R u21 Z1077 21),(R u100 Z2043 100),(R Z3206 u122 122)⟩,⟨⟨Z501,Z4124,Z501,Z501⟩,(R u121 (R u91 Z1274 91) 121),Z2346,Z3467⟩,⟨Z681,Z1544,Z2560,Z3715⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3935,(R u65 Z71 65),(R u65 Z71 65)⟩,Z933,(R u101 (R Z1904 u69 69) 101),(R Z2883 u64 64)⟩,⟨⟨Z366,Z4024,Z366,Z366⟩,(R u85 Z1109 85),(R u121 Z2100 121),(R u127 Z3293 127)⟩,⟨⟨(R Z538 u27 27),Z4142,(R Z538 u27 27),(R Z538 u27 27)⟩,(R Z1339 u122 122),Z2373,Z3519⟩,⟨Z710,(R u127 (R u91 Z1598 91) 127),Z2649,Z3780⟩⟩,⟨⟨⟨Z141,Z3955,Z141,Z141⟩,(R Z1014 u28 28),(R u101 Z1937 101),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z437 65),Z4044,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1166 85),(R Z2168 u122 122),Z3328⟩,⟨⟨Z560,Z4162,Z560,Z560⟩,(R u91 Z1424 91),Z2412,Z3608⟩,⟨Z773,Z1712,Z2691,Z3832⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3897,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z873 65) 85),(R u100 Z1845 100),Z2778⟩,⟨⟨(R u100 Z186 100),Z3983,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1057 21),(R u101 Z2000 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z484,Z4098,Z484,Z484⟩,Z1220,Z2325,Z3432⟩,⟨Z622,(R u32 Z1511 32),Z2476,Z3668⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3920,(R u1 Z41 1),(R u1 Z41 1)⟩,Z921,(R u37 Z1879 37),Z2812⟩,⟨⟨(R Z296 u69 69),Z4007,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1081 21),(R u100 Z2048 100),(R u127 Z3240 127)⟩,⟨⟨Z505,Z4128,Z505,Z505⟩,(R (R Z1309 u25 25) u28 28),Z2358,Z3496⟩,⟨Z691,(R Z1549 u96 96),(R Z2567 u58 58),Z3750⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3940,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z962 u27 27),(R u37 Z1908 37),Z2888⟩,⟨⟨(R Z379 u16 16),Z4028,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1128,Z2117,Z3301⟩,⟨⟨(R u91 Z544 91),Z4146,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1372 91),Z2377,Z3525⟩,⟨Z724,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2656,Z3810⟩⟩,⟨⟨⟨Z155,Z3959,Z155,Z155⟩,Z1027,(R u101 Z1941 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z446 65),Z4048,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1171 85),Z2209,Z3339⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1434,(R u127 Z2416 127),Z3615⟩,⟨Z805,(R Z1735 u36 36),(R u37 (R u21 Z2710 21) 37),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3901,(R u65 Z23 65),(R u65 Z23 65)⟩,Z896,(R u100 Z1851 100),Z2793⟩,⟨⟨Z261,Z3992,Z261,Z261⟩,(R u85 Z1062 85),Z2020,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z491,Z4115,Z491,Z491⟩,(R Z1229 u96 96),Z2333,Z3437⟩,⟨Z645,(R u32 Z1515 32),(R Z2484 u108 108),Z3691⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3926,(R u65 Z63 65),(R u65 Z63 65)⟩,Z925,(R u101 Z1890 101),(R u127 Z2840 127)⟩,⟨⟨Z320,Z4011,Z320,Z320⟩,(R u21 Z1086 21),Z2052,(R u127 Z3257 127)⟩,⟨⟨Z510,Z4133,Z510,Z510⟩,(R (R Z1313 u25 25) u58 58),Z2365,Z3505⟩,⟨(R Z695 u16 16),(R u32 Z1556 32),(R Z2588 u122 122),Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3944,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z985 u115 115),(R u37 Z1912 37),Z2906⟩,⟨⟨Z403,Z4032,Z403,Z403⟩,(R u21 Z1140 21),(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z3316 u96 96)⟩,⟨⟨(R u91 Z548 91),(R Z4151 u115 115),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1384 91),Z2383,Z3566⟩,⟨(R Z746 u16 16),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2665,Z3818⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3964,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1035,(R u37 Z1961 37),Z3052⟩,⟨⟨Z462,Z4084,Z462,Z462⟩,(R u32 Z1190 32),(R (R Z2220 u108 108) u123 123),Z3373⟩,⟨Z596,(R u21 Z1449 21),(R u127 Z2424 127),Z3619⟩,⟨Z816,(R u100 Z1752 100),(R u101 (R u85 Z2745 85) 101),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3909,(R u65 Z31 65),(R u65 Z31 65)⟩,Z900,(R (R u100 Z1866 100) u108 108),Z2797⟩,⟨⟨(R Z272 u5 5),Z3998,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1069 85),Z2031,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z497,Z4119,Z497,Z497⟩,(R Z1234 u96 96),Z2342,Z3452⟩,⟨Z654,Z1532,(R Z2537 u115 115),Z3708⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3931,(R u65 Z67 65),(R u65 Z67 65)⟩,Z929,(R u101 Z1895 101),Z2859⟩,⟨⟨Z335,Z4017,Z335,Z335⟩,(R u85 Z1105 85),(R u100 Z2056 100),(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z516,Z4137,Z516,Z516⟩,Z1328,Z2369,Z3512⟩,⟨Z700,(R u127 (R u91 Z1592 91) 127),(R Z2593 u122 122),Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3951,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1005,(R u101 Z1933 101),Z2910⟩,⟨⟨(R u1 Z408 1),Z4040,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1156 85),Z2161,Z3322⟩,⟨⟨(R u91 Z555 91),Z4156,(R u91 Z555 91),(R u91 Z555 91)⟩,(R (R u91 Z1392 91) u123 123),Z2391,Z3598⟩,⟨Z751,(R u101 (R u65 Z1692 65) 101),(R u100 Z2687 100),Z3828⟩⟩,⟨⟨⟨Z178,Z3973,Z178,Z178⟩,Z1039,(R u101 Z1985 101),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z471,Z4088,Z471,Z471⟩,(R u32 Z1197 32),(R u37 Z2278 37),Z3395⟩,⟨(R Z613 u108 108),(R u85 Z1481 85),(R u127 Z2428 127),Z3635⟩,⟨(R Z826 u96 96),Z1758,Z2765,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 (R u1 Z842 1) 21),(R u100 Z1800 100),Z2771⟩,⟨⟨(R u100 Z183 100),Z3979,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1046 21),(R u101 Z1996 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z478,Z4095,Z478,Z478⟩,Z1214,(R u101 Z2311 101),Z3417⟩,⟨Z618,(R u32 Z1501 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3663⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3915,(R u1 Z38 1),(R u1 Z38 1)⟩,Z906,(R u37 Z1873 37),Z2803⟩,⟨⟨Z289,(R Z4003 u115 115),Z289,Z289⟩,(R u21 Z1078 21),(R u100 Z2044 100),(R Z3207 u122 122)⟩,⟨⟨Z502,Z4125,Z502,Z502⟩,(R u121 (R u91 Z1277 91) 121),Z2348,Z3488⟩,⟨Z688,Z1545,(R (R Z2562 u49 49) u58 58),Z3745⟩⟩,⟨⟨⟨Z87,Z3936,Z87,Z87⟩,Z936,Z1905,(R Z2884 u64 64)⟩,⟨⟨Z369,Z4025,Z369,Z369⟩,(R u85 Z1110 85),(R u121 Z2102 121),(R u127 Z3295 127)⟩,⟨⟨Z539,Z4143,Z539,Z539⟩,(R Z1340 u122 122),Z2374,Z3521⟩,⟨Z713,(R u127 Z1599 127),Z2651,Z3782⟩⟩,⟨⟨⟨Z146,Z3956,Z146,Z146⟩,(R Z1015 u28 28),(R u101 Z1938 101),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z440 65),Z4045,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1167 85),(R (R Z2169 u108 108) u122 122),Z3331⟩,⟨⟨Z565,Z4163,Z565,Z565⟩,(R u91 Z1428 91),Z2413,Z3610⟩,⟨Z775,Z1729,(R u100 Z2692 100),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3898,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z875 65) 85),(R u100 Z1847 100),Z2790⟩,⟨⟨(R u100 Z187 100),Z3984,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 (R Z1059 u5 5) 21),Z2009,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z486,Z4099,Z486,Z486⟩,Z1221,Z2329,Z3433⟩,⟨Z628,(R u32 Z1512 32),Z2477,Z3670⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3921,(R u1 Z42 1),(R u1 Z42 1)⟩,Z922,(R u37 Z1880 37),Z2813⟩,⟨⟨(R Z298 u69 69),Z4008,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1082 21),(R u100 Z2049 100),(R u127 Z3241 127)⟩,⟨⟨Z506,Z4129,Z506,Z506⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2359,Z3500⟩,⟨(R Z692 u16 16),(R Z1550 u96 96),Z2579,Z3752⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3941,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u91 Z967 91),(R u37 Z1909 37),Z2894⟩,⟨⟨Z382,Z4029,Z382,Z382⟩,Z1129,Z2135,Z3302⟩,⟨⟨Z545,(R Z4148 u115 115),Z545,Z545⟩,(R u91 Z1373 91),Z2379,Z3528⟩,⟨Z736,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2658,Z3811⟩⟩,⟨⟨⟨Z158,Z3961,Z158,Z158⟩,Z1029,Z1957,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z455,Z4081,Z455,Z455⟩,Z1182,Z2211,Z3351⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1436,(R u127 Z2418 127),Z3616⟩,⟨Z807,(R u100 Z1749 100),(R u37 (R u21 Z2716 21) 37),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3904,(R u65 Z25 65),(R u65 Z25 65)⟩,Z897,(R u100 Z1854 100),Z2794⟩,⟨⟨Z262,Z3995,Z262,Z262⟩,(R u85 Z1064 85),Z2021,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z492,Z4116,Z492,Z492⟩,(R Z1230 u96 96),Z2335,Z3439⟩,⟨Z647,(R u32 Z1516 32),Z2485,Z3692⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3927,(R u65 Z64 65),(R u65 Z64 65)⟩,Z926,(R u101 Z1891 101),(R u127 Z2841 127)⟩,⟨⟨Z331,Z4012,Z331,Z331⟩,Z1102,Z2053,(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨Z511,(R Z4134 u115 115),Z511,Z511⟩,(R (R Z1314 u28 28) u58 58),Z2366,Z3506⟩,⟨(R Z697 u16 16),(R u32 Z1561 32),(R Z2589 u122 122),Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3947,(R u65 Z118 65),(R u65 Z118 65)⟩,Z989,(R u37 Z1913 37),Z2907⟩,⟨⟨Z404,Z4036,Z404,Z404⟩,(R u21 Z1142 21),(R (R Z2142 u41 41) u58 58),Z3317⟩,⟨⟨(R u91 Z550 91),(R Z4152 u115 115),(R u91 Z550 91),(R u91 Z550 91)⟩,(R (R u91 Z1389 91) u123 123),Z2386,Z3568⟩,⟨(R Z747 u16 16),Z1659,Z2684,Z3823⟩⟩,⟨⟨⟨Z175,Z3970,Z175,Z175⟩,Z1036,(R u37 Z1962 37),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z463,Z4085,Z463,Z463⟩,(R u32 Z1191 32),(R (R Z2221 u108 108) u123 123),Z3375⟩,⟨Z599,(R u21 Z1455 21),(R u127 Z2425 127),Z3620⟩,⟨Z818,(R u100 Z1753 100),(R u101 (R u85 Z2746 85) 101),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3910,(R u65 Z32 65),(R u65 Z32 65)⟩,Z901,(R u100 Z1867 100),Z2798⟩,⟨⟨Z284,Z3999,Z284,Z284⟩,(R u85 Z1073 85),(R Z2033 u36 36),Z3188⟩,⟨⟨Z498,Z4120,Z498,Z498⟩,(R u121 (R u91 Z1265 91) 121),Z2343,Z3456⟩,⟨(R Z665 u69 69),Z1533,Z2541,Z3710⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3932,(R u65 Z68 65),(R u65 Z68 65)⟩,Z930,(R u101 Z1896 101),Z2875⟩,⟨⟨(R Z349 u69 69),Z4020,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1106 85),Z2057,(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z517,Z4138,Z517,Z517⟩,(R Z1336 u122 122),Z2370,Z3514⟩,⟨Z701,(R u127 Z1595 127),(R Z2617 u49 49),Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3952,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1010 u28 28),(R u101 Z1934 101),Z2911⟩,⟨⟨(R u1 Z411 1),Z4041,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1157 85),(R (R Z2164 u108 108) u122 122),Z3323⟩,⟨⟨Z556,Z4157,Z556,Z556⟩,(R (R u91 Z1393 91) u123 123),(R Z2408 u63 63),Z3602⟩,⟨Z753,(R u101 (R u65 Z1698 65) 101),Z2688,Z3829⟩⟩,⟨⟨⟨Z179,(R Z3974 u115 115),Z179,Z179⟩,Z1040,(R u101 Z1986 101),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z472,(R Z4089 u115 115),Z472,Z472⟩,(R u32 Z1199 32),(R u37 Z2291 37),Z3397⟩,⟨(R Z614 u108 108),(R u85 Z1487 85),Z2430,Z3639⟩,⟨(R Z827 u96 96),Z1763,Z2766,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3895,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 (R u65 Z862 65) 85),Z1809,Z2776⟩,⟨⟨Z184,Z3981,Z184,Z184⟩,(R u21 Z1048 21),(R u101 Z1997 101),(R u121 Z3137 121)⟩,⟨⟨Z479,Z4096,Z479,Z479⟩,Z1215,(R u101 Z2313 101),Z3425⟩,⟨Z619,(R u32 Z1503 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3665⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3916,(R u1 Z39 1),(R u1 Z39 1)⟩,Z908,(R u37 Z1874 37),Z2804⟩,⟨⟨Z291,(R Z4004 u115 115),Z291,Z291⟩,(R u21 Z1079 21),Z2045,(R Z3209 u122 122)⟩,⟨⟨Z503,(R Z4126 u115 115),Z503,Z503⟩,Z1288,Z2354,Z3491⟩,⟨Z689,Z1546,(R (R Z2563 u49 49) u58 58),Z3746⟩⟩,⟨⟨⟨Z88,Z3937,Z88,Z88⟩,Z943,(R u37 Z1906 37),(R Z2885 u64 64)⟩,⟨⟨(R Z375 u16 16),Z4026,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u85 Z1111 85),(R u121 Z2106 121),(R u127 Z3296 127)⟩,⟨⟨(R u91 Z541 91),Z4144,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u91 Z1368 91),Z2375,Z3522⟩,⟨Z722,(R u32 Z1608 32),Z2652,Z3783⟩⟩,⟨⟨⟨Z149,Z3957,Z149,Z149⟩,Z1018,(R u101 Z1939 101),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z441 65),Z4046,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1168 85),Z2170,Z3333⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4165,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R u91 Z1429 91),(R u127 Z2414 127),Z3613⟩,⟨Z776,Z1732,(R u100 Z2693 100),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3899,(R u65 Z21 65),(R u65 Z21 65)⟩,Z883,(R u100 Z1848 100),Z2791⟩,⟨⟨Z188,Z3990,Z188,Z188⟩,(R u85 Z1060 85),Z2011,Z3158⟩,⟨⟨Z488,Z4100,Z488,Z488⟩,Z1224,Z2330,Z3434⟩,⟨(R Z643 u5 5),(R u32 Z1513 32),(R Z2482 u108 108),Z3689⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3922,(R u1 Z44 1),(R u1 Z44 1)⟩,Z923,(R u37 (R Z1888 u5 5) 37),(R Z2830 u63 63)⟩,⟨⟨Z300,Z4009,Z300,Z300⟩,(R u21 Z1083 21),(R u100 Z2050 100),(R u127 Z3246 127)⟩,⟨⟨Z507,Z4130,Z507,Z507⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2361,Z3501⟩,⟨(R Z693 u16 16),(R Z1552 u96 96),Z2580,Z3755⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3942,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u91 Z970 91),(R u37 Z1910 37),Z2896⟩,⟨⟨Z401,Z4030,Z401,Z401⟩,(R u21 Z1131 21),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3304⟩,⟨⟨(R u91 Z546 91),(R Z4149 u115 115),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1375 91),Z2380,Z3536⟩,⟨Z740,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2660,Z3816⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3962,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1030,Z1958,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z459,Z4082,Z459,Z459⟩,(R u32 Z1187 32),(R (R Z2217 u108 108) u123 123),Z3357⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1440,(R u127 Z2420 127),Z3617⟩,⟨Z812,(R u100 Z1750 100),(R u101 (R u85 Z2736 85) 101),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3905,(R u65 Z26 65),(R u65 Z26 65)⟩,Z898,(R u100 Z1863 100),Z2795⟩,⟨⟨(R Z269 u5 5),Z3996,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u85 Z1065 85),Z2025,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z495,(R Z4117 u115 115),Z495,Z495⟩,(R Z1232 u96 96),Z2340,Z3446⟩,⟨Z648,Z1519,(R Z2486 u108 108),Z3694⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3929,(R u65 Z65 65),(R u65 Z65 65)⟩,Z927,(R u101 Z1892 101),(R u127 Z2852 127)⟩,⟨⟨Z333,Z4013,Z333,Z333⟩,(R u85 Z1103 85),(R u100 Z2054 100),(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨Z512,Z4135,Z512,Z512⟩,Z1322,Z2367,Z3509⟩,⟨Z698,(R (R Z1579 u27 27) u63 63),(R Z2591 u122 122),Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3948,(R u65 Z126 65),(R u65 Z126 65)⟩,Z995,(R u37 Z1915 37),Z2908⟩,⟨⟨Z405,Z4037,Z405,Z405⟩,(R u21 Z1144 21),(R (R Z2143 u44 44) u58 58),Z3318⟩,⟨⟨Z551,Z4154,Z551,Z551⟩,(R (R u91 Z1390 91) u123 123),Z2387,Z3569⟩,⟨(R Z748 u16 16),(R u37 (R u1 Z1666 1) 37),(R u100 Z2685 100),Z3825⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3971,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1037,(R u37 Z1972 37),Z3096⟩,⟨⟨Z469,Z4086,Z469,Z469⟩,(R u32 Z1193 32),(R Z2222 u123 123),Z3378⟩,⟨Z603,(R u21 Z1461 21),Z2426,Z3632⟩,⟨Z821,(R u100 Z1754 100),Z2753,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3911 u115 115),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z902,(R (R u100 Z1868 100) u108 108),Z2799⟩,⟨⟨Z285,Z4000,Z285,Z285⟩,(R u85 (R Z1075 u69 69) 85),(R Z2034 u36 36),Z3200⟩,⟨⟨Z499,Z4121,Z499,Z499⟩,(R u121 Z1268 121),Z2344,Z3458⟩,⟨(R Z670 u69 69),Z1536,Z2553,Z3712⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3933 u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,Z931,(R u101 Z1898 101),(R Z2880 u64 64)⟩,⟨⟨(R Z352 u69 69),Z4021,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1107 85),(R u121 Z2093 121),(R u127 Z3291 127)⟩,⟨⟨Z519,Z4139,Z519,Z519⟩,(R Z1337 u122 122),Z2371,Z3515⟩,⟨Z708,(R u91 Z1596 91),Z2647,Z3776⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3953,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1011 u28 28),(R u101 Z1935 101),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z417 1),Z4042,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1158 85),(R (R Z2166 u108 108) u122 122),Z3325⟩,⟨⟨(R u91 Z557 91),Z4158,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1422 91),Z2409,Z3603⟩,⟨Z756,(R u101 (R u65 Z1703 65) 101),(R u100 Z2689 100),Z3830⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3976,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1041,(R u101 Z1987 101),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z473,(R Z4090 u115 115),Z473,Z473⟩,(R u32 Z1200 32),(R u101 Z2304 101),Z3399⟩,⟨(R Z615 u108 108),(R u85 Z1488 85),Z2435,Z3641⟩,⟨(R Z829 u96 96),(R Z1787 u36 36),Z2767,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3896,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 (R u65 Z868 65) 85),(R Z1817 u115 115),Z2777⟩,⟨⟨(R u100 Z185 100),Z3982,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1052 21),(R u101 Z1998 101),(R u121 Z3138 121)⟩,⟨⟨Z480,Z4097,Z480,Z480⟩,Z1218,(R u101 Z2316 101),Z3427⟩,⟨Z621,(R u32 Z1504 32),Z2470,Z3666⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3918,(R u1 Z40 1),(R u1 Z40 1)⟩,Z920,(R u37 Z1875 37),Z2806⟩,⟨⟨(R Z295 u69 69),Z4006,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u21 Z1080 21),Z2047,(R Z3210 u122 122)⟩,⟨⟨Z504,Z4127,Z504,Z504⟩,Z1305,Z2356,Z3495⟩,⟨Z690,(R Z1547 u96 96),(R (R Z2565 u49 49) u58 58),Z3747⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3938,(R u1 Z90 1),(R u1 Z90 1)⟩,Z946,(R u37 Z1907 37),Z2886⟩,⟨⟨(R Z377 u16 16),(R Z4027 u115 115),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u85 Z1112 85),(R u121 Z2109 121),(R u127 Z3298 127)⟩,⟨⟨Z542,Z4145,Z542,Z542⟩,(R u91 Z1370 91),Z2376,Z3524⟩,⟨Z723,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2654,Z3784⟩⟩,⟨⟨⟨Z152,Z3958,Z152,Z152⟩,Z1019,(R u101 Z1940 101),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z443 65),Z4047,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1170 85),Z2207,Z3337⟩,⟨(R (R Z587 u16 16) u44 44),(R u91 Z1430 91),Z2415,Z3614⟩,⟨Z804,(R Z1734 u36 36),(R Z2695 u115 115),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3900,(R u65 Z22 65),(R u65 Z22 65)⟩,Z894,(R u100 Z1850 100),Z2792⟩,⟨⟨Z247,Z3991,Z247,Z247⟩,(R u85 Z1061 85),Z2019,Z3178⟩,⟨⟨Z489,Z4114,Z489,Z489⟩,Z1227,Z2332,Z3436⟩,⟨(R Z644 u5 5),(R u32 Z1514 32),(R Z2483 u108 108),Z3690⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3923,(R u1 Z45 1),(R u1 Z45 1)⟩,Z924,(R u101 Z1889 101),(R Z2832 u63 63)⟩,⟨⟨Z317,Z4010,Z317,Z317⟩,(R u21 Z1085 21),Z2051,(R u127 Z3247 127)⟩,⟨⟨Z508,Z4131,Z508,Z508⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2362,Z3503⟩,⟨(R Z694 u16 16),Z1553,Z2583,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3943,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u91 Z979 91),(R u37 Z1911 37),Z2899⟩,⟨⟨Z402,Z4031,Z402,Z402⟩,(R u21 Z1132 21),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3307⟩,⟨⟨Z547,(R Z4150 u115 115),Z547,Z547⟩,(R u91 Z1381 91),Z2382,Z3564⟩,⟨Z743,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2662,Z3817⟩⟩,⟨⟨⟨Z172,Z3963,Z172,Z172⟩,Z1033,(R u37 Z1960 37),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z460,Z4083,Z460,Z460⟩,Z1189,(R (R Z2219 u108 108) u123 123),Z3372⟩,⟨Z592,(R Z1446 u96 96),Z2421,Z3618⟩,⟨Z814,(R u100 Z1751 100),(R u101 (R u85 Z2742 85) 101),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3907,(R u65 Z27 65),(R u65 Z27 65)⟩,Z899,(R (R u100 Z1865 100) u108 108),Z2796⟩,⟨⟨(R Z270 u5 5),Z3997,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1066 85),Z2026,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z496,Z4118,Z496,Z496⟩,(R Z1233 u96 96),Z2341,Z3447⟩,⟨Z651,Z1525,(R Z2487 u108 108),Z3696⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3930,(R u65 Z66 65),(R u65 Z66 65)⟩,Z928,(R u101 Z1894 101),(R Z2855 u115 115)⟩,⟨⟨Z334,Z4014,Z334,Z334⟩,(R u85 Z1104 85),(R u100 Z2055 100),(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨Z513,Z4136,Z513,Z513⟩,Z1326,Z2368,Z3510⟩,⟨Z699,(R u91 Z1591 91),(R Z2592 u122 122),Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3950,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1001,(R u101 Z1932 101),Z2909⟩,⟨⟨Z406,Z4039,Z406,Z406⟩,Z1154,Z2150,Z3321⟩,⟨⟨(R u91 Z554 91),Z4155,(R u91 Z554 91),(R u91 Z554 91)⟩,(R (R u91 Z1391 91) u123 123),Z2389,Z3570⟩,⟨(R Z749 u16 16),(R u37 (R u1 Z1672 1) 37),Z2686,Z3827⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3972,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1038,(R u37 Z1973 37),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z470,Z4087,Z470,Z470⟩,(R u32 Z1196 32),Z2276,Z3380⟩,⟨Z612,(R u85 Z1475 85),(R u127 Z2427 127),Z3633⟩,⟨(R Z824 u96 96),Z1755,Z2764,Z3874⟩⟩⟩,⟨⟨⟨⟨Z35,Z3913,Z35,Z35⟩,Z903,(R (R u100 Z1869 100) u108 108),Z2800⟩,⟨⟨Z287,Z4001,Z287,Z287⟩,Z1076,(R u100 Z2042 100),(R Z3205 u122 122)⟩,⟨⟨Z500,Z4122,Z500,Z500⟩,(R u121 Z1271 121),Z2345,Z3460⟩,⟨Z671,Z1543,Z2557,Z3713⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3934,(R u65 Z70 65),(R u65 Z70 65)⟩,Z932,(R u101 Z1901 101),(R Z2881 u64 64)⟩,⟨⟨Z365,Z4023,Z365,Z365⟩,(R u85 Z1108 85),(R u121 Z2096 121),(R u127 Z3292 127)⟩,⟨⟨Z521,(R Z4141 u115 115),Z521,Z521⟩,(R Z1338 u122 122),Z2372,Z3517⟩,⟨Z709,(R u127 (R u91 Z1597 91) 127),Z2648,Z3778⟩⟩,⟨⟨⟨Z139,(R Z3954 u115 115),Z139,Z139⟩,(R Z1013 u28 28),(R u101 Z1936 101),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z434 65),(R Z4043 u115 115),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1159 85),(R (R Z2167 u108 108) u122 122),Z3327⟩,⟨⟨(R u91 Z558 91),Z4159,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1423 91),(R u127 Z2411 127),Z3604⟩,⟨Z772,(R u101 (R u65 Z1704 65) 101),(R u100 Z2690 100),Z3831⟩⟩,⟨⟨⟨Z181,Z3977,Z181,Z181⟩,(R u21 Z1044 21),(R u101 Z1988 101),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z474,Z4092,Z474,Z474⟩,Z1201,(R u101 Z2307 101),Z3412⟩,⟨(R Z616 u108 108),Z1496,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3642⟩,⟨Z830,(R u100 Z1796 100),Z2768,Z3878⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
