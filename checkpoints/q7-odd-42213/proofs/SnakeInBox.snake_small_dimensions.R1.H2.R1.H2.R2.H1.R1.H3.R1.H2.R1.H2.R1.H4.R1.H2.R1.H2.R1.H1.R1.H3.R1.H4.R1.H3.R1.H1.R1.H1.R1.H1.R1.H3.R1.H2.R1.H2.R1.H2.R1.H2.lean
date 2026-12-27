import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2610841 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12214362166) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 162734700544036) (lf 5436465225) (lf 141304224522429)) (node (lf 1155085) (lf 170428463505430) (lf 16846119067) (lf 3326251)) (node (lf 47830433718279) (lf 516143) (lf 1843297) (lf 3506535)) (node (lf 121506840682637) (lf 44535120437257) (lf 909419) (lf 98966515908636))) (node (node (node (lf 4630683653) (lf 14362894422) (lf 4630683653) (lf 4630683653)) (lf 1417261) (lf 114912724066449) (lf 17249009888)) (node (lf 113810124972175) (lf 101717107974297) (lf 105181121517887267174711324) (lf 3440961)) (node (lf 118207768879239) (lf 565315) (lf 1153045214430625952) (lf 3506553)) (node (lf 8191210140627843104910) (lf 1044949476249747592) (lf 7449927759) (lf 100066161770526))) (node (node (node (lf 9597689991) (lf 15772221512) (lf 9597689991) (lf 9597689991)) (lf 12819243183) (lf 51132995510293) (lf 3383707)) (node (lf 7674638256168252850316) (lf 16845856923) (lf 139103053717661) (lf 3457353)) (node (lf 1261021641035644936) (lf 14295867589) (lf 1612349146718330918) (lf 98965710602256)) (node (lf 1335331) (lf 6241755205) (lf 2056403) (lf 1597475))) (node (node (node (lf 4899020805) (lf 126458870415456) (lf 4899020805) (lf 4899020805)) (lf 6863008549520194945170) (lf 118211661586583) (lf 3227941)) (node (lf 29139004497941) (lf 139100906021021) (lf 6376087583) (lf 3490135)) (node (lf 102814874558611) (lf 127007486189767) (lf 7047274569) (lf 98966247473176)) (node (lf 3691372583) (lf 7449747535) (lf 140754200363192) (lf 16643981347)))) (node (node (node (node (lf 1597573) (lf 117659958689846) (lf 1597573) (lf 1597573)) (lf 385069) (lf 5436448841) (lf 1153060609606779068)) (node (lf 112710479126669) (lf 101717107957927) (lf 68725987057755) (lf 3506485)) (node (lf 30238650327047) (lf 4228309023) (lf 1585320401457348688) (lf 3285391)) (node (lf 990895282853224602) (lf 12101532526851584983048) (lf 2056427) (lf 109961632350236))) (node (node (node (lf 13221568645) (lf 15436636262) (lf 13221568645) (lf 13221568645)) (lf 11879686309) (lf 941365585509941392) (lf 3227907)) (node (lf 927837190414786694) (lf 101717040857240) (lf 123709890977949) (lf 3547567)) (node (lf 118209782145171) (lf 1728707) (lf 15906709669) (lf 3391869)) (node (lf 88521357631633) (lf 1695949) (lf 7449927759) (lf 116558836432926))) (node (node (node (lf 11208351879) (lf 123159530176596) (lf 11208351879) (lf 11208351879)) (lf 11745419407) (lf 14765695186) (lf 3522833)) (node (lf 1543675923) (lf 4094124061) (lf 9298167940976811278492) (lf 3195211)) (node (lf 101715631349911) (lf 7822338331541218279556) (lf 1612349146650951718) (lf 109960827043856)) (node (lf 1368227) (lf 14832771277) (lf 1728691) (lf 13423108168))) (node (node (node (lf 4899151881) (lf 138553498501216) (lf 4899151881) (lf 4899151881)) (lf 101716973740197) (lf 122060220711062) (lf 3227943)) (node (lf 46732801155093) (lf 139100905906333) (lf 123710025195735) (lf 3211615)) (node (lf 837756402579759250) (lf 127007083520135) (lf 7047274569) (lf 109961363914776)) (node (lf 6912532487) (lf 100949364644900102929432590) (lf 16980599003) (lf 100067638165556)))) (node (node (node (node (lf 1335443) (lf 15772074038) (lf 1335443) (lf 1335443)) (lf 1532077) (lf 53331750363153) (lf 25636487262)) (node (lf 774704907479523460) (lf 101717107859607) (lf 68725987057749) (lf 3473719)) (node (lf 84023517546408279781031942) (lf 105015844126878) (lf 141302345490593) (lf 3482023)) (node (lf 88521357615255) (lf 110514274869385) (lf 7315497005) (lf 126454307012636))) (node (node (node (lf 882795696314450053) (lf 16644595832) (lf 882795696314450053) (lf 882795696314450053)) (lf 15906349229) (lf 14430150867) (lf 3318163)) (node (lf 1225023080250834952) (lf 4228358203) (lf 123709890928845) (lf 3342661)) (node (lf 118209782145159) (lf 46734143692805) (lf 129757943185572) (lf 3408255)) (node (lf 123705863954577) (lf 1794255) (lf 131407344681134) (lf 10604077086))) (node (node (node (lf 13356032135) (lf 136353669906516) (lf 13356032135) (lf 13356032135)) (lf 16040452239) (lf 1761367) (lf 3277079)) (node (lf 12013756563) (lf 8389107765) (lf 53332690034719) (lf 3342667)) (node (lf 101165808427158) (lf 47833655336967) (lf 127008828350631) (lf 126453501706256)) (node (lf 3557138469) (lf 15906480325) (lf 991285) (lf 14362632278))) (node (node (node (lf 84122371432581) (lf 138553901154406) (lf 84122371432581) (lf 84122371432581)) (lf 103366442524850) (lf 14967087323) (lf 3408169)) (node (lf 83418980732527781374738436) (lf 1564735) (lf 123710025097375) (lf 3440993)) (node (lf 981886983952621714) (lf 127008023044231) (lf 8121032777) (lf 126454038577176)) (node (lf 100617059360903) (lf 14966972615) (lf 68726792364093) (lf 116560312827956)))) (node (node (node (node (lf 1409359877) (lf 13423370312) (lf 1409359877) (lf 1409359877)) (lf 1925295) (lf 123709085573321) (lf 210014103650366)) (node (lf 9961593105864873598982) (lf 855785096552530070) (lf 68725987057693) (lf 3277117)) (node (lf 87421443301511) (lf 21475344444) (lf 1013431976714698912) (lf 3375481)) (node (lf 122606218076311) (lf 1044949476249747652) (lf 15906480301) (lf 138548935098396))) (node (node (node (lf 4764803079) (lf 117661166649416) (lf 4764803079) (lf 4764803079)) (lf 7449468967) (lf 14430134419) (lf 3449251)) (node (lf 97317584773257) (lf 16845873339) (lf 123709890863261) (lf 3342663)) (node (lf 1253401) (lf 13758963909) (lf 1892455) (lf 3539327)) (node (lf 123705863905425) (lf 1053962173398220994) (lf 202317522370640) (lf 12080021539))) (node (node (node (lf 40133852209159) (lf 14362173526) (lf 40133852209159) (lf 40133852209159)) (lf 12550840499) (lf 188022327394326) (lf 3473689)) (node (lf 29138736029715) (lf 33538661785629) (lf 6510338127) (lf 3391829)) (node (lf 32437673631771) (lf 98530627489893313900199942) (lf 1071984270166769830) (lf 85772107743256)) (node (lf 11611185285) (lf 8707854109071898083468) (lf 2039929) (lf 15436374118))) (node (node (node (lf 900799099506311300) (lf 16913358972) (lf 900799099506311300) (lf 900799099506311300)) (lf 1499191) (lf 14967070931) (lf 3522857)) (node (lf 47830433718291) (lf 4228309039) (lf 1008928926708973726) (lf 3539297)) (node (lf 51131384569877) (lf 8486466157489704943750) (lf 16712016073) (lf 138548666662936)) (node (lf 819750800901554310) (lf 16040714383) (lf 139105067180253) (lf 12080472116))))) (node (node (node (node (node (lf 1106053) (lf 13087719478) (lf 1106053) (lf 1106053)) (lf 1333122666856742920) (lf 6510223439) (lf 139104127525053)) (node (lf 9887797121271134789636) (lf 170427993604118) (lf 9224371956933029675162) (lf 3375413)) (node (lf 47832447000599) (lf 516127) (lf 53332690051153) (lf 3539303)) (node (lf 121508719763613) (lf 12101532530700077023300) (lf 1941739) (lf 100066027552796))) (node (node (node (lf 4630814725) (lf 15033172035) (lf 4630814725) (lf 4630814725)) (lf 4094009381) (lf 123709085556881) (lf 3162371)) (node (lf 96217938911367) (lf 136901614297269) (lf 105181121531399715324264476) (lf 3473729)) (node (lf 118209782161559) (lf 581699) (lf 1892579) (lf 3539321)) (node (lf 8191210140627843072142) (lf 1044949476249731208) (lf 7449927727) (lf 10603749406))) (node (node (node (lf 10134560903) (lf 136352864600136) (lf 10134560903) (lf 10134560903)) (lf 11879702671) (lf 1531274456545656852) (lf 3293453)) (node (lf 7674638256168252850312) (lf 9224227824150620029082) (lf 139103053652125) (lf 3490121)) (node (lf 153933305790472) (lf 117111747289221) (lf 13208364209916567142438) (lf 100065222246416)) (node (lf 303139) (lf 7315497029) (lf 2056371) (lf 1335363))) (node (node (node (lf 1677860873) (lf 15033262176) (lf 1677860873) (lf 1677860873)) (lf 1482805) (lf 122060220809414) (lf 3309861)) (node (lf 46731190542357) (lf 103915996946589) (lf 6376054863) (lf 3539287)) (node (lf 120407060603027) (lf 113812943986823) (lf 860263) (lf 100065759117336)) (node (lf 6912598055) (lf 6375989319) (lf 17181909176) (lf 16644333688)))) (node (node (node (node (lf 1204359) (lf 123157516910646) (lf 1204359) (lf 1204359)) (lf 10994736881380318609442) (lf 6510223437) (lf 1139548160517701820)) (node (lf 95118293049477) (lf 101717107957911) (lf 53332555816989) (lf 3522869)) (node (lf 47832447049751) (lf 105015911309471) (lf 193520556818512) (lf 3375473)) (node (lf 990895282651873420) (lf 12101532530700077023240) (lf 1941613) (lf 116558702215196))) (node (node (node (lf 11074117765) (lf 1925187) (lf 11074117765) (lf 11074117765)) (lf 12684992677) (lf 1008921229322190992) (lf 3252619)) (node (lf 927837191354310790) (lf 136351858475188) (lf 139103053766869) (lf 3178821)) (node (lf 100615985488007) (lf 1859779) (lf 15637979301) (lf 3416479)) (node (lf 123705863954589) (lf 1679555) (lf 7449927727) (lf 117658348077086))) (node (node (node (lf 13355835527) (lf 126458065109076) (lf 13355835527) (lf 13355835527)) (lf 16040452263) (lf 14295908548) (lf 3178773)) (node (lf 10403111059) (lf 8389107771) (lf 1826911) (lf 3244363)) (node (lf 101715094462601) (lf 1630279) (lf 131407277777095) (lf 116557896908816)) (node (lf 1466531) (lf 15906513101) (lf 137454121795762) (lf 14227767331))) (node (node (node (lf 84122371432583) (lf 15435915366) (lf 84122371432583) (lf 84122371432583)) (lf 103915996995749) (lf 999917328870719638) (lf 3309863)) (node (lf 46731190509573) (lf 851282596235411612) (lf 123710025195679) (lf 3318163)) (node (lf 981871590655615122) (lf 127008023109831) (lf 8121032777) (lf 116558433779736)) (node (lf 56628540203047) (lf 14027448519) (lf 16980598971) (lf 12080144436)))) (node (node (node (node (lf 1597587) (lf 136351656640566) (lf 1597587) (lf 1597587)) (lf 1925293) (lf 5436416017) (lf 25636487230)) (node (lf 918828891648401540) (lf 105015642841255) (lf 53332555767837) (lf 3506487)) (node (lf 87421443301523) (lf 21475344444) (lf 141302345474257) (lf 3506545)) (node (lf 122606352326811) (lf 128107132035271) (lf 13429788191944845393964) (lf 10469859356))) (node (node (node (lf 1105927) (lf 16912449603) (lf 1105927) (lf 1105927)) (lf 15906218125) (lf 14698586323) (lf 3326211)) (node (lf 88520417992841) (lf 1414164371881811994) (lf 139103322218709) (lf 3211591)) (node (lf 6715326495144419672198) (lf 11953832472922519257092) (lf 127558517031076) (lf 3441023)) (node (lf 88521223381137) (lf 1925327) (lf 7449976913) (lf 15771877406))) (node (node (node (lf 7305658333200028598407) (lf 138552693194836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8781505959783715618958) (lf 52232641372183) (lf 3375385)) (node (lf 14161240211) (lf 4094009373) (lf 53332690001999) (lf 3359055)) (node (lf 101165338640520) (lf 56629748359175) (lf 1071984270166999238) (lf 9664552976)) (node (lf 3557072901) (lf 13758931085) (lf 1024085) (lf 15033172003))) (node (node (node (lf 110510650499205) (lf 16643981419) (lf 110510650499205) (lf 110510650499205)) (lf 101167217918116) (lf 14832853203) (lf 3424553)) (node (lf 83418980840616371454885892) (lf 4228341815) (lf 122610245099679) (lf 3473761)) (node (lf 1286173) (lf 8486466157489772093634) (lf 16712016103) (lf 10201423896)) (node (lf 127005875364007) (lf 16040714439) (lf 1711436585126035516) (lf 117659824472116)))) (node (node (node (node (lf 2483101701) (lf 14227767363) (lf 2483101701) (lf 2483101701)) (lf 1532067) (lf 114912858284177) (lf 141304224751841)) (node (lf 87420906365063) (lf 828762948696850582) (lf 51132995575837) (lf 3350935)) (node (lf 100615985504407) (lf 2621502) (lf 1153045214564941984) (lf 3424633)) (node (lf 7010483411371519295630) (lf 936859236700815496) (lf 1135037413930401964) (lf 10603487262))) (node (node (node (lf 2617434119) (lf 123158724870216) (lf 2617434119) (lf 2617434119)) (lf 4228243471) (lf 14698569875) (lf 3482023)) (node (lf 6493974569610265067656) (lf 12819325083) (lf 139103322218653) (lf 3375433)) (node (lf 13745439023113) (lf 14295834821) (lf 61029942616135) (lf 83572547584016)) (node (lf 725166411895472272) (lf 5436448837) (lf 202317522337872) (lf 12080930868))) (node (node (node (lf 4899020807) (lf 15772336214) (lf 4899020807) (lf 4899020807)) (lf 12148170899) (lf 1540282755446259734) (lf 3490073)) (node (lf 46730922074131) (lf 95509714816837451367415836) (lf 53332689936415) (lf 3359063)) (node (lf 87421711769747) (lf 98531217785703672605851654) (lf 1071983720075411622) (lf 86871619387416)) (node (lf 12148056197) (lf 1695823) (lf 25233924200) (lf 1925155))) (node (node (node (lf 900803497552822404) (lf 138555109113976) (lf 900803497552822404) (lf 900803497552822404)) (lf 34638307581975) (lf 16846151899) (lf 3244331)) (node (lf 30238650343447) (lf 4228309023) (lf 1008928926708908190) (lf 3359079)) (node (lf 51131384569869) (lf 1646665) (lf 136355080093896) (lf 86871887822876)) (node (lf 1035923583015338118) (lf 8781650092566125265038) (lf 139105067180221) (lf 15772057652))))) (node (node (node (node (node (lf 1204357) (lf 109963377180726) (lf 1204357) (lf 1204357)) (lf 162734700544008) (lf 53331750412305) (lf 1153060609606910172)) (node (lf 86321394720901) (lf 1396149973036613654) (lf 1810525) (lf 3391797)) (node (lf 30238650327059) (lf 4228341815) (lf 1585320401457348688) (lf 3309933)) (node (lf 846764701413228684) (lf 12101424440460528091144) (lf 1958123) (lf 10469531676))) (node (node (node (lf 9463472261) (lf 15033983072) (lf 9463472261) (lf 9463472261)) (lf 7315234853) (lf 123709085524113) (lf 3187075)) (node (lf 113810124955783) (lf 136901614297241) (lf 123709890978005) (lf 3506497)) (node (lf 100615985488019) (lf 1614019) (lf 15906660517) (lf 3187075)) (node (lf 8191210140077751713934) (lf 745549) (lf 909391) (lf 13087522846))) (node (node (node (lf 11208302727) (lf 138551887888456) (lf 11208302727) (lf 11208302727)) (lf 16040468655) (lf 121510330785989) (lf 3293455)) (node (lf 7674638256168252833928) (lf 1548349) (lf 9298167940976811344076) (lf 3539273)) (node (lf 153933305774088) (lf 13758931077) (lf 1612345848116068390) (lf 9664225296)) (node (lf 319523) (lf 6241755149) (lf 1859795) (lf 1597603))) (node (node (node (lf 40133852274697) (lf 15772418144) (lf 40133852274697) (lf 40133852274697)) (lf 33538661720085) (lf 122060220809366) (lf 3326245)) (node (lf 29138736029701) (lf 139100905971885) (lf 6376054815) (lf 3277149)) (node (lf 120407194820755) (lf 127008023060679) (lf 66527500755017) (lf 10201096216)) (node (lf 3691307015) (lf 5302181903) (lf 16712007864) (lf 16912449571)))) (node (node (node (node (lf 1335431) (lf 126456051843126) (lf 1335431) (lf 1335431)) (lf 1433773) (lf 53331750395921) (lf 1153060608667254972)) (node (lf 112710479093893) (lf 105015777091751) (lf 51133398294557) (lf 3359031)) (node (lf 47832446984199) (lf 105015642808479) (lf 193520556802128) (lf 3441009)) (node (lf 990895282853224588) (lf 12101532530700077006856) (lf 8389501005) (lf 117658213859356))) (node (node (node (lf 13221601413) (lf 1597547) (lf 13221601413) (lf 13221601413)) (lf 11611185293) (lf 1008921229322158224) (lf 3260675)) (node (lf 1187857) (lf 136351858475160) (lf 121510733455517) (lf 3227973)) (node (lf 118208171532423) (lf 1613893) (lf 15906414757) (lf 3359103)) (node (lf 88521357598865) (lf 1794253) (lf 131407143362735) (lf 123155906297886))) (node (node (node (lf 11208417415) (lf 14227955796) (lf 11208417415) (lf 11208417415)) (lf 12819226767) (lf 120960574963908) (lf 3277077)) (node (lf 12013723795) (lf 4094074925) (lf 53332690034775) (lf 3260747)) (node (lf 828750302635278472) (lf 47834058006599) (lf 131407277777063) (lf 117657408552976)) (node (lf 1859747) (lf 14027432077) (lf 1024121) (lf 14228414548))) (node (node (node (lf 110510650499207) (lf 15772467302) (lf 110510650499207) (lf 110510650499207)) (lf 103916265447589) (lf 1794139) (lf 3326247)) (node (lf 46732801187861) (lf 1135011022429913260) (lf 123710025162959) (lf 3375457)) (node (lf 981886983952629915) (lf 118211393151111) (lf 991337) (lf 117657945423896)) (node (lf 56628540137479) (lf 14966989007) (lf 1135045110511911098) (lf 13087703092)))) (node (node (node (node (lf 873787397950718084) (lf 138550679928886) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433763) (lf 6510223377) (lf 25636356158)) (node (lf 918828892453707908) (lf 100617327796375) (lf 68725987057741) (lf 3522871)) (node (lf 100615582834835) (lf 21475344444) (lf 141302345474209) (lf 3539313)) (node (lf 122606352326799) (lf 128106595147913) (lf 16980484301) (lf 15771861020))) (node (node (node (lf 1543577607) (lf 16913031292) (lf 1543577607) (lf 1543577607)) (lf 1433647) (lf 14295916691) (lf 3350935)) (node (lf 114909770817679) (lf 12819341499) (lf 123709890928797) (lf 3227975)) (node (lf 7895918115861830975622) (lf 11953868503918561476612) (lf 129757540286628) (lf 3473791)) (node (lf 123705863938201) (lf 1794243) (lf 1657385143260479568) (lf 136350046027806))) (node (node (node (lf 1122313) (lf 123159664394326) (lf 1122313) (lf 1122313)) (lf 11879694508) (lf 188022797295686) (lf 3408153)) (node (lf 945853788618670227) (lf 8389107757) (lf 6510338135) (lf 3211601)) (node (lf 828750302635278472) (lf 56630687948871) (lf 1071984270166999206) (lf 136349106503696)) (node (lf 10773132750418740527108) (lf 15906611405) (lf 1024053) (lf 15033720928))) (node (node (node (lf 110511187370117) (lf 16644923512) (lf 110511187370117) (lf 110511187370117)) (lf 103366241173668) (lf 16846135515) (lf 3457321)) (node (lf 1237015) (lf 4228341791) (lf 122609976598687) (lf 3490145)) (node (lf 33537050976269) (lf 7896134315035445444742) (lf 15638257865) (lf 15771828248)) (node (lf 127005338427527) (lf 13893165199) (lf 141304224768237) (lf 123157382692916)))) (node (node (node (node (lf 4630585349) (lf 14228676692) (lf 4630585349) (lf 4630585349)) (lf 1925307) (lf 123709085573265) (lf 17249042680)) (node (lf 113809185431687) (lf 855785096552431766) (lf 68725718556701) (lf 3375425)) (node (lf 118208171548823) (lf 2621500) (lf 9445746397716005126304) (lf 3449251)) (node (lf 8191075032088930599054) (lf 8560226109437932765320) (lf 1957999) (lf 10940039198))) (node (node (node (lf 4764917767) (lf 126457259802696) (lf 4764917767) (lf 4764917767)) (lf 7449468943) (lf 8043744303020015894674) (lf 3514795)) (node (lf 7674566190327676371080) (lf 16845889723) (lf 139103053717709) (lf 3408201)) (node (lf 1261021641035644936) (lf 117111478853765) (lf 61029808136231) (lf 9663963152)) (node (lf 1008894837821505680) (lf 6241787981) (lf 202317388120144) (lf 12214255651))) (node (node (node (lf 1677795333) (lf 136353804124246) (lf 1677795333) (lf 1677795333)) (lf 12550856883) (lf 1540282755446259734) (lf 3522841)) (node (lf 46731190509587) (lf 103916399665309) (lf 6510338079) (lf 3424599)) (node (lf 102815008792731) (lf 98531217821735768159698950) (lf 1908841) (lf 10200834072)) (node (lf 810742502000967812) (lf 5436465223) (lf 141303956185273) (lf 1335403))) (node (node (lf 900803498022609030) (lf 1396149973036613654) (lf 14967070875) (lf 3260715)) (node (lf 47830836387863) (lf 516151) (lf 1008928926440472734) (lf 3424615)) (node (lf 103914654638235) (lf 44535120453701) (lf 1925227) (lf 10469269532)) (node (lf 7046733833) (lf 1712209) (lf 141304224653533) (lf 136351522422836))))) (node (node (node (node (node (lf 1335429) (lf 116560447045686) (lf 1335429) (lf 1335429)) (lf 162734700527624) (lf 53331750395977) (lf 1153060609606910140)) (node (lf 95118293082253) (lf 105015777091763) (lf 53332555817045) (lf 3473717)) (node (lf 47832446984211) (lf 4228309039) (lf 193520556818524) (lf 3342701)) (node (lf 990879889489084556) (lf 99135754491495030974873608) (lf 1925347) (lf 13087506460))) (node (node (node (lf 11074084997) (lf 15435874371) (lf 11074084997) (lf 11074084997)) (lf 7315365933) (lf 1008921229322191048) (lf 3195139)) (node (lf 113811198828687) (lf 136901614280857) (lf 139103322218715) (lf 3522881)) (node (lf 118208171532435) (lf 1630403) (lf 15906709701) (lf 3219847)) (node (lf 88521357631641) (lf 12175328519692063703106) (lf 909359) (lf 109961766567966))) (node (node (node (lf 13355786375) (lf 117661971955796) (lf 13355786375) (lf 13355786375)) (lf 12819226791) (lf 120960574963908) (lf 3457297)) (node (lf 1204243) (lf 4094124085) (lf 8265136760400524181660) (lf 3162443)) (node (lf 88520954929289) (lf 14295801989) (lf 13208364209916567142438) (lf 13087408144)) (node (lf 1351843) (lf 14027432133) (lf 1859763) (lf 13422362659))) (node (node (node (lf 4899086345) (lf 136354475212896) (lf 4899086345) (lf 4899086345)) (lf 1387141674136010772) (lf 118211594469526) (lf 3211559)) (node (lf 46730922074117) (lf 139100905971869) (lf 105784551419033653416149022) (lf 3342685)) (node (lf 120409073901723) (lf 118210990497927) (lf 8121032807) (lf 13087473688)) (node (lf 6912663591) (lf 7449862223) (lf 140754200363192) (lf 16912769148)))) (node (node (node (node (lf 1597575) (lf 12214689846) (lf 1597575) (lf 1597575)) (lf 1417379) (lf 6510223433) (lf 7449862207)) (node (lf 112711552966797) (lf 105015777091735) (lf 53332555767885) (lf 3424567)) (node (lf 84022336846697872777953286) (lf 105015844192430) (lf 123710025212065) (lf 3457393)) (node (lf 1302559) (lf 114912455614661) (lf 8389500973) (lf 123155772080156))) (node (node (node (lf 13221798021) (lf 16643981379) (lf 13221798021) (lf 13221798021)) (lf 15906218149) (lf 1008921229187940496) (lf 3293443)) (node (lf 1225023080250851336) (lf 136351858458776) (lf 139103053766813) (lf 3293509)) (node (lf 118209782210711) (lf 46734412161093) (lf 129757943185604) (lf 3383707)) (node (lf 123705863954585) (lf 1695939) (lf 131407344877774) (lf 126454441230366))) (node (node (node (lf 13355901063) (lf 15772319828) (lf 13355901063) (lf 13355901063)) (lf 16040583343) (lf 14765695172) (lf 3211543)) (node (lf 14161207443) (lf 4094074909) (lf 6510338139) (lf 3293515)) (node (lf 87971199107208) (lf 56630687899719) (lf 128108608413863) (lf 123154966773776)) (node (lf 1351717) (lf 14832738501) (lf 991317) (lf 14362001443))) (node (node (node (lf 110511187370119) (lf 136354877866086) (lf 110511187370119) (lf 110511187370119)) (lf 846777897163571364) (lf 6376104027) (lf 3375401)) (node (lf 83417800140907063963435012) (lf 1135011022429847708) (lf 123710025162911) (lf 3408225)) (node (lf 981886983818403986) (lf 127007486173319) (lf 860233) (lf 123155503644696)) (node (lf 88859811120685952352403462) (lf 16040730831) (lf 2072701) (lf 109963242962996)))) (node (node (node (node (lf 1089541) (lf 13422362691) (lf 1089541) (lf 1089541)) (lf 1532079) (lf 101553310987325458780586000) (lf 210014103650366)) (node (lf 1171471) (lf 855785096552530086) (lf 53332555702301) (lf 3391803)) (node (lf 118207768879251) (lf 21475344444) (lf 1153045214564942032) (lf 3252619)) (node (lf 122608365609119) (lf 128107132035209) (lf 16980484269) (lf 136349911810076))) (node (node (node (lf 2617319431) (lf 116561655005256) (lf 2617319431) (lf 2617319431)) (lf 4228243495) (lf 14698602707) (lf 3416479)) (node (lf 114908697043081) (lf 12685107355) (lf 139103322218701) (lf 3293511)) (node (lf 7896026205551422750854) (lf 117111747322053) (lf 129757942939812) (lf 3506559)) (node (lf 123705863938193) (lf 1925339) (lf 202317522370664) (lf 138549069316126))) (node (node (node (lf 1677795335) (lf 126458199326806) (lf 1677795335) (lf 1677795335)) (lf 12282405043) (lf 188022797295638) (lf 3424537)) (node (lf 15944596496403) (lf 8389107741) (lf 53332690001951) (lf 3375445)) (node (lf 101165808427144) (lf 56630687883271) (lf 1044962122311188646) (lf 138548129792016)) (node (lf 12148121765) (lf 15906480269) (lf 696373) (lf 15435874339))) (node (node (node (lf 110511187435657) (lf 16912449643) (lf 110511187435657) (lf 110511187435657)) (lf 103366442524836) (lf 14832853147) (lf 3506473)) (node (lf 30238247673875) (lf 516155) (lf 1008928926708973774) (lf 3514795)) (node (lf 51129237020685) (lf 8486430125394151096454) (lf 136904835915977) (lf 136349643374616)) (node (lf 127005875298439) (lf 16040845519) (lf 141304224768221) (lf 126455917625396)))) (node (node (node (node (lf 2483200005) (lf 14362001475) (lf 2483200005) (lf 2483200005)) (lf 1053944579064430754) (lf 123709085556937) (lf 17249042656)) (node (lf 96217938927759) (lf 855784546461073558) (lf 105181121531399715726983196) (lf 3408193)) (node (lf 100615582834823) (lf 1597507) (lf 1153045214564843680) (lf 3473785)) (node (lf 8191210140627843104918) (lf 1044945627757707400) (lf 909415) (lf 98966650126366))) (node (node (node (lf 4765048839) (lf 13422649416) (lf 4765048839) (lf 4765048839)) (lf 11879702695) (lf 1744981) (lf 3547567)) (node (lf 7674638247921714299016) (lf 12550824091) (lf 121510330736797) (lf 3424585)) (node (lf 153933305790484) (lf 13490495621) (lf 1612349146718330950) (lf 10939924496)) (node (lf 1008894837687255184) (lf 7315529805) (lf 2056419) (lf 12215148598))) (node (node (node (lf 40133852209157) (lf 138552827412566) (lf 40133852209157) (lf 40133852209157)) (lf 12282388627) (lf 122609976631495) (lf 3178789)) (node (lf 15944596496389) (lf 139100906021045) (lf 6376087639) (lf 3473751)) (node (lf 120407194837147) (lf 118211393167559) (lf 8121032807) (lf 10939990040)) (node (lf 1368103) (lf 6376005711) (lf 17181909224) (lf 1925283))) (node (node (lf 900803498022609028) (lf 170428463505446) (lf 14698569883) (lf 3309867)) (node (lf 30238247673863) (lf 4228243487) (lf 1004422578034032798) (lf 3457383)) (node (lf 121506840682651) (lf 44535120453641) (lf 893035) (lf 10940022812)) (node (lf 162730271342600) (lf 53331750412361) (lf 141304224653501) (lf 138550545711156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x115243ec2fb062d 0x13341d3487f869e 0x220628685070816 0x195c441c71d0de1) (w 0x221e12b8298910b 0x612444c3090c29 0xfea445c22b045a 0x5c427881a3009e)) (q (w 0x223610b8241048a 0x223e03780750029 0x194c32086db08b5 0x135c22d48918286) (w 0x225639786da9127 0x1bfc2a248978d76 0x1a3244cc6df0c76 0x2276329889b8e5e))) (q (q (w 0x1374444489f8502 0x228e39587289143 0x4fa452c5c70aa9 0x167c30948a78206) (w 0x63415b81709153 0x225432948ab830e 0x1852457c457115b 0x22c636e86390e66)) (q (w 0x22ce27884eb0771 0x181445ac5c10891 0x22e60858280916f 0x5245dc72f0e59) (w 0x116245ec1130232 0x22c422b48bf8216 0x230e08584e51183 0x2316276835f08d1)))) (q (q (q (w 0x224a463c33d0895 0x1cbc36b489381fa 0x232622a84430db6 0x1b22465c72b0d3d) (w 0x1cbc37648cd8e4e 0x142c468c72d119f 0x23562af85ba91a7 0x235e37f87110dbd)) (q (w 0x1bbc46cc72b0db1 0x1da42bc87768ddf 0x233e46786da91b7 0x1bdc37a48dd88aa) (w 0x142c470c6a511bf 0x1422472c31911c7 0x119a473c73711be 0x13bc23248e986ca))) (q (q (w 0x23b619b844691d7 0x1852477c36708d1 0x1cbc34e48f185fa 0x43e327810e91e7) (w 0x9fc47ac89b0d39 0xcdc22748f78636 0x23ee0d3819c91f3 0x1bec47ec72f0e15)) (q (w 0x24062e1860691ff 0x142a481c8f50635 0x1bac36749058dda 0x241e10583a70cfe) (w 0x1152484c25b04e1 0xd9c00a43e587ca 0x82c31a86809217 0x243621884488d03))))) (q (q (q (q (w 0xc6a487c2e70c11 0x1304224491185e2 0x12b425f83b89227 0x245e470831a922b) (w 0xf1c1d049198a16 0x1cac342491b873e 0x1f8c4188014923b 0x247e12f80149063)) (q (w 0x1cb2490c2e704e1 0x248e18d88f391e6 0x119a485c3271215 0x69c3d649258b92) (w 0x1c7438d4927836a 0x53a494c6a10e37 0x13bc234492b836a 0x24be39786fa925b))) (q (q (w 0x120a498c5c90535 0x12bc1dc49338bd2 0x24de33f820a926b 0x243a396c8fd0e59) (w 0xf3c1dc48fd8976 0x58c241493988e2 0x1bec29f41638876 0x23cc454493b8c82)) (q (w 0x48408b8014927b 0x1e743d28014927f 0x47409081170f4b 0x208445e87aa9283) (w 0x248245ec9410fa2 0xd8441c492184ae 0x23d418b494186d6 0x25161a380149287)))) (q (q (q (w 0xee248ac9150891 0x112c227843307aa 0x251e42d833b0a5e 0xbbc1d1802704e9) (w 0xcdc22784bd0792 0x10cc21a83b9002a 0x11d42e549498b92 0xcdc00a83b904b6)) (q (w 0x25242258449067a 0x23e625f88f89293 0x252e48a84330772 0xcdc1d183c9089d) (w 0x10cc21a83b9111e 0x253619d844a911f 0x53a447c327111e 0xbf447b494f80ee))) (q (q (w 0x254e1a3844a92a3 0x24541a184750991 0x9842e5844b0892 0x112249fc117127e) (w 0x17b249cc44b1272 0x255610c821708f6 0xc9c09389530029 0x23d413e49578862)) (q (w 0x10c449c846484fb 0x1dac15387f092b3 0x1d84151876292b7 0xa9415387e892bb) (w 0x85c49f495d92ba 0xa9440881f912b2 0x1de249fc4310392 0x140449f895f8baa)))))) (q (q (q (q (q (w 0x172a49fc95d04c6 0x45c22482610bee 0x111a4b0c43112b2 0xbf413f49638682) (w 0x259e34e831692cb 0xbf44b4c94304fd 0x25b62c5853092d7 0x1ca24b7c2cf12d5)) (q (w 0x1cac33847299196 0x1c7435046718d0a 0x11f427b48cb8ce6 0x25c60d1819b07e2) (w 0x25ce2e585f70891 0x1a5422e863f0dc5 0x7241b0888e92eb 0xcec299488f8a9e))) (q (q (w 0x25e621983b892ef 0xcdc4bdc4bd089d 0x85c4a5894892fb 0x257a4a4c1f9041a) (w 0xa8c4a4497d92fa 0x1d824a4c5e50392 0x10cc4a6497d92fa 0xd844a4897d0772)) (q (w 0x15442a78051064e 0x1a7418e497d8eea 0x1b6c4c0c64112ff 0x1d8a4c1c4d508aa) (w 0xd2c4c1498592d6 0x73c34282669307 0xb3c4c149878c6e 0x10c423a84489307)))) (q (q (q (w 0x172c14482a89313 0xdac21883b91312 0x154419389830eda 0x1d842a785e50eea) (w 0xb3c0ef89849307 0x24fc25e8962930b 0xea42f2898504f2 0x260c1d483750862)) (q (w 0x25f42a88051064e 0x25b249fc7610a9e 0x25b610085bd039e 0x8024c1c95f0ec1) (w 0x10c448a4985839e 0x262e028832706ea 0x153c4c6c2a90bc9 0x1aec1968382931f))) (q (q (w 0x103c2b78641089e 0x130426a84550db6 0x1db43b4834b1306 0x24fc3ac898b06d6) (w 0x115249fc77512fa 0x9fc349863d0dc2 0xc724bec2fd09aa 0x77c4a8498385ae)) (q (w 0x264e38e86dc9323 0x265e22a89958e66 0x24fc131899112b9 0xc7249fc54f0bca) (w 0x6a43ac8991859e 0xc0c18d49998346 0x26664cc875b1337 0x267632086db08a9))))) (q (q (q (q (w 0x18ec339870f12d9 0x267e35086a30c72 0x1bc44d0c71d0d7d 0x142c4d2c38b1347) (w 0x1a3a4d4c067134f 0x9fc347c7330e3a 0x19c39d49ab8c2a 0x26be38b8628935b)) (q (w 0x166a4d8c0010cf6 0x26ce2978533045e 0x19ca4dac2e5043d 0x26e638689b78e3a) (w 0x9c44dac2df1369 0x44d786ca9377 0x237c28549af874e 0x26fe1a389b2937b))) (q (q (w 0x11524e0c25704e5 0x162c29749c389aa 0x1cac35e49c5865a 0x174c3bc46bd8db2) (w 0x24124e3c76b0db3 0x1154482c6db0c82 0x27261a584d5081e 0x95c3b0899f1331)) (q (w 0xa4e0ef8293052a 0x1d8a14ac69d0635 0x153c0ef829312a2 0x1d62149c40f0aa2) (w 0x1214249848302be 0x1d6c31c86f10a1a 0x26a41c584dd0d7e 0xd2c149873b00ce)))) (q (q (q (w 0x172c207893f0ed6 0xdac1dc84370bd2 0x27243b683270eea 0x12bc24142938aa2) (w 0x15bc149499982be 0xe0c4e285bc8527 0x18ec35f870f0ade 0xd2c37886f30c72)) (q (w 0x18ee20785510a9e 0xcb44cfc5950a5d 0x271617e831a9353 0x18f4386867712d9) (w 0xe0c35f86c30c72 0x1654298496d8ade 0x77c1a5896c9397 0xa4c4d485510a9e))) (q (q (w 0xa4e20785510a9e 0x14ba4b6c1a90345 0x109c1e389a98796 0xb84174821e939b) (w 0xba6261893485c3 0x24d617482e10319 0xee400a85e902c5 0xba449a8089010a)) (q (w 0x124c31d850c85d3 0x6a4174463b881e 0x2ac31d875905d3 0xc9c14982490152) (w 0x1dac3ba80510392 0x27243b6836b127e 0xa4e46886148157 0x18ee18184dd1231))))))) (q (q (q (q (q (q (w 0x68c0ce82bb061d 0x18ce31a86329393 0x87a31ac25b01a9 0x9cc138830b0456) (w 0x172a4e7c257110e 0x137447349d184ba 0x2ac36c49d39142 0x1b82055c93f0ed6)) (q (w 0x24fc4e346d98dee 0x275e26a850693ab 0xd2c4be49d98eda 0x2776178861493b7) (w 0xc0c14c81250eb5 0x277e12f861505e2 0x277c4f0c5d712b9 0x115436e86390e66))) (q (q (w 0x11fc2e549df8ec6 0xac2fa83b90316 0xcfc299852f0b2a 0x1d8c3ba83270512) (w 0x279612e821e93c7 0x277c00a89e30bc9 0x276c3b181f305c2 0x276424284930eb2)) (q (w 0x115436d86410dda 0x72419389d509aa 0x15442a7805103be 0xd943b683610eea) (w 0x24fc3b580ab0ed2 0xbf44d540ab8696 0x132c2eb85e512ba 0x1dac2a781df0156)))) (q (q (q (w 0x17a42e540ab927e 0x11e627b8479127f 0x177a27bc5d30ed5 0x2ae05589d58a9e) (w 0x276626e83091355 0x276e28388e1062d 0x143246ec8dd0a0d 0x17543f849df881e)) (q (w 0x18f4370845893c7 0xa0a4f3c2850d26 0x1b86370863d0d26 0x8124f4c23f03f1) (w 0xe2c361863d0cee 0x27b62b7840f13d7 0x1bdc36149ef80d2 0x19724f9c67713e3))) (q (q (w 0x27d60a2865d8c7e 0x142a4fbc0f50285 0x38c3c049f9882a 0x18ac314800093f7) (w 0x110c35e83848c53 0x1af60ae819e8c57 0x7724fec0630285 0xcb429949ff805e)) (q (w 0x7cc4f282989403 0x95c13749e58392 0x1434441867284df 0x19e631f86788ce7) (w 0x184a34ac63f0d29 0x15bc1c5488385e2 0x28160348a03881e 0x82a31fc63f0d15))))) (q (q (q (q (w 0x75c137468b9362 0x281e15189c09363 0x7fa504c9a30a19 0x1d2403184150ce6) (w 0x73c500467393de 0x282e20783829403 0xe2233dc67b0415 0x1b2c1d34a0d80d2)) (q (w 0xb8c16e821e8d97 0x1c3e388870e941f 0x14342de8a118de6 0x103c5048a029427) (w 0x1a1439586549413 0x27bc2eb87ee942b 0xd2c0ef83650546 0x25444024a178156))) (q (q (w 0xd9450b834b13de 0x1e2250bc0ab03be 0x9c03d4a1981c6 0x287611582709437) (w 0x285e2a78a170bc9 0x287e320868d12c9 0x1964360c7110d81 0x27ee07489fa9443)) (q (w 0x512511c0d104c1 0x153c2f24a259442 0x28a64d1850a944f 0x28ae20784150e91) (w 0x9ba516c0850319 0x1a8418d4a2f8546 0x28ce1a589ee9463 0x28945014a3583be)))) (q (q (q (w 0x22142864a2580d2 0xa8c4434a37828a 0x28ee2cb85309473 0x18aa51ec0fb0509) (w 0x22740a1462b81c6 0x195251fc285113b 0x188c0004a4191b2 0x175c3ff46238c4a)) (q (w 0x29161848a3c9487 0x28d61b28a351089 0x1b6c32086530285 0x1b8422c4a4788b2) (w 0x2054524c1030dc3 0x9c2525c1df0696 0x293612b82a3141e 0x153c527c2a30bc9))) (q (q (w 0x217c0558a4b14a3 0x1c4433a4a4b942e 0x1162529c6590ceb 0x295608188a7115a) (w 0x290a52bc1cf0a65 0x124c2834a4b9496 0x296e07a845a94b3 0x2932525c5d31495)) (q (w 0x50a526c1c903e6 0x57c1dc4a5d81fe 0x24d60d4893494bf 0x1a8432bc71d0cad) (w 0xc6c531c13f14c3 0x21448f847894cb 0x1e043a0893505d2 0x124c20a83610f3e)))))) (q (q (q (q (q (w 0x141c28587ef0606 0x1a7437689ef0636 0x1fa436d81f30c82 0x1fec4be84d51386) (w 0x14041a583270fe6 0x154402881df0392 0xc741628270923f 0x270c36d86410d3a)) (q (w 0x24d61a582570546 0x27da533c97d0f05 0x6a4061897100aa 0x142c1fe84150e86) (w 0x1b6c32086530dda 0x13544be89c30f42 0x266a534c5010696 0x1b6c3208a6b8d3a))) (q (q (w 0x91c11f8a691126 0x24d453381f90492 0x1440ef81c90696 0x285c52585d7123e) (w 0x135446e48938156 0xd2c4498493126b 0x175c528891e9127 0x29460558a4b142e)) (q (w 0x77c52889651011 0x29463468a171126 0x1b1c31286ab0665 0x133c2058333874e) (w 0x143400e838109b2 0x1bb40a284430a0e 0x294432086530dae 0x207c055849301c6)))) (q (q (q (w 0x7650b889310b2 0x2934312c9511011 0x224c42d801d0f1a 0x292c0ef85d7123e) (w 0x27a200ec0ab142e 0x124c3c146d78392 0x1e9c4b687889127 0xc6c18e8303059e)) (q (w 0xfd41b083f10e92 0x39402f8144923f 0x103c5148a0292db 0x285e4f7883893d3) (w 0x28a632086db1385 0x270a525c34b0dda 0xba43c54a518696 0xc7418182cf0f52))) (q (q (w 0x1b6c320869d0636 0x142c20a874b14a2 0x211c23c84d51496 0x27bc41b836506c2) (w 0x1fc415481f30512 0x724280834b064e 0x213c2a8805103be 0x20da174c0ab003a)) (q (w 0x11e64f7884706ca 0xba4151880712fa 0x7405581df0696 0x285a174c54f0bca) (w 0x292e26a81df0696 0x12ac130821d0771 0x25cc22483cf019a 0xdac21884650896))))) (q (q (q (q (w 0x25ce2a881c9064e 0x25cc5258361128d 0x132c2a8854f064e 0x251c41c497389aa) (w 0xd2c19389ef1282 0x25062a8854f03be 0x25044a3c43108c9 0x25062a785e50522)) (q (w 0x25ce26584d512e6 0x142c1788415123d 0x28a434e86ed0636 0xdd41a589ef0fde) (w 0xee248fc32708a2 0x16242f485f712c6 0x285c1f8845f0b96 0xd2c193891f1282))) (q (q (w 0x25cc2a8805103be 0xa4405589d505d2 0x117e2a785e50512 0x17a42fb88ed0771) (w 0x14ba48fc9790b96 0xcec4bd891f0b06 0x1794144845f06c2 0xba42a8854f064e)) (q (w 0x252222fc98f13aa 0x153c028832706c2 0x12ac1dc491f8aa2 0x10c42258449079e) (w 0x24d24a0c32706ea 0x25261a58a17090a 0x112422784351289 0xc9c0e480511292)))) (q (q (q (w 0x95c4dd494583be 0x25124a4c1c903f2 0x14448f894106d6 0xba605582e908be) (w 0x8644a0ca4f03f1 0x153c02881c905d2 0x1ccc47842e988be 0x116c22fc6dd0c72)) (q (w 0xd1c299463989aa 0x251612d80150dbb 0x11624b1c1db0029 0x40c4c086db8db6) (w 0x2ac0ef834b142e 0x25ce10c891f058a 0x77c4b98a331009 0x86448f81f30156))) (q (q (w 0x10c448a82ee92e7 0xba4193897306d6 0x245610c8217041a 0x172c12d89570265) (w 0x11941e783b908ea 0x10c449c84490896 0x724028855106d6 0x24e610c81f3064e)) (q (w 0x10d413a802f0029 0x144224844f0b92 0x255e48a83270392 0x9c413b825b12c5) (w 0x2516134894492c7 0x19cc0618181017d 0x251413a81cf1436 0x255c24284c912c6)))))))) (q (q (q (q (q (q (q (w 0x15442a781df0696 0x140417481c90156 0xea448a823f0492 0x24e41ba83eb0762) (w 0x14410c891f064e 0x19ce53081428303 0x6044a04915863a 0x6062a780510392)) (q (w 0x275a48fc0f508b1 0xc74352863d0dea 0x24e624c82d70c7b 0x250611882b905dd) (w 0x77c1a5893908f1 0x740c088530156 0xf7c440447985d2 0x1904376850d0a0e))) (q (q (w 0x82a440c1030db6 0x19fc18e82d50596 0x1b3c32086310d3a 0x211c08188810db6) (w 0xd2c4f7883706ca 0x77c426881b0f96 0x2ac174801d10a6 0x6240448a5e8c63)) (q (w 0x1ea43a581a9031a 0xc7403182fb058a 0x194c34e81430636 0x211c08186db0c82) (w 0x27bc41b836506c2 0x7e411a8631090a 0x11e43c58a4d100e 0x77c0e4834b064e)))) (q (q (q (w 0x60442780ab00a2 0x214c4f18181803a 0x51200ec01d05d2 0x175440a447981ca) (w 0x190607a89708c63 0xdd233fc15b0311 0x1b6e02883271296 0x262a440c1a90e85)) (q (w 0x18c236dc6db06ca 0x132c232494585d2 0x255e4f788449297 0x258e1748a350155) (w 0x17544b18a4910bd 0xba405581df0696 0x241422d4945928a 0x258e5108142920b))) (q (q (w 0x255a4b9c347089d 0x2ac0ef834b06c2 0x261c4bb495785d2 0xb3c070831d0d3e) (w 0x255c36d83750f32 0x15442a78051064e 0xba443c80ab003a 0x99c1a08a5692af)) (q (w 0x19541dc86370d0a 0x3842e581451312 0x1a43cc8289059e 0x10c442286db0bca) (w 0x21e44ab836506d6 0xba42a8854f064e 0x18de0558945003a 0x97c2e546858baa))))) (q (q (q (q (w 0x56c06a4945886a 0x1a144f787ee92af 0x604055834b03be 0x1be2342c3610157) (w 0x1a9418e497993ea 0x141c37ac6f50dee 0x1b6c49c878092f7 0x1a140c087f30ff6)) (q (w 0x175400e80ab06ca 0x7431b87fe803b 0x258200ec2e90302 0x85c4be87f306d6) (w 0xa9c3ff87fb03f2 0x17942ef82a512ba 0xc9c1a581c903be 0x4e42a8854f00a2))) (q (q (w 0x22421340ab803a 0x6060d980bb0186 0x124c18d88e10a19 0x19c3a081810f02) (w 0x1fbc20789ed00aa 0xbf43f9836506d6 0x1b5c0fc824912fa 0xa944ae82a712b6)) (q (w 0x1441a581c903be 0x2ac00e81390a02 0x2412055c54f0bca 0x175c4294181881e) (w 0x741528a2685d3 0x1a1615285e48c6f 0x16544e589ff0a5d 0x7741a485328db7)))) (q (q (q (w 0x17a42e58261000a 0xee249cc6db0772 0x1b6e36d8939086e 0x1a3449cc72f0cdd) (w 0x8644b086da8d1b 0x177c0fc820d042e 0x14419381c906d6 0x98c00e85510a9e)) (q (w 0x23922a8c6370156 0x299c3d082cf0606 0x1d0c06181b3035a 0x27b4207805500ce) (w 0x189426a897d100a 0x8fc1fa83eb0696 0x740e481df03f2 0x15441ba86370156))) (q (q (w 0x230a2a8c051064e 0x175c40346258612 0x175c42346db92fa 0x223c1b280ab1187) (w 0x72431b81f90432 0x6224adc01d00a2 0x1b6c4ad496182be 0x7e410c888f0696)) (q (w 0x18dc2a880510392 0x2ae0ef801d0156 0x177c05585010c3d 0x6b40aa40ab8a9e) (w 0xc0c30a455180ee 0x1b6e2ea80aa8c6f 0x223e193836b12b1 0x256616082bf0b95)))))) (q (q (q (q (q (w 0x1ba24adc5d3100d 0xbb2374c3a7119a 0x1bd428642ed856e 0x233615385e48deb) (w 0x257408e89d90f3d 0x174c3f885e5111e 0x153c0ef88cd0ff6 0x1b6c055801d0272)) (q (w 0x223e0d680c28157 0x1fca4c0c5d30fe1 0x77c4ae82a712fa 0x1b6c00e81390696) (w 0x762a785e50156 0x2ae308872d0b6d 0xc6a36dc4d511e1 0x175c424427d84fa))) (q (q (w 0x67c1fa8a5e930f 0x22ce19388b30346 0x262e29983d10a61 0x14624c7c9f30711) (w 0x26ee25a83f107d6 0x8124eac0e314a9 0x298c18e49d99372 0x27d6218844a93df)) (q (w 0xa6231bc4e50c6d 0x28f24ffc2a50236 0x227617e80fb113a 0x15bc1028a530289) (w 0x1a41024a1780d2 0x1e0a513c56f1443 0x167c3084a2981c6 0x28d639685ba9467)))) (q (q (q (w 0x1c743994a3d8c22 0x83410883109493 0x15cc29185569497 0x295e2768462949b) (w 0x118a52fc25704e1 0x119a531c43709d2 0x1d22533c1290872 0x1c02534c06900c6)) (q (w 0x15e42f24a6d8dee 0x151c46b845894df 0x1b0e53686c291af 0x29b602780510535) (w 0x632538c3f30b61 0x23fc29f4a73845a 0x225c1c44a758b6e 0x29e6291855494ef))) (q (q (w 0x1c3253dc5770bc9 0x91c0fd4a7d8e3a 0x29fe2e489310532 0xc1418384df120d) (w 0x18441ef83bf0b1e 0x1ccc2dd85b70c26 0x1bf4397871d0e16 0x167c0f385470df6)) (q (w 0x2a0e38585ba9503 0x9ca542c04502a9 0x2222543c157004e 0x1ccc30c488989ca) (w 0x1bf230cc6fd0e3a 0x1c4437f4a499492 0x2a26277851e8dff 0x2a2e27484a90a35))))) (q (q (q (q (w 0x55a37dc9390df5 0xd2c2ad493980ea 0x217c27287b6951b 0x2a462b985e4951f) (w 0x16f435fca7d0d7d 0x29f60338413071a 0x1c62549c1f3052d 0xd2c2a24a95912a)) (q (w 0x2a5654a8456952f 0x115a54cc15d0585 0x9c13b4995932a 0x2a762ce85529537) (w 0x20f254fc15d0311 0x214a550c5710ace 0x2a962e68aa38b9e 0x212a553c60710f1))) (q (q (w 0x26544444aa98b3e 0x2aae02385569113 0xe32556c4cb0345 0x171c1394aaf8826) (w 0x18ce31980009563 0x68a559c1f70535 0x26c0614ab5813e 0x2ae615a8310956f)) (q (w 0x9ca55dc21705dd 0x92c14b4abd83b6 0x221c123829a957f 0x23cc30b4ac184ae) (w 0x2b162cf83191587 0x167c2dd86bf0715 0x2b0455c4ac78826 0xda41d04ab9910e)))) (q (q (q (w 0x287650e82729593 0x2b2e39b86d908b9 0x2b1627283031589 0x2b360ef82f10539) (w 0x55a567c59f0b6d 0x1aa43534ad18a2a 0x1ce4569c3190d4f 0xa7412481a295ab)) (q (w 0xac0c64ad7861a 0x13944ca863695b3 0x2b76114825495b7 0x9c456089cf1571) (w 0x8bc3064ab984ae 0x2b8605083fa95bf 0x235e2cf834f11ad 0x151a571c04d052d))) (q (q (w 0x2b961a7859f0c32 0x112237ec71d0df9 0xd2c54e471d8966 0x2b9e2918552953b) (w 0x542574c0290895 0x149c3024aeb8236 0x2bbe494831a95db 0x2bc640a82d70f05)) (q (w 0x2bce43882d70f21 0x2bd642282d70f11 0x248a57bc6a70635 0x205257cc6370606) (w 0x14d257dc7b70216 0x4da57ec6050b7e 0x98209bc25704b6 0x16242f642618396))))))) (q (q (q (q (q (q (w 0x16be2c285ae8bdb 0xdca1bcc32706f1 0xc9c1bb4373864e 0xdd6193837486ef) (w 0xd2221ec3290879 0x7240fc4349864a 0x7ee0e481fa83f3 0x166a2d8c5850b61)) (q (w 0x71c0ee459b8b06 0x288e15f8a2283bb 0x29c24a0c5fb1281 0x15fc2c94a718b0a) (w 0x7be0e281ee8b27 0xd6219ac3210669 0xc8c1ae43598646 0xd6e191835a86bb))) (q (q (w 0x297a0eac1c303a9 0x6ac4594a5f8546 0xf9627183e49167 0x235a572c56115c9) (w 0x90c44648d78ac2 0x223656089ce8487 0x2a024e7c561158d 0x18bc0004a818ac6)) (q (w 0x189e31380008c5f 0x82a000c62d0001 0x1a5c159420b8cfa 0x18b636383a68567) (w 0xe9a33ec6c9074d 0x1b3c1d346978d9a 0xe9e36883a68d8f 0xfa639786d307d1)))) (q (q (q (w 0x191a159c72b0565 0x1bdc32d46478e22 0x192635486488cb7 0x189a316c7250c59) (w 0x1c9c33e46278e4e 0x198638b86608cfb 0x1ab2334c7170cd1 0x1c5c35a46a98e2e)) (q (w 0x638480008d5b 0x1a5a105c7090415 0x1bac32146978e12 0x191637586448c87) (w 0x1ada357c6eb0d5d 0x1bac31746b58dd6 0x1ade37586c68c5f 0x19b2332c69b0cc9))) (q (q (w 0xebc00a466d8d36 0xca61948014875f 0x52192c3250029 0x20b400a469b8f82) (w 0xc7e18f80148d8f 0x52193c3270029 0xeac00a432b8656 0xed61da80148757)) (q (w 0x52364c8190029 0x20d400a46cd903a 0x1b4641080148d9f 0x52369c8030029) (w 0x1d9c00a46eb9052 0x1c2641280148def 0x52388c7ed0029 0x1e1c00a47178e8e))))) (q (q (q (q (w 0x4e00983b8802b 0xee2392c7c50771 0x3c1dc40098012 0xee63ef8724801f) (w 0x1a6a392c1cb1445 0x1f74363469b8382 0xc7e3e1831e8d8f 0x1b22195c1cd0655)) (q (w 0x1f3436646c98f92 0x1b3e3f386ce8d9b 0x1b4a368c7d10da1 0x1f6437546d38f7e) (w 0x1bde3af86f68dd7 0x1c42384c7d50e11 0x1cfc38b47118f76 0x563bf80148e2f))) (q (q (w 0x29f2393c9e50539 0x2c121472b8ade 0xbec4a188b88487 0x10d419e83288e5f) (w 0x1cfe2598449089e 0x1d1e16782d10f31 0x2400780131061 0x454192476790ea)) (q (w 0x4544184787823e 0xbec45c47c1823e 0x1f7e34a82808f8b 0xd3c3fb47ed8e72) (w 0x167c3fb48038fde 0xb4416b87809033 0x208621a8324903b 0x1cba412c44f0892)))) (q (q (q (w 0x454388472f859e 0x26e42de4829823e 0x18c20a8207105b 0x250e07a8466906b) (w 0xe324dcc2c50639 0x290422149e5881e 0x38c520c1451447 0x132c2354a7d8926)) (q (w 0x78c0f4868a958f 0x2bfe2ce85b68d17 0x77c1004b018b16 0x2c1607b86289607) (w 0x167c583c1e70a81 0x2c2e26786149613 0x2c36201840b074d 0x119a587c5c30c15))) (q (q (w 0x37c0a24b118b82 0x50c13d82049627 0x16ec307850a84f7 0x15fc2c085b6962b) (w 0x7140e18200962f 0x13cc21b89989633 0x49c06a49998bd2 0x2c6e0ad825b0872)) (q (w 0x9ee33c865d04f5 0x2c5637c87151629 0x194608880010ca1 0x1c1635b87050b25) (w 0x2c2c58ec8d10a0d 0xa0258fc487099e 0x19d438f4b2181ee 0x2c9626785069647)))))) (q (q (q (q (q (w 0x7bc1004b27890e 0x2cae0e782749653 0x182256ec24515b9 0x82c34c4b2d8bd6) (w 0x26c0d1420b85b6 0x6000864c85b7 0x252326c48b1649 0x167c2a0469987a6)) (q (w 0x2cbe0f38544964b 0xc2618484dd0c2d 0x1d9a598c4bd11d9 0x266a599c4f509e6) (w 0x35c3174b358d4e 0x2ce62cf853e966f 0x1c8c59dc6a70639 0x7941414b3d8bb6))) (q (q (w 0x21403980c4967f 0x2ade0368ab69683 0x16d25a1c40b0a19 0x2c125a2c57f0b02) (w 0x1a40a14b0581fe 0x2d2607d8280968f 0x18525a5c12d11dd 0x12442864b4d9176)) (q (w 0x2d4627a8468969f 0x2ade5a08ab71061 0xab25a0c2d70f2d 0x2d4e13b827504ae) (w 0x3ca5aac36508c5 0x39c0a240018002 0xf9c29f40f380ba 0x19743914b5787c6)))) (q (q (q (w 0x2d6e034820296b3 0x12825aec3ff0d95 0x18a437280db01ae 0x18225afc6cb0d2e) (w 0x18425b0c2750b86 0xbdc30a4b638b02 0x2d665ac85da96cb 0x11325b3c3650aa5)) (q (w 0x1a41c54b698862 0x2db6064800096d7 0x5125b7c02f0649 0x15c52e4b7180d2) (w 0x19d438f85da94bb 0x2dd6529820696e7 0x27c43904b77828a 0x2dbe0e38b6e96f3))) (q (q (w 0xa7a494c9290bb5 0x136430a4b7b825e 0x112c1e784c896fb 0x2e060ef829e96ff) (w 0x2a625c1c013064d 0x22140a14b858bd6 0x2d4a5c4c507170f 0x3c3684b8b85ce)) (q (w 0x2e3642d80130012 0x268e28589a30719 0x2ada5c7cb4d0d39 0x232c1024ab78352) (w 0x4c42334b918636 0x26942864b9386ce 0x195c3508316934b 0x2e5e45d88f0972b))))) (q (q (q (q (w 0xc6a5ccca610289 0x17ac3054b9b9586 0x2c1e30c8b06973b 0xa025c7cb8f0635) (w 0x10c45aa4b9f9136 0x2e862ce861096ab 0x22825d1c34b08d1 0x1852450ca450d1e)) (q (w 0xa8c2f14a45963a 0x2e961968388963b 0x18525d3c2fd0501 0x1a543814ba989ba) (w 0x136426786b69757 0x136426786ca975b 0x2ec645d8612975f 0x250a5d9c8cb0625))) (q (q (w 0x294c0a149438696 0xc6a5dac20514a7 0x142c37c86a704f6 0x109e1f5842684f7) (w 0x11aa359c6b306b9 0x142a5dbc0f50696 0x2eee0a28bb9910a 0x2ef623585c50aad)) (q (w 0x2e0a5dfc37108cd 0x1a725c1c35f06ce 0x28442844b9f973e 0x2f0e58685ba9783) (w 0x118a5e2c431118d 0xe825e3c35f09ea 0x7e25e4c36700da 0x2f2e2ab85530496)))) (q (q (q (w 0xe625e6c6571461 0xa525e7c3a10052 0x2f4e17e8bd1972e 0x25925eac1e71721) (w 0x79c58487030d2a 0x2f6649e831a97af 0x17b25edcbab0509 0x10e41944bdd88ea)) (q (w 0x141c468861097bf 0x2f86044818c91a3 0x27da549c30d1525 0x2b044da49f78cba) (w 0x2f9630f85e297c7 0x13745f3c3031735 0x150437e86a097d3 0x2fb607d87aa97d7))) (q (q (w 0xa025f7c3ef0b61 0x118a5f8c0fb05f6 0x2d5c2854bf38696 0xd6601f835896af) (w 0x7ae17c81eb04fd 0x2d5c1f083dd0a7d 0xc841c1881687c3 0xf1c3b34b578646)) (q (w 0x2fde15e85ec97eb 0x1c825fcc0cf0879 0x9404a4bfb91be 0x147a5fec0c10186) (w 0x2a25ffc4f10832 0x13ac0cf819d049a 0x167c05540a98762 0x300630d85e2849b))))))))) (q (q (q (q (q (q (q (q (w 0x113a601c36514cd 0xd3c4e74c058966 0x302608e88ea980f 0x2aaa605c58b0a6d) (w 0x1140a94aab808a 0x233c22b4c0d8536 0x2fa607c507119f 0xeb404a8241084e)) (q (w 0x13ec52581bd0622 0x12c12e829d032e 0x2e4c536836d00a2 0x109e218846708ca) (w 0x142a608c12308c9 0x1c40ab4c1397f6 0x305e44a887e982b 0x3066091893108cd))) (q (q (w 0xdda60dc06f0651 0x307e2328c1d87e2 0x552610c43908ce 0x308e03581ad0232) (w 0x1374612c59f0c2d 0x28442864c278606 0x12146074c298b76 0x54402181569857)) (q (w 0x154c00e8554985b 0x30c626b850a985f 0x115a619c30d13fd 0x148c2974c35912a) (w 0x93c55f4c378ae6 0x30e62188466957f 0x293261dc33b089d 0x2b8c51c4c3d83ee)))) (q (q (q (w 0x29242a04ae384ae 0x31060ef829c987f 0x310e2b98523185d 0xfa2622c5730bc1) (w 0x22542d2834d07ca 0xfa619d844687cb 0x1162623c065180d 0x1aec1c54c49912a)) (q (w 0x3136259860c9897 0x2b92627ca490c25 0x30e2572c30309ca 0x71413f4c518262) (w 0x3156081845898a7 0xddc62bc5230b95 0x206c19e844698b3 0x316423f84770bae))) (q (q (w 0x98c39284810762 0x11fc23e8463063e 0x186c2ea883298b7 0x317e2e9881a98bb) (w 0x175c40d4c619066 0x11940658c5a98c7 0x119262dc47d08fe 0x319623e847f0196)) (q (w 0xec419f852306ed 0x17fc11882ee98cf 0x15e413a85df0a6e 0x172c6338c5903b6) (w 0x15742994c598762 0xa0c34886ff0a8a 0x146a633c32303ce 0x127441188330c36))))) (q (q (q (q (w 0xc840348a4114fa 0xcfc6334c6981c6 0x31a440b8365104e 0x206c62c85c704d2) (w 0x57c0b387850892 0x118c07a81330322 0x11fc240880108ca 0x319418f847708fa)) (q (w 0x316c3f582a70eca 0x31662e9883282cf 0x38c2498a23027d 0x316e6008c589447) (w 0x57c3c28a231046 0x59c19081390266 0x32c224881b01ea 0x11fc23b847d08ca))) (q (q (w 0x112462d881a8267 0x2f4a511c47f08ee 0x288c4118c5b89ba 0x4cc3b2811d0f46) (w 0x11f423f880108ca 0x175c3f5413382ce 0x9c412d8b6e82cf 0x312434e4a2384ee)) (q (w 0x40c19182fd0636 0x1394458845c98cb 0x38c249844288bb 0x11dc23f84488887) (w 0x117e26a845e98cf 0x207a634c32318aa 0x15e42ef4c6b98ca 0xc8c2ae8a0a98db)))) (q (q (q (w 0x1e8a637c6c10642 0xa9c175815f0f8a 0x31bc2f04c71856e 0x1b8c36f869518e2) (w 0x205c30486050462 0x270c240847718da 0x17543f545e18646 0x178c638c2a718df)) (q (w 0x31ac3b285e11066 0x17864008133103e 0x6d43d1872f0f09 0xa9c28d87eb035e) (w 0x11f42f085e31046 0x31ac3b2881f08ee 0x31622f0c8010266 0x117c4e14c6b8c36))) (q (q (w 0x1784635882318e7 0x319c40d881f0646 0x310a099c8010266 0x139456545e18b3a) (w 0x2b2e191810b0c6e 0x2962635c32318a9 0x1f7c3714c7589aa 0x96c0ed831e98ef)) (q (w 0x303a63cc27104ee 0x113a63dc10b09ae 0x15ac5054c7d867a 0x206a63fc3210646) (w 0xcec40b4c818b9e 0x11fc2248c809907 0x4ce099882f08ee 0x9d245fc323117d)))))) (q (q (q (q (q (w 0x29c0d14c8583b6 0x32262b685da990f 0x13544584c8b95de 0xbf464548b19386) (w 0x20ca646c8011917 0x1c40a74c8f8b9a 0x324e04688aa9923 0x117264ac4190a31)) (q (w 0x116222ec10b0646 0x2de41c44c978646 0x4c004831e9933 0x20cc259881a9937) (w 0xe2264ec5cd0b9e 0x327e19083230ae2 0x2cba650c22f03b9 0x2de42ed4ca38646))) (q (q (w 0x1a42b88c9f16f3 0x3296296844c993f 0xe7a643c4f1190d 0x13043054ca786ca) (w 0x1c6444a8c549953 0x313c29f4cab903e 0x10c44a94cad8b3e 0x32c61a38c04995f)) (q (w 0xd1c18f4cb3863e 0x121449a881e996b 0x32d4225844f0862 0x32ce1918cb31046) (w 0x241e485950c15 0x15e41d1839f07d6 0x1540348817067e 0x9c4153876514fa)))) (q (q (q (w 0xadc16085d70fd6 0xc84415878502de 0x32d61738c8494fb 0x960c68025029d) (w 0xc7c53e8cb502cd 0x32344178cb31036 0xf2c0044a7d8266 0x59a65ac52109e2)) (q (w 0xadc0b78cb785ce 0x32d665a851a9973 0x32ee0818c7718d5 0x17ac0b881ab1969) (w 0x20ac25d860d0c12 0x1d1265accb90c36 0x147c40b841d0e56 0x32f6278832117fe))) (q (q (w 0x231440b80651481 0x1d140718a55103e 0x6bc0d881910eca 0x12dc2c58009197a) (w 0xb043048607090a 0x32d43c2816f02d6 0x29f4411861b1972 0x20ac1918cb31036)) (q (w 0x20bc09988010642 0x23f2160c31f191a 0x2bdc36248fd8c36 0x103c034838494ab) (w 0xe16190832314aa 0x207c1c28bc7102d 0xe1619182fd126a 0x29f63b282a718f1))))) (q (q (q (q (w 0x12142618009070a 0x208c173882b121e 0x1774298438591fa 0x17f463c8269178f) (w 0x17241c282e70b8e 0x6442324cb38b86 0x2401684f5031a 0x9a42ee85950a66)) (q (w 0x20ac634881f18f2 0xe1447e88230b8e 0xb9c659860b0b92 0x5bc1738a7d0b86) (w 0xb0439282bf02e2 0x323441781331002 0x107428f42bf863e 0xe16456813e8583))) (q (q (w 0x22b623283f108cd 0x1faa1c2c38508b1 0x64c2eb8151054e 0x141c37784428327) (w 0x130c411881b0f0a 0xc8424284b7097a 0x253e0d6894e8ddf 0x24d253ec2a704e1)) (q (w 0x31e62428c698646 0x27543b28a7d02cd 0x1c7440d4a7d8646 0x11743d14a7d94fa) (w 0x34c53e878502b6 0x1832068c2fd01a2 0x13b400984b70b2a 0x186c068881f08ca)))) (q (q (q (w 0x34606580d31056 0x207c23284cb171d 0x34441188b105fa 0x32c069832305fa) (w 0x29f625e890c81a3 0x124c6344cb39036 0x206c63c844898d3 0x5440d7882318d2)) (q (w 0x56c3c280cb01a6 0x32d62bb85de98d3 0x1c742248c791045 0xa9c3f58c6301a6) (w 0x2b2c3d14c6998d2 0x15cc6104c6998d2 0x186c27d4cb9872a 0x5f40a78cb90bbe))) (q (q (w 0x119423383f102b6 0x59a65cc0cb01a6 0x64c0b64cbd854e 0x32cc06580d308ca) (w 0x119c1f880131972 0x20ac634881f08ca 0x34415b80cb01a6 0x1a7c46c84428327)) (q (w 0x23ac41182fd062e 0x32dc190878502da 0xfc40098a7d1036 0x34c415846508ce) (w 0x23ae15b82c50196 0x1fac17389d50f09 0xc5a4eac3230bae 0xb143538c6985fa))))))) (q (q (q (q (q (q (w 0x207c1918c550dc6 0x3440c9876511d6 0x20bc0998801057e 0xf3c22540d1991a) (w 0x2dfc22441338892 0xafe2b48ca28327 0x1faa1e7cb9f062d 0x157441985d5119a)) (q (w 0x2926524853e91d7 0x209a5bfc3231959 0x32ce5bf8cad9522 0x31c44758cb785fa) (w 0x20bc06888eb9066 0x28ca068c801191a 0x2926191859f1492 0x177a638c2fd0c25))) (q (q (w 0xbf457b4cb98ae6 0x205c1b2881e997f 0x26dc1428a270206 0xc6c34e86a11136) (w 0x184c2ce855503be 0x148c5e58cbf0e72 0x2dfc4138cb90bba 0x3443b28cb705fa)) (q (w 0x32364008c8d105e 0x207a65bc4cb17a5 0x15742f24c6b98d6 0x330e17e88a89983) (w 0x113a662ccbf0dc5 0xd946354cc78962 0x209c40b85231796 0x33142ae85630ade)))) (q (q (q (w 0x20040688765191a 0x31ae0d8851e81a3 0x3236231804f08c9 0x282e19083231415) (w 0x3316096836d08d1 0x12dc664c16b001e 0x2592665c00b0976 0x333e34a8ccd83ce)) (q (w 0x1574651cca30e06 0x33464008573104e 0x309c40b8b4b0f45 0x27c430d88231416) (w 0x282e37f87350e02 0x1522669c4311919 0xc8c2cf85631416 0x2dfa2a4c1e70bbe))) (q (q (w 0x152462c4a0b8ac6 0x14fa2a4ccd31036 0x167c17e8b7f8c32 0x152426585630646) (w 0x152666880d11002 0x154c0fa83f70b61 0x10dc0074cd58aae 0x246c233846907da)) (q (w 0x246e022804d0742 0x335e2e28cb71919 0x155c0268cd508d1 0x14ca66dc37119b3) (w 0x335c66c4cdd8692 0x33442a4882706e2 0x119a2a4c0d11002 0xcec62f4cd7809a))))) (q (q (q (q (w 0x337e2cc81dc99b3 0xc8c6394ce18a66 0x2fbe5f783a098e7 0x2934555855303ea) (w 0x338e2bb83690a46 0x33961c4889718a9 0xa9c3b2856f00d2 0x32ca673c3210646)) (q (w 0x205c67385e50aba 0xbf42ea87eb19c6 0x31cc411861b1066 0x338e0d5851a9967) (w 0x3444008cb31971 0x328a2a4c549103e 0x149c2ef4ca38ac2 0x2922659c8b7180a))) (q (q (w 0xbf45054a4989ca 0x1524413880119d3 0x25f60f3897c8a93 0x2de2370c1e70dc1) (w 0x205c63fcc7f0ad6 0x25e04b81a299d7 0x3a676c33b13e9 0x10c45984cef89ea)) (q (w 0x33ce2e7882e99e3 0xdb42354cf58a92 0x17ac240816e99ef 0x14042a4862099f3) (w 0x33f6218891299f7 0x11a423e8cef02d5 0x33be005836719e2 0x323c21881211226)))) (q (q (q (w 0x3446408ceb1056 0x207a67fc549105e 0x200467f8d0198e6 0x340e38c85da99ff) (w 0x34162a48c8f105d 0x1704235836719d5 0x2c2f58171025a 0x2f421b3c82f0902)) (q (w 0xd9e17e83670996 0x3a5e8c4c11901 0x206c27a8b6907a2 0x181415b85cf02e2) (w 0x2c4158bd10c12 0x1bbc3044bd188fa 0x5bc27a82b7001e 0x132c23e8bd102d6))) (q (q (w 0x3322377c00b1056 0x1824303847707aa 0x32025e8c00b1056 0x4b463f881719de) (w 0x20ac5e882b702d2 0x34141b386ef0016 0x200467d8cff0eca 0xd9e0688549105e)) (q (w 0xd9c377ccfd1901 0x34046828549105e 0x13c44e443679002 0xd040208217001e) (w 0x11fc602814f02de 0x12cc005882b0892 0x4641b38823035e 0x1e8c65d876501a2)))))) (q (q (q (q (q (w 0x320440082fd08ba 0x32a25e8c549105e 0xaac39582e70b16 0x1bc03588170e8a) (w 0x1e8c08c8151029e 0x11242e082fd08ba 0xc840da8cf51036 0x12ec400854901a2)) (q (w 0x11761b3882317a2 0x200422e8c650ec9 0x11f4277816a88bb 0x11f423b8cca88fb) (w 0x16540074bd18016 0xadc234860b06da 0x33e40b5816f025a 0x20ac5e8800b08fa))) (q (q (w 0x2c23e8c8c82d7 0x207a0b5c16b08fe 0x1704646447d8dde 0x207c23e816a8ddf) (w 0x20bc1b3882308ba 0x2d2a068c0d10a92 0x344647416b89de 0x1462068c549105e)) (q (w 0x6bc3d14367883e 0xc8c62a88bf0eca 0x11f621a844888bb 0x1526415800f1935) (w 0x253245fc2330b35 0x32742274bd1886a 0x31962e7881b0676 0x176a64dc4e91265)))) (q (q (q (w 0x206c38e84311956 0x20042b583230b9e 0x32766478c65102e 0xe2407a8055029d) (w 0x22544f8845d192e 0x207c2ed87190e42 0xc84191871d0862 0x1d946408c8f0ad6)) (q (w 0x20046328817193a 0x13a4276854888bb 0x13c4275854898cb 0x42c4ba87c4991f) (w 0x325e2e0860492eb 0x32761e383cb088e 0x32742a484331265 0x32ee2bc88cc9957))) (q (q (w 0x23ae28b861b11d5 0x318625884b718c1 0xa9c2f148eb91d6 0x328c65d88169993) (w 0x332e1538a91104e 0x20cc27f8a7d18c5 0x317429081af0baa 0x23ac6308ccb0fd6)) (q (w 0x200227fc3ad0752 0x226c5f848eb938a 0x23ae40088eb0d3a 0x29f625c81ab0a31) (w 0x15cc2aa81df12d5 0x184c413859d0a46 0xc5c34e88bb1152 0x1e8c53e878505ae))))) (q (q (q (q (w 0x186c41982fd11d6 0x20bc65b84ff0eca 0x145a27fc80108ba 0x200465b84ff18c2) (w 0x23ae0818ba689ff 0x2fc622e85df105d 0x2fc2630c4130b75 0x2fc622e882f19a2)) (q (w 0xc8c27589750f45 0x323c3d149758996 0x2b2e632881f1596 0x205a631c2310b35) (w 0x148c4d98ce719b2 0x20cc2b985e51056 0x1fac17e8a0b104e 0x186c40084ff18ba))) (q (q (w 0x317622e882f17e2 0xdac2a4898918bd 0x15cc2918cdb1796 0x207c17e8a0b104e) (w 0x2fc430d883318ba 0x200427f845d105e 0x120c2528c5e9313 0xdac2a484371312)) (q (w 0x317440f8cdb1796 0x282c41385730a46 0x186c41982fd1596 0x34440084ff17e2) (w 0x1e1227fc45d105e 0x1294254881b0c56 0x18ae1908323090a 0x206c4c4c4330891)))) (q (q (q (w 0xff4034862b0ba6 0x12944c4462b89fe 0x144c65e85e29417 0x2fc65058c5e9597) (w 0xafc0ef855b104d 0x1aec33c892f040a 0x15bc03383870d8a 0xfbc1f588170e8a)) (q (w 0x2fc42a48419083a 0xff440083210646 0x29344134bf189fe 0x24bc10282bf03be) (w 0xe1c36286bb0cf2 0x1d142b782bf80ce 0x106420e83eb102e 0xff419083230a92))) (q (q (w 0x18ac2bc8816870f 0x206c2ef8acb0eca 0x171424184a50a26 0xe1c0688bf10b7e) (w 0x200422e882f09fe 0x205c15f8744870f 0x152420c841d07d6 0xc8419184a7057f)) (q (w 0x186c2ef855d07fa 0xc8419182be8c57 0x6e421442bf87fa 0x27542bc87650e8b) (w 0x182421b881b103e 0xec42f484831956 0x1574315851b057e 0x13fc06888010bbe)))))))) (q (q (q (q (q (q (q (w 0x20bc1c388330c36 0x25d42a440d188ba 0x34463283ed103e 0x2d5a068c4ff1002) (w 0x158429f870113e2 0xe1e61b8826857f 0xe1a241c9a10d41 0xf1c1e588171946)) (q (w 0x200427f80d1083e 0x208a068c45d105e 0xe1e40080d118e6 0x2d5a22ec3d5089d) (w 0x103c43f8561112e 0x17bc30f44ff902e 0x293448d8bca8c57 0x207c1b2882b0a46))) (q (q (w 0x23a21c3c3870aee 0x246c2ab48978872 0x246e2bb83651796 0x33a441349758a46) (w 0xafa1c3c801070e 0xafe40b83230b3e 0x22ec2f08c711001 0xafc4138b570d76)) (q (w 0x3444118817081e 0x3d41404801870e 0x205c2b7880093ab 0x15742ed4387870e) (w 0x173c61d881a9003 0x3444118c7f102e 0x205a565c387105e 0x3444118c7f19da)))) (q (q (q (w 0xe625abc387105e 0x31e440f4bf18676 0x346068882316ae 0x118a5abc06f029d) (w 0x3446404c5d86ee 0x20ba068c387105e 0x34456543878ba2 0x2b2e19d8b6881a3)) (q (w 0x119262fc1df0409 0x17142974c65886e 0x14cc650852e98e7 0xe1c3f54c798b8a) (w 0x3441c3c2a1054a 0x113c3018c7298ff 0x1fac12b82710896 0x173c2e888331036))) (q (q (w 0x31ce63f80d10b9a 0x31fc63985e5105d 0x208c26a84fe98e7 0x47c60644ff9802) (w 0x46c52487a2981b 0x10c440f8c0d14fe 0x3443e1844b0b92 0x109c0aa4a49904e)) (q (w 0x29262ae8a48884f 0x2e6a27fc4ff18b1 0xa741788c598b3e 0x132c1f8837700a2) (w 0x48c413846708ca 0x167c5bf4c7f81a2 0xa6423482f10996 0x31fc53f85c914da))))) (q (q (q (q (w 0x206c27f881f0246 0x2a442bc88271492 0x157406887c30646 0x2f8c1384a4998e6) (w 0x174441987eb04ae 0x34441587c30b9a 0x2af25bfca49105e 0x17443f58be384ae)) (q (w 0x47c08a831f01a2 0x292441780d116fe 0x2446488829e9493 0xe1e06883871491) (w 0x54a524c4b3088d 0x6e403c4b7f8052 0x299c0a981510722 0xe1c0918b7f063e))) (q (q (w 0x11c60c4c7381a2 0x1e8a213c427008a 0x6bc45d881f0c6e 0xe240c986bb18e6) (w 0x35402a847702fe 0x10d40a981510892 0xc84191831f04be 0xcec40b834701a2)) (q (w 0xbc457b417f870e 0xe2414e86c50f47 0xc8c0a98055008a 0x17bc0bf80d10642) (w 0x5fe1c3833b102e 0x3440bf82a118dd 0x15ac342882e82ff 0x205c0bf80d10aba)))) (q (q (q (w 0x2ae20bfc3870676 0x1f0c2e887eb0542 0x152260cc0d11056 0x112409983f10956) (w 0x20cc218846508ce 0x1514656454982fe 0xc8c4e186df0dfe 0x1b7e0ef80d1054a)) (q (w 0x208c36f8549103d 0xa940bf88331802 0x15260688c19105e 0x207c4e18ad30dc5) (w 0x1fac18f82cf084e 0xbc412b825f0f0a 0x24c414e829b1226 0x30045bf88230a92))) (q (q (w 0xc8c60c882f054a 0x5fc419838701a2 0x20bc2b88c8282ff 0x15741c385e5063f) (w 0xa9418f442782fe 0xe1c068817f084e 0x5fc1a3878682ff 0x5fe1c380d10f86)) (q (w 0x206c54884ff104d 0x144427d431f82fe 0x1142348155032e 0x24c453f829914da) (w 0x2a442f18c7f0b92 0x2dfc1a483a9075a 0x1f0c18f881f0246 0x65e068817f070e)))))) (q (q (q (q (q (w 0x65c18fc5790d09 0x5fc40d8cf301a2 0xe1e1918b38832f 0x772213c66903dd) (w 0xa840b344ff845a 0x5fc40d80d1032e 0x59c64f876482cf 0x65e039839a82ff)) (q (w 0x3c00480130d99 0xdc45ef4511909e 0x61a2a4c46908ca 0x16c2334c4b90112) (w 0xbc0ee46df848a 0x14c4297822b15a7 0x2b8620d8ae09673 0x2dfe10f82e11739))) (q (q (w 0x1bda5cec56b0bb5 0x1dd4004800f0026 0x306621a863497bf 0x31be25384371935) (w 0x3a15dc2bb02dd 0xa02639c419083e 0x67263fc89b0206 0x48c23442bb8576)) (q (w 0x16662cc85349903 0x2cfa476c4b111d9 0x2cfe49b862f021a 0x115a641c3dd06b5) (w 0x287c3374c8f89aa 0x151437d8b189937 0x15742b987d7069e 0x1b6422b4c9f838a)))) (q (q (q (w 0x328e2ea87b89943 0x71415289510f79 0x32ae48b89f892a3 0xbc43de8a390f71) (w 0xc7418d8965059e 0x32b60e286a70d2a 0x6b43cd83031721 0x2c5265bc055038a)) (q (w 0x7140ff8b910cf2 0x32dc39e84150386 0x1540a885e50aba 0x328a39ec95102a6) (w 0x2a443eb4cb7854e 0x32b418187391152 0x6d40d7877d0f36 0x1cf43e9895102a2))) (q (q (w 0x1e6c57287c68e7b 0x48c08d831f0f9e 0x1ce4454477d838a 0x1ef44b282fd0d2a) (w 0x71454887d70efa 0x1b64647477d8296 0x25460e282830d26 0x6bc3f28cb702ad)) (q (w 0x1f3c4a887d30c36 0x3d408d811d0f7a 0x316c3e9477d8efa 0x1ef42ea87e50c36) (w 0x232c58c4951854a 0x17942ae83030636 0x1df43cd895115cb 0x1df4572879a92a3))))) (q (q (q (q (w 0x1cf44a887b9054e 0x1df645d86368e7b 0x330458c49518d3a 0xbc418d86a1136e) (w 0x2e5409f4ae58546 0x289c37d8540972b 0x33c15c89d098b7 0x148c0f9869b043e)) (q (w 0x1f5c571829703b6 0x80c18b856905e2 0x196432d86750d4a 0x7040e280690286) (w 0xb1450e81c30fb6 0xa8c503825704e2 0x29bc3e341c181ea 0x26920e0c2a30382))) (q (q (w 0x2b9451c4cad881e 0xbc44ff41c18382 0x1cd431b86130f36 0x7142cf85410dfe) (w 0x1cd44418a3895cb 0x15043e786ff0246 0x15cc3eb859f15ca 0x95c0e288cd0aba)) (q (w 0x2d6a0e0c1c10eba 0x2c620e1c1c3038a 0x220e2ed87230cf2 0x29e2572c0fd15b5) (w 0x2d6409f4a7983e6 0x7042b687e096b7 0x32f626a8610996f 0x7043f08cb71105)))) (q (q (q (w 0x220e03181448383 0x2c9265bc4b31219 0x17241394cc1838a 0x3c009869a9997) (w 0x12cc565469b8012 0x33660eb8a3a99a3 0x1882673c52316cd 0x167c61f4ce98bb2)) (q (w 0x23d46294c3f9152 0x7043de82fd0636 0x186630c85408383 0x1ef607a834b158d) (w 0x1f6c27984f50d35 0x1f6e2658a328d37 0x2b1e2bc8c9f0f8d 0x184451985e10fad))) (q (q (w 0x327e1f9837498a7 0x7046514ceb8aaa 0x247e1a5891e9947 0x2d0a677ccc10fad) (w 0x175c3dc4b43891e 0xa946004cf38382 0x33e625d860899eb 0x1f9467dc61b0bbd)) (q (w 0x22ec6294cff9946 0x33fc3e984d50dda 0x121461d87c698a7 0x314c2858507081e) (w 0x1f4c26a8cf30f96 0x117c6474c5399fe 0x314a679c10308bf 0xfb42904ac7958e))))))) (q (q (q (q (q (q (w 0x33fe181831698a7 0x1f82680c25d1531 0x1ee456387e18ba2 0x3d422b4ac78382) (w 0x341e26a829d1a0b 0xc6a684c34b073d 0x1f4c2078d0b962a 0x15cc67747d38c36)) (q (w 0x2c64337892f0bbe 0x4bc34d894699df 0x33c418d83030f36 0x1a8c67787d30f8e) (w 0x1f3c58c86750cf2 0x4e40e082a9158e 0x30da34dcca30fca 0x1f5c19d8acb0bfa))) (q (q (w 0x15bc2b185df0f8e 0x328c3f2869b0aba 0x330234dcac70f9e 0x1f5c3e381c30df6) (w 0x17942ae85730af2 0x2c943eb41c38d36 0x2c64337892f0ae6 0x177a0e2c55d038a)) (q (w 0x70c3ae81c50e7a 0x70c2eb87ca8387 0x225a0e1c1c10f72 0x70c3f041c5822e) (w 0x1d920e0c1c10f72 0xf5c45f416782ce 0x1a6e1518ae28387 0x19a239ec3c91939)))) (q (q (q (w 0x158c5844669836e 0x1d960058c208ebb 0x1c12121c3b10485 0x138c1f247058afe) (w 0x1f4001807e87cb 0x10bc1d4842c80fb 0x13e41d884fc80ff 0xf9620083e4885b)) (q (w 0x10be243848f074d 0x13e60e080df166d 0x13f626088b5121d 0x1e6e53489ad0ed1) (w 0x243a3dcc1e70505 0x11623e3c5e9095e 0x4fa3e5c34f01f2 0xd3c29f47cf915e))) (q (q (w 0x1f5e08181408fa7 0x26ba3f0c0f908ad 0x115c22a80f906aa 0xd3c22c47e58382) (w 0x6940d3816e912f 0x41c141416f8346 0x188c32580ee917f 0x45c0a840ef8382)) (q (w 0x137426a87aa921f 0x26be629851a935b 0x40c083810d01dd 0x2b1e25d860a94d3) (w 0x28ca11cc2390b75 0xbf41e748d391a6 0x134028846895c7 0x10c02384689613))))) (q (q (q (q (w 0x28d651a86169633 0x18420cbc33d032d 0x1ae41ad4b2589be 0x137c271890686b7) (w 0x107400446b98382 0x165c3024b378846 0x314e07e81429843 0xef628583bd0a0d)) (q (w 0x1a2a540c1c11501 0x704311468b8382 0x189e0e086268c47 0x18a2319c1c10c65) (w 0x70431746298382 0x24de0e089368c5f 0x19ea340c1c10d01 0x704328467b8382))) (q (q (w 0x241e0e089068ca3 0x2d7a105c1c10415 0x7040004b5f8382 0x2db60e08b6c8003) (w 0x2cfa582c1c11609 0xc0c5d441c18382 0x1a5e34b86e4967f 0x339a372c47109f5)) (q (w 0xa9453d4ba98aea 0x21142088756993b 0xc0c56a8b3e9947 0x33062078a34967f) (w 0x185a673c40f0b75 0x3c3844cef89aa 0x343643280130012 0x1192687c633074d)))) (q (q (q (w 0xe6a688c4390252 0x170c3024d138792 0x3a4070878a9a2b 0x8cc118818c9a2f) (w 0x346e1508ac09a33 0x11a268ec123128d 0x43a68fc54906ee 0x3f43e7410f8c4e)) (q (w 0x3be06480ee9a43 0x348e26984cd0d95 0x21f2692c2a11579 0x23d617d828111ea) (w 0x1cca197c32f1a1d 0x184c1008d27936e 0x34a62cf856303ce 0x181a546c1df1519))) (q (q (w 0x289a695c5830b12 0x161c2c28b6b151a 0x288c2e4844a9a5b 0x154a697cc2d04e2) (w 0x1614698c55500a2 0x1a341024d338b0e 0x34de0f3827e9a6b 0x73c42085790a61)) (q (w 0x161c2c18201144e 0x34ee2e7884e9a73 0x317269ec65d0281 0x151a62eccd30862) (w 0x163c4834ba39746 0x179e2bc85e68b1f 0x158c2a386fb1a71 0x7ec14b46fb8b3e)))))) (q (q (q (q (q (w 0x35060f382049a7f 0x34fe34d82571a7d 0x172a6a1c34f0705 0x95c2c385890862) (w 0x351e03182049a8b 0x296a1adc63306b5 0x296e2ad829f0696 0x18126a4c5cf10e9)) (q (w 0x14ba6a5c5830b12 0x84c569c53115a6 0x5ba6a6c5870b06 0x5be005804f0096) (w 0x2a126a7c11302a1 0x173443c4a85809a 0x354e26a8bd29aa3 0x81a6aac5d10ff5))) (q (q (w 0x77c13f4b7396e6 0x10c45244d578aaa 0x356e49884649ab3 0x1a026aec12f0539) (w 0x1c8a6afc2c7059a 0xb544834d61999e 0x3d414f4d638596 0xa942f14d6585e2)) (q (w 0x1986330867a9acf 0x22a26b4c0fd1121 0x35744084d6b9176 0xbc418182fd0f66) (w 0x35b603482069abb 0x162416282d1154d 0x35842ed4aa78b06 0x335e0288cd69ac3)))) (q (q (q (w 0xc726b7c05106ed 0x160c2984d7184ca 0x34cc0fc4d738b0e 0x161c10c85850aaa) (w 0x35d62ea87fa9a67 0xc6c35089b71a71 0x40c4ca8cbc9a73 0xa9c6a6499589aa)) (q (w 0x103c4694cbd8bca 0x34e26bbc4d511a7 0x30bc43681e70ac6 0x161c2c2861b10ca) (w 0x177c17e8cbd0eea 0x20441518d4c8b0b 0x225a2c2c5e50b0a 0x24bc3e94cbd912a))) (q (q (w 0x18e429e89aa9a73 0x40c17e899509aa 0xbf4694886c8c73 0x179415188111a66) (w 0x21e46ba8d73039e 0x40c46b45858b0a 0x35bc6ad48d783ce 0x11a40288a7e932b)) (q (w 0x1412694cd5b08ca 0x5ba282c40f09aa 0x17241bb8a6d061e 0x1ecc08e846508d2) (w 0x87410c84cb09ba 0x23420b7c3b70766 0x1612187c4d50b3e 0x73c10343b78af2))))) (q (q (q (q (w 0x19e43518d0a9a67 0x1afc6734d0b8cea 0x21b4196859f071a 0x81c0e785730a6a) (w 0x161c2c180691a16 0x210420785850aba 0x5bc4de4587876e 0x167c42d8ce70e26)) (q (w 0x16142ae886d1aee 0x1dd41db8841081e 0x5be2c285730b0e 0xede18d8a6118a5) (w 0xb4418e88f31465 0x34fc60087fb10f2 0x2e6c17882fd1022 0x5bc43282190b3e))) (q (q (w 0x161e2c2857310da 0xbc414e80f5148d 0x77c0f3881117b2 0x2104034834f0df6) (w 0x16142b9886d0af2 0x357458481fa8df7 0x86437d885b17b2 0x132c2c2857310da)) (q (w 0x2e6418e42198b0e 0x40c3f688f08df7 0x1812479c2fd0fdb 0x291e2c185890976) (w 0x2daa4cbc9971465 0xb1418a4b098d7e 0x265e1a789969a17 0x1ecc69fc1af15d5)))) (q (q (q (w 0x2a04408899709ca 0x21b4415857d069e 0x20ae17e8bd88afb 0x204409189951901) (w 0xecc2c384cb1056 0x16142b9886d0af2 0x216a1d9c2190eea 0x300443c83b30afa)) (q (w 0x5bc43282190eea 0x16142bc88410ae6 0x34dc2b9886c82df 0x2a9c18a869d1136) (w 0xece17e8bd48433 0x339a2bec97913bd 0x20422c3c9df1422 0x291c17582a30766))) (q (q (w 0x167c034858710ca 0x15cc2bc886d1082 0x84c6958605090a 0x15742c1821d0b12) (w 0x1dd42c2816f0bba 0x8762b985848427 0x79c4548d27144d 0x2c524cac2fd12f3)) (q (w 0x103c18e8bd90d4e 0x2a0656a88a8948f 0x265440882a31ae9 0x16143ba85791082) (w 0x84c43c821d10da 0x12c1bb421382de 0x1fec17e82188097 0x84c15282a71022)))))))))) (q (q (q (q (w 0x5be2c2816f0bba 0x84e26c85a90c21 0xcd210cc02116d9 0x255a10ec6330d62) (w 0x161621a825f024a 0x14322d4c16f1a91 0x255e203838d0782 0x11524cac2f70c25)) (q (w 0x12cc69d4aa787ba 0x21d42c185890c16 0x219418e82c502de 0x15b42ed87230d4e) (w 0x21d46a8816f10ea 0x18c20b458382de 0x51402e862e882f 0x2196034838c8b13))) (q (q (w 0x2f5633d81e50c51 0x141c24286211a95 0x320643c816f0a02 0x21b45658d2d1081) (w 0x16ec286859f090a 0x237c4f887230cf2 0x176c38f870f0e42 0x5bc43a856d0eea)) (q (w 0x103c4a688408eeb 0x135442d84310eea 0x176c39088df1902 0x213c0b788750ada) (w 0x21d42e685830b52 0x1224586477582de 0x18ca420c5070a16 0x21d2436c0f90202)))) (q (q (q (w 0x19ea640c16f0ba2 0x13c1ba4d278b4e 0x34b6586850a9a57 0x34ee18082f7126d) (w 0x221a681c92f1a05 0x35263ba811b0542 0x151a6a5c02902ad 0x354614e8d4d83be)) (q (w 0x21d2494c9290629 0x1c626aec16f0ada 0xbc46a44d73972e 0x1ecc6b98811171e) (w 0x176c39186a71336 0x160c26a816f10ea 0x35d645d8a329a93 0x35526bcc5db0e32))) (w 0x35260b788751a92 0x6aacaef0bb5 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(14,1121523314164293729),(18,66497856775238581711192197),(37,1035941177416278159),(62,109961364504713),(63,123159329702032),(75,8191210140627843072015),(84,557139212270719285252192338054),(85,60480388137054),(104,1491011),(119,163423802254450953630540414980),(121,153937332346885),(135,163424406791147737239764647940),(153,14295908557),(155,7896021713497137275014),(177,9224371956933029240979),(179,548888),(181,1013428127148531847),(183,2040043),(191,8120770627),(192,3579091736498281168918),(201,9298167939327208341660),(203,7859249834636969386117),(224,51509734987504993403837307029863677956),(225,16913375373),(226,1040449724912705683),(234,1315079681447600132),(238,98967590576260),(245,170431214968879),(247,10847144912193109417990),(252,100067236438150),(253,126455515504774),(261,307041168527758110209454997532),(265,210013633912911),(268,207994783005536658841307095046),(270,25390246427791075900964868),(284,1657381842846081063),(289,557135889458790364289495687303),(294,59380608065630),(304,837769598330101906),(311,846777897297813668),(317,31435650401713007324504072),(318,34088551759894),(329,23690199102),(330,3375166),(345,1878035133500973082),(349,4503234731599910820776388678795406),(351,109958075646019),(352,9445746397715132317841),(365,67102393472023290447011975),(368,9335106447525364908189),(372,138552693194805),(374,1135011022027194523),(388,1720435537305067551),(391,56631359144023),(399,136902688039065),(402,887298196832829572),(403,896305396087570564),(404,950348591616016516),(405,124804368744580),(407,17614096571487847391846150224063021060),(409,262470492037476336092465086468),(410,1459212463857246212),(420,954875284611965060),(428,12027664488512367419431),(429,252563344724350999821138575364),(430,12027736550504854511622),(435,8302034753246612496544),(441,1035945575865450695),(442,963883583378350214),(443,1035941177416278150),(444,1035945575865442438),(450,391851652166107156),(451,196819561537603),(467,15053020595190753755202),(469,923326993851793540),(471,932334193106534532),(473,57181517307912),(474,986377388634980484),(475,391847254522273800),(476,119860593524899),(478,193520556818509),(487,34088887443478),(496,13209454081026391023695),(498,227054990254153),(500,120960574963913),(523,831924723608170158330560585737),(531,14647174191377277050886),(534,123160269340830),(535,123314344747336099095494722),(542,981902380739747986),(545,12544222866020157857817),(558,130306423759044),(559,53332152868886),(572,1261037034399662085),(574,14765695123),(577,2695489),(635,116558434115608),(636,14942159953224739758086),(638,1153060607123431581),(639,98967120617604),(642,1585320401323089993),(648,981901280825409620),(676,8523395679379461947524),(680,7416419867384119214225),(702,3579082721599223398408),(705,1925216),(706,959367336615452819),(707,495453140125712457),(708,122414069709913801932029958),(711,2535571103424878000936832075251758),(713,1639378441399271468),(716,1017926228882333860),(717,138554371571884),(724,1925205),(727,16040902862),(728,16040706222),(752,136904700715105),(755,140754200109240),(758,138555311210682),(780,4058752127208505458726),(785,1751936540138848260),(786,5838921759),(787,1769950938648330244),(788,1787965337157812228),(789,17248813181),(790,14352044320389790793794),(791,1823994134176776196),(792,138550679355445),(793,1842008532686258180),(794,945855437886111891),(795,25636298783),(796,463924093772029977),(797,6510215199),(798,53332488675388),(799,3547445),(800,554661822473859659052858064919),(801,3318029),(802,3318031),(803,3481873),(804,3547409),(806,193520556793885),(808,212945636025492529259076435972),(811,3449113),(813,3514649),(814,3547417),(816,1319612968828518444),(818,3350821),(820,1013422626637562001),(822,3350823),(824,2531625),(825,176473294159880),(826,3481897),(828,3547433),(829,1783483730447679532),(830,14499618272979467206722),(831,8117414157133750182035),(832,1842030525603495980),(834,136904768413849),(837,262474420603587145679784525828),(838,2548009),(839,3137847),(842,3547447),(843,12876304794493026664514),(844,887303695062114436),(845,1121500773102297223),(851,3547457),(852,3252549),(854,3252551),(855,3318085),(857,14462706768234515324934),(858,3318087),(859,14942340130748496445506),(860,262472003526792244406432153644),(862,67102393593621030745907350),(863,3023177),(864,3481929),(865,2941257),(867,80273342496875),(868,900800198816596040),(869,14610298737421724516418),(870,954843394345042004),(871,1134987379439861884),(872,963850593599782998),(873,819735405523927094),(875,100067437764742),(876,3514711),(877,210013231177783),(878,1044959372659425413),(879,16040706225),(880,463918595073040406),(882,1008928926910234782),(884,12950091770787864870978),(885,1035908187637710950),(887,138003609215111),(890,53332488618044),(891,684627416702812184),(893,32987026718728),(894,3449191),(895,3481959),(898,37480722203628425615786028),(900,1008886589873487968),(903,3481969),(904,810728206269186100),(907,657604719426961424),(909,3449209),(910,139103322153170),(914,100067639189659),(915,70730683699002957085638806),(916,3121473),(917,59378527404049),(918,3137905),(919,391843407708020765),(926,1153060607123661005),(927,9335065928324670046342),(930,68009789020199388517245081),(931,138548934582325),(942,24025817143),(946,1035946125218201747),(947,1117012568181407864),(954,1925272),(958,27716673567),(963,7268841412844082880644),(973,109961364504585),(977,3547327),(978,711649014467035166),(988,170431214968854),(990,968389374981496855),(992,9150409303414520447096),(994,170430141227039),(995,1153060607526084765),(997,12618036865012607426579),(999,423386195406536724),(1001,13208364209916567281737),(1003,10330568524683177787400),(1005,25637412967),(1007,238048428613654),(1008,1540282755445891091),(1010,465523892308108917260761160676294680166404),(1014,423386197889835033),(1024,25234841721),(1025,8486403092793753395252),(1036,126455917699124),(1038,98966516506685),(1040,7859263343234412232836),(1042,990909026882601092),(1044,6752319063033396625460),(1045,843831),(1046,163284725334096),(1048,1116972980930379896),(1050,3984965147611239751697),(1056,123323420671528301392281666),(1074,12101532530700077006873),(1078,15089828501747556081668),(1086,175925887426591),(1087,1540287703718486089),(1088,6715340009791994380304),(1089,153933305774097),(1090,2892057),(1091,855785096552554646),(1092,423386197419876374),(1093,779213455983091866),(1094,70728949673533180319359126),(1095,62870636590031125970272392),(1096,3468379737509561810952),(1097,6715317457704702353462),(1098,3383639),(1099,1540287703248609302),(1100,1544791853705510950),(1101,3383607),(1102,247718872306884616),(1103,154485544902678),(1104,436879402975092761),(1105,3416445),(1106,1071984270166614182),(1107,1261055728110739476),(1108,25636429886),(1109,66498963579883554308505740),(1110,118211594543254),(1111,154487692648470),(1112,53332152991806),(1113,579423947990079194407487381654),(1114,16846127317),(1115,1153060608667254997),(1116,1396163717401862175),(1117,3383679),(1118,689133764974657566),(1119,1396163716931960851),(1120,51682885484566),(1121,117661971955765),(1122,1013428127551529110),(1123,117112082866309),(1124,28413151353713249686683668),(1125,2629929),(1126,136904768397465),(1127,194070111248406),(1128,60479649857628),(1129,56631359160393),(1130,1657391190708641872),(1131,463918595274367001),(1132,3416405),(1133,1049422284114690072),(1134,436900847076171846),(1135,3514721),(1136,2892097),(1137,176478126587984),(1138,436900846270660668),(1139,1724931989905834064),(1140,1040449725517078678),(1141,170430141227033),(1142,1013427028241260745),(1143,999917328266346631),(1144,25636356151),(1145,51682885427225),(1146,32989040074774),(1147,4161200166),(1148,117111747322013),(1149,67101249760377172994998414),(1150,9335178538108174377117),(1151,3023207),(1152,1153060608666992819),(1153,2547774),(1154,3579091736498750930966),(1155,262470492037476332793191841836),(1156,103366442524819),(1157,7933005284632488460420),(1158,14765711573),(1159,968375085693083795),(1160,1441252498019238038),(1161,139102516822173),(1162,32987026735112),(1163,2891838),(1164,53332622835774),(1165,75264266387692935362191542),(1166,3416373),(1167,188029844250711),(1168,1139511873076895901),(1169,3137598),(1170,118210789007510),(1171,725165861937872926),(1172,66527433310268),(1173,1013396238090027144),(1174,1013428126947205270),(1175,3383655),(1176,950360688727212182),(1177,9335052421375286984858),(1178,53332488675398),(1179,1819512527466643500),(1180,905324690909896837),(1181,1860047126223708230),(1182,21542789182),(1183,1139534965237235890),(1184,138004615635100),(1185,118211593429015),(1186,1126024165952250003),(1187,122060220833942),(1188,76473191995613640287117446),(1189,118211594076255),(1190,14295908553),(1191,905310946544763025),(1192,21542658079),(1193,14295908485),(1194,138555311251631),(1195,106397573658627413568462856),(1196,124258908332187),(1197,116560447381558),(1198,1121498015665127448),(1199,138548666081304),(1200,8117553784115428581533),(1201,180871340670984),(1202,20804198438),(1203,27649359932),(1204,34088887443494),(1205,4026982438),(1206,1261048031395127301),(1207,30240126844957),(1208,554661822473859659052858130574),(1209,14765695109),(1210,9187532518028184461494),(1211,1044959372659728548),(1212,463910897954775065),(1213,53332622934076),(1214,463924093772152887),(1215,3375164),(1216,116560313163828),(1217,21475860509),(1218,162738794725414),(1219,123159530176565),(1220,14765744341),(1221,127558517104804),(1222,1121523862779363480),(1223,10957834394281592782856),(1224,21475270685),(1225,3449175),(1226,25636487227),(1227,56631157776457),(1228,1139531116677685405),(1229,2621471),(1230,227055460081734),(1231,1139538264241840324),(1232,3449161),(1233,31435650401713008532815880),(1234,31435650392705809278091272),(1235,31435650401713008532832264),(1236,1044959372391325892),(1237,51681207705638),(1238,117658348167263),(1239,1153045214430617760),(1240,846777897297813677),(1241,9298212983020935807172),(1242,9335106447525834768546),(1243,3449129),(1244,2621629),(1245,8301994213702737592477),(1246,235851754487888),(1247,76170960756907506736398469),(1248,101167352160420),(1249,188022998622278),(1250,2621495),(1251,138552693424152),(1252,67102098387169056237207694),(1253,1139538264241840292),(1254,8560307186876347433160),(1255,463910898491334664),(1256,1126024165750956215),(1257,436899746758975519),(1258,170434436251703),(1259,193520556802135),(1260,202866874957832),(1261,436900847075967036),(1262,25637150814),(1263,193520556802121),(1264,1121498017745518616),(1265,116560313163860),(1266,12101532540045925842952),(1267,3210048754887929675798),(1268,436900845800964104),(1269,3837283095438648721416),(1270,436889300727283720),(1271,32987026735124),(1272,3514697),(1273,2695465),(1274,14430150852),(1275,238054401056776),(1276,193520556818449),(1277,810733700538114069),(1278,153933305790481),(1279,9187334333253817720985),(1280,127558515990565),(1281,1477234008990990344),(1282,1477234008990990361),(1283,136901480063140),(1284,436899746289336328),(1285,15101288661),(1286,12101532526851584983065),(1287,8633927506343123763357),(1288,3023201),(1289,486445940870971472),(1290,2531609),(1291,40134724755476),(1292,7379400237759766667285),(1293,900810645385060486),(1294,101167217918125),(1295,27716411430),(1296,1333122669205569561),(1297,887312493034512518),(1298,436889300727177236),(1299,162732620169241),(1300,6715317451105014849557),(1301,109960827248721),(1302,8117414157133615865989),(1303,1121499673590669476),(1304,3440702),(1305,25636429918),(1306,495453139924287550),(1307,3579082725447514095624),(1308,1121500773102297238),(1309,1139538264241578148),(1310,60480119619664),(1311,2287643984011888607240),(1312,3394583752915957219336),(1313,138550545711189),(1314,53332622934078),(1315,468430992605519932),(1316,1139534415078768836),(1317,12819210398),(1318,136904701427878),(1319,136904768413877),(1320,188029843808343),(1321,163279154626568),(1322,2695230),(1323,1013428127752904902),(1324,1585320401457291293),(1325,56829324605287432133439569433671221335),(1326,153935319080967),(1327,136901815623861),(1328,2629913),(1329,123709756727494),(1330,34086538362900),(1331,118210789040275),(1332,215421516141055859897210675204),(1333,3375135),(1334,896317493198864519),(1335,16711753912),(1336,16040648878),(1337,8117414164280978440349),(1338,495455339618820166),(1339,12654934849062871531528),(1340,1071984270166646959),(1341,136904701452472),(1342,8302034746649542385821),(1343,69521019982603230599364742),(1344,6912720956),(1345,226506778148944),(1346,828754151395762311),(1347,6789217068524942598277),(1348,9445746393866908729503),(1349,9445746396066401747101),(1350,1071983720074371111),(1351,1135024764445753439),(1352,16711999672),(1353,8523224525002509770911),(1354,207264250781718),(1355,1612398074985766950),(1356,75564874335441879278280861),(1357,846777897163235461),(1358,1044962122310475847),(1359,8117414171977224282269),(1360,126457259958377),(1361,138552693194873),(1362,16913170553),(1363,1540282755446349903),(1364,126458065182804),(1365,1044962122310688903),(1366,7010483411371250794591),(1367,12101532526851450347528),(1368,124806919266468),(1369,8523224525002509566087),(1370,67102393539577835217404049),(1371,5030552625516973389041000359534712),(1372,8633904989444968300694),(1373,1135011021691650204),(1374,101167217918085),(1375,1076461478293684399),(1376,828762948898250902),(1377,176478999003198),(1378,56630687793183),(1379,9335178530961348853917),(1380,8560329696077853819015),(1381,120960709206217),(1382,828762946816958503),(1383,202317388120167),(1384,9482639885311252045960),(1385,1062977070576337068),(1386,25703202876),(1387,67102172214685994126139542),(1388,8117414159882596360325),(1389,5838725142),(1390,16040468645),(1391,9445872497403912102053),(1392,71939277553794800009076881),(1393,4026982422),(1394,5838725145),(1395,130857454854342),(1396,117112082342021),(1397,828762947488833689),(1398,9445872513899606802629),(1399,3088446),(1400,1135007172124975158),(1401,1135033560404377661),(1402,1135017067729715261),(1403,3547198),(1404,712735),(1405,9297978755151536250903),(1406,9445872506202152796324),(1407,202326179414120),(1408,202326180470888),(1409,162738928943140),(1410,14647012062339038109700),(1411,4058752127208505458743),(1412,13614165544744260255769),(1413,210013231210558),(1414,15053020599039849799746),(1415,1139540462862303411),(1416,138003139313814),(1417,1261023840260128773),(1418,1945612220138913855),(1419,24696938600),(1420,122060220211335),(1421,968373436358566035),(1422,140754199961781),(1423,53332421550142),(1424,1396149973036507155),(1425,3088681),(1426,210014103625815),(1427,193520556793941),(1428,732949363142068962168102223878),(1429,103366241173541),(1430,1153060607593251003),(1431,1612345848116068407),(1432,1139527817807634633),(1433,9150589481488032718968),(1434,3547167),(1435,8634089656273022886021),(1436,1062977070576410804),(1437,3547196),(1438,8121024572),(1439,6510051359),(1440,1116978477884440637),(1441,193520556744781),(1442,202317321011280),(1443,153936527040534),(1444,1396149973036556313),(1445,999917328266420359),(1446,27716730942),(1447,1585335794821406800),(1448,968387732626989206),(1449,1116996073828941976),(1450,1040453574143418569),(1451,905311496300576903),(1452,18858582120),(1453,544992731194376212),(1454,980480551227314684194674253890),(1455,168797668150216573936684183442075429158916),(1456,9445872497403912167588),(1457,25636462686),(1458,25636356155),(1459,8781695141208057897161),(1460,120960709206212),(1461,12101532530700077023257),(1462,207993875794555024665588318212),(1463,108312969494662),(1464,153936527040532),(1465,66527433097224),(1466,154488363319304),(1467,468394154133717000),(1468,22079807592),(1469,7932955736241568268447),(1470,210013231112254),(1471,626468995135826796303411855517),(1472,855784546460942375),(1473,579421832775745762476176982148),(1474,76471568700152851159310493),(1475,194065480204296),(1476,3579091739243838619656),(1477,9335169493521430454424),(1478,981902380337037398),(1479,770110),(1480,57178765705224),(1481,968389382095954055),(1482,279256163923705876),(1483,27716730935),(1484,176473294143496),(1485,7382745150),(1486,25233924169),(1487,176475777458198),(1488,25637544030),(1489,886432171444096440866301599782),(1490,12101951378659562012680),(1491,20804198422),(1492,130857387614409),(1493,2941239),(1494,14942340134597927993410),(1495,14610298741271156064322),(1496,27716862014),(1497,19931840572),(1498,468395253645361160),(1499,999917328869679127),(1500,154487894032464),(1501,3579091732646768836616),(1502,70126220933327874010955926),(1503,1040449725516660871),(1504,1661881595122647120),(1505,1010270297291035985159475904578),(1506,118211795820677),(1507,9482747979951464980644),(1508,8560257638483815964807),(1509,8560329705973257519238),(1510,2302014),(1511,1044949476249747589),(1512,14295834771),(1513,770103),(1514,2150098843603716468584701136879620),(1515,6980165687),(1516,843838),(1517,1616826354777767958),(1518,138555311235258),(1519,981897982155882520),(1520,8117490733720645378193),(1521,101167352160389),(1522,138555177042104),(1523,7382745119),(1524,7382769695),(1525,1445715960505622566),(1526,7895918079571503816727),(1527,8818588612860923199624),(1528,1044952225498603718),(1529,122060220809287),(1530,9150566960191495512184),(1531,138555311210687),(1532,981902380739747991),(1533,3088737),(1534,515044718053547161499015979150),(1535,9445746389468392456351),(1536,139104932864184),(1537,1040449724912951443),(1538,139103322153156),(1539,463918595274055688),(1540,1013428127752511641),(1541,127556503502957),(1542,828762948696744071),(1543,436900847076171798),(1544,999917328870596761),(1545,207264452165712),(1546,828750302635237509),(1547,1860043277261791305),(1548,959366236768223379),(1549,63778253305456582278062212),(1550,1035950523265114246),(1551,69521167673658758919274630),(1552,1153060609606779053),(1553,828749752879423623),(1554,210013633888318),(1555,210013633912863),(1556,495453140125712464),(1557,995348850271772694),(1558,101165808427143),(1559,9187550532977523703905),(1560,1585320400987488287),(1561,9187302805307445731481),(1562,227055460081686),(1563,136905037242564),(1564,118211795796118),(1565,14765695177),(1566,1121523314097315975),(1567,57181517365286),(1568,855785096552300583),(1569,136905171460193),(1570,140754200355000),(1571,463918595274121233),(1572,227054990180374),(1573,15200585535083281694728),(1574,9445872506202488479932),(1575,24092983358),(1576,968391031162069127),(1577,1261055726500126728),(1578,1540278906014588953),(1579,137454457340082),(1580,6912983102),(1581,4058752127207095975961),(1582,8486502191235465855176),(1583,162738928943112),(1584,1657385142991790097),(1585,138554371571901),(1586,122060489285782),(1587,14698586267),(1588,21475328055),(1589,9445746397715199418513),(1590,17181909193),(1591,1139534415481462938),(1592,25636487223),(1593,8634089656273023344775),(1594,1585320400987529245),(1595,188570405363734),(1596,1044951125181497476),(1597,436899747228737567),(1598,120960574890117),(1599,1860034479021023257),(1600,1925173),(1601,12027736547755672788998),(1602,103366241173637),(1603,68009715161149554038136982),(1604,3080313),(1605,991287),(1606,122060220809351),(1607,188022998622230),(1608,720660063086321797),(1609,544759511306622051278887469189),(1610,8302034753246746714272),(1611,1153060608667254995),(1612,13909313446075121041416),(1613,19931783206),(1614,1121523314298642585),(1615,1076477972109123718),(1616,235851553103894),(1617,9298059812248247607377),(1618,1067474072261771429),(1619,8560329699926145007752),(1620,9335178530960543547549),(1621,53332622688273),(1622,3837359667077876072456),(1623,14430150789),(1624,139103322153093),(1625,9445872513349314117845),(1626,140754200355017),(1627,139103322169557),(1628,17181909223),(1629,136902688022681),(1630,1860043276791914518),(1631,3547191),(1632,4058752123909970665534),(1633,25636429879),(1634,999917328669073543),(1635,123709353992388),(1636,140754199945369),(1637,116010826244260),(1638,20804591671),(1639,29058981943),(1640,1139534415213011145),(1641,122060220833927),(1642,8560329705974935371911),(1643,118211594215559),(1644,1139538264241643693),(1645,1044962122311327879),(1646,70126036420845093461983364),(1647,1067465823709601924),(1648,71637415119343208715681924),(1649,9445746397716004724893),(1650,257517825001475639486164705288),(1651,1657385142991986761),(1652,17248813177),(1653,574474002033391393989526339718),(1654,14430150857),(1655,1720435537305329726),(1656,1139528917520589001),(1657,53332152868889),(1658,1139547610023387289),(1659,8191322758109539254407),(1660,9445872513899069669533),(1661,139104932921569),(1662,139102651064477),(1663,21475328031),(1664,75564874335441879613825181),(1665,24093073512),(1666,188026622558295),(1667,103370168168561751957971031),(1668,1044945627622998087),(1669,21476384830),(1670,1008926177124515936),(1671,262470492037476332790507159556),(1672,122060220588179),(1673,8154384229017440518280),(1674,1153060608667254963),(1675,954848886466486293),(1676,1067474069577007261),(1677,824258249356419222),(1678,999917329071923353),(1679,549710364806472495737670254724),(1680,423386195809214484),(1681,119687567288493311217205314),(1682,824258249557745797),(1683,1783486482448072748),(1684,69521425950584991823184022),(1685,963883583378350231),(1686,123323420585954960468557890),(1687,7859159753297432412313),(1688,1071984270166999175),(1689,162738794725384),(1690,170981037752328),(1691,170431215026231),(1692,15237506058024617959497),(1693,222108462866476),(1694,1950072384023330824),(1695,1013411083510341785),(1696,1333122671218974728),(1697,99135754595085519656919108),(1698,1058464124227739829),(1699,1333122666856652817),(1700,15771435095),(1701,887310292400414853),(1702,13208620918393929523270),(1703,828750303037956243),(1704,7261573110939566342481921585242182),(1705,6510272567),(1706,8121024574),(1707,93700532715274969096372279),(1708,1139534415213011140),(1709,8191322743814277611670),(1710,1925225),(1711,1842030525804879918),(1712,66527433646135),(1713,309517049676330112222436499502),(1714,824256599484260375),(1715,140754199961753),(1716,3468379737509964488712),(1717,27716804670),(1718,1333122669205553177),(1719,1035941177416278183),(1720,175925417517077),(1721,25300811831),(1722,27716804702),(1723,56631359103049),(1724,66527433646174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610841,get4 s2610841 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610841 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21e2217c403085d 0x141c3ca84911242 0x3514150884f14b2 0x2bba3cac5830eea) (w 0x1e54408887985fa 0x1c8446f8d4910b6 0x5bc43a85db0ff6 0x251c427416f9902)) (q (w 0x132c6a4885b0b52 0x13743d945a982de 0x16a408e816f0b06 0x35743ba8d4910b6) (w 0x160e5c0820082df 0xf9e1f383df0b75 0x21b4319835708b1 0x1dd664184548b53))) (q (q (w 0x80a3cac063040d 0x8240f7403f807e 0x1fee03786ce8f67 0x19ea408c2a11241) (w 0x7dc2ab484f884e 0x6400f820690b7 0x1de4150881490eb 0x744166826694b3)) (q (w 0x2e062d3861695df 0xbd617a82ff0cf5 0xd3c1d3866d03dd 0x180c29a466d869a) (w 0x26611d80989903 0x8ee43184bb0f25 0xfa641c1af0ef5 0xd410140398072)))) (q (q (q (w 0xd601c84590076 0x13fa01cc4d70f6d 0xfe29a802b8056 0x13fe0e581c9052d) (w 0xb660e882d904cd 0x35161a8805b0711 0x198a6a4c1e70a8d 0x47c3674d5d8d5e)) (q (w 0x35f608382809af7 0x87a6bfc59703b9 0x5bc4df421f82de 0x1c9e0b78726937f) (w 0xb82446c16f1119 0x5bc50742e182de 0x26ce0b789b2941f 0x2522459c16f1165))) (q (q (w 0x5bc4da494982de 0x2ae60b78ab8936b 0x3a004c16f0011 0x5bc009400f82de) (w 0x2e0e0b78b828027 0x25d248dc16f1235 0x5bc639497582de 0x2dfe0b78b7e98e7)) (q (w 0x2ca20b7c16f166d 0x8940ea4b298446 0x59c064810e966f 0x360e08986ce9b03) (w 0x80a6c2c0f5112d 0x2438842039882 0x95c15082709b0f 0xbe449b4d899016))))) (q (q (q (q (w 0x20440d387a09b17 0x2400986d29b1b 0x36462cf85ba9b1f 0x246c9c0130d9d) (w 0x365620f841918e6 0x24009800f0dd5 0x4c0078d869b2f 0x72c0e382729b0f)) (q (w 0x366e38785b69b33 0x18126cec3c30b69 0xaec0d143cb8796 0xc26cfc119014a) (w 0x3c6c94da1810a 0xb3449b4d938012 0xd4422c4da3858e 0x1d6407687609b4b))) (q (q (w 0x342422c40ed93f6 0x4346d249fb81ea 0x249c641878e9a13 0xc34185821e9907) (w 0x28a651487629b4b 0x363a6bdcd7b1029 0x168c2dd4d8f801e 0xb8454f821e8b47)) (q (w 0x21b41ee83a6953f 0x39c2858b27077a 0x9ba1eec32309aa 0xcc41974da7936a) (w 0x4940958708865f 0x36c07386329b53 0x13ac2788d869b57 0x369435e821e9b5b)))) (q (q (q (w 0x35461788d508d7b 0x11526d7c5a70b6d 0x281c3f14db194ee 0x20c26d9c1c70f76) (w 0x155a6dac12b024a 0x29c42aa4ceb99d6 0x1e5c07187769b6f 0x284650885ba9b73)) (q (w 0x47c08a8cf50d9d 0x1dec63a87ac9b77 0x1e3c071876e8ef7 0x36fe080862e9b7b) (w 0x237c22b83dd08a9 0x1cdc51943dd8db2 0x186c67c4dc18db2 0x44c08c883099f3))) (q (q (w 0x92412381a29b87 0x107421187669b8b 0x315644c8c549b8f 0x2a26e4c4f10ecd) (w 0xd3462540a982ca 0xb9c13b416587ca 0x37362cb821e9b97 0x1b4a6e7c6250f69)) (q (w 0xf442cd4dd18226 0x375635387149ba7 0x184c6ebc59d0aa9 0x218424985049bb3) (w 0x17fc2984ddb8f22 0xd226eec2771562 0x34f43714ddf9396 0xd5c0f689e69a7b)))))) (q (q (q (q (q (w 0x100c1aa890483db 0x16342c7435589a6 0x37866ea831a8b1f 0x1f4a6f1c5d30ffd) (w 0x1fa26f2c7f71032 0x2f340a14de799e6 0x1a4c32d88a6979b 0x29da6f4c1030502)) (q (w 0x339253bcd0906a2 0x29dc6d583a7069a 0x33961a489b294ef 0x338a6d5c6c10715) (w 0x32f43294ce38976 0x31de63b8896997b 0x37ae25384b71b0d 0x155256dc0f515b5))) (q (q (w 0x4646c14aff95fe 0xe8c1f583789b07 0xcb46054ded873e 0x37be0ad88309817) (w 0x15026e8c1191ba1 0x29b41934df1989e 0x49409586ce9be7 0xd3c6248c4a9beb)) (q (w 0x37de20a850c9897 0xa6a6fcc30d053d 0x167c3e94dfb822a 0x37f626b8d208fa7) (w 0x1d9a6ffc4150b75 0x34ea700c60b0b2a 0xbcc6c54e038c5e 0x38161818c249b17)))) (q (q (q (w 0x1c52690c4e51a41 0x28444fc4e079676 0x33d44304e09882a 0xd5c1c24e0b901a) (w 0xb8430443858202 0x383e5d08c2e9c1b 0x2722622cc4510c1 0x38462d683f707f2)) (q (w 0x93c12889711499 0x2aba709c5b10496 0x15e44024aaf80ce 0x1fdc6bb87f49c2b) (w 0x384e7088e129c2f 0x14ba64fcc9f1795 0x56c2cb8a3b16de 0xfe41fb88fb0d7a))) (q (q (w 0x46c29185730b5a 0xdd41258a4c91f7 0x23ee47d8a3b8b62 0x30f414e830d14e1) (w 0x23ee08d88fb03ee 0x220a70cc70f19cd 0x115a70dc9f9110a 0x77c5264e1d9a7a)) (q (w 0x34f444b4e1f8696 0x34f6190832e912f 0x2c9c02b840316bd 0x50c607850b1686) (w 0x1bb4371865d01ce 0x1b8e26a8457112a 0x87a54cca99043d 0x9444b84b278146))))) (q (q (q (q (w 0x3886249879696bf 0x35fe2978d7f0a65 0x388e19f81db0a65 0x29e2712c04d0aad) (w 0x36dc2ab4245848a 0xa7c0f98a989c4f 0x87c5af85569533 0x229612e8289114a)) (q (w 0x2243b3841b156d 0x6240c6815f02b6 0x285650a8266956f 0x2a624cfc339133d) (w 0x175c3fe4a999b4a 0x3406680821e96bf 0x31061008da51881 0x8a656982290a61))) (q (q (w 0x1dc2714c34f12f9 0x46c0a74e0b9c16 0x38b608d894e9c57 0x333e66787391849) (w 0x2aa707c5bf1c1d 0x1c9a055c60d0b16 0x171c45247279b4a 0x2dfa452c7271b4a)) (q (w 0x2a6414f85f503e6 0x46c0aa48a5914a 0x18bc6d14b7f854a 0xa945754e2f83c2) (w 0x37362f58dcc95d7 0x182c2cb8da51a01 0x165426186049a03 0x38ce35b8d3a9c63)))) (q (q (q (w 0x16742cf8c430ee1 0xc6c0798e029c6b 0x3872701c65d0d4e 0x310a70ec10100ae) (w 0x38e66e88e379c26 0x1c12696c6811a59 0x9c2994e3b877e 0x310c4064e3d8052)) (q (w 0x23da71fc59d0b3e 0xbf43178da303c2 0x142c436842e91ef 0x237c09f80f30a0e) (w 0x10be35086a50cae 0x39062eb8c6d0fdd 0x2c1a721c0570285 0x158c0f74b0785fa))) (q (q (w 0x34ec11181ff040e 0xc7431783010cd6 0x19dc080813b0636 0x36c07386e30d4a) (w 0x13542f783dd1aa6 0x3d44a787409c8b 0x2c1e58387e89c8f 0x114c70187030a7d)) (q (w 0x2292724c56301f2 0x1e0410581a90442 0x1eec2f784850926 0x229616287f50ff2) (w 0x15dc45285e111a1 0x186c3fa84d508a2 0x17444a87e4914b 0x88c2db8b770e16))))))) (q (q (q (q (q (q (w 0x121c3f2c20b044e 0x23442b18493091e 0xc0445288190fee 0xc6c18e82f105ee) (w 0x10bc3cf874101ea 0x348470d8e1d0f9e 0x1fac3fc85ef1bce 0x229630d87f509aa)) (q (w 0x3d43a081ad1c6d 0x189422f8cab0f3e 0x29ec64e895d05fa 0x1d843fa84d508a2) (w 0x6b45bf8b069c97 0x1e7c704874100ee 0x20643fb8be90ac6 0x1fbc45287611c96))) (q (q (w 0x229630d87f509aa 0x117c6558e470f3d 0x2c1e26a82fd0c4a 0x38243cf8e2d0e81) (w 0x179440c855d17d2 0x2c1c3f4895d193a 0x1fbc4528e450ec2 0x1fd426a87eb0ff2)) (q (w 0x22962eb8e410c36 0x327a583c0691775 0x18fc5774b7f8006 0x315c1a48c788c7f) (w 0x2eee2b981cb000e 0xb843048dcd0c19 0xbae15a82ea993b 0x16ea6e6c58b0b79)))) (q (q (q (w 0x13c4594e2d9c76 0x38ee2d68a4d1476 0x29e2720c1f31bf1 0xb846d281f31c76) (w 0x38c43048bbb1842 0x28ea5ddc5730976 0x29e414f85ad0256 0x28ee2b981f3061a)) (q (w 0x1c0e38ddf1afd 0x377e1a48d7e9843 0x377a37dc0690df5 0xb3c37d4e31800a) (w 0x391e30785ba9c77 0x1cb65b1872d162d 0x10041f285a51505 0xdfc62f8a4c87cb))) (q (q (w 0x1c3c22a85bb0696 0x1ccc39a86791326 0xdfe2b78b250e72 0x194a6bfc32d1afd) (w 0x23ec3c04c7f98fe 0x237c3f4895d18ea 0x1e7c38982fd035a 0x2fa46738cc10e82)) (q (w 0x1d84621859d1c12 0x1eec1bd8451160e 0x140470b840f09aa 0x238461848fb8ade) (w 0x27cc4f248e19336 0x393600c88751c97 0x270c22b83511b01 0x19e444a88751b03))))) (q (q (q (q (w 0x330438a870b05fa 0x2384621859d19ce 0x1fac3fc88fb1c8a 0x140470b840f09aa) (w 0x12ec64e48fb8ade 0x385c2e18a3a9c2f 0x186c65c4a3b9776 0x175c47d87f51777)) (q (w 0x3f44578c529c9f 0x147c25b8dac915f 0x36b60d7861b0a42 0xcbc1c486c31bc9) (w 0x1a444b810101f2 0x1fdc2b787eb0ff2 0x16ea197c37b1006 0x1fa41fe8d4911fe))) (q (q (w 0x16ea361ccf51b5a 0x12ec28e83fd1612 0xcbc3a080ed0362 0x1e7c3618761188e) (w 0x265c26584e509be 0x393c40c87f71006 0xf9447d87f50c36 0x22941bd85d70ade)) (q (w 0xbfc21382f4865f 0x2241ec42f585f6 0x165419c84c30842 0x109e1978b5e85ff) (w 0x2e6a361c8e30639 0x22c626a88b1153a 0x14d247dc075029d 0x23c116808b0692)))) (q (q (q (w 0x34c23f843c811f 0x10f638785bc81a7 0x9744e880d30585 0x11fe02d82048587) (w 0x1a6254ec06b1061 0x95c6924699805a 0x349608d8dd09613 0x2b3a6d6c56d162d)) (q (w 0x59c0874dd18abe 0x3be0b380ee821f 0x2a21adc32306b5 0x15bc55740a98016) (w 0x22366cc888c955f 0x367a199c3210665 0x15fc2c74d9f8016 0x7b608681ec8b1f))) (q (q (w 0x5926f2cd991571 0xd4433641658802 0xf7e1ef8aa68cdb 0x27ea553c1a9156d) (w 0xb9c48449fb8296 0x9c42e48448956f 0x367a727c2e70982 0xc8c3364d9f8762)) (q (w 0x34061708d008cdb 0x2dda523c561148d 0x186c65a4e5180d2 0x39561538a7a9ca7) (w 0x23323ebc0690fad 0x31b43b44e578ae6 0x30f44a48a4c9cb3 0x95c6218abf14e2)))))) (q (q (q (q (q (w 0x15dc41d49498546 0xa8c4a485e51802 0x31643d74949865e 0x26d413781d71b4a) (w 0xa6c51c81c905e2 0x37f43e780f51582 0x30f626a82570546 0x31666ba86ed18e9)) (q (w 0x396e41e831f0ee1 0x1bb463a89210eb1 0x397615184d51aea 0xc7c4088c590f11) (w 0x135461e8e5b1cba 0x16ec47f8540987b 0xa8c53748ff83be 0x30f4600883b18b3))) (q (q (w 0x252619782a31292 0x1e0c71b8e1b1101 0x310c2ce88d10926 0x37f43e787a101ea) (w 0x3954405876309aa 0x220640284511ca6 0x121c17b83010fc9 0x23445cd831d091e)) (q (w 0x5cc2b1859f085e 0x13540688e1d0bde 0x2342217c263101e 0x1f963c184931c7e) (w 0x1354440880d085e 0x22060d98156885f 0x10bc3b18e151199 0x30f62c58d9a885f)))) (q (q (q (w 0x202c6cdc61b18d9 0x384a217c805085e 0x2b845268bcb009a 0x37f6291857706c2) (w 0x26c526804d0339 0x57c0b183b506d2 0x37f468685e9095e 0x394c3ea82ff0352)) (q (w 0x67617e8de882c7 0x148c4584de9885e 0x15dc7298e550ede 0x135430c48b185fa) (w 0x1d426fec59f0ac6 0x32ac15380f50aa2 0x1dc43d784d508be 0x1dba2a8c2fd10c2))) (q (q (w 0x15440f388cd1bfa 0x15e4636861b0c4a 0x37a421782fd1162 0x1da2458c32f1292) (w 0xcbc4a48de91992 0x114471b4e1b9162 0x1d240d6845f01ea 0x20ec26a82fd1956)) (q (w 0x396e31287a70c36 0x396c41e81e71bf9 0x1da470d861b1076 0x10bc17e8de91162) (w 0x3692217c32f1292 0x1bea458c9b51362 0x154a4a4ca5f058a 0x13c42d6851d07d6))))) (q (q (q (q (w 0x6ac30685951b1e 0xb9c3e384bb1c2e 0x15524d8c5230f7e 0x77c298870f1602) (w 0x51450b81cf0cb2 0x1a42b985231ca2 0x34e435d4a5f8ade 0x3e40808d3d0712)) (q (w 0x265c44b859f09be 0x59452f880d069e 0x1a44a4880f0ade 0x40c44f87d6912f) (w 0x1dc23ebc89705fa 0x1be244bc76f1aee 0x1ebc6ed89ff0f46 0x1e8e2078d7711c2))) (q (q (w 0x1eb44ff8c331161 0x382c3ea899709ca 0x2a4444b88110f46 0x1f5c131895d04ae) (w 0x372c0ed8e388f47 0x265c40684511b1a 0x1f943d0880b09aa 0x1f9626a840f11c2)) (q (w 0x25743d187631016 0x257460087d704c6 0x28d23d1c7d704c6 0x1354207856f1c6a) (w 0x343a44bc2fd0ede 0x22c6204889f80c2 0x252626a85e11981 0x1c2408c8aab0299)))) (q (q (q (w 0x15bc4a487ad124e 0xa9c6e58ab703b6 0x2c0a493c5230ae6 0x167439c85550cf2) (w 0x14cc1bf81cf11e2 0x148c2b9832d1a7a 0x41c086856f07ca 0x227a1bfc2fd1182)) (q (w 0x23246d8849b091a 0x2e6c2ce85530696 0x2304086810706fe 0xf94291857305fa) (w 0xd469e437f8ade 0x1a5433c88951afa 0x34f201ac7150e16 0x226c44a8d7d1a12))) (q (q (w 0x16f41c082070cde 0x14cc2c581cf006a 0xd62b7832d0a5e 0xe0618d8bb10d39) (w 0xe243a78055111d 0x8fc57b86c5155e 0xdd40fc83eb07ea 0x154c2aa834b00a2)) (q (w 0x137c01a83810b3a 0x218c3d6878f06fe 0x249c2b783e51292 0xdec22885730a46) (w 0x189417e827902ce 0x12363eb87a3112e 0x5340ed806b0dd5 0x376a24dcdcb156e)))))))) (q (q (q (q (q (q (q (w 0x1d440d6849b122e 0x117c65587af01ea 0x189417e8e2909aa 0x126c5ec88608937) (w 0x1f5c44b82a7091a 0x3002246c7a305fa 0x91c459488f854e 0x16542ce85550aa6)) (q (w 0x12ec70b860d0156 0x23043ac80f505ce 0x186c17e816706fe 0x15bc3b9875f0a46) (w 0x15cc46686250eb6 0x2f7c20e873a8157 0x14742c585950e56 0x12ec3e381ab0c1a))) (q (q (w 0x6c45fe437f85ce 0x2bdc3628aaf0e76 0x7e41d483eb014e 0x154c02883750dae) (w 0xdfc1c0859d0aaa 0x2ac26584df006a 0x15bc1f286250eb6 0x148c4668cd90ee6)) (q (w 0x1f5c1bd84510ae6 0x186c3d182fd04f2 0x2f643b840ab891a 0x2ac664837f85fa) (w 0x1f5c3d1848d0c36 0x512055c32f085e 0x175c3fb442f80ca 0x1b5e2728e04891b)))) (q (q (q (w 0x3d40ef8e130aa9 0x1cae2918ba712ca 0xbf445c868f0dad 0x1b5e2e1829e8d1f) (w 0x2d7a3d1c4eb1b91 0x16fc30547d78156 0x227e1f98d2a912f 0x23262d2859f06b5)) (q (w 0x369410f85eb0585 0x148c7208cd9136a 0x16da493c57504ae 0x2ade18e8a35844e) (w 0x1cd43538e030e1e 0x167c2b186110e72 0x3d407c892710de 0x21cc21f84510f9e))) (q (q (w 0x34843da87e3105e 0x1ddc3eb88131c3a 0x2ad435e4af78156 0x1e8c28c46bd9b4a) (w 0x2ad625d842505fe 0x24bc353870b156d 0x114c724853f0e06 0xe162b1859f070a)) (q (w 0xc6c1df82271c65 0x1c3c35285bb0b6e 0x4fc4f786590cb6 0x138c2cf8563070a) (w 0x388c6da438589be 0x21bc2918575124e 0x34843da8af7070a 0x20bc439843f08a2))))) (q (q (q (q (w 0x1ddc40987d70fc6 0x77c48843858156 0x285c07a86a5124f 0x95c5b887cf0cb6) (w 0x102435c4ab79086 0xc0430782230b76 0x1a9418d831d05ee 0x196432d8b770e1e)) (q (w 0x21cc5b880690ade 0x204c55b8af7905e 0xe1442187770fae 0xa8469f43858156) (w 0x2c243e08de4956f 0x204c1c28b018542 0x1dda1c2c0ab0fae 0x6760558385033a))) (q (q (w 0x945ab8def0311 0x960d784bb05ce 0x1f1c17f8e110ecd 0x15d41a587970ab2) (w 0x237c437845518ea 0x1cdc0ef81e71326 0x6b447889ab0e66 0x117c65580f50eaa)) (q (w 0xbf4433862109aa 0x6743eb86250f6a 0x1156055838504f2 0x57c0468c950011) (w 0x6340c48dc30332 0x6bc25d82e7004a 0x12dc20f83d8804b 0x2a400985950672)))) (q (q (q (w 0xd841b480911062 0x15d42ac8cd911f6 0x77c437859d0a46 0x22ec13f88a90c26) (w 0x253c18d869d1136 0x24601281af05fa 0x27ec454857510dd 0x1a4c34a86d90e72)) (q (w 0x370c140833f1272 0x11540d7809101ea 0x1f5c0ce86250f6a 0x246055838505fa) (w 0x9fc0cccbab0a89 0xe1222ac1e7033b 0x22c41c4454597a6 0x29541c1c56f0706))) (q (q (w 0x41c08684531a7a 0x22c648182808faf 0xf942a284df0fae 0xbf441788730ade) (w 0x2ac0488843070a 0x2ae44c887e8123 0x1a8a1c2c5630401 0x1b8a2a2c0b10c8e)) (q (w 0x17bc07187850f26 0x124c60746e39242 0x2484371875909aa 0x2484371c0f51b7a) (w 0x2446d982a31572 0x1f5e1bd88a504c6 0x391243fc1e712d5 0x293244cc0d1101e)))))) (q (q (q (q (q (w 0x2e6a47dc36903ea 0x1d8c17e84d51c6a 0xc5411181d492d7 0x198c33a869d0402) (w 0xa1431786911136 0x21840f3856303da 0x2266679889893f7 0x2f6c3ae496b92d6)) (q (w 0x18c5e6475d83ce 0x148c71181629607 0x2c0c3a789fb0af2 0x189446087ad0996) (w 0x39c06d82fd0206 0x25ac3b78dbd1016 0x22943eb826301a2 0x58e048845106f6))) (q (q (w 0xa8c49086e31bc9 0x1dc42b789488dc7 0x1da43b18e2905fa 0x1b123ebc6e31132) (w 0x29dc20488650fbe 0x15cc2918035806a 0x235c0b284df10c2 0xbf408188c10ade)) (q (w 0x20ec431880b00d2 0x1b8c06887d70ede 0x58e0488163065e 0x58a371c8cf0a15) (w 0x224c60747d7863e 0x54c0ab80f50366 0x167c704874300ee 0x1f7e26a880d0ac6)))) (q (q (q (w 0x1541d9853b1735 0x3d42a8815312fa 0xa9c09c845f0c4a 0xa9c3ef82fd09aa) (w 0x1541d945519caa 0x3d43ae47df82a6 0x218417e85630fbe 0xa9c72a85511016)) (q (w 0x15463eb8163065e 0x1dec618840f0f11 0x115c44a86ed18ea 0x3d44088451135a) (w 0x1dee1528de50236 0x47c3bd8b090e11 0x15441978de5022a 0x27b23bdc163054a))) (q (q (w 0x1f9440247d783ce 0x333c41e47e5854e 0x32ac3a481ad1c6e 0x2e6a44cc2fd0f4e) (w 0x126c62188a58b3a 0x230431280f51132 0xa9c22887e505fa 0x190422c449b89aa)) (q (w 0x29c4128824f035a 0x29342aa874f0696 0x80410381df00ce 0x15cc6228ddd039e) (w 0xa9c22885390a46 0xd3c59746418ade 0x26dc32088610fcb 0x1a743508895125e))))) (q (q (q (q (w 0x15bc31287ad0636 0x126c41d880b05fa 0x58c2a8832f0ef6 0xa7c0ef81fe82c7) (w 0x1dda24dc0f50276 0x20bc43980911c8a 0xf467f810e8aa3 0x1be449a8c0f0d4e)) (q (w 0x37463a8493058a 0x95c3cb827101d6 0x24413c82a11022 0x31d2075c13909aa) (w 0x14c6f7410f922e 0x90411f89710336 0x2f4061808704aa 0xbfc3b380a10836))) (q (q (w 0x21d20cdc1a700ee 0x103c2b7838d13e6 0x1f1c3aa819b1086 0x8400c86211956) (w 0x43c3cb80ef002e 0x189407a810d0f6a 0x3ac40982fd1182 0x154409c842704c6)) (q (w 0x11440b1886709aa 0x392c10340eb8122 0x43e1518c0081df 0x20320b1ca190ed1) (w 0x16dc3d0859f1362 0x19e445d87150c6e 0x1a42b782070cde 0x25742c58529100a)))) (q (q (q (w 0x18340e78c6d0546 0xb9c5b085c304e2 0x98c30d84bb11fa 0x90669e83828337) (w 0x43e0cd810f1451 0x2d84306852919f5 0x66e30d84bb05ce 0x23040b284df0069)) (q (w 0x1e4429185730ade 0x366c0b1806918ee 0x34407181030f26 0x396201ac2fd04f2) (w 0x1f943b841638c36 0xc6c34e892f1776 0xbf401a81630ade 0x3ac048810f0336))) (q (q (w 0x36140a84035865e 0x3ac4478034821f 0xbf46674035865e 0x66e2d38b9a82c7) (w 0xcbe0d587a30a39 0x6660f3819912c9 0x2b5c1c1c4cb132d 0x9c439389b510de)) (q (w 0xa8412b811b143a 0x114c120451d8fc6 0x3424140861509be 0x226c44a88bb1342) (w 0xbf418d869d0d42 0x2b1a120c51d1026 0x2ad436b80930b2a 0x1f8c6da8da503e2))))))) (q (q (q (q (q (q (w 0x1d9a28ec1ab05ce 0x1d5417f8aa70486 0x204c17e81031606 0x20c410f8c730a3a) (w 0x6340af815b02ba 0x12ec3f181ab0312 0xe0c437415f85ce 0x36d46d28e410346)) (q (w 0x204a1c1c7e304ae 0x19bc44d838311d6 0x20c410f82070146 0x56c0ae80690ade) (w 0x6ac0af81891086 0x75c0ed8ae50f6a 0x12ec1738b53039e 0x1f8c04887771b72))) (q (q (w 0x57e213803501d6 0x29a443a8b4d0cdd 0x23a1c1c56f1182 0x1c3c348408f8b2e) (w 0x104c2c582810b7a 0xb453487550a6a 0x20bc00b81db010a 0x2162b7817304c6)) (q (w 0x34f400c898f10e9 0x660648a6908a6 0x146405b83cd0125 0x23c0428dc3029e) (w 0x6d40c6843f0a46 0xe0c26584bb05ce 0x18943da80251086 0x57c408881305fa)))) (q (q (q (w 0x20bc213826302e6 0x21601a80eb0122 0x21bc0f6801918ed 0xf941c184df010a) (w 0x1ed401288430ade 0x2044409862505fa 0x20bc439809102e6 0x109c131803501d6)) (q (w 0x29c0fc401982be 0x38441b083fb0ab2 0x20c405480130832 0x370c3d1894f16ae) (w 0x148c2ba8e23133e 0x21ba012cab7035e 0x1a7445d80251152 0x2adc40982fd0636))) (q (q (w 0x15bc1f28240804b 0x21cc0d780251086 0x57c21380eb105e 0xd400c879701ba) (w 0x2c0440940198122 0x57c00c87b50c4a 0x1fda00cc427006a 0x16b41ba40259972)) (q (w 0xe3c1e38348806b 0x662e78018810b 0x167414f82f10c2d 0x3d42ab85590b8e) (w 0x22ec4e184570696 0x87a047c4d5112a 0x1fda048c9b5165a 0x177c42140a78abe))))) (q (q (q (q (w 0x2de58689bc8153 0x37669d819b126d 0x372075c0f90f9d 0x1dd20afc2c7059a) (w 0x40422b419b8d6a 0x1a74464899c83db 0x90626a831b1736 0xa064288e531091)) (q (w 0x2a641d861b0151 0x30ea01bc03703dd 0xcec2ef852f0bfa 0x34ec31f87388707) (w 0x3ac5cd862f0c22 0xf3602e805709aa 0x1be45778b251a59 0x194c32e891d1176))) (q (q (w 0x51417b83010caa 0xf3626a83cd1736 0x641c1881b109a 0x310c2ce85730a46) (w 0x289470f8a1687f7 0x205c41f83cc884f 0x310c2ce83fb084e 0x148c1c1828087f7)) (q (w 0xd2c5d2451d8ae6 0x1ea451d878a8aa3 0x201c4248c210c36 0x2a22acc5730a46) (w 0x641fd851d14be 0x10cc3b343fb8ae6 0x87c1b085eb13a2 0x267c3f18a790aa6)))) (q (q (q (w 0xcec2978977045e 0xf322d3c5750a46 0x20bc43985a70b3a 0x19b22d3c01910a2) (w 0x255c583823908de 0x28942078a1713be 0x1b0438786f90ade 0x1a40a286590cba)) (q (w 0x204c43985a71086 0x169e19d8c048473 0xbc414e8af71a09 0x77c44a86a50636) (w 0x2dc450b86530cb6 0x2a7c2e48a928c7f 0x1c9c6da8347089a 0x18fc42146418fc6))) (q (q (w 0x214411c88670b4e 0xfec15788130032 0x1fbc21387f48473 0x1fc42b9838319f6) (w 0x148c00c82390ffa 0x237c26a850a8473 0x103c2ce85bb0e26 0x1da43b78c430ade)) (q (w 0x1dac2b9838319f6 0x6429182390eee 0xfee508850a8473 0x2bf2213c4351225) (w 0x2d640a2463f8b16 0x1fa232ac0690ae2 0x18cc586466d8ba2 0x1b5e2e887f08d6b)))))) (q (q (q (q (q (w 0x1dd60e581c90535 0x87a3bdc5d10ec1 0x16cc30847c783e6 0x223e69d831a8b67) (w 0x223a44cc5d10471 0x19740a2805d0c5e 0x1c9c39182210d4e 0x1fe43f5879f1912)) (q (w 0x3e408087751132 0x176415780f501fa 0x197409f866d0472 0x19b611c8c890e46) (w 0x68a393c5a70f11 0x25da44cc4f10142 0x14d2464c5230aea 0x2322467c5950682))) (q (q (w 0x19b43bd48fd839e 0x12f43b342398472 0x254467f466d8956 0x104c6d586588ef7) (w 0xc5a217c42f00ca 0x1e2a49ac13f1aca 0x24da4a7c4b30976 0x323a4b5c2c905a6)) (q (w 0x8246d14971912a 0x18bc447c88f063a 0x13540cd888e931f 0x26b60958e40933b) (w 0x8e24d8c2cd0639 0x226c47548a7914e 0x8e44538653137b 0xe240018d7e914f)))) (q (q (q (w 0xd2c1f983750ade 0x148c2b98a4d0aaa 0x17443bb49f386f6 0x284645389fb8ec2) (w 0x286613c82a91801 0x1ccc4c98a511499 0x1ce434a896503be 0x284450c876f0db6)) (q (w 0x383211cc239114e 0x16fc6ec48a78982 0x28662e888669423 0x16fc2e18ba114b5) (w 0x277644a88bb13ba 0x38451dc5d10f2d 0x6ac106864094a3 0x204c3f187b51c2e))) (q (q (w 0x13942598a510ba2 0x81a528c2af0472 0x1c9c0348a5b9ae2 0x322439186a70cf2) (w 0x1c9e07087970ada 0xee400780130649 0x190252fc3470682 0x1ed2320c4b30356)) (q (w 0x1a41068641115e 0x204c3f188431c2e 0x294439385a70ba2 0x24c2320c239055e) (w 0x244c4b981df1b52 0x1c9e260883b1442 0x3640728057131d 0x22bc47e8206915f))))) (q (q (q (q (w 0x208c433856d0e4e 0x19e4070878f10c6 0x2b9439187ad0d4e 0x190440588671912) (w 0x2142320c239055e 0x6432087278ba2 0x341c18688a68c83 0x229e44a84d513ba)) (q (w 0x2a4c04781c91a01 0x22dc2e085c90a4e 0x22de2608913089e 0x130445381f31939) (w 0x223c6df8142914f 0x39434e8653115e 0x18dc3da48fd81b2 0x20bc47e88bb116e))) (q (q (w 0x28ec2e8881310e6 0x190411c82af01c2 0x263a31bc0190e4e 0x190606c80e50202) (w 0x13ac45bca5f089d 0x1641a8889093bb 0xd601a85569123 0x2940fb812b00a5)) (q (w 0x297c192807d06de 0x19fc226808b010e 0x2a7c2e085e9031a 0xc92043cd0105c2) (w 0x97c095844d068e 0x21c5498ad70b92 0x13c44ee40878356 0x30d447e4087810e)))) (q (q (q (w 0x21c3da80fd09ca 0x20bc4398019129e 0x169c07087970fc6 0x188415785d11026) (w 0x6439382390c6e 0x2c432486f88117 0x288407a8acc85c3 0x197433c81430636)) (q (w 0x1fbc39180690d4e 0xabc2d38c890ada 0x1ff43f480190fe2 0x103c60946378116) (w 0x5e44eb4727973a 0x15b43908b3d11be 0x1ff411c87811912 0x275e04586370fea))) (q (q (w 0xabc64488a70e31 0x1fa43dd80190fe2 0x1fd43fe8ae50f3e 0x18de4eb808b0c6e) (w 0x13e4453c1011c85 0xc7418d82d31a76 0x322439186a70cba 0x24c24ebc7eb0ff2)) (q (w 0x1cfc38e81f70256 0x275c3c082af010e 0x1fc411c86210966 0x1e7c3f487bb0032) (w 0x18dc04587fd15ca 0x22e0808890810f 0x22bc0ff81e51c5d 0x2b8c33a869d04ca))))))))) (q (q (q (q (q (q (q (q (w 0x21cc5d386911136 0x9e406881030ba2 0x1ff231bc0d901ca 0x21c11c86371916) (w 0x7060e881c0810f 0x18de5ce8c3b0fdd 0x196c33a86a514b5 0x15bc448c1430cb2)) (q (w 0x2eec41d89d780d2 0x1c24019835a93bb 0x109c227833d08b2 0x14e427189dd06f6) (w 0x2eec070878f0982 0x225422b80e501b2 0x289c0ef89f286b7 0x277428e80a893bb))) (q (q (w 0x26844db851d8ae6 0x114409d86410d42 0x21c2ec82390032 0x14724f9c8631046) (w 0x1a7433786bb115e 0x208c43189f306b6 0x8e400c84511776 0x19021adc0870bb2)) (q (w 0x142c19086f90d4e 0x4ec26a840f1346 0x130468043218ade 0x7cc19087890f4e) (w 0x15cc0478e0f0392 0x135445d8b6301c2 0x270a28ec97101fa 0x74424d43238646)))) (q (q (q (w 0x9043508d3b136e 0x404072862f0c82 0xa24146832301b2 0xdec2bb85e5011e) (w 0x22ec5b189710a3a 0x22ba24dc4d5112a 0xc9a28ec83f102e 0xcdc21a84330772)) (q (w 0x11241b08369067a 0xe862bb83a10746 0x103c24283fd0a3a 0x50c283850b00aa) (w 0x135437686530d3a 0x205c320451d8936 0x72419448af907e 0x171421a85571556))) (q (q (w 0x112422780290722 0x22ba1d0c5770742 0x12141fe83a1081e 0x1bb428e85070a16) (w 0x126e26a849b0d3a 0x25c41908a7b1009 0x34440782a911fa 0xd6c04382390936)) (q (w 0x114407e855886b7 0x642ec828101c2 0x20dc034856f1122 0xa0600c85d90502) (w 0x7fa190c32112e1 0x1a8469d89b703a2 0x4ec320862f0482 0x23c0ef89710202))))) (q (q (q (q (w 0x23f419088370aee 0x201c06c80e50502 0xd6c00c884d1036 0x2772047c239010e) (w 0x2e9c34886750d82 0x23c081845100d2 0x15dc4c64241810e 0x23c13c82411076)) (q (w 0x40c22f80871776 0x103c371408f811e 0x15bc432424189aa 0x4045b680210503) (w 0x142c37889a10482 0x90626a87eb081e 0xcdc61783ef1b0d 0x15dc1d085c50866))) (q (q (w 0x1fd43f78913089e 0x9043f884c11776 0x645dd87f50f02 0xb4c16480dc8483) (w 0x40427c8321863a 0x1be437686a712e2 0x1fac3fc840f0a16 0x2eec3fa824109aa)) (q (w 0xe3c42d832886b7 0xe8419e85c5086a 0xe3e2bb844f0892 0x37422b810109f1) (w 0x1bb416982c9112a 0xe3c242850712f6 0x1fe4120835b0fde 0x1fd426a87bb0fd6)))) (q (q (q (w 0x379c00c87f11776 0x8e40438bbb0fea 0x10cc52f4087811e 0x9e406881c0811f) (w 0x706132820681bb 0x906353867914b5 0x1be450284530a15 0x103c4eb82410d8a)) (q (w 0x361a132c56f00d2 0x3c21adc4ab097a 0x3c60b386230c96 0x16f42dd85911a4d) (w 0x2d721d0c6cb0812 0x114e1de850b0c9a 0x393224dc08713f5 0x3602010c56f0042))) (q (q (w 0x103c47084d5112a 0x38d42dd451d8042 0x15bc207851d0e16 0x126c13c8bbb0ede) (w 0x239228ec0870472 0x8408680c911ee 0x13540b382fd08be 0x2eec3b78773081e)) (q (w 0x1d8411c851d0ec6 0x25ea11cc49b010e 0x12142608759059e 0x2eec3b7875f071e) (w 0x1da42bb85e50552 0x1dbc26a87610472 0x643b5849b1776 0x125c4834239810e)))))) (q (q (q (q (q (w 0x126e20786c2871f 0xff452f83f70a31 0x154023838d0ab6 0xcb408f81f7029e) (w 0x38ac455438d889e 0x16ea28ec02d0052 0x27c4209859d0e26 0x11c1c687550ab6)) (q (w 0x53c0fb856f00d6 0x17142e887c11062 0x10cc51d81b50a3a 0x12cc2278449086a) (w 0xe340dc87548a3b 0xc5435089a1155e 0x20c40fb829f05e2 0x15bc227832d0f82))) (q (q (w 0x147416785d1068e 0x17242e284350866 0x28642598449089e 0xfe4029438d8472) (w 0x47c0fb855b001e 0x1cfc1b4833700de 0x10cc2e887e31086 0xe3438e8c050b8a)) (q (w 0x1c4219bca190472 0x301438e8435068e 0xe340fb8910871b 0x18dc2e487230d4e) (w 0x1fd425987fd0e3a 0x139454a438d866e 0x3d408d879f0c6e 0x1fd43fe84b3071a)))) (q (q (q (w 0xaac19bc239066e 0x1e5c39787b4871b 0x6bc0da85d11026 0x8e419b838d02a2) (w 0x1ff464587e8871b 0x20c21c6c337071a 0x10d460285d1068e 0xfbc00743f98e3a)) (q (w 0x139465043c7878e 0x204c5d387b50d26 0xcdc1fc81190ba2 0xfe61c680f50472) (w 0x44c08c8cb10e21 0xfe43f486250f3e 0xcde19b8239071a 0xcde19b8a190fe9))) (q (q (w 0xe36103867104cd 0x53a1fcc5730d09 0x24c526806b009a 0x1c246868d1906de) (w 0x170401683d31952 0x244c213844f18ce 0x1e3c2608189031a 0x1caa049c2c5059e)) (q (w 0x1a743d6889b0ae6 0xbf457183150216 0x114404983f91016 0x16742b78c608127) (w 0x15cc1c185551076 0x77c0d6874f0a46 0x1c3c45c89650f5a 0xc6c34e86a31136))))) (q (q (q (q (w 0x24c1fc880b05fa 0x8e419b8bbb0fea 0x24c36b88508127 0x24c4248bbb0032) (w 0x10cc223410b8032 0x1f3a28ec4ab066f 0x1646081855981c2 0x1f1231bc10313f9)) (q (w 0x19442146419136 0x10cc2e540658eaa 0x192e0e581cd0772 0x1132338c2cf0f05) (w 0x4c004800f0652 0x1a4e2ca8a5f0772 0xe2a371ca150289 0xd3c370470992c6))) (q (q (w 0x1cae0348c528e27 0x31fc0a148af9086 0x23de2e887f491c3 0x156a47ec1e718a9) (w 0x258e2d681f506de 0x29224bdc4190a2d 0x12cc659498d8b82 0x17a4576851c9347)) (q (w 0x1824293898c93af 0x29224c6c4b3189a 0x12cc52f8693192e 0x27761dc83288d27) (w 0x27ce2b785631079 0xc724fdc4e51ad1 0x125c2864a1592d6 0xc6a51dc4071433)))) (q (q (q (w 0x162250aca1505f2 0xc6a2c4c4f901d6 0x193435b4a498602 0x2ca2190c3bd0642) (w 0x26740cd820b0cd6 0xf64e18457007a 0x2cf20cdc5711251 0x2946162899d8ada)) (q (w 0x16cc1908dd10079 0x2e3c28582fd0806 0x17bc4ce8a490e4e 0x237c39186790d4e) (w 0xc8c38f870f0e42 0x22ec5b18b65112a 0x13542b685db0e32 0x1e3c27e88f6807b))) (q (q (w 0xa8408d8ab88643 0x296e17e8d548b67 0x25ac30781ed0b11 0xc6c524831d0b6e) (w 0x1a9c32e88950e1e 0x176c39187190e3e 0x162c52d8d890ede 0x160a0f6c8631046)) (q (w 0x1c8c6d28da90cf2 0x1dbc57285db0f5a 0x76c52d880b1b12 0x170c13a81cf03ae) (w 0x17443fa81ed0c0e 0xf4528856d0faa 0x286201ec03d0642 0x1a5c25041ed8816))))))) (q (q (q (q (q (q (w 0x128602e886c8643 0x11e22c1c05d1625 0x21b422c447980ba 0x1626169831c88b3) (w 0x14d234bc5750745 0x33a401e4a198b8a 0x141a53bc50114d3 0xca2549c4cd0916)) (q (w 0x122c5864a95801e 0x2c9254fc50b0a0e 0x35cc2ed4aa78b3e 0x2ade35b8a14956b) (w 0x2ada563cbfb0bb5 0x3643194acd83da 0x103c5a24aed81ca 0x2c1e2e887f695ef))) (q (q (w 0x1fba589c2390ee1 0x190438c4b298ad6 0x2cbe0048328965b 0x2d163fb85650fdd) (w 0x28325a6c2fd1251 0x29dc47b4a0d869e 0x1f944dc8d8891ef 0x1c8c3538a770ede)) (q (w 0x1f962ed8719125e 0x73c22785fd0a6d 0x1a45068207065a 0x19e44f888f70fca) (w 0x20ec2ed87230e42 0x15b453b8861007a 0x34e201ec5d90af6 0x176c38c87e58b3e)))) (q (q (q (w 0x2d5e113831c91ef 0x21b43584b598e0a 0x2d762c18143066a 0x10240f480230439) (w 0x8765b58a27040e 0x2d6247bc56d11ed 0x37442dd83bf07be 0x225445d870f164a)) (q (w 0x1c8c38c871f0d4e 0x205c5acc59f0bb6 0x23de2b685ef11ee 0x90c0c44b07960e) (w 0x30c04a825505ce 0x1ac0dc841d017a 0x2abc4128751013a 0xd041a38cd914be))) (q (q (w 0x30142e28433065a 0x15ec3b88b070892 0x27c43ec84b30bb2 0x23dc41e85db0e42) (w 0x219201ec56d007a 0x341204ac5bd1816 0xbdc180829d0d72 0x23ac406831b05e2)) (q (w 0x209c15787f703a2 0x25aa04ec13910d6 0x29246a2824389f2 0x1e445ae8655063a) (w 0x254204809d1716 0x289c10381df039e 0x1c3c01e813900d2 0x197433c889513e2))))) (q (q (q (q (w 0x1c8438f86a70d2a 0x20f42ed87230e32 0x15ec47b882710d6 0xf62ec80190ada) (w 0x89436a8417040d 0xefc1ef87050cfa 0x1c8c33c8dd10b76 0x2c9438f870f112a)) (q (w 0x176c38c88bb0b3e 0x17bc0b38b58812b 0x4ac14f409d8abe 0x36b41c38094844b) (w 0x1c6438f892f0e1e 0x17bc2af809d0bb6 0x25601e837b14ee 0xf404a85a710c1))) (q (q (w 0xd5c22d403d94ee 0x38b46d740958202 0x2b7c048409d8412 0x3040208a1a8123) (w 0x26d40484041818a 0x3060fb82248123 0x182a104c5ff1671 0x8962e185c9194a)) (q (w 0x182c157c52d04e9 0x2d4c112827086af 0xe1e1a38534844b 0x24e01e8a770125) (w 0xf7e19289631369 0x36641508c690f7d 0x1a9c1ab82c507be 0x297c2b685db0e46)))) (q (q (q (w 0x172421a8433068e 0x148c2248c050b82 0x15b45a643578966 0x9e41568225058a) (w 0x24c1ab84b30bb2 0xe1a112c03d14d2 0x26b43ad438783b6 0x105e35389b887bf)) (q (w 0x31c37b877d07bd 0x8d401b86670c4e 0x2bfa01bc7630a72 0x17ac305858b0a52) (w 0x16c0ef8037043e 0x95c103820100c2 0x12cc01e85230ec6 0x1c8c33c8719039e))) (q (q (w 0x5fc2ed871f0e1e 0x35b404981d703b6 0x73c2ed87230cf2 0x8945288b530ada) (w 0x29a404983570bb2 0x26e413a4037807a 0x176c39186a700b7 0x72c0e382258ada)) (q (w 0x1b2201bc093006e 0x77c14f81250256 0x75c0ed82011b4a 0x2d4c12b87c9039e) (w 0x2b9439187a70cf2 0x2014528856d0bb6 0xd5c01b87691916 0x29a401e85d90126)))))) (q (q (q (q (q (w 0x176c4de8718806f 0xdc2d38a68807b 0x24e1328a24806f 0x2912132c2f7120d) (w 0x16cc3da4357890a 0x1f8c17e83031026 0x116e3198a9e87bf 0x19d43528927144d)) (q (w 0x2132296c6590cb6 0x173443b457b8b9e 0x17fe2e887f88b4f 0x2132333cd6f0539) (w 0x4c363467d8bae 0x1fe235cc00f0012 0x173c43946d58baa 0x1df621884628def))) (q (q (w 0x23ae09188870bfd 0x184c399871b1911 0x23ae2c088eb05e2 0x203c47582a10bfd) (w 0x23ae2ae8b168bff 0x356c17884cb0c2d 0x153c23448f7853a 0x185c45484cb10d6)) (q (w 0xc7c6b749278b02 0x119423384f5003a 0xc0c14c87b10b92 0x22ec47b892705e2) (w 0x218c34288eb0e16 0xa94091858119ea 0x153c18f8376803b 0x11942338cd707e2)))) (q (q (q (w 0x48c14c85c90d0a 0x2a4443548eb854a 0x18662c0855d0c32 0xa9430c88cd0da9) (w 0x21dc47582f103be 0x313c2a14619803a 0x1a142ae854f10d6 0x186426584690696)) (q (w 0xbc40ef81230b02 0x95c36a454391d6 0x7443b85430536 0x21ca00ec123054a) (w 0x76407801d0bfe 0x21cc58e8e3b0ff1 0x12cc42680e30b9e 0x146c11dc5010476))) (q (q (w 0x1ec409788988a87 0x318417883030ea6 0x1c7c45d870f0c26 0x21cc2b58b9d0e32) (w 0x150e2c085430c36 0x147c426861b0ded 0x20fc1af84190efa 0x366c43945438a86)) (q (w 0x17fe1af877d0af6 0x16dc23489f70e29 0x157428b806907d6 0x15fc30d85df0476) (w 0x6c43d8423b8b02 0x184c63083030ea6 0x1c6438f88bb0e1e 0x21cc2b58581173a))))) (q (q (q (q (w 0x150c2ff883f0476 0x203c42c801d0ee6 0xa8c55e86c68477 0x21343fc8cd304ae) (w 0x21cc68885d30baa 0x8ec2a1c8770b4e 0x216211dc80f10b2 0x1ae22a1c80f0a86)) (q (w 0x15ea2d3c4a7096e 0x15ee2a18859196e 0x17041e5c3cb0d71 0xf2a2ffc46518ca) (w 0x1c221e5c5c1086e 0xd2c1c9883f00d2 0x17fc07a83cb08c6 0x145c2ef83fd0aba))) (q (q (w 0x169c2bd88730c36 0x743b9823b0a86 0x16045f3423b90b2 0x8ec26584ef0f62) (w 0x4c4363423b90b2 0x4bc14c43cb8252 0x184c26e82f10f62 0x2ae22a1c58116c6)) (q (w 0x1ce432e814301ea 0x316441f80690a86 0x95c42c87dd0546 0xf2c5c184668a87) (w 0x2b2c5e28cf10956 0x2bda1e5c4310fba 0x15ac2ed871f0e1e 0x21dc42683cb107e)))) (q (q (q (w 0x150c43985cd0b9e 0xf2e3b9886310b2 0x132c22484851711 0x10c4233846301ea) (w 0x150e3fc80690cfa 0x1ec409789470cf9 0x15ee3fc84cb09ba 0x15ec1a5806913d1)) (q (w 0x150e41f8543107e 0x15fc2bdc56314e9 0xd94435834b0b02 0x11a409787b08b4f) (w 0x19f22ffc4cb09ba 0x3a409f46198862 0x19f4463884c8cfb 0x2e4c23386c701ea))) (q (q (w 0x2d8c39c865d0c32 0x150c2d385ff14ce 0x8ec43183cb0ff2 0x203c42c801d0ee6) (w 0x8ee2bb8552803b 0x1fdc2ce85231aad 0x22ec17d88a90c26 0xb5c43e869d1136)) (q (w 0xcec4ef87ee8797 0x162c3fb8c370a87 0x237c13f85f303ce 0x1a7c352889b1146) (w 0x174c3f883170d3a 0xa9c09c895d05fa 0x37122d3c2d70932 0x14414281f901ea)))))))) (q (q (q (q (q (q (w 0x148c2a9855503be 0x23c430984cb0b3a 0x1fdc34e889b1176 0x6bc17e8a81062a) (w 0xf2c3cf85a70fea 0x1e043ff895d05ae 0xa9c15285dd0272 0x17fe0f08bd48797)) (q (w 0x185c12782511559 0x29342aa859d14e2 0x2e9c4b280f503be 0x1edc4388523035e) (w 0x22ec2ee85d510d2 0xc5434e889b1a6e 0x229230cc3cb0e8e 0x77c4a385550996))) (q (q (w 0x214c5d3896501ea 0x21c442f85230bae 0x1a7444d88b90bba 0x18642ea8747062a) (w 0xc5434e889b1a6e 0x18c417e83cb0e8e 0x339a30cc3cb054a 0xbec1db467d8ade)) (q (w 0x154c02881f8876f 0x5f40b441f98aaa 0x18240c880cb056e 0xeb41d8842882d3) (w 0x31920c8c4a707d2 0x146c2f48c6f02d2 0x10cc0c84169894e 0x5a442e419190a2)))) (q (q (q (w 0x145c0c880190d73 0x1b1e253851b0362 0xeb41d88c6d0851 0x146c0d885170d8e) (w 0x294430446c7894e 0x1b1e36384a70bd2 0x33fa36ac2910aa9 0x167c2da87150d4e)) (q (w 0x162c65c88570ac2 0x20e43048605058a 0x17a40b4885d0f56 0x1b1c253851707fa) (w 0x6ea2dac5cf0032 0x2174637860902fa 0x17a42da842518da 0x1b1c25385170a36))) (q (q (w 0x1ae20bec5cf0032 0x10a42e7801918da 0xeb41d8817d0372 0x5f625385170a36) (w 0x146c1d683b10e89 0x1c720ddc4a70a2e 0x2b9442345b58866 0x16d43d4876b0d73)) (q (w 0x5f40b486c70376 0x1a8c2b6843c82d3 0x162c6368191063a 0x17a43048605058a) (w 0x145c0b4842507fa 0xe2a0b4c17d094e 0x19744f88143176e 0x172a0bec7230e42))))) (q (q (q (q (w 0xa7a0c8c1cb039a 0x643f941bb80a2 0x6436644258fe2 0xd7c231443d806e) (w 0x1816276897a8b6b 0x8b6298822d15a5 0xca22dac4ed0b69 0x7243e346c7979e)) (q (w 0x2c237bc5230ab6 0x64288474582f6 0x175c3884753971a 0xfac00783768f63) (w 0xee41928d588f8f 0x5bc288800f0026 0x13b4160416f8846 0x21f627481688583))) (q (q (w 0x2e1a36bc5cf0dad 0x15846a1489980d2 0x4c409483249147 0x95c6da829e914b) (w 0x231e2ea887a9173 0x154a475c6210c19 0x1322493c5230ae6 0x25ee227844b08e6)) (q (w 0x1de3a080770fdd 0x297c4d6c4b1088d 0x27a624483a6937b 0x10e412f812901a9) (w 0xc9c194846293ef 0x1a9c32e89349437 0x38c15685db0e46 0x7240e585d90272)))) (q (q (q (w 0x202400c8806926b 0x1a04383859294a3 0x45458486cc94d3 0xa943e68c0d1572) (w 0xb3c59f4a7784ae 0x2abe2b98532955b 0x278e4298a7713c5 0x2ae60338bb3040d)) (q (w 0x211a56fc1b30e95 0x102c5344af79a52 0x8042dd85b703a2 0x77c6ba866f0e16) (w 0xbc417b8301053a 0x2bfe2b1884d1736 0x2bfc26584d515ed 0x214c67a88491552))) (q (q (w 0x29dc3f882a50f9a 0x1fc42ea83f91096 0x24e441b4af794ee 0x35dc20a878b15be) (w 0x60256fc63b155a 0xa9456f4181869e 0xfe44258a770fe2 0x46c3d48123108e)) (q (w 0x2bdc08a811f0d9a 0x212467a89e287f3 0x32f40a143f987f2 0x24e1a7809293c7) (w 0x22324f1c0f513c5 0x212253bc14301ea 0x155a56fc019006e 0xd9457bc1c9039a)))))) (q (q (q (q (q (w 0xdc2124aff8fa2 0x7242ad4b078fe6 0x374c2984b39839a 0x34941884b4d8a66) (w 0x1b4c15284ff0eea 0x85400680070022 0x1d7c3f1882b0436 0x15cc6db8a4c8623)) (q (w 0x1f8c18887d90ebf 0xc4610a81cd0392 0x29f23bac4310321 0x346754b5d8846) (w 0x1f325afc1cd0392 0x17343f34b618b9e 0x2d963e8843d16c7 0x2ce2273c6e909cd))) (q (q (w 0x307423346e986ca 0x2ce621881231a3a 0x72c2e882250f75 0x165429a4225838e) (w 0xd9e25c836696db 0x2fca112c2250621 0xfac1bb43118996 0x7340e3898a970f)) (q (w 0x2e266f08ce69317 0x15845c5c2fd0b3e 0x14c44c5859a9727 0x281652a8a049743) (w 0x1c3c393860f19cd 0x20c42b585db0e3e 0x183e0068011000e 0x1bac2cf85611711)))) (q (q (q (w 0x2e960068011000e 0x7242ad834b1409 0x2e225d5c225039a 0x29c457b4bb38aba) (w 0x2e945d5859d1766 0x2dec3ce4ba5842a 0x4417e83030da6 0x72400680070396)) (q (w 0x2eae5d2879d85e2 0x1f645d5857316bd 0x35dc5d2860f06f6 0x183c3ce86d08c1f) (w 0x2e940068011000e 0x71c1078ba08c1f 0x9d43dd4b5f839a 0x6441d885ec9743))) (q (q (w 0x2e96218821b18ba 0x2d525d5c59f17d1 0x2b2a374c6e907ee 0x167c26588d1090a) (w 0x183c3e486e90dd6 0x118c00680070022 0x10c430787c906be 0x44003843d0da2)) (q (w 0x12ac56546e9801a 0x1f2467886e90772 0x20c421e86d10c1e 0xee60068011000e) (w 0xd662a083590a7d 0x1c41883b916c1 0x20c45b1800d0022 0xee60068011000e))))) (q (q (q (q (w 0x17bc374c57916bd 0x2ece1dc860f0f92 0x15e44bb85d70f99 0x183c3e481cd038e) (w 0x1745c84bb78772 0xa8c36982fd03ce 0x6457f8a6f0dd6 0x442bc89770f9a)) (q (w 0x7340e3800d000e 0x2ecc3f3860f0f92 0x2ece5db87bb0772 0x17941518d530da5) (w 0xee40068011000e 0x15dc11c8afe976f 0x1f2437483b8978b 0x2edc57f4bcd8c1e))) (q (q (w 0x183c3e48577178a 0x2f0a307c1390772 0x1f743e18b0b0b3e 0x3fc45d870f0c66) (w 0x22c434e86a301ee 0x2ecc3e182fd0636 0x445e6860f0dd6 0x1baa07bc00d000e)) (q (w 0x22ec5e6860f1152 0x1c008831b0d3a 0x170432540ff801a 0x30c48980890142) (w 0x1dfc02a81a9018a 0x384448871707fa 0xf343668e0907f6 0x1f4409a801909aa)))) (q (q (q (w 0x1c4412a879d0b3e 0x13fc14f82a301ea 0x3dc36980ff05e2 0x4e45e6860f0dd6) (w 0x1c0e58011041e 0x1f0c10a81c9001a 0x30e11283b90fba 0x158c3ec860f16bd)) (q (w 0x30e061855d044a 0x17b207bc4b5089d 0x64410d8ba509d2 0xf2428d40ff8862) (w 0x7340e4875e826b 0x174c3f34191842a 0xb445d041cd8f9a 0x83e0e381cb058a))) (q (w 0x15ea10ac0e10df5 0xf9410dc4df0b1e 0xd3c4cb82f70602 0x3fc3e8859f1502) (w 0x1b242ae81cd041e 0x1f0c3f386e916be 0x64437580c30faa 0x3fe00680070022))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,207993875794555023565875363844),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,16979255381),(14,7181353014),(16,53331213066245),(18,1153058405884936244),(21,12080947341),(26,4848070369274782622717380973084806),(27,139102516093015),(28,9297870650066969813079),(30,544992735355396121),(31,1062973770028187789),(32,515043509127696021672181244044),(37,1035941177416278159),(45,175934008606884),(50,9150485859658302169097),(59,6641516992599805034512),(62,109961364504713),(63,123159329702032),(66,954878033323925636),(67,9335092931777203462169),(69,423386198627786759),(71,117112150016197),(72,77380587498728999716429986),(73,3800466176181677760537),(74,12618036868861837647879),(75,8191210140627843072015),(76,9961593115210722435078),(78,911161349673200055890777489455),(83,1035926878462746676),(84,76473745614119075423453256),(85,31435871762645741338148902),(91,129672347174268019105546306),(96,8523251546600273862791),(97,1335393),(104,1491011),(105,117661972979867),(110,51509734987502575441508606129532452868),(117,423386195406520339),(118,810733705034899477),(119,3837359656632179785736),(120,25388475337673277540712452),(121,153937332346885),(123,123709353918621),(127,16913473699),(133,1139537711398125655),(135,103369946699529979484102729),(153,14295908557),(154,9445746397715266904224),(155,7896021713497137275014),(175,1819512529882685493),(177,6912983095),(178,468422195304538120),(179,548888),(180,1153060607929073883),(181,1013428127148531847),(183,626465669999504546960073957460),(190,7647018130941633363885791708913672),(191,8120770627),(192,3800466180030908145686),(200,16711999651),(201,9298167939327208341660),(203,7859249834636969386117),(204,57181517430839),(205,66525352935484),(206,3837386676580274069542),(221,7342659925882862485639),(224,10920940899535962677256),(225,16913375373),(226,1040449724912705683),(234,1315079681447600132),(238,98967590576260),(245,170431214968879),(246,193520556679197),(247,10847144912193109417990),(252,8781695141208057626798),(253,126455515504774),(257,732917934022602877953355579400),(260,9482765992150951239860),(261,307041168527758110209454997532),(265,210013633912911),(266,328795761703886873),(268,207994783005536658841307095046),(269,20771418754240075488957591670374219822),(270,3657725124163509827741672981059496995748724744),(271,102266259734690),(274,1335320),(276,1062977070576337073),(278,1062977070576337037),(284,1139537711398584407),(285,9187550532427432140998),(288,1950115816813010952),(289,262463237855234218180017823750),(290,1044962119425335471),(294,59380608065630),(304,837769598330101906),(306,262470492037476332793527386156),(311,846777897297813668),(317,31435650401713007324504072),(318,34088551759894),(320,1477224663142137881),(329,23690199102),(330,3375166),(343,1067461426200092850),(345,1878035133500973082),(349,4503234731599910820776388678795406),(351,109958075646019),(352,9445746393866841620625),(353,619038331847659695132846284983),(364,1387137825308385300),(365,67102393472023290447011975),(368,1589814650067845128),(372,138552693194805),(373,860291444757594268),(374,1135011022027194523),(378,32040297639329678275895302),(383,1139523419156750481),(388,1720435537305067551),(391,56631359144023),(392,118211593625671),(399,136902688039065),(400,2515281262251981731506388558430236),(401,188022998622275),(402,887298196832829572),(403,896305396087570564),(404,950348591616016516),(405,124804368744580),(407,5192910944804508034723052925460600),(409,32039854985043498058162180),(410,1459212463857246212),(411,120960977641668),(420,954875284611965060),(426,463924093772226582),(427,121502545199166),(428,886463599641382996313480216648),(429,9335047913926496256052),(430,12027736550504854511622),(435,8302034745000006516893),(441,1035945575865450695),(442,963883583378350214),(443,1035941177416278150),(444,1035945575865442438),(447,126454038192152),(448,901182),(449,9335174025162765541577),(450,162734633435172),(451,1062973771169046661),(454,3837193012448703184904),(455,17614238568165740544017971682778382365),(464,8032745358955347075687294297456698),(467,15053020595190753755202),(469,923326993851793540),(471,932334193106534532),(473,57181517307912),(474,986377388634980484),(475,391843406231576584),(478,193520556818509),(483,1076480171736342663),(485,77682782190751096599945268),(487,34088887443478),(494,1062184593820167800035664404501),(495,1116992223658836031),(496,13209454081026391023695),(498,57180443762761),(499,202317119610959),(500,120960574963913),(508,1121512867729973332),(509,495453140125728848),(523,3547325),(530,1139528367697461300),(531,139102516387987),(534,123160269340830),(535,3837251568588969639953),(542,9334710100518767632471),(545,12544222866020157857817),(553,980554900497293909559706402845),(554,468430990793490487),(556,123625283020393905364606980),(557,7139670653093635900641845482405892),(558,130306423759044),(559,53332152868886),(572,153935184863237),(574,14765695123),(575,1333122669205569543),(577,2695489),(582,126455917625429),(589,53332622778428),(592,15089828501747556081673),(627,2150173131189928875084353894891550),(635,116558434115608),(636,14942159953224739758086),(638,1153060607123431581),(642,1585320401323089993),(648,981901280825409620),(654,139102919499972),(662,10367894426023178608665),(673,106393331326370856791932980),(674,1445699461991989256),(676,8523395679379461947524),(680,12101960436988187844616),(684,3468379728163981434902),(702,3579082721599223398408),(705,153933574250501),(706,959367336615452819),(707,495453140125712457),(708,21475205149),(711,37782953658532082238308398),(712,3468379729265103708185),(713,1639378441399271468),(716,1017926228882333860),(717,138554371571884),(721,1657381844389855279),(723,75262458255437407633965085),(724,1012738319093439244299231444996),(727,16040902862),(728,16040706222),(729,824258248484053145),(730,1013428127752904905),(752,136904700715105),(755,140754200109240),(758,138555311210682),(767,262463237744594294381683556356),(770,9445746396616157946057),(780,77682782190751096599945312),(785,1751936540138848260),(786,5838921759),(787,1769950938648330244),(788,1787965337157812228),(789,17248813181),(790,14352044320389790793794),(791,1823994134176776196),(792,138550679355445),(793,1842008532686258180),(794,945855437886111891),(795,1261055728110739473),(796,463924093772029977),(797,6510215199),(798,53332488675388),(799,9445872497404448899181),(800,227054990057503),(801,3318029),(802,3318031),(803,3481873),(804,3547409),(806,193520556793885),(808,212945636025492529259076435972),(810,66525352632340),(811,3449113),(813,3514649),(814,3547417),(816,1319612968828518444),(818,3350821),(819,569514685130579030131716055190),(820,1013422626637562001),(822,9335169515514951745656),(824,819740898182479925),(825,176473294159880),(826,3481897),(828,3547433),(829,1783483730447679532),(830,202317522280521),(831,8117414157133750182035),(832,1842030525603495980),(834,136904768413849),(837,262474420603587145679784525828),(838,2548009),(839,56630687752223),(841,9445872500154704765134),(842,3547447),(843,1040445876622360712),(844,108313439338637),(845,1121500773102297223),(851,3547457),(852,3252549),(854,3252551),(855,3318085),(857,14462706768234515324934),(858,262472608100405034158728986628),(859,14942340130748496445506),(860,963886874127228953),(862,4503148070054836992469201363058833),(863,3023177),(864,3481929),(865,53332622835772),(867,574467956740151986292958314630),(869,14610298737421724516418),(870,954843394345042004),(871,1134987379439861884),(872,963850593599782998),(873,819735405523927094),(874,71939646596776408280129687),(875,14228553849),(876,3514711),(877,210013231177783),(878,1044959372659425413),(879,16040706225),(880,463918595073040406),(881,2213847999418284015624),(882,1008928926910234782),(885,1035908187637710950),(887,138003609215111),(890,53332488618044),(891,8781690619463804051628),(893,40136201150484),(894,3449191),(895,3481959),(898,37480722203628425615786028),(900,31435023117833409453539336),(903,3481969),(904,810728206269186100),(905,463918595274366998),(909,3449209),(910,139103322153170),(914,100067639189659),(915,66526963810377),(916,3121473),(917,1261055729318748185),(918,7181500510),(919,391843407708020765),(926,1153060607123661005),(927,9335065928324670046342),(930,82210387188514001097203720),(931,138548934582325),(937,9335034403677772824780),(942,56629010030614),(943,1121523315976290470),(946,1035946125218201747),(947,1117012568181407864),(954,137453383622819),(957,5838962719),(958,122060220833990),(963,7268841412844082880644),(970,1333122666722435089),(973,109961364504585),(974,14429741119),(977,9150598493085333971064),(978,711649014467035166),(984,810728206269186133),(985,10847144912193042309126),(988,170431214968854),(990,968389374981496855),(992,9150409303414520447096),(994,170430141227039),(995,8486484173537817460935),(997,12618036865012607426579),(999,423386195406536724),(1001,1612345848116207689),(1003,3800466168484895055880),(1005,25637412967),(1007,6789090952338454929463),(1008,1540282755445891091),(1010,1860043827621584969),(1014,423386197889835033),(1021,76169742915970285777748092),(1024,25234841721),(1025,8486403092793753395252),(1032,1139511323186667673),(1036,126455917699124),(1038,98966516506685),(1040,7859263343234412232836),(1042,990909026882601092),(1044,6752319063033396625460),(1045,843831),(1046,163284725334096),(1048,1116972980930379896),(1050,3984965147611239751697),(1056,123323420671528301392281666),(1063,262474118076966323544475885574),(1069,8560329705973257527431),(1074,12101532530700077006873),(1078,15089828501747556081668),(1082,162734700404741),(1084,3088439),(1086,1153060607929049303),(1087,6912704567),(1088,828748653367795848),(1089,153933305774097),(1090,2892057),(1091,855785096552554646),(1092,423386197419876374),(1093,779213455983091866),(1094,828762948898119830),(1095,222122824515637),(1097,6715317457704702353462),(1098,3383639),(1099,1139540463332327612),(1100,194068701454358),(1101,3383607),(1102,247718872306884616),(1103,1076477972109123735),(1104,436879402975092761),(1105,12101528030949210136644),(1106,7932987261437885997188),(1107,153937466564615),(1108,25636429886),(1109,66498963579883554308505740),(1110,118211594543254),(1111,84633957858870504177524761),(1112,4161200150),(1113,68009604521225754697244822),(1114,16846127317),(1115,120960910532814),(1116,614075690214303885016150605944),(1117,3383679),(1118,689133764974657566),(1119,1396163716931960851),(1120,51682885484566),(1121,117661971955765),(1122,1013428127551529110),(1123,138555109081141),(1124,127007888842916),(1125,2629929),(1126,136904768397465),(1127,1139534964834541732),(1128,60479649857628),(1129,56631359160393),(1130,1657391190708641872),(1131,463918595274367001),(1132,3416405),(1133,1049422284114690072),(1134,436900847076171846),(1135,3514721),(1136,3210012722240606617608),(1137,176478126587984),(1138,436900846270660668),(1139,1724931989905834064),(1140,1040449725517078678),(1141,9335169523762027266236),(1142,1013427028241260745),(1143,999917328266346631),(1144,25636356151),(1145,51682885427225),(1146,32989040074774),(1147,115460348701911729183047790),(1148,117111747322013),(1149,1121523314298577031),(1150,3837386685926659776537),(1151,752161617890566224),(1152,1153060608666992819),(1153,2547774),(1154,3579091736498750930966),(1155,262470492037476332793191841836),(1156,103366442524819),(1157,7933005284632488460420),(1158,14765711573),(1159,968375085693083795),(1160,1441252498019238038),(1161,139102516822173),(1162,32987026735112),(1163,2891838),(1164,53332622835774),(1165,9187519004480523280566),(1166,3416373),(1167,188029844250711),(1168,1139511873076895901),(1169,3137598),(1170,118210789007510),(1171,136905171460294),(1172,66527433310268),(1173,1013396238090027144),(1174,1013428126947205270),(1175,3383655),(1176,950360688727212182),(1177,9335052421375286984858),(1178,458087082727320484783774212121),(1179,1819512527466643500),(1180,905324690909896837),(1181,1860047126223708230),(1182,21542789182),(1183,1139534965237235890),(1184,138004615635100),(1185,118211593429015),(1186,1126024165952250003),(1187,122060220833942),(1188,75264155135200413337854014),(1189,118211594076255),(1190,14295908553),(1191,1139534415614607388),(1192,21542658079),(1193,14295908485),(1194,138555311251631),(1195,106397573658627413568462856),(1196,124258908332187),(1197,116560447381558),(1198,1121498015665127448),(1199,138548666081304),(1200,8117553784115428581533),(1201,1040455772629491847),(1202,20804198438),(1203,27649359932),(1204,34088887443494),(1205,1819512527667970077),(1206,1261048031395127301),(1207,30240126844957),(1208,227055661408278),(1209,14765695109),(1210,1121523315238314166),(1211,1044959372659728548),(1212,463910897954775065),(1213,9298167936577825177756),(1214,463924093772152887),(1215,3375164),(1216,116560313163828),(1217,21475860509),(1218,162738794725414),(1219,123159530176565),(1220,14765744341),(1221,15570935971),(1222,9445872504553221038268),(1223,96717976576180674074034180),(1224,21475270685),(1225,3449175),(1226,25636487227),(1227,56631157776457),(1228,1139531116677685405),(1229,2621471),(1230,991292),(1231,1139538264241840329),(1232,3449161),(1233,1153060609539711189),(1234,31435650392705809278091272),(1235,31435650401713008532832264),(1236,1044959372391325892),(1237,51681207705638),(1238,1013427028241260740),(1239,1153045214430617760),(1240,21475270701),(1241,1135034664614461636),(1242,1139514621721690274),(1243,3449129),(1244,2621629),(1245,8301994213702737592477),(1246,8302016735000147902669),(1247,9298203972522273767557),(1248,101167352160420),(1249,188022998622278),(1250,2621495),(1251,138552693424152),(1252,67102098387169056237207694),(1253,1139538264241840292),(1254,8560307186876347433160),(1255,463910898491334664),(1256,1126024165750956215),(1257,436899746758975519),(1258,170434436251703),(1259,9445872504552885543125),(1260,202866874957832),(1261,436900847075967036),(1262,65894242622850078675615876),(1263,193520556802121),(1264,1121498017745518616),(1265,5571380628855558709256),(1266,12101532540045925842952),(1267,3210048754887929675798),(1268,1010196854899879905402200621122),(1269,3837283095438648721416),(1270,436889300727283720),(1271,32987026735124),(1272,3514697),(1273,15436677225),(1274,14430150852),(1275,118209782169747),(1276,193520556818449),(1277,391851652568784904),(1278,153933305790481),(1279,9187334333253817720985),(1280,127558515990565),(1281,1477234008990990344),(1282,436889300727480345),(1283,136901480063140),(1284,436899746289336328),(1285,15101288661),(1286,99135754595085519187116057),(1287,851279847053607069),(1288,14094443003379419758654),(1289,486445940870971472),(1290,1819630178432114717),(1291,40134724755476),(1292,129756533653668),(1293,8191322731717166416004),(1294,101167217918125),(1295,27716411430),(1296,1333122669205569561),(1297,887312493034512518),(1298,436889300727177236),(1299,162732620169241),(1300,6715317487940734992405),(1301,109960827248721),(1302,8117414157133615865989),(1303,1121499673590669476),(1304,3440702),(1305,25636429918),(1306,1657385142991691821),(1307,3579082725447514095624),(1308,1121500773102297238),(1309,1585320400316342301),(1310,60480119619664),(1311,2287643984011888607240),(1312,3394583752915957219336),(1313,138550545711189),(1314,53332622934078),(1315,56631358988348),(1316,2621487),(1317,12819210398),(1318,136904701427878),(1319,136904768413877),(1320,1139528367697477686),(1321,163279154626568),(1322,2695230),(1323,1013428127752904902),(1324,9297992278594801811480),(1325,8121024567),(1326,153935319080967),(1327,119861063303365),(1328,2629913),(1329,123709756727494),(1330,34086538362900),(1331,118210789040275),(1332,37480722275684918933962796),(1333,3375135),(1334,896317493198864519),(1335,16711753912),(1336,16040648878),(1337,8117414164280978440349),(1338,495455339618820166),(1339,84631596599101415626055688),(1340,1071984270166646959),(1341,136904701452472),(1342,8302034746649542385821),(1343,69521019982603230599364742),(1344,6912720956),(1345,226506778148944),(1346,828754151395762311),(1347,6789217068524942598277),(1348,9445746393866908729503),(1349,9445746396066401747101),(1350,1071983720074371111),(1351,1135024764445753439),(1352,16711999672),(1353,1585320401255981085),(1354,65894242622850079749456004),(1355,1612398074985766950),(1356,41543060570417834259477853543242899606),(1357,846777897163235461),(1358,74959046177398833338679416),(1359,123323420585954960468361245),(1360,126457259958377),(1361,138552693194873),(1362,16913170553),(1363,210013633863767),(1364,126458065182804),(1365,1044962122310688903),(1366,53329870970909),(1367,1121523315976470692),(1368,124806919266468),(1369,8523224525002509566087),(1370,66527433572407),(1371,792313664997628419433094897693),(1372,3837251564193272070161),(1373,1135011021691650204),(1374,101167217918085),(1375,1076461478293684399),(1376,828762948898250902),(1377,176478999003198),(1378,56630687793183),(1379,23690420328),(1380,8560329696077853819015),(1381,120960709206217),(1382,7140200494150643926110192521371677),(1383,202317388120167),(1384,9482639885311252045960),(1385,1062977070576337068),(1386,25703202876),(1387,67102172214685994126139542),(1388,8117414159882596360325),(1389,10134151199),(1390,16040468645),(1391,1139533859148005463),(1392,71939277553794800009076881),(1393,4026982422),(1394,5838725145),(1395,130857454854342),(1396,117112082342021),(1397,1121496923267915929),(1398,15089733919008555704326),(1399,169328347815956),(1400,1135007172124975158),(1401,1135033560404377661),(1402,1135017067729715261),(1403,127558852591779),(1404,712735),(1405,9297978755151536250903),(1406,9445872506202152796324),(1408,1116993325049782392),(1409,34086538362897),(1410,14647012062339038109700),(1411,1139528365549494324),(1412,100617461899397),(1413,210013231210558),(1414,15053020599039849799746),(1415,1139540462862303411),(1416,138003139313814),(1417,9334863232799689334808),(1418,1945612220138913855),(1419,24696938600),(1420,122060220211335),(1421,968373436358566035),(1422,140754199961781),(1423,53332421550142),(1424,1396149973036507155),(1425,3088681),(1426,210014103625815),(1427,6862963503626974257287),(1428,900818889641631796),(1429,103366241173541),(1430,207263780757535),(1431,65894242622850079749456006),(1432,1139527817807634633),(1433,9150589481488032718968),(1434,3547167),(1435,1315111018065862660),(1436,69521167687169556727668870),(1437,3547196),(1438,8121024572),(1439,6510051359),(1440,1116978477884440637),(1441,193520556744781),(1442,8486403092796035375156),(1443,153936527040534),(1444,1396149973036556313),(1445,999917328266420359),(1446,1135034664614199460),(1447,1585335794821406800),(1448,968387732626989206),(1449,1116996073828941976),(1450,1040453574143418569),(1451,21475729453),(1452,4575337523016398200898),(1453,544992731194376212),(1454,8302034744997187920017),(1456,14228414585),(1457,16912769145),(1458,7895940630560291979385),(1459,8781695141208057897161),(1460,120960709206212),(1461,12101532530700077023257),(1462,1139534964297597092),(1463,108312969494662),(1464,153936527040532),(1465,66527433097224),(1466,154488363319304),(1467,468394154133717000),(1468,22079807592),(1469,7932955736241568268447),(1470,210013231112254),(1471,591805464999363113124680351877),(1472,210013029646383),(1473,65894390187793823386845316),(1474,76471568700152851159310493),(1475,1035942826683719814),(1476,495453140125556798),(1477,468430992605519927),(1478,981902380337037398),(1479,770110),(1480,57178765705224),(1481,56631358988343),(1482,279256163923705876),(1483,27716730935),(1484,176473294143496),(1485,7382745150),(1486,25233924169),(1487,176475777458198),(1489,886432171444096440866301599782),(1491,20804198422),(1492,130857387614409),(1493,6913007647),(1494,14942340134597927993410),(1495,14610298741271156064322),(1496,27716862014),(1498,468395253645361160),(1500,154487894032464),(1501,139104932913377),(1502,70126220933327874010955926),(1503,1040449725516660871),(1504,1661881595122647120),(1507,9482747979951464980644),(1508,8560257638483815964807),(1509,8560329705973257519238),(1511,1044949476249747589),(1512,14295834771),(1515,6980165687),(1516,843838),(1518,138555311235258),(1519,981897982155882520),(1520,8117490733720645378193),(1521,101167352160389),(1522,138555177042104),(1523,7382745119),(1524,7382769695),(1525,1445715960505622566),(1526,7895918079571503816727),(1527,8818588612860923199624),(1528,1044952225498603718),(1530,9150566960191495512184),(1531,138555311210687),(1532,981902380739747991),(1533,3088737),(1535,9445746389468392456351),(1536,139104932864184),(1537,1040449724912951443),(1538,139103322153156),(1539,463918595274055688),(1540,1013428127752511641),(1542,828762948696744071),(1543,436900847076171798),(1544,999917328870596761),(1546,828750302635237509),(1547,1860043277261791305),(1548,959366236768223379),(1549,63778253305456582278062212),(1551,69521167673658758919274630),(1553,828749752879423623),(1554,210013633888318),(1555,210013633912863),(1556,495453140125712464),(1557,995348850271772694),(1558,101165808427143),(1559,9187550532977523703905),(1560,1585320400987488287),(1562,227055460081686),(1563,136905037242564),(1564,118211795796118),(1565,14765695177),(1566,233662126604392),(1567,57181517365286),(1568,6004048859930054122430750962548772),(1569,136905171460193),(1571,463918595274121233),(1572,227054990180374),(1573,31435871731116695655464968),(1576,968391031162069127),(1579,137454457340082),(1580,136902688039093),(1581,4058752127207095975961),(1583,162738928943112),(1584,1657385142991790097),(1585,138554371571901),(1586,122060489285782),(1588,21475328055),(1589,9445746397715199418513),(1590,17181909193),(1592,25636487223),(1593,1013429776953188487),(1596,1044951125181497476),(1597,436899747228737567),(1598,120960574890117),(1600,9335070436322008604836),(1601,725163659088871452),(1602,103366241173637),(1603,68009715161149554038136982),(1605,991287),(1606,122060220809351),(1608,720660063086321797),(1609,544759511306622051278887469189),(1612,13909313446075121041416),(1613,19931783206),(1614,9445872497402972487837),(1615,591805464999363113124680351878),(1617,9298059812248247607377),(1619,8560329699926145007752),(1620,9335178530960543547549),(1621,53332622688273),(1622,3837359667077876072456),(1623,14430150789),(1626,140754200355017),(1627,139103322169557),(1628,17181909223),(1629,136902688022681),(1631,3547191),(1632,4058752123909970665534),(1633,25636429879),(1634,999917328669073543),(1635,123709353992388),(1636,140754199945369),(1637,116010826244260),(1638,20804591671),(1640,1139534415213011145),(1641,122060220833927),(1642,8560329705974935371911),(1643,118211594215559),(1645,1044962122311327879),(1646,70126036420845093461983364),(1647,1067465823709601924),(1648,71637415119343208715681924),(1649,9445872500154972758173),(1650,76170886942901916948562052),(1651,1657385142991986761),(1654,14430150857),(1655,1720435537305329726),(1656,1139528917520589001),(1657,53332152868889),(1658,1139547610023387289),(1659,8191322758109539254407),(1660,9335178538108174434461),(1661,139104932921569),(1662,139102651064477),(1663,21475328031),(1665,24093073512),(1669,21476384830),(1670,1008926177124515936),(1671,262470492037476332790507159556),(1672,122060220588179),(1673,8154384229017440518280),(1674,1153060608667254963),(1675,954848886466486293),(1676,1067474069577007261),(1677,824258249356419222),(1678,999917329071923353),(1679,549710364806472495737670254724),(1681,119687567288493311217205314),(1682,716156463525953590),(1687,7859159753297432412313),(1688,1071984270166999175),(1689,162738794725384),(1690,170981037752328),(1691,170431215026231),(1693,222108462866476),(1695,1013411083510341785),(1696,1333122671218974728),(1699,1333122666856652817),(1700,13208364209916567142455),(1701,887310292400414853),(1702,13208620918393929523270),(1703,828750303037956243),(1704,7261558255355645797758816974585919),(1705,6510272567),(1706,8121024574),(1709,8191322743814277611670),(1710,2662693),(1711,1842030525804879918),(1712,66527433646135),(1713,309517049676330112222436499502),(1715,140754199961753),(1717,27716804670),(1718,1333122669205553177),(1719,1035941177416278183),(1722,27716804702),(1723,56631359103049),(1724,66527433646174),(1725,76167972019532010070442038),(1726,1396163717401862163),(1729,9297875169613139968124),(1731,981897982156111924),(1733,1819512527802261548),(1734,76471236537145840095379486),(1735,981897982156128310),(1736,202317119676496),(1737,1135026966690889852),(1738,9298172442926567202940),(1739,1035947774888738918),(1741,139104932864201),(1742,13577299091389214728261),(1743,67103020661321796974485639),(1744,7231862353554427674757),(1746,860288145685758111),(1747,76471347316702669704560802),(1748,8264965591174996852832),(1750,24697053291),(1756,9150287705672744869909),(1757,75263934130086690006532220),(1760,23019184222),(1763,9150598490336890331256),(1765,1139511872942538909),(1766,202326045163600),(1767,1116979577060253751),(1770,3023169),(1771,1044962122310926447),(1775,626467785914823264192418971780),(1777,138550545391668),(1778,101167352160406),(1781,9335065932723052249140),(1782,70126184003803232857030790),(1784,495453140528119846),(1785,60150848751903525773131908),(1786,9297983259302731743356),(1787,193520556802065),(1788,6752310067929776644246),(1789,6789226075724599992467),(1791,1657385142991986705),(1792,626473226892704305760928497784),(1794,210013633888287),(1795,3022908),(1796,495453140125728785),(1800,72241841050081336164081814),(1802,1121524412534292534),(1803,9445872500151751557277),(1804,1914090321752105033),(1808,9150287688079015387221),(1809,1044959371854258309),(1810,8560329705973257265287),(1811,1044962122310992038),(1812,463924093772177463),(1814,7464233776523039388354978947547180),(1816,626467785914823264192418971795),(1821,328791911802544148),(1822,127558516547717),(1823,1121496370223259702),(1827,1657381843852984383),(1831,1139527816062607517),(1835,136904701288601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610841 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fc0e6c61b1345 0x1f32107c0c30faa 0x44003820f0f62 0xb144b4420f801a) (w 0x1b4c17e81e704ea 0x3fc30d820f163a 0x72c00881910dd6 0x1f540e3800d000e)) (q (w 0x15b449a40ff8186 0x71c0e587cd04e6 0x5411280ff1062 0x560038011001a) (w 0x22ec38d88011421 0x1e7418b869d0d42 0x1b440e480150eea 0x1c07f8831087a))) (q (q (w 0x9d200ac00d0022 0x2cf20c8c1c70396 0xb1400a86eb0abe 0x3407f88310322) (w 0x146a00ac0070022 0x545b14191894a 0x4400380ff1062 0x2d844184015801a)) (q (w 0x34008800701fe 0x83e25a890c8397 0x5406187d50396 0x1c07f883116ca) (w 0x1c4200ac00d0022 0x3fc41880150ba2 0x560088007001a 0x30e0ef855b0dd5)))) (q (q (q (w 0x1b3207fc11d1259 0xc9c23341cb8ba6 0x1b3a12ac0150652 0x167406141cb8396) (w 0xcac5cd8a1f184a 0x1a7445d8015064e 0x286a061c2fd0636 0x5406183b98996)) (q (w 0xf3617e88b08187 0x9521dcc0150771 0x2e3c18187a5025e 0x30e06186d30772) (w 0x95606d80e70c5d 0x155c2a9824b0b61 0x10f62bb8bca8773 0x111a27fc5791365))) (q (q (w 0x1d4c0e5457b896a 0xc94194844a8c1f 0x2afc37b464b802a 0x30c325860e8d93) (w 0x541da83ab075e 0x14d41158a728757 0x6bc6cf43b59a32 0x13b4646460f89e2)) (q (w 0x1ba62748c8c8c97 0xdac2e584810025 0x8640a246eb8a46 0x318c5a942198286) (w 0x1c5e29181db070e 0x1c6e13689410a69 0x11342e084331c01 0x8e4428826d0cda))))) (q (q (q (q (w 0x10d44ac47758032 0x174c43d477f9832 0x297c3ba479d8032 0x17a410f86f70b5a) (w 0x18823bac7e30bd6 0x14a430586070966 0x251441881f70aae 0x75c0ed85230eea)) (q (w 0x22e23bac2ad04da 0x2dd23d2c7e31b4a 0x15d442188af00d2 0x1a44fd47b18aba) (w 0x1f36572885c8f87 0xe723ecc79d10a1 0xcec2ba89b30842 0x18c42888430eaa))) (q (q (w 0x50c6dc805500d2 0x195c291877713de 0x26ca3eec31d0d42 0x1ecc0ea48019352) (w 0x188c317865f0cd6 0xec00f810301f2 0x288410381450286 0x1de200fc56f00d2)) (q (w 0x1b42311c0370b9a 0x1b4232fc115023e 0xc723d9c07100d6 0x17ce16b85f30e52) (w 0x9dc394c52b0895 0x22e626986b69123 0x1432496ca53040d 0x25062038935892a)))) (q (q (q (w 0x19d416b86a30639 0x268e2b9876492d3 0x31e24d4c02f089d 0x3192508c94d0676) (w 0x15bc5c44a1f89e6 0x29ce20886f494a7 0x2b460138ad11351 0x24120c0c4d70301)) (q (w 0x112a57fc4d307fe 0x297a5a9c431005e 0x1524233847107e2 0xfdc2314b5f8862) (w 0xfdc2344b618aa6 0xec0a14b6387e6 0x1a40be4b6580b2 0x38945e5417d8996))) (q (q (w 0x295e1b58a5696eb 0x31605f81950189 0x112a0c2c0cb0309 0x15c46b64195886a) (w 0x61c176818c9743 0xbb61dd8334830f 0x2aba19ac4e918c9 0x13cc52f43bb8a46)) (q (w 0x2e962568448955f 0x15e44a685c50a65 0xa940a84bb38676 0x1d434b8378976f) (w 0x222c0ee46978006 0x2f0e54888709117 0x352a347cc010d1e 0x2f16224844b0a2a)))))) (q (q (q (q (q (w 0x2f3639986fd0fa5 0x15745488871184a 0x211434788150d0a 0x1a3e60084e50606) (w 0x226c5488d3710e1 0xc4e3a383130d3a 0x55c22480291041 0x6d425a80f7185a)) (q (w 0x1f9c17e83130053 0x77c49843139802 0x145402a84491722 0x15746b38bb702a6) (w 0x29ec43848218d0a 0x217c3478ac51263 0xc0c3a388210246 0x20540148d3f0f6e))) (q (q (w 0xc4e60087e70626 0xc94066872904e5 0x112c28a8151185a 0x1454227468f8892) (w 0xca41398c2d0a56 0x145634785c9086a 0x14545688ccb1789 0x1ffc66485158bca)) (q (w 0xc4e60087e70626 0x10dc295c4a50891 0x20860768a408d1f 0x29065248bad126d) (w 0x2c1c562c5cd0ffd 0x45c2334ad188a2 0xea41d884c8978b 0x2f562bc8bf097a7)))) (q (q (q (w 0x2e0e5c1835f0011 0xfbc02680cf0d8d 0x29341dc8b6316c2 0x1361b28c430a46) (w 0x1b1e3fe855d0f76 0x1fd436385630fed 0x15b43fe85df0c36 0x361a363c55d084a)) (q (w 0x11c623883ed0792 0x331a44cc8990a15 0x646f14bdb8682 0x2fce2bc87ee97e3) (w 0x7525f8cbf10fe5 0x10746c346618cc2 0x20ac3f44bfd8846 0x302e65c87f71ace))) (q (q (w 0x145c0a483eb08d1 0x22a2609c4ed135e 0x46c3cf4bcd979a 0x2f341788303053a) (w 0xbdc2c74bcd83be 0x22a459284010602 0x1c2c39a85bb0b6e 0x2f342a3892f0dfe)) (q (w 0x167c29c87eb1006 0x1724604458f8fde 0xbc418182990f3e 0x163c3f98bd90246) (w 0x2574342831f0aba 0x1ffc09c882b0fd2 0x6322c7cc0b0c36 0x1ce404486a71a16))))) (q (q (q (q (w 0x132c0a788f100f2 0x61a5e6c2fd0a92 0x2360468345076a 0xcd46c384b9179a) (w 0xed60da85230f76 0x2f361d684b91925 0xb42988c630319 0x361c4d984a916de)) (q (w 0x47408b80c3179a 0x246c5e5836b076a 0x15cc342852319b6 0xf2c0da813912ba) (w 0x186c2c787f71522 0x8340fc43b59816 0xdd429883f30b36 0x13c4d9833f16de))) (q (q (w 0x2f36002852316ea 0x148c5e684b90119 0x70c6318184811b 0x222c1dd853107a2) (w 0x13c04687110196 0x15cc342852316ea 0x1fdc54883cb036a 0xed4605861b0b1e)) (q (w 0xdd44dd8348811b 0x53c5558bcb0722 0x15cc34285231366 0x1fdc54883cb036a) (w 0xed4605861b0b1e 0x8343af4185811a 0xf441ba8ad300a2 0xea429185730672)))) (q (q (q (w 0xce46708c368673 0x15cc0c283a90772 0xed42c787f70a46 0x61471e814e830b) (w 0x2a441e581b5011a 0x163c3fb85730a46 0x1c42046cc0b0c36 0x1c420c2c121022e)) (q (w 0x171421a8b75009e 0x2dd44a6889e8673 0x310c2b985230672 0x2343fa8829030a) (w 0xe8a1c8c9530673 0xdd41a18c7d0792 0x2dd461783f31b0e 0xe442e284310866))) (q (q (w 0x1fd42f286850296 0xce619c8003011a 0xce2149c2930a11 0xde468943398ae6) (w 0xe4608e879e8687 0x15e402688191735 0x10fc21287bb0606 0xed626e87ff0fde)) (q (w 0xaa42e2811d08cd 0xf2e1b28a7b1236 0x22ec1e588a90fed 0x9e417e831b0d3a) (w 0x28ca1e5c7ff084a 0x100c1ac86ad175e 0x22ec38785bb0816 0x1fac34e86a3125e))))))) (q (q (q (q (q (q (w 0x10fc36380190ff2 0xa7a1acc7ff0fde 0x14fc0ef834b124a 0x290451945418a82) (w 0x16ec2db840b044e 0x1fac2a0892f0e16 0x2f6417b82f10ff2 0x1ffc212831d0d8e)) (q (w 0x1ccc37e85408b1f 0x2f6417883590b1e 0x4bc36387f71032 0x1e7c3f783cb0fd2) (w 0x1ffc21f8425076a 0xd642bb804c86b3 0x1fbc21f84250f76 0xc0c1c0404d8ffe))) (q (q (w 0x37ac1c9851686b3 0x13bc09788c508d2 0x206415483590f3e 0x186c6008cb50bbe) (w 0x109402687f5011a 0x1363f787ff087e 0xe0c1acc5c51299 0x1fc43f787ff0af2)) (q (w 0x2e5c34e404d809a 0xed653787ee8727 0xc2439c86951691 0x2a443fb430985fa) (w 0x163e02683cb9aee 0x3302363cd770099 0x16744ae82fd0ade 0x1fdc11c8c430272)))) (q (q (q (w 0x1ffc26a804d0d8e 0xe444a3458f8b1e 0x286a1c8c4cb09ba 0x1b1e2a4812d024e) (w 0x4e407684930af9 0x1bf63c0804d00d2 0x118c07a834b0e11 0x269a399c431128e)) (q (w 0x1ccc26588991286 0x134034856f081e 0x1fc42c787f30862 0xc0c1ab46fd8dfa) (w 0x10c408e879f0892 0x1fcc37e87610722 0xd6c48643578b1e 0x1ffc2188357115a))) (q (q (w 0x339a1abc58f0fe6 0xe463fb85691032 0x1fdc2b488190b0d 0xd5c3f88493009a) (w 0x178461446fd8f02 0x1bf4414c56f081e 0x1e041ab87f10926 0x20a40264357809a)) (q (w 0x1a144e287e88dfb 0x2d9410c48298ae6 0x21940a28a210882 0x15bc3f5876100d2) (w 0x1c5433c865d081e 0x20a4445c70d1342 0x5cc2dd87150d4e 0x134207856f06ae))))) (q (q (q (q (w 0xaa22f0c6fd0bc2 0x30a237ec11d025e 0x103c2cf83911116 0x356a414c7f70ad2) (w 0x35240ef87e912ba 0x132c234834b0a8e 0x309c3cf811d1466 0x1c2c09c892f1176)) (q (w 0x5cc40c83911052 0x15a42c787f306ae 0xd5e02685e10fee 0xe4624284bb1041) (w 0x145c5fe8c470e81 0x12cc4cb84cb02d2 0x186c02687f3084a 0x1fd404687610ffe))) (q (q (w 0x2e1c28f416986ae 0x1096276864b08c6 0xb2416983310cc1 0x3b45bb86fb0722) (w 0x1a43fc84bb0f02 0x30f457e40ed8ec2 0x2ddc0a281cf0cb2 0x88c70385b68663)) (q (w 0x2f621c8c1d5166e 0x24b408885478606 0x189c331864f0722 0x114419880db04aa) (w 0x36e06d86508223 0x22a40a281430606 0x1a7435088bb0cae 0x149c30682c5063a)))) (q (q (q (w 0x4462ae84510222 0x149c4528d150a59 0x5c07980e70662 0x7a40f180ed0222) (w 0x1fac154827918b6 0x1a429c88190aba 0x32dc3f88761009a 0x186c0b48c010bbe)) (q (w 0x1ffc1ab87f5011a 0x1fd430d80250f76 0x2ff2026c7ff06ae 0x39e28d852109d2) (w 0x12a416084b91b0d 0x17ca073c1b701ce 0x31ac3a040ed893a 0x16ec63084ef07fa))) (q (q (w 0x1a8c181870f0f3e 0x1e0440e89831502 0x1bf40d580968223 0x132c324879f015e) (w 0x28f438a82f10606 0x1d042098c6117b2 0x1a440c811101ce 0x1d840268cb90fee)) (q (w 0x16d46c34097811a 0x2f1a073c43111da 0x369450d8a7f03b2 0x22cc6c385c506da) (w 0xcd4088c46508d2 0x6ac0978a7d0a3e 0x260c3c0899b0f3e 0x1ce41fe8d110d4e)))))) (q (q (q (q (q (w 0x28cc51e87e90b16 0x1343dd8163049a 0x5a63fb85631032 0x29f428f846d0221) (w 0xff42738d11025e 0xf9c3f4858b0b1a 0x1c3c66685b70b76 0x1fe43f587bb0e6a)) (q (w 0x2064228804d0a02 0x6ac0b487f70ac6 0xd9c6b741118f3e 0x172445983f5053e) (w 0x4bc23284690346 0x6ac17882fd0fd2 0x1ce434a811082d3 0x1e7c3fb81691152))) (q (q (w 0x24bc09785408223 0x1a743f482f102d3 0x20744c1887f1502 0x1343cf81110f02) (w 0x151c3fb85631032 0x4bc4a341118fee 0x27f420a8bb8849b 0x1ccc5a787f084ab)) (q (w 0x226432e84cb0df2 0x1342b78069168e 0xcc61a58d488583 0x1fb2160c40f0581) (w 0x26f46c3435789aa 0x2d7c06685ca86cf 0x10c4224844b08ea 0x11c41cc40cd8a46)))) (q (q (q (w 0x2b2c0538b5506ca 0x29e2ae8b290676 0x10c452b852b06cd 0xe4600280cc86db) (w 0x172c2d8821704c1 0xdc423d855b18a2 0xf9e2188cd7191a 0xe441f389530e21)) (q (w 0xf9e29184310f76 0x10c41f381331b0d 0x127644c876087cf 0x103c24e89530309) (w 0x2d8426585750fde 0x22b41b580f508c6 0x10c41b687f507ce 0x4bc23543e78a46))) (q (q (w 0x12a663887e8893b 0x16602f80590c51 0x121425ccac70a19 0xff420c87f50ada) (w 0x15745738b4489cf 0x12cc25c87f48a57 0xfac273852b0dae 0x139e24283fd07de)) (q (w 0x2b14273835b0dad 0x1fbc623802489cf 0x361c5fe84190e82 0x2343b085130792) (w 0x2602295c4e70ffa 0x1342958541894a 0x132295c4e70ffa 0x157404b45418a82))))) (q (q (q (q (w 0x10643f785e30bbe 0x14ac3f985411b0e 0x144c27387fd0792 0xc0c14945138fea) (w 0x245c5a7429389ba 0x2b8c40e84ad0fe2 0x1e7c09787e905fa 0xff463280f50526)) (q (w 0x1ff40268471090a 0x30aa149c4e70a26 0x12b44c0452b89aa 0x67c0d280b5037e) (w 0x1854178852b01ea 0x18ec376879f1176 0xa4c3f984d50a12 0x11c424283fd0272))) (q (q (w 0x13423b85130a02 0x1fa205ac4e70ffa 0x22ec3b086db1ace 0x274c3cf41a58dda) (w 0x304463287e9023a 0x1d8428681a50fe6 0x11de08e8c648527 0xff423980b50525)) (q (w 0x1ff42898471090a 0x69428940b589ce 0xff428684e70ffa 0x1fca0d2c513090a) (w 0x131423881a50efa 0x1342f785130a02 0x361c1f584e70ffa 0x21920d2c3c9016a)))) (q (q (q (w 0x1fbc03488a70432 0x5cc21f87eb0836 0x268437c865d0992 0x1df43f9850d0de2) (w 0x12142388d8707d6 0x177c2ae81a507fa 0x144c28080b5098a 0x1ff402685ef0792)) (q (w 0x140403f40b589ce 0x177c05a85790a26 0x18aa03fc4e70ffa 0x144c02680b58a02) (w 0x1fe03f84e70ffa 0x253419d85c509fd 0x8662e9804c834b 0x1ff458380a70dad))) (q (q (w 0x2062149c5ef009a 0xe62238c59d1752 0x11ce678833b1706 0x1374234812f0f3d) (w 0xd6c56544c58996 0x17bc02687fd160e 0x1ff42388b068993 0x155a238c5ef009a)) (q (w 0xd9429185750496 0x1b5a273c5af0b62 0x1ff4583835f0992 0x12a2264c5ef009a) (w 0x1343fe8b07098a 0x1c6445d86110bde 0xa4c3fa84c90bb6 0x17bc02687fd08e2)))))))) (q (q (q (q (q (q (q (w 0xa4c66886d68527 0x17bc02687fd160e 0x11c603a8c1a8527 0x24a2254cb6315c1) (w 0xc0c5c744c585f6 0x4a414d44c989ba 0x1c7456244ff84be 0xd2c26589a68a13)) (q (w 0x612289c46708ca 0x29c2ed4185995e 0xa4c39387ee8a57 0x13a43fa85cd0ffe) (w 0xd6c2238a5f0996 0xd6e21885cd0ffe 0x1fdc05388190a7d 0x11a41a58d0307ce))) (q (q (w 0x22b4053818506b6 0x12e2053c1850862 0x58c012435b8822 0x17bc30f8d670fd2) (w 0x2340c289470996 0x29e05387fd009a 0x32d407384e90221 0x177c2ae80970fde)) (q (w 0xb043f740978bc6 0x29c3b085df0af2 0x25c3fa894701ea 0x944698bf2814f) (w 0x25c3fa80a70996 0xdb430f40258bbe 0x25e02685ef004a 0x17bc01281110c3d)))) (q (q (q (w 0xd9a04bc097009a 0x187c04b84e909da 0x9402685ef0862 0x25e26e8a44804b) (w 0x1c8446f84850a85 0x943fe87f50a56 0x10c422584310892 0x943fe84310a12)) (q (w 0x29e5d78452804b 0x1462073c34716d1 0x93c2d84111836e 0xb41e98348830b) (w 0x47c08a86cc805b 0xd9e2e688528583 0x1dda01fc03f07b1 0x2dea1b6c76d0c46))) (q (q (w 0x11a42e4834b1a9a 0x127a1ecc12f08ca 0x216a1d2c4a3074a 0x173c43d43e786d2) (w 0xa340c2855488a7 0x127e12b82c304e2 0x95c13882910c69 0x1426127829e8947)) (q (w 0x127a295c1f314f2 0x155c14f83f3056a 0x10d42e082570a46 0x9c224fc0cf0872) (w 0xa3612b82b5051a 0x221c16f826d1699 0x170410885230586 0xb0e0678439086a))))) (q (q (q (q (w 0xb0c146849f0aa9 0x148c713428d8a46 0x256415c84a3042e 0x95c291828d0b96) (w 0x21440768796851b 0x14c4118827481db 0x7cc10f82c383ae 0xa3400882570a46)) (q (w 0x128e0c2829e893f 0x15064cf85e90025 0x17342a1c5d310a1 0x1634551887a8b1b) (w 0x172c2a08bdd0892 0xa8c09480cf06ea 0xb0c10f8abf0a56 0x127c2ab855507e6))) (q (q (w 0x148c0058011051a 0x14ac2d8401184ae 0x1554067c04f06de 0x148c12b81f70aae) (w 0x1b3400c86d0851b 0x217a146c011051a 0x217a24fc8470ba6 0xd453c45418b9a)) (q (w 0x388c13a89b503e6 0x148c146800303b6 0xb7c10f403584ae 0xd1416182750b36) (w 0xc9c0ed85330a62 0x154c53c81c903ee 0x4412b85230aaa 0x95c29182c28393)))) (q (q (q (w 0x7dc5388556851b 0x440e581c90a46 0xd142cd41cb806a 0x72c0ed85330a62) (w 0xd614680350a46 0x13c1938e2306e9 0x7cc2d6852b0aae 0x4412b8523006a)) (q (w 0xc9201ac0150392 0x76c0e4c5330dba 0x15542a981f7064e 0xd400a80110a46) (w 0x7240ed83aa8397 0x7dc06785568393 0x4412b85230392 0xd60e58035002a))) (q (q (w 0x33e29180110391 0x1a42b88c991739 0x33e00a80ce8397 0x166a2c6c37110b5) (w 0xd1413a853105be 0x163e291832516de 0x163c29981db0185 0x2bdc0f9828d043e)) (q (w 0x163400882570aae 0x166a2c7c523006a 0x2421b85cb0bf6 0x14cc298834504ea) (w 0x95c146832703b6 0xdac291858d0022 0x3372008c0350b1e 0x4400381c71316)))))) (q (q (q (q (q (w 0x1634067858f06ca 0x17b2003c523006a 0x461d682bd0b2a 0x2db201ac437127d) (w 0x33e0ed8009068a 0x210c0348a550711 0xa3619685cf0eee 0x1ed44cd88cb1ad9)) (q (w 0x35542c7c7771086 0x14d40e781d71b4a 0xa7c2ca82f1051a 0x13fc09480130542) (w 0x148c01a80cf0186 0x15cc2ba855d04ae 0x1c2a7834b002a 0x16a146c36b06e2))) (q (q (w 0x19e43ca805b839e 0x1da42ed87230d4e 0x2de41c545af84ae 0x16be2d784130f36) (w 0x1a9c33c805b040d 0x194209838b0d8a 0x95c2d787771086 0xa7c00885ca80b7)) (q (w 0xc406181290872 0x81c0e785350386 0x72c391832d0cf2 0x1d5439d879b0bb6) (w 0x148c03e805b0e92 0x15cc2ba855d04ae 0x1c2a783710696 0x172c0b085ec80b7)))) (q (q (q (w 0x148c09484390c6a 0x2814433406584ae 0x19a449487771086 0xeb41788da502e2) (w 0x2cc05c825282c3 0xf540b08b7b1156 0xb141718a0f05ba 0xd1401882750a6a)) (q (w 0x224032832703b6 0x157412b852300b6 0xd2c00a85730aea 0xdc4003854f0a96) (w 0x3b443d405b875a 0x14d4032c58b0b9e 0x4a419381db068a 0x15cc12b8523053e))) (q (q (w 0xdc4003854f002a 0x192044c28d00b6 0xa3402d80070ae6 0x76c1a2853480b7) (w 0x10e45fb85ca80cb 0x148c02d80650186 0xa341d6837104ae 0x318c29a405b8112)) (q (w 0x13fc55e8df28113 0x153c00a80b384ae 0x36e437d40b9800e 0x1192076c7771086) (w 0x1a448a4161851e 0x2cf43bb884302e3 0xb140b0829f01ea 0x10dc2e5827508f6))))) (q (q (q (q (w 0x95c29181db0012 0x153c2b985750aba 0x16c05c836b000e 0x10e437589f68173) (w 0xdc412b80b90186 0x13fc061405b80b6 0xbb205ccb090542 0x8c11181d51aba)) (q (w 0x27c418a8ba116d6 0x1c8c39086a70cf2 0xa7c17881cb0bb6 0x58612b82630252) (w 0x18b423680cf06cd 0xbb420484010d56 0x176c39089f116d6 0x5c40d85230396))) (q (q (w 0x1dac4288161064e 0x7405c805b106e 0x9e4228837106d6 0x542b985750aba) (w 0x16e003854f0696 0x8c17684590d61 0x22544f88ba116d6 0x1c8c38c87210cf2)) (q (w 0xd2c3b581cb0bb6 0xa6a05cc8471036 0x2e458482a10582 0x157412b883710a2) (w 0x1c2a785730aea 0x37ec6f940b980b6 0x58612b8b090542 0x1e343b680e31729)))) (q (q (q (w 0xb142f689210032 0xaf4178825704e2 0x3d41d88bf90b96 0xa5c536829b06ea) (w 0x5842ba82570a46 0x16c00380150a9e 0xa362e780ec84a7 0xae414682e70bd9)) (q (w 0xc9c0ed8275058a 0x13c1ba83b1002a 0x9b41738088851f 0x1ddc3d887b48113) (w 0x173c15ec57310ba 0x9d4044871a8583 0x4941a482c1039e 0x2fe42e5828f000a))) (q (q (w 0x13c1ba83a90762 0x15cc2ba82570a46 0x1c00a854f02c2 0x1605c825300b6) (w 0x22614682c504e9 0x1db442e81cb1071 0x1ddc3e687b48397 0xb8c6d285cf04a7)) (q (w 0x15cc2ba808904ea 0x2e402d801502c2 0x1c2a78005053e 0x3694160408984ae) (w 0xa7c04481cf03ae 0x58412b80b9000a 0x16c00380150a9e 0x13c0928326800b))))))) (q (q (q (q (q (q (w 0x76c0eb8da5053e 0x1f0c3da405b84ae 0xc3449487771086 0x312438c408985e2) (w 0x15cc2ae82530bb6 0x3d400a81610696 0x95c003854f053e 0x1c5c640844e8173)) (q (w 0x2e40928327068e 0x9b402783750752 0x148c0448297053e 0x15cc2ba855d04ae) (w 0x153c0b080050696 0x2261628007002a 0x1c5c19381250171 0xa7c02783750752))) (q (q (w 0x142b9857504ae 0x2244da854f02c2 0xe2205cc007002a 0x210c03483150906) (w 0x14d419689290eee 0xad410f81d70462 0xb1404480b905e2 0x15cc2ba855d0a46)) (q (w 0x542a781610696 0x225448f4089800e 0x1c2ae85db0e32 0x176c39186a71222) (w 0x1c2a7855d04ae 0x73c02d82bc8173 0x1c00a854f02c2 0xa3e296814484a7)))) (q (q (q (w 0x22405c825304e9 0x88c18e408984ae 0xbb4358866503aa 0x27c46b68b6b0046) (w 0x1c8c39086a70cf2 0x217441c81cb0bb6 0x157413180890eda 0x10fc1a585730aea)) (q (w 0x542a78161000a 0xf540044023800e 0x226073838708ea 0x14d425f805b02d9) (w 0x12041a08011089a 0x30643bf829f0dd6 0x172c04483270252 0x8c1b8836b0862))) (q (q (w 0x95c291854f000a 0x299c002c007002a 0x17e41ea8c628023 0x39c0ed838704ea) (w 0xa7c1fb81848047 0x4c40fb846b0ab6 0x8c00880c280b7 0x148c21885cb00b6)) (q (w 0x9d2011c00504ae 0x142202dc1d705ca 0x95c10f86f703e6 0x17b2044c005002a) (w 0x1dfc240808900b6 0x148c4a282571832 0xc7453088ae8173 0x1c8c2ed885d0f6a))))) (q (q (q (q (w 0x188c3b640e79676 0x39e073836c82db 0x61615c86c9043d 0x2e408a812501cd) (w 0x15742ba85730046 0x1ca413a40b9800e 0x95c05c82c501cf 0x16c205cc007086a)) (q (w 0x7dc2ad85ed0762 0x8c438d8387064a 0x8440eb827505c6 0x5412b8523041a) (w 0x11220e5c0b9000a 0x148c12b85cb17ba 0x75415c80e683ab 0x148c12b85cb000e))) (q (q (w 0x2e3425e844c81cf 0x1bdc10f85ad14be 0x17a42f5805b006e 0x8c002801501ce) (w 0x39e29182570b96 0x87c46785ad0ecd 0x17ac02d87750dee 0x5412b85230bd2)) (q (w 0x8c42e82a1000a 0x1e920eac0070ae6 0x2b941d687b50e2e 0x1437b854d0bda) (w 0x15cc3bb802310ba 0x7dc3d24231800e 0x73c0ed82bd1062 0x72c11882b904ea)))) (q (q (q (w 0x15cc15080e703aa 0x172c05c8023000e 0x9c2073c52304ae 0x172c0738a1d030a) (w 0x1400a82570a46 0x318c25f844e81cf 0x233c54a418585de 0x9b429a8185019e)) (q (w 0x6162198a5f002a 0x1de20e5c4bd0c15 0x7562e6885f15ca 0x7543ad8d6d0f4d) (w 0x72c2ed87230cf2 0xca4095800f057a 0x9d40e781db0a52 0x2afc2d682a1030a))) (q (q (w 0x148c37b8089043e 0x542ba855d04ae 0x2e40118005000e 0x61607384330b82) (w 0x1eac01b85cd0f6d 0x75622e85348397 0x2112118c341039e 0x15c01b82f505aa)) (q (w 0xc6c10382011072 0x1c3c6d6831d1742 0x1c8c38f86a70cf2 0x14e4118816d0bb6) (w 0x1c2ba855d0a46 0x5b601181cb0046 0x233c16282dd0fb9 0x1ed407e81cf04ea)))))) (q (q (q (q (q (w 0x5b442e8777057a 0x1c2b982570a46 0x5b60c28023000a 0x76c1a0852303a9) (w 0x2e412b80c10652 0x16620eac01501ce 0x16c42ad420183ae 0x85c1d4800503ee)) (q (w 0x148c1a08201030a 0x5b46d281d48463 0x39c11883291612 0xd0410080b9002a) (w 0x2ec438c40e78a46 0xbc41c0416d8bb6 0x148c0fb855b0b3a 0x13945cd41d5800a))) (q (q (w 0x80642e87b50606 0x8040b683030395 0x148c2ad855d0b3a 0x1c2b98023000a) (w 0x95c0fb81d50182 0x30608f8ab28047 0x9d42cb82df0309 0x2c240ed83870e2e)) (q (w 0x148c07380230756 0x2e4003857304ae 0xa8406083aa8047 0x22205cc2571612) (w 0x2a92060c2dd05c6 0x3d45ad40e78046 0x5b61508de4823f 0x61600385731601)))) (q (q (q (w 0x3540eb85c11531 0x95c060815b04ea 0x2d0414640d5802a 0x73c15e41cb90a2) (w 0x72c06080d504ea 0x8c2ba82570022 0x15cc073818510f6 0x1e942c74011800e)) (q (w 0x76c0eb83ab03ee 0x6142ba855d039e 0x3b206ac0070ae6 0x35413a82c50182) (w 0x21442ba82570022 0x15cc07381850046 0x19cc4cd4011800e 0x9d416289148183))) (q (q (w 0x6143bb806904ae 0x15d42b980e71086 0x3b600880f5000e 0x3d407681cf1259) (w 0x1ddc034855d0022 0x15cc0738843030a 0xa3a008c0070aea 0x10e406a40e780d2)) (q (w 0xb7c2f582750b96 0x95c291805b0112 0x8c428801910ba 0x22600385730022) (w 0x3d409780c10f69 0x1ddc42e80690112 0x214442181850032 0x8c00385730aea))))) (q (q (q (q (w 0xa446d340898022 0x26d413a40d583e6 0x33c06a855b0b5a 0xd409883ab03b6) (w 0x1400a82570a46 0x643b640d58022 0xb9c59540ed8ed6 0x38c41c878d1742)) (q (w 0x7c42341858032 0x6140e5c81b106e 0x197412b8263023e 0x3b42ed87230cf2) (w 0x14e405c80d5023f 0x8c00385750aba 0x47a05cc0890022 0x14e405c8129022a))) (q (q (w 0x8c00385750aba 0x72a05cc0890022 0x98c07685cf0a72 0x176c39186790cba) (w 0x47e05c816c81ab 0x22408f8a6701a9 0x15742ba80050046 0x156a0c2c011000e)) (q (w 0x33c1d581f70946 0x2e408f80d5006a 0x15d400280230112 0x95c00880070aba) (w 0xeaa0e5c1850a46 0x7cc0fb89b5190a 0x540e58b630ab6 0x22405c811f01aa)))) (q (q (q (w 0x15742ba80050046 0x148c12b8011000e 0x297c2974005830a 0x462ea885e800f) (w 0x1ff2011c5d51089 0x6442e40898b9e 0x337c1dd40b990a2 0x15cc2918a5f000e)) (q (w 0xf5c1e98c36800f 0x280c35f867c81ab 0x2fa08fc7690f36 0x47e2ce811f15ba) (w 0x61653882170bd9 0x76c138825b0755 0x12c43b341cb84ee 0x40c4f341d5894a))) (q (q (w 0x8062e7879c83e7 0x932118c1230cbd 0x13cc23b424d89de 0xa360d98a2c84a7) (w 0x1ba2048c1c70121 0x10e45e241c7886e 0xa5e25589d6851f 0x29a20b7c41d02dd)) (q (w 0xdac5b042b58afe 0xaf62b48a0c8573 0x1af2160c5610fa5 0x176405442dd8352) (w 0xb962b087e48153 0x2bfa177c5230ebd 0x158462542f5869a 0xdb62b783a0864b))))))))) (q (q (q (q (q (q (q (q (w 0x1ffa1d0c55f10e1 0x6321e9c77901d2 0x8ae01581870456 0x61e0e18d19030d) (w 0x21121ebc6250f6d 0x241d544598ad6 0x201400287ee88bb 0x11de1068aba88eb)) (q (w 0x63625d82e70319 0x11ee2ba833f0a65 0xa9c4668a6f1345 0x113c1ea89b28903) (w 0x174c41b44838a46 0xa9c3e485148947 0x1fbc30d88450946 0x13ce3f782a70bc6))) (q (q (w 0x142617e8ad518e1 0x4d627781351511 0x145600c80371095 0x12ec2908a8b02dd) (w 0x83c425416f836e 0x107427685188a53 0x212c0e6886e8a5b 0x152e42b80190a2a)) (q (w 0x15362a584bb1219 0x181428b87c708c5 0x12322a7cd9709da 0x12362a6884b05ce) (w 0x18342e085950a9d 0x186c43e848d19f2 0xdda246c54b0976 0x145c3778463083e)))) (q (q (q (w 0x14a22a6c5c10752 0x1234437854b0b9e 0xe2c1768388891b 0x1334269832085db) (w 0x64627581908a53 0xa9c548816310e1 0x152e2eb84cb009a 0x364c2a58bdb10a5)) (q (w 0xf5e1eb84eb09e2 0x13ae081806911c1 0xf5e17e83d70ef2 0x13aa2a5c3d5186d) (w 0x2f0a275c77905fa 0xeaa2a7c067180e 0x1edc611855b9a9e 0xa9c0dc8c150c4a))) (q (q (w 0x157c2a787568abf 0x2f0a2a7c4eb054e 0xd3c0ce455f91ae 0x32e443881e70ad2) (w 0x67617e85010c32 0x17142ee81870a61 0x12d4224822b0a36 0xf5c153819d036a)) (q (w 0x1320cec85309d6 0x1de21ebc5d70a9e 0x214c0ce83130abe 0x12c46c9419d87ae) (w 0x146e1538a4289d7 0x36546c984b10a41 0x2ffc28d88530322 0xfac6c9451b835e))))) (q (q (q (q (w 0x3fc12981351512 0x6744224135835e 0x179a09ac13510be 0x34fa09ac1350a36) (w 0x4d609a8815054a 0x1edc40a8afb1111 0x4d442f8a8f1ace 0x10940a488ac826b)) (q (w 0x12942588d9314ae 0x10c42ef8579121a 0x1ffc17481350bc6 0x211209ac5e3054e) (w 0x217c0ce81631262 0x4640908d7b151e 0x58a212c00b0006 0x21c40898117151e))) (q (q (w 0x109449c8a7b0d9e 0xb141e7451b854e 0x243c36781571536 0x146c422819d10be) (w 0x676153842501ea 0xa9c6dd8257150d 0xbf40ce4425809a 0x6760268425102a)) (q (w 0x36ea212c3031161 0x1edc21288151612 0x3d4026819d035e 0x1341538de50bae) (w 0x33345e1419d8bae 0xa9c18d869d1136 0x205417e85d7009a 0x1714298419d833a)))) (q (q (q (w 0x12d422481870456 0xa9c30c85dd036a 0x4d40ce88530626 0x40c1e641358a02) (w 0x67609a8779030f 0x295c48684a509d5 0x1a7444d8ccd10e2 0x67442f84310636)) (q (w 0x29ac3db419d85fa 0x118c26584ef172e 0x9e448d83650b8a 0x68c06581a08457) (w 0xda404f824f0d9e 0x15dc2ab82ef0aaa 0x384204fc5230362 0xd2c1dc823b16ea))) (q (q (w 0x388c04f81df03e6 0x9e409a87790a46 0x1d5c26581b10aee 0x189458188c10f6e) (w 0x8ac154885f0206 0xbf4415887114f6 0x27e13c81350ef2 0xaa2065c0631769)) (q (w 0x2a4436383bb03b6 0x21c40f38c3e8343 0xd2c1c4832d0342 0x3ec3db84ef08d2) (w 0x1a413c87e701ea 0x4d43bc856f05fa 0x21141eb885f13e2 0x3ee0ce8853013e)))))) (q (q (q (q (q (w 0x7ce513868d0509 0x21c40d085511499 0x13bc0f981df03ce 0x15bc07d80c10f6e) (w 0x1a413c87e713e2 0x21141eb885f05fa 0x1de40ce8853013e 0x1a944e2409f826a)) (q (w 0x26b46c9409f813e 0x22343db40fb94be 0x6763bc80f501fa 0x132c0ef80b30ef9) (w 0x1edc1818b9b1722 0x1de403487e7049a 0xa8c422856f026a 0x205400288710b3e))) (q (q (w 0x19bc51340b3813e 0x68614d81df05ca 0x217c4cb8a8f1bea 0x1455e88710166) (w 0x4d43bc82a304ae 0x2ce04f8815108a 0x27416383c30569 0x1c2c18a82bd0b6e)) (q (w 0xbc4172869d0d76 0x87c04d82210346 0x68412f825d0d9e 0x132c26f81b115ae) (w 0x5942cf89970eae 0x20cc5488871180e 0x1ffc2b780690fce 0x4d43bc88450166)))) (q (q (q (w 0x26e04f88151bea 0x132c3ab81b105b5 0x2761a78997139e 0x7742cd83410a65) (w 0x15cc177820d15a6 0xa24367809d10e2 0x1a42e3825f050e 0x4d43bc88450166)) (q (w 0x27c40a809b1bea 0x1e643a382148137 0x14ac0fb82ee813b 0xff454141a18ae6) (w 0x6c6265851905ca 0x684438859f132e 0x12d42c281ab0d9e 0x1ffc2b7809b013a))) (q (q (w 0x4d43bc88450166 0x26e04f88151bea 0x26c04e84b512e5 0x1de442280b30ffe) (w 0x3f4060409b826a 0x1de4034809b0f6e 0x3ea04dc845026a 0x38409e80f5115a)) (q (w 0x195c10787990d1e 0x9343db899b0d42 0x1ffc04d885f0862 0x1de442280690166) (w 0x26e04f8815026a 0x2761e982a31bc9 0x211407382571485 0x26c429809d0ef2))))) (q (q (q (q (w 0x2ce09a809f102a 0x1de442280690181 0x39e05980f5026a 0x37d452182a317c5) (w 0x214c05980e70f6e 0x26e04f88150136 0x162c059c563159d 0x73c464853710e2)) (q (w 0x1a8c48e870f04ce 0xcec3a3831d0d3e 0x15ec63e8c7881cf 0x98c19d80e7096a) (w 0x39e174809b0af2 0x20540738c590099 0x31f2073c09b013e 0x12d461d40fb896a))) (q (q (w 0xf4c07088530f32 0x4d43bc8c590ffe 0x39c04d809f102a 0x173c6578852813f) (w 0x214a073c09f10f6 0xfa209ac5cf19da 0x55a09ec433094a 0x76c3ff41a1835e)) (q (w 0x8544dc8276842b 0x85613187230d4e 0x114a115c25f13fd 0x14521423b813e) (w 0x37d467f87b6849f 0x9c455e86a5058a 0x6743e783dd013a 0x1de452182a304ae)))) (q (q (q (w 0x21dc2b48845063e 0x80411d886909aa 0x2741278870813b 0x395c3bc409d902a) (w 0x80411d886919e6 0x93e65f8738833b 0x21c44be853b0c2e 0x21a426a82fd033a)) (q (w 0x27604e8a430476 0x8ec0cec61f1969 0xc67242858402 0x148c1dc8bcb0752) (w 0xb6e1ba8bca850f 0xa1417e89491089 0x80404e823b10d2 0x33cc434428590e2))) (q (q (w 0x1d43fd42e98476 0xba465d87788627 0x2aa1c4ca430402 0x2741c48845069e) (w 0x55204ec28503ce 0x1d5c0d68c151b06 0xa9c4f6805500ce 0x55607a87128157)) (q (w 0x19c3ab81ad029a 0xd3c15389ed00aa 0x135c3db8389108a 0x79c1748779013a) (w 0x21a41008a43050a 0x2c74026409d8476 0x187c04e88150402 0x35dc422409d8476))))))) (q (q (q (q (q (q (w 0x175c04e423b90e2 0xa1608a8d7a813b 0x287415b8477043d 0x10d412d86351212) (w 0x2ba42e48a86856f 0x20521c4cd8305d3 0x30b43674285850a 0x31ea1e1cbd11272)) (q (w 0xa1441287b7090a 0x55c61682e91b06 0x1f9c04f886902a2 0x1eda1e6c09d10a6) (w 0x360c14282c5098a 0x27442981511a5e 0xf361e6887b08b2 0x192418e87450971))) (q (q (w 0x1c8c3ab8ca30d4e 0x116436785db00d6 0x1543f38799056e 0x12e44ab852887a7) (w 0x20cc43b8ca30a16 0x1c8446f89f1108a 0x24a21ebc4590bb6 0xb140ad87b70606)) (q (w 0x1b3c21a89090c6a 0x10fc22c83d700d6 0xf4e1e9817300aa 0xf5e038806b0d9d) (w 0x18cc1eecd23153d 0x1b3a000c0010c52 0x176a229c121022e 0x21ea23bc56d165a)))) (q (q (q (w 0x4e452c82a71916 0x1d5c17d8ab889d7 0x21140dc88150f6e 0x15b41e68c0d0c1e) (w 0x26a45b782c50676 0xa41398271039e 0x364c04f887b0fce 0x113c23e8a0b17b6)) (q (w 0x243442f84490b92 0x114a0dcc86909d6 0x11541a5846901ce 0xe240a840e790e2) (w 0x13ac43481af0342 0x114c1e6885e8343 0x5440ab83c305d2 0x39c40a438989d6))) (q (q (w 0x217c68e843114ae 0x143c181831b12a2 0x27c43d856d0712 0x21a45058bdb1b26) (w 0x39e0d087b70372 0xc4a0d0c8bb1985 0x217a0dcc15317a2 0xa9c43d8477026a)) (q (w 0x4d609c81b914b2 0x237c242894b0a0d 0x217c390890d0862 0xa9c43d8477173a) (w 0x1edc09a884501ce 0xbec22c8d548627 0x24240c182b68787 0x60c44842b788fa))))) (q (q (q (q (w 0x217c48685e50862 0xadc1eb81bd0c82 0xf0c43d831b0d3a 0x39c28087e705f6) (w 0x54c3db81350712 0x29646f241358626 0x4d609c8135102a 0x4d440a8b090509)) (q (w 0x4841628a228307 0x2e7c42f831713ea 0x6f617d80f508ee 0xa16548875d10e1) (w 0x1edc17d81bd10f6 0xe2409a814901ea 0x191404c41358306 0x192418d8a15015e))) (q (q (w 0x142c1a886f90d4e 0x135403382f5120a 0x1e6443b88451946 0xd0c4bd40998eae) (w 0x31f419e8a7b17a6 0x63c07385010132 0x52408c80f5035a 0x46c40a8d83028e)) (q (w 0x4d40d3811d10be 0x8542ed40998712 0x360c04c887b0ada 0x2661c481350292) (w 0x54c5ce821507a5 0x39c04c81b9108a 0x79c1a780aa8293 0x52443d8a9110e2)))) (q (q (q (w 0x26407381b9108a 0x125c45c40ab826a 0x237c25c850b08de 0x241a0a4c5db0e42) (w 0x52420684051526 0x237c18d8a1505f2 0xb2439187210d4e 0x15b459e85db05a6)) (q (w 0x21dc05582a710f6 0x69c3cc80e71066 0xe2409a81ad0eae 0x2ac2d988148157) (w 0x64a055c1350fce 0x217c2188149943e 0x4d40d380990156 0x26607385010712))) (q (q (w 0x35041ae40ab9546 0x39e36586ad0716 0x54209ac0270d9d 0x60e055887b054e) (w 0x26844db84db01cd 0x2394243848f03ca 0xbec5398b910d42 0x15454d82c5063a)) (q (w 0x55c42287571946 0x1edc40a8939182a 0x60c08e812308a6 0xa9c46688690aba) (w 0x21dc055887b013e 0x214c04e885f1066 0x4d466540e78132 0x4d62328b190872)))))) (q (q (q (q (q (w 0x19e42338d331995 0x142c4d386f90696 0x157404f88691946 0x132c02a8845119a) (w 0xa9c0738147026a 0x264429809d10be 0x4d424083d6826b 0x214c04e885f028e)) (q (w 0x39e43d80e70132 0xa1209ac2a702a5 0x1edc40a887b05f6 0x4d407a811d0246) (w 0x217c43d82a701ce 0x32ec04c8853013a 0x2b32055c0ab10f6 0x22ec46f8b0b16fa))) (q (q (w 0x1c8c38c87210d4e 0x9e406882fd0bb6 0x4d62e9809c81cf 0x60e09f84a10289) (w 0x13341d38b0d1269 0x6920c7c84109a6 0x64e1498c3b0962 0x3f448a41b98ffa)) (q (w 0x124422787f0837b 0xaa45484215890a 0x235c3fb8139050b 0x79c6f842938fd2) (w 0xaa414983b4856f 0x6e43f742938272 0x1a844db8657003e 0x17643f5831b17b2)))) (q (q (q (w 0x29342a883ba8373 0x8146b681df039e 0xbd603489a1136e 0x6e417cc2190fe1) (w 0x1020dcc08d0ec2 0x14c4114822d036e 0x16ec2c5874107fa 0x1062b785b718c2)) (q (w 0xd3c1f2821b132d 0xc0402685630fd6 0x26020dbc1b905ee 0x20640db87ef0326) (w 0x22ca0dbc7f7009a 0x7dc14883750752 0x1042ce89270aaa 0x1a8438689830f02))) (q (q (w 0x1d841bd856f05ea 0x15cc291804d011a 0x1fbc0c982f88083 0x2a44181879f0082) (w 0x114417887610526 0x10604681b9036e 0x1043f980251301 0x9417c4041809a)) (q (w 0x25e1818096811b 0x1a40208a090fe9 0x197433c801e8327 0xd3c1be850d0df2) (w 0x2343f987eb0326 0x113a00fc0410fea 0x1fc4196801f090a 0x25da00fc08d17e2))))) (q (q (q (q (w 0x112c2e28c79004e 0x1fc461d807f0746 0x64e2bc808d17e2 0x7e196801f0fde) (w 0x16f436285f11675 0x1264445856f10ca 0x103c00f8139009a 0xa020dbc0410fea)) (q (w 0x277c37881b99342 0x1fd4207801f036e 0xcec3f8401f8082 0x1fbc0468bf10326) (w 0x113a00fc01f0327 0x15e419d83a300fe 0x1e0203fc2f900aa 0x126437a41b79102))) (q (q (w 0x1340db81f785ae 0x1043fa840f00aa 0x1fc3f780670e82 0x1fda0dbc01f0ec2) (w 0x53c07a83390e26 0x25740fb87810366 0x103c0338741036e 0x1fc3f782190fe2)) (q (w 0x1043fa804d00aa 0x7c3b0808d0fe6 0x1fdc40187d680ff 0x2343f980410fea) (w 0xdec00f895d00fe 0x81c50089e4836f 0x1c5438686791342 0x148c621859d0cfa)))) (q (q (q (w 0x1fd42b781b70ae6 0xbe20dbc07f0082 0x187c65c41f78676 0x13410dc5ef0433) (w 0x854286422d8082 0x79c102867711be 0x1fdc2b1807f12ba 0x13402087f5045a)) (q (w 0x1dc1d14215803e 0x7dc10a83fd082a 0x1fd40db87ef0af2 0x1de00f87610082) (w 0x30c43cf81a7021d 0x1aec36088950de6 0x1fc20785610716 0x1fdc02087f50f02))) (q (q (w 0x1fcc03b8a911006 0x1d840c9837b011a 0xf2c3fa4077803e 0xed404687f30082) (w 0x1043fa80770b4e 0x7e026801f0ec2 0x10606987250b95 0x16742dd82f50e19)) (q (w 0x1362b7840f1886 0x1de1ff834d134d 0x22203fc4cd11b9 0xffc2854089803e) (w 0x1fc401287f2811b 0x7c3fe8ad10112 0x9625a8110803f 0x221a025c3f50095)))))))) (q (q (q (q (q (q (w 0xada044cb090462 0x192c00740d385fa 0xc14159410f838e 0x64e26b88988223) (w 0xdc466a8b7508d5 0x5421881c9036f 0x12b44b041f78a46 0x8b60908bbe842b)) (q (w 0x9ca0a3c14705d1 0xeaa149c2570542 0x27442941138226 0x288c4fa42b390be) (w 0xba627a849c856f 0x14602880450735 0xbe609881290755 0x215a182c0ab0ef1))) (q (q (w 0x2b7c42a43138a2a 0xcf6318801e8673 0x166a1a1c5d5003d 0x148c1dd85310682) (w 0x256c40a43418ae6 0xcec2418c36869b 0x2dd44e443518ae6 0xdbc4b180a509e2)) (q (w 0x112436984331b1e 0x12d45ed897308fa 0x260c3d087830356 0x202c17a86a11336) (w 0x25742b98523009a 0x20142b78a9104c6 0xcf440a834d06a2 0x33452f8194814b)))) (q (q (q (w 0x6dc15c87bf0da6 0x33629185730862 0x148c0668b530db9 0x1344f040cd8ae6) (w 0x10fc5288975100a 0x32e4548861b1016 0x103c1fd41b7814a 0x148c1c188050ade)) (q (w 0x33440484d51c7e 0x186c40581b7100e 0x2962b980a51972 0x3362d8820d15a5) (w 0x2b4a0dbc5d7003d 0x166c1a4853103b6 0x7d41ba83a91366 0x7e42aa8553041a))) (q (q (w 0xfe43b5433d8a46 0xdc6026883886bb 0x25cc4df83470a95 0x8621bac5730a46) (w 0x10ec62b42198a02 0xe262cd8ad286fb 0x11ec0138ca71185 0x8642b98239067e)) (q (w 0xed6002801f0a46 0x1400f82391185 0x8641da83ab1806 0xed6291857307ce) (w 0xee41e1c29116c5 0x148c5488c2f0aae 0x2fa43d343cb8ae6 0x1bcc38785b8879b))))) (q (q (q (q (w 0x132c1e6840f0a16 0xd41458c65143e 0x162c2ca8ddf0012 0xdac538820d15a6) (w 0x148c617859d0796 0x2a4400282190ae6 0xf2c1b880ec8797 0x1410c8239076a)) (q (w 0x2942b98685014a 0xf2e4b983aa876b 0x2b4c2fa85fd128a 0x10c415c85b1041a) (w 0x15cc00285df0b1a 0xdc43b642b98a46 0xae400282190472 0x30bc1da86850706))) (q (q (w 0x29410c85730a46 0x97c21c8c568433 0x15cc291858d16de 0x187c2ea809a8573) (w 0x9c653801f1972 0x1461b822f03ba 0x21f204dc5730776 0x10bc3a743718c36)) (q (w 0x3a42b780bf076b 0x1dbc424883b139a 0x91453c825106e2 0x17a421b89d1043e) (w 0x5429185950012 0x2d4c015801f0d0a 0x8bc0ee8027194e 0x15cc1dd8005186e)))) (q (q (q (w 0x26e04d836b0696 0x154c1dc83c31521 0x15cc291809b0aae 0x29c410683888137) (w 0x29341b58009006a 0x148c548828b0522 0x1b5417c80050ae6 0x148c17c83451522)) (q (w 0x187a0eec09b0ae6 0x22117c035066a 0x3141da4245868a 0x20ec27d80e90ade) (w 0x17b430d876f1092 0x172c1148ad30422 0x2142a4843907a2 0x9141d5834900f6))) (q (q (w 0xa241178a5f005a 0x163400a8cb91522 0x26c002801f0d0a 0xd2c2aa8b6703ba) (w 0x148c2b9855306d6 0x8345388b10805b 0x148c2988ad30572 0x1eb2042c0050ae6)) (q (w 0x287c26580c597ce 0x29c2074cd0d18ca 0x186c1c483b9041a 0x2d8c04283d101d2) (w 0x774016859d1972 0x142b985230136 0x27a016c0a50432 0x32e4002861b0686)))))) (q (w 0x215411c861e810b 0x15cc3428cb9010a 0x27c4344085800a 0x3a600c88548137) (w 0x29410c802d0109 0x5b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3925075450783618377343316166826187305271738372),(2,15503646901),(3,616563963073941917856054018180),(4,119860593524869),(7,119860593524871),(8,138552827101237),(9,119860593524883),(10,163),(12,16979255381),(14,7181353014),(15,1474612),(16,53331213066245),(17,138551887462453),(18,8302034749398522765457),(20,8301994201055870820505),(21,12080947341),(22,16711999542),(26,1139534965237276850),(27,139102516093015),(28,9297870650066969813079),(30,544992735355396121),(31,71334962276490719014715572),(32,75566202618122520841584795),(37,126457260597391),(38,1121523307318419481),(40,936859236566360199),(44,14647043593583743614985),(45,139100369076397),(50,1062973770632175749),(59,31435650401716857226207240),(62,109961364504713),(63,436899747497435206),(67,9335092931777203462169),(68,7010591510958527684694),(69,423386198627786759),(70,1585320401457242185),(71,117112150016197),(72,9445872497403442348197),(73,3800466176181677760537),(74,12618036868861837647879),(75,6510313503),(76,1135024216233681020),(77,138555176222816),(78,138546787311701),(79,138555177050236),(83,980554900497293899664101752861),(84,9335174025161019752520),(85,138550613057660),(89,24696946791),(90,17248002145),(91,129672347174268019105546306),(92,1139547059529613432),(96,17044108132360),(97,118207298977924),(98,1008893185332346974),(101,468395253645361169),(102,8818606644303742222516),(103,9335070434673412186245),(104,1491011),(105,60480119693367),(106,136904701485197),(109,14290925122928562816854202253966360580),(110,51509734987502575441508606129532452868),(115,4464589504579327418397),(116,1139533865389129813),(117,423386195406520339),(118,1139528367697231896),(119,3837359656632179785736),(120,25388475337673277540712452),(121,153937332346885),(123,123709353918621),(125,1013427027636887685),(127,1013428126947205273),(133,1139537711398125655),(135,1013428127752880263),(136,1878034033922203674),(137,716156463525970052),(143,325344506761198065771400535220067951493144),(153,14295908557),(154,16912146517),(155,7896021713497137275014),(158,123709756711113),(163,64382089111533783996244101),(164,623989487578789411658071769238),(170,680100174420844599),(175,1819512529882685493),(176,7342628399585154056345),(177,6912983095),(178,468422195304538120),(179,548888),(180,1022603459223115387544812716135),(181,1013428127148531847),(182,100617461899414),(183,77380587521265688409940052),(184,40136201150486),(190,933471777132081951143509958681),(191,8120770627),(192,3800466176181677580310),(193,15090697708023262158868),(194,1135045110847455431),(195,5838921753),(198,9335065910729732497548),(199,123323420671528301392224322),(200,9445746396066267529375),(201,29319661219451687393239062),(202,14295793811),(203,7859249834636969386117),(204,57181517430839),(205,66525352935484),(206,1135044010799005897),(208,27716804663),(210,1135044009590882505),(216,4564086902800002949421462715031625),(219,1474645),(220,1896059428487594009),(221,7342659925882862485639),(222,391846155010646024),(224,10920940899535962677256),(225,16913375373),(226,1040449724912705683),(227,123709756727431),(228,70126036425336046155350150),(229,103366442524806),(230,139104932864213),(234,9150598491986426708088),(245,170431214968879),(246,193520556679197),(247,10847144912193109417990),(249,2693503888177611612182),(251,70126220901801576034115730),(252,8781695141208057626798),(253,126455515504774),(256,16643711061),(257,732917934022602877953355579400),(260,9482765992150951239860),(261,307041168527758110209454997532),(263,123709488275613),(265,210013633912911),(266,8080633274370245255325),(269,136904701640829),(270,3657725124163509827741672981059496995748724744),(271,102266259734690),(274,1335320),(277,9187334333252542603411),(278,1040449725516685447),(280,824242854582845526),(284,1139537711398584407),(285,9298194951023394299991),(288,1950115816813010952),(289,262463237855234218180017823750),(290,119860593467525),(294,1013428127954034847),(295,3137591),(297,120410952949913),(298,436900842579345425),(304,837769598330101906),(306,262470492037476332793527386156),(311,846777897297813668),(317,31435650401713007324504072),(318,34088551759894),(320,1477224663142137881),(322,1121523313023549592),(323,76170886965419914816962742),(326,8117414155484079988869),(327,118210788794515),(329,100617461989529),(330,3375166),(331,1153060608465920213),(343,1067461426200092850),(345,138552828133500),(346,4575283464424686731308),(347,7933059321782179635334),(349,4503234731599910820776388678795406),(350,12101528030948740333593),(351,109958075646019),(352,196819494297673),(353,1044959370512056493),(364,1387137825308385300),(365,574474002033391397288128462982),(366,549700692145365843257385468049),(368,1589814650067845128),(370,227056064061513),(372,7933045821429597528223),(373,860291444757594268),(374,812186592599899355134134648836),(375,136904701231270),(378,15533280033371230642201),(380,118209782145156),(383,1139523419156750481),(386,138550612819992),(388,495449289015943193),(391,56631359144023),(392,118211593625671),(393,1139537163924217958),(399,136902688039065),(400,2515281262251981731506388558430236),(401,188022998622275),(402,3800421136337113104392),(403,896305396087570564),(404,950348591616016516),(405,124804368744580),(407,5192910944804508034723052925460600),(408,13208765033582005379127),(409,32039854985043498058162180),(410,123709756727446),(411,120960977641668),(412,1139533865389334624),(414,623993719446428428362181050550),(416,9298280536464717873316),(417,1474685),(420,954875284611965060),(422,138552693669942),(424,1135044010798915785),(426,463924093772226582),(427,436896996771946521),(428,15235457225),(429,4464580493531446583313),(430,1121512867729408024),(435,138552693170260),(438,980559736200540834082920611898),(440,1139547610023682263),(441,1035945575865450695),(442,1135044010798915717),(443,1035941177416278150),(444,1035945575865442438),(446,1126026915133931667),(447,126454038192152),(448,901182),(449,9335174025162765541577),(450,162734633435172),(451,1062973771169046661),(454,3837193012448703184904),(455,17614238568165740544017971682778382365),(456,8523382168584002486419),(457,21542715447),(464,1135033558257049705),(466,12839492374438441811996),(467,15053020595190753755202),(469,9798992004),(471,932334193106534532),(473,57181517307912),(475,391843406231576584),(476,1044962122311254214),(477,136904701411492),(478,193520556818509),(483,1076480171736342663),(485,120960574439558),(487,34088887443478),(492,7261652348471514111895649307656295),(494,8276203673190378826876190141726749),(495,1116992223658836031),(496,13209454081026391023695),(498,57180443762761),(500,120960574963913),(508,1121512867729973332),(509,495453140125728848),(523,3547325),(530,3691241494),(531,139102516387987),(534,123160269340830),(542,75264155684696749931675782),(545,12544222866020157857817),(554,468430990793490487),(556,1135017065582633065),(557,7139670653093635900641845482405892),(558,981897982155833478),(559,53332152868886),(568,7785431311701242953865),(569,626467785619688874760287625378),(570,1040441469917642804),(572,153935184863237),(573,1040455772226748549),(574,14765695123),(575,1333122669205569543),(582,1139537164662710374),(589,53332622778428),(590,8191322758108935544991),(591,138552828133462),(593,116561655341128),(596,549710364843370507276530139281),(604,544992736026787920),(610,544992733543456799),(612,794655),(627,131406069612745),(633,9187491968584946090036),(635,116558434115608),(636,14942159953224739758086),(638,1153060607123431581),(639,968375087236694163),(642,1585320401323089993),(644,7382466615),(648,981901280825409620),(649,532377691032734936044090761224),(654,139102919499972),(662,8302025743298712567953),(672,138552827387990),(673,136353669947512),(674,1445699461991989256),(675,843807),(676,8523395679379461947524),(678,633901168695811224612172914893),(684,3468379728163981434902),(685,6789122482486937436292),(702,3579082721599223398408),(705,153933574250501),(706,959367336615452819),(707,495453140125712457),(708,21475205149),(712,3468379729265103708185),(713,1639378441399271468),(717,138554371571884),(721,1657381844389855279),(724,1012738319093439244299231444996),(728,16040706222),(729,824258248484053145),(730,1013428127752904905),(758,138555311210682),(761,68726725247005),(767,262463237744594294381683556356),(775,8301967165713808564359),(786,5838921759),(787,1769950938648330244),(788,1787965337157812228),(791,1823994134176776196),(793,1842008532686258180),(795,1261055728110739473),(796,463924093772029977),(797,6510215199),(798,53332488675388),(799,9445872497404448899181),(801,3318029),(803,3481873),(804,3547409),(806,193520556793885),(810,66525352632340),(811,3449113),(813,3514649),(814,3547417),(819,569514685130579030131716055190),(822,9335169515514951745656),(824,819740898182479925),(826,3481897),(828,3547433),(829,1783483730447679532),(830,202317522280521),(831,8117414157133750182035),(832,1842030525603495980),(834,136904768413849),(837,262474420603587145679784525828),(841,9445872500154704765134),(843,529901208557726609681908179077),(844,108313439338637),(845,1121500773102297223),(851,3547457),(852,3252549),(855,3318085),(857,14462706768234515324934),(858,262472608100405034158728986628),(859,14942340130748496445506),(860,963886874127228953),(864,3481929),(865,53332622835772),(867,8523395679379462021252),(869,14610298737421724516418),(872,963850593599782998),(876,3514711),(877,210013231177783),(879,16040706225),(880,463918595073040406),(881,2213847999418284015624),(882,1008928926910234782),(893,40136201150484),(895,3481959),(898,37480722203628425615786028),(900,31435023117833409453539336),(903,3481969),(910,139103322153170),(915,66526963810377),(916,128107400544421),(917,1261055729318748185),(918,7181500510),(919,391843407708020765),(926,1153060607123661005),(927,9335065928324670046342),(931,138548934582325),(937,9335034403677772824780),(942,56629010030614),(946,1035946125218201747),(947,1117012568181407864),(957,5838962719),(958,122060220833990),(963,7268841412844082880644),(970,1333122666722435089),(977,9150598493085333971064),(985,7895895594564756512854),(988,170431214968854),(990,968389374981496855),(992,9150409303414520447096),(994,170430141227039),(995,8486484173537817460935),(997,12618036865012607426579),(999,423386195406536724),(1004,136353669906519),(1005,25637412967),(1007,6789090952338454929463),(1008,1540282755445891091),(1024,1135034664614502596),(1032,1139511323186667673),(1042,990909026882601092),(1045,843831),(1046,163284725334096),(1048,1116972980930379896),(1050,3984965147611239751697),(1063,262474118076966323544475885574),(1078,15089828501747556081668),(1082,162734700404741),(1084,3088439),(1087,6912704567),(1089,153933305774097),(1090,2892057),(1091,855785096552554646),(1094,828762948898119830),(1095,222122824515637),(1097,6715317457704702353462),(1098,3383639),(1099,1139540463332327612),(1100,3579091732649990103062),(1101,3383607),(1102,247718872306884616),(1104,436879402975092761),(1105,12101528030949210136644),(1107,153937466564615),(1110,118211594543254),(1114,16846127317),(1115,120960910532814),(1117,3383679),(1118,689133764974657566),(1119,1396163716931960851),(1122,1013428127551529110),(1123,138555109081141),(1125,2629929),(1126,136904768397465),(1128,60479649857628),(1129,56631359160393),(1130,1657391190708641872),(1131,463918595274367001),(1132,3416405),(1133,1049422284114690072),(1135,3514721),(1137,176478126587984),(1139,1724931989905834064),(1140,1040449725517078678),(1141,9335169523762027266236),(1143,999917328266346631),(1144,25636356151),(1145,51682885427225),(1146,32989040074774),(1147,115460348701911729183047790),(1148,117111747322013),(1149,1121523314298577031),(1150,3837386685926659776537),(1151,752161617890566224),(1152,1153060608666992819),(1153,2547774),(1155,262470492037476332793191841836),(1156,103366442524819),(1157,7933005284632488460420),(1158,14765711573),(1161,139102516822173),(1162,32987026735112),(1164,53332622835774),(1165,9187519004480523280566),(1166,3416373),(1169,3137598),(1171,136905171460294),(1172,66527433310268),(1173,1013396238090027144),(1174,468394154133733384),(1175,3383655),(1177,9335052421375286984858),(1179,1819512527466643500),(1181,1860047126223708230),(1182,21542789182),(1184,1585335794821341257),(1187,122060220833942),(1190,14295908553),(1191,1139534415614607388),(1194,138555311251631),(1198,1121498015665127448),(1199,138548666081304),(1201,1040455772629491847),(1202,20804198438),(1203,27649359932),(1204,19932356637),(1205,1819512527667970077),(1206,1261048031395127301),(1207,30240126844957),(1208,227055661408278),(1209,14765695109),(1210,1121523315238314166),(1211,1044959372659728548),(1212,463910897954775065),(1215,3375164),(1217,21475860509),(1218,162738794725414),(1219,123159530176565),(1220,14765744341),(1222,9445872504553221038268),(1223,96717976576180674074034180),(1224,21475270685),(1225,3449175),(1226,25636487227),(1227,56631157776457),(1228,1139531116677685405),(1230,991292),(1231,1139538264241840329),(1232,3449161),(1234,31435650392705809278091272),(1235,31435650401713008532832264),(1236,120960574595205),(1237,51681207705638),(1239,1153045214430617760),(1240,21475270701),(1241,1135034664614461636),(1242,1139514621721690274),(1243,3449129),(1248,101167352160420),(1249,188022998622278),(1250,2621495),(1251,138552693424152),(1253,1139538264241840292),(1254,8560307186876347433160),(1258,170434436251703),(1260,202866874957832),(1261,436900847075967036),(1262,65894242622850078675615876),(1263,193520556802121),(1265,5571380628855558709256),(1268,1010196854899879905402200621122),(1269,3837283095438648721416),(1270,436889300727283720),(1271,32987026735124),(1272,3514697),(1273,15436677225),(1274,14430150852),(1276,193520556818449),(1277,391851652568784904),(1278,153933305790481),(1283,136901480063140),(1285,15101288661),(1287,851279847053607069),(1288,1044952225028669572),(1289,486445940870971472),(1291,40134724755476),(1292,129756533653668),(1294,101167217918125),(1295,120410952949910),(1296,1333122669205569561),(1298,436889300727177236),(1299,162732620169241),(1300,6715317487940734992405),(1301,109960827248721),(1303,1121499673590669476),(1304,3440702),(1305,25636429918),(1306,1657385142991691821),(1307,3579082725447514095624),(1308,1121500773102297238),(1309,1585320400316342301),(1311,2287643984011888607240),(1315,56631358988348),(1316,2621487),(1317,12819210398),(1318,136904701427878),(1319,136904768413877),(1320,1139528367697477686),(1321,60479649685566),(1323,1040455223410835663),(1325,8121024567),(1326,153935319080967),(1327,119861063303365),(1328,2629913),(1329,123709756727494),(1330,34086538362900),(1333,3375135),(1334,896317493198864519),(1335,16711753912),(1336,16040648878),(1338,495455339618820166),(1339,84631596599101415626055688),(1344,6912720956),(1346,828754151395762311),(1350,1071983720074371111),(1352,16711999672),(1355,1612398074985766950),(1358,74959046177398833338679416),(1359,123323420585954960468361245),(1360,126457259958377),(1363,210013633863767),(1364,126458065182804),(1365,1044962122310688903),(1366,53329870970909),(1367,8228216247906159075487),(1368,124806919266468),(1370,66527433572407),(1371,792313664997628419433094897693),(1374,101167217918085),(1376,828762948898250902),(1377,176478999003198),(1380,8560329696077853819015),(1381,120960709206217),(1385,1062977070576337068),(1388,8117414159882596360325),(1389,10134151199),(1393,4026982422),(1394,5838725145),(1397,1121496923267915929),(1398,15089733919008555704326),(1399,169328347815956),(1400,1135007172124975158),(1401,1135033560404377661),(1402,1135017067729715261),(1404,712735),(1409,34086538362897),(1410,14647012062339038109700),(1412,100617461899397),(1413,210013231210558),(1414,15053020599039849799746),(1415,1139540462862303411),(1417,9334863232799689334808),(1418,1945612220138913855),(1419,24696938600),(1421,968373436358566035),(1422,140754199961781),(1423,53332421550142),(1424,1396149973036507155),(1425,3088681),(1426,210014103625815),(1427,6862963503626974257287),(1431,65894242622850079749456006),(1432,1139527817807634633),(1433,9150589481488032718968),(1434,3547167),(1436,69521167687169556727668870),(1437,3547196),(1439,6510051359),(1441,193520556744781),(1443,153936527040534),(1445,999917328266420359),(1448,968387732626989206),(1449,118211795525765),(1451,21475729453),(1452,4575337523016398200898),(1454,8302034744997187920017),(1458,1261048030455603207),(1460,120960709206212),(1464,153936527040532),(1465,66527433097224),(1466,8560329705973257519255),(1467,468394154133717000),(1469,7932955736241568268447),(1470,210013231112254),(1471,591805464999363113124680351877),(1472,210013029646383),(1473,8043748802220925706402),(1474,76471568700152851159310493),(1475,1035942826683719814),(1476,495453140125556798),(1477,468430992605519927),(1480,57178765705224),(1481,56631358988343),(1484,176473294143496),(1485,7382745150),(1486,25233924169),(1488,1333132015054389273),(1489,886432171444096440866301599782),(1490,120410819149981),(1491,20804198422),(1492,130857387614409),(1493,6913007647),(1494,14942340134597927993410),(1495,14610298741271156064322),(1497,136903493492900),(1498,468395253645361160),(1499,1121496923267866774),(1501,139104932913377),(1502,70126220933327874010955926),(1504,1661881595122647120),(1508,8560257638483815964807),(1509,8560329705973257519238),(1511,1044949476249747589),(1512,14295834771),(1513,1135030266232430748),(1514,1121513419163902150),(1515,6980165687),(1516,843838),(1517,15101239501),(1518,138555311235258),(1519,981897982155882520),(1520,8117490733720645378193),(1522,138555177042104),(1523,7382745119),(1524,7382769695),(1525,1445715960505622566),(1526,7895918079571503816727),(1527,8818588612860923199624),(1530,9150566960191495512184),(1533,3088737),(1536,139104932864184),(1538,139103322153156),(1539,463918595274055688),(1542,828762948696744071),(1543,436900847076171798),(1545,77379554481079565893968025),(1546,828750302635237509),(1547,1860043277261791305),(1551,69521167673658758919274630),(1553,828749752879423623),(1556,495453140125712464),(1558,101165808427143),(1562,227055460081686),(1563,136905037242564),(1564,118211795796118),(1565,14765695177),(1568,6004048859930054122430750962548772),(1569,136905171460193),(1571,463918595274121233),(1572,227054990180374),(1576,968391031162069127),(1579,137454457340082),(1583,162738928943112),(1585,138554371571901),(1586,122060489285782),(1588,21475328055),(1590,17181909193),(1592,25636487223),(1593,1013429776953188487),(1596,1044951125181497476),(1598,120960574890117),(1601,725163659088871452),(1603,68009715161149554038136982),(1605,991287),(1608,720660063086321797),(1613,19931783206),(1614,9445872497402972487837),(1615,591805464999363113124680351878),(1620,9335178530960543547549),(1621,53332622688273),(1622,3837359667077876072456),(1623,14430150789),(1626,140754200355017),(1627,139103322169557),(1628,17181909223),(1634,999917328669073543),(1636,140754199945369),(1637,116010826244260),(1641,122060220833927),(1642,8560329705974935371911),(1645,1044962122311327879),(1649,9445872500154972758173),(1650,76170886942901916948562052),(1651,1657385142991986761),(1654,14430150857),(1655,1720435537305329726),(1657,53332152868889),(1658,1139547610023387289),(1659,8191322758109539254407),(1661,139104932921569),(1662,139102651064477),(1670,1008926177124515936),(1671,262470492037476332790507159556),(1672,122060220588179),(1675,954848886466486293),(1677,824258249356419222),(1679,549710364806472495737670254724),(1682,716156463525953590),(1688,1071984270166999175),(1690,170981037752328),(1693,222108462866476),(1695,1013411083510341785),(1699,1333122666856652817),(1704,7261558255355645797758816974585919),(1705,6510272567),(1711,1842030525804879918),(1712,66527433646135),(1713,309517049676330112222436499502),(1715,140754199961753),(1717,27716804670),(1718,1333122669205553177),(1722,27716804702),(1723,56631359103049),(1724,66527433646174),(1726,1396163717401862163),(1733,1819512527802261548),(1734,76471236537145840095379486),(1736,202317119676496),(1737,1135026966690889852),(1741,139104932864201),(1742,13577299091389214728261),(1744,7231862353554427674757),(1746,860288145685758111),(1748,8264965591174996852832),(1756,9150287705672744869909),(1760,23019184222),(1763,9150598490336890331256),(1765,1139511872942538909),(1766,202326045163600),(1767,1116979577060253751),(1770,3023169),(1771,1044962122310926447),(1775,626467785914823264192418971780),(1778,101167352160406),(1782,70126184003803232857030790),(1785,60150848751903525773131908),(1787,193520556802065),(1788,6752310067929776644246),(1791,1657385142991986705),(1794,210013633888287),(1796,495453140125728785),(1802,1121524412534292534),(1803,9445872500151751557277),(1804,1914090321752105033),(1808,9150287688079015387221),(1809,1044959371854258309),(1811,1044962122310992038),(1812,463924093772177463),(1814,7464233776523039388354978947547180),(1816,626467785914823264192418971795),(1821,328791911802544148),(1823,1121496370223259702),(1827,1657381843852984383),(1831,1139527816062607517),(1835,136904701288601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610841 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27a042c5d50135 0x174c42340a58baa 0x8465d6888e83bb 0x2dd210cc82d0f29) (w 0x13b452b84690b8a 0x98c154422986d6 0x4d600c8134845f 0x1e32144c2d50d01)) (q (w 0x1c22145c78b0032 0x144c07a88990622 0xaa6207829180d2 0x64a148c4310521) (w 0x1c41d5419381fa 0x2edc0ab8c2d022a 0x171447442b98366 0xc462eb883685ab))) (q (q (w 0x2fba1a2c6850ed9 0x293421e824b008a 0x92e291802d04f2 0x9d21c4ce57003d) (w 0x2aac19443b584b6 0x1ac19443c38b8a 0x297a035c14f1922 0xb5c0b843cd89d2)) (q (w 0xf4631386b282e3 0x259407a81df1779 0x4841d543d3974e 0x3a6074884887af) (w 0x8340ef89850681 0x184c2ce81f90aaa 0x1a7435088bb136e 0xb42b9852304f2)))) (q (q (q (w 0xbf43b4856f0636 0xd060168bbb06a2 0x9e40fc8a710495 0xf9e2b98523005a) (w 0x2eec3b78341138d 0x16c40fc43418ede 0xbf401643f5841a 0x5c1e1814e880b)) (q (w 0x1eb4260867f1226 0x1f143c785ff01ea 0xb1c1668ba712ca 0x2124466801f059e) (w 0x9e406880191afa 0xb1e162802d10c6 0xb416387c51905 0x240c466801f059e))) (q (q (w 0x242a442c78ae6 0x2b4c265859518ca 0xdac2ce820d0c2e 0x148c52685551c4e) (w 0x15cc466896503be 0xb1c42a890313aa 0x30da163c02d1246 0x15241228d0d0b2a)) (q (w 0xf4c4ea836b18ca 0x185a1e1c573005a 0x42a1e9c1df1bae 0x2592206c573119a) (w 0x21541e184cb07a6 0x226c2918573081a 0xb1c18a869d1176 0x89410d809b005a))))) (q (q (q (q (w 0x1d4a10dc4050682 0x2400780130186 0x212061c4b70966 0x152210dc21b1776) (w 0x86c1c442c787ae 0xadc00f421b8682 0xb1c08b8548856f 0xc5608e8b50858f)) (q (w 0x1b6a1a0c0f51159 0x15bc673870b1176 0x16743b6802d0ed2 0x13da1e1c21b1886) (w 0xd462f783c306a2 0xe221e1c4331749 0xd461a883898baa 0x156a1e9caab1591))) (q (q (w 0xf5e0d68c23182a 0x9e42b981f709ed 0x6720fbc351005a 0x6762f7821b0a02) (w 0x1d6438a82d71675 0x7dc2ce8b1b0b76 0x86c20783511886 0x1d6c0ce87690ade)) (q (w 0xb20cec3430712 0x1da20fbc19d084a 0xb5448d434394a6 0x294a16ac02d04f2) (w 0xe243b48c430b3a 0xd440fb80f505aa 0x86c0ce802d05f6 0x3bc02a811e833b)))) (q (q (q (w 0x9441a5832d0ade 0x30dc3b489cd039e 0x272c06a85b10772 0x14041d48595133e) (w 0x86c62185730a46 0xd2206ac19d0ef2 0xb413c80ed12ea 0xd0a077c19d0ef2)) (q (w 0xbf401780ef0676 0x86c621859d005a 0x25d44bb80ec805f 0x9e40178a530ed2) (w 0x1de42b9852305fa 0x310c2ce802d033a 0xfa2017c0d50436 0x1da44ba80ed0866))) (q (q (w 0xb417e827914a6 0x17f410d8c430b3a 0x1de40178c371972 0xe741a140ef833a) (w 0xfbc7138bcb008a 0x3bc5ef85ad07e6 0x310c2ce80d5005e 0x86c13c85230ae6)) (q (w 0x294a017c02d05fa 0x1674016821b05fa 0x1354363883881ab 0x15cc5e580031736) (w 0x2fa406a87a70a46 0xb417e822504f2 0xfcc1fb859d0436 0x27d206ac21b1886)))))) (q (q (q (q (q (w 0x165406640ef94be 0x2334077851110a6 0x148c06a802f033a 0x3be10d8c430ae6) (w 0xbf4423824f19dd 0xb410d8c430b3a 0x47c4668006823f 0x3bc16d8003001e)) (q (w 0x354017802d04f2 0x332003c5730a46 0x3362b98523119a 0x15cc01788cd036d) (w 0xe0c3a94007800e 0x267c30f40d59b26 0x32e412583f301aa 0x9e42918c4312ea))) (q (q (w 0x67410d8501005a 0x26ca003c0070aee 0x3561d6833b0706 0xbf449984cb1735) (w 0x9e42f480410b3a 0xec406685fd005a 0x233406a82b3196a 0x67400385230ae6)) (q (w 0x3be10d8c43005e 0x2ab40d685d70f51 0x62c215828b0176 0x11ec19f86970056) (w 0x3bc21d84710652 0x1b7c02085fd04a2 0x17a4066820907ce 0xda400f80d50566)))) (q (q (q (w 0x9e465a824b119a 0xb40ce82250a02 0x1c1d683b1005e 0x86c62185730a46) (w 0x85c1308c568083 0x17a46ef85b10866 0xeb41d8802d04f2 0x233430f85730a46)) (q (w 0x310c01785011972 0xb6c001800b0436 0xec429185730082 0x1060168279000e) (w 0x85c4868e3104c1 0x33401a85b10bfa 0x148c00383ad0762 0x9e44ba821b1886))) (q (q (w 0x32e42b988cd005a 0x32e430f802f0082 0x25d2003c21b0a02 0xdf2017c02d04f2) (w 0x1d4c1d585e904b6 0xf9c4cf88fb0b5a 0x15dc2918c431c46 0x32d430d802f01d2)) (q (w 0x61c0164035893e 0xbc00f8035000e 0xd60818bec805f 0xd4020c2fd04f9) (w 0x2ee16b8508806b 0x107c20c8c73165d 0x17142bb81c8819b 0xe7a06ac015086a))))) (q (q (q (q (w 0x2772077c3691556 0x3bc06a411f8012 0x3562bb85c5088a 0x2532077c015064d) (w 0x35600f802f01aa 0x171421983c70aa5 0x2f542bb8449089e 0x61c195843c830f)) (q (w 0xb413c8c7d08fa 0x61c1b480ee830f 0xbc06a847d18fa 0x35623e83ca805f) (w 0xaba077c4d50f9d 0xb7c30581878b92 0x113c161821f0c3e 0x7d422485c10b92))) (q (q (w 0x15cc2ef8523149a 0x22da006c0d5001a 0x354006836f0866 0x262452f400d8892) (w 0x11f429181c906de 0x3562b9844f002a 0x10205dc0bb0f19 0xd205dc0bb0206)) (q (w 0x77c28c80bb0356 0x293466a83ef0b3a 0x26c06a83b9124e 0x15cc0e48cdb19f6) (w 0x11f4003802d0a46 0x3600680150a02 0xd622489a91995 0x7a06ac2d70f19)))) (q (q (q (w 0x85c5ee400d801a 0x327c12d81f918ae 0x148c01682790756 0x2ec016418b8ae6) (w 0x148c698859d000e 0x258c17781df0ae6 0x111452f8a570316 0x148c2b983751366)) (q (w 0x26c25a84b1094a 0x117205dc5010966 0x9a462b418b801e 0x17f461b8531088a) (w 0x187c2b985230bee 0x3454880bb1972 0x62a006c01f005e 0x2dfc67240138026))) (q (q (w 0xaca05dc523067a 0x676006818b8ba6 0x1c0ce804d1091 0x3415984a3001a) (w 0x33cc41c419d805e 0x6dc0268006836f 0xb4003819d01d2 0x1e2a026c02f001a)) (q (w 0x132c3d4874b16ba 0x189458181710176 0x211c17e810311e6 0xbc0168279000e) (w 0x1340068cfb0566 0x33ec0c540bb8ae6 0x15cc02680bb001a 0x13467d82b30946))))))) (q (q (q (q (q (q (w 0x1362b9800d005e 0x2ee0ed82450775 0x315c4aa818503f1 0xeac68f825b0872) (w 0x8a400a83350176 0x148c66d802d04f2 0x17b410b81f881d3 0x96c1d68c57030a)) (q (w 0xa1c29183ab19ca 0x166a0c2c02d04f2 0x2ec29883ad07ea 0x3a4230818503b6) (w 0x187c143822919b6 0x177c01682790a46 0xbc0068573009a 0x2d0c687404d803e))) (q (q (w 0x3a60798a5d0177 0x195c46f84d91642 0x1a843528b9b1136 0x2c7c18d859d0d3a) (w 0x20dc41d82fd1886 0x9e400380d1107e 0xbd45184185805a 0x186c0c280070ade)) (q (w 0xbf4017800d0bbe 0x362b9804d005a 0x4a007c00f023d 0x4a017c4af0986) (w 0xa12026c4ab097a 0x1c09c802d04f2 0x4a003c00d04c6 0x22146fb400d883e)))) (q (q (q (w 0x49c232402d9106 0x186c671411f8872 0x2e0c27a84a8824f 0x62e0f38384830b) (w 0x23346f680031421 0x15e4003844b08e2 0x31f20cecbd10676 0x297c22341b78982)) (q (w 0x7de664801e83eb 0x1340fcca5f16d1 0x17c07281408413 0x85e1af83148283) (w 0x7a10dc48900fd 0x96c00f42259472 0x9161528c0c8453 0xc6a125cc1712cd))) (q (q (w 0x1c3c39186a71c8e 0xdc426424f8e3e 0xb8c00f425190ee 0x986153801e84b7) (w 0x7a139c273003d 0x9c400f427d910e 0xa16151801e84e3 0x7a13ac275003d)) (q (w 0xa8400f427784ee 0x95e12b801e850f 0x7a134c269003d 0x96400f426b84d6) (w 0x75e0eb801e84b3 0xaaa0edc1db003d 0x9b400f42a184c6 0xa8e173801e84db))))) (q (q (q (q (w 0x7a137c26f003d 0x223400f42a7945e 0xabe507801e8557 0x7a159ca07003d) (w 0x287400f42c3919a 0xb6e4da801e85ab 0x7a16fcde5003d 0x2af400f42e39582)) (q (w 0xbbe558801e85cf 0x7a17acb1b003d 0x1a6c00f4137826e 0xcae1318c788653) (w 0x7a19ec9c1003d 0x346c00f434389fa 0xd46584801e8693 0x7a1afc811003d))) (q (q (w 0x372c00f436f9b1a 0xdf6727801e86eb 0xbaa043c263010d 0x98c08542eb84c6) (w 0xe0e1318b128217 0x7a048c091003d 0x29dc00f4385870e 0xe261ef801e870f)) (q (w 0x8e21dccb1d003d 0x242400f423984c6 0xae131802a8777 0x7a1e3c5b3003d) (w 0x72400f406580ca 0x33e067801e8393 0x7a01fc263007d 0x58400f405b80b6)))) (q (q (q (w 0x72e0e5801e82c3 0x7a002c005003d 0x2ac00f418d831a 0x26604c801e8157) (w 0x7a1e5cccb003d 0xa4c00f40898112 0xf7e527801e8527 0x7a182c305003d)) (q (w 0xed400f416d82da 0x51e0a3801e876b 0x7a131c2631421 0xd400f4187830e) (w 0x2144003884a803f 0x814546838a806b 0x4ac09286d08717 0x12b425f801287cf))) (q (q (w 0x846353821087e7 0x215a1faca850da1 0x20c21fbc0350032 0x320cbc06d032e) (w 0x7540fc400d8832 0xeb41d485d310a2 0xe641b481c8875b 0xda60ca85230aea)) (q (w 0xe8c02383590391 0xa7a1ccc1950732 0xa0a202c5d504ae 0xa0e08181e71a6a) (w 0x1014206c2f117b1 0x21bc42e82831026 0xe643bb855d06d2 0x214419d813d001a)))))) (q (q (q (q (q (w 0xa0e3f185d50ba6 0xa0c1d688c50ecd 0xe6c02a806f0086 0x4f4006833b00a2) (w 0x2862037c5d310a2 0x76c018844b0386 0x35d20e1c1951062 0x2dc4421428389aa)) (q (w 0xa261658288875b 0x3aa13ec28704f9 0x3ec3cb42cb81ae 0x174446340fb9062) (w 0x10c42da8012880b 0x106656584b1094a 0x205220fc5650bb5 0x21a43db885f049a))) (q (q (w 0x6404e442590a6 0x2762738ba88033 0x37b2215c2cf079d 0x98c5d98003004e) (w 0x211c19d8579000e 0x1ada217c83904c7 0x1434283840709a2 0x211c2eb81f6886f)) (q (w 0x1eaa21dc1cd0c36 0x215c1528d3f0a8e 0xecc404443d800e 0x1540038857087a) (w 0x215403a88390ad2 0x4da03ac00710ae 0xb9c0ab8153035e 0x217c2ea800304c2)))) (q (q (q (w 0xe28080750876 0x1d6003882b10ad 0x10ee6b381379012 0xfd221ec2d105bd) (w 0xa743d5825f035e 0x2a0417883030532 0x202411882a5087a 0x217c2b1859f01a6)) (q (w 0x1c42b843b0c36 0x2172001c85d0006 0x2eac42b407580ea 0xc42a885d000e) (w 0x215c0f3896e8463 0x98440483f5800e 0x69c3c6885d054a 0x23fa21dc2310f56))) (q (q (w 0xa6c2ae84150b3e 0x4e408d8257068a 0x6b43a6800310aa 0x215c21d82310f56) (w 0x202214dc85d000e 0x364203ac29b00ea 0xd14387855d082a 0xfd418e88090d46)) (q (w 0x1e343a68075059e 0x8c43d581a7035a 0x217400388570272 0x20e203ac00310aa) (w 0xa7214dc85d063e 0x1c54178867918be 0x1eac2dd8b890236 0x1c42b82310b3e))))) (q (q (q (q (w 0x1044033885d054a 0xa7614d800310aa 0xbc411587b30299 0x167c3d58b890236) (w 0xa6c14e874d0462 0xc42a800710ae 0xe42e82a500ea 0xc03acbd71011)) (q (w 0x158c42e800710ae 0xe42e800710ae 0xc5c524858904c9 0x8c61a3844c8457) (w 0x253417d819b1071 0xc14983cb1012 0xc1be85408337 0x2024178808884cb))) (q (q (w 0x15c400184c51252 0x15c40338b728113 0x253461188390e9a 0x73c0ed85c90da2) (w 0xc13b82710776 0x26dc2b682068537 0x54c02a831d0d42 0x22f414d82c50006)) (q (w 0xa763d581cf03b6 0x6bc242835b10a9 0x308c3a681510892 0x15c43d588bd0da2) (w 0x150217dc0031072 0xd1c1c2844d0c06 0x9cc4a6822905f6 0xa6c14e82ef0796)))) (q (q (q (w 0x166a114c7ab0006 0x66c11442738c06 0x8a404480028337 0x303447a88088113) (w 0x1b4214dc15301ea 0x2534238829b03b6 0x9ac044883917a2 0x8a43e882c50336)) (q (w 0x2e745fd84368337 0x12ac42a8a5f07b6 0x3544b5885f0e3a 0x121440f88590f1a) (w 0x20e4001844b0892 0x8d40448265129a 0x9644a6821f1072 0x9dc13881d70b92))) (q (q (w 0x2263e882290336 0x22406ac5cf108d 0x8cc018419b8006 0x1a72018c1d90a6a) (w 0x1e5c167831d0506 0x231c39f84c110ce 0x30ec2e8885d10de 0xe8c2bc857506c6)) (q (w 0x2f44238833b0736 0x9d20ecc0150862 0x7640ed838504e6 0xd8c1938c3b0062) (w 0xe6c2e285c90752 0xcec5e8801508e2 0x1e5c4b4818a8063 0x73c2e6886f1026)))))))) (q (q (q (q (q (q (q (w 0x12f41ea80990a6a 0x17140b08c3b097e 0x144219800f0af2 0x15d4218803106f2) (w 0x11c419d839b0746 0x21a20b0cbd1002a 0x22542ea885f1386 0xa7c17883170d3a)) (q (w 0x12c40a987470542 0x15e42e484bf097a 0xde402780510696 0xe6c1d185750862) (w 0x58400a84710676 0x2f442198031001e 0xfc2ca840480a3 0xc4007816100a2))) (q (q (w 0x171419d83a30af2 0x2f4400a84710866 0x540ce88c68063 0xfac00440518862) (w 0x586245838e8013 0x22028c5d100a1 0x17141cf832b133e 0x13545e085ba8013)) (q (w 0x219c43781d98b3e 0x113c24285d10006 0x15742bc85750862 0x11c419d80510012) (w 0x5401880cd07fa 0x762004cbd10866 0x219c001848507fa 0x173404c405190de)))) (q (q (q (w 0xa1c03a4099806e 0x14404c808910ae 0xfac1cf855d0aea 0x30ec1e4819d001e) (w 0x11c401880cd0012 0xcec00a84330862 0x2619d844b17a2 0x21a2018c4b30671)) (q (w 0x10cc00740518b9a 0xce4028400f886a 0x114021829e80a3 0x13c0dd4043873a) (w 0x762021c043008b 0x21bc0cb8755082a 0x15742ba8397072a 0x13042e288671366))) (q (q (w 0x253447c8485096a 0x33b442e8bd1089e 0x1c142de404f8676 0x196c352899080eb) (w 0x1e5c02a80e1028a 0x2260048777009e 0x220c05881771bed 0x1a9432b864711be)) (q (w 0x26620a86a10d46 0x5e40ba82e11bed 0x191c05840cd882a 0x514016865902f6) (w 0x105404c831d019a 0x60f680008133 0x37c33b810111be 0x158c5bb8207125a))))) (q (q (q (q (w 0xab40e7800510de 0x20bc21f83bb076a 0x336063877710e6 0x160c0a288a70001) (w 0x1a84352865711be 0x31c06682c5063a 0x1d54039806d1062 0x21cc417843f0132)) (q (w 0x1ddc027879700aa 0x2172000c0890012 0x6000804f99da 0x1b6351870f0165) (w 0x14d463185d504e9 0x9c03783aa8113 0x17144d983950112 0x30144a6887b0b92))) (q (q (w 0x4433833b17b6 0x70a000c33b032a 0xe6c25981d506c6 0x419d813d001a) (w 0x1060f3804080df 0x17246f988130206 0xda41f4801f10de 0x1bc0ca885d0736)) (q (w 0x5409e8419001a 0x400487770676 0x9c4162863c803f 0x354c409408984ae) (w 0x219c61d84850112 0x9d200fc04f003e 0x318c13a40898c06 0x7ba044c3d50112)))) (q (q (q (w 0x7fc2dc823d0cd6 0x2bc2b184f90c6e 0x197433c86490e1e 0x1bcc0318219005a) (w 0x106c28687550df2 0xcc1b1839d07fa 0x18c0664099905e 0x243bb841b0eaa)) (q (w 0x1ad2057c06f10ce 0x334509805700ba 0xd8403f886f0ac6 0x31c057839d0696) (w 0x21743cb80990392 0x166c676866d0982 0x73c0eb826d0a4a 0x20bc19d80150112))) (q (q (w 0x443980090eee 0x1bc4338485003e 0x25da02bc3d50b16 0x181a03fc5c704d2) (w 0xa0c37640898c42 0x21bc24283fd0a1a 0xbc449e409990ce 0xde43cb80431306)) (q (w 0x1ed2021c86f07e6 0xeac2c280af9756 0x204c0218bd306c6 0x2641ce834b11fa) (w 0x158c42e808910f6 0x76c136886f19da 0x14bc29b85bf0a46 0x1ddc19d807f00ae)))))) (q (q (q (q (q (w 0x219c00f80010012 0xc3c433401f80de 0x7c2ba886f090a 0x7e61d804f00de) (w 0xfe01f8595118d 0x162c167806d0639 0xeac07d89a90a6a 0x10d401f800f06c6)) (q (w 0xe6c00f83e90b8a 0x341d1857510de 0xcec0008867027a 0x10e25988c6807f) (w 0xfe00f8867007e 0x2bb202bc8c7003d 0x63c036c183114e 0x1740e98b7680df))) (q (q (w 0x21bc072856300ff 0x1ddc02b801f010e 0xfa027c04f0012 0x1ddc676885d01de) (w 0xc82044c0f50012 0x1b641de8737164a 0x30d422b8c0f0dda 0x3841aa84d50b3e)) (q (w 0x20bc21f80f50112 0x21bc01f85ef10e6 0x1ddc02b801f010e 0x226676885d0012) (w 0x1d5204cc41b0025 0x27e4409820d05ba 0x188426a8639193a 0x21bc01f8501002a)))) (q (q (q (w 0x7c676885d010e 0x1bb404480090eee 0xfc05780570982 0x217402b808710de) (w 0x243bb801f19da 0x2244c887968113 0xfa044c69d003e 0x224676885d12e2)) (q (w 0x2c9405b86a4815f 0x135405bc59f111e 0x40407c886d0c5e 0x20bc04488bb015e) (w 0x21bc01f804f10e6 0x7c676885d010e 0x226004877700ae 0x18cc45d8873016d))) (q (q (w 0x20bc02787e10c5e 0x21c4378895012a 0x2242658057003e 0x1ddc01f8ced10ba) (w 0x11b4009404f8012 0x10fc0b982ff0642 0x188431f40958bde 0x28405e802b0166)) (q (w 0x2a7c3cb80950352 0xff4201842d00da 0x27e428584850eaa 0x1bb43858507077a) (w 0x224265804f0ca6 0x33b442e808710de 0x7c01f850100ae 0x20bc3bb88730002))))) (q (q (q (q (w 0x9d2000c0090676 0x12fc5f0402b83ae 0x13e4738e04807f 0xb6c10f81d7054d) (w 0x2e0202bc28505c6 0x71c1bb406d8602 0x15343e3408794c6 0x2262e084630a2e)) (q (w 0x6204ac40b1759 0xec404340a18baa 0x22ec1094087800e 0x2de2bc82c2815f) (w 0x11fa05ec4a70185 0x21e45ce40c38ae2 0x113c3c3816c818f 0x210a066c2931352))) (q (q (w 0x263a07dc12111de 0x7c46fc417588f2 0x224c40341318262 0x1c710803482ef) (w 0x173c403417b8a72 0xd20c7c8130307 0x174c01a41958bae 0x6761b38850832f)) (q (w 0x6a642e899710dd 0x396072805d0dc5 0x28ec02f8b05014d 0x196c46f8145027e) (w 0xea41d884c680bf 0x5140e08386814f 0x1a9c32e8679063a 0x103c0348a53162a)))) (q (q (q (w 0xfec1088714827f 0x29bc41c41bb8b76 0x167c5f487ab027e 0x1db400388570ac6) (w 0x98a09fc5d90006 0x30a420788390bae 0x1c42b859f0ac6 0xfec207842e8383)) (q (w 0x215c2eb859f0ac6 0xa0421741c3800e 0x6ec38683c11342 0x175c0e185030b76) (w 0x158c40f88590382 0x167c2ec80030eda 0x4fc142800710ae 0x14f470c8658827f))) (q (q (w 0x1a45128a17028a 0x73442341bb8ac6 0x70609f88550bae 0x4fc42a861b0771) (w 0x217209fc1370382 0xa1c40440d581aa 0x172413841c18336 0x71e09183488387)) (q (w 0x72608b81211061 0x54c02381c308cd 0x9c1d540478242 0x1d3a090cc2d02ae) (w 0x54e430883b180e 0x27aa0e1c35d10a1 0x45c3b241d983ce 0x35dc4064117800e))))))) (q (q (q (q (q (q (w 0x7fe004880483df 0x81e5248d5f0639 0x215a108c3bf0569 0x15ac4374213800e) (w 0x17343bb42198ac2 0x73c6d282028453 0x80e12b833d05aa 0x205a119c5cf10cd)) (q (w 0x173c41b417f82fe 0x202401b8a50846b 0x9662e78812847b 0x3312128c01904a1) (w 0x4bc1f3426389ea 0x9a618983f684cb 0xae20a3c14b028d 0x54163414b854a))) (q (q (w 0x9b62b185a284d7 0x11ca139c0070711 0x134c03b4281802a 0xa0e2b380d280ef) (w 0x1b0a035c1b300d5 0x74c06e429b882a 0x95c143827081bb 0x21cc003886a84e3)) (q (w 0xae62eb8850853b 0x219c475840f1b99 0x211c27787a88587 0x26dc3e5821c858f) (w 0xaf4034834f1326 0xdc41b421d9342 0x30e4456866685ab 0x48c0a842e18862)))) (q (q (q (w 0xf4c5e783aa85c7 0x15d429184e707de 0x44a177c3651752 0xbcc06e41138232) (w 0x46609182e081bb 0x172421a82450755 0x7ac06e818a848b 0x226c33a827f117e)) (q (w 0x3760f386830d0e 0x2e8a0c5cc1f1871 0x28cc47b84cb03be 0x7ae2cf892f1176) (w 0x9fe234804b0345 0x1ca20e2c1c505dd 0xa4e1ef8293048a 0xb866f98c510755))) (q (q (w 0xa52179cb530565 0x4bc11281eb05e2 0xa561ef855d050a 0x7ea0c5c4310315) (w 0x4a427f8299048e 0xd44149412984be 0x97e09a8848848f 0x56c0ae8b270755)) (q (w 0x97a0adc19f0346 0x2b6c3d6419f8012 0x97e3ea83c702da 0x97c40581550fbd) (w 0x67c41d856904c2 0x6620aac00710c2 0x1c430834f0ad2 0x8840e88c408333))))) (q (q (q (q (w 0x97e2ea815483a3 0x2cc2dd84090e09 0x35aa149c59f0ad2 0xbee2cf892f1aa2) (w 0x19bc38581d10525 0x137c3d6811b05f6 0x97c4cb83e509ca 0x5540cc880b054a)) (q (w 0x67c41d8569069e 0x1f54411800710c2 0x219c228805082ab 0x16ac309405182aa) (w 0x74c1c641998602 0x34ec540405d80ba 0x196c34f8174833f 0x67c5778689123a))) (q (q (w 0x1762b1805d0c5e 0x15e419d832b088d 0x45608a82de833f 0x4a0e8c05110a9) (w 0x368212fc423083a 0x7443b742fb867e 0x30e0f480c2861f 0x2f820f4c24903f5)) (q (w 0x2b6413a41b38366 0xae12d802a8493 0x1ce0ed807305f5 0x81212dc40b0569) (w 0x1240f442fb8276 0x7a6091827c8093 0x24343008047056d 0x4b60968cf6808f)))) (q (q (q (w 0x213a099c4310265 0xac411182370d16 0x28845d0831b10ea 0x8de32a8571063a) (w 0x9f62c08c710039 0x3642158c12f0eb5 0x48c15842b7881e 0xc8635389b08563)) (q (w 0xf82193c5ab1735 0x267a19cc6f90e06 0x1bb219ec595112e 0xffc26c850b015e) (w 0xd16353888e815f 0x17e634805f0d49 0x8641a4c0011085 0xb3c1c98c6886ab))) (q (q (w 0x87c12e829886b7 0x2aba12ec0151b4a 0x90437c429989ea 0xd8e207863a86c3) (w 0xae41b2c4851219 0x1bcc38782c286cf 0x140424d850b058a 0x1d2161c40f0ade)) (q (w 0x1a8c48e870f15de 0x16842dd40758d3e 0x158c35180750e1e 0xb8e15282e280eb) (w 0x656242890d0329 0x289c06c8b6502e9 0xd74353865d0cf2 0x20ac15b88070e2a)))))) (q (q (q (q (q (w 0x158c40d884d106e 0x61400940d9921a 0x5d600a899905fe 0x18c6ff82410e29) (w 0xd7409781750e96 0x167c5d588070f52 0x24342b180d91056 0x20ac0e1880681b3)) (q (w 0x243442980d91a2e 0x6541b385d5090a 0x616486885281b3 0x190c0e983c50105) (w 0xc8444787950162 0x1c5435386790c92 0x1d2c03184151bfe 0x4bc0dd883702ea))) (q (q (w 0x2fa440387a906ba 0x213455485631056 0x12140b9818506ca 0xb644834063800e) (w 0x100c281806d132a 0x1a7c03a88bb123a 0x122c167831d0d3a 0x206c554878b092e)) (q (w 0x3640318365109a 0x6541b380070baa 0x123443040638bae 0x8241f88c5080db) (w 0x177c2f18297045e 0xa642cf80c480eb 0x81a041c4cb0c36 0x104c55485bb1baa)))) (q (q (q (w 0x5bc6cd874b106e 0x213442485630c36 0x2c6003806d121a 0x3161fc882b100d) (w 0x17bc1d280b10dcd 0x2140b98063090a 0x1cc451940b180c6 0x7ac5358c8281b3)) (q (w 0x202c09182a505c6 0x5be2b181731056 0x1822058c5d70161 0x16ec0448715082e) (w 0x22628b83fd001a 0x2e003800b0251 0x2a0443f83030f41 0xb1c45d8e048253))) (q (q (w 0xc74044869d0996 0x186c00384511552 0x24343c582cf06e2 0xd44248cfb0aba) (w 0x1ea20bac09b121a 0x17540ba418587b2 0x18c24285d702eb 0x20ac3c140b18162)) (q (w 0x304c1b881f8832b 0xd20e1cc010c36 0x13b41e641f99056 0x32dc428420796d2) (w 0x231c03180b110ce 0x29841d640638162 0x175c03140b18636 0xb6652582ea80c7))))) (q (q (q (q (w 0xe2a171ccb70571 0x29d2175c6750d82 0xd2c01385370b16 0x9e19f8bcf0746) (w 0x298c385834b1275 0x9c1fe800d0b76 0x415c42ff8af2 0x237c203850c8643)) (q (w 0x276c58286a5175e 0xcfe17e83cf062e 0xd9642180690af9 0x1a44ef856f06c1) (w 0x219c000884306ca 0xae615c80630eee 0x12742e48049053d 0xcd400940498096))) (q (q (w 0x5410f429f918a 0xabe00a82ae843f 0xeba16dc01505b5 0x545c14365802a) (w 0xda600a8da486cf 0xb721b8c0151c2d 0x5436342dd802a 0xde600a839086ef)) (q (w 0x2092035c01500d5 0x541cc4389802a 0xa600a80288717 0x242a02bc01500ad) (w 0x54066438d802a 0x80e00a8202819b 0xb820adc01502b5 0xb8c15c4015802a)))) (q (q (q (w 0x1340fa42b9918e 0x7d621888ad143e 0x1c2a0d1c0490345 0x4740fa42e183d6) (w 0x175c3da887b10a2 0x1e5c15c8aad0baa 0xb8c43d42b990ce 0x16ea15cc2b90baa)) (q (w 0x13a170c59f05c2 0x33f4463404f89ba 0xae62eb82b910a2 0x41608481050c51) (w 0x161a084c59d05d5 0x20dc0038aa913e6 0x9b40f189d885c7 0xb8e2eb82e284db))) (q (q (w 0x8120d1c12f0345 0xd840dd42eb83c6 0x175c034884b13be 0x21c21b0c00713e6) (w 0x98c1b2438f8baa 0xd9621882a884c7 0x27cc207829106c1 0xac40fa4291800e)) (q (w 0x20ac02787630eb6 0xa4420780070ee2 0x18c171829112be 0xcc43be42918572) (w 0x13434884f50dfe 0x7d407a890d0f72 0x1da44f983090f4e 0xae4003883d0b3e))))))))) (q (q (q (q (q (q (q (q (w 0x4bc0fa42b18522 0xac44028bab0f4e 0xae41488007107a 0xa4401182910622) (w 0x4bc06087ac8047 0x20c22540c181ea 0x3044a3818b00ea 0x1c430882b1016)) (q (w 0x1d6218871d0862 0x13b410384b10025 0x8c03a80848107 0x21203ac0690572) (w 0x1d43b7890d0966 0x212a03ac2b90046 0x62e00380c18bae 0x2242658be7058d))) (q (q (w 0x186c0038451129e 0x13b449781848113 0x2f434e82f10606 0xb3c0ba831d0702) (w 0xae42eb808902e6 0x30040c5822f0b3e 0x21c00389f30572 0xae40118075130e)) (q (w 0x1d615c8023010a 0x201412685470f4d 0x1c41e883b1056 0xae401180750622) (w 0x1d61fc88068047 0x1e4402683410855 0x10c40038913121a 0x20ac00382fd071e)))) (q (q (q (w 0x22ec3ed89468113 0xadc3d0870b023a 0x103c003880d009e 0xcdc293860a809f) (w 0x82402685c305b2 0x187c536891303ea 0x359c08c8c39115a 0x48c1528b390d0a)) (q (w 0x27cc2188089009e 0x20ac0c5404f800e 0x175c03a4089809e 0x13e027808900eb) (w 0x48c15281eb12fd 0x20ac3c7880b059e 0x27cc027886102de 0x12cc0e1404f800e))) (q (q (w 0x1c0608089814a 0x29615c80231056 0x13c052808900e9 0x13e03182b90046) (w 0x542031c2cf18d1 0x2eac51587a7035a 0x20ec044831080eb 0x48c15282e100ea)) (q (w 0x20f44f9882b100a 0xae4011804f000e 0xd9c1f6877c8047 0x2b2c28e804d0502) (w 0x13e2188b310676 0x8bc5374075930e 0x2962cf81688113 0x26c42dd825b0b6d))))) (q (q (q (q (w 0xc04052869d0e16 0x158c1c082f105ee 0x175c5d587a90b3e 0x187c027818b0bde) (w 0x2242808c6d0af2 0x1d2027c2b90046 0x2142bc8c6d0c36 0x13e15c8023009e)) (q (w 0x1c0a03ac0090315 0x119c1a5853f1676 0x94c009899f0b8a 0x2eac3d0811d042e) (w 0x15e418f882b1c7e 0xbc19e40898ac6 0x1e8410b82530026 0xb1441586711756))) (q (q (w 0xc7c280861f0112 0x202a044c57918da 0x22404d8d9b1056 0x13c03a85d5063e) (w 0x1e82011c2b90046 0x2ab43c8404f9756 0xd1438140758f5e 0x8c42e88730582)) (q (w 0x210c4cb84e30d6e 0x217443d823910de 0x22641788730046 0x27c43858d9d1145) (w 0x2f62048701125e 0x3062dd821d0e19 0x167c04480bd0a7d 0x210c05c8355069e)))) (q (q (q (w 0x217443d823910de 0x405c40898046 0x643d80890046 0x426f89970691) (w 0x21ec11c80b910de 0x7ca000c02310ba 0x226081830703c2 0x6f2000c5d50001)) (q (w 0x3d449640bd80d2 0x5a61868c868233 0x5be1a78569134d 0xd6a031c8e300c5) (w 0xb3c24d417589aa 0x1304161418589aa 0x2e4421885d09aa 0x6143cb85d510f6))) (q (q (w 0x2e6011885d1086 0x5ba0c5c4d50495 0x2a720b7c0670822 0xc8405c407180e2) (w 0x1cf46e384288173 0x231c2598521135e 0x1cbc3da81af0322 0x219c011885d0f2e)) (q (w 0x6c20dec0010172 0x6a410c81b18b3e 0x1874259810b10de 0x210c0508851037a) (w 0x1e5c39787b5035e 0x219c000802310ba 0x26bc5fa41bd8172 0x7620c8c1910a42)))))) (q (q (q (q (q (w 0xa442841c3869e 0x442e81bd0142 0x8c40980b910ce 0x15a40e140a18542) (w 0x6bc3bd87b4837b 0x219c000802310ba 0x6c40d441c38172 0x15bc42e810b10de)) (q (w 0xb3c0e180b910ce 0x113a0d4c8430046 0x219c0d4861d0322 0x214416781c30172) (w 0x214405c88670086 0x8c57c885c8087 0x6a402187b48353 0x301c085886e8087))) (q (q (w 0x644038861d0eaa 0x6d4421885d0b0a 0x219c05080f7096a 0x15401180010172) (w 0x6a43da811b1256 0x219c00080430f2e 0x175c42880a10172 0x35dc3c440018642)) (q (w 0x35dc3a440438f22 0x1c63a687510e9e 0x2863b88d770ed1 0x51454f801b0b51) (w 0x247432986ed04ce 0xb3c06c8dc11aea 0x13542ac80f901c2 0x61440b883f107a)))) (q (q (q (w 0x10c00380a1000e 0x4011813f000e 0x1e3c0708e3a8037 0x8c00d830f1076) (w 0x1c2ea823a8037 0x21401180110002 0x1c200dc0010036 0x35dc03a81ad0536)) (q (w 0x1c02182cf09aa 0x6c011800300a2 0x1a1440240758002 0x28ac70480630aba) (w 0x1e9c2cf81ad00e2 0x13545568075107a 0x400380510086 0x18e011801b0006))) (q (q (w 0x8c00184d50935 0x40038043059e 0xa03ac0230006 0x2012050c02302ea) (w 0x2ab43d380a115d6 0x8c001804300ea 0xc0288001000e 0x6e01180630036)) (q (w 0x4011813f0021 0x18e0e980e48023 0x121400c8c3b100d 0x1644406859f11a2) (w 0xe0a03ac001000e 0x1c01182690012 0x400388710002 0xbf45618c688143))))) (q (q (q (q (w 0x1d405082cf0b3e 0x28600d801109aa 0x201c05cc1ff0ec5 0x641bd80750142) (w 0x1d600d801109aa 0xf72050c0090ef1 0x40407c886d0c52 0x7f458b832303da)) (q (w 0x1c3c46f8267028a 0x1a9444a891d0cae 0x1a7434f86a10d46 0x18c070831d13de) (w 0x243b84063859e 0x1a7445d84d51466 0xd741678007063a 0x1d4000801900c6))) (q (q (w 0x462ea80110036 0x1740af807f0c5d 0x158c07780eb0202 0x9c195406389aa) (w 0xff42bc833b129a 0x158c26a859f07f6 0x1c3c880190f16 0x195c46f806e80eb)) (q (w 0xb4418e86a10d4a 0x1be3c9878500ea 0x1e3400c80090f15 0x1bc2ea87590046) (w 0x8c3c6801b0002 0x40402e40118022 0x218c41189ef01f2 0x384167800710c2)))) (q (q (q (w 0x4011830f10aa 0x1db2008c0110f1e 0x4fc042401b8006 0x17628080010046) (w 0x167c5538e2d0165 0x20dc14b869307b6 0x1bec40b883d0152 0x22ec48e870f15de)) (q (w 0xc7434e869f0d46 0x26c00c861b13e6 0x3841678501000e 0x442ea805d0002) (w 0x1c0e6826880bb 0x2942037c0010046 0x26c03781cd1056 0x175401185010002))) (q (q (w 0x7341ae406f8022 0x6c280809b0032 0x1bc2ea80010046 0x26a02ec05d0022) (w 0x400885011b36 0xc7202ec5d500ba 0x2634162821d0d42 0x158c30d878519f6)) (q (w 0x1be00387910f12 0x1c3c88cf50329 0x1d64636806e80eb 0x64145861b00ea) (w 0x8c3c685010136 0x175402e80110002 0x17609f885e8023 0x223c3f0896d0c5d))))))) (q (q (q (q (q (q (w 0x1bb4353865d112a 0x1354045850b0df2 0x1c4358827081e 0x20f40db819e80df) (w 0x1be260800700de 0xc7405982cd0569 0x1c2c205830105ee 0x25c41fd8b9b0d3a)) (q (w 0x1d62b1859f09aa 0x1ce4553407f80de 0x4ec5768241161a 0x167c1fd810100c6) (w 0xc8a031c56309aa 0x135439680631b82 0x1bc03f80638ac6 0x4011805d0022))) (q (q (w 0x1fe63e819e80df 0x1c4388093108a 0x21425f81a4810b 0x21c404988450022) (w 0x4011805d000e 0x1aa4176406f80de 0x194c35d86cb0282 0xc9462484df0812)) (q (w 0xd3c2b1899707ca 0x218c411808580d2 0x20ea045c00710c2 0x64045809380fe) (w 0x26c260802300ba 0x1c2c149408b8002 0x137c16e822105ca 0x265c1f281530996)))) (q (q (q (w 0xdec43085631046 0x1eb4049800700d2 0x3d408180fd1016 0x1bc04d84c10116) (w 0x4011805d0022 0x22e0d38aea80df 0xd8c22f87af101a 0x354c4064093800e)) (q (w 0x244c00381b7048a 0x203417e8caa8153 0x69c0358bb700e2 0xd8c04987af01ea) (w 0x109c26a80a9107a 0x400387711226 0x1ae0088023061e 0x1da4402808b0f4d))) (q (q (w 0x8c1878bab00fe 0x400884c11056 0x8c000805d00d6 0x362c22a407180de) (w 0x184078862f15de 0x4340de810701ba 0x103c1a7856302ce 0x1ac6bb807080c3)) (q (w 0x1bc187800100ba 0x22c3db406b8046 0xd3c37088150302 0x5ba038c00710e2) (w 0x2edc3ab81a70072 0x3d403088150296 0x21c400c817300e2 0xe63bc8877000e))))) (q (q (q (q (w 0x1ac01c80a11089 0x174008806f061e 0x212201cc0230002 0x214c003826900ea) (w 0x402e80190072 0x1c13480630046 0x6401c884910a6 0x186011800100ba)) (q (w 0x184031c0c501d9 0x1c01c885304d2 0x8c000805d0032 0x1860e6809e8073) (w 0x1ea2035c0010072 0x3d4265874b05ba 0x2144cb8c4713f6 0x1a41a7881b109a))) (q (q (w 0x235c5288371041a 0x1c280806d106e 0xe404f861b0022 0x402e801900d6) (w 0x27c30d8c6d0046 0x18a035c0390002 0x27c036806b00c2 0x17400c80390a02)) (q (w 0x4400080070046 0x125420389a48003 0xff415f80c08023 0x167c4cb84cb0a32) (w 0xe609283aa8047 0x772000c5d50001 0xd32030c05d087e 0x4d400d406394a2)))) (q (q (q (w 0x62e8800080d7 0x1be2d284d90c21 0x2e742b8817d0e4d 0xc4c4384071881e) (w 0x1fe274801280eb 0x18bc02c835305d9 0x159449b867b0d5e 0x16620f872113e2)) (q (w 0x68a042c23d1029 0x23435b408b89de 0x23651d864d175a 0x1e42049c10f0755) (w 0x212a036c87100da 0x28641e807519da 0x262054c36916f5 0x4b41d540998842))) (q (q (w 0x31612888588183 0x20e206cccb7106d 0x12544f440dd85aa 0x396097829e81c3) (w 0x27417784390b69 0x3ae08e8150813b 0x1e9a076c36b0629 0x23c38e40ef8012)) (q (w 0xfc009408f980a 0x35843c8403f842a 0x26aa078caa10f06 0xd2c18a80ef09ba) (w 0x28417e81e708aa 0x2434026843f03fe 0x8aa050c0010156 0x1934046c08d12d6)))))) (q (q (q (q (q (w 0x22ec46f8a4904fa 0x1c6439084070d4e 0x2842ed84b90e46 0x114409c816701e2) (w 0x1341ed848519fa 0x455080ab121a 0xdac14783aa8143 0x167c14140ef845a)) (q (w 0x24050880b10c2 0x243402680ef196e 0x42188caf0156 0x3c6091816c8143) (w 0x1e42050c0010142 0x27cc3c487831716 0x7dc130804681ef 0x72445640478002))) (q (q (w 0x32bc02680a1008e 0x40558431121a 0x41518ca8808f 0x10fc06380dc8143) (w 0x284151818681f3 0x3e404240a18002 0x2ac01b819b050e 0x3e600080470012)) (q (w 0x53433780550405 0xc0c3da81ad182e 0xd443e082870316 0x21bc0b787550ad2) (w 0x15600084d5000a 0x35dc43782731231 0x13540048843081e 0x58c41e41018002)))) (q (q (q (w 0x32ac1eb8750820f 0x41c71486250f5e 0x91a083c4d505fa 0x7bc0ff410b8002) (w 0x1c13081070216 0xc00080090202 0x204c3078dce8203 0x25cc1c480cd0142)) (q (w 0x23c602871d116a 0x4040e884b3039a 0x11c07c80010006 0x217a023c0010156) (w 0x93c393408f99da 0x211422c85db081e 0xe846bc408f811e 0x33cc042800500ea))) (q (q (w 0x1144023877909aa 0x1092047c001011e 0x176c52d8723166a 0x10fc42f841908b2) (w 0xf2047c08f10d2 0x11c3bc808f0ada 0x1d41d08b58807b 0x114401e8085000a)) (q (w 0xf60008833011e 0x2ada047c4090b25 0x2c2c1a187591476 0x17643b7862116fa) (w 0x417e877302ce 0x1a9c01b876d196e 0x237c38c88bb0e46 0x1e3a050cb9d0e42))))) (q (q (q (q (w 0x2ae00086210686 0x237c207824f0a15 0x32dc40540cd8e42 0x1e22066cb9d019a) (w 0x176407382ad06fa 0x33b4000883f04f2 0x32dc41d40e78ada 0xf402380e719da)) (q (w 0x1a6405f81be81cf 0x1ec0fd82f5047e 0x1240228b870756 0xd1c14c849d0346) (w 0x2a41b4812f0862 0xba2022c00104ae 0x1145b4804d152e 0x10c402d80a903be))) (q (q (w 0x176c38c892f04ae 0xad2022c0011542 0x2674059840b146a 0x1a9c4ca85bb1492) (w 0x1c3c38c88bb0e46 0x1262cf85db0e3e 0x11d441d8aa1107a 0x10fc0738ced01b2)) (q (w 0x1d6a026c001007a 0x14041bd84c9008a 0x2843b180050ee2 0x11c026803d0002) (w 0x1ee65b876e808b 0x11601e8047008a 0x134022843100e1 0x286063804c80e3)))) (q (q (q (w 0xc72055ccb70155 0x218406480590592 0x19540a18a490b06 0x3342c48005196e) (w 0xdec0bf8069087e 0x176c391865d0d4e 0x176405580010ae2 0x22ec038827d0142)) (q (w 0x15c402285db0e32 0x11601e8037009a 0x15b4002804900e9 0x212024c001008a) (w 0x12602280491916 0x73c2ed8b231741 0xa8c61d827501ba 0x136000856d087e))) (q (q (w 0x1a9c33c80c3046d 0x176c32a872301ae 0x30ec2b6881f01ba 0x95c03a804d0f1a) (w 0xc46458085000a 0x1143b680c50092 0xf401b8047087e 0xd943bc40318002)) (q (w 0x21142b4809b008e 0x21ec003887119da 0x2c00a40378062 0x95c14282f30017) (w 0xf665b8866802b 0x2e4c3ad82950ec5 0x400387711756 0x1ddc676876900f6)))))))) (q (q (q (q (q (q (w 0x11601b8031008e 0xbac3268a3b0119 0x19d435286f90672 0x15a432c865b0cba) (w 0x5e4353822a8093 0x133c6148715092e 0x234c2cf82b709b2 0x136207856f0376)) (q (w 0x271452981090d45 0x14409805985fa 0x1e5c026886f0a46 0x20bc43986210686) (w 0x103c2b7850100d2 0x136000801f1086 0x9ec4f687bd1769 0x103c2b7806903ce))) (q (q (w 0xf8c0f0816080e3 0x285c51b82c905a6 0x1a413d86fb144a 0xda03ac56f081e) (w 0xf40228031009a 0x10201ec0370062 0xa540fa880501ea 0x1c41e8bab0f4e)) (q (w 0x10c4154800119da 0x1060038ced13e6 0x1a41d980151015 0x10465b883b10c2) (w 0xf40038ced13e6 0x560008037008a 0x1c342db8b570525 0x8742cf84df0d42)))) (q (q (q (w 0x20bc002886f132e 0x42b7806902ca 0x29941218914806f 0xdf40f9879703ca) (w 0xab408182fd0112 0x21cc21f80371026 0x21ec00a885d105e 0x1ddc00f884300d2)) (q (w 0xde0008031008e 0x18e440a828517c9 0x11c3bc801500ba 0x1c438809f0136) (w 0x2e201ec001006e 0x35dc0b188db07be 0x4003877109aa 0xc3c023805d0062))) (q (q (w 0x5401e8037039a 0x158c1fe83fa8063 0x201471f833b0716 0x18e426a83df0002) (w 0x229c22d40418002 0x194c37682cb0b06 0x20fc1be8d750086 0x38542bc8285102e)) (q (w 0x135400386390082 0x9543a840418002 0x147440680990206 0xcec2bc838b07be) (w 0x1c26a8041107a 0x32c3a740418002 0x202c04c810303ce 0x15e41c583df0a3a))))) (q (q (q (q (w 0x20ec43085630676 0x40e680070082 0x1a42b7827a8083 0x22141c34043881e) (w 0x10c40682850a16 0x35dc20781930f5e 0x4034800709aa 0x89418580568087)) (q (w 0x95c14282e71b52 0x235c272880b0f5a 0x1040218861132e 0x5402e8031000e) (w 0x401e8037039a 0xc616b887e802b 0x1b9201bc5cd0029 0x21bc13580ef1666))) (q (q (w 0xdc421856f17ae 0x10c44868133195e 0xa01ec5010012 0x5401e80038b9a) (w 0xde40778a5e807b 0x27d4218822d0756 0xc43cb4041995e 0x1734433886f041e)) (q (w 0x5400180150082 0x17c42de4003807a 0x15bc20785050632 0x210c353870f11be) (w 0x173439c87350e6e 0x5400482fd0db6 0x53c1c28078807b 0x2b8c2f980f50b16)))) (q (q (q (w 0x5416b8009015a 0x12d44d740418002 0x1043aa4043836a 0x26bc28f84851b8e) (w 0x1ed40d787a30c1e 0x10c3cb82d70ef6 0x15bc5eb886f0a46 0x17bc01b88430c3a)) (q (w 0x282c0098009002a 0xc01e805117b6 0x382001c0150452 0x97c01240098512) (w 0xc5c4a08d628027 0x1a9437c81991616 0x194c32d865d1176 0x37c19f4025815e))) (q (q (w 0x251c19a8082807b 0x51464d82fa8083 0x79c2b48025147e 0xbf4034827901a2) (w 0x15bc0348058804b 0x1c44378523081e 0x7c42180030862 0xdc3cb820f10ce)) (q (w 0x19e410240438002 0x79c2b489df0df2 0xdc00f884300d2 0x10c00a84990006) (w 0x1bc1e840458002 0x37c32e88bb14ba 0x15f437c86ed01ae 0x3442b789df195a)))))) (q (q (q (q (w 0x7c421806904f2 0x10c00a84990006 0x401b885d008a 0x10c0188014808b) (w 0x1122021c03710ba 0x10c4378a5703aa 0x2174218804510ce 0x33cc0014043806e)) (q (w 0xb1410a40458086 0xcbc3aa8ae31b8e 0x17bc17e861d1606 0x1ed40d584b50206) (w 0x219c5ed8069076e 0xc0218015008a 0x401b801f1086 0x1140b88796808b))) (q (q (w 0x7c42180430206 0x40018015006e 0x40e0876c8007 0x11600080f08087) (w 0x11e0208caf05f1 0xdcc01f807d00a5 0x87c0b481f10146 0x6ac25a818902ba)) (q (w 0x154421403f8256 0x217413882c5003e 0xdc0018813008a 0x34fc187404d8002) (w 0xa1c3bd87b5009a 0x11442e8271058a 0xdc3bb80031026 0xc9c14440458002)))) (q (q (q (w 0xc0c04b8b3f01c2 0x24614404d89ba 0x103c2cf8a47015e 0x21cc00a840f04da) (w 0x210c2b48069105e 0x11c433800510de 0x114001881310ba 0x260008037003e)) (q (w 0x103c010886d0e11 0x1dc00883a70376 0x21cc00a80118436 0x1142b48069105e) (w 0x7c4218009069e 0xdc409800510de 0x20c2010c0010006 0x12d412b803f0492))) (q (q (w 0xfe00081ab0b0a 0x321c0ad800f0461 0x278c5ed81ab096a 0xda43d1803f055e) (w 0x21bc12b802b17b6 0x210c0348139000a 0x11400f800908a2 0x8443380031026)) (w 0x7c001006e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,16644743223),(2,15503646772),(3,2040039),(4,16644743254),(5,75263565330330249214705796),(6,123709689569481),(7,136353737334941),(8,170158797841039025614530979511419256643592),(9,8302034752147637379217),(10,1745020),(12,8322211925),(13,117655797940248),(14,7181353014),(15,1117009819066105908),(17,37389000006787938877236223019904999449),(18,37782843036624880967016473),(19,70125372288479805313974375),(20,1013427026496037017),(22,436899743067701265),(23,139103053660317),(24,68726389399581),(26,116556286443604),(27,1745017),(28,824246153117745284),(30,17614238565684722087964967941785722901),(32,123709488275606),(33,117653515976728),(34,16644743192),(36,695754342413069670651063934984),(37,126457260597391),(38,37782843036624881302650911),(39,819742000513032246),(45,139100167708724),(46,136903559970902),(47,2150175600420029877142667323973652),(48,136903559659605),(49,117661972742198),(50,1062973770631782452),(53,117655797932056),(54,1035896090862026780),(57,905309846496124980),(58,262472607473148175611618074644),(63,1013432526134952140),(65,1013432526336352469),(67,1121520016971981000),(69,569520428081629025431142531231),(71,13429788191943167647788),(72,9445872497402972512308),(73,8302003222551595204740),(74,14942340134597928034370),(75,6510313503),(77,138555176222816),(78,127008694264009),(82,124829523830946702581104743),(83,1008927826794635420),(84,7932924208294994952351),(87,56631359037513),(88,9150485846460270321684),(89,24696946791),(90,17248002145),(91,136902687793204),(93,58488181990141857073435361134482866180),(94,391853303782432793),(96,67103316034433346176172164),(99,8120770615),(103,9335070434673411792948),(104,1491011),(105,60480119693367),(106,136353804877910),(109,14290925122928562816854202253966360580),(114,8302003219252859297951),(116,479164097754709434170648748361524084678674),(117,968375085693132953),(118,1040449725315408025),(121,153937332346885),(123,8486403093897895747612),(125,74961592138833777457561672),(127,1013428126947205273),(130,14647012062339440762884),(133,136903493345433),(136,1878034033922203674),(137,87421443301508),(138,828762947018973236),(139,1121514518138265747),(140,680100720753713160),(143,122060220391571),(144,828753051884134546),(147,9335174021314205966493),(148,100066162171964),(152,7932924208295196221575),(153,14430150861),(154,712789),(155,136903560446038),(158,123709756711113),(163,7859002109165579575348),(164,623989487578789411658071769238),(170,1121519462786007127),(177,6912983095),(181,1013428127148531847),(184,562990087542087702),(187,7822239228153448603702),(189,8523350610944776216669),(193,116560447348790),(198,9335065899184658939956),(199,136353670414390),(203,116556622135398),(206,138555109834836),(208,27716804663),(217,8117490733720444018833),(220,1896059428487594009),(221,463924092832260116),(226,127008023060633),(227,968374536943902772),(229,103366442139700),(235,11611185204),(237,11074052148),(244,968378385771470900),(246,193520556679197),(251,140754199715892),(252,116556286296119),(256,16643711061),(261,307041168527758110209454997532),(263,123709488275613),(264,4575283467173465800748),(265,136903559790678),(270,1042376948950021310359741677593),(271,12483674284),(274,1121500773102043188),(281,136354475016277),(282,116561655308360),(299,12282388532),(300,136351656353846),(302,6789226073525979439254),(304,136901614051380),(305,968387730009636996),(306,824246153117728854),(309,1040453574142926980),(311,846777897297674292),(314,103366039732276),(315,103366442385460),(319,569519521387264314457717989526),(321,66527836299319),(322,136901614297140),(323,101717107744820),(326,8117414155484079988869),(330,9187446923243226456116),(334,8053940326),(337,139100905775156),(339,1121499673590530100),(341,828762947421650996),(345,136901479923764),(347,1657381844389994569),(349,4503234731599910820776388678795406),(350,12101528030948740333593),(365,139100905914420),(367,101167351906356),(371,101167016222772),(378,968361341596360756),(380,118209782145156),(383,616562149574477948135955824743),(386,138546787024920),(391,123159664394264),(404,1121500773101920308),(409,32039854985043498058162180),(424,100615582687284),(427,436896996771946521),(428,15235457225),(431,1139511321576022068),(433,6510157855),(438,980559736200540834082920611898),(439,76470498649366287536783390),(442,1139511871801630772),(443,1040453574142976132),(447,126454038192152),(453,8560248631284561641524),(454,968384434159108228),(469,9798992004),(481,14698586269),(505,121510330744989),(509,495453140125728848),(518,1564775),(545,12544222866020157857817),(633,9187491968584946090036),(662,8302025743298712567953),(673,136353669947512),(674,1445699461991989256),(675,843807),(811,3449113),(814,3547417),(828,3547433),(830,202317522280521),(832,1842030525603495980),(851,3547457),(860,963886874127228953),(882,1008928926910234782),(893,40136201150484),(903,3481969),(917,1261055729318748185),(942,56629010030614),(957,5838962719),(992,9150409303414520447096),(1004,136353669906519),(1024,1135034664614502596),(1045,843831),(1050,3984965147611239751697),(1087,6912704567),(1089,153933305774097),(1101,3383607),(1102,247718872306884616),(1104,436879402975092761),(1117,3383679),(1125,2629929),(1128,60479649857628),(1129,56631359160393),(1130,1657391190708641872),(1132,3416405),(1135,3514721),(1141,9335169523762027266236),(1144,25636356151),(1145,51682885427225),(1152,1153060608666992819),(1174,468394154133733384),(1198,1121498015665127448),(1205,1819512527667970077),(1212,463910897954775065),(1217,21475860509),(1226,25636487227),(1250,2621495),(1273,15436677225),(1278,153933305790481),(1291,40134724755476),(1295,120410952949910),(1300,6715317487940734992405),(1306,1657385142991691821),(1316,2621487),(1335,16711753912),(1364,126458065182804),(1370,66527433572407),(1393,4026982422),(1394,5838725145),(1400,1135007172124975158),(1401,1135033560404377661),(1402,1135017067729715261),(1404,712735),(1409,34086538362897),(1415,1139540462862303411),(1423,53332421550142),(1424,1396149973036507155),(1439,6510051359),(1443,153936527040534),(1445,999917328266420359),(1467,468394154133717000),(1469,7932955736241568268447),(1470,210013231112254),(1474,76471568700152851159310493),(1480,57178765705224),(1481,56631358988343),(1484,176473294143496),(1491,20804198422),(1493,6913007647),(1508,8560257638483815964807),(1515,6980165687),(1516,843838),(1524,7382769695),(1525,1445715960505622566),(1536,139104932864184),(1556,495453140125712464),(1605,991287),(1623,14430150789),(1641,122060220833927),(1654,14430150857),(1672,122060220588179),(1682,716156463525953590),(1699,1333122666856652817),(1705,6510272567),(1717,27716804670),(1718,1333122669205553177),(1741,139104932864201),(1756,9150287705672744869909),(1802,1121524412534292534),(1823,1121496370223259702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2610841 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1ed40e780fd1259 0xb143cb800f04ea 0x874350831d1306 0x95c4178015087e) (w 0x21bc421856900d2 0x240018813000a 0x40228037003e 0x7dc279861e8007)) (q (w 0xc00a85ef0ed2 0x1dc2004cced0002 0x187a007c76317ae 0x7dc08b81330126) (w 0x542f7856f001e 0x33b42188caf000e 0x6c00080090006 0xfca004c0030bb2))) (q (q (w 0x10c422482f504c6 0x2bd443f400f8002 0x79c45087a7001e 0x7e2f7883d1076) (w 0x15a4012858101a5 0x121404b87ae8043 0x962188449001e 0x2bcc02f84990079)) (q (w 0x8414e80250f22 0x3c3d640218bde 0x79c018889d0f1e 0x7c034802110c2) (w 0x3c02687a0803f 0x522007c80f01a2 0x1243d08b4701ea 0x3c5788783167e)))) (q (q (q (w 0x201440580af00d2 0x17bc00f880f101a 0x10c406885d9000e 0x540018caf19da) (w 0x2bd44bc8af2801f 0x7e2f782fd15c6 0x7c4068af10251 0x3d466983ab023e)) (q (w 0x21c10780410106 0x1c00a85ef001e 0x4dc0018caf19da 0x58a004c0030012) (w 0x4f4006400f89aa 0xc19d85790716 0x27cc5eb400d8002 0x1c007830f001a))) (q (q (w 0x3e00484510006 0x5440ab81470225 0x2bcc3bd87af035e 0x354c0aa82610052) (w 0x542f7800f0ee2 0x40048003000e 0x7e081875c801f 0x1e443a883c30025)) (q (w 0x23cc0b88b030996 0x7c430800d107a 0xd5c0818003000e 0x2400782fd002a) (w 0x7dc05a8014801f 0x400780030ec6 0x55c0a38d248027 0x2bc409481af02a2))))) (q (q (q (q (w 0x2574009830f0052 0x114400a85ef0ec6 0x1c007880d0012 0x2002009c0010006) (w 0x385419d838b06b2 0xc00a85ef100a 0x4200fc001001e 0x7c2b18069069e)) (q (w 0x203c00480d1002a 0x4c0018007101a 0x6ac0114011801e 0x1b1432e872b0f42) (w 0x12d4227832d057a 0x87435089830f06 0x44405800d100a 0x3c40680130ac6))) (q (q (w 0xc0038015087e 0xa004c00901a2 0x9943d5400d94de 0xa1412b800a801f) (w 0x73c08c400b8002 0x414282b305be 0xc0c00782248023 0x1c42b8bd905e2)) (q (w 0x95c173800b0002 0x40018009050a 0xca401c82248017 0x2b9417887a7001f) (w 0x1c3b4883d17b2 0x3c3ad40138002 0x1dc45ec8af905e2 0x42007c001000e)))) (q (q (q (w 0x27cc009800f00d2 0x95c173800b000e 0xc0858285001a 0xc12001c0010012) (w 0x2c3c13a40098ba6 0x121424987910546 0x76c060400b8002 0xbc13a85c109ea)) (q (w 0xbd447589010c0e 0x60a006c0010546 0x21ba007c0031916 0x1ddc40981c51056) (w 0x204a008c00f10ba 0x5ec2864013938a 0x16f4437858b001a 0x1a9438788df056e))) (q (q (w 0x174c18280130d46 0x14041b186210f6a 0x103c00188510ade 0x217400888430002) (w 0x15b455a400d801e 0xc006818309aa 0x3600680030fb2 0x27f4079803b01b5)) (q (w 0x150a008cd471106 0x2ea009c003001e 0x237c5908b7d01e6 0xcc44d88bb0cae) (w 0x72c34e86a10d4a 0xbf415689c5163e 0x21cc001885101a2 0x3c409800d0272)))))) (q (q (q (q (q (w 0x3c43d82a30002 0x4e00980158002 0x110c07981ed0665 0x236432b88df16fa) (w 0x1a7c35086a51176 0xbf44e28b1f0d3a 0x4c3cb837b10e6 0xc428800d1026)) (q (w 0x36e403a4013801e 0x214406880150f2e 0x210c40988730006 0x3c00681390026) (w 0xc00788510ba6 0x4e00080b6801b 0x17640018b930069 0x1dac0018013106e))) (q (q (w 0xdfa00ac00d0006 0x7e0008007016e 0x863b88b930ed1 0x3dc00581a70241) (w 0x16f43d784930b16 0x20f420783630a1a 0x8413081170342 0x1a8c352870f11be)) (q (w 0x7c4f9831b0d3a 0x6c182800705fa 0x342ec80150032 0x2e00a85d30002) (w 0x56000812106e9 0x2c006895d14dd 0xdbc00a401b8002 0x234c61484dd02ee)))) (q (q (q (w 0x103c001895d1c7e 0x1c40688050ac2 0x1d8c006801b022e 0x201c00480010016) (w 0x1ac000800b0006 0xc403800d0bb2 0xc0fc40098016 0x1ca00ac5d90017)) (q (w 0x2df4074401b8002 0x22ec32b88df1642 0x1a7435086a51136 0xa7417e89c5163e) (w 0x562ec80151056 0x174c00fc01900b9 0x3406880148043 0x6c3a140158012))) (q (q (w 0x19e45a580110756 0xfec38a84cb0cba 0x642b180d10b76 0x7c17a8bab1c7e) (w 0x20340278003100e 0x54004800d000e 0x2f241d540118002 0xff420a80270e86)) (q (w 0x7c2b182f50022 0x38fc0278003100e 0x1c00a880d0af2 0xeaa008c001001a) (w 0x9c5e48019823e 0x23441fe87430996 0x5dc5148c29005a 0x7c0278e3f0022))))) (q (q (q (q (w 0x15e400188070272 0x5440685630012 0x201c2e9800d000e 0x6e2008c003002a) (w 0xadc614870d0882 0x103c00188071c7e 0x1c40681bb0ac2 0x444028009001a)) (q (w 0x413b4009802a 0x460008256801b 0xa8a00ac00103ad 0x4137401f8002) (w 0x9600082a68047 0xb6a013c0010555 0x417340298002 0xb600082f48057))) (q (q (w 0xd42017c0010415 0x41af40318002 0xd600080908067 0x19201bc00105bd) (w 0x406740398002 0xf6000805a8077 0x632002c0010009 0x4182403f8002)) (q (w 0x11600082868083 0x982023c0010509 0x40e340498002 0x13e0008114809b) (w 0x7a2028c0010529 0x12460040018002 0x2184003823280a7 0x6cc03f826a80ab)))) (q (q (q (w 0x15202bc52d051a 0x2400188491056 0x166001823480ab 0x173c4258aa90505) (w 0x14c437405b8006 0x154020882b0ee2 0x2e644e2405380b6 0x366c41e80e300d2)) (q (w 0x21bc425887100da 0x15400480031056 0x21ea029c05300b6 0x287c01d405b8136) (w 0x47427780ed06ee 0x27402c403b8a46 0x151418d405980aa 0x16202ec0670826))) (q (q (w 0x1d5202cc053018e 0xfc040805d00ae 0x1c0da84bb003e 0x15e0ac8110807f) (w 0xdb400b8105174d 0x23c426584e104d6 0x1c3c34e88bb1136 0x5e17e831b0d46)) (q (w 0x15bc20085a50b75 0x5c164805680bb 0x1a7c351870f00ba 0x1ed401f87970636) (w 0x21cc42187770076 0x1c068804100b2 0xbf402a8053013a 0x35b446589c4802f))))))) (q (q (q (q (q (w 0xab400f800d039e 0x274421856f0272 0x2c2006c055000e 0x16c428800d1b72) (w 0xbf400b813900b2 0x27400380090006 0x1734006c05500a6 0x6ac02480ea802f)) (q (w 0x20ac00b8196803f 0x2172006c00d0006 0x2c41581350426 0x2172005c00d1916) (w 0xc06a400d8b9e 0xee02582ba802f 0xc403801304b1 0x2032009c00b0ec6))) (q (q (w 0xfe12c80070a8e 0x1060058003031d 0x45c00f803b04fd 0x6bc0208007010e) (w 0x1e8427780ff023a 0x1d8c0018807007e 0x2c00980091016 0x204c17f80188027)) (q (w 0x1e84277816b0b9e 0x158c00188070a8e 0x202c04e880d0b3e 0x2ca00cc00b0012) (w 0x1c3c38385bb011e 0x88c16486590d02 0x1bec5bb814503c6 0x49c3c18a29142e)))) (q (q (q (w 0x15bc09c880f102a 0x204c2e9859f00d2 0x201c00c8805001e 0x1e8427780130006) (w 0x24005880b0a8e 0x203400382588013 0x2c00188070012 0x1e005800300c6)) (q (w 0x26003840d0001 0x23540598a350421 0x1c3c18e8a49132a 0x1c6438f86a71176) (w 0x2e2cf85630e46 0x212c2b188510bb6 0x3e00380050006 0x2eac3d4812f004d))) (q (q (w 0x3c0238c011092 0x14001884b10a6 0xc0ce400f800e 0xda007c00f0bde) (w 0x1c008802b05f2 0x2f6418187a88027 0xc425800f00a2 0x173c007c007000a)) (q (w 0x4c45c2821e8033 0x7e008802d0756 0x2e440ef803d0151 0x210c2b480690022) (w 0xb6003800510de 0x16542e280390719 0x39423284691a22 0xde2778007025e))))) (q (q (q (q (w 0x29c37282b701f5 0x5401a870b04ba 0xeac01480231ad6 0x4027804d05e2) (w 0xc402287c10066 0x1443785630006 0x64338621000e 0x1c0028bd910dd)) (q (w 0x20d400d8754802b 0x8841138223003e 0x9e4228801d005e 0x14437856310f6) (w 0x234200dc173000e 0x124c4b58c29012a 0x114400e801b0f2e 0x158c417800f04f2))) (q (q (w 0x43bb8be90f6a 0x14437859f10ce 0xbdc18082f1000e 0x6e00c887b002a) (w 0x762cf856317d5 0x7418e82c50035 0x541788b7b03be 0x219c5f487b50022)) (q (w 0x1c002886f0b3e 0x29438540158032 0x210c016867d05e2 0x1ddc5f487b5002a) (w 0x158c43d88670002 0x1400c886f0b3e 0x36e450b4001800e 0x2dec04581df0356)))) (q (q (q (w 0xdc421802d05e2 0x243bb85470f6a 0x64437887b0002 0x3c00380050022) (w 0x4a000c00f0ba6 0x60038001008e 0x9e40008af90085 0x40064009800e)) (q (w 0xc00080090d72 0x92006c00915ca 0x2f449682c5039e 0x3f4537883700d2) (w 0xc42588470ac6 0x11c0048001000a 0x340108007001a 0x400b40098002))) (q (q (w 0x1c0238026801b 0x211c030800c801f 0x2a000c0010006 0x21442b185db0b9a) (w 0x1c00280031096 0xeaa002c00d0402 0x3c09581250056 0x4400180090f52)) (q (w 0x4d40038005008e 0x2 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h20 h28 h32 h44 h56 h58 h63 h64 h74 h108 h114 h123 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u24 := (R u56 (R u32 (R u20 Z1200 20) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2610841 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4051,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R u20 Z1011 20) u24 24) u28 28),(R u56 Z2017 56),Z3200⟩,⟨Z247,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u101 Z2322 101),Z3525⟩,⟨Z521,(R u63 (R u32 Z1562 32) 63),Z2435,Z3791⟩,⟨Z712,Z1831,(R u37 (R u21 Z2716 21) 37),Z3944⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4084,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1076,Z2050,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨Z335,Z1423,Z2354,Z3616⟩,⟨Z547,(R u37 (R u1 Z1666 1) 37),(R Z2487 u108 108),Z3863⟩,⟨Z774,(R Z1869 u108 108),(R u56 Z2812 56),Z3965⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4109,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1157 85),Z2135,Z3341⟩,⟨Z403,(R u85 Z1493 85),Z2374,Z3656⟩,⟨(R (R Z589 u28 28) u44 44),(R u114 Z1755 114),(R (R Z2616 u49 49) u59 59),Z3901⟩,⟨Z830,(R u37 Z1910 37),(R u121 Z2940 121),Z3990⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4134,(R u20 Z157 20),(R u20 Z157 20)⟩,Z1282,Z2211,Z3491⟩,⟨Z471,Z1536,(R u63 Z2398 63),Z3722⟩,⟨Z650,Z1797,(R u56 Z2653 56),Z3923⟩,⟨(R u20 Z941 20),(R u37 Z1961 37),(R (R Z3100 u122 122) u123 123),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4055,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1044 21),(R u56 Z2023 56),(R Z3207 u122 122)⟩,⟨Z288,Z1369,Z2332,Z3569⟩,⟨Z529,(R u63 Z1572 63),(R (R Z2459 u16 16) u64 64),Z3823⟩,⟨(R Z720 u74 74),(R Z1842 u44 44),(R u101 (R u85 Z2746 85) 101),Z3949⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4090,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1103 85),(R Z2060 u120 120),Z3321⟩,⟨(R Z349 u69 69),(R (R Z1441 u84 84) u96 96),Z2359,Z3620⟩,⟨Z554,(R u101 (R u65 Z1703 65) 101),(R u114 Z2580 114),Z3874⟩,⟨Z805,(R u101 Z1889 101),(R u63 Z2823 63),Z3970⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4115,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1167 85),(R (R (R Z2166 u74 74) u108 108) u122 122),Z3399⟩,⟨(R u1 Z408 1),(R u32 Z1503 32),Z2379,Z3663⟩,⟨Z597,Z1760,(R (R Z2620 u49 49) u59 59),Z3906⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1933 101),(R u121 Z2944 121),Z3994⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4139,(R u20 Z161 20),(R u20 Z161 20)⟩,Z1316,(R (R Z2221 u108 108) u123 123),Z3501⟩,⟨Z475,Z1546,Z2409,Z3752⟩,⟨(R Z665 u69 69),Z1801,(R u20 Z2657 20),Z3928⟩,⟨(R u20 Z946 20),Z1983,(R u121 Z3137 121),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4060,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1062 85),Z2029,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨(R Z294 u69 69),Z1375,Z2341,Z3577⟩,⟨Z538,(R (R Z1603 u96 96) u127 127),Z2471,Z3830⟩,⟨Z751,Z1848,(R u56 Z2769 56),Z3954⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4098,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1111 85),(R u121 Z2093 121),Z3326⟩,⟨(R (R Z379 u16 16) u24 24),(R u21 Z1449 21),Z2366,Z3641⟩,⟨Z558,Z1727,(R (R u114 Z2589 114) u122 122),Z3882⟩,⟨Z812,(R u101 Z1895 101),(R (R Z2856 u120 120) u127 127),Z3975⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4121,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1171 85),Z2170,Z3427⟩,⟨(R u65 Z449 65),(R u32 Z1513 32),Z2386,Z3670⟩,⟨(R (R Z614 u74 74) u108 108),Z1774,Z2636,Z3911⟩,⟨(R u20 Z894 20),(R u101 Z1937 101),(R u58 (R u57 Z2950 57) 58),Z3998⟩⟩,⟨⟨⟨Z178,Z4152,Z178,Z178⟩,(R (R Z1337 u74 74) u122 122),(R u101 Z2304 101),Z3509⟩,⟨Z481,Z1553,Z2417,Z3760⟩,⟨(R Z670 u69 69),Z1811,(R u20 Z2667 20),Z3933⟩,⟨Z979,(R u101 Z1995 101),Z3178,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4080,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1068 85),Z2042,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨(R Z326 u5 5),(R Z1390 u123 123),Z2345,Z3602⟩,⟨Z543,(R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64),(R Z2483 u108 108),Z3858⟩,⟨Z763,(R Z1865 u108 108),(R u114 Z2798 114),Z3959⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4104,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1142 21),(R u121 Z2106 121),Z3333⟩,⟨Z396,(R u85 Z1482 85),Z2370,Z3651⟩,⟨Z565,(R u114 Z1750 114),Z2594,Z3886⟩,⟨Z821,(R u101 (R Z1904 u69 69) 101),(R (R u56 (R Z2883 u24 24) 56) u64 64),Z3983⟩⟩,⟨⟨⟨Z150,Z4127,Z150,Z150⟩,(R u121 Z1268 121),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3436⟩,⟨Z462,Z1517,(R u63 Z2390 63),Z3708⟩,⟨Z621,Z1787,(R Z2645 u123 123),Z3918⟩,⟨(R u114 Z928 114),Z1957,Z3052,Z4004⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4159,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1341,(R u101 Z2313 101),Z3515⟩,⟨Z516,(R u32 Z1558 32),(R Z2431 u127 127),Z3764⟩,⟨Z690,Z1817,(R u114 Z2687 114),Z3938⟩,⟨(R Z983 u84 84),(R u101 Z2000 101),Z3192,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4052,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u20 Z1013 20) u28 28),(R u56 Z2019 56),Z3204⟩,⟨(R Z272 u5 5),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2325,Z3563⟩,⟨Z522,(R u63 (R u32 Z1563 32) 63),Z2437,Z3792⟩,⟨Z713,(R Z1839 u44 44),(R u101 (R u85 Z2736 85) 101),Z3945⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4085,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1081 21),Z2052,Z3317⟩,⟨Z343,Z1424,Z2355,Z3617⟩,⟨Z548,(R u37 (R u1 Z1672 1) 37),(R u121 (R u114 Z2516 114) 121),Z3864⟩,⟨Z775,(R Z1870 u108 108),(R u56 Z2813 56),Z3967⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4111,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1158 85),(R (R Z2139 u41 41) u44 44),Z3378⟩,⟨Z404,Z1496,Z2375,Z3658⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1756,(R Z2617 u49 49),Z3902⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1911 37),(R u121 Z2941 121),Z3991⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4135,(R u20 Z158 20),(R u20 Z158 20)⟩,Z1288,(R (R Z2217 u108 108) u123 123),Z3495⟩,⟨Z472,Z1543,(R u63 Z2399 63),Z3724⟩,⟨Z651,Z1798,(R u56 (R u20 Z2654 20) 56),Z3924⟩,⟨(R u20 Z943 20),(R u37 Z1969 37),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4056,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u56 Z2025 56),(R Z3209 u122 122)⟩,⟨Z290,Z1370,Z2333,Z3570⟩,⟨Z531,Z1591,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3826⟩,⟨(R Z722 u74 74),(R Z1843 u44 44),Z2753,Z3950⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4092,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1107 85),(R Z2061 u120 120),Z3322⟩,⟨(R Z352 u69 69),(R (R Z1442 u84 84) u96 96),Z2361,Z3632⟩,⟨Z555,(R u101 (R u65 Z1704 65) 101),(R u114 Z2583 114),Z3875⟩,⟨Z807,(R u101 Z1890 101),(R u63 Z2824 63),Z3971⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4117,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1168 85),(R (R (R Z2167 u74 74) u108 108) u122 122),Z3412⟩,⟨(R u65 Z443 65),(R u32 Z1504 32),Z2382,Z3665⟩,⟨Z599,Z1765,Z2626,Z3907⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1934 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3995⟩⟩,⟨⟨⟨Z172,Z4148,Z172,Z172⟩,Z1319,(R Z2222 u123 123),Z3505⟩,⟨Z477,(R Z1547 u96 96),Z2412,Z3756⟩,⟨(R Z666 u69 69),Z1808,(R u56 Z2664 56),Z3929⟩,⟨Z954,(R u101 Z1985 101),(R u121 Z3138 121),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4062,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1064 85),(R u56 Z2030 56),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R Z296 u69 69),Z1378,Z2342,Z3578⟩,⟨Z539,(R u32 (R (R (R Z1627 u16 16) u24 24) u28 28) 32),Z2475,Z3831⟩,⟨Z754,Z1850,(R Z2778 u50 50),Z3955⟩⟩,⟨⟨⟨Z88,Z4099,Z88,Z88⟩,(R u85 Z1112 85),(R u121 Z2096 121),Z3327⟩,⟨Z384,(R (R Z1470 u25 25) u61 61),Z2367,Z3644⟩,⟨Z559,(R Z1735 u50 50),(R (R u114 Z2591 114) u122 122),Z3883⟩,⟨Z814,(R u101 Z1896 101),(R u56 Z2862 56),Z3976⟩⟩,⟨⟨⟨Z139,Z4122,Z139,Z139⟩,Z1180,Z2188,Z3432⟩,⟨(R u65 Z450 65),(R u32 Z1514 32),Z2387,Z3680⟩,⟨(R (R Z615 u74 74) u108 108),Z1775,(R Z2641 u123 123),Z3912⟩,⟨(R u20 Z897 20),(R u101 Z1938 101),(R u58 (R u57 Z2952 57) 58),Z3999⟩⟩,⟨⟨⟨Z180,Z4156,Z180,Z180⟩,(R (R Z1338 u74 74) u122 122),(R u101 Z2307 101),Z3510⟩,⟨Z484,(R u32 Z1554 32),Z2421,Z3761⟩,⟨Z671,Z1812,(R u114 Z2675 114),Z3934⟩,⟨Z980,(R u101 Z1996 101),(R (R Z3182 u61 61) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4081,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1069 85),Z2044,Z3302⟩,⟨Z331,(R Z1391 u123 123),Z2347,Z3613⟩,⟨Z544,(R (R u32 (R (R (R Z1631 u16 16) u24 24) u28 28) 32) u64 64),(R Z2484 u108 108),Z3860⟩,⟨Z771,(R Z1866 u108 108),(R Z2803 u120 120),Z3961⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4105,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1143 21),(R u121 Z2109 121),Z3335⟩,⟨Z400,(R u85 Z1487 85),Z2371,Z3652⟩,⟨Z567,(R u114 Z1752 114),Z2600,Z3895⟩,⟨(R Z824 u96 96),(R u37 Z1906 37),(R (R u56 (R Z2884 u24 24) 56) u64 64),Z3984⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4128,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u121 Z1271 121),(R (R Z2195 u44 44) u59 59),Z3437⟩,⟨Z463,Z1525,Z2391,Z3716⟩,⟨Z645,Z1788,(R Z2646 u123 123),Z3919⟩,⟨(R u114 Z929 114),Z1958,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4006⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4165,(R Z191 u84 84),(R Z191 u84 84)⟩,Z1358,(R u101 Z2316 101),Z3521⟩,⟨Z518,(R u32 Z1559 32),(R Z2432 u127 127),Z3784⟩,⟨Z691,Z1818,(R (R Z2698 u84 84) u120 120),Z3940⟩,⟨(R Z985 u84 84),Z2009,Z3193,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4053,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R u20 Z1014 20) u24 24) u28 28),Z2020,(R Z3205 u122 122)⟩,⟨Z284,(R (R Z1366 u28 28) u59 59),Z2329,Z3564⟩,⟨Z524,(R u63 Z1566 63),(R (R Z2456 u44 44) u64 64),Z3816⟩,⟨(R Z718 u74 74),(R Z1840 u44 44),(R u101 (R u85 Z2742 85) 101),Z3947⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4086,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1083 21),Z2055,Z3318⟩,⟨Z344,Z1430,Z2356,Z3618⟩,⟨Z550,(R u101 (R u65 Z1692 65) 101),(R u114 Z2574 114),Z3866⟩,⟨Z776,(R u37 Z1875 37),(R u63 (R u56 Z2814 56) 63),Z3968⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4112,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1159 85),Z2148,Z3388⟩,⟨Z405,Z1500,Z2376,Z3660⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u114 Z1757 114),(R (R Z2618 u49 49) u59 59),Z3904⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1914 37),(R u121 Z2942 121),Z3992⟩⟩,⟨⟨⟨Z159,Z4136,Z159,Z159⟩,Z1305,(R (R Z2219 u108 108) u123 123),Z3496⟩,⟨Z473,Z1544,(R u63 Z2401 63),Z3746⟩,⟨Z657,Z1799,Z2655,Z3926⟩,⟨(R u20 Z944 20),(R u37 Z1971 37),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4058,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1060 85),Z2026,(R Z3210 u122 122)⟩,⟨Z291,Z1372,Z2336,Z3572⟩,⟨Z532,Z1596,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3828⟩,⟨(R Z723 u74 74),(R Z1844 u44 44),(R u56 Z2767 56),Z3951⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4093,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1108 85),(R Z2062 u120 120),Z3323⟩,⟨Z353,(R (R Z1445 u84 84) u96 96),Z2362,Z3635⟩,⟨Z556,Z1712,(R u114 Z2586 114),Z3880⟩,⟨Z808,(R u101 Z1891 101),Z2851,Z3972⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4118,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1169 85),(R (R Z2168 u74 74) u122 122),Z3417⟩,⟨(R u65 Z446 65),(R u32 Z1511 32),Z2383,Z3666⟩,⟨(R Z612 u74 74),Z1770,Z2627,Z3908⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1935 101),(R u58 (R u57 Z2947 57) 58),Z3996⟩⟩,⟨⟨⟨Z174,Z4149,Z174,Z174⟩,Z1325,Z2276,Z3506⟩,⟨Z478,(R Z1548 u96 96),Z2413,Z3758⟩,⟨(R Z668 u69 69),Z1809,(R u56 (R u20 Z2665 20) 56),Z3930⟩,⟨Z956,(R u101 Z1986 101),(R Z3155 u127 127),Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4063,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1065 85),(R u56 Z2031 56),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R Z298 u69 69),Z1381,Z2343,Z3579⟩,⟨Z541,(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),Z2477,Z3832⟩,⟨Z759,Z1854,(R u114 Z2796 114),Z3956⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4100,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1129,(R u121 Z2100 121),Z3328⟩,⟨Z388,(R u85 Z1475 85),Z2368,Z3645⟩,⟨Z560,(R Z1737 u50 50),(R (R u114 Z2592 114) u122 122),Z3884⟩,⟨Z816,(R u101 Z1898 101),(R (R u56 Z2880 56) u64 64),Z3978⟩⟩,⟨⟨⟨Z141,Z4124,Z141,Z141⟩,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3433⟩,⟨(R Z455 u74 74),(R u32 Z1515 32),(R u63 Z2388 63),Z3690⟩,⟨(R Z616 u108 108),Z1782,(R Z2642 u123 123),Z3915⟩,⟨(R Z908 u50 50),(R u101 Z1939 101),(R u58 (R u57 Z2953 57) 58),Z4000⟩⟩,⟨⟨⟨Z182,Z4157,Z182,Z182⟩,(R (R Z1339 u74 74) u122 122),(R u101 Z2310 101),Z3512⟩,⟨Z512,(R u32 Z1556 32),Z2426,Z3762⟩,⟨Z688,Z1813,(R u114 Z2676 114),Z3935⟩,⟨Z981,(R u101 Z1997 101),Z3186,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4082,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1073 85),Z2046,(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨Z333,(R Z1392 u123 123),Z2348,Z3614⟩,⟨Z545,(R (R u32 (R (R (R Z1632 u16 16) u24 24) u28 28) 32) u64 64),Z2485,Z3861⟩,⟨Z772,Z1867,Z2806,Z3962⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4107,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1145 21),Z2112,Z3337⟩,⟨Z401,(R u85 Z1488 85),Z2372,Z3653⟩,⟨(R (R Z586 u16 16) u28 28),Z1753,Z2613,Z3898⟩,⟨(R Z827 u96 96),(R u37 Z1907 37),(R (R u56 (R Z2885 u24 24) 56) u64 64),Z3985⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4130,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u121 Z1274 121),(R (R Z2196 u41 41) u59 59),Z3439⟩,⟨Z466,Z1532,(R u63 Z2392 63),Z3719⟩,⟨Z647,Z1791,Z2647,Z3920⟩,⟨(R Z930 u84 84),(R u37 Z1959 37),Z3096,Z4007⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z1362 u25 25) u28 28),(R u101 Z2317 101),Z3522⟩,⟨Z519,(R u63 (R u32 Z1560 32) 63),(R Z2433 u127 127),Z3787⟩,⟨Z700,Z1819,Z2700,Z3941⟩,⟨(R u20 Z1005 20),Z2011,Z3198,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4054,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R u20 Z1015 20) u24 24) u28 28),Z2022,(R Z3206 u122 122)⟩,⟨Z287,Z1368,Z2330,Z3568⟩,⟨Z528,(R u63 Z1571 63),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3817⟩,⟨(R Z719 u74 74),Z1841,(R u101 (R u85 Z2745 85) 101),Z3948⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4089,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1085 21),(R Z2058 u120 120),Z3319⟩,⟨Z346,Z1436,Z2358,Z3619⟩,⟨Z551,(R u101 (R u65 Z1698 65) 101),(R u114 Z2579 114),Z3868⟩,⟨Z804,(R u37 (R Z1888 u5 5) 37),(R u63 (R u56 Z2815 56) 63),Z3969⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4114,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1166 85),(R (R Z2164 u108 108) u122 122),Z3395⟩,⟨Z406,(R u32 Z1501 32),Z2377,Z3661⟩,⟨Z596,(R u114 Z1758 114),(R Z2619 u59 59),Z3905⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1932 101),(R u121 Z2943 121),Z3993⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4138,(R u20 Z160 20),(R u20 Z160 20)⟩,(R (R Z1309 u25 25) u28 28),(R (R Z2220 u108 108) u123 123),Z3500⟩,⟨Z474,Z1545,Z2404,Z3749⟩,⟨Z660,Z1800,(R u20 Z2656 20),Z3927⟩,⟨(R u20 Z945 20),(R u37 Z1972 37),(R (R Z3104 u108 108) u122 122),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4059,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1061 85),(R u56 Z2028 56),(R u63 Z3231 63)⟩,⟨Z293,Z1373,Z2340,Z3575⟩,⟨Z533,(R (R Z1601 u96 96) u127 127),Z2465,Z3829⟩,⟨Z724,Z1845,(R u56 Z2768 56),Z3952⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4097,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1109 85),(R Z2063 u120 120),Z3325⟩,⟨(R (R Z378 u16 16) u24 24),(R (R Z1446 u84 84) u96 96),Z2365,Z3639⟩,⟨Z557,Z1723,(R (R u114 Z2588 114) u122 122),Z3881⟩,⟨Z810,(R u101 Z1894 101),(R (R Z2853 u120 120) u127 127),Z3974⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4119,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1170 85),(R (R (R Z2169 u74 74) u108 108) u122 122),Z3424⟩,⟨(R u65 Z447 65),(R u32 Z1512 32),(R u63 Z2385 63),Z3668⟩,⟨(R (R Z613 u74 74) u108 108),Z1773,Z2630,Z3909⟩,⟨Z883,(R u101 Z1936 101),(R u58 (R u57 Z2949 57) 58),Z3997⟩⟩,⟨⟨⟨Z176,Z4151,Z176,Z176⟩,(R Z1336 u122 122),(R u37 Z2278 37),Z3508⟩,⟨Z480,(R Z1550 u96 96),Z2415,Z3759⟩,⟨(R Z669 u69 69),Z1810,(R u56 (R u20 Z2666 20) 56),Z3931⟩,⟨Z962,(R u101 Z1987 101),Z3158,Z4038⟩⟩⟩,⟨⟨⟨⟨Z35,Z4079,Z35,Z35⟩,(R u85 Z1066 85),Z2033,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z300,(R Z1389 u123 123),Z2344,Z3591⟩,⟨Z542,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R Z2482 u108 108),Z3854⟩,⟨Z760,Z1863,(R u114 Z2797 114),Z3958⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4103,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1140 21),(R u121 Z2102 121),Z3331⟩,⟨Z392,(R u85 Z1481 85),Z2369,Z3649⟩,⟨Z564,Z1749,(R (R u114 Z2593 114) u122 122),Z3885⟩,⟨Z818,(R u101 Z1901 101),(R (R u56 (R Z2881 u24 24) 56) u64 64),Z3979⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4126,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u121 Z1265 121),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3434⟩,⟨Z460,(R u32 Z1516 32),Z2389,Z3707⟩,⟨(R (R Z617 u74 74) u108 108),Z1785,(R Z2644 u123 123),Z3916⟩,⟨(R u114 Z927 114),(R u101 Z1941 101),(R u58 (R u57 Z2956 57) 58),Z4003⟩⟩,⟨⟨⟨Z185,Z4158,Z185,Z185⟩,(R (R Z1340 u74 74) u122 122),(R u101 Z2311 101),Z3514⟩,⟨Z515,(R u63 (R u32 Z1557 32) 63),(R Z2429 u127 127),Z3763⟩,⟨Z689,Z1814,Z2681,Z3937⟩,⟨Z982,(R u101 Z1998 101),Z3187,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4083,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2048,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨Z334,(R Z1393 u123 123),Z2352,Z3615⟩,⟨Z546,Z1659,(R Z2486 u108 108),Z3862⟩,⟨Z773,(R Z1868 u108 108),(R u63 (R u56 Z2811 56) 63),Z3964⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4108,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1156 85),Z2117,Z3339⟩,⟨Z402,(R u85 Z1490 85),Z2373,Z3654⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u114 Z1754 114),(R (R Z2615 u49 49) u59 59),Z3899⟩,⟨(R Z829 u96 96),(R u37 Z1908 37),(R u121 Z2939 121),Z3986⟩⟩,⟨⟨⟨Z156,Z4131,Z156,Z156⟩,(R u121 Z1277 121),Z2207,Z3488⟩,⟨Z470,Z1533,(R u63 Z2394 63),Z3721⟩,⟨Z648,Z1796,(R u56 Z2652 56),Z3921⟩,⟨Z936,(R u37 Z1960 37),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4008⟩⟩,⟨⟨(R Z193 u84 84),(R (R (R Z1363 u25 25) u28 28) u59 59),(R u101 Z2320 101),Z3524⟩,⟨Z520,(R u32 Z1561 32),(R Z2434 u127 127),Z3789⟩,⟨Z701,Z1825,(R u37 (R u21 Z2710 21) 37),Z3942⟩,⟨(R (R (R u20 Z1010 20) u24 24) u28 28),Z2016,Z3199,Z4048⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
