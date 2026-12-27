import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139653412798566) (lf 286725) (lf 286725)) (lf 12819226791) (lf 139103053652125) (lf 3162411)) (node (lf 96217938927759) (lf 8254890043) (lf 66527500738633) (lf 3391835)) (node (lf 122608365609119) (lf 125907571875973) (lf 13577312605488510992464) (lf 3506559)) (node (lf 1035923583015338118) (lf 1695823) (lf 1153060609606779068) (lf 2064419))) (node (node (lf 9463472261) (lf 3288670225) (lf 15504023779) (lf 3506487)) (node (lf 945853788618653843) (lf 139100906021045) (lf 1941739) (lf 3359079)) (node (lf 10805829777) (lf 44535120453701) (lf 1153054011597390000) (lf 10604478492)) (node (lf 101716168319113) (lf 1712209) (lf 9445881521099734106302) (lf 12080144436))) (node (node (lf 1122313) (lf 483379) (lf 1892455) (lf 3211591)) (node (lf 14564139157) (lf 8523341871) (lf 139104127590573) (lf 3342703)) (node (lf 55528088969221) (lf 972888033719779464) (lf 17114783975) (lf 1294371)) (node (lf 1532079) (lf 114912724066449) (lf 3252619) (lf 15436636262))) (node (node (lf 13490069641) (lf 103915996881045) (lf 1108012517094375590) (lf 3359055)) (node (lf 1286173) (lf 581699) (lf 140203907735783) (lf 3449251)) (node (lf 6641602578041397330052) (lf 5436448837) (lf 8523833435) (lf 548899)) (node (lf 12684992677) (lf 1794139) (lf 3178773) (lf 131954818023496)))) (node (node (node (node (lf 1204359) (lf 16644923512) (lf 1204359) (lf 1204359)) (lf 16040583343) (lf 140202699514015) (lf 3326251)) (node (lf 113811198828687) (lf 12685107355) (lf 66528037642281) (lf 3440993)) (node (lf 122608365592719) (lf 1026930679425286276) (lf 13577312605488242360368) (lf 9663963152)) (node (lf 26940786663433) (lf 5302181903) (lf 210015244730478) (lf 98967321215016))) (node (node (lf 11074117765) (lf 97318524493969) (lf 57731139018789) (lf 3309885)) (node (lf 3556941829) (lf 139100905971869) (lf 1941613) (lf 3506535)) (node (lf 319523) (lf 57729259986953) (lf 203417839222834) (lf 98966515908636)) (node (lf 792726454291169416) (lf 5436465169) (lf 9408965512754617893054) (lf 126455917625396))) (node (node (lf 1188989885118226436) (lf 837768498751226002) (lf 61029808365639) (lf 3375433)) (node (lf 118757994430600) (lf 139650796044462) (lf 1957999) (lf 3457393)) (node (lf 55528894275589) (lf 745549) (lf 3080313) (lf 15302115428)) (node (lf 1417261) (lf 1080978823360118928) (lf 3350935) (lf 16107044931))) (node (node (lf 9887652997286160605188) (lf 846776247694688404) (lf 66527500755045) (lf 3391829)) (node (lf 103914386186381) (lf 1728707) (lf 140203907735727) (lf 3187075)) (node (lf 3154452519) (lf 7315497029) (lf 17114833147) (lf 13423108168)) (node (lf 15906349229) (lf 14832853147) (lf 3178789) (lf 126459138850916)))) (node (node (node (node (lf 873787397950718084) (lf 17047576702) (lf 873787397950718084) (lf 873787397950718084)) (lf 26941189333009) (lf 23623073872) (lf 3391797)) (node (lf 79724190736521) (lf 1548349) (lf 108807751456828358694338600) (lf 3539297)) (node (lf 999903581619609742) (lf 6912811079) (lf 141303419347153) (lf 109960827043856)) (node (lf 10920940892388331929636) (lf 16040730831) (lf 1720444884832075838) (lf 125355600674856))) (node (node (lf 13221798021) (lf 132503030833321) (lf 13134550210374361710628) (lf 3440961)) (node (lf 99516339626131) (lf 1135011022429847708) (lf 13429734148749316948012) (lf 3342697)) (node (lf 1368227) (lf 12101532530700077023240) (lf 2023603) (lf 125354795368476)) (node (lf 385069) (lf 7583965257) (lf 141304224751857) (lf 136351522422836))) (node (node (lf 11342520455) (lf 29140480991253) (lf 13208337187768711561254) (lf 3490121)) (node (lf 972878685320413320) (lf 4094042145) (lf 69826572574799) (lf 3359091)) (node (lf 95119098552453) (lf 1695949) (lf 136905775325369) (lf 16107421808)) (node (lf 4094009381) (lf 22817767492) (lf 3383707) (lf 2064451))) (node (node (lf 112710479126669) (lf 170428463464486) (lf 62129454243913) (lf 3539285)) (node (lf 121508719763613) (lf 6778593349) (lf 131407143362735) (lf 3309947)) (node (lf 10847144907794660253730) (lf 14832771277) (lf 17114816699) (lf 15436374118)) (node (lf 4228259887) (lf 761947) (lf 3309863) (lf 136354743648356)))) (node (node (node (node (lf 4630585349) (lf 16913465464) (lf 4630585349) (lf 4630585349)) (lf 26941055115281) (lf 193520221159456) (lf 3359031)) (node (lf 7674638256168252850312) (lf 4094074909) (lf 893035) (lf 3391845)) (node (lf 270365) (lf 127007083520135) (lf 1153054011731837104) (lf 131951059927056)) (node (lf 97318121824421) (lf 13893165199) (lf 141304358887615) (lf 131952670539816))) (node (node (lf 11208351879) (lf 1080961229026328720) (lf 129757741858980) (lf 3178821)) (node (lf 99516339626117) (lf 516143) (lf 139104396091597) (lf 3211631)) (node (lf 29140078370853) (lf 119311039013061) (lf 1859763) (lf 131951865233436)) (node (lf 483363) (lf 101553901283135817486237712) (lf 3162371) (lf 13423370312))) (node (node (lf 110510650499205) (lf 1387137825643986964) (lf 131407143297191) (lf 3244363)) (node (lf 102815008792731) (lf 1441185969645944864) (lf 69826438094895) (lf 3252619)) (node (lf 125905424130181) (lf 1794255) (lf 1153058410315055288) (lf 11274616867)) (node (lf 90673421238059478307602444) (lf 186923151294484) (lf 3178765) (lf 125357748158536))) (node (node (lf 918828891648401540) (lf 16711622825) (lf 57731273269289) (lf 3473751)) (node (lf 8117288054694580748428) (lf 6778560517) (lf 1974385) (lf 3383707)) (node (lf 127005338427527) (lf 13758931085) (lf 141304224653501) (lf 16107044899)) (node (lf 11879702695) (lf 761885) (lf 3424553) (lf 15772467302))))) (node (node (node (node (node (lf 141841429446660) (lf 16107044971) (lf 141841429446660) (lf 141841429446660)) (lf 11745419407) (lf 138553297944780) (lf 3195179)) (node (lf 113810124972175) (lf 8254906427) (lf 66527500738601) (lf 3318163)) (node (lf 105014032031887) (lf 125907840311429) (lf 13577312605488510992432) (lf 3539327)) (node (lf 1384489) (lf 5436465223) (lf 1139548160517701820) (lf 2064547))) (node (node (lf 10000343173) (lf 7583703081) (lf 8634112179769926238370) (lf 3522871)) (node (lf 1220629) (lf 139100906021021) (lf 1958123) (lf 3408231)) (node (lf 10805813393) (lf 57729259987013) (lf 1007715) (lf 10469269532)) (node (lf 101716705222793) (lf 5436465225) (lf 9445881521099733975230) (lf 13087703092))) (node (node (lf 40134925950981) (lf 12550840499) (lf 61029942616135) (lf 3227975)) (node (lf 14564139169) (lf 140200551866527) (lf 8855504637150434525356) (lf 3375473)) (node (lf 29140078338053) (lf 972891882211819656) (lf 2039929) (lf 11275583528)) (node (lf 1925295) (lf 132505178546321) (lf 3260675) (lf 876611))) (node (node (lf 110512261177481) (lf 846777897163571364) (lf 1108016365720617126) (lf 3244369)) (node (lf 33537319477269) (lf 811075) (lf 132507192058063) (lf 3473785)) (node (lf 8412490009117514285188) (lf 6241787981) (lf 8523833403) (lf 1597475)) (node (lf 11611185293) (lf 8255152219) (lf 3162395) (lf 136352864600136)))) (node (node (node (node (lf 1597575) (lf 2064491) (lf 1597575) (lf 1597575)) (lf 16040452239) (lf 139652943790286) (lf 3391789)) (node (lf 927837190414786694) (lf 12819325083) (lf 62129453998121) (lf 3473761)) (node (lf 855771900802187406) (lf 1026932878448541828) (lf 13577312604388730732592) (lf 92368640737296)) (node (lf 57727649128487) (lf 12322920481182758518798) (lf 1720444884832075838) (lf 11274838056))) (node (node (lf 13221601413) (lf 132503030849705) (lf 59930162274341) (lf 3350935)) (node (lf 1243022086335799300) (lf 139100905906333) (lf 62129722662989) (lf 3539303)) (node (lf 417827) (lf 57729796874309) (lf 2056439) (lf 10469531676)) (node (lf 828755251310133384) (lf 5436448841) (lf 141304359002361) (lf 12080472116))) (node (node (lf 1188989886728839172) (lf 1482805) (lf 61029808136231) (lf 3408201)) (node (lf 118759605141652) (lf 4228358193) (lf 69826572574823) (lf 3482023)) (node (lf 88255274378863047984037892) (lf 745551) (lf 25233924200) (lf 15436333158)) (node (lf 3288703013) (lf 14698569875) (lf 3416479) (lf 16107724912))) (node (node (lf 9887797112474236461060) (lf 846777897163456660) (lf 57731273498697) (lf 3424597)) (node (lf 121506572230797) (lf 1859779) (lf 132507191861423) (lf 3219847)) (node (lf 56628003282983) (lf 7315628109) (lf 16980599003) (lf 15301640227)) (node (lf 15906218125) (lf 14967070875) (lf 3227941) (lf 15301697636)))) (node (node (node (node (lf 1089541) (lf 136355548954736) (lf 1089541) (lf 1089541)) (lf 62125695688745) (lf 193520221159456) (lf 3473717)) (node (lf 6493974569610265067656) (lf 4094124085) (lf 108807751488355205487591464) (lf 3309923)) (node (lf 999903581552459918) (lf 6912860231) (lf 141303419347121) (lf 125353990062096)) (node (lf 10920940888539839889416) (lf 14027448463) (lf 141304358985967) (lf 126455112319016))) (node (node (lf 7231862348606289805445) (lf 132503030800529) (lf 13134568224772871192612) (lf 3506497)) (node (lf 10537312389) (lf 1564735) (lf 13429720636300764741676) (lf 3178861)) (node (lf 1466531) (lf 12101532530700077006856) (lf 2056419) (lf 126454307012636)) (node (lf 368675) (lf 5436416017) (lf 141304291885304) (lf 16912908340))) (node (node (lf 13490004103) (lf 33538661720085) (lf 13208364209916567142438) (lf 3539273)) (node (lf 155035032059931) (lf 1441185969645944864) (lf 69826572574767) (lf 3391859)) (node (lf 125905692598437) (lf 1794253) (lf 141303956054201) (lf 16644292728)) (node (lf 3020201997) (lf 186923151294484) (lf 3178761) (lf 2064579))) (node (node (lf 95118293049477) (lf 12416622761) (lf 62129454243881) (lf 3359063)) (node (lf 121508719730837) (lf 4899512325) (lf 140203773255855) (lf 3342715)) (node (lf 96218610196615) (lf 15906513101) (lf 139105067180253) (lf 876579)) (node (lf 7449485359) (lf 6241869853) (lf 3326247) (lf 16913301604)))) (node (node (node (node (lf 2483200005) (lf 139654620758136) (lf 2483200005) (lf 2483200005)) (lf 62125695672361) (lf 1859683) (lf 3408183)) (node (lf 7674638256168252833928) (lf 4094009373) (lf 909419) (lf 3457381)) (node (lf 270353) (lf 927851487757353094) (lf 1085498367919390896) (lf 136349106503696)) (node (lf 92919941079177) (lf 16040845519) (lf 141304358756543) (lf 136350717116456))) (node (node (lf 13355835527) (lf 1466419) (lf 125909249589412) (lf 3227973)) (node (lf 14563942549) (lf 1040447) (lf 139104396091565) (lf 3244399)) (node (lf 55528357437477) (lf 119310502109321) (lf 1126035161941164210) (lf 136349911810076)) (node (lf 10994736881380318609442) (lf 132505178595529) (lf 3187075) (lf 15301640259))) (node (node (lf 11342520453) (lf 1387141674136010772) (lf 1108016365720846534) (lf 3293515)) (node (lf 120407194837147) (lf 175926021586976) (lf 110620845065368920025317422) (lf 3375481)) (node (lf 99517413499013) (lf 1925327) (lf 136905708208312) (lf 11275624488)) (node (lf 11879686309) (lf 2801734) (lf 3244301) (lf 126457259802696))) (node (node (lf 918828892453707908) (lf 136351858458792) (lf 66528037642341) (lf 3490135)) (node (lf 8117414157133615939732) (lf 97926681079912863791333380) (lf 62129856946257) (lf 3408255)) (node (lf 783718705347707014) (lf 15906611405) (lf 139104127525053) (lf 16107462768)) (node (lf 12819243183) (lf 6241755165) (lf 3457321) (lf 131956831289446))))) (node (node (node (node (node (lf 1106053) (lf 16108052592) (lf 1106053) (lf 1106053)) (lf 16040452263) (lf 121510666272924) (lf 3244331)) (node (lf 96217938911367) (lf 94905178124558541550665754) (lf 57731139051561) (lf 3375457)) (node (lf 122606218076303) (lf 1026932878649893058) (lf 111225344864161882050265136) (lf 85771570872336)) (node (lf 26940786663461) (lf 7449747535) (lf 1153060608667254972) (lf 17046683683))) (node (node (lf 11074084997) (lf 62125695639569) (lf 1876069) (lf 3359035)) (node (lf 1946329093) (lf 103915996946589) (lf 1925347) (lf 3424615)) (node (lf 1335331) (lf 40136939708425) (lf 1007667) (lf 10940022812)) (node (lf 6789194545579406164104) (lf 62127843434569) (lf 9445881521099197104318) (lf 109963242962996))) (node (node (lf 40134926016521) (lf 12148170899) (lf 61029942616103) (lf 3293511)) (node (lf 14564139145) (lf 140200551768223) (lf 9298240007368015970476) (lf 3408241)) (node (lf 55528894341157) (lf 972891882211803272) (lf 25233924200) (lf 12080889908)) (node (lf 1925307) (lf 1080978823360118984) (lf 3293443) (lf 1925187))) (node (node (lf 13490266249) (lf 846777897163571348) (lf 9076870067985174806694) (lf 3342673)) (node (lf 85837127663781805736230924) (lf 1614019) (lf 132507192058031) (lf 3506553)) (node (lf 8412526040113556504708) (lf 7315529805) (lf 8255135803) (lf 1597603)) (node (lf 15906218149) (lf 1558312547454246938) (lf 3244315) (lf 16913072200)))) (node (node (node (node (lf 1335443) (lf 2064619) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 122610177917086) (lf 3457325)) (node (lf 82209907429028706310520840) (lf 12550824091) (lf 66527500509225) (lf 3490145)) (node (lf 999887088878043278) (lf 1630279) (lf 141303419363565) (lf 98965710602256)) (node (lf 57727649128485) (lf 14027448519) (lf 210015244730430) (lf 13087604776))) (node (node (lf 11074183301) (lf 132503030849681) (lf 13134568226422340206660) (lf 3375425)) (node (lf 10537312403) (lf 851282596235411612) (lf 62129722662957) (lf 3178857)) (node (lf 811043) (lf 12101532530700077023300) (lf 2023651) (lf 13087506460)) (node (lf 828759099802173576) (lf 62127843418185) (lf 141304359002353) (lf 15772057652))) (node (node (lf 9731907719) (lf 33538661834789) (lf 13208364209916567371846) (lf 3424585)) (node (lf 118759605043336) (lf 4228358177) (lf 62129856897103) (lf 3506545)) (node (lf 88255274414894044026257412) (lf 876623) (lf 25233924200) (lf 1294443)) (node (lf 4094042157) (lf 119860928987282) (lf 3514795) (lf 16643981379))) (node (node (lf 86321394720901) (lf 417831) (lf 57731273498665) (lf 3473749)) (node (lf 121508719730843) (lf 1613893) (lf 140203773452495) (lf 3244411)) (node (lf 6912548903) (lf 100344827939109294114897932) (lf 16980598971) (lf 15302156388)) (node (lf 1433647) (lf 9224371956933029675162) (lf 3309861) (lf 15772450916)))) (node (node (node (node (lf 1409359877) (lf 16913399920) (lf 1409359877) (lf 1409359877)) (lf 7583703087) (lf 23623073824) (lf 3506485)) (node (lf 7674566190327676371080) (lf 4094124061) (lf 108807751488355205353373736) (lf 3342691)) (node (lf 1318945) (lf 12027736546106405347394) (lf 141303419117745) (lf 126453501706256)) (node (lf 10920940892388331929608) (lf 14966972615) (lf 141304358985919) (lf 11275165736))) (node (node (lf 11208302727) (lf 797232803100295312) (lf 13134568226422339960868) (lf 3522881)) (node (lf 12147990677) (lf 516155) (lf 139104396091621) (lf 3309933)) (node (lf 1859747) (lf 114912455614661) (lf 2056371) (lf 10469859356)) (node (lf 483373) (lf 62127843385361) (lf 141304291885296) (lf 139650057355316))) (node (node (lf 110512261111943) (lf 1387141674136125476) (lf 13208364209366475784230) (lf 3162443)) (node (lf 155037179543579) (lf 175926021685296) (lf 69826438291535) (lf 3473779)) (node (lf 99517145063557) (lf 1925325) (lf 140754200477912) (lf 2064542)) (node (lf 7315234853) (lf 22817767444) (lf 3211529) (lf 17046683715))) (node (node (lf 112710479093893) (lf 136901614280873) (lf 66527500755017) (lf 3408215)) (node (lf 121508719730829) (lf 6778626117) (lf 8855513644349823500462) (lf 3416479)) (node (lf 127005338443943) (lf 14832738501) (lf 139105067180221) (lf 1925155)) (node (lf 7449468967) (lf 6241869853) (lf 3375401) (lf 139653278580836)))) (node (node (node (node (lf 4630683653) (lf 17047715966) (lf 4630683653) (lf 4630683653)) (lf 3288702993) (lf 6913040483) (lf 3424567)) (node (lf 10403094675) (lf 11658617006051033448476) (lf 876643) (lf 3506533)) (node (lf 10805829789) (lf 1035941177349128326) (lf 9445818464107209818288) (lf 16912613392)) (node (lf 101716705222823) (lf 16040714383) (lf 140203773386943) (lf 16912810024))) (node (node (lf 13356032135) (lf 434227) (lf 1062975421309026468) (lf 3342661)) (node (lf 12416360585) (lf 8523341871) (lf 132507057627309) (lf 3285391)) (node (lf 29139809902597) (lf 972891882211819716) (lf 17114800375) (lf 16912711708)) (node (lf 1433773) (lf 114912858284177) (lf 3195139) (lf 15302418532))) (node (node (lf 13490004101) (lf 99517816152213) (lf 1108016365720846502) (lf 3342667)) (node (lf 120409073901723) (lf 175925887369248) (lf 110621361578709332567638062) (lf 3408249)) (node (lf 125906229502117) (lf 1925339) (lf 140754200232120) (lf 12080021539)) (node (lf 12685025453) (lf 16711885001) (lf 3244303) (lf 13422649416))) (node (node (lf 148439304617999) (lf 1531963) (lf 62129454227529) (lf 3539287)) (node (lf 8117414157133615939724) (lf 125907840344261) (lf 62129856946225) (lf 3441023)) (node (lf 1035923583082487970) (lf 15906480269) (lf 1153060609606910172) (lf 16643981347)) (node (lf 11879702671) (lf 6241755165) (lf 3506473) (lf 136354877866086))))) (node (node (node (node (node (lf 1597573) (lf 16643981419) (lf 1597573) (lf 1597573)) (lf 12819226767) (lf 140202699612319) (lf 3309867)) (node (lf 113810124955783) (lf 12819341499) (lf 66528037642313) (lf 3408225)) (node (lf 122608365592731) (lf 918844288368394372) (lf 13577312605488510795824) (lf 10604380176)) (node (lf 22542605918217) (lf 7449731143) (lf 2089087) (lf 17046986878))) (node (node (lf 13221568645) (lf 7583703057) (lf 55531981545509) (lf 3391803)) (node (lf 3557007381) (lf 139100905971885) (lf 2056427) (lf 3457383)) (node (lf 303139) (lf 57729796874311) (lf 811059) (lf 92369446043676)) (node (lf 828759099802173604) (lf 7583965263) (lf 9445881518900173848766) (lf 125356405981236))) (node (node (lf 1188972292932182020) (lf 12550824083) (lf 57731273252903) (lf 3342663)) (node (lf 101165808386184) (lf 105015844126878) (lf 9298226494919463764140) (lf 3441009)) (node (lf 55528357404677) (lf 647245) (lf 25233924200) (lf 13423067208)) (node (lf 1053944579064430754) (lf 941365585509941392) (lf 3326211) (lf 1925315))) (node (node (lf 15944059559941) (lf 828761849185206420) (lf 62129454243941) (lf 3375445)) (node (lf 86322065875085) (lf 1630403) (lf 140203907735759) (lf 3539321)) (node (lf 1368103) (lf 6241755205) (lf 13946306040904549089338) (lf 13422362659)) (node (lf 12684992653) (lf 14967087323) (lf 3440925) (lf 139651399532616)))) (node (node (node (node (lf 1597587) (lf 17046683755) (lf 1597587) (lf 1597587)) (lf 3288719401) (lf 6241787937) (lf 3375413)) (node (lf 82209907429036952849072136) (lf 9224227824150620029082) (lf 108807751488355205487820872) (lf 3514795)) (node (lf 999903581619609754) (lf 5302198343) (lf 141303419363537) (lf 9664225296)) (node (lf 10920688686960707141640) (lf 14966989007) (lf 210015244632126) (lf 109962437656616))) (node (node (lf 13221666949) (lf 97318390276241) (lf 13134568226422340206628) (lf 3408193)) (node (lf 12147925139) (lf 1135011022429913260) (lf 62129722466349) (lf 3211625)) (node (lf 1351843) (lf 12101532526851584983048) (lf 2023635) (lf 109961632350236)) (node (lf 828759099802157192) (lf 7583965261) (lf 141304358969585) (lf 131953475846196))) (node (node (lf 110510650499207) (lf 33538661834773) (lf 13208364209916567371814) (lf 3457353)) (node (lf 118759605141640) (lf 4228259873) (lf 62129856897071) (lf 3539313)) (node (lf 99517413531813) (lf 12175328519692063703106) (lf 141303956299993) (lf 1925278)) (node (lf 7315267629) (lf 6241689621) (lf 3547567) (lf 16644595832))) (node (node (lf 95118293082253) (lf 516135) (lf 66528037642343) (lf 3490133)) (node (lf 88521223348365) (lf 5167980613) (lf 140203773452463) (lf 3277179)) (node (lf 6912598055) (lf 14027432133) (lf 17114816731) (lf 15435874339)) (node (lf 3288719399) (lf 1810525) (lf 3211559) (lf 131956697071716)))) (node (node (node (node (lf 2483101701) (lf 139654083887216) (lf 2483101701) (lf 2483101701)) (lf 3288703017) (lf 23622975520) (lf 3522869)) (node (lf 7674638247921714299016) (lf 4094074925) (lf 1925227) (lf 3375461)) (node (lf 2214830097) (lf 127007486189767) (lf 1153054011731837136) (lf 15771762704)) (node (lf 10920940892388331913224) (lf 16040714439) (lf 141304358887647) (lf 15771959336))) (node (node (lf 13355786375) (lf 1080961229026328744) (lf 129757741859012) (lf 3547567)) (node (lf 12147925125) (lf 8523341883) (lf 132507057823917) (lf 3342701)) (node (lf 1351717) (lf 119311039013063) (lf 1859795) (lf 15771861020)) (node (lf 385059) (lf 7583965201) (lf 141304291852528) (lf 13422362691))) (node (node (lf 9731907717) (lf 1387141674136125460) (lf 127008828350631) (lf 3195211)) (node (lf 87421711769747) (lf 175926021685280) (lf 69826438291503) (lf 3539315)) (node (lf 125906229469349) (lf 1695939) (lf 140754200477880) (lf 17046945918)) (node (lf 7315365933) (lf 22817570836) (lf 3326217) (lf 17047249022))) (node (node (lf 112711552966797) (lf 16711622837) (lf 66527500754985) (lf 3424599)) (node (lf 6936696433977169445004) (lf 5167947781) (lf 9372026984762365821102) (lf 3359103)) (node (lf 127004935774343) (lf 15906480325) (lf 141304224653533) (lf 1925283)) (node (lf 7449600047) (lf 761933) (lf 3408169) (lf 15435915366)))) (node (node (node (lf 4630814725) (lf 7583703085) (lf 106993846205060452603936802) (lf 3473719)) (node (lf 12013756563) (lf 103916399665309) (lf 1007723) (lf 3539301)) (node (lf 88521357631633) (lf 1646665) (lf 1153054011731607728) (lf 139647641436176)) (node (lf 97318121824393) (lf 8781650092566125265038) (lf 9445881521099734106334) (lf 139649252048936))) (node (node (lf 891803995215036551) (lf 3959857203) (lf 129757741613220) (lf 3162439)) (node (lf 14563844233) (lf 8523341883) (lf 139104127590605) (lf 3309935)) (node (lf 55528894308389) (lf 936859236700815496) (lf 16712130791) (lf 139648446742556)) (node (lf 1925293) (lf 132505178579145) (lf 3227907) (lf 15435874371))) (node (node (lf 11342585993) (lf 103916265447589) (lf 1071983720075411622) (lf 3391821)) (node (lf 981886983818403986) (lf 565315) (lf 110621361574202983892762670) (lf 3424633)) (node (lf 125906229436549) (lf 1053962173398220994) (lf 2056315) (lf 12080930868)) (node (lf 15906250925) (lf 16644776136) (lf 3522833) (lf 15772221512))) (node (node (lf 87420906365063) (lf 4228358203) (lf 62129454227497) (lf 3359067)) (node (lf 8117414157133615890572) (lf 112713432342661) (lf 62129722499121) (lf 3473791)) (node (lf 8486285992611741450374) (lf 8707854109071898083468) (lf 1153060609606910140) (lf 16644333688)) (node (lf 16040468655) (lf 139103053766813) (lf 3522857) (lf 16913317990))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6a2b3c49f0acd 0xc4c1ed481f8622 0x208e37086889043 0x2e605c815504d5) (w 0x209605980b502c1 0x209e0f081e301ed 0x20a6029805d0021 0x1b1434cc6f50d31)) (q (w 0x20b637c86729057 0x1be430c482f8c92 0xb040b482709063 0x17a4302814b0376) (w 0x16e42df85bb0b82 0x14e422e48338006 0x132c2c548358a62 0x20e62b4857c906f))) (q (q (w 0x20ee05780b70021 0x3da41ec6f90ded 0x20e241fc0d70162 0x1ec43d987b50b56) (w 0x1ecc25a87a69073 0x14ac2be48418f5e 0x211637c86669087 0x21261ed88478ce6)) (q (w 0x1602425c6f50c5d 0x1be4342484d8ad2 0x105c428c6f7109f 0x211e42383d690a7) (w 0x1b462e886d10a51 0x215613982770f35 0x215e35386cb0cf1 0x1a1c42cc6f50cd1)))) (q (q (q (w 0x213e427867290b7 0x213c1ed485d8826 0x1a36347868c90bf 0x218e20b88618c66) (w 0x212c30842d985b2 0x179c370866a90cb 0x104a072c0e507b2 0x9e43d843d990b6)) (q (w 0x15fa2f3c8550f12 0x1fb40e3466b8ad2 0x219e097814f02ae 0xfa434c2bb0b19) (w 0x1be4316486b82ee 0x21be418862c90db 0x42a438c2db04e2 0x14c41324873823a))) (q (q (w 0x1e941ee87b090eb 0x21e608e810c90ef 0x96243dc61904e1 0x12a42c1487d847a) (w 0x1be4361487f87de 0x1612441c6a11103 0x1a0c32d4885896a 0x221e0dd834f0c0e)) (q (w 0xf6a444c24504c9 0xa442c0488b8712 0x1822447c3ef111b 0x1b72304c1bb0b92) (w 0x1524448c6110dea 0x149c218489390fa 0x225e1548580912b 0x1d0a44cc11d0191))))) (q (q (q (q (w 0x218416d489b823a 0xd041b78342913b 0x228637a8610913f 0x1f3e3bf87cf0021) (w 0x228e20084b90b09 0x2296337868f0c29 0x22a61eb88a784b2 0x1b2c33648ab847a)) (q (w 0x10c41eb88ad8d36 0x21b643686f6915f 0x19ba458c86505b9 0x16ac2ab48b38d1e) (w 0x9d42ab48b58a7a 0x4bc09881aa916f 0x22ee25485849173 0x1b7e31886e10dbd))) (q (q (w 0x216436e48bd8a8e 0x23062a483d7117f 0x1632461c6f90d41 0xfbc2c048c58ac2) (w 0x181e30381ba918f 0x6b2440c8810ded 0x21bc16b48c982ee 0x88c458825a9197)) (q (w 0x219412b48b1827e 0x233e03080c8919b 0x442468c061019d 0x131c28d48d38242) (w 0x235615d8270898f 0x235e05980ad0021 0x232e15d88cb04e1 0x184630886f50bed)))) (q (q (q (w 0x11fc12a88d98322 0x34246dc13f0446 0x1b8431848dd8166 0xddc26248df8bf2) (w 0xe541f5840a91c3 0xb721f5c1110216 0x4dc0c848cd919a 0x173433d83da91c7)) (q (w 0x9c4472c6210b9b 0x1b8433b48e78576 0x23a61ed86fd0cef 0x239c29288eb90d2) (w 0x23b614c82dc91cf 0x1a24326c6e10c99 0x105c478c33111df 0x23d62b4859e91e7))) (q (q (w 0x187637e86e10c39 0x16fa47bc58d04e2 0x23e600186050db2 0x10dc21d81e50989) (w 0x77c0f281ae91f7 0xa9c0e344c5898a 0x174433983da91fb 0x240637085f891ff)) (q (w 0xa8447e49038d8e 0x241611e825491fb 0x1062483c6d90cb1 0x1bd432549098236) (w 0x2436196890b8cd2 0x10e2487c4bf086d 0x8f41384911897e 0xa8c15581c69227)))))) (q (q (q (q (q (w 0x245e09f8430922b 0x444086828b0591 0x171e2e485c68517 0x10ec0ef851311c1) (w 0x9d40ab8439035e 0x172c33483d083bf 0x238634684108b93 0xf4448cc2ed086d)) (q (w 0x19ee347867a9237 0x2c4444491d8c42 0x222605c80110163 0x64248fc30d11cd) (w 0x248e23f8921827e 0xf52492c2bb1225 0x10c2493c3f9014e 0xb5a494c13f090a))) (q (q (w 0x1052495c41510c2 0x216c20a492d90be 0x219643282d6925f 0x14641c684bd06bd) (w 0x5ea498c2e70a3e 0x71a499c1f9033a 0x1a3c32845718ae2 0xcc449ac5fd0ca3)) (q (w 0x88c24583b1032a 0x24e61db8416926f 0x106249dc2f107a1 0x16fc001493d8742) (w 0x174443d45bf8b82 0x174642483d48b83 0xf521e3c3c70a2d 0xe8428b487b8cd2)))) (q (q (q (w 0x250606c810e927f 0x250e3d282f10f4d 0x17e24a2c6090d81 0x208e20c85f99046) (w 0x188a2ffc5cf0bfd 0x251e13886238b9e 0x71a4a4c2450021 0x173c30b494b82ea)) (q (w 0xbe417987d88b9f 0x23e647c81ba8c2f 0x10ec0138377060d 0x25360ab81df0872) (w 0x253e09b82ed0875 0x1fba302c6050375 0x19641a74951890a 0xa9414f81c68cb3))) (q (q (w 0x9940aa8948853f 0x1b2c364494984d6 0x142c4a9c68b0d93 0x23bc19649558832) (w 0xec4178847d0832 0xbc423e832c92af 0x1fcc2d587f492b3 0x16ac2d7881492b7)) (q (w 0x20742d8881692bb 0x36c1f6495f92ba 0x71a1f6c56f080e 0x1a64325456f845e) (w 0x248e111892292c3 0x17da4b1c6510659 0x78413249658d32 0x255e1fc895692cf))))) (q (q (q (q (w 0x9224b4c6cb0c9d 0x242c1eb409f813e 0x25ae26084389217 0x16324b6c2ed07ad) (w 0xfdc1e8496f8a4a 0x16ec2dc800292e3 0x16ee13a88888b73 0x17422e5c5cb10f5)) (q (w 0xfe41ea487b87f2 0x183a4b9c73d1113 0x1b2c2fd4975905a 0x25de18683da8bf7) (w 0x15c24bcc3f90829 0xf2c29d4571894e 0x25ee17683d08797 0x1ed2497c92f07a9))) (q (q (w 0x239c39f497d91ce 0x26062b485a092ff 0x19a2499c1311265 0x249c425c2dd1096) (w 0x249c39f49838532 0x136c15b8944930b 0x25162c4858d03ee 0x5d413a88fd1291)) (q (w 0x4c40bd49498262 0x16d40af84c6930f 0x14d412285a90022 0x131e2ab826504d6) (w 0x4c40ba829f0b75 0x9c415983ea8b77 0x178e37485e29313 0x2824c5c84f082d)))) (q (q (q (w 0x218420c498d81ae 0x1ecc2d5897c931f 0xc340b382771323 0xc340b389909327) (w 0x265608a84169323 0x1c7c04c81210ead 0x265e49b8041008a 0x239c4af87e70f3e)) (q (w 0x261c0fc85ab07ba 0xd6c18681671292 0xf7418d8399071a 0x4c441d853f0ab6) (w 0x2624a4c2e7007a 0x114158871d0246 0x80449b84c70082 0x1e740de81c103f2))) (q (q (w 0x4c441d816702f6 0x1fcc08c8956898f 0x131c2dd894d0e7a 0xf4173830d0a7e) (w 0x131e3f2845908ae 0x59c26388e712bd 0xe644c88949061a 0xd6c1a88395071a)) (q (w 0x264c2ad83dd0636 0x131e01e82e70a7e 0x1ecc1ca88f512f9 0x155c1ee82770636) (w 0x14fc0b384c70aaa 0x116401e82e7061a 0x16ee053887a898f 0x256241dc3f91259))))))) (q (q (q (q (q (q (w 0xfe439e49498c92 0x1a3c34e8434929b 0x1b2c33c83da92af 0x15c04a464f8c9e) (w 0x26461e6853a92fb 0x1cf24c9c045126d 0xf742ad4999823a 0x267637c85f49337)) (q (w 0x59c47346198c32 0x16c428f499f861a 0x8f44c487569343 0x268e14587569313) (w 0x26964bf811d0ead 0x23b24d3c66f124e 0x47438f897f044e 0x1a3c31987570242))) (q (q (w 0x5d44d18115134e 0x18ce263830d02ce 0x5ec3cf81f9132d 0x16ac4af87e70c66) (w 0xe54186813102ce 0xb9c18d8399071a 0x264c38f4633807a 0x1e7c4d08099102e)) (q (w 0x24cc3f380c3018a 0x155c47a855504f2 0xe341cc899f0c66 0x14fc0b3831b072a) (w 0x116401e82e7061a 0xc34472898888b3 0x4544c189a48c67 0x257c3cf82230c66)))) (q (q (q (w 0x5ec101891f061a 0x9e42d5803d0262 0x14fc1ee85550ab6 0x11660b384c708b2) (w 0x42a319c11d0ea9 0x3243aa882901ae 0x4c4173803d11ae 0x10404c871c8d1f)) (q (w 0xc6c49b8993071a 0x80c100868f0fca 0x9e4499817b0f3a 0xc3409881670ab6) (w 0x267c4af803d05ce 0x2642347c4590a7e 0x36404f80d70b2a 0xe643aa88790222))) (q (q (w 0xf7418d8359072a 0xf417381310d1e 0x115c4cf881d0496 0x18cc22c84c70a7e) (w 0xf64493435988b2 0x1f941d8845787f2 0x88c4c145958e7a 0xf742ad82790f3a)) (q (w 0x1cf408c895f0b2a 0x131c22c899f06b2 0x4443aa43598a7e 0xc6c1018201072a) (w 0x9e41ee80c302f6 0x11641ac85570aaa 0xf4173853f0262 0xf7413c855c82f7))))) (q (q (q (q (w 0x116609080ce86b3 0x28c1ea44c780c2 0x1a3e43282548b2b 0x31a414c84f0821) (w 0x1b44be484f8082 0xa2614482ae90cb 0xf7413c806501a1 0xabe11082dc81a3)) (q (w 0x140a46bc2770ab5 0x1552476c5891102 0x17fc0c8491f8a7e 0x25fe37c869692fb) (w 0x260e12c8527085d 0x164622685230b21 0x16224c4c0810131 0x25fc37b49918996))) (q (q (w 0x264e440850892ff 0x11824cbc6e10df9 0x3fa4cfc53f0842 0xbc41eb49a380de) (w 0x19ce4ce8672934b 0x13da4d3c6f50d45 0x135c44349a9872e 0x20bc19749ab89aa)) (q (w 0x26be3618508935b 0x140a4d8c035019d 0x22b4216482b9056 0x26d6254857e9367) (w 0x1bda4cbc9970d49 0x1b2c35346f7908a 0x19a64d386688d4f 0x211618f894307ad)))) (q (q (q (w 0x19ba350c99d0d41 0x1b2c34d466f92ae 0x33c01180ca8d37 0x267629f855a92af) (w 0x9924d3c0b504d5 0xfbc05185810a6a 0x10d24dbc3d107ae 0x99409b8535136a)) (q (w 0x36414749b584d6 0x8c012826a9373 0x26ee06c80fa8047 0x22fe2a288bf07a9) (w 0x26f624684770fb5 0x20324dfc4b50afd 0xdc23049c18afe 0x271629c82629387))) (q (q (w 0xcca4e3c54108c1 0x14e413343b5876a 0x171e2e380029393 0x272e24484830fdd) (w 0x2624e6c0810221 0x21b42c749cf80fe 0x274e20e844e93a3 0xcba4b3c96704cd)) (q (w 0x88438c49d59216 0x18dc31a49d78446 0x276601480fe8c6b 0xc444edc41d08a1) (w 0xe7e041839e93bb 0x277e38e82251029 0x278601a80390125 0x1a924f1c9970b1d)))))) (q (q (q (q (q (w 0x19bc1e846a58dc2 0x152436f82da8cdf 0xd3c483863a8dc3 0x12243f0463b85f6) (w 0xb0c2d14907891a 0x169a4f2c571038e 0x1fca2d2c5a50a56 0x58a2d3c7e505e2)) (q (w 0x279e097802903c6 0x9220bec13102f9 0xb9c18e42498266 0x13d625184f4863b) (w 0xc6a211c2eb0845 0xb94182431b85ce 0xba617483cc860b 0xc1a185c2e50615))) (q (q (w 0xb94184430785ca 0x60609881808613 0x13da0bfc13102fd 0x128426143cd8946) (w 0x58e09781628987 0x5920b0c12f02c1 0xa3404f4165825e 0xa3625189a8813f)) (q (w 0x12c2259c4990965 0x4a40b844b18932 0x13de097882482e3 0xc5217dc2df05f5) (w 0x126c26e431585c2 0x137e24d84de89bb 0x107a26dc49b09b5 0x49c0a5441f893a)))) (q (q (q (w 0x536093814c8297 0x2192412c0551191 0x11ac4ee48658246 0x24c60df89309193) (w 0x26aa262c4a10989 0x49c41949a98936 0x17162e280029067 0xa2dec5bd0005)) (q (w 0x18040dd40038b86 0x6ee30181ba8b87 0x762300c60b03b1 0x189414241d98c1a) (w 0xa1631382848c07 0xd3a305c655069d 0x196c1a7460d8cae 0xd3e32e834e8c4b))) (q (q (w 0xe2a1b6c65f06d9 0x19fc1f2438b8cc2 0xf9634083e48c4f 0x107a32ac695083d) (w 0x1b4c294441f8d26 0x196e36b85288caf 0x159a294c6d50a51 0x1bcc2b3465d8dde)) (q (w 0x198637885668cbf 0x180a2b3c6ed0acd 0x1be41c546038df2 0x189e37c86268717) (w 0xa12300c6f50c01 0x1bd41b642858dea 0xf9637a83e486db 0x76232bc6f50cad))))) (q (q (q (q (w 0x18dc2ef41d98d96 0x18de374863e8bbf 0x182a2e1c6e90b85 0x1bac2de460b8dd2) (w 0x6ee37581ba8b7b 0x17aa306c6eb0c19 0x1b6432145eb8db2 0xe35e80028c7f)) (q (w 0x1712321c6830c89 0x1a0c31245c58d06 0x17ce31585f28c4b 0x422ebc62b0bad) (w 0xd5c008462b8f8e 0xb96172801086af 0x42322c7630021 0xbac00842e785ce))) (q (q (w 0x19fe3c6801085d7 0x42340c7bd0021 0x1f4c00846838f72 0x1a563eb80108d27) (w 0x4235ec7cb0021 0x1e8c00846cb8f82 0x4639680108da7 0xd7a007c00f06bd)) (q (w 0x1c1af46d58eca 0x2e005835e800f 0x18aa1afc7770da9 0x4d4211462b8eee) (w 0x27e099809e8847 0xbaa322c1250c89 0x4b432a42eb826a 0x107e096841e8cab)))) (q (q (q (w 0x1a0233fc75b0cfd 0x1da434146818eda 0x1a4e3c186928d07 0x1af234ac7870d29) (w 0x1dc436546bd8ef6 0x1b4e3af86d28d97 0x260a008c7250021 0x22f416e46d5827e)) (q (w 0x4fc44a82548daf 0x1ba611f88f88db3 0x1bae12d8257027a 0x99c4b3802502c5) (w 0x228434c86d8804b 0x2c00787ce8db3 0x1602376c809000e 0x592377c4c303d2))) (q (q (w 0x5dc41281ab03b6 0x151c44882568de3 0x9141334547847a 0xa6436b46f382ae) (w 0x1e9418887a88deb 0x1cb627085188df3 0x23d42d18209058d 0x132c3d447638ad2)) (q (w 0xbc43f347658f5e 0x11ec3d347778fea 0x11ec40b478d8f5e 0x12043fa47a38fea) (w 0x121c3ec47b98fce 0x11ec40a47bd88f6 0x11ec3fd47c18fe6 0x1bbc2be47c788d2)))))))) (q (q (q (q (q (q (q (w 0x1fcc24087e48ddf 0xbe403380e48f97 0x39636f854880cf 0x1b7e13589e701fd) (w 0xf5a3e9c3b10665 0x5ac47c47d790b2 0x22562b485a29123 0x113a45ec4c90a05)) (q (w 0x259e20e84cb02da 0x260e1d383af069d 0x9a426185350b05 0x3fc4f3806f00e2) (w 0x27760b689d29357 0x21fe20c887f0a15 0x16024dcc2431371 0x10442c683ef0abe))) (q (q (w 0x126424d850293d3 0x4a4093819093d7 0x27be1f8834e93db 0x27c631286b50965) (w 0xfc446288510829 0x122423f87f090a3 0x27d61f883d093e7 0x165245dc3ef1175)) (q (w 0x5b422849f787de 0x27ee1bd858093f3 0x13442b183f7110d 0x23142c7858d0822) (w 0x1c005869493fb 0x16404d49ff9022 0x13c4e74a0180da 0x273e2548500809f)))) (q (q (q (w 0x1074501c4cb0899 0x1c1de809a940b 0xfa02cc06d00b2 0xebc20c49e193c2) (w 0x4b4217876a940f 0x13fc20c4a09824e 0x280402787ce89ff 0x7c40f9858a809f)) (q (w 0x283616f83d09417 0x283e0f881f30b1d 0x126430586b30961 0x10d2508c1cf0c17) (w 0xafc1384a13803a 0x285e0e784b0942b 0x10ba50ac2411429 0x81447e4a19893a))) (q (q (w 0x114250dc1310946 0x49c0c94a1d8a4e 0x7bc4e94a1f8252 0x1a6c3714a2183e6) (w 0x288e20e854b085e 0xee2509c1411425 0x1602512c34b0692 0x1ada513c2690a6a)) (q (w 0x28a624c8a170c12 0x28ae24f849b0b11 0x28b615b85630b19 0x15f2517c36b0859) (w 0xe142c44a318952 0x126450c4a33882e 0x28d601882e49433 0x1c007800b0d01))))) (q (q (q (q (w 0x28d60978a34946f 0x10b251cc53104d1 0x162a51dc499093a 0x12ec3354a3d8ac6) (w 0xca153c2a7147f 0x16b44264a4186ea 0x83c10b86069487 0xa9e2d682a6841f)) (q (w 0x105c522c8ef0665 0x13e08f804e948f 0x237e16d88df0329 0x221a478c8f10831) (w 0x274416d4a49945a 0x10041ff86ec93a3 0x29362b685829497 0x10c44b2c9650325))) (q (q (w 0x1142527c41d02da 0x107423689dd070e 0x13242c44a5182da 0x116c10281c694a7) (w 0x12ec299856d08c2 0x1bb252ac5850b02 0x15fa52bc3bb077e 0x13942314a598ada)) (q (w 0x23f425d857e94b7 0xaa439b4a5d838e 0x29860058a3494bf 0x27fa2e0c5c10be9) (w 0x163a4ffc811001e 0x13242c74a638e06 0x2186430841494cb 0x2542533c5ab0cd5)))) (q (q (q (w 0xfbc2e449518916 0x1052534c5690b02 0xe5c2d44a6b87de 0x29be1d98a4694db) (w 0x29c6099812f04c5 0x1af2522ca450821 0x29ce402800f0016 0xd0253ac24304d1)) (q (w 0x261a53bc89f0616 0x29e6230845b040a 0xf261a1889f0791 0xcf2211c4a50845) (w 0xcf244fc343004e 0x5b446f4a7b8616 0x238e48088e294fb 0x299a480c20909e9))) (q (q (w 0x21644b849fb93f6 0x13a416285a094ff 0x14f42d785549503 0x3ae07580949507) (w 0x6a2542c3910799 0x22cc1e84a87826e 0x5bc1384a898d3a 0xe0c2264a8b8572)) (q (w 0xc341964385870a 0x2a3e35c84dc951b 0xb8416f832d0f6d 0x2a4e270851a9523) (w 0x2a5642c86dd0a91 0x2a5e22d817b08b9 0x1a343724a998a7a 0x2a7608c89789537)))))) (q (q (q (q (q (w 0x1bea54fc0b504c9 0xba429d4aa18cae 0x2a9625a857c9547 0x10fa553c7010b1d) (w 0xd44e14aa98952 0x1e4423d87989387 0x2ab6416881e9557 0x2abe1fc8119125d)) (q (w 0x255611383b712a9 0x163a558c04d08b1 0x254c20c4ab38996 0x11d43c94ab58a12) (w 0x272421d4ab78f1e 0x16e431c82fa9573 0x134c2b188868c73 0xf6c2c7858d070e))) (q (q (w 0x10e255dc82d107a 0x1e6255ec4b702ba 0x14fc2ab4abf890e 0x2b0e17885c89583) (w 0x115a337c2f10cdd 0x19ec5534ac58232 0x10e2553c81f0996 0x16bc2ab4ac78842)) (q (w 0x2b2e21084369593 0x261c04081f90125 0x2b362d88556930f 0x2a5a567c8c31191) (w 0x182a568c53f0842 0x222c1c54ad383aa 0xe2e41684d1061e 0x2b3242bc8570899)))) (q (q (q (w 0x2252421c4b51086 0xbc4457488b8a7a 0x2b5e20e846b15ab 0xf5a198c6490661) (w 0xbc41e94ad99366 0x1074233842e95b7 0x4a4095827095bb 0x2b8641886da95bf)) (q (w 0x108429d4ae38a92 0x237602d88dc8a77 0x9ac13282451469 0x1f542d587d0946b) (w 0x2b9e2648ad095cb 0x1efc4ac858f0f76 0x2ba655389690e02 0xfe4575c1191259))) (q (q (w 0x2bbe17083da95db 0x1692578c8a504ad 0x82c0884af389d2 0x1b6c2a44af58b4a) (w 0x2be618b845a95ef 0x1b6a57dc54109da 0xb8457ec54911fe 0x9cc0ab826a95ff)) (q (w 0x1504270859e9603 0x2c1611680929607 0x582583c0a704ad 0x20b45774b0983ca) (w 0xb8c17089f89617 0x29ee44f8a7a93f3 0xf42586c2790ab5 0x2c3e16f82e11092))))) (q (q (q (q (w 0x2c4617182df122d 0x1b424bec97d0d3d 0x322589c2e30abe 0x8605980ff0042) (w 0x2c3a58ac5691501 0x4844674b0f87de 0x2c5e13b8264919f 0x2c66368860f04ad)) (q (w 0x31a58dc63505b9 0x222a58ec12100be 0x11e44fc488b8b56 0x2c7e11082da93f3) (w 0x132c41b89970899 0x20de23982e305c2 0x11324cbc2330351 0x1f5426582bb13c6))) (q (q (w 0xb842d885ab0f92 0x228c1834b2185c6 0x2c9625a84389647 0x2c9e48883070875) (w 0x1e843c5847f1621 0x1f2446b82790f76 0x1f4426485b115a2 0x1a6438082bb0b1e)) (q (w 0x14fc2ad86750cf6 0x23fc34b4b1187b6 0xb7c17089291653 0x16c43e84b2b85c6) (w 0x167c48085a2965b 0x188c46a459f8a7a 0x115429286ab1203 0xb8c17084cb106e)))) (q (q (q (w 0x239a41bc2bb02da 0x9e43c58b2f82da 0x15742aa853d0faa 0x19ec40f4b3185c2) (w 0x8cc28f4b338d52 0xec4264870f0f92 0xcb422683a10766 0x1c3e17182df05c2)) (q (w 0x132c59ac2bb0b1d 0x2c361ee8b0c966f 0x6b408a820d13a1 0x11540b3826f019e) (w 0x132c59b86fd0d4a 0x115613c82e305c2 0x1f32352c3f90831 0xeec1a24aff95fe))) (q (q (w 0x12342a54b378616 0x2cee1d084109673 0xc642108177138d 0x2cfe11e8656967b) (w 0x99a5a0c23d04ad 0x183c12a4b4382ae 0x10e42be81371626 0x8f444284b50522)) (q (w 0x2d162b48aa49627 0x2962072c0e505b9 0x28c0644a59896a 0x2d26210843a968f) (w 0xb525a5caf107ad 0x11c45014b4d8576 0x14f429f87d50f7e 0x155a501c2e305c2))))))) (q (q (q (q (q (q (w 0x230c5018b4f84f2 0x2d4629f8b4e9407 0x192454884710f7e 0xd643db83b11406) (w 0x1f5441b87be9407 0xf742aa853d0a7e 0x2a425a9ca030f16 0x1edc1d8848b0c9e)) (q (w 0xb84501878b16a6 0x280e11185088c9f 0x1edc3c5806508a9 0x1efc5908aa708e6) (w 0x16d415d853f0a9e 0x115632784f90b0e 0x1efa283c6c90a0d 0x9e43c588371622))) (q (q (w 0x115432782e10ab6 0x19ec1d88ae888ab 0xf741ed87b70cf2 0x2b9415d845505c2) (w 0x188c53144558c9e 0x20de03280248c9f 0x1554598853f0f7d 0x11543e485b114c7)) (q (w 0x14c42a882649523 0x1f441ee8a9095cb 0x115459687c89523 0x14cc5894a6394c6) (w 0x199c50683ef0afa 0x1eec3e884b51616 0x155c13b87a11656 0x1f245968a910f6e)))) (q (q (q (w 0x2d3c3c54a0d88aa 0x11543e48b2d141a 0x1eec5878842941b 0x1f443c5870f08d6) (w 0x19e44b486a713f2 0x14fc2a887bf07b6 0xb845318b2d141a 0x2a443db84550f92)) (q (w 0x15a415489be88ab 0x1c3e1dd851e8aa3 0x1efe29083910a31 0x10fa4fcc5ad1629) (w 0x13ac28c4a0d826e 0xfbc54a83d094c7 0x2ba60bb81aa9523 0x10da22ac45515fd))) (q (q (w 0xb5257fc43b1612 0x56421d4b098566 0x16b42be4b0b8842 0x1562587c569096a) (w 0xfbc51845598b56 0xfbc2c14b11885a 0xe5e1cb831a9627 0x99a58ac46108ba)) (q (w 0x33a590c157015e 0x20dc0664b2b80ca 0x2cb60f18160906f 0xcf444f83770615) (w 0x26e616189b8913f 0x23e2435c07f10d5 0x2cc61388a8b056a 0x98a5a9c1ff0799))))) (q (q (q (q (w 0x14625aac1570486 0x161448a84e50456 0x5d411581ac96af 0x266e29f899a96b3) (w 0xcba5adc54108b5 0x2d764648311030e 0x2d7e270854108c5 0x7845b0c03102c1)) (q (w 0x14cc5b1c439086e 0x16c425a88850afa 0x6bc0fc81aa96cb 0xe7a5b3c8fd04c2) (w 0x2454526439f877a 0x2a42e34a4d838e 0x11d424387fa96d3 0x2db614381c696d7))) (q (q (w 0x2dbe2c0857d03d2 0x29ce402800714e5 0xf7a374c6e904ad 0x2dc606380cb00c2) (w 0x13d6105839d09e9 0x27b25b9c3830629 0x1e025bac8d50c32 0x239a5bbc7850b56)) (q (w 0x14fc3c2876f0622 0x10c25bcc1290a7a 0x2b443b582f108fa 0x1de415d858f0992) (w 0x4b40938781159a 0x188c381861b0d32 0x188433d881f0ede 0x18943304b7b96ee)))) (q (q (q (w 0x4a4480869096fb 0x24d41994b7f8256 0x2c743ac848b143e 0x46c06387090082) (w 0x105c3a083cf022a 0x1d9c1d88b7f0822 0x16c43bc855307ba 0x26522a9c0a30f02)) (q (w 0xec405180cb16fe 0x122c1118b74932b 0x4a44ca82790eb2 0x45406449958256) (w 0x18b40c782db0082 0xaec30f88310bf6 0x9e43ac822311aa 0x287e093812b0252))) (q (q (w 0x2a725bac11d0e81 0x88c391818f0bf2 0x1d9c032875916ea 0x32c0938129132a) (w 0x28c50f80cd0082 0x1c2402f87588bf3 0x17e24cac2270446 0x1e042d887790aa6)) (q (w 0x18b416a455396ee 0x235415d88310bf3 0x1d9a50fc12b0252 0x25a5bac3dd16f6) (w 0x114204bc09901de 0x3be09681290622 0x19125bbc2f10861 0xfa322c0af016e)))))) (q (q (q (q (q (w 0x18fc35d4b7b861a 0x2c4e58983d096ff 0x28c05a88890e45 0x1df42a686dd10b2) (w 0x29ae53585829703 0x12245c1c22313d9 0x55c25a8ac6970b 0x120423a876b0ede)) (q (w 0x23f43228a34970f 0x27140328b66946b 0x2e1c21c87671392 0x55c3ba8125096a) (w 0x5d40bb8a3496cf 0x28d621081ab0876 0x2e1e2438b870ef1 0x2e1e5c3848d0eb1))) (q (q (w 0x1de25bccb790ecd 0x1dac2388157164a 0x19e435388c901de 0x1dbc3b3831107b6) (w 0x1574296853f07ba 0x2e260948275116e 0xc4407785cd0d51 0xf743b34b8b88f2)) (q (w 0x155c29f876f1716 0x2e243ac82770aba 0x2e360ae896a9713 0x2e3e27085411301) (w 0x88436085d70091 0xc4c0c989ed09ba 0x11dc077844f08a2 0x1de45c7876f13db)))) (q (q (q (w 0x1b6c2ff88c3170a 0xacc3c285490dce 0x1d645718adf11aa 0x4095812904e6) (w 0x1df40db812d024e 0x4a44f64b919712 0x6dc09681270002 0x1b6c46186e70bfe)) (q (w 0x105c08d87088003 0x28220dbc3a10786 0x6dc28b84a9096a 0x113c07784c90ece) (w 0x1b7434c812d0252 0x1b9434686db1186 0x11a45b3876a81df 0x2e44000875901de))) (q (q (w 0x15245c4877d09f2 0x2b7a000cb890efa 0x2e3c159854915c2 0x1df43c280010ede) (w 0x4a446a40019712 0x457181b78256 0x1df2000cb890efa 0x2b865c489ed8a92)) (q (w 0x1dac03281571469 0x11ec3b387590ede 0x4945c3848908de 0x2e445c4877d0eea) (w 0x1de251ac0010ef2 0x1b9c2ff8001170a 0x2b8e5c4877d15c2 0x1c8c08c84ff0dad))))) (q (q (q (q (w 0x15f414882a907de 0x49c21784a90cd6 0x1a640008779025a 0x28d4372868d0dba) (w 0x188c0db87850ad2 0x2e243be8ae10dce 0x5cc3228b1c89ff 0x265411381a50e12)) (q (w 0x1c8c08c86d7041a 0x49414888fd0552 0x43bc8b910eea 0x13fc3b58157146a) (w 0x1df43a08ae30eb2 0x27dc2c040019712 0x1b7442c80011602 0x1e142b48ae30eb2))) (q (q (w 0x2b843738623036e 0x2e02000c4ff0ed6 0x160a27fc0010b56 0x1b5c1f784a90522) (w 0xedc08d84190a16 0x13fc58e4645844e 0x1d042ff8b850eb2 0x1b2432287090dce)) (q (w 0x1514372868d0dc6 0x16b43bc85ab0efa 0x1d6413980010ad2 0x151437385ff170a) (w 0x16b42d587790efa 0x16c43bc44ff8002 0x113c2a684cb0efa 0x187c41886a70db6)))) (q (q (q (w 0x4b4095812911aa 0x4a432788d48e13 0xa72391c2bb0256 0x231408c86250c52) (w 0x188c316870305b6 0x4a446a8a1f1062 0x1d840dc81b30256 0x12ac15d824b0ee6)) (q (w 0x1de42688a0909fa 0x2b443b580010b62 0x2b7a0d9c7230992 0xaec0d9869f0c46) (w 0x1b9c31181b68367 0x1dbc0d9877d0a8a 0x427f87850e12 0x16c455987788367))) (q (q (w 0x2dd42ad41b78002 0x1dbc29f800104ea 0x23543118703036e 0xa7615d81290256) (w 0x122c3b383dd11ad 0x1dbc29f829d0eb2 0x27b42d88779036e 0x20c431186db0e06)) (q (w 0x4095812911aa 0x6de3c282bb0366 0x71c27781751069 0x1dd40928b5504c6) (w 0x25ac2bc827302ae 0x1dac21081570872 0x11bc23d87590ede 0x16ac3bc877d0912))))))))) (q (q (q (q (q (q (q (q (w 0x40d981b70b5a 0x4964f1844e8003 0xc1a0d9c9030a11 0x9cc58e41b786ee) (w 0x13fe0ba8a5a853b 0x1e02314c3210821 0x139c38740018002 0x1c3e2708a988e13)) (q (w 0x130a391c3ef12f5 0xf7a3a0c37d03d6 0x1dd606580c700ca 0xde418584b50b05) (w 0xf441f780ff0056 0xc3419f490385da 0xfdc1d38b7c932b 0x6e420a841707c6))) (q (q (w 0x281a0dcc7730ec2 0x11a4077476187ee 0x2e3c4df876f0ed6 0x1e140dc87790b5a) (w 0x2b7c49282b3059a 0x173c34682550522 0x4a42a486e70dca 0x157c4188781024e)) (q (w 0x1df4096812b0da2 0x1df457b80010eba 0x1854459892681df 0xec40d98b828373) (w 0x1de426482230916 0xacc3c28b8f0b42 0x1d740948adf124a 0x122c5c141b38002)))) (q (q (q (w 0x24ec3b589bf0ef2 0x954148858107de 0x187c45088590bf6 0x49c09581b30c36) (w 0x24920d9c0010eba 0x15a432b87850c36 0x4b409581290abe 0x6ca096c0010eba)) (q (w 0x3bc5c5876f0a7e 0xcf20d9c781025a 0x27a4176830d0742 0x16041f783d111ce) (w 0x1a3438182550522 0x188431188a110b2 0x1e1449282bb0c36 0x1d9c1ee85550a7a))) (q (q (w 0x49c09581290366 0x43ae812d01de 0x3bc13c87590f02 0x15741ee8b78825b) (w 0x4b6077812d0aae 0x49c095855304b1 0x2492093c0010eba 0x4a4093860f1062)) (q (w 0x16ac3c280010eba 0x63c080ef025a 0x2622077c5cf0d55 0x158432b41278452) (w 0x4ae1768aca8253 0xc1a096c8a507a9 0xb8c20f41b38062 0xb8e1718654883f))))) (q (q (q (q (w 0x15622a9c5ad171d 0x150456445598a7a 0x1d6623489da8cab 0x14ea3aec53f152d) (w 0x16c4421453b8a7e 0x15462d685508ecf 0x259a3b5c2731641 0x119c502476f88e6)) (q (w 0x1de62348a228ee7 0x1bc23bec56913f5 0x12644f846f1800a 0x19e05280668f03) (w 0x29a23c2c46d149d 0x14b423148438b56 0x14f4564445f88be 0x1dae122876a88c7))) (q (q (w 0x1df24b3c46d13b9 0x154378477d8b56 0xe2e1d2838a8de3 0x276e1a0802f14ed) (w 0x277623b84830fd1 0x278e3cd80630e35 0x27a638984690e29 0x27b63cd80550f9d)) (q (w 0x3f24f8c13f1125 0xf4207ec37506f2 0xeac1d18b6913de 0xd3a4f7c001065a) (w 0x245a4fbc3f107ee 0x3c5304917883a 0x26f64de8ab693f7 0x1d062c2874101fd)))) (q (q (q (w 0x9540f8827f11f1 0x17fc2e789130322 0x40b6823d0c46 0x6440e68254940b) (w 0x8f42ff85cf140a 0x17040c841cd82da 0x5b42368a2103ee 0x742e245c192ce)) (q (w 0x228434c82590862 0x107422a823d0bee 0x2816000846d027e 0x173c0e6801504b1) (w 0x285a0e6c455047a 0x10c4217836909fa 0x64c0c881cd0d3e 0x181c2e186b3140a))) (q (q (w 0x170420e816d08da 0x259c24d813f047a 0x159432d45c18002 0x196c1b4860a8cb7) (w 0x10bc27e81cf0b82 0x11540e6869f0862 0x6444b3849b14a2 0x10740b6846d0326)) (q (w 0x181425684dc839b 0x196e00086bb0936 0x2912502c14904b1 0x431c4a0785e2) (w 0xf54452825a8c73 0x15f42bf83ef0522 0x2826271875c914b 0x287e2b583ff112d)))))) (q (q (q (q (q (w 0x155c2ae80b515c9 0x9dc511c2a90b62 0x19a633488c8946b 0x1a6c527cb5d0861) (w 0x199c33688c312d2 0x1612528c41d1276 0xdd40d94a5b86ee 0x1d9c21b8a618872)) (q (w 0x2da44fb4a69896a 0x2a5e000893b07ae 0x6ac0d781f90add 0x11322b7c15716aa) (w 0x2ade20e844d8622 0x2a7a51bc7ed146d 0x120c3cf4a9f84e6 0x151454d841895bf))) (q (q (w 0x44c08e80de9537 0x7d426f41138222 0x16e42f080aa95c3 0x9cc3ba40ab8002) (w 0x2b8e18783da8bc3 0x1f820a6c1cb0299 0x1ef63de87ef0902 0x16a2572c4ef08bd)) (q (w 0x5cc0d24af789de 0x2d760cd80c69643 0x2d9e1db83b30fc1 0x14225bac5ab11e9) (w 0x1e025bcc1ef03ea 0x2df62808509039e 0x2db2429c8531321 0x3e407d820703ce)))) (q (q (q (w 0x163a0f3c10f10f2 0x12b444342079326 0x4218842f06d2 0x2db62b085889327) (w 0x10525c0c6470629 0x25121b1c41706c6 0x44d449458002 0x27f600089fc9353)) (q (w 0x2242375c0010dd5 0x42dc48918002 0xe00080028b73 0x171a2dec0010b79) (w 0x42df45c78002 0x171600085c48b7f 0x1822303c0010c0d 0x430246098002))) (q (q (w 0x170e00085c28c0b 0x29220ddc0010375 0x44434a498002 0x83e000820e910f) (w 0x2aea514c0011451 0x45984abb8002 0x1ba600086e89663 0x23e25b4c00116d1)) (q (w 0x2b43e740018002 0x2e0e02f871491f3 0x1f3a5c2c9f7125d 0x5c25c3c0ad0166) (w 0x1aea5c4c5c50be2 0xf6c1c384db0b7e 0x87444346bb903e 0x2e3e03281ae9717))))) (q (q (q (q (w 0x2e463f283b30e39 0xf5c5c9cb69069d 0x2e5e2dc85d2972b 0x2e660a585c50bd9) (w 0x14225cdc3b1040d 0xfc44974b9d8762 0x2b5620e8ad4973f 0x2e8629e853f1001)) (q (w 0x2e8e25c83bf0a2d 0xe0c5d2c5c7069d 0xf6c208801d05ea 0x19dc34683d507a2) (w 0x1bec37e870110b2 0x2ea615a820e974f 0xcb25d5c2d705ba 0x296a5d6c3a3061e))) (q (q (w 0x15ac2024a5b86ea 0x9625d7c57f0b0a 0x7a407f4bb1827e 0x4c44a54bb383d6) (w 0x95c00d8b989297 0x94c21a4b9984aa 0xc445b482e2976b 0x7ce0f984da976f)) (q (w 0x2e92583c299160d 0x16144064bb985de 0x129c2bf4bbb87de 0x6cc21c4bbd8942) (w 0x12942508355086e 0x2eee2508bba977f 0x1fb201bc0370635 0xf422d4bc1887e)))) (q (q (q (w 0x2f0e25284a308ba 0x18fe32c863f0629 0x10e25e2c16d1225 0x1b325e3c191026e) (w 0x5b40ca4bc991c2 0xafc0eb85c09797 0x228411e8bc504aa 0x10bc2fa88c31062)) (q (w 0x107409f85f70d32 0x25f421745c188da 0x2f361788a5092fb 0x4fc0b685c10321) (w 0x18ec00f825a979f 0x1846308825497a3 0x2f0e22d8bc30635 0x117a5e9c30d15f9))) (q (q (w 0x171c5c04bd5861a 0x1284253857c9703 0x2f661f7880d17af 0x2d8621c8b61086d) (w 0x2f6e25284a1037e 0x31a5eec1990871 0x25dc5ad4bdf8166 0x2bc05b862a97c3)) (q (w 0x2401d811297c7 0x2d405780de97cb 0xfbc2c1880c97cf 0x99405183d517d3) (w 0xbb41788bc097d7 0x2f4c4044bc18942 0x145c2d6880c97db 0x2b41734bef8786))))))) (q (q (q (q (q (q (w 0x48c5f8c0c90166 0x1cdc154880c97e7 0x1fb4433843897eb 0x129425081c50386) (w 0x20f44b7827090cf 0x1b9c36d862317ef 0x1cda5fdc54917f3 0x2bf44044bfd816a)) (q (w 0x117a57ec45d0a7e 0xaec5fd4bff8946 0x2d6c29f88111012 0x128c5ff816708b6) (w 0x5ec5f64bfb894a 0x2fec1868afd17f6 0x2faa57ec4a50946 0xa4425084a704e6))) (q (q (w 0xf541fc873697d7 0x19406380a3016a 0x9cc13788c90fbe 0x8345f582dd022a) (w 0x216437386350a62 0x152436d88c30dba 0x2fb657e87f910ce 0x8345f68beb05a9)) (q (w 0x216437386350a62 0x2cc25f6c5490dba 0x5140a48bfb84de 0x1f1424b82d504aa) (w 0x2bf43fc823d041a 0xf4400e85be97ff 0x20342c183ef117e 0xa4414b82930c0a)))) (q (q (q (w 0x125c253846917fe 0x173c31a87c50942 0x8f454586dd10b2 0x1b9c3118afd0ff2) (w 0xa44589880c9803 0x10dc09b82ed04aa 0x8f460087ed0872 0x173c42c8bed0f5a)) (q (w 0x129c2a486e70dba 0x160a589c4a50942 0xa4440684370e46 0x1c8e25284a1094e) (w 0x1c8c21c81371209 0x1b9c2e784a50942 0x2fb62a486dd10b2 0xe8428a850b1009))) (q (q (w 0xe844844c01841a 0x128c11985170e2e 0x2a450249098942 0x8f454586050b7e) (w 0x2bf43fc87c5092e 0x173c31182970526 0x2fb43f685490dce 0x173c5f687ed17fe)) (q (w 0x152437386350c46 0x1c5c05a829c97db 0xb7408c811b0e6e 0x129c2d4840d041a) (w 0x2c4c1ae835b0946 0x1b9c31a8bed0f5a 0x2bf43fc84690a8a 0x1b9c31a820d1612))))) (q (q (q (q (w 0x2bf43fc84690a8a 0x2c4c5a688109627 0x11a42a286e70c6a 0x2c4e57e87f9041a) (w 0x151436e885917d5 0x2bf43fc886708d2 0x4dc13981aa97d7 0xb3420b4bff8f5a)) (q (w 0x31c12e81aa9807 0x834370811504e6 0x1eb44338b1317d6 0x25dc19f425d97da) (w 0xbb412e8c030742 0x1a6420e8bff0862 0x2c4c372868d0dba 0x11a42a286db105a))) (q (q (w 0x1eb457e87f910ce 0x1543154c0597da 0x91460281a30046 0x219c589829117d6) (w 0x18aa602cbed0f5a 0x8e0d1802300a2 0x13ec0dd8385151d 0xad415d8c0303ae)) (q (w 0x8c5ff825d085e 0x2a2c60287df089a 0xa445f5823b048a 0x188c20e84971626) (w 0x230c36e86990dce 0x1514372868d0db6 0x2fb43d6886708d2 0x10ba011cafd0ff2)))) (q (q (q (w 0x2d3a0d1c1d103ae 0x203412ec53d0b56 0xf1a27dc0231012 0x201440682330b62) (w 0x128c1ee87df154e 0x1fe4250835b06aa 0x8c40482bb15fa 0x1d3a1e3c4fb1022)) (q (w 0x16c411c805f08b2 0x9e42ae81c3037e 0x20341e380231012 0xf1e2368bce8047) (w 0xc443ef80610685 0x157428a88e7061a 0xd0e13b8afd0ff2 0x8343f683c70f5a))) (q (q (w 0x70c0df8237046a 0x1e5c57e87f902da 0x11641a18bda88b3 0x1e5c57e87f902da) (w 0x70c0df8237046a 0xfbc59d43438046 0x1a142d88bd70a2e 0x1f7c40f882d101a)) (q (w 0x1fe425084a307ba 0x8c11b834315fa 0x1eb21a1c1c3037e 0x47c5b489030552) (w 0xf4439b80a313ee 0xbb44108a9d1182 0x16cc3e28497094e 0x8dc11a83c30a2e)))))) (q (q (q (q (q (w 0x128c25081c3037e 0x20b436e88590b0e 0x1d3c372868d0db6 0x1fe43cb84770a9a) (w 0xd0c404802315fa 0xf0c030833e88b3 0x6fc11b823509f7 0x25dc22c80230386)) (q (w 0x11dc2a686db105a 0x2bf43fc80230f2e 0x245a22cc3431012 0x2ab436d48e785e2) (w 0x11dc22c87df0a9a 0x2bf43fc83431012 0x1fb21a1c0230f2e 0x129425084391192))) (q (q (w 0x17fc4618191026e 0x153437386db02da 0x1fe43cb8477041a 0x12222cc02315fa) (w 0x2fbc3ef4917972e 0x204425084a308b2 0x8c11a82370686 0x1fb222cc1c3037e)) (q (w 0x16bc5ec8bbf179a 0x2bf43fc87df08f2 0x20242d785170786 0x8dc1a1881108b2) (w 0x6fc0118797046a 0x8e25081c30946 0x2c721a1c11917f9 0x166c43c4459815a)))) (q (q (q (w 0x25406380e70216 0x17ac30240e780fe 0x287650e82708bd7 0x2702547c53104c5) (w 0xaec5fc49c18522 0x67c0bf4b1382da 0x12845ee4035806a 0x1b020bfc023094a)) (q (w 0x5fc3cb419f8c12 0x219c5e38796972f 0x59c10684a50942 0x2f6a5e3c4250046) (w 0x1b9c2ff8bc702fe 0x11dc5cb417f8a96 0x5fe57e87f902fe 0x30044028bbb1211))) (q (q (w 0x1b94346820d0a16 0x11a42a586e30d92 0x2bf43fc817f0fda 0x133c44349098742) (w 0x2e5e3e284970c16 0x1cdc5ddc0b50bc1 0x2f1e2a181150232 0x68c13f83f1172d)) (q (w 0x2f1c36b82db1536 0x2f043ef833f0742 0x1de4218836905da 0x10740e18035041a) (w 0x1b7434c86e70c6a 0x1d6418689d3070e 0x11a42a586db1186 0x2bf43fc817f0fda))))) (q (q (q (q (w 0x6645f687ad02ce 0x242419f41a38046 0x70c01a82ed0856 0x1b6c4618759061a) (w 0x5fc3f684690a96 0x8c0b38afd0ff2 0x9ac05181a31182 0x6740cc8bed0f5a)) (q (w 0x2fa456d41a38046 0x9ac05181a30fbe 0x1b7442c84a1094e 0x5fc3f684690a96) (w 0x2fb43d68afd0ff2 0x5fe0118199033a 0xa44072811917e9 0x2fb43d6820d02fe))) (q (q (w 0x8c57e81c302fa 0x2bf40e1818082ff 0x28c49741a38046 0x10ac1fc8bf48857) (w 0xf1404a47598686 0x2d41ee80bb00f6 0x8c01a835b06aa 0x8e40bf880915fa)) (q (w 0x21c203dc1bf0386 0x8ec1a18167041a 0x6740cc875904c6 0x16bc03d40bb8046) (w 0x156c05d82bb1022 0x143ac8a8f116e 0x6740cc81a30072 0x1ee0bf88090046)))) (q (q (q (w 0x4544648b1b0d55 0x156c1ee80c70fbe 0x9ac13382910a62 0x1fe4106886700f6) (w 0x70c57e803502ce 0x6640ce817f1012 0x299c40840358046 0xb6c14882bb101a)) (q (w 0x202410684a105ba 0x129c551407b82fe 0x2412484a506ba 0x2bf40e281c30302) (w 0x20c446a88110a7a 0x8c0b3823d0c5a 0x5fc40480350f5a 0x26c42a78aa28177))) (q (q (w 0x92405d807b022a 0x70c25381810012 0x2bf4252835d038a 0x8c0ce817f1012) (w 0x2ab43334009806a 0x2f645e083d1006b 0x242ae83dd0fbe 0x5fc4048afd0ff2)) (q (w 0x260118199033a 0x5f203dc47914a1 0x2bf401181c30012 0x248435089d28013) (w 0x31407a80928047 0x46c08c87170e6e 0xb1c08081091256 0x2dd42d085550566)))))))) (q (q (q (q (q (q (q (w 0x240e281c30a7a 0xfbc5de82910946 0x2ee25384a10afa 0x1eb45e2875d0ff1) (w 0x128c13c82770f2e 0x88c2fc4109894a 0x9e408487971062 0x2ec40882bb0522)) (q (w 0x1464402880d177a 0x2ee25084a30012 0x426188882907b5 0x1d745ec83b10ff2) (w 0x201425283dd0fbe 0x128425180090a32 0x256205dc0bb0aba 0xc4440f87ed105e))) (q (q (w 0x5f63ef8bbf0762 0x255c04e80530c55 0x47408780cb019e 0x1a3454e87370e9e) (w 0xb2415d858f0e02 0x7140e1817d07ba 0x128c3ae87f90996 0x102c2d88805094a)) (q (w 0x16ac408835d06b6 0xf1c3f6409d8176 0x1e5c5ed87ad0446 0x204404e827904ee) (w 0x1fe42d888050b56 0x129425180bb0eba 0x148c461844c813b 0x11c420b88530d0a)))) (q (q (q (w 0x249205dc4cb0762 0x274406417d82ce 0x5fe1d88410813b 0xcb20ccc8830899) (w 0x8e621681a392c2 0x221a124c86105b9 0x2642131c4ad0956 0xd5618882c791d2)) (q (w 0x16221e3c2bb14f9 0x2244228454f89aa 0x4ec10b81968bf3 0x50417c84308d43) (w 0x1d6626885088d57 0x2302414c983082d 0x128421e485385da 0x297c2c14861894a))) (q (q (w 0xebc20c83ef07f6 0x181a1fdc4a1094e 0x16fa438c2bd056e 0x7d40c88195002e) (w 0x183435c84db03e6 0x17fc3e284970cb2 0x31c028808a9107 0x9cc1ad81c3053a)) (q (w 0xd74145810f17ce 0x23260e181c50592 0x2d32484cb5b0ff1 0x18d425084a71382) (w 0x153411185b70dce 0x13e404e88091022 0x105c08d871692af 0x146c4b0c3a10786))))) (q (q (q (q (w 0x26c600484a10946 0x4c03f80d70c55 0xa2c08787370e2e 0x45408c811b0b7a) (w 0x220c26d83630d72 0x23140b483db070e 0xaec3a78bf90b1e 0x7140e182c91626)) (q (w 0xd741ad840b0f8a 0x1b6c41e882d0dce 0x20442a686e50d1a 0x1e5c4ab809d1012) (w 0x1b845c587168387 0x454090838706c6 0x231446481f507b6 0xaec3a78bf90b1e))) (q (q (w 0x102c3e28497145a 0x20f4416835d06b6 0x1534372868d0db6 0x70c04e88091022) (w 0x1c5c11086f4838b 0x45408e81210e6e 0x113a164c09d1012 0xd7626589910a46)) (q (w 0x16f414b814304a9 0x112c0b885ef0376 0xaec2c783db03ea 0x1f1424b823d124a) (w 0x50e41e8a2d105a 0x173c31181c30306 0x20442a686db0dce 0x7143d6809d1012)))) (q (q (q (w 0x70e09c80008377 0x28c27b896d10c1 0x46437a41bf837e 0x2f7a0e2c09d1012) (w 0x7405544f780b6 0xfbc45f862b87a2 0x46439b82a90b06 0x21643e284a1094e)) (q (w 0x274404854d0dba 0xa4453546f58f5a 0x128425386f50dae 0x20242a686e50d1a) (w 0x106237ac223013a 0xaa41f787370232 0x14745de857d0742 0x129c37a88050b5a))) (q (q (w 0x6ec00484a10946 0x1534372868d0f5a 0xa7237ac09d1012 0xfcc52f43438686) (w 0xe9c1f788870b06 0x125c2538417082a 0xad41fd87c50942 0x1b5c16b81f1043e)) (q (w 0x1b9434686e70c6a 0x7c604e88090a9a 0x26403f8be30539 0x160c1f784190742) (w 0x17c1a181f10522 0x19143cb87170242 0x2425084a70dea 0x1b24372868d0f5a)))))) (q (q (q (q (q (w 0x20242a6874f0dc6 0x7c6402880d013a 0x128425185ad0a31 0x7c41a1c80d0012) (w 0x27c43f641f18376 0x27440480a3037e 0x2745b841bf8f2e 0x21640df811b0e2e)) (q (w 0xb24125827b0dba 0x71439b854b0e9e 0x20140f887970446 0x27da0dfc09d1012) (w 0x125c20a8417074e 0xa4c15c86090f8a 0x6fc36b82db052e 0x1b9c31a84970446))) (q (q (w 0x7c42a586e50d1a 0x27440488050f2e 0x6fc1a181ba837f 0xb540c28912837f) (w 0x260c31c89f4838b 0x142c1d783b10593 0x171c10f81d5028a 0xad415c85bf0c0a)) (q (w 0x1b7442c87c5092e 0x95400d86e30d92 0x152c37385cf04ae 0x27440481f1047a) (w 0x12ac17a836c8687 0x159432c89f71306 0x1a420e86571042 0x17bc2ec860702e2)))) (q (q (q (w 0x16e42e385c50b7e 0x85408c8b990b7a 0xb5c489821f044e 0x1f1424b834305aa) (w 0x20b431186350dba 0x6c0df81830db6 0x1b9c2e7825704aa 0x20240f8823d0a96)) (q (w 0x15045e14069813a 0x6fe252835b0946 0x1f7c0df8aad0ff1 0x6ec03488051362) (w 0x152c372868d0db6 0xf52034c09d1012 0x181c4fb85c50152 0x125c54588210c12))) (q (q (w 0xc34484823d0f8a 0x1a414b829307b6 0x188c0dd84a50946 0x20b436e88590dce) (w 0x20240f8854b0db6 0x61412a4069813a 0x9c18341bb9226 0x7c608d8b1e837f)) (q (w 0xacc1a1c1671225 0x1b94346896086db 0x20143ef851b0a92 0x128c3cb8489091a) (w 0x202403480090942 0x1c8c3f643f3813a 0x8f444982570852 0x28c05a83d70f5a))))) (q (q (q (q (w 0x216437385cf00d2 0x27440485490dba 0x2d6c23787f887f7 0xf6c4d8830d100a) (w 0x27440484a50946 0x1a34416849780d2 0x1eb40a188110dca 0x1b6c37386230b9e)) (q (w 0x60c04e88090a92 0x11d448444a787e6 0x128c25387df0636 0x204403484a506b6) (w 0xfec2f087ad0286 0x188c2e7874f023a 0x20242a486db0dce 0xd6e1f98183013a))) (q (q (w 0x14444c849707bd 0x1eb40a1881106b6 0x60c08e83fb0bc2 0x1b9434685cf07e6) (w 0x20b437386230e9e 0x27440485490db6 0x146c23d88048287 0x10643d683a110ce)) (q (w 0x128c08c83f9124e 0x202403480090942 0x1cda004c3f3013a 0x216434680090286) (w 0x20242a486dd0dca 0x4dc4494009813a 0x181a04ec1af00d3 0x115405541438276)))) (q (q (q (w 0x540a0819686b7 0x38e07182d487e7 0xfee17a8a2f07a1 0xc7224bc3e30da1) (w 0xcfc04c839900fe 0x12865b983da8733 0x10541c183f10cb1 0xd8e20b83db06c6)) (q (w 0x128e2c1855f0b11 0x1b42252c52b08c1 0x5340c944a78cc2 0x2e042f6816d1796) (w 0x5340ca454d8b8a 0xc9431c414d8326 0x224449146d78032 0x1c5e225858e8deb))) (q (q (w 0x1c8e14b814504b5 0x53239bc2cd12dd 0x17b41f186d104da 0x7c0c9474f85c6) (w 0x1b5c188816d0c72 0xbcc1878ba48f2f 0x171c2e2874e8f5b 0x1e5c36b82f30f5a)) (q (w 0x10844e3474f86ce 0xc4c0b588868f8b 0x148c0c2842e8fbf 0xb44120860304e2) (w 0x1b423f6c20f059e 0x181c16a87f98502 0x5a4137826d084e 0x12c43f68195032e))))))) (q (q (q (q (q (q (w 0x280c08d89170d42 0xe0c1c380d506c6 0x171435b89f70bca 0x18d422a85c70b7e) (w 0x1a6437385ff0c46 0x1b24372868d0dba 0x20b41ed83670dc6 0xfe41f8854b0db6)) (q (w 0x21a23f6c2f105f2 0x9bc2c748058abe 0x18fc00f83870326 0x20f43cb86d70c72) (w 0xf6c3a783f106ce 0x1b6c37385ff105a 0x205a404c4550a96 0x13ee3f3871f09f6))) (q (q (w 0x16b45a288970e61 0x1f143fd480d8ad2 0x2d7c3ff48118fde 0x13ec408880d10c3) (w 0x64c501822102ce 0x7c1c18387032e 0x1e5c36b86390c7e 0xd9c17683ef08aa)) (q (w 0x219e1fc83f1061a 0x280c2108841086d 0x20841c183870f52 0x1e5c31f48838f4e) (w 0x1d3c40488671106 0x1b9c2ff84550fda 0xd9c17686e30d92 0x152c36d882d07b6)))) (q (q (q (w 0xe1c31f474f87e2 0x286436b81928fdb 0x8ec134826d026e 0x1cd436880b50552) (w 0x127c24e87ab1016 0xf6c1b383f90e9e 0x1a6441683d507ae 0x1b7436d85ff10b2)) (q (w 0x1b5e22a854b0dce 0x2e923a7c5c713ed 0xfd605283f507fa 0xff600a801b032d) (w 0x202624f849d0da1 0x1402433c2c51399 0xd3a441c383070e 0x844302489985de))) (q (q (w 0x1eb413788c48423 0x17fc17882ef029a 0x17142f6883d0dce 0x152c36d882d07b6) (w 0x4e414b825a829b 0x23262b0834e8bdb 0x24262c7858d070e 0x20cc3d682bf1189)) (q (w 0x21f409f81390c72 0x1b9c2e78623047a 0x1b6c41683db107a 0x21641ea83d706ce) (w 0x1b424abc54b0dba 0xbbc3d68bb70ac2 0xc940a6496185e2 0x152c36d882d07b6))))) (q (q (q (q (w 0x96c0eb84b0829b 0x255a4d8c13f0daa 0x20ca4abc87d027a 0x270609f823d0272) (w 0x152c37385cf12ad 0x2dcc3b783b892af 0x5341c183610c72 0x19941e88411022e)) (q (w 0x171c1fc89790c8e 0x1b7442c84550156 0x28ac372868d1186 0x1b6c41683db107a) (w 0x1afc0f9414d8a8a 0x158c30486250436 0x163c2c68909070e 0x283c137816d07ee))) (q (q (w 0xff40c983d113ea 0x53400a801d0036 0x1b9c2ff84550dae 0x20b41ed86dd10b2) (w 0x151436d883d1456 0x158c13f858c829b 0xfdc0bf8b8083e7 0x24240b4838709b6)) (q (w 0xaec5e289130b1e 0x255c0548b690d82 0x1b9c3118455029a 0x20f451586e50d1a) (w 0x151436d882d07b6 0x13842108b5a829b 0xc44312841e84ff 0x189425346bf861e)))) (q (q (q (w 0x1812253c30f0d7e 0x12ca109c21b0426 0x864108436b86d6 0x86625a843e8423) (w 0x8440f789170325 0x12ce22a85bf0c0a 0x224622a88910322 0x255e30285650da1)) (q (w 0xd9c3d6841f092d 0x21f41ea83d7027e 0x107e188823d1012 0x125e0c881690c09) (w 0xf541eb83670c71 0xf8c140865e92f3 0x15ee2bd843c87c7 0x271e054813d10f9))) (q (q (w 0x17144f8841f12f1 0x83c24b441f938e 0x8f412a82970526 0x226644c83d0892f) (w 0x1b045c084dd12cd 0xa0c36849c78b8e 0x614213828384e2 0x28844e341858482)) (q (w 0x4ec30249c79702 0x18140c28778939b 0x288410d849b09fa 0x230c5c089c712ce) (w 0x2c3c40141858b7e 0x13f640787eb1016 0x20223bcc62907a1 0x1eb41eb49c7847a)))))) (q (q (q (q (w 0xfc41fb89f716d2 0x271c3bc89d3861e 0x2164372868d08aa 0x1b6c41683db0dba) (w 0x115420f47798a96 0x1b7442c86e70b9e 0x152c36d882d07b6 0x9bc16a441f879e)) (q (w 0x125c0ca825313e3 0x18d41b1811b122e 0x1a3437385cf0bfe 0x2a42e285bf0dca) (w 0x152c36d882d08aa 0x271e2a586db138e 0x8fc14982cf0375 0x17142df820f06c6))) (q (q (w 0x88c27e84550152 0x1b9c2e78623138e 0x1b9434686db105a 0x107c1eb83ef0ef2) (w 0x6ee2a586dd10b2 0x107e31c83610821 0x6ec1ea83d10152 0x2164372868d08aa)) (q (w 0x5343bc854b0dba 0x1ecc58787ae8377 0x2eaa27ec7b50f4e 0x189420786d10502) (w 0xc3c19984a70d7e 0x203440844a79012 0x108425289028d7f 0x200440b84fb0552)))) (q (q (q (w 0x129635f873f0fea 0x129440e88611029 0x18fc1c18417022a 0x9b40b68809094e) (w 0x88c0b3830d09fa 0x65c0c983db0442 0x216441686510d1a 0x5400d86350bfe)) (q (w 0x1b9c36e86db0dca 0x53422a854906b6 0xfdc1f883ef0146 0x6ec36b83cf07f2) (w 0x104c08b8916894b 0x18e41a383610a9a 0x741ad862908aa 0x20b434683d107b6))) (w 0x1b6c37285ff10b2 0x1b5c2a586e70dba 0xddc4a50376 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3911007013090755969028),(1,26911195140),(3,1053962173398220933),(4,235),(5,1053962173398220935),(7,1053962173398220947),(8,702641815212294172),(16,8117540273316546453637),(17,272378244514577812723161440294),(18,68915560935102388437680265),(26,22884966473),(27,113263121064073),(39,5030552625516973389041000359534712),(44,4746623650774252489188737853563013),(51,30528771416412520993398789),(52,90717829898260),(61,3800484193328966434857),(75,62870636581021727692275848),(78,55617081717369999735562260),(79,12081062043),(85,297266164587995140),(88,846777897163399315),(92,6936804533563372576901),(93,572019281995833376),(104,1121506819476553876),(113,11806195456741503901717),(114,66524480405536),(115,42706621894078026427087637909859270791),(117,547232367410423296172934414472),(119,2941237),(126,7564052382712339865754),(132,56631023501385),(137,67103426624814251013980302),(146,38387453524891685070815270),(147,62870599741582824055120008),(148,1878070870179274802),(149,129757876101189),(150,20737392660),(161,122105418945716624359235621),(165,10773348923201055662084),(166,69827109388329),(176,810742502202318980),(177,1026915284316102788),(178,1026919682631049348),(184,1324114368627277863),(189,136904701436071),(190,170435510526005),(191,193521630543945),(192,126455515504774),(194,309071608222778355170750230227839324157854249841401860),(204,13614192579538177507401),(207,1652879341253935148),(209,13171443686975231017028),(217,112163609419941),(219,130305551278212),(220,20737073181),(221,66527433621545),(223,112163609419913),(225,262463237744585288282074816516),(226,96725502829752199701405733),(230,886454532439467931273647169572),(236,128452353101016640017170444),(239,5213203265182545509298726564601992),(243,4746633559128831132593560606687380),(248,175926021529617),(249,210015244230715),(259,38387564232378273640202288),(263,1819512527466668073),(264,14610298719827592028177),(265,14610330271413866733609),(268,1139543212245418148),(284,267426484283635819374929559620),(292,50581561802784),(302,140204713124009),(305,2292182188181463838263381710028846),(319,1148550411634647238),(321,15238406774648604082214),(322,126035017979635242799349786),(324,1135011022027194523),(325,9371945884229978808462),(326,1144046262788087982),(334,815244451958128785),(335,8633927506343123763357),(339,1148557009375109293),(343,1441184868859117585),(355,572024230469492806),(356,67797524084102440188467680038068174852),(364,360322059077025824),(369,224307217989731),(370,887298196832829572),(371,896305396087570564),(372,14631461010),(373,124804368744580),(381,11953940561512800755716),(386,125358017413317),(387,112163609419908),(388,125357748953220),(389,125358017388676),(394,1468229558850879559),(397,113263121064070),(398,126457663250566),(408,15200585535083281694728),(417,170435509993525),(423,15053020595190753755202),(426,572024230469492809),(427,932334193106534532),(428,140754200109225),(429,28589181542404),(430,115465624213973144286584870),(431,119860593524899),(433,14611406761470401724448),(437,1639370194458222636),(438,170437121466421),(450,13208337187768711651407),(453,1860056472676327497),(459,131405062922374),(460,4665469252651981267735742023606408),(463,71939277553794800009076881),(474,99136086640974748669059080),(483,38387232159428960533610504),(484,72543519098169630454317192),(485,9224480046622621188243),(486,1144046262788145326),(492,187472907206688),(497,1837537925454864445),(498,1878068120997552154),(501,9371842310234642309262),(502,9408830389920510238877),(505,89464348029139843910115333),(506,3911128621277153304597),(509,13135613061535890161741),(510,10920940892388331790341),(527,106389161889272862052204548),(529,15436906723),(533,9999974432),(550,13208364209916567371849),(554,67),(555,43984022143005),(556,6789163014883852312721),(559,130857387475110),(561,140204444623032),(587,8195074021484597932709230795890724),(592,1540410299801804872),(593,115461750888668854173556846),(600,1639371844329504812),(601,49183586036973165350660973267228327940),(609,1080994217999302828),(610,76171182140342292813521032),(611,972888032779952273),(621,13503521126143398363182),(622,13503584177088541343790),(623,13503584176538181550126),(634,131957436235919),(635,828755250907422853),(638,8117378109641878962228),(639,9076883578782177681577),(643,15680241429891399680048),(660,233104653172786),(669,9224493560170953719986),(675,544992733543440404),(679,1720444884832018511),(680,9408979020804116619421),(681,1148557009375518910),(684,1148557009912266936),(691,1783494729926393914),(695,4746650880618786322320709085438088),(696,1148555905367113890),(701,76473007717346079250292900),(712,945894393560854487196821405758),(714,22818234460),(719,633902378359608698477062373582),(722,1153061708313116862),(723,138553767559237),(732,26105888772),(733,4698054685),(734,26374324228),(735,26642759684),(736,10957937993567776972841),(737,1751958533056086060),(738,27179630596),(739,27448066052),(740,27985150020),(741,27985149972),(742,3514438),(743,3547445),(744,6174588948),(747,3350793),(751,3547409),(752,1116992224732905620),(753,3186971),(755,101712879058984),(757,1319612968828518444),(758,1387137825308483604),(761,3350823),(764,487301963811353673864000347711182461018116),(765,3481897),(767,3547433),(768,126034501461787381667758092),(769,124826092160020613624643610),(770,1783483730447679532),(771,1819512527466643500),(772,1842030525603495980),(773,33853944744784538091667500),(774,14499618272979467206722),(776,1337602078235050020),(779,125357747904517),(780,2548009),(782,3137847),(785,3547447),(786,14942340130748496445506),(787,1860053722488070170),(789,12544200337575586791445),(793,16912752797),(794,3547457),(795,3187015),(796,3689691127900640133124),(797,2150183033198643116711202311913476),(799,262474119257666047147497807938),(801,3318087),(802,911230263721344437425042948113),(806,3449161),(807,170982581846078),(808,3514697),(810,1148554810352263352),(811,229256362475570),(812,14610298737421724516418),(813,980486596373007170792585642030),(814,1801509128435875898),(815,1837537925454839866),(816,1819523526945357882),(820,1535784104560762918),(821,1153061709319864508),(823,3984965149814021496868),(825,2810153),(827,3449175),(829,3514711),(831,756685010740740136),(832,1026900988382969956),(833,900800198816596040),(838,3514721),(839,2287666510258040504352),(841,138548264091780),(842,1143994578694602878),(844,3416421),(845,3481957),(848,10920940921525658525704),(850,193519415459869),(851,3481959),(853,13134550210374361489413),(861,103367290147663000619040772),(862,1080944183911415920),(868,3481969),(869,1035908187637710950),(872,227057339220018),(873,810728206269186100),(874,881506399244266231986032812052),(875,544992733006471188),(876,126034354072493372836585513),(879,4624934140076169162931527503552660),(880,66524614623264),(884,6247244621162532862840330510303236),(885,6247244621162532862840330510475284),(886,1117012568181407864),(887,77380587633869427754893516),(888,69823878703367138647023751),(889,8449437547607555735699),(890,402913099930022066840322331474012599033860),(891,3137877),(892,1035937877538168884),(900,9445881516149314232496),(903,1148554810352263394),(907,14093884486096387555367),(913,1387164214124453908),(918,9445881516151260635312),(923,1720444880737951777),(928,5192923328738667914020240177209492),(935,477432693026996228),(940,111225861386504544165945392),(942,136905171460322),(944,193521630421024),(945,77380661434359819607163038),(946,8855473082259450224692),(947,9335174030110769250488),(949,125906229469331),(951,13208440776058035019817),(953,13208440776058035019846),(954,1116993874000347284),(955,1144039663100477509),(958,1148557009912176828),(960,32946918338680239438708780),(962,3800484180132679155720),(966,8855464075059792781364),(971,6003850765342595350789617531502633),(977,9372026978707803414633),(982,32039854976034649468870722),(988,9371972920119112179817),(990,1080989268317249641),(991,1153054011597381808),(992,1135039062794510441),(994,1148544913942036646),(995,1080990362527146085),(997,1135032463845695593),(999,1116972980930379896),(1001,12101573076290862874632),(1003,27984953364),(1007,17614360255191490719705165482711916583),(1014,274854729019115365490221441090),(1020,1860040526267899954),(1026,25637642367),(1028,27716837426),(1039,22952075337),(1040,22952075343),(1041,163283651395616),(1042,8523301086745796616327),(1043,6383316631413488566420),(1044,123323420617485105393844256),(1045,13171484235866900856880),(1046,3383639),(1047,2810185),(1048,3383607),(1049,51510160965158667746388802893550755844),(1050,130857387319462),(1051,68916741616798397803937940),(1052,8707854093673433071668),(1053,4697882653),(1054,3383679),(1055,56826191963905616159858828),(1056,1067452075250319412),(1057,15385733114483678085188),(1058,12544812889798481444884),(1059,23018897428),(1060,2793542),(1061,187470759460896),(1062,1153061709319733436),(1063,101165808386057),(1064,69825095778336),(1065,13221437460),(1066,101716973256744),(1067,12654961887705280823366),(1068,3416405),(1069,2892117),(1070,188572418834464),(1071,2891846),(1073,21542600736),(1074,936835043887792261),(1075,9408839372927153725585),(1076,25636626554),(1077,69822771754593781753643143),(1078,3137857),(1079,2629943),(1080,1819524075560099884),(1081,855771350912155790),(1082,1112492474403037332),(1083,977380083239551028),(1084,999886538988011662),(1085,4697858068),(1086,169328347742228),(1087,61151627840759840220177423280382541856),(1088,3137905),(1089,13577312604388730724423),(1090,9445872508951536042172),(1091,262470492037476332793191841836),(1092,22817251348),(1093,1148557009912316094),(1094,1153060609606778941),(1095,1153060609605738557),(1096,49183586036982535042312353103846080516),(1097,66524010545172),(1098,9445881522749001416894),(1099,9445872513898734067869),(1100,1010261834662661672072936759362),(1101,92369782546472),(1102,194067963445280),(1103,8744783630414584029382),(1104,3416373),(1105,9445872508949925167261),(1106,77380587633867216986079252),(1107,1535756613347213332),(1108,306273915075067924),(1109,37386952409108),(1110,2924885),(1111,3837377684774584614932),(1112,34155880916661280966967316),(1113,3514709),(1114,140204713124024),(1115,1153058410314768553),(1116,101166412488840),(1117,1153060605445120093),(1118,13577880060690827116592),(1119,66527433555988),(1120,8120729620),(1121,3383655),(1122,210015244476478),(1123,1153060609606516829),(1124,123315119627687931564097602),(1125,571990141380640800),(1126,2213848007116409012244),(1127,972888031102140561),(1128,972888032779960465),(1129,999903581552386190),(1130,170432825540646),(1131,136905708208309),(1132,11400556238304780271652),(1133,34155880916661281571020838),(1134,7969822195093433720965),(1135,31434358922440823179313160),(1136,28790456400),(1137,15532901661179784798246),(1138,2547782),(1139,107598235332395619991330857),(1140,3137606),(1141,8523825222),(1142,38387896287285699708518448),(1143,2892105),(1144,31435465871218028161794056),(1145,3837283095438648672264),(1146,9445881522749001547998),(1147,572024227046506534),(1148,9150292207624044707960),(1149,76171182126845240645615812),(1150,9335106447525834768546),(1151,3383366),(1152,238052790648870),(1153,6896645738468202290431507240820884),(1154,169328817643556),(1155,1080973869852729385),(1156,1010274529158593919472804315198),(1157,22079373332),(1158,12581147876616525365316),(1159,1139536614974398660),(1160,1139536614974398628),(1161,170428463489062),(1162,9335106447525364908189),(1163,324295458128207876),(1164,129757741858885),(1165,1531353631047827548),(1166,2810167),(1167,140754200355032),(1168,89464348029142593159110694),(1169,10920981453922841731110),(1170,170432825565222),(1171,22817447965),(1172,107598124629397786098835497),(1173,50581696118816),(1174,6174588960),(1175,6174277652),(1176,77380144857956366622785709),(1177,101716705206406),(1178,2695465),(1179,4169292961916815458312),(1180,193521630052369),(1181,186923755470921),(1182,193528072994848),(1183,1153054011731837009),(1184,8191210155471317229725),(1185,1026930678283411508),(1186,945824577910313309923585933356),(1187,238048428572710),(1188,15200626079025269907526),(1189,8634116660276118233255),(1190,16912711773),(1191,125909248548901),(1192,1080989261941514281),(1193,3023201),(1194,4169450606598893600785),(1195,1022658160017017101776014655532),(1196,12101573074642065236038),(1197,1157562008733728868),(1198,141304358969456),(1199,141303955308656),(1200,68623971410881299545259909177424625685),(1201,15827774833589406449732),(1202,13171443665532405186568),(1203,1612349146651205673),(1204,3481929),(1205,1139536614974136484),(1206,22818627604),(1207,210015244238899),(1208,22817644612),(1209,186933889433620),(1210,2810165),(1211,2801863),(1212,12544236369672080097284),(1213,22818627676),(1214,267426484283635801780595769380),(1215,3137893),(1216,9445881522749001547966),(1217,15053052129185043718210),(1218,1531363521752711221),(1219,415998331756530938785947517062),(1220,62870636662092569238446216),(1221,23018995744),(1222,7748434239113395339411),(1223,176477790928928),(1224,1720444884832100455),(1225,3969686470582679748221268326546125840978395172),(1226,936859236566106183),(1227,8892091843135501639816),(1228,138549270929436),(1229,136904701452472),(1230,136904701575352),(1231,1121523316177813670),(1232,9335174030111373131952),(1233,66497856833787026402869393),(1234,186923755315220),(1235,846777897163456669),(1236,314470321470415540720478142508),(1237,344405636788797412577180640848649682845841),(1238,12654934849062871531528),(1239,15200626083974682902576),(1240,60487095108637490171915278097915912212),(1241,12581165904211053658180),(1242,59155838735741777352989303377482260548),(1243,102768140539723291307712580),(1244,77078245219249011094184093),(1245,66497856896837421320347796),(1246,1035937876733272169),(1247,9445872513900143747260),(1248,6287861445940965769256793264136196),(1249,1108012517093875847),(1250,1022420481855627428),(1252,1022418282630906004),(1253,1080989263015518249),(1254,119687567306487366009823269),(1255,13577871053491706593360),(1256,572017629976723488),(1257,102762605795862008560107573),(1258,3837251568591855321096),(1259,131951059410985),(1260,66497856797758229383905413),(1261,8412688185645274931336),(1262,1035953266741813289),(1263,1135039057156775977),(1264,490277454196684836151487430791),(1265,9150490359409638965264),(1266,5192928282312435154891671529078943),(1267,125355601207437),(1268,8486529173794392449040),(1269,1657386792460812336),(1270,74960817064825511073480744),(1271,56498842713683645439661377520828588053),(1272,175925887369255),(1273,1117018059497611305),(1274,22817759300),(1275,1837526928325197890),(1276,9408979023553700946079),(1277,8634058124478226407589),(1278,63477776521381144363106787544061558828),(1279,1144034165945630846),(1280,62871559003799854209179781),(1281,13577312605488242360361),(1282,11363649242107861958661),(1283,3837377681476855341064),(1284,1121528813870399695),(1285,1720444884831576111),(1286,129757741613093),(1288,33853944744784538091667505),(1289,107598382910851807147368453),(1290,170432825614374),(1291,1639371844329504817),(1292,1603340298196131876),(1293,1139542110049312935),(1294,108210298305266001851695142),(1295,1153060607526084765),(1297,9335174030107749032093),(1298,12396716470724299653136),(1299,77380587498732848476881044),(1300,33853944681723146380099628),(1301,25636626539),(1302,25636626491),(1304,1153060609606778989),(1305,14094897809210108141600),(1306,1139547611097112733),(1307,1026940575633997924),(1308,1112492474201571476),(1309,1603340298196131908),(1310,1720444884026376251),(1311,9445881522748665594029),(1312,66800715437450194964250757),(1313,1148557009375428796),(1314,3837337142482669436936),(1315,3837283095438514454536),(1316,7748194937404771573581172024131628),(1317,9335169515514481582200),(1318,626468995135826796303411855517),(1319,59490174161313986950119928488872411177),(1320,31435871794173687508795433),(1321,210022760964218),(1322,42540427923886377548694640211252445346),(1323,9150670547930928717944),(1324,9445872508951535780027),(1325,1153060606586691772),(1326,5192923331761462141452026243301538),(1328,8707894651365222842565),(1329,9445818463005751771311),(1330,210022760964158),(1331,1148557009912430780),(1332,76473745654667422102782136),(1334,77078245480477032680317118),(1335,3837251567489927749640),(1336,103366442524835),(1337,1080983771162443888),(1338,846779546430898324),(1339,8412688185645274824836),(1340,9076838540037124849798),(1341,8412688189493968707782),(1343,27985027140),(1344,77380661420849022000029855),(1345,140204444623064),(1346,1144046262788169902),(1347,792726454290939941),(1348,23958618180),(1349,170431214927919),(1350,12101960385859286540356),(1351,1112492474403037348),(1352,14832050244),(1353,9408924974859943542960),(1354,2793593),(1355,841831266974871998401536868405),(1356,1148554810150936802),(1358,2883613),(1359,846776247694729373),(1360,210564664803378),(1361,9224480046622554079378),(1362,9445872513900143747292),(1363,572019281995833406),(1364,125907236061293),(1365,8855464068462723014696),(1366,27716804681),(1367,237588),(1368,972878685253279879),(1369,1720444884228038718),(1370,34156213156234434437316640),(1371,13208364209916567396425),(1372,8449491592453157060756),(1373,8376949637234183890902692103962668),(1374,1085493419445756077),(1375,8855193826645483528232),(1376,140754200355000),(1377,229254953140297),(1378,5369143325),(1379,129757876101284),(1380,1148554810687889592),(1381,129757876101316),(1382,1139547611433148600),(1383,1860043277731438630),(1384,136905171460325),(1385,33853944744784538091667493),(1386,3837386693623442341908),(1387,463926291855605780),(1388,3984965149814424109076),(1390,13134590746619634556964),(1391,9371702663459204046949),(1392,13503584176538181550119),(1393,22951878729),(1394,1148544911861473446),(1395,136904701681775),(1396,8523224517304988532871),(1397,6174588957),(1398,573469),(1399,2801731),(1400,1535760461839351828),(1401,9445881516150320775343),(1402,77380661294717441678770335),(1403,77078245480481981489201327),(1404,9076870067985174880457),(1405,1148544913740783817),(1407,8449626707038980866180),(1408,1031427680908943508),(1409,9445881521099398504670),(1410,72844237712862870622011528),(1411,169328347856925),(1412,175934678728752),(1413,1040457421158686853),(1414,136905708085417),(1415,1148557009375502556),(1416,7221171720673890716718013046562884),(1418,9076838540037259051142),(1419,1121499673456427156),(1420,4501446939737518915604),(1422,828755250840240273),(1424,55617081744409742328004743),(1425,633901773564436797811642835076),(1426,1139543212245663908),(1427,9335083949869938016388),(1428,2924614),(1429,972888032780034208),(1430,810740302977540228),(1431,69825901150249),(1432,767554864691482102360904613892),(1433,24092926025),(1434,25636626542),(1435,596756015677197123493404147844),(1436,206716306792489),(1437,23624032348),(1438,9408879935013365555335),(1439,229256362475573),(1440,169328817643540),(1441,8449437547608159887508),(1442,9445881522748665929948),(1443,118757994332181),(1444,127008962543780),(1445,306277763567206420),(1446,175930383761456),(1447,140754200477865),(1448,140754200354985),(1449,1144046262788145329),(1450,8449455565305607004329),(1451,42540427911505465998566319173846450333),(1452,8892371076208741654664),(1453,1148548762367180998),(1454,6789163019282435801236),(1455,1148550411634393254),(1456,8707894651362471149736),(1457,8707894651363075195048),(1458,76473745654667421699965096),(1459,131954817769489),(1460,224854557499413),(1461,1080990362527146057),(1462,210015244632155),(1463,633901773896631326170330546338),(1464,1116993873396269201),(1465,1468229559052206151),(1466,9408979025203304448222),(1467,13134550210374361751588),(1468,13577312602188096593959),(1469,747675612596985927),(1470,61146779990769587196180854342714753090),(1471,3006791),(1472,3763487111394867298308),(1473,1035920832222511120),(1474,15053020588592878321684),(1475,1116979029250982008),(1476,3763433053903607095300),(1478,1139536614974202029),(1479,905324691983769764),(1480,138551888052305),(1481,32039854985043497655377941),(1482,841831266569043630429194174517),(1484,762601289780525077914945159208),(1485,38387564232378273170440240),(1486,13577312605488242303024),(1487,6107168788),(1488,136905774579814),(1489,9445872508952139899081),(1490,3911115110478942584836),(1491,14130683397553529765954),(1492,1819512527802212393),(1494,1477237857684365380),(1495,9445872506201078988956),(1496,11363649242107862130708),(1497,8744747577974843482260),(1498,881445952805698018997334089749),(1499,30226798274494133749325845),(1500,32039854985041848589369348),(1501,1116992224732905629),(1506,1396172513494868009),(1508,24763924560),(1509,10920940922625371480072),(1512,3434459056914465999022404522191074362720165908),(1513,1630329),(1514,130857387212871),(1520,1540371276267053282),(1522,67103426665348848495616135),(1528,65289336793002422937124998),(1529,65289336793000772864376966),(1531,1860157078929653798),(1532,207266465169446),(1533,767554864691482109508132896772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151436e88590c55 0x2de44d844a588aa 0x191c35b892116e6 0x171444886070966) (w 0xbc40eb823f0b8e 0x96412d83f705f2 0x11541ea83d70daa 0x125a253c13f1432)) (q (w 0x16fc37385cf0bfe 0x2a422a854b0b8a 0x1b6c41683db094e 0x173c42c86e30d92) (w 0x1a6450c86e70bfe 0x125e09f854b0dba 0x1d041ff840114e5 0x125c0dd44a78e72))) (q (q (w 0x180c1688416892f 0x1acc2f1826f01aa 0x284450b8a290706 0x148c11181cf03de) (w 0x1aac50981930a4e 0xd6c00a801b07e6 0x11541f883f707f2 0x17fc24b86d70376)) (q (w 0x1a3436e86990dce 0x1b6c41683db0dca 0x6145e541cf8a96 0x45c1c18b73122e) (w 0x171c32384150822 0x24ec1e882f906b6 0x6ec0a68455039e 0x17fc31184970dae)))) (q (q (q (w 0x1a3436e88590dce 0x1b6c41683db0dca 0xbbc3d641178a96 0x6161b4850a829b) (w 0x2cb20ddc2911611 0x6141a741cf8052 0x93436841859306 0x1084270845c849b)) (q (w 0x5b422942d18a82 0xfce299843686d3 0x114e00e814d1701 0x58224bc0150665) (w 0x240e344b38982 0x77e00481de838f 0xa7a27dc0091229 0x2447d429f8012))) (q (q (w 0x178e00488fc8a9b 0x1a301c00913c9 0x2400540078012 0x3e004800e8017) (w 0x2972314c00914a9 0x2402c46bf8012 0x1b5e0048b6e80b3 0x29323bcc00916ad)) (q (w 0x242b747ad8012 0x79e00481e68adf 0x252a406c00913f5 0x285410840098012) (w 0x11542df89170312 0x84612082828313 0x137429381f704e1 0xa0e0b6836908a2))))) (q (q (q (q (w 0x64226ec2410ff1 0x1b4a3fcc137041a 0x88c2854811800e 0x224615c860690c3) (w 0x160c1be8bb30985 0xaa407f8a4311f7 0x3c34948fd8ad2 0x23ee47d80fe922b)) (q (w 0x1b2a0a1c5c50285 0x252e003800f0016 0x23f605a811d11f9 0x2046007800b1021) (w 0x26c6099812f04cd 0x271e003800f0cfd 0x2bca4f2ca810c05 0x10ba4fdc5e3058a))) (q (q (w 0xb140e34a0f883a 0x14c412187629423 0x130c4fc86028ec7 0x14c43b1814f06f6) (w 0x994135866b0b02 0x2ae23b1c5691602 0x12b42854a1382ae 0x17c3884a15843e)) (q (w 0x1c0058914942f 0x2e640e582d4922b 0xa5c3034a2184aa 0x245724a298526) (w 0x169427a8110945f 0x180c0e385410586 0x29361628af48c07 0xcfa52ac2c50b49)))) (q (q (q (w 0x2bda52ec3bd062e 0x1cc252fc541058a 0x29343014a6b924e 0x47409087048c07) (w 0x1c84091870694fb 0xa5c4434a9b94fa 0x2b6e08e87749573 0x1d4244dc89b0e4d)) (q (w 0x48c52187070c8a 0x2bce2b482a9023a 0x27ee2d689fb1485 0x2d2257ac2330359) (w 0x8c40e34af782ae 0x2c260d48afd8456 0xf5a589cb6907ad 0x464252490d921a))) (q (q (w 0x1b42252c3d5082a 0x109e2e3842707c6 0x178a58dc01f12f2 0x2e8c2bf852103fe) (w 0x147258fc4b9077e 0xa842f18afd09d2 0x12e42be857f06e2 0xb0c1474b2d8ad2)) (q (w 0x2dbe06d81e696af 0x151c1eb8b1b1125 0x1b7442c86db047a 0x281421345478a96) (w 0x109e1eb825904ae 0x12b40a2821f0c01 0x1b442b28605052e 0xee4545841d00d6)))))) (q (q (q (q (q (w 0x2e041a7823d0bb6 0xc842df86390cca 0x745b483610706 0xf4425281190236) (w 0x115420a88bf0822 0x1b7442c86e70c46 0x20b41ed86e50d1a 0x2eea190c5450db6)) (q (w 0x1cf43d984a5823a 0x2a2b2c79d0eaa 0x20433f81130812 0x1914162870b00da) (w 0x36406b80db038e 0x3fc25f8bb30f32 0x23f42c185ad01f6 0x226c44b82a9016a))) (q (q (w 0x1d6c39387890e86 0x2bcc5dd45db8ad2 0x208432c46018a86 0xbe437885bf0f52) (w 0x1ebc27e85ad168a 0x101c06d8878917f 0xef41e0807f0016 0x22fc322833f0e1a)) (q (w 0xbb40a680510f4a 0x2cc05683d70da6 0xc3422a87750146 0x15a41fb83f107b6) (w 0x176c3008745023a 0x1b8c36485430aca 0x1a3419083ef07f2 0x216436d882d0dca)))) (q (q (q (w 0x22fe08b85450dba 0x107425487790f51 0x2ac00d8431086a 0x1d7c1f78455079e) (w 0x46c1e1870c8ef3 0x16fc0328363067e 0xf5c17682f91286 0x13f42d68b450ef2)) (q (w 0xc3434c84550f5e 0x15942ed860107b6 0x1b6c41683f90a86 0xfbc08b86dd10b2) (w 0x1a3437186c90642 0x21ca3bcc5450dca 0x13ec2cd8af38102 0x166e08e80fb03ce))) (q (q (w 0x2c6e0b98085007d 0x13ec0e38bb30b05 0x36406b86d31636 0xb145794b8b8ebe) (w 0x1c345c580fb09f6 0x1f4c3d280650c8a 0xf3c05580150026 0xc3432884550146)) (q (w 0x4743af856907b6 0x15942ed86010e8a 0xfe437186c90a86 0x1b94346832107de) (w 0x45c2a286db105a 0x16400586d295e7 0x83406b80db0782 0x1c34284859b067e))))) (q (q (q (q (w 0x260c08d8381070e 0x16fc2e383630cb2 0x4743af83f7061a 0x1e9403282ed0e8a) (w 0xfc457983d7029a 0x176c300845507b6 0x1b6c41685430aca 0xfbc1fc86dd10b2)) (q (w 0x1a3437186c90642 0x16608b85450dca 0x19145c5859b0e19 0x15a418680590026) (w 0x1943a2811d0ebe 0x2bcc1eb814d0f4a 0x180422a83db07e2 0x20b42a185650bb6))) (q (q (w 0xfe436e88590db6 0x1b8c364832107de 0x45c2a286e50d1a 0x194060834080b3) (w 0x208451787a8972f 0xa8c15584fb0cb2 0x109417c87410b7e 0x4c5c546598ebe)) (q (w 0x13ec04082c50216 0x25e432285810e1a 0x1945cb80590cb2 0xf5c176814d0f4a) (w 0x22fc3bc84f915e6 0x18043af8745023a 0xfc41ed830d08aa 0x15942ed856907ee)))) (q (q (q (w 0x216436d882d0a86 0xc841f783f90dba 0x1b9434686e30d92 0x4202cc1170a8a) (w 0x1024003800f0016 0x16b459689fb080e 0x15bc39846018e4a 0x20844fb85c705f2)) (q (w 0x178c01f81770e66 0xf5c0088b1b00fe 0x17c05180af016e 0x191453e87050bc2) (w 0x1c8413986010e72 0x176c02c87290e4a 0x45c2a185650ad2 0x1a3436e885908aa))) (q (q (w 0xc3437186c90dca 0x151436d882d07b6 0x4619083f907de 0xcfc21080710615) (w 0xf0c22d8a010136 0x1662a084e10466 0x85416781711225 0x16440a82158a12)) (q (w 0xe1c08d87ff0e3a 0xd8c2f788210706 0x4742df85bd13ee 0x151c3aa80a916d2) (w 0x1e7439e87e500ca 0x1b943468623022e 0xfe418686e30d92 0x1b9c36e885913a6))))))) (q (q (q (q (q (q (w 0x151436d882d07b6 0x16622a83210022 0xd8a167c11b1271 0x2dc42df870b0236) (w 0x9ec44d80a30152 0x1a3408b85430a8e 0x274c12583f90dca 0x20b41ed86dd10b2)) (q (w 0xc8400885450db6 0x8a427d456588aa 0xf04038809b01fe 0x29cc2038b6e8adf) (w 0x1d443bd87190ade 0xdb42a945db80ca 0xe643a5436d96be 0xf0c2b78a010616))) (q (q (w 0xdb43b887150466 0x1942ed85ad168a 0x1c4402f80c88bb7 0x45408d85db07be) (w 0x27dc1b183811042 0x28c0548b690b7e 0x1a3431185430a8e 0x274c1f7830d0dca)) (q (w 0xf6c37386dd10b2 0x442a286db105a 0x159402c84550642 0x20841c382148acb) (w 0x27dc4c183630bde 0x2a45b485bf0b7a 0x188c08b85650a8e 0x1b8c36486e50d1a)))) (q (q (q (w 0x1b7442c89d307e2 0x1b6c41683db0dce 0x115419080110a8a 0xdb410a87388acb) (w 0x20841c183870e66 0x16f44fb83630bde 0x151c0548b690b7e 0x444e980590aca)) (q (w 0xf6c186832107f2 0x2164416868d0d92 0x1b6c37286e30c46 0x11542a286e70dba) (w 0x35c0f34011822e 0x79e00f897880b3 0xf5c1ea8259084e 0xa5c0a28254842b))) (q (q (w 0x2e64149860686db 0x109e27f86d68707 0x137c57082b91225 0x159600589c68a8f) (w 0x2e922edc3f90e7d 0xe041e6464585f2 0x31c08e873e8cb3 0x1f9c032832107f2)) (q (w 0x443ab81170f3e 0x1cfc08e85e08dc7 0x1b8c187832107ea 0x1b6c416875707b6) (w 0x9cc3ea85430a96 0x4405181170f3e 0xfe405a873e8e0b 0x45c3cf82730dc6))))) (q (q (q (q (w 0x1b7442c83d50022 0x2002371c7050a96 0xc7c188877715ee 0xf5c1ed82ed0dc6) (w 0x1b7436d8859105a 0x45c008879f0a96 0x8a454346e38e0a 0xa4427d825502ea)) (q (w 0x15bc4ff80db01f6 0x208408d88010e3e 0xd8c1f7881d0702 0x1e7c032832113ee) (w 0x1b9c2e78787022e 0x2da405186e50d1a 0x1b6c41680a90b7e 0x47411e87d50a96))) (q (q (w 0x1ed4053873f0eae 0xc821b1c0110dc6 0x1b7442c87d513a6 0x152c36d882d07b6) (w 0xc8600886e30f6a 0x1c1627d89bb038d 0x441b183210fcd 0x1f5411e82148643)) (q (w 0x1b7442c86e70b9e 0x1b8c3da854b0db6 0x10ea10ac3210022 0x2004210887d026e) (w 0x85418f83110eee 0xf6c19083d705da 0x1b6c2e78859105a 0x1ed42a586e70dba)))) (q (q (q (w 0x442008c0110dc6 0x22b421742158566 0xfd42e388988643 0x152e02880c686c7) (w 0x6921b1c0a506c5 0x14620d2c17300a2 0x5c2371c7af1082 0xbcc5dc472583ea)) (q (w 0xf5c1d684968ef3 0x1b0417b831509b6 0x17cc30685bd0c86 0x7d40b885ef0be2) (w 0x2fe42b083870896 0x45c15d88690b1e 0x194441e86dd10b2 0x1b6c41683db0dca))) (q (q (w 0x162008c0110a8a 0x4542f04059801a 0xbde171812882e3 0x1a6442c841d07f5) (w 0xf6c1708010875b 0x462a286db105a 0x280404d81e302c9 0x163224bc1a903c7)) (q (w 0x282c16a45f38a46 0x21f64d683da8c87 0x14434148998622 0x244c392858e917f) (w 0x1de42e382f68e4b 0x242217bc2f305e2 0x171c2df86050582 0xd9c0f9801f03a2)))))) (q (q (q (q (q (w 0x8f41eb825904ae 0x2bdc3f541d188aa 0x11343fb82f1135b 0x443ca849d0936) (w 0x2d0a4ddc2ed022e 0x28ec1eb87eb0146 0x2e0417c89ac938f 0x113c17689bb0fee)) (q (w 0x8ec13683db138e 0x1a6432b882d1186 0x151436e86db10b2 0x127424d834d093e) (w 0x1e543d582730f86 0x1b7208bc1170022 0x127424f8545167e 0xcfa008c1170022))) (q (q (w 0x254c284411785da 0x1fcc2d3843084db 0x151654e8720869b 0x1cf23e1caaf0e75) (w 0x19a44224953955e 0xf7459549ad8f4e 0x271e55787289377 0x26442c48ae70f51)) (q (w 0x282e0a9896a93a7 0x1172517c0fd0615 0x1041974a8789ca 0x71c2b889b895c3) (w 0x26e611581ae8ae3 0x2bce11581730359 0x2dc1308b210f9d 0xf62590c0c7015e)))) (q (q (q (w 0x262595c93b0762 0x2d160e38b43845e 0x2dc5b7c0510f9d 0x2e2e3ba8b21015e) (w 0xf6649d83b307b1 0x24b434383ad1211 0xaec54e8851174e 0x1bb25cbc11907f2)) (q (w 0x2cb43848bab880e 0x2e5c40d85ad13f6 0x1f8c0328b590ffa 0x1c6c03385c707b2) (w 0x178c1158b8b0242 0x4641fc877f0522 0xf6600884a50e76 0x216434c83fb1211))) (q (q (w 0x29434385230b8e 0x21445d3892d0b1a 0xfe415d8aaf153a 0x101c2d243fb8232) (w 0xf6416284e9080a 0x16b43bf8b2d0bc6 0x129439d83fb1036 0x107419043d98022)) (q (w 0x28c3fe813707aa 0x27943b18b03151e 0x19ac20284a9080e 0xa9c59683d91486) (w 0x15a41fc877f0b5a 0x129439d83fb1036 0x101c06f43218022 0x2bc0fe81110216))))) (q (q (q (q (w 0x37e16287751642 0x171430382b505b1 0x89c4aa8067095a 0x37c090871b076e) (w 0xa442f182a103da 0x2cac3f180650efe 0x129439d83f90232 0x10ac2f040678022)) (q (w 0x129439d83f90232 0xc3458d40df8022 0x91449681c70f9e 0x9940a781550486) (w 0x21641ea80a304d6 0x1c6c1db84190d0e 0x19403380df0242 0xc844098b2b0fc6))) (q (q (w 0xfe408c83fb1036 0x443bf84a50e76 0xfe444b873a80cf 0x115403340df87de) (w 0x1c6a033c0111032 0x19c3a94321844e 0xc3c19840678022 0xaa44d343318716)) (q (w 0x178626081c687b3 0x1a1c21e885912f5 0xedc4aa84190952 0x2c74592871b1026) (w 0x1cec08c83f91392 0x71a21ec15707b2 0x10ac21e497b92d6 0xf6439d83f90232)))) (q (q (q (w 0xc1a215c01102ae 0x10ac3a9443d86ea 0x4403387f11032 0x10ae18c89da80cf) (w 0x178c5aa89c512f5 0x25ee0d581af03f2 0x2a624d3c15700ca 0x20845d249c589de)) (q (w 0x16c02886929643 0x26e42da88b696ab 0xa7c298824516aa 0x2d43c1826b04ce) (w 0x4745ae4b8b8b0e 0x106c186875508c2 0x1a6433b843107b6 0x14fc43486fb0dfa))) (q (q (w 0x540554bb9826e 0x117a5ddcad51132 0xc34264811d16ba 0x20f41ed858f0eaa) (w 0xd3415d8697105a 0x10942d38bb90a46 0x4dc5dd87ff026e 0x169c3f284551716)) (q (w 0x2d7605a80e1084a 0x10c45c5c01b0155 0x192c42c869907ae 0x2ee620e8311065a) (w 0x9ac4e489c5053d 0x71c1218a9e9777 0xc340d14bbd853e 0x5d420d8ae5069a)))))))) (q (q (q (q (q (q (q (w 0x4dc0a78bbd138a 0xec45dc87ff1776 0x207429e8ac9102a 0x115407080b516ba) (w 0x10942d387e50f06 0x21643438a9c8347 0x1cf41a6c3f91276 0x68e03387e50346)) (q (w 0xac2478c11b11e1 0x99c21c824303d2 0x7a60ab8b011392 0x9aa158c1b70871) (w 0x21ea4e2c0b5053e 0x1a4c57487ff0622 0x1cf40f480a3016e 0x6bc0d581f9138a))) (q (q (w 0x1fcc0ab876b16aa 0x68e0d187830fca 0x2cda0f4c30b0689 0x6b401e831d06a2) (w 0xa7c0aa822b14ee 0x2d454f82670b6a 0x60243dc0651172 0x99c0fc89db007a)) (q (w 0xf740328b8f0356 0x2cde586853f0a62 0x29dc1a8838d03d1 0x20dc051895283d3) (w 0x14fc2ae81df10f6 0xf7429685310a7a 0x19c0d18b0d00ca 0xfe408c8b2a8347)))) (q (q (q (w 0xe363fd873303bf 0x10b45d6877315a5 0x25a435389f50862 0x19e442c8699075a) (w 0x1074188881f0cea 0x2aca43dc2f1071a 0x46415d8851174e 0x1cbc3f087db07f2)) (q (w 0x10b243dc45510f6 0x16ac2be84a91652 0x2b4e1f783f90e7e 0xc4456988491275) (w 0x2b4e178838d083a 0x5d40d580511629 0x21ec56987e696bb 0x2b342ab85ab16ba))) (q (q (w 0x99c2f185310a6a 0xf644d8826b1392 0xbac5a9845a971f 0x6ac0bb82e706ae) (w 0x235c05f88b9035e 0x2bc1ec8acd10f6 0x178a1abc587016e 0x157405f88b91372)) (q (w 0x14fc547887b0b62 0xe321abc3d906ae 0xf5c333882d103e 0x2abc3974bbb85e2) (w 0x2eee0518bbb177f 0x16ac0d581770d29 0x2eec46b8557017e 0x2dc05783d9159a))))) (q (q (q (q (w 0x2b4c57e81a49777 0x1a543c382a10bc6 0x14f429f8a8f0fce 0x2dc1ab8bbb0a56) (w 0x6961ec8b8f015e 0x20b440f8b5d0fd1 0x4641d884190d0a 0x14c456687ef07f2)) (q (w 0x9ac4e482670bc6 0xf64398876d0fb2 0x2b4e57487e886af 0xfe4569831115d5) (w 0x2bc05b868100a2 0x6943ec873106ae 0x1440d641a587b2 0x11741abcb1503fe))) (q (q (w 0x2ef454f81750a72 0x22b44db4ae98552 0x12b421a48ad936a 0x1a141fb86991576) (w 0x24e459588510d0e 0x6b411487150236 0x14417884550576 0x16ac400417382e6)) (q (w 0x91436588ad02e6 0xe341548bbd153e 0x53c09b812f0ff6 0x10c20b9c2f102aa) (w 0xbc420e83111652 0x68c0338173071b 0x20844c94173826e 0x1a6433b85630ac2)))) (q (q (q (w 0x8ec37d86fd0cae 0x2ef454f858f03da 0x21ec26582bb0552 0x53c09b812f08aa) (w 0x130c533487b883a 0x2a2421849398efa 0x2d9c113808e936b 0x1754388807d0096)) (q (w 0x16f42ef8b1d0bba 0x105418986910b7e 0x26d417c8747125a 0x1cbc0f683f90232) (w 0x1f9c49c82a90bc6 0x53c22a818310f6 0x1f840d2812f026e 0x5cc3ed841d159a))) (q (q (w 0x19c0d181a5159a 0x53c0978ae882e7 0x21ee42d893a8bab 0x28524dbc34d0e71) (w 0x1a5c34c8abb0d8a 0x11843248a8c942b 0x10c4256841b1576 0xfc415d8a15086a)) (q (w 0x2a261d882f107ee 0x24ec42dc85b02fd 0x2a264db8a89151b 0x2ba64af81df0e7d) (w 0x4dc15080091511 0x241ab4a89829e 0x14e4121875d038e 0x4bc5748a8904ca)))))) (q (q (q (q (q (w 0x155c2d58acd029e 0xfec3f343578baa 0x16ac2ea83570e5e 0x69422a81730aae) (w 0x1cca0b9c0670346 0x14fc09b838d069a 0x68c43a82a900ce 0x2e5c05285c686af)) (q (w 0x1f6c3f3872f155e 0x14fc43a82a906ae 0x69422a81730a7a 0x5fa0b9c0670346) (w 0xd5e39987fb07f2 0x155c5748a530eb9 0x216441e868706ae 0xf5c291841b0cce))) (q (q (w 0x2b341788ad5115e 0x294e5668939177e 0x2b54544caaf0e65 0x9845298bbf0a7e) (w 0x4dc0b980a3016a 0x19c0d181a5029e 0x2ec08a854a82e7 0x9143f487f50d02)) (q (w 0xaa454f85d51272 0x1fbc3ec8155029e 0x217c0bf40bb959a 0xf4a529c7ef10bf) (w 0x214442c877906c6 0x5fc15d81190d0e 0x294c187855712b6 0xd8e56687ef07f2)))) (q (q (q (w 0xd8c39880b50175 0x2bb439840bb8fb2 0xc4443a82a906c7 0xd8a1e9c53f0fd2) (w 0x1fa418883d3016a 0x5cc3ec80bb0a7e 0x68c0338455034a 0x27242bc843882e7)) (q (w 0x22e44bd41a584d6 0xbac59343d382ae 0x1dac1e9805b00a2 0x5ce0d1817302ae) (w 0x1a9c39c87730e65 0xf6c496867907f2 0x1a1c1d0887e8ee7 0x19b442c83450d92))) (q (q (w 0xfe445783d505da 0x20044af873f083a 0x1cc21a2c5b10ee6 0x98408a83451076) (w 0x33c10680a3016a 0xc7401e81ad106e 0x55453b81e9061a 0xf4c2ae8b37026e)) (q (w 0x266c29585310a7a 0x5cc586806507ba 0x22fa033c0670346 0x132449f417380b6) (w 0x68e1888ab7065a 0x1572130c2a91159 0xbc0db43458b62 0x99c017c43b0872))))) (q (q (q (q (w 0x28f20dbc52d0a62 0x9062b182411542 0x178c50d81ff034d 0x69e4e4826b0eba) (w 0x2a141a8830b067d 0xc6422f81ff16a6 0x1dce02a8177104a 0x209629e85ab116d)) (q (w 0x9ac121814f038d 0x20de14f826b84ca 0x6aa41dc21f0c0d 0x20b4590487f826e) (w 0x133c0b7844e915b 0x22fe4d983d0899f 0x27da49fc0670f65 0x25a449d897b975a))) (q (q (w 0x19d433c85c710b2 0xe3440f8899002e 0x291c08d870c9133 0x26ce0518015163a) (w 0x6c40a385231325 0x20f455d8869036a 0x171c4d988450cce 0x28543a2894313ee)) (q (w 0xaec3d283b107e2 0x115403387a707ee 0xe2c3248bac828f 0x19240a38a8c8c93) (w 0x1ea429f8acd0f5e 0x1ec449f84551132 0x250c3d287a70022 0xfe4561414780ce)))) (q (q (q (w 0xec44ac8bb90c96 0x2b043d787a90df2 0x1ed429e85ab1592 0x11543d28943028e) (w 0x1e9c00887b1127e 0x276c066414780ce 0x1bf433b83db061a 0x1ed43d782bb1566)) (q (w 0x266c2ac83450f52 0x1ec40a3806507ba 0x51e033893f0022 0x2c9421b81590879) (w 0x21043b38acd0a5a 0x2df221ec4250f5e 0xfdc1f88ad10992 0x1a14196817f0df2))) (q (q (w 0x19e441689690d92 0xec421280110f62 0x1c322acc7a50c92 0xa2c5cd8121044e) (w 0xf341cd839d0576 0x2b443a281750992 0xf6c18686f9133e 0x1ec421e84f90f4a)) (q (w 0x1132420c7b50022 0x273a226c7a90eca 0x11345688acb0992 0x1c0417689d30a46) (w 0x19ec2ac86a70d92 0x11543da88410cf2 0x1ec421e83b109f2 0x1d1221ec7a50022))))))) (q (q (q (q (q (q (w 0x2a7439480cf023a 0xaec55987010d1a 0x266c1a287a90f5e 0x1ed421e806507ba) (w 0x443d88147116a 0xf420a3c067127e 0x36c376443d9622 0xfb61f686ec889b)) (q (w 0x60c38d89e3132d 0x210622f87fc8ab3 0x1ff249fc01907ad 0x15324acc4c917aa) (w 0x179c0a3454d860e 0x16420a3c1830022 0x19e433d86a70e02 0x135618984d507b6))) (q (q (w 0x16460ab81b7116d 0x10740d184a9117d 0x25a433388c305e2 0xbaa2f3c93b0cda) (w 0xf4c592805b00a2 0xba175c1570ed6 0x1f8c18887fd0842 0x98605a8260916f)) (q (w 0x16924cbc4091755 0x2bf427481ad0402 0x9cc3b182a10bc6 0x26ce1618afc8ec7) (w 0x15722c8c2750b21 0x13a437149cf87ba 0x1d7c15184fb15fa 0x94421846e389f2)))) (q (q (q (w 0x216434c865707ae 0x274e0a488aa84a3 0x52437482bd0c85 0x19c42e7825b0e46) (w 0xf5c3eb862f0df6 0x1ba600888188c87 0x117a4f1c9770681 0x9343334a158992)) (q (w 0x16a2126c3d7115e 0x10fa50dc11109ea 0x1f3a51ec1590602 0xbf419f4a5381ae) (w 0x27b401d80870016 0x173c510403b8f9e 0x14b421d49ed8c6a 0x2ade0ac8301150b))) (q (q (w 0x1f924aac11b12a9 0x29c5574ac99376 0xc3c08d88f295ab 0x27dc5c8871d0082) (w 0x28c5b48b1d018e 0x2ba618f87d1028e 0x171c575c90907b5 0x199c0a48701105a)) (q (w 0x2ba41eb88ab1166 0x47415d87d107ee 0xbc40a38ad50e7a 0x7d41d58a4895db) (w 0x163c4628bad0822 0x25a434388d506da 0x216431185cf107a 0x24ec33886670cda))))) (q (q (q (q (w 0x8f43e882f115da 0x2b24576c2bb028e 0x2b543aa873d023a 0x1ba413c87f3103a) (w 0x171c4bd4ac9828e 0x22ac336814912d2 0x1d5408e8ae907ae 0x51c56a873d0fa2)) (q (w 0x21ac349497b85e2 0x207c22c830d0ffe 0x25a427b871d065a 0x46c3aa8041105a) (w 0x2914333866d022a 0xec44bd893b1656 0x51c56a873d05e2 0x19431980ce90d7))) (q (q (w 0x21ac588c7e507ba 0x2b244ae8ad50e7a 0x1ba413c87f3028e 0xbc4423881e92bb) (w 0xec4188890c908f 0x20bc196490d85e2 0x2b2608e84f6905f 0x6bc0d581f90301)) (q (w 0x2ca64f687028303 0x36c06b82e90a75 0xba608e810f013e 0x18243bc89f707a1) (w 0xa5c1498a8b118a 0x27b431188590e02 0x135433e86750cf6 0x8f40c182bb07b6)))) (q (q (q (w 0x2ba229dc311028e 0x51c56a873d023a 0x2d4e556860e95d3 0x2a2c1eb82f30001) (w 0x19f433a862310b2 0x95c14b8293103e 0x2d4c0a3823d15d2 0x23c438e4b5d8fa2)) (q (w 0x16540638b1d0082 0x2b5439e811d16ba 0xec401a8311028e 0x1bec17687d68b2b) (w 0xaec286858f1596 0x2b44264895f102a 0x164c2cc82e891e3 0x172437d42e98b2e))) (q (q (w 0x2b2c2c78ae905da 0x13e428682bb11e2 0x132417485b5103a 0x2b5439e824b15a2) (w 0x1d54374895d04f2 0x16544af42e9828e 0x1d5417487ff0a76 0x257413c87d1084a)) (q (w 0x1ba413c8b110dd2 0xba60a38ad50e7a 0x4222c9c4d1110d 0x34450b41098762) (w 0x13445c040d1818e 0x207c29188568b2b 0x23c626583550622 0x250220cc3b70831)))))) (q (q (q (q (q (w 0x128420849418586 0x257620d870e8943 0x179a50bc3ef0b95 0xd643f2827912f6) (w 0x20522f3c2e90dd2 0x9e42f3886b90d6 0xba437483590fca 0x1d5413c8aec8bcf)) (q (w 0xba437483590fca 0x207432a886a92f7 0xd643f2827912f6 0x179c3ff82e90dd2) (w 0x14f429d881c8bcf 0x179c56085570ffe 0xba413c83590fca 0x2c52174c7d10dd2))) (q (q (w 0x2b043ff45e78a7e 0xc4e1898ba490d7 0x2a5a4bdc30d1429 0x46c5374ae9975a) (w 0x242e48587d294df 0x33c3ba805111f1 0x1cec3a9811d11ba 0x5c19748dd95aa)) (q (w 0xa4c31189691066 0x2d2c338866d052e 0xcbe11e88ab07ae 0xcbc3bc856106a9) (w 0xcbe15d831109aa 0x20f41aac5ef0e49 0xbcc30785bd1062 0xaec11e88ab04b2)))) (q (q (q (w 0x51c1ef88dc95db 0x36451748dd8022 0x145457e803d067e 0x26e40d781ab09f6) (w 0x6b4418817c807b 0x59412c82310c1e 0x2b43e7803d026e 0x4743ba84f70146)) (q (w 0x16dc39d823d0ea6 0xba40a3824b15aa 0x10942c380650efe 0x1584590403d8022) (w 0xeb432b8677140a 0x1c0c37d86fd0b9e 0x8c620e823d1566 0xffc1e88a57022d))) (q (q (w 0x7c1eb451587de 0x228442c825912f2 0x1324225884092f3 0xf6c2c78167061a) (w 0x19d437d82711083 0x28c517c9790c36 0xaec3a9811d0eea 0x1f3456a873b047a)) (q (w 0x440a3803d063e 0x46c11382da807b 0x1fc19b803e9623 0x59c588871b01ce) (w 0xcde08e80cf1226 0x28141ea85c707c5 0x228442c865704ae 0x195e20e8147047a))))) (q (q (q (q (w 0x2b6417a82f90625 0x2bc258ac41d04c6 0xfc45cf83d5059a 0x1d4c19b82b5162a) (w 0x19d454583db1042 0x1ff432b862f0c36 0x28c05687cf0de2 0x1f34125877509ee)) (q (w 0x10942d6881300ca 0x206c56a873b047a 0x440a382e9007a 0x2c5608e875295e3) (w 0x51c56a873b15e2 0x8f44bc4af18022 0x140c2248b189643 0x12a414b821f0cc2))) (q (q (w 0xfdc2c188870c4a 0x39c38d444987de 0x1122330c3a1076e 0x13ec330841107e2) (w 0x208415a830d1636 0x1b1419b8a8b07b6 0x18bc30d86750d0e 0xc7c3bf87cd1642)) (q (w 0x1ff4051823d0ad2 0x1dd405687cf167a 0x19456a873b09ee 0xba42d68813028e) (w 0xf440d8af10fe2 0x1cec3a9811d0022 0x2374008814715aa 0x112650a87fc807b)))) (q (q (q (w 0x2e2437f86c916f1 0x17bc15d89250e4a 0x29bc38d46618b7a 0xd5246ec04100be) (w 0x524311883d0b7a 0xf5c45586710cce 0x237406480a3108e 0x4743e6818305e2)) (q (w 0x4456a873b0ea6 0x2d1c45543558576 0x10dc09b81a105da 0x12d43fe8421164a) (w 0x16dc1aa87f10a76 0x1f8c3e682e90b0e 0x1cec3a9811d07be 0x440a3803d15aa))) (q (q (w 0x285646e80c886ab 0x1cec3a9811d0146 0xbc4008814715aa 0x2eb43a7841094df) (w 0x524578c9690d0e 0xf5c455866d10b2 0x443e682f114de 0x2552537c3b1028e)) (q (w 0x1c6c17683cf1552 0x3240d0805f11ba 0x1cec3a9811d0146 0x443f8814715aa) (w 0x20b445b83da8343 0x237433381370192 0x443f183d71156 0xa5c0a548b787be))))))))) (q (q (q (q (q (q (q (q (w 0x53246ec25704b2 0xf6c1ea8aa987e2 0x183c30a882d1166 0x2c6e2dc85e911ba) (w 0x1fc40d088b705e6 0x206c2d6881314de 0x1cec3a9811d06aa 0xba43f18ad507be)) (q (w 0xf411e81830f9a 0x19120d0c1470022 0x4a437d435585ea 0x107426a8ab3069e) (w 0x163c0b389588253 0x24941ed8ab30c8b 0x25e430d86750df6 0x256617c89d2916f))) (q (q (w 0x87c33686c90a15 0xd3c30283d1095e 0x2da42df89f71306 0x2de414984af8152) (w 0x260c11e827113da 0x19b436486710c46 0x274e5b489f707a2 0x274c15a82b9095d)) (q (w 0x8bc11481c693a7 0x1c6c0b381a9168f 0x2d763bf8b1104e2 0x1c6c0a98867038d) (w 0x2d9e3bf8b1116ba 0x1c94333844b11fd 0x23fe5d383d10b1e 0x1a642588bb505a9)))) (q (q (q (w 0x1bec0d881ef0c6a 0x13543928b890e06 0x249447f83f713ee 0x2da435b82bb0306) (w 0x51c05485bd0bde 0xf6c1fb890896f3 0x216433d870307a2 0x2e3e30d86210c46)) (q (w 0x2de446286f713e9 0x51c5b482bb171e 0x2424472872496f3 0x60c1a78ba709aa) (w 0x8cc0f148e5828e 0x46c0b3871b0ab2 0x15844288a5711ee 0xbd41e788e507c2))) (q (q (w 0x2da42de85ef16f2 0x204c2d6881b0576 0x1943e682e90496 0x8f43a9811d0342) (w 0x2a40088ad50e76 0x2c420f1c425028e 0x11325cbc11b10c6 0x1943bf859b0ade)) (q (w 0x255a226ca4b023a 0xdb4250841d02de 0x173c416868704e2 0x19c433388590c46) (w 0xedc5cb416f847a 0x25040938b448b37 0x113420483bd0106 0x1943bf859b0e36))))) (q (q (q (q (w 0x142a4abc753023a 0x1b241ed8add16e6 0x183c309882d0d36 0xdb40a284ad043e) (w 0x2da42df86470c0a 0x16dc4ab82b50572 0x1f3417481e309f2 0x1cec0d0831f047a)) (q (w 0x2a4051801115aa 0x112c39241e3828e 0x20b441e83db0b1e 0xa2c52b803a8e4b) (w 0x7b42b580d70816 0xe0c2c180fb0702 0xa4414b83ef13ee 0x183c3338a2107a2))) (q (q (w 0x2e3c49287250c5a 0x1d4c56a873b0f9a 0x206c3f884b5047a 0x102e39289248077) (w 0x2d1634886850c46 0xf3c31c83610822 0x12d440d8a3d0076 0x28c18f81830b5a)) (q (w 0x17bc2e28b690fe2 0xee3e680a90b7a 0xec40989570b6d 0x2b5439d8753023a) (w 0xebc164403b8146 0x87c12a81d50a16 0x2da42df8605052e 0x216433e85cf0152)))) (q (q (q (w 0x75633c86c90cea 0xb8c28486c90a51 0x19742578821070e 0x87c0018b691306) (w 0x51c05485bf0c0a 0x1134204839e8007 0x46c227871b0992 0x230c31382dd0a46)) (q (w 0x2e0433886670c6a 0xc1a583f113ea 0x9bc39d87530146 0xa5c56a85e501a6) (w 0x2a42df8605043e 0x204c0ea83db061a 0xae415d881b0b5a 0x78c174803b056a))) (q (q (w 0x1f3411e81a1063e 0x612001c011028e 0xd1c1a483af1792 0x87c00183cf0c72) (w 0x204c5b485bf0c0a 0xaec15c881b0b5a 0x2a40f1803b056a 0x443e682e9028e)) (q (w 0x1c92001c1a1063e 0x188c2de89250bde 0x22ac33886670292 0x15620c2c2bb07ae) (w 0x9644e881370236 0x2e2430784d903de 0x60c49281670e4a 0x16f42f782bb047a)))))) (q (q (q (q (q (w 0x7441ed41d58f9a 0x228442c867b0e06 0x75430d86210c46 0xaec1a788e509aa) (w 0x16f42f785c705ea 0x60c0a3818505f2 0xf520e8c0110f9a 0x7441f881d582de)) (q (w 0xbe42e385bf0c8e 0x1f340a38183030a 0x74615d831f0022 0x19d437d88411249) (w 0xaec0e88b210c36 0x1f3417485ad1036 0x440a381a1063e 0x59c5bd41e38006))) (q (q (w 0x19d4164c27107b6 0x10ac3fe86570c36 0x2b405987cf00fe 0x166c4ab871b0182) (w 0x68403287cd05d2 0x8f43a98ad50e76 0x161c4098003028e 0x4401e81e30b6e)) (q (w 0x524000444f884a 0x8f45a588ab052e 0x1ac08d82dc8293 0x184c45081d90c5e) (w 0x1c8c0a284ad043e 0x16fc2ec8605052e 0x52417a82f90b72 0xae4035c14715aa)))) (q (q (q (w 0xc3e6844f056a 0x52600881e31026 0x19d40ecc07f0591 0x2cc59087cf0c36) (w 0x166c4ab871b015a 0x1cec032831f0f9a 0xb2611e875315aa 0xb343048b9f1051)) (q (w 0xef4226444f852e 0xe8420b811b0e36 0xbb41a0833f0182 0xf6c186844f1696) (w 0x1943e686750d0e 0x8f43a98ad50e76 0x2c84226c2b9056a 0x204c2db81490592))) (q (q (w 0x68418f800303c6 0x1f341748147007a 0x93432140038022 0xf61aa85270a4a) (w 0x27da0a4c31b08c9 0x2c5439d41a196d2 0x289447041e395aa 0x2144462811b0e02)) (q (w 0xbc417a83cf11ca 0x2da433282bb16f2 0x51c05485c50be2 0x4a41d686fa849b) (w 0x2e3c33041299566 0x60c1f883cf1306 0x51c5b482bb0152 0xd56200856e8593))))) (q (q (q (q (w 0x297447283e10dd9 0x443e682ed05ea 0x5bc47f892488cb 0xd5423283d1171e) (w 0xc7c09487fd0592 0x1c6c02f80c907be 0x191c2f8824d0b36 0xaec5b485c50b7e)) (q (w 0x28c05481e3047a 0x1dfc3e682e90306 0x51c40d8ad50e76 0xaec11844658022) (w 0x163c30e8660895f 0xfc44fb898309a2 0x171c15d81470306 0xf540b788e489b3))) (q (q (w 0x744409823109b2 0x171c3f185f10c82 0xbe42e285bf0b7a 0x61415d82f105ea) (w 0x206c3e681470306 0x28520e8c4650022 0x11963f183df05e2 0x1a5c1b684b10859)) (q (w 0x8f420e88ad0c1e 0x14a65d18996885b 0x15662b48b0309c2 0xfdc1f883cf0859) (w 0x1042216c1470152 0x51434384b106ca 0xf4445f89b510b2 0x1044353838486cb)))) (q (q (q (w 0x22b441086850cf2 0x28942084385869e 0x24b4416811b0d0a 0x295c19f830d07b6) (w 0xbb417a838507c2 0x1ff420e842d06ca 0x1f3417488130ab2 0x51c05480030022)) (q (w 0x10b618f86b70cca 0xc4c26688571041 0x12c61fb83f113ee 0x22b4598826f02dd) (w 0x199c25684ab0c46 0x8f41e888bf0ce2 0x107425886470b7e 0x2d0a255c0a916d2))) (q (q (w 0x1bb43018083077a 0x15be3bf8355132e 0x12b42ecc2b51121 0x15bc38d89550b36) (w 0x12ac17a838507c2 0xc174841d0962 0x1714053873b0146 0x10b427c831f0152)) (q (w 0x1d4c0a387cd16d2 0xb144c043858022 0x23d2255c54109de 0xffc4cb86ed09da) (w 0x13ec2b7c7410802 0x1ff42a086038956 0x19421684f9070a 0xc3bf82e908ca))))))) (q (q (q (q (q (q (w 0x29c39d81d1084a 0x1f340518b690ea6 0x1cec58a81470022 0xe160088147014e) (w 0x265a216c3ff0e75 0x1ff41488b031146 0x15a417888471696 0x46c17a83b888cb)) (q (w 0x27dc20a83650822 0x195c33a86871042 0x1f8c2ac87fd083a 0x1f34174881308ca) (w 0x1cec11e85870006 0xd96008814715aa 0x443f183df14dd 0x1ac15a816e8773))) (q (q (w 0xf542088a8b1306 0x195c258861b0d0e 0x171c2df823d083a 0x51c4ac85bd0c82) (w 0x2b2437888f880d7 0x10ac3e7416f8eea 0x30606080ad0166 0x13ec0b7856f00ca)) (q (w 0x1ac3fe85410956 0xd9427c83b9063e 0x16fc2e386b50cc6 0x1d4c39d89590b8a) (w 0xba40a3824b15aa 0xc008877f0f9a 0xe140e88587084a 0x1ae0a3801103c6)))) (q (q (q (w 0xac5a5829101fd 0xbc21d830705da 0x2bb421081371222 0x60c18f832f0ffa) (w 0xba400887f10f9a 0xfb2015c147047a 0x168c2d2852f09e6 0x160425f84fb058a)) (q (w 0x7462b4877f0afa 0x13ec0e384c10cd5 0x28ba0f1ca4d1282 0x14406783df063e) (w 0x1dd405180ad0f9e 0x47411e87cd1592 0x2ca4434432f8576 0x2a94442855f0522))) (q (q (w 0x10421b2c2bb047a 0x1c0c1d08ab30592 0x13ec4f681270d22 0x1f3417481830522) (w 0x1cec08e806b0efe 0x17c11e875315aa 0xaec0a3859b0e36 0xef409342c98022)) (q (w 0x15ac26086ed038e 0xb242c085850ada 0x28c06483df06aa 0x2b5439d811d0efe) (w 0x166c38d805f0ea6 0x1ac3f883651026 0x60c17487cd0006 0xb2600882bb028e))))) (q (q (q (q (w 0x204c164802b116d 0x1f34174818306ca 0x47403587f10006 0x8f43a98ad50e76) (w 0xae0a382bb0022 0xa8c27d8afd14c5 0x296457e87be8593 0xf92164c4b50592)) (q (w 0x2acc4e986fb0ac2 0x9f43fe82ed01a6 0xe540e3845f067e 0xa2c037819d0736) (w 0xef409380950132 0x16fc2f280c907be 0x1f340c180a30152 0xfbc1978587023a))) (q (q (w 0x1c6c041805f0702 0x1fc416488130b36 0xaec3bf800300d6 0xac20083ff0dda) (w 0x1d4c56a873b05d2 0x2aea069c011028e 0xa5c4628411075e 0x21644f6883d0d0e)) (q (w 0x34c1ea86710cce 0xffc37682c91026 0xaec01583ef0802 0x1dfc3e682e90306) (w 0x8f403587f10006 0x440a38ad50e76 0x15f425f89968057 0x78a069c56903a2)))) (q (q (q (w 0x206c0698401132e 0x1cec3a9811d0056 0x1dfc174814715aa 0x4403587f10006) (w 0x1f5c0f3825a8007 0xb7431788a110b2 0xbf41f9857c8057 0x9e44dd406b897e)) (q (w 0xb3a0cec11d024f 0x7461db822704da 0x291c47988510299 0x1c64020811b0766) (w 0xaec22a8b1d018e 0x1d4408e89bb0fc2 0x9e40a38ad50e72 0x79e17480030b62))) (q (q (w 0x1fec576817710fd 0x211c29d426d8306 0x2b435e805104da 0x26ec3f081e70146) (w 0x1d4439c811d1592 0x2b5422a82e90b62 0x1460018279028e 0x198430d82f7171d)) (q (w 0x8f41d888f10662 0x16e42e9804716d2 0x60c15d859b08aa 0x28c06881470152) (w 0x166c54d800304f2 0x51c56a82bb00a2 0x5c311883283cf 0x242c33882970526)))))) (q (q (q (q (q (w 0x8f41eb81851696 0x79c02888f115da 0x9b60c1814708aa 0x198426c85cb0c35) (w 0x23c4136832f85e6 0x51c22a81830762 0x2b42136c1e700a2 0x8bc1148165051a)) (q (w 0x5dc0d681ab007e 0x8c44bc86fa82cb 0x8a615d823d1566 0x1a0c3ed807f02c9) (w 0x17c11487471592 0x3443978711015a 0x2a6c4dd81e704da 0x92c13c80510b36))) (q (q (w 0xba400185b10b56 0xaec0a38ad508aa 0xa4c545860680a3 0x5f40d54165852e) (w 0x22ac33881370c46 0x46c523417d87ae 0x2c74063871f0082 0x1f9c1d8811d04f2)) (q (w 0x2b5439f8757033a 0x1444af85ab028e 0x79e05182e90006 0x2d24063819b0bcd) (w 0x1ddc08488010842 0x1f9c4af82ed079e 0x474051854b033a 0x1d5c13c8ad50e7e)))) (q (q (q (w 0xba42d58051028e 0x2bc20f3c1e70006 0x242c3368859002e 0x8be1d883d71156) (w 0x8bc17982f11635 0x1d5c0ce87e703ce 0x1444af8ad50e7e 0x51c0c18455047a)) (q (w 0x14600182e90b56 0x79e09b82ed1691 0x14b42008307086d 0x155c3b384b51592) (w 0x1fa43fd87330e96 0x9e4560824d0a76 0x29c02882e90006 0x9b618f814708aa))) (q (q (w 0x26fc08d82911255 0x2c744fb87d90e22 0x13543a38b69049a 0x1f6c566852b0576) (w 0x9e41ac8ac10fc2 0x28c02882e90006 0x936136814708aa 0x166c3a58b1d0e29)) (q (w 0x93405188f10576 0xc02882791582 0x1c4409180d084db 0x1cbc3ed84cb03a2) (w 0x9e41ac8ac104da 0x29c05180510006 0xb8a126c24d028e 0xbcc178826d8b8e))))) (q (q (q (q (w 0x612198cb4b1632 0x14b4592436585e2 0x2d443f482790aae 0xe145a887fa870b) (w 0xd9429d8aed026e 0x93402881470306 0xe16174800308aa 0xee65a883590fb5)) (q (w 0x19044fb81d5069d 0x16f42e385bf05ea 0x75615d8959030a 0x1bec492871707b5) (w 0x754590861b0cea 0x1154126818309aa 0xee40a382bb070a 0xd3e0288003070a))) (q (q (w 0x8ba1c2c82d12ed 0x60c1d888f1065e 0x11540a3834f049a 0xf965d38908865f) (w 0x115419782290771 0xc0a3824d069e 0x157c21e422980a2 0x93642c869904a2)) (q (w 0x10741268675103d 0x14f45a7425185e2 0xd3e053873e865f 0x9741dccb511001) (w 0xba400180510452 0x192c57080c687db 0xc4420e82f1049a 0xfbc084881689ab)))) (q (q (q (w 0x155c2958581137e 0x1f9c05184d50fea 0x2b5439f811d06b2 0x1441f682790eae) (w 0x8a40a382e90006 0x60402d830689b3 0x95409b8a851222 0x1fd426c829116a6)) (q (w 0x1104051854b09aa 0x1d5c56a873f023a 0x1f9c2ab852d047a 0x8a41f6827906b2) (w 0x51c174800300a2 0x1a8c25481a28303 0x93456c88170c96 0x68e20e890d05e2))) (q (q (w 0x2d4c1eb894f04b1 0x6040d187f5006a 0xd643f385570a5a 0x144114823d04f2) (w 0xfb40a382e90006 0x6060288003065e 0x27e04f80d71545 0x68e20e82f10499)) (q (w 0x8a60978b250ef5 0x732126c8b50e7d 0x96430782e99186 0xcbe11e813f0b82) (w 0x1e5c45983f707a9 0x8f412b8b4b0c2a 0x136609e89c087db 0x13ce09f82f11151)))))))) (q (q (q (q (q (w 0x1584416814d07b5 0x95c5a583310c1e 0xf5455483d68663 0x185441688b307b6) (w 0x137426c453b8c1e 0x137633886670c46 0xbdc3bc86fb1189 0xf5217bc9f707a2)) (q (w 0x9b426e456f914e 0x173c12b8259027a 0x1cca136c23d0ce2 0x2f1226ec72f1336) (w 0x24fa2d1c6230576 0x64c30a81891166 0xafc26c82590322 0x25e430d85f7178a))) (q (q (w 0xcbc0b6823d08aa 0x17061ee85548313 0x22cc54b45e78a7e 0xe741454627975a) (w 0x267a145c4f10736 0x814104820b07d6 0xc4c16344f1879a 0x21ec20842c78a4a)) (q (w 0x27dc343817e8c87 0x192454b8b6910b2 0x1141da465785e2 0x197642d83d4876b) (w 0xba2331c5630fbd 0x10bc34f86970bfe 0xba611e841d027e 0x149c27946658952)))) (q (q (q (w 0xd41ea44f3915e 0x84641882108d6b 0x225235bc53d0b81 0xe6e2b485a10736) (w 0x1bc61ed8b6d0625 0x1a644b486a7149d 0xf6c20e86750cf2 0xc7c3c487a71286)) (q (w 0x23c43d747178622 0x250c52847258f52 0x1bc23b3c31f0f4e 0x19ec37f86ab0996) (w 0x1aa43538699075a 0x2ccc1b443ad8d46 0xc442b485a10992 0x13c614584f08b43))) (q (q (w 0xe5c53c46a395a2 0x1bc6021874e872f 0xeb620e83ad0edd 0x13ca37fc527115d) (w 0x1b52279c13f05e2 0x19c433685cf0d36 0x1dd606b88268edf 0xf5a3cbc4c90eb9)) (q (w 0xdd450647bf9232 0x173c12d47df914a 0x15dc09583d0904f 0xbc456c412b87de) (w 0x20ce271845e9053 0x1e3a420c42907ad 0x138c28b484787ba 0x30242bc6ed14ae))))) (q (w 0x5a400040bd817a 0x2a40968a048183 0x216e17c8b80825b 0x243dc085038d) (w 0xafc160821b05f2 0x22cc2c7850907ae 0x184c30a883d0d92 0x10dc2590c1e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3911007013090755969028),(1,136350784110696),(3,119860593524869),(4,1040433780048076967),(5,119860593524871),(7,119860593524883),(8,991336),(16,8117540273316546453637),(17,272378244514577812723161440294),(18,68915560935102388437680265),(21,247609770957069581152552222740),(23,1031448572904898709),(26,22884966473),(27,113263121064073),(29,349852315060626723087780242079880021712917),(30,21103644626025583428482492382361051156),(39,5030552625516973389041000359534712),(40,141298586435688),(44,67103500276667713489895571),(51,6789217063573515993140),(52,90717829898260),(53,9445872502353862172873),(61,3800484193328966434857),(75,62870636581021727692275848),(78,55617081717369999735562260),(79,619044376919506642146008735899),(85,297266164587995140),(88,846777897163399315),(92,6936804533563372576901),(93,2821383229729962837121306535584683486952063042),(94,614088083364251984036824785016),(96,32038969451238373185609732),(104,75262421434026099128991760),(105,5192928284428571879601821738836088),(111,77380587633873822646468701),(113,11806195456741503901717),(114,66524480405536),(115,42706621894078026427087637909859270791),(117,547232367410423296172934414472),(119,2941237),(126,7564052382712339865754),(132,62129319936073),(137,67103426624814251013980302),(139,936859236700323909),(146,38387453524891685070815270),(147,136902687924384),(148,67793203930856862530340424798515478578),(149,12544943534330454253789),(150,454914143456477189),(161,262473816140677339464843173892),(163,92915846938676),(164,609138438938087854518983508102),(165,10773348923201055662084),(166,3911115107729827995714),(176,810742502202318980),(177,1026915284316102788),(178,122112945239841436011503666),(183,337598494068836342347100578867448504361080),(184,1116992224732807201),(185,900812844005662792),(189,136904701436071),(190,55616823314329228739518484),(191,193521630543945),(192,11342266472),(194,38387121321348427728355348),(196,314468810350093055176688869396),(204,13614192579538177507401),(206,1121506819476545693),(207,1652879341253935148),(208,3911128621277153501205),(209,1032519373350983417822957871157),(210,77682818994166703393636500),(211,5132066193685692036443966587289748),(217,112163609419941),(219,9113723006690698633380),(220,20737073181),(221,175934679785520),(223,112163609419913),(225,262463237744585288282074816516),(226,96725502829752199701405733),(227,102266259734690),(230,886454532439467931273647169572),(231,98967322140813),(232,62129789796369),(234,2576128493480345606099925490532372),(236,846844684488937953953497727026),(239,62129185562653),(241,5192928284427870871769937614200989),(243,127008961503269),(244,8412688188944011034756),(248,175926021529617),(249,210015244230715),(259,38387564232378273640202288),(263,1819512527466668073),(264,227055728287782),(265,14610330271413866733609),(266,999887088877944895),(268,1139543212245418148),(269,11601929388159614719227006035629675949098484924436),(276,1139536614974054512),(279,279806489249967297292541534228),(280,21103786607845476321400620793079439380),(284,267426484283635819374929559620),(288,572017632392757307),(292,50581561802784),(294,9335173998769788141596),(296,77380586976268557088268341),(302,140204713124009),(304,633901771461422383019963752516),(305,2292182188181463838263381710028846),(309,56826302738953897734586516),(310,6916616143655495907130797122199572),(319,1148550411634647238),(321,60819442677358918136153680882516410409),(322,126035017979635242799349786),(324,1135011022027194523),(325,9372022476762879623327),(326,1144046262788087982),(334,815244451958128785),(335,851279847053607069),(339,1148557009375109293),(343,1441184868859117585),(344,8449626709239144939652),(355,2576145826152975294216037747548164),(356,633901773564567407697119690909),(359,23623245841),(360,1148550411634647206),(364,360322059077025824),(369,224307217989731),(370,887298196832829572),(371,896305396087570564),(372,3984965150914136940585),(373,9335137994713660301481),(379,67797524118764761362231791581529620530),(381,11953940561512800755716),(386,125358017413317),(387,112163609419908),(388,125357748953220),(389,125358017388676),(393,32040334654432609967816708),(394,1468229558850879559),(397,113263121064070),(398,126457663250566),(400,1116971880479072305),(407,4685936921012739579924),(408,2576128493782392566537949389668372),(411,1961826285326428631843810833028409139788894507911510212661),(417,170435509993525),(418,1139547611097399480),(422,6778593309),(423,1144000075715223573),(426,42040993758369691959087138203828887688),(427,12987588818256400269385),(428,140754200109225),(429,28589181542404),(430,115465624213973144286584870),(431,119860593524899),(433,125354795368518),(434,38387121343866425865207828),(436,13208364209916567142441),(437,1639370194458222636),(438,1387164214124494893),(449,67132261031769690205332752306324996136),(450,3383495),(453,1860056472676327497),(454,468430992873955364),(459,74357756490422699569774726),(460,4665469252651981267735742023606408),(461,9445881522749001294014),(463,71939277553794800009076881),(470,314470926044068877717861842985),(474,99136086640974748669255697),(476,9445877016945182621798),(483,38387232159428960533610504),(484,72543519098169630454317192),(485,9224480046622621188243),(486,1144046262788145326),(489,9335083926778918805640),(492,1139511872942538909),(497,1837537925454864445),(498,67793203913524190380290164355714531390),(501,9371842310234642309262),(502,49183545469686540929178583134162460692),(505,138004548853956),(506,3911128621277153304597),(509,4685950433464110563357),(510,10920940892388331790341),(517,124833029180664275806887976),(524,1585329197415661585),(527,106389161889272862052204548),(529,15436906723),(531,348491185633619224809526212434719285780642),(533,69823878770930476825772167),(534,9335169515515353694236),(542,7221379695507296363306805302673476),(548,9150476864553676038246),(550,311311634952122721760286418599983198054141437088800788),(551,58488323989284748975614181105794924564),(553,262474119257666044398517370901),(554,67),(555,43984022143005),(556,6789163014883852312721),(559,130857387475110),(561,140204444623032),(562,23386869886714225626022987411846828174694030917652),(587,310372082636996328438393443299808217538696),(592,12988048238191326232648),(593,115461750888668854173556846),(594,1116992224732897437),(595,42540427909027167035144973467228438556),(597,9445881522747994398879),(599,2576145826153012246264724217831444),(600,8275502924779131635392254373806084),(601,76473302878739515617616004),(609,1080994217999302828),(610,76171182140342292813521032),(611,972888032779952273),(615,13208377720715449483311),(618,42540427770357328756048287724313583669),(620,767561211662715548004979646501),(621,13503521126143398363182),(622,9187307296807545536540),(623,13503584176538181550126),(632,628948804444757833015369138335),(633,3837377671029682675732),(634,131957436235919),(635,828755250907422853),(637,1139514621251829917),(638,8117378109641878962228),(639,9076883578782177681577),(643,15680241429891399680048),(650,56497321884579753891575669441143308408),(660,42540468506038861280501081434192339064),(669,1391670563873243156),(674,23623614620),(675,110628150043578852197384245),(677,828755250907349127),(678,76171182104325591764893828),(679,1720444884832018511),(680,9408979020804116619421),(681,1148557009375518910),(684,5192928284428571933651067399823480),(690,981897982156013608),(691,1783494729926393914),(695,414360306131959828),(696,631406246227570903356657623197),(701,76473007717346079250292900),(712,9445854487954010316969),(713,21103786620225480697436294949256937516),(714,314470926228527294211259121668),(717,7583809553),(719,633902378359608698477062373582),(720,5192928284428497916921365999984681),(721,1950128464552435753),(722,1153061708313116862),(723,138553767559237),(732,26105888772),(733,4698054685),(734,26374324228),(735,26642759684),(736,140754200477897),(737,1751958533056086060),(738,27179630596),(739,27448066052),(740,27985150020),(741,27985149972),(742,3514438),(743,3547445),(744,6174588948),(746,5132058766046046633490072185643165),(747,3350793),(748,222108462866476),(749,139648446742621),(751,3547409),(752,9335119980315284979874),(753,1139514621721690274),(755,140754200355017),(757,1319612968828518444),(758,1387137825308483604),(761,210015244542014),(764,487301963811353673864000347711182461018116),(765,3481897),(767,3547433),(768,5172640919436952374943939971743772),(769,191585238111962937160790868669086484536836755538739320),(770,1783483730447679532),(771,1819512527466643500),(772,1842030525603495980),(773,33853944744784538091667500),(774,14499618272979467206722),(776,1337602078235050020),(779,125357747904517),(780,2548009),(782,3137847),(785,3547447),(786,14942340130748496445506),(787,8701965840672709418792408446418997),(788,5192923330552536308345291025121442),(789,12544200337575586791445),(793,16912752797),(794,3547457),(795,3187015),(796,3689691127900640133124),(797,2150183033198643116711202311913476),(799,262474119257666047147497807938),(801,55531511873609),(802,945861148100860119789131513895),(804,4685981958660025819204),(806,3449161),(807,170982581846078),(808,3514697),(810,1148554810352263352),(811,2576145826153012237242131800301589),(812,1144046262787883087),(813,980486596373007170792585642030),(814,62128581582868),(815,1837537925454839866),(816,51510160982491038550468402666900094980),(817,172883881426462393359745216104148580507687),(818,8744225121931201257513),(820,1535784104560762918),(821,1153061709319864508),(823,3984965149814021496868),(825,2810153),(827,3449175),(829,3514711),(831,756685010740740136),(832,1026900988382969956),(833,900800198816596040),(838,3514721),(839,2287666510258040504352),(841,138548264091780),(842,1143994578694602878),(844,3416421),(845,3481957),(848,10920940921525658525704),(849,76775977105068579481714847),(850,193519415459869),(851,3481959),(853,13134550210374361489413),(858,56631023443988),(859,140754603155657),(861,103367290147663000619040772),(862,1080944183911415920),(863,633901773896662832675353378978),(868,3481969),(869,1035908187637710950),(872,227057339220018),(873,810728206269186100),(874,881506399244266231986032812052),(875,77380587633858430155210914),(876,126034354072493372836585513),(879,4624934140076169162931527503552660),(880,66524614623264),(881,42540468506036743741594133699188523060),(884,16913465448),(885,6247244621162532862840330510475284),(886,1117012568181407864),(887,77380587633869427754893516),(888,32039965665506290645147657),(889,8449437547607555735699),(890,402913099930022066840322331474012599033860),(891,3137877),(892,1035937877538168884),(895,3837377668280769347604),(898,5131994375935777747448446611333268),(900,9445881516149314232496),(903,1148554810352263394),(907,68915413302562317312532532),(913,1387164214124453908),(914,72544035489869415771086900),(918,9445881516151260635312),(923,1720444880737951777),(928,5192923328738667914020240177209492),(935,477432693026996228),(940,111225861386504544165945392),(942,136905171460322),(944,193521630421024),(945,42540468506036744959083746163982237832),(946,8855473082259450224692),(947,564555063413402752342502572073),(949,125906229469331),(951,103064911087296948547690516),(953,5152326320370259973581691314823300),(954,52292129844540398049067155),(955,1144039663100477509),(956,3911115110478741282882),(958,1148557009912176828),(960,32946918338680239438708780),(962,3800484180132679155720),(966,8855464075059792781364),(971,136904701657199),(977,9372026978707803414633),(982,76473265944715673285705885),(988,9371972920119112179817),(990,1080989268317249641),(991,1531353631047827476),(992,1135039062794510441),(993,136349911810068),(994,1148544913942036646),(995,1080990362527146085),(997,1135032463845695593),(999,1116972980930379896),(1001,12101573076290862874632),(1003,27984953364),(1007,5192923331761277651512534074040340),(1014,274854729019115365490221441090),(1020,10921269719486788083750),(1026,25637642367),(1028,27716837426),(1030,981897982156251301),(1032,981897982156111924),(1039,22952075337),(1040,22952075343),(1041,163283651395616),(1042,1148557009911980201),(1043,1950091627557322772),(1044,3984965149814424150036),(1045,13171484235866900856880),(1046,3383639),(1047,12654934852911363571780),(1048,3383607),(1049,1085494517682454694),(1050,130857387319462),(1051,55617266207346879662104724),(1052,8707854093673433071668),(1053,14905478176593219559470),(1054,3383679),(1055,56826191963905616159858828),(1056,1531281604444725268),(1057,15385733114483678085188),(1058,12544812889798481444884),(1059,1121515615501746216),(1060,2793542),(1061,187470759460896),(1062,1153061709319733436),(1063,101165808386057),(1064,69825095778336),(1065,13221437460),(1066,101716973256744),(1067,5192910949640801712582419361112184),(1068,3416405),(1069,30831334993796291403227202),(1070,188572418834464),(1071,62128581582918),(1072,13577312604388730732585),(1073,21542600736),(1074,936835043887792261),(1075,9408839372927153725585),(1076,25636626554),(1077,1153060059783561318),(1078,3137857),(1079,2629943),(1080,1819524075560099884),(1081,855771350912155790),(1082,1112492474403037332),(1083,977380083239551028),(1084,999886538988011662),(1085,6862963503626974257287),(1086,468414498119122952),(1088,3137905),(1089,13577312604388730724423),(1090,9445872508951536042172),(1091,262470492037476332793191841836),(1092,22817251348),(1093,1148557009912316094),(1094,1153060609606778941),(1095,1153060609605738557),(1097,66524010545172),(1098,9445881522749001416894),(1099,9445872513898734067869),(1100,32040371606481296572317762),(1101,92369781587996),(1102,194067963445280),(1103,8744783630414584029382),(1104,3416373),(1105,9445872508949925167261),(1106,77380587633867216986079252),(1108,306273915075067924),(1109,37386952409108),(1110,124825502048874333456580612),(1111,3837377684774584614932),(1112,34155880916661280966967316),(1113,3514709),(1114,140204713124024),(1116,101166412488840),(1117,1153060605445120093),(1118,13577880060690827116592),(1119,3984965149814424305732),(1120,8120729620),(1121,3383655),(1122,210015244476478),(1123,1153060609606516829),(1124,123315119627687931564097602),(1125,571990141380640800),(1126,2213848007116409012244),(1127,972888031102140561),(1128,972888032779960465),(1129,999903581552386190),(1130,170432825540646),(1131,136905708208309),(1132,11400556238304780271652),(1133,34155880916661281571020838),(1134,762659319474213650280250245124),(1135,31434358922440823179313160),(1136,28790456400),(1137,15532901661179784798246),(1139,107598235332395619991330857),(1140,3137606),(1141,8523825222),(1142,38387896287285699708518448),(1143,2892105),(1144,572019282063188041),(1147,572024227046506534),(1149,5132068672287477190466749028606100),(1150,77078356079875580388171933),(1152,238052790648870),(1153,6896645738468202290431507240820884),(1154,169328817643556),(1155,1080973869852729385),(1156,1010274529158593919472804315198),(1157,4169432575156343177224),(1159,1139536614974398660),(1160,1139536614974398628),(1161,170428463489062),(1162,138553096519884),(1163,324295458128207876),(1165,1531353631047827548),(1166,2810167),(1167,140754200355032),(1168,89464348029142593159110694),(1169,10920981453922841731110),(1170,170432825565222),(1171,22817447965),(1172,107598124629397786098835497),(1173,50581696118816),(1174,6174588960),(1175,6174277652),(1176,77380144857956366622785709),(1177,101716705206406),(1178,2695465),(1179,4169292961916815458312),(1180,77078356174462170833584300),(1181,186923755470921),(1182,193528072994848),(1184,9408839379524223492253),(1185,1026930678283411508),(1186,945824577910313309923585933356),(1187,238048428572710),(1188,15200626079025269907526),(1189,1035947774888738918),(1190,16912711773),(1192,1080989261941514281),(1193,16912711700),(1194,508966138500841489),(1195,349852647469154093371914213443451967381566),(1196,55528894136325),(1197,1157562008733728868),(1198,1148554810352263267),(1199,141303955308656),(1200,68623971410881299545259909177424625685),(1201,15827774833589406449732),(1202,13171443665532405186568),(1203,1612349146651205673),(1204,3481929),(1205,1139536614974136484),(1206,22818627604),(1207,210015244238899),(1208,22817644612),(1209,186933889433620),(1210,2810165),(1212,126034206367935293985013780),(1213,127004733988935),(1214,267426484283635801780595769380),(1215,3137893),(1216,9445881522749001547966),(1217,15053052129185043718210),(1218,1531363521752711221),(1219,415998331756530938785947517062),(1220,62870636662092569238446216),(1221,23018995744),(1222,7748434239113395339411),(1223,176477790928928),(1224,1720444884832100455),(1225,3969686470582679748221268326546125840978395172),(1226,936859236566106183),(1227,9408956492908697215096),(1228,138549270929436),(1229,136904701452472),(1230,136904701575352),(1232,9335174030111373131952),(1233,66497856833787026402869393),(1234,186923755315220),(1235,76473007604735746594119842),(1236,314470321470415540720478142508),(1237,344405636788797412577180640848649682845841),(1238,68915413009811295680380948),(1239,15200626083974682902576),(1240,101167217795220),(1241,77077913191360984840945823),(1242,3837377684776195489828),(1243,1080949679992905801),(1244,8892159402078050222216),(1246,1035937876733272169),(1247,9445872513900143747260),(1249,1108012517093875847),(1250,6789217066326187851933),(1251,98966515908628),(1252,1022418282630906004),(1253,1080989263015518249),(1254,119687567306487366009823269),(1255,140754200109240),(1256,572017629976723488),(1258,3837251568591855321096),(1259,131951059410985),(1260,66497856797758229383905413),(1261,8412688185645274931336),(1262,1035953266741813289),(1263,1135039057156775977),(1264,490277454196684836151487430791),(1265,1540349833306996872),(1266,5192928283521803781958850932129951),(1267,125355601207437),(1268,8486529173794392449040),(1269,1657386792460812336),(1270,1072086299601879157687473029160),(1271,56498842713683645439661377520828588053),(1272,175925887369255),(1273,1117018059497611305),(1275,1837526928325197890),(1276,9408979023553700946079),(1277,631425893485965129097560735903),(1278,63477776521381144363106787544061558828),(1279,1144034165945630846),(1280,62871559003799854209179781),(1281,13577312605488242360361),(1282,11363649242107861958661),(1283,3837377681476855341064),(1284,1121528813870399695),(1285,1139536614974136489),(1287,13134568226422474448932),(1288,9408699767386824523935),(1289,8449491592453157101716),(1291,27986206740),(1292,1603340298196131876),(1293,5172633493308612027649046307143839),(1294,108210298305266001851695142),(1295,1153060607526084765),(1296,6491133674458315069752083103498280),(1297,9335174030107749032093),(1299,77380587498732848476881044),(1300,1819512527668027438),(1301,25636626539),(1302,25636626491),(1304,1153060609606778989),(1305,14094897809210108141600),(1306,1139547611097112733),(1307,1026940575633997924),(1308,1112492474201571476),(1309,1603340298196131908),(1311,9445881522748665594029),(1312,66800715437450194964250757),(1313,1148557009375428796),(1314,3837337142482669436936),(1316,7748194937404771573581172024131628),(1317,9335169515514481582200),(1318,9445881505701805949087),(1321,74959267587872811111186552),(1322,9445881514501053210783),(1323,9150670547930928717944),(1325,1153060606586691772),(1327,9408965504507206557855),(1328,8707894651365222842565),(1330,210022760964158),(1331,1148557009912430780),(1332,76473745654667422102782136),(1333,1531349228101337141),(1334,77078245480477032680317118),(1336,103366442524835),(1337,1080983771162443888),(1338,846779546430898324),(1339,8412688185645274824836),(1340,9076838540037124849798),(1341,8412688189493968707782),(1342,88521356574736),(1343,27985027140),(1344,77380661420849022000029855),(1345,140204444623064),(1346,135805055565988),(1347,9076883578784056729766),(1348,126454307012628),(1349,170431214927919),(1350,62129185718345),(1351,1112492474403037348),(1352,14832050244),(1353,9408924974859943542960),(1354,2793593),(1355,841831266974871998401536868405),(1356,1148554810150936802),(1357,10804756496),(1358,2883613),(1359,846776247694729373),(1360,210564664803378),(1361,9224480046622554079378),(1362,9445872513900143747292),(1363,572019281995833406),(1365,8855464068462723014696),(1366,27716804681),(1367,237588),(1368,972878685253279879),(1369,1720444884228038718),(1370,34156213156234434437316640),(1371,1112515015532159109),(1372,2150158270771006118243477641142318),(1373,8376949637234183890902692103962668),(1374,1085493419445756077),(1375,8855193826645483528232),(1376,140754200355000),(1377,229254953140297),(1378,5369143325),(1379,129757876101284),(1380,828755250840313989),(1381,129757876101316),(1382,1139547611433148600),(1383,1860043277731438630),(1384,136905171460325),(1385,564556274737573840324605558884),(1386,434205),(1387,463926291855605780),(1389,9150413815810777915540),(1390,13134590746619634556964),(1391,9371702663459204046949),(1393,22951878729),(1394,1148544911861473446),(1395,136904701681775),(1396,6896831385947710751061103081963573),(1397,1010274537090788463253096251454),(1398,314467600280408664345076334612),(1399,2801731),(1401,8892159402078049992839),(1402,8892159398779313856648),(1403,1040457421158785193),(1404,9076870067985174880457),(1405,1148544913740783817),(1406,1085469776657326242),(1407,8449626707038980866180),(1408,1031427680908943508),(1409,9445881521099398504670),(1410,72844237712862870622011528),(1411,169328347856925),(1412,72844643581776435227148424),(1413,1040457421158686853),(1414,136905708085417),(1415,1148557009375502556),(1416,175929444253713),(1417,1842159169135198261),(1419,1121499673456427156),(1422,828755250840240273),(1423,633901773896662843122056077474),(1424,15385034957023351316500),(1425,633901773564436797811642835076),(1426,1139543212245663908),(1427,9335083949869938016388),(1429,508962289404682272),(1430,633902378470253114877558464674),(1431,69825901150249),(1432,767554864691482102360904613892),(1434,25636626542),(1435,75264044891632970000310436),(1436,206716306792489),(1437,23624032348),(1438,9408879935013365555335),(1439,229256362475573),(1440,169328817643540),(1442,13024725444152539914280),(1443,837766848812695697),(1444,127008962543780),(1445,306277763567206420),(1446,175930383761456),(1450,138549807693961),(1451,77078245219249010892857498),(1452,8892371076208741654664),(1453,1148548762367180998),(1454,435612942274136045206589969967216935288882),(1455,1148550411634393254),(1456,8707894651362471149736),(1457,8707894651363075195048),(1458,76473745654667421699965096),(1459,1961826285143662848711282489159144257267275085262732378162),(1460,224854557499413),(1461,1080990362527146057),(1462,210015244632155),(1463,9150346249170507038840),(1464,1116993873396269201),(1465,1468229559052206151),(1466,9408979025203304448222),(1467,13134550210374361751588),(1470,61146779990769587196180854342714753090),(1471,3006791),(1472,3763487111394867298308),(1473,1035920832222511120),(1474,15053020588592878321684),(1475,1116979029250982008),(1476,3763433053903607095300),(1477,297266165192032277),(1478,1139536614974202029),(1479,123321908047521454517403710),(1480,138551888052305),(1481,32039854985043497655377941),(1482,841831266569043630429194174517),(1484,762601289780525077914945159208),(1485,38387564232378273170440240),(1486,13577312605488242303024),(1487,6107168788),(1488,136905774579814),(1489,9445872508952139899081),(1492,1819512527802212393),(1494,1477237857684365380),(1495,9445872506201078988956),(1496,11363649242107862130708),(1497,8744747577974843482260),(1499,30226798274494133749325845),(1503,109961632350228),(1506,1396172513494868009),(1508,24763924560),(1512,3434459056914465999022404522191074362720165908),(1513,1630329),(1520,1540371276267053282),(1522,67103426665348848495616135),(1528,65289336793002422937124998),(1529,65289336793000772864376966),(1531,1860157078929653798),(1532,207266465169446),(1533,767554864691482109508132896772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fa43fc26d07a9 0x10ec21b80290aee 0x220e441863e8053 0x2a417c86ff0259) (w 0xd1c1a583e48dff 0xd2e0548b691702 0xa618080b30051 0xf9621b84b30875)) (q (w 0xcee065833b018d 0x28c259cb710e35 0x229e02987ce9123 0x22de180815f0875) (w 0x191a3b9c7730f9d 0x23961ea84a116d2 0x1db2479ca95124d 0x4d43ad8483164a))) (q (q (w 0x272c55548f5825e 0x23fe483878e91f3 0x243639384890e71 0x205a48ccadf0fe9) (w 0x22e249fc79f0912 0x117245cc76900ca 0xe1c229494f89de 0x1ebc244878888a7)) (q (w 0x1e4c24487fa92ef 0x26ee1808b0a933f 0x187c2fd86a70399 0xd724e0c23d027e) (w 0x14821aec8c3107a 0x12d44428baf06e2 0xfbc299891a9397 0x221625a8885137e)))) (q (q (q (w 0x23c24e9c47911e1 0x22ec36a49f588e2 0x228442c869907aa 0xfbc2bb891a8dab) (w 0x1bb41de804e9177 0x3fc06d80d700e2 0x171c258404f81f6 0x107409f88af05f2)) (q (w 0x23d43bd44b188e6 0x1a0a47ac4890306 0x246e00780070016 0x4444984291181) (w 0x1fbc23787e8941b 0x289624284f2942b 0x79e46081e71125 0x253a419c3171065))) (q (q (w 0x262a081c70012 0x18a2487c2fd121d 0x15ac2b986ed062e 0xffc42b45738efe) (w 0xffc2c046298b0a 0x71c376856d10af 0x228c3bf84e509c6 0x15ce2958572929f)) (q (w 0xc2c43280830ea5 0x7e411a8061067e 0x1bb428f8833062e 0x15cc2c083ff14ae) (w 0x18a445184bb129e 0x1ec456a873b1146 0x15643a942358bce 0x138c1af81c68ae7))))) (q (q (q (q (w 0x15ac2b6875d09ca 0xd7e25c84bb0a66 0x18a627084e313fd 0x71a432c4bb038d) (w 0x154c25584bb0586 0x7cc303494f94ce 0x249412a836d02d2 0x19ec31185cf0e02)) (q (w 0x15bc1a583db0cfa 0xaec09f812d0b8a 0xd7c2c0412d847a 0x4b40f9c3ef0b0a) (w 0x1e943a3894f0fce 0x1f8c3ee87690f6e 0x1fc211ac441046a 0x28be11a834b8bce))) (q (q (w 0x28f625d81dd0a31 0x1841e1822d1311 0xaec347811b0e36 0x1d4c27d811d047a) (w 0x15cc40d8ad50e76 0x179c3bf87b1027e 0xd2e517834b0522 0xa1c0e382c50e8d)) (q (w 0x1da42708553147a 0xf6c3f6858e8ae7 0xfdc1f8882d107a 0xaec12a812d0c1e) (w 0xa442b987e7047a 0x1e943ec813f046a 0x11041a587dd0f6e 0x36c03b86ec846b)))) (q (q (q (w 0x1de52580fb01fe 0x183c416883d15d5 0x8f44ac82590b8e 0x174453434b8576) (w 0x28c07d80c701ae 0xfbc1fb811d0696 0x110413d812d0ea6 0x4fc3f187cd100e)) (q (w 0x16b440d8ad50e76 0x8d42d887b10fe2 0x46c448834a8ae7 0x4b408e868f07ee) (w 0x9ec3a9823d0576 0x2b5439d85730522 0x1ec43f8881b027e 0x16c42d688070f9a))) (q (q (w 0x2be211ac441046a 0x7e428c457389c6 0x14ac332857e8f6f 0x200423683dd0aaa) (w 0xba23f6c7e70fea 0x1f643ed889188da 0x2a0c53384a907ba 0x1fb611a85b10fda)) (q (w 0x1ed4453c8771505 0x27045e247ed8fda 0x4b2517c2bb1313 0x2244523c4550fee) (w 0xc341dd889e9123 0xf741ff8b2f146e 0xfbc44887e90e62 0x15fc2c084a90972)))))) (q (q (q (q (q (w 0x1702448cad50b62 0x22462d888910a56 0x293e3ec8a2f0fb5 0x22463f682351122) (w 0x227c1ff83bb1021 0x1ca4295857f0b02 0x13241fd85551746 0x2cbc092830d10ee)) (q (w 0x11b43d087ab0b62 0x1e9c0b682bb083a 0x1fb444887a90f4a 0x11b450747ed846a) (w 0x184c254869b1023 0x224609f825b114a 0x1eda452c4eb0a2d 0xf7454147b7840a))) (q (q (w 0x29463ed8801141f 0x184c10b85fb0321 0x270405482551662 0x203c448823d02da) (w 0x16c42aa8a830a56 0x2966236813f08aa 0x1cbc3a389f909f5 0x1da43f3853d15aa)) (q (w 0x29661488a5907ba 0x29643ec8a0f0fe9 0x233c38a4a5194a2 0x1a3c1a5811b0146) (w 0x1d2c11e82bb07ee 0x4fc22a87f7148e 0x296614883dd145e 0x25e438980a3119d)))) (q (q (q (w 0x232c1ee861b0236 0x8f415d816d178a 0xa4452c87e90e92 0x8d45288a4f08aa) (w 0x21b44b74a4f8fda 0x21b615d88cb05ae 0x233c1168081012d 0x46c38680610786)) (q (w 0x1d1439484fb10da 0x1d7c148887707f6 0x1ed43d087ab0f4a 0x1ea4236816d114e) (w 0x8d43f68a4f0f4e 0x183c1f888ac812f 0x22ac12c856f05ea 0xdb23f6c23d12b2))) (q (q (w 0x2a4598821711b2 0x8f40b689c10fda 0x1fc43fe813f08da 0x25c40387cd0f62) (w 0x76c2904097846a 0x2d8421c8339042f 0x247c53084211596 0x26fa11ac4211596)) (q (w 0x12d4295852d16c6 0x2fec5e2486d8b62 0x19c409c813d0c46 0x229e11e83d50ade) (w 0x15a43358a8109f5 0x1a3420f48cb896a 0xaec4928621171e 0x2a45b488cb0fce))))) (q (q (q (q (w 0x2b543978747114e 0x1f743b487db02da 0xfbc212845507ba 0x155425a8b65046a) (w 0x21dc04b85b110da 0x25c2d8886d0aaa 0x2d8410b8438883f 0x15fc1ff853314ae)) (q (w 0x10e210bc4b50b0a 0x1bb246ccb6103b6 0x10041ff8a57114a 0x13ec5b08533154a) (w 0x1dfc25a82170556 0x85c56a873a842f 0x107c3d887e3012e 0x15ac1ff8582842f))) (q (q (w 0x25ee0b3897a914b 0x2f14489864507b5 0xaec30d86750df6 0x1f3c3ba81608c8b) (w 0xcec02e80530432 0x25e4051811d018e 0x9ec11e87530c8a 0x16b440d8ad50e76)) (q (w 0x1f343d887e3042e 0x25e04b8425083e 0x58612b89751041 0x233c496811b0e15) (w 0x75444f80a3061a 0xffc2b283810776 0x15fc451858107de 0x1e543c8878b0f1e)))) (q (q (q (w 0x85e3a18ad50e4e 0x58611e816103a9 0x174029898d0cfd 0xa440b080a30192) (w 0x14bc298879f042e 0x1d0c2aa8a830a56 0x1e4c42387271136 0x1e543c485e715aa)) (q (w 0x1e443c785b10f16 0x85e423855482c3 0x1e6c2d8816110da 0x8fc2fc4097812e) (w 0x27ba0b0c2570a4e 0xc4434e864b1166 0x203c3bb88e70346 0x115418f87f51002))) (q (q (w 0x162415b89a88347 0x4fc337433b8b1a 0x107e45387e88777 0x13ec2c0894f07de) (w 0x2b5439887491502 0x1db43fa85690a7a 0x11542d88a250fd6 0xeee24283ba8bf3)) (q (w 0x1db43fa894f0e91 0x231c1dd46458b62 0x19be2d884a906be 0x15ac45186290eb9) (w 0x19ac2bf873f0a66 0x29c2d886450cde 0xfbc42646298bf2 0x191624283bb0346))))))) (q (q (q (q (q (q (w 0x1d24337c2c31421 0x1fa429e84790b42 0x12ec322876d0fea 0x19162fc85b10952) (w 0x19ac3fa84850345 0x17e42d886290c8a 0x1a7c2e789048c53 0x121409f82f1086a)) (q (w 0x13ec4fc87488c8b 0x19fe3b687f50e62 0x173c4da852704a9 0x2a5c2e3867113ee) (w 0x1b6424c864b175a 0x121409f82f10c8a 0x19fa322c0a908aa 0xa4432287f50a7a))) (q (q (w 0x17e631485f9014e 0x157c40f8bad1289 0x20b441e88090ca2 0xfbc34b869d0b02) (w 0x4fc24283bb086a 0x20f4434443585e2 0x157c49d86670c53 0x12a42c2857f07de)) (q (w 0x19141278297086a 0x16c427c848509e6 0x163c0b486ba886b 0x188c416883d11aa) (w 0x2da417b86710cce 0x28dc1c0887f0152 0xd7c2c083ef07fe 0xaec3f584f90882)))) (q (q (q (w 0x2b5439888a3047a 0xc4459742f78b62 0x14cc5048a3686bf 0x1fa417b857f114a) (w 0x10d439888a306be 0x17e456a84550b62 0x121432284f285ef 0x1a141c2803e886b)) (q (w 0x21cc20886810402 0x3a403683a10142 0x20411680931342 0xa44495811b0e26) (w 0x1b608e876d09f6 0x25a416a818b13dd 0x19d433c863510b2 0xc3c46a83db0cfa))) (q (q (w 0xaec1e789f7171e 0x8f41af833116d2 0x14e429b806c8127 0x2b0448f875d018a) (w 0x1fa427280a30126 0xaec1af84fb0662 0x1db43988749047a 0xbdc14884350fd6)) (q (w 0x11542d885f915aa 0x22fc4ae87a880db 0x12a433a83ef103e 0x15a453388430b02) (w 0x59c22f40a18b62 0x163c18688d50992 0x20b441e83db12de 0xaec33886670c46))))) (q (q (q (q (w 0x3a40f9893a81d3 0x2843da87170f52 0xc7c4a187a70b62 0x12a418682388143) (w 0x268428c8b5f0742 0xa1c0e381fb0402 0x13842a9841b147a 0x26b20c5c5b10e1e)) (q (w 0x5b41c683f91716 0x121422a87a90ece 0x259421e41f38f4e 0x117c299841b02ce) (w 0x21f4272830d0eba 0x1ca400a814109f6 0x3a442283fb0156 0x2840f9818b0f6a))) (q (q (w 0x1eac3d38943090a 0xc7c22a806d0ebe 0xeea036c5b1012e 0x299c2c084a907de) (w 0x8f40e640a18ad2 0x6ca0c5c13f1002 0x14cc21b843914b6 0x6ce25a85b1137e)) (q (w 0x46c38a80811609 0x232c40082bb1256 0x1ccc3a584fb01ea 0xa441f7877115aa) (w 0x1144077825483e7 0x10dc21f841b026e 0x230c410828281df 0x19c43338623105a)))) (q (q (q (w 0x1b0407782ed07a2 0x13e411e816d16d2 0x115414883ef096a 0x11e418886b506be) (w 0xfbc06280c303e6 0x6cc2d885570aaa 0x12d45b28235063e 0x1aa2062c5b110da)) (q (w 0xda41d082ed12c6 0x7842648521087e 0x232c1568a3d03ba 0x1ed42d082870e8a) (w 0x1ea437c847906be 0x8d40d980c50ebe 0x1b425a8b6510da 0x1b62d88097063e))) (q (q (w 0xe042c0856b0ac9 0x3a449d8a9707de 0x16c4451894f0f3e 0xbc43c5875b0f2a) (w 0x3163a18ad50e4e 0x2da45c48b8f11a9 0x27e4054879f0576 0xa4427d8b4b03da)) (q (w 0x1e54220853f018a 0x8f4178878b0eb6 0x3163a18ad50e4e 0x1e4a077c46b04a1) (w 0x1e242d880ef018a 0x145c1c7810c818b 0x13ec2b284eb0112 0x1c9c076840107fe)))))) (q (q (q (q (q (w 0x15540618ad50e86 0x2d9443681b3159a 0x1d6c0628791096a 0xc7c2d8806d0f12) (w 0x1944313406d812e 0x2482062c2f1090a 0x1714302820f02d2 0x17f451280a90b7e)) (q (w 0x954149836d090a 0xbc434e89290a4e 0x201c3e680c50c2a 0xc3c26d40ed827e) (w 0xc459189ca81df 0x10dc21c88d903c2 0x43625a842116c2 0x12d4335835f1035))) (q (q (w 0x6ce3fe80ed0fe2 0x47406980f30195 0x2b543a9881b0e76 0xc440d9827b165e) (w 0x3b43f8810d0ffa 0x1b41ef87b10f36 0x1d3a079c097063e 0xf441ed80a9061e)) (q (w 0x1bf442c867707ae 0x146c26484a30df6 0xc4183836f0802 0x10e446c82ab05da) (w 0xc7c2108b61086e 0xfc4524410d896a 0x6ce2e885ed07ee 0x6cc12b85250a9d)))) (q (q (q (w 0x4341af87fc8367 0x16b440d8ad50e76 0x1fc43e6880701e6 0x25c3d8879b01da) (w 0x17b4375406d80da 0x1dba076c5cf012f 0x3ce40b87f508fe 0x216a086c5e70fcd)) (q (w 0x149c53984330702 0x4fc3b7856f08fe 0xb841ea866d0d36 0x7ce2f387d883bb) (w 0x43453384a903ba 0x7761ea88490882 0x199c41e8737125d 0x96c2b7822d87aa))) (q (q (w 0x19c42e7813f046b 0x9460f9823987aa 0x179c34141dd83ba 0x1e003800f0016) (w 0x2dd420485e70e8d 0xa0e29f810d09da 0xa1e2ff8917032d 0xf6c496867d0236)) (q (w 0x11fc111813f08aa 0x1f82156c4551702 0x7cc15682f78bce 0x110405480070702) (w 0x96c09f81f2800f 0x77433882910b9e 0x1bd2003c00707aa 0x205c40087d5101e))))) (q (q (q (q (w 0x204423f87fa83bb 0x77453384a9085e 0x96c2b782930a4e 0x19b434d85ff027e) (w 0xf5433885cf0bda 0x11fc23687fa83bb 0x77609f81dd0dfe 0x11540ee87eb083d)) (q (w 0x19c42e782348663 0x2db4331423587aa 0x132c1d7899106ba 0x4fc3f787e908e6) (w 0xb845158411046a 0x199c41e83310ba2 0x173c2f688590d0e 0x1baa198c3d50ce2))) (q (q (w 0x1db43dd84fb03da 0xa4412d813f0fd6 0x19c42e785ed0662 0x48c064433187aa) (w 0x12a44aa871500c2 0x200423f8a6707ba 0x299a1aec7fb0fb6 0xda623688170cca)) (q (w 0x5b417484ad1661 0x203c1c2c23d1382 0xe3623684550152 0x20444aa82870d3d) (w 0x88c1c68a670952 0x28c1ae846d06d2 0xa1e09f84550152 0xa1c1aeca2f148d)))) (q (q (q (w 0x27c0f580f6850f 0x15a429e893914ce 0x168c3818ab283d7 0x7ac3fa82bb06d3) (w 0x1fbc3f48749023a 0xa1e0518423050e 0x20b434686470941 0x954307861516d2)) (q (w 0x4fc1488455047a 0xe361c68816871f 0x29cc1cd82b31311 0x5b446d43a18a7a) (w 0xe3c1c683a1047a 0x1c19882870522 0x1b41f783ff0802 0xe6c16287488743))) (q (q (w 0x28dc3fa84fb0a7a 0xcc414383a10eda 0xfbc1ff8401000e 0xef404a43a180da) (w 0x1c4c0448061075f 0x11cc26581d10e92 0x1fbc51b87e909f6 0xe841ae87d90eda)) (q (w 0xcc414380f101ea 0xfbc1ff8401000e 0x12a407940f180da 0x2d02079c5850efa) (w 0x15ac00340f58522 0x173c07a858101e6 0x1e12883d50ce2 0x1d74079c6c51179)))))))) (q (q (q (q (q (q (q (w 0x205c111847f0daa 0x160425485330ad2 0x103c43042518b0a 0xcc623f88b1050f) (w 0x15a42be84a905ee 0x1b241288291021a 0x7cc12880f50c26 0xf6c4f5888284a3)) (q (w 0x11fc36a86750d8a 0xfc422a82f70446 0x1614254844107ee 0x18fc20787588743) (w 0xbdc111847f1162 0x11041f883db1456 0x22cc22a83d705ea 0x1854416883d0d92))) (q (q (w 0xa4412d860f0c26 0x7cc1d0c13f0742 0x3c4036800704a2 0x19c41488826800f) (w 0x77609f83d503ba 0x20043ea880f0961 0x9462c08569102e 0x17ec30788c30315)) (q (w 0x62e09f825b0c26 0x224425483310ff5 0x7740c585690afa 0x4fc12d86130d92) (w 0x62e0ee82510522 0x132428180ed0d9d 0x167c20682c51302 0x12a41a8835303da)))) (q (q (q (w 0x15f4377829109f6 0x11cc2b4853d0b02 0x1fbc3f487f50446 0x62c3f5876d0f76) (w 0x94619787fa83bb 0xf6c4f589911105 0x19d436286fb08aa 0x944111847f0daa)) (q (w 0x140a128c3f707e2 0x94411c432f8d8a 0x16142c084a90abe 0x20f4515834a8473) (w 0xf5c17a84550c1e 0x4fc12d86151166 0x23b211cc2390522 0x16142c084a90abe))) (q (q (w 0x4e42e786ea84a3 0xcc61ea82350ce2 0x65c00f88210c75 0x1042ff87d7105a) (w 0x25436786c50d86 0x12a41be83730a06 0x1eec3f5857d0dde 0x132c0e887130446)) (q (w 0x1c0a1ddc7ef08e6 0xeec2af858901da 0x20419883f707e2 0x94414884fb03da) (w 0x7443a48713023e 0x1fa411184730996 0x1fac3b687bb0fde 0x1b400381dd0472))))) (q (q (q (q (w 0x40407c400781e2 0x26045ba840d020e 0x4cc09a8aa281db 0x3b427784fb001a) (w 0x15f4377835306fa 0xa0c08685690b02 0xab2006c53f0146 0x94424d84d10342)) (q (w 0x11fc11184550152 0x13445e485088203 0x11fc11182ad074e 0x1b643178b4c820f) (w 0x4041488107079e 0xbdc111847f001a 0x36054844103e6 0x205c400847f05d1))) (q (q (w 0x16142c084a90ad2 0x11b451882e8820f 0x4ce40b87fb0ad2 0x2044076869901e5) (w 0x12a41a8835306fa 0x15a429e857d0dde 0x4fc051838f071a 0x3ce099847f0446)) (q (w 0xb740cb811b122d 0xf3c36c862f0bee 0xa4409f845501e6 0x2a4099847f0446) (w 0x3c4003800d020e 0x27c43940f380da 0x3b43a4859d09ea 0xd441a9837d0b3e)))) (q (q (q (w 0x15a429e857d0dde 0x108c05180f30fea 0x1b40788007001a 0x41e51787fa81e7) (w 0x88c08084cb04a1 0xb3c48b410188fe 0x1b642fb8687032e 0x115405481010522)) (q (w 0x41c23f8223027e 0x1c4a080c35d079e 0x7443a48133919e 0x1fa41ee84730996) (w 0x3cc08087d90fde 0x3c400380a3001a 0x12a43b7400780da 0x1ce439f847f14ce))) (q (q (w 0x4fc12d82910532 0xb72006c6710b9e 0x1cc411182990232 0x19c431a800d0fde) (w 0x3c64938738801b 0x3449385e70e5d 0x8d41f783a081e7 0x1b407981f3027e)) (q (w 0xfbc0c540f3800e 0x40600683d514d6 0x4fc11a83ef0471 0x2b5439841018202) (w 0x1c03680f30202 0x179c1c2873281e7 0x1cbc398873508fe 0x29c05484550e72)))))) (q (q (q (q (q (w 0x1e036800701e6 0x161436a84a9065d 0x20ac56e40f388fe 0x95c14080008203) (w 0x188c2e786d11516 0x15bc3388667028a 0x1e2c3ca83ef07aa 0x611e8959083a)) (q (w 0x27c4c084f510e5 0x1bbc27d8353058a 0x14f43a180010b02 0x108c3ad879f0ad2) (w 0x1e3c3c885e70f26 0x179c3c98467095e 0x1e443c587950f1e 0x2abc39340018f32))) (q (q (w 0xb141cd40018002 0x10040f5856509f6 0x51629e875b07fe 0xdf41a9809f01f1) (w 0x14f40a2857d0dde 0xaec09441458ad2 0x1d0c44d81450f3e 0x8f4393878b0f2a)) (q (w 0x2da43cc879108ce 0x29c2f387930846 0x1e3c3c580010146 0x2fc2000c06d000e) (w 0x65c02083410632 0xbb4309811d0bf6 0x8f445582590eae 0x1fb2003c3dd0f0e)))) (q (q (q (w 0x1c4008129827e 0x203c111847f027e 0x257c4ad87e70faa 0x25fc50c40078b56) (w 0xfdc1a541459456 0x200c0c5c13f046a 0x18fa0eec4550fde 0x1b241ed850909a2)) (q (w 0x103c3078613105a 0x4fc11188b104b6 0xadc4c941eb88fe 0x20b455d869b1042) (w 0xb1c12c860f0c26 0x40417c816b095a 0x107426588af0046 0xfdc23f81450446))) (q (q (w 0x8e09f823507e2 0x4fc23f81450315 0x1a02080c1dd08aa 0x4c03080ad0856) (w 0xfdc31c8713119e 0x1d241ea83d70b36 0x1f641ee80e90576 0x1fa4239818882d7)) (q (w 0x77408087eb02d6 0x1714514410188aa 0x1e080800682d7 0x62a006c00d1309) (w 0x2b5439587310e6a 0x16ac0368007001a 0x186448940078002 0x3615c81691246))))) (q (q (q (q (w 0x236c450862f13e1 0x88c2e28a2904aa 0x406006823d027e 0x203c0c4c4550152) (w 0x16ac4af895b0317 0xea451482d883bb 0x1c644eb81690236 0x2e3c46789f7124a)) (q (w 0xaec1e78b690b8a 0x2a40518441025a 0x11543a887e107ba 0x164a083c1071006) (w 0x514080412d89a6 0x2a422a847f027e 0x4ca083c107028b 0xf7415d87490b36))) (q (q (w 0x77408387d90fde 0x403680070146 0x8c43118660800f 0xd2c2c784290e06) (w 0x6141a383a709a2 0x1e544ac82bb03aa 0x1e7c3c887990f16 0x166c467870a820f)) (q (w 0x4ce42382bb0e86 0x1e643cf81070146 0x42d580070f1e 0x12fc3ef400180da) (w 0x1adc40b400780d6 0x7b4443406b8fc2 0x13044ff81c70702 0x16042c2856b0ada)))) (q (q (q (w 0xac14882970526 0x10943c387d5101e 0x41e2b685e08057 0xac25486c5050d) (w 0xfc4003857d12f2 0x229c29583ef07ee 0xf742398555047a 0x1094407810d1002)) (q (w 0x1ac35b84550446 0x15bc09e8b808057 0xe9c11e88a707b6 0x216441686870822) (w 0x4363ee83d50cce 0x1f6c1ed847307d9 0x184c255882d0bf6 0x8f412b87470c1e))) (q (q (w 0x1604397829109f6 0x15a408683ef07f2 0x109401587690fce 0x4036806b08aa) (w 0xb6c15c844e8057 0x25e4149862f0d0e 0x1ae11e88cd047a 0x186c33a81d90d29)) (q (w 0x233c4bc80b3015a 0x1f9c030823d0faa 0xbb441689e2821b 0xb3412b8b4b0c1e) (w 0x46c38f8061021a 0x203c3ea87e700d6 0x1d5c56a873f0446 0xad455c410d847a))))))) (q (q (q (q (q (q (w 0xb6c16e87610572 0x1f9c1ee810c83b3 0x109401585ab12be 0x263434a402b8002) (w 0x474064805d00a6 0x155429785310eae 0x14e3f3873f07ba 0x43625f84010af9)) (q (w 0x78c20384091235 0x1cbc3a3811d021a 0x15a405385c10ed2 0x29c05180530a7a) (w 0x1c7a029c02b0002 0x1d5c2cd81dd919e 0xb7408d81dc83e7 0x4e412a88a10c5e))) (q (q (w 0xae415a8a290c0e 0x88c40785c503e6 0x1f9c1ee823d0eae 0x115402985ab12be) (w 0xae01580a30152 0x1e7c2d5853d042d 0x25e430d402b8056 0x188c40484d880a7)) (q (w 0x8d411686710cce 0xa4c2c083ef07aa 0x21a42af84550522 0x25e431786fb05aa) (w 0x77622a823d0576 0x24920f9c673031d 0x134c0b4858f0c3a 0x1fea10bc5c51452)))) (q (q (q (w 0x1bec5e2858f15ce 0x8f415d89790c36 0x141a116c455084a 0x1acc4c1868b06d6) (w 0x18242278b9f125e 0x115415e82cd0b86 0x172a118c293052e 0x81c4e886fb081e)) (q (w 0x88c23984cb1566 0x18242688b848473 0xf52118c231059a 0x9b4268860913ee) (w 0x163c14b829302d2 0x1bec16a89251456 0xda44bc862f0c36 0x8b4111823d0576))) (q (q (w 0x2aca116c455084a 0x1a8c4bc87930df6 0x8f415d87431136 0x161c212822d0f32) (w 0x8c2116c45515aa 0xaf415b8455052e 0x7c44378bc48463 0x233c35187190ff6)) (q (w 0xf743a8811d0576 0x161c3f087990e72 0x85a128c0a70146 0x28aa10bc4550152) (w 0x85c24f849d1542 0x2acc2ca4217849e 0x20b441e83db0b1e 0x2a410b82d50c5a))))) (q (q (q (q (w 0x85e15d822308aa 0x94410b81330f1d 0x4015822d0146 0x21dc2aa400180da) (w 0xae00087b50a7a 0x133c35581430321 0x1ea415d82388267 0x1ebc3d285e7042f)) (q (w 0x93e467870c845b 0x1ea4239874503a2 0x28c43b85e70eca 0xac3d787a5045a) (w 0xae000878900da 0x276c18c8bf3138d 0x18409088cf0d46 0xaec2cd87450e1a))) (q (q (w 0x85c3da87af0ebe 0x1ed43d787a510ee 0x93c3a241d18b56 0x28c43b82bb0b36) (w 0x1ed43d787a503a2 0x43c4802b0b56 0x101c539400180da 0x1d4439c810d03c6)) (q (w 0x22d406184ed15aa 0x15a43bd891f15a2 0x160414881608057 0xf541eb83ef05e6) (w 0x173c42c86a70bda 0x207c33e86750cf2 0xac3fd84790622 0x200c3e488170ad2)))) (q (q (q (w 0xf520b0ca250fde 0x173c42c80f5118e 0x18520e8c6cf0d8a 0x15f407a83ef11c2) (w 0x74428584a914ce 0x122c51287f50ad2 0xe5a0e8c3b10446 0xf5c17683e5000a)) (q (w 0x132450186c510b2 0x14fc0e8842115a2 0x7461d8848b063e 0x20042b480f50b01) (w 0x20b41ea881f07de 0x1b1436185cf10b2 0x173c2f640f58d9e 0xfdc1f8867d0f02))) (q (q (w 0x2894084881f099a 0xb143a5421788aa 0x1dc4533898109f6 0x85c5d088010e66) (w 0x142c28484a90992 0x88c56281d101ea 0x3d60b0848b0762 0x1fbc05082910869)) (q (w 0x2f12015c8170056 0x188c23c85a10566 0x1fec0b0c81f0cfa 0xae40b853d0056) (w 0x6820c5c18b0fe9 0x1b145d6841113d6 0xa4436c864b0d0e 0x122c22a82f10142)))))) (q (q (q (q (q (w 0x13ea050c2230762 0x8b63a081d18956 0x104408a83ef0e92 0x2602127c76d082e) (w 0x12a42648a670376 0x1b2428585090377 0x93c348868b0c6a 0x28c0c580a10e62)) (q (w 0x88c1d8848b014e 0x127c59f424f8a7e 0xcb45b48bb713ee 0x1a3420883cf175a) (w 0x1b1436386cd0c9a 0x109456884c91406 0xec42458455049e 0x94648e881e849f))) (q (q (w 0x14f405081610fd1 0x286127848b0346 0xc4440f83cf105d 0x142a0b0c3b10212) (w 0x160425483ef1792 0x252a0d1c56914ce 0xb14445839b080e 0x4343a581a309f6)) (q (w 0x200439987710ad2 0x93c05081611742 0xac24583b10446 0x1602015c0f5014e) (w 0x10441f7874303a2 0x2ba2050c5690eb6 0x1a1c42c847d05e2 0x215a07ac6890c9a)))) (q (q (q (w 0x13b4277856509f6 0x3d43c88ad1021a 0x1e2c3ad87950142 0xec456287270ad2) (w 0x133411f88868143 0x140412b81ed043e 0x12a414884fb0a16 0x15f42c085cf0d92)) (q (w 0xfdc1f8867d0cf2 0x207c238816107de 0x1e5405087930212 0x1c9c2b4878b0eb6) (w 0x1e643cf83b1158a 0x41c2c2402b8056 0x2182050c4fb0b02 0x13443bc41078952))) (q (q (w 0xfc415d822f040e 0x1fbc32e83b10446 0x115451289510fd6 0x88c15d8206821b) (w 0x1a8c3a8848b0762 0x2b4456084c90186 0x4340e8c587123e 0x1fa447887ee821b)) (q (w 0x157c446421f92a2 0x17b40f6833b0366 0xfc42e787010142 0x19f433d83ef07ee) (w 0x1fec188881f0ba2 0x221a0d9c77b1006 0x8fe2e7838b0bda 0x8bc51482f30b89))))) (q (q (q (q (w 0x1dc405081ed0126 0x122c47883ef0fee 0x87c22a81b30cba 0x274c39941b3944a) (w 0x2b5408681b30e72 0x6643fb410d8056 0x66624d849d13d6 0x8f40b689010cf9)) (q (w 0x129a0d9c7fb103e 0xdb414889450702 0x10c4293852304aa 0x31438086150d3a) (w 0x1fbc08e813f05e2 0x200c0e8875112a2 0x110422a80a70146 0xf4411e8960843f))) (q (q (w 0x217c343868510b2 0x2e4a0bfc45502fe 0xf3c1fb83f10c92 0x5143f5824f82fe) (w 0x2522141c48b08aa 0xa1e18783a50716 0x1cc210fc283043d 0x74410f8739028a)) (q (w 0x516015810d014e 0x88c0cc8455049d 0xac0a281b30916 0x2814023410d821a) (w 0x19c42eb803d0b9e 0x242c1eb82cf13ee 0x11f417880f5050e 0x1d0a01ec65d07e2)))) (q (q (q (w 0x247c56080c30d46 0x161c01e80478f22 0x4343cc878b0f2a 0x27d43c940c38056) (w 0x4343cc80c301eb 0x11f432b40c38056 0x1e542c38047028b 0x30c07a87990f16)) (q (w 0xae015810d0f32 0x4742bc80b313b1 0x1d5c56583e50876 0x21641eb812b05da) (w 0x2b442648a030d8a 0x11e2d5895f0842 0x1b245ce82170a15 0x88c245881f0cf2))) (q (q (w 0x11c40080c38762 0x1cfc2458a250fea 0x16ac4af83b1158a 0xfc45d68b92808f) (w 0x1a3420883cf07ee 0x122c36386cd0c9a 0x2b440c5410d8762 0x4ac0b088008257)) (q (w 0x11c0868b9d0992 0x1f54407848b0446 0x1a8a023c5ab12be 0x5863a8812b823a) (w 0xb345d688ef1465 0xdb412a858d128a 0x1a7421885270a46 0xbc406287010c2a))))))))) (q (q (q (q (q (q (q (q (w 0x4ac4a887ef027e 0x1ce40d987510882 0x16ac40187c915aa 0x8fa062c02b008e) (w 0x1b3c36182b7057a 0x88c2458b9d040e 0x20f4515418b8762 0x122c5ce818b0d86)) (q (w 0x28a4049418b8446 0x126c26984d10c4a 0x19741fb83f10316 0x2e4a0c5c04708aa) (w 0x280c1fb83f109a2 0x1154245810d02fe 0x22044f5410d8762 0x88c245810d1456))) (q (q (w 0xe2c26889ae821b 0x4340c5417f874a 0x11e0158047018a 0x3163a1889b0d45) (w 0x11c40c5c7910f26 0x1e642d58ad508fa 0x62a0d9c0470056 0x1e540d9803d11e2)) (q (w 0x16ac3cf8ad50f16 0xf602387990056 0x5143c880c501e9 0x1e643cf8ad5007a) (w 0x16ac02387950f16 0x6ec430402b8056 0x19b431a86c91406 0x14f42d582230ce2)))) (q (q (q (w 0x11e2128844807b 0x105c27d81190e51 0x1a342d5875f0346 0x13242778a030d9a) (w 0x20e2062c22315a2 0x19e41f786c9020e 0xec424583db0212 0x3d63d4831f0df2)) (q (w 0x122c01e80c51089 0x1ebc3da80f50762 0x1b4000802b0f12 0x13ec27780ec820f) (w 0x1ca41a8835306fa 0xfe441c85810dde 0x3143d3893b07de 0x15a4245875f007a))) (q (q (w 0xec43da853d0b56 0x41c05187af01ea 0x4036802b0f12 0x12b443889fc807b) (w 0x1a1c5ce886109a6 0x2164312883d0d92 0xfdc1f886670cda 0x1e843d58a8d008e)) (q (w 0xec4111848b02fe 0x132415d8b9a808f 0x11c062c7a715a2 0x1ebc24587250446) (w 0xff449a87d2808f 0x2a341fc80ab002a 0x88c24587a105e2 0x1c941118047018a))))) (q (q (q (q (w 0xff2023c7af0916 0x194c05580c58bfe 0xbc4503833307ea 0x1e24023803c81db) (w 0x603680010056 0x225456a842d0dad 0x1c25586ed132e 0x2bec2a085690efe)) (q (w 0x203421b40078842 0x15dc1ff84010872 0xf64a081c68057 0x249c14c81191095) (w 0x1fc44ac8100808f 0x1b440987cd100e 0x3d600087b10f36 0x12fc4cb8a5f0079))) (q (q (w 0x15a43bf85830982 0x4742108afb0056 0x15e41558b608057 0x1084003803d8056) (w 0x11c39d87e301ea 0x1e6c03688130446 0x43a980010f62 0x1f344038128800f)) (q (w 0x3d63d8879b0ffa 0x22843eb882117a1 0xb74316862f105a 0x201c0354101973e) (w 0x1e6c40982230f9a 0x400380f50f62 0x1c41bf406b80da 0x12fc17e84010782)))) (q (q (q (w 0x1fc10a8336820f 0x25e45c3862f0c36 0x229c1f780d3018e 0x41c4cb827b047a) (w 0x45408d871b00c2 0x1f8c3e6880700d6 0x204c11180470e76 0x1fc43fe87b10f36)) (q (w 0x4036800701ea 0x440d80010ea6 0x204c4038188800f 0x292c01e80d2808f) (w 0x1fc43a9842115f6 0x206c3cd806d008e 0x43d880a70e76 0x46c43182dc807b))) (q (q (w 0x160c38d8291076e 0x265c52584bf020e 0x2cc2023c5690812 0x94c14b81910c32) (w 0x952035c16d047a 0x20c44508b310272 0x5b411e862d0c5e 0x65409c861081a7)) (q (w 0xad415c80490c0a 0x34c16e82d50236 0x16fc2dc85d300d6 0x1ff4239823d02da) (w 0x88c3e68807007a 0x1f8c3cd806d1026 0x43d880070152 0xa4c09680f2800f)))))) (q (q (q (q (q (w 0xfc40f58291052e 0x4fc11a83ef07ee 0xef408b403d8446 0xf40ee4049862e) (w 0x88c3e688070882 0xf62c385b71026 0x1b24207882116f9 0x183c3098101105a)) (q (w 0xcc404b83f707e2 0x8c11c82bd0462 0xf43fe84730996 0x204c11187cd100e) (w 0x400387b10f36 0x166c259402380da 0x1d4c08e827b0576 0x8c053873b0146))) (q (q (w 0x1ec40368813000e 0x166c38d40078002 0x2e1c514804d0572 0xbcc06580cf0b8a) (w 0x122c3e68807045e 0x1d4c08e831f07be 0x204c13d82990e76 0x1ec4003879b00da)) (q (w 0x2b8c2a340238002 0x8bc17985bd0d72 0x20b43648b9d0916 0x95c30786131062) (w 0x1ec43e68807047a 0x1e6c003848b0446 0x1104000806d1026 0x30c409403d8046)))) (q (q (q (w 0x1e6c036803d0ffa 0xf600080070f62 0x1f3440380930cb9 0x1c01e80231026) (w 0x403687b10f36 0x1d4c08e80ca8047 0x28c003831f07be 0x1ec401180a70e76)) (q (w 0x1f3a01ec00104f6 0x434409406b809a 0x21410581488127 0x4d411440978112) (w 0x34e16f86388187 0x2e02079c455122d 0xa7c2b840f585c2 0x4362d68b2c8203))) (q (q (w 0x20da08bc273134d 0x122c1da41299362 0x51613982ea825b 0x18fa0a4ca7104d5) (w 0xb840a6418985c2 0x62e276828a829b 0xc4a0d1c49904c5 0x9e406841b385c2)) (q (w 0x25e101809681a3 0xd520ddc2bf0481 0x16b437141d180c6 0x73609f81cc83bb) (w 0x2422073c11f01cd 0x9d40d341eb85c2 0x13e08f804e834f 0x1ea101c2a90161))))) (q (q (q (q (w 0x2b402c407b85e2 0x77615481dc80b3 0x7aa073c04d01cd 0x14fc56641eb9456) (w 0x85e13b899a842b 0x9dc560421f8fce 0x87e10f85ab0453 0x31a117c2771169)) (q (w 0x10454d873f016a 0x205c3e9812d03be 0x19b44b48277042a 0x1fd43bb848507ae) (w 0x13c2096c21f063e 0x2b4413b8215023a 0x1cfc08c86a48463 0x1b3434687570462))) (q (q (w 0x2b4424584c91406 0x9dc10a88170762 0x4b6117821f025a 0x4096822f0f3d) (w 0x199c0c38ace825b 0x1ddc4d28ad713aa 0x11e4188831f0fea 0x87e4af855c830f)) (q (w 0x12a42fb8a170b05 0x4dc29a897d0322 0xaa405a83d9162e 0x2abc39f423584ee) (w 0x9dc10f8223046a 0x1fd420e846d07ba 0x21d211ac7e702da 0x1c7a11fc2a9016a)))) (q (q (q (w 0x17f4558868d0832 0x4dc05781910d2a 0x18c2120ca8f10ea 0x15e416e843911c6) (w 0xfe43ab82410522 0x22dc11f873f0232 0x87c29684730446 0xf7413b89cf11ae)) (q (w 0x87e0b687e7046a 0x8d6566852d14d1 0x9dc05a8123018d 0x48c444873e8247) (w 0xd402080450e3e 0x205c188816d126e 0xc7c0c38277046a 0xd6400879f043e))) (q (q (w 0x230c108869b0265 0x19c4333866d0bfe 0x1afa022c41d02da 0x225c39741238586) (w 0xd2099c3ef07f2 0xd6000812d045e 0x2692096c68d0d49 0x9dc4e741878cd2)) (q (w 0x4120c5b1043f 0x98e23683ac849f 0x4943818527128d 0x1c52092c4cb1566) (w 0x166c13b83dd098e 0x9ae15d87fb0e96 0x8e4141caaf0e71 0xf7446b823f0576))))))) (q (q (q (q (q (q (w 0x85c127826b04ee 0x23da127c001006a 0xbd411d81b30ac2 0x2d41308b170c2e) (w 0xaec5978bbf0552 0x11b40b685b10fba 0x8543ed82350fb2 0x401a824f04ee)) (q (w 0x8ee02686828367 0x47438880c700ae 0x2efc2cd80b50406 0x1f843a382770576) (w 0x93c00080350366 0x166c263870a8367 0xaec12087990e86 0x6cc3c7884704ee))) (q (q (w 0xd8a0d9c0350002 0x2a240b68311030e 0x9dc11a8215146a 0x1bc44854187863e) (w 0x2692127c2f1151a 0x2e6a143c7ef01d2 0xa1c11182bb0f2e 0xaa405a8b170a72)) (q (w 0x1fba143c18712a2 0x227454e428b936e 0x93c14cc7310232 0x5fc15d8b9b0936) (w 0x68c41442ab8446 0x163426985230ac2 0x2694333883d0b1e 0xa1c155828a8347)))) (q (q (q (w 0xa1e0c3845512a2 0x2e6a0b0c58702c1 0xaae245822315ce 0xaac141416182c2) (w 0x61c15d828702c2 0xaae1af87fa850f 0x6641af824f0fd1 0xaac111895102fe)) (q (w 0x57c02686ca8333 0x2d41ec8203018e 0xd5c08c889c82bf 0x1c54090815f0e66) (w 0xaec1af859b0e96 0x6640afc2ab0446 0x11540c38277050e 0x22bc0b48142830f))) (q (q (w 0x148c2b188d50d56 0x7ac1ed41438a4a 0x666416883d0b8e 0x93e15d82d50c5a) (w 0x68c09b83d90515 0xc3c2918563115e 0x20b441e83db0b1a 0x1e420d1c9a50cce)) (q (w 0x1e6442c8235134a 0xc7c40f89f50cea 0xbc423e81a2850f 0x1c2c09086a30f22) (w 0x9dc10a87990b36 0x61c3c585870e86 0x9dc14341a38576 0x6cc0c381a30f26))))) (q (q (q (q (w 0x9e401ac001006a 0x22d458687e6830f 0x6743ab41a38a7e 0x1ed456a824d0fce) (w 0x67601a8187116a 0x16042c2856d10c9 0xc3447441b389f6 0x10a41a3834a849b)) (q (w 0x61622a81d5030a 0x166c3a8811d0e71 0xd6409385b11536 0x1f8455987da83ab) (w 0x2c8411a86a30df6 0x60408e81850fb2 0x7543ee872f0e8e 0x161c0c18ad504f2))) (q (q (w 0x9620eac4550576 0x173c42c89791082 0x672143c67d0cea 0x49a0eac03503aa) (w 0x1a3454e82cf1536 0x1ebc3b2858f0e02 0x9e443b899b068a 0x67415d81d50f4a)) (q (w 0x119c4ad419d806a 0x90410f8117102e 0x1f9c0a381a31002 0x20941258787101e) (w 0x68e01a819d04ea 0x904586823f0505 0x93455941d584ea 0x8fc0aa8a8914ee)))) (q (q (q (w 0x2c341ee8065166e 0xf4a10fc2751336 0x9d40ea821f00ca 0x1f6c23387e083ab) (w 0xf6411f85d5159a 0x51c13a8bbf0fb2 0x5ca10fc24b0fba 0x75410f83d30ed6)) (q (w 0x6740d182bb04ea 0x28ec0c04173806a 0x205c23e8180833b 0x75645a81a3901e) (w 0x203c1dc846b0301 0x9e40ea88b50b62 0x1cfa0eac03502e6 0x200456a87570256))) (q (q (w 0x1fd411a881708e2 0x60413c88b50f6a 0x75401a8173063e 0x75412e880e83ab) (w 0x8543d741d5806a 0x11f41b2821f8f52 0x60c13c845508d6 0x2694336869b033a)) (q (w 0x8d43f4424d85e2 0x4ac141425d842a 0x9743f787510ff6 0x27b2095c587063e) (w 0x8f433e85d1111e 0x2b343d3852b07b6 0x11540c185b1046a 0x11142c7425d8576)))))) (q (q (q (q (q (w 0x19ec3118701124a 0x9743d783db0cfa 0xaec18f812b0622 0x2b4c340412b849a) (w 0x116402f813704bb 0x1cc43898ac915da 0x1e9c56a859b0e92 0x2d22141c2bb0306)) (q (w 0x2372155c0e912da 0xbcc156c5b90bd2 0x1fdc5c1853b02fa 0x166c57681370556) (w 0xaec22a8183047a 0xade54d86a282fb 0x1c0434682cf153a 0x2b44264858f0e8a))) (q (q (w 0xa0c0be87a9057b 0x13e415d84550b0e 0x9340c3812b08e2 0x4ae01a817303aa) (w 0x1eac59f86fb1455 0x4ac0c0849f093a 0x2b32095c03503aa 0x6040d1846b1742)) (q (w 0x2fc2ad417d901e 0x55c2c881b7034a 0x1fd20c3c27507a6 0x854544417d82fa) (w 0x10cc09b83d90e72 0x1ae426d81b10c16 0x148c20883f70c1a 0x21a42c7830f064e)))) (q (q (q (w 0x2abc1ed88c51456 0x19b434d883d05e2 0x11f423588590d0e 0x199c41684550576) (w 0xc7c0c3817d134a 0x1a6c0ce882504ea 0x67617889a50cda 0x2dc05780bf04b9)) (q (w 0x14fc4ce80bb034e 0x1db43f582750fd2 0x288c3f740bb8f76 0x2ec188847106c6) (w 0x61c0ce87eb0302 0x5cc0958275063e 0x36c04f4035806a 0x230c2fd81cc813f))) (q (q (w 0x2fe12c860f0c26 0x1562095c62d05a5 0x1c8c30341738b5a 0xad422682b91142) (w 0xe04525822d12ae 0x4743bf83db062a 0x206c0b988130882 0x109405e8183030a)) (q (w 0xc7c1438ad50e76 0x8f440380230006 0x1f342de86410b8a 0x5bc01a87b112b2) (w 0x109456a873b023a 0x2f601a80230f62 0x206c40985ad08c9 0x2f43f1836508fa))))) (q (q (q (q (w 0x8c00181830f9a 0x2b5439d823d100e 0x2d2a05ec0350f62 0x19c4214862302ca) (w 0x20844fb83d50ade 0x25642e385c5050e 0x28fa0b2c23d08d6 0x250452681c709f6)) (q (w 0x26cc2d2416f8b5a 0x1ff20b9c4e70e12 0xc3e680bd02ca 0xd43d888070046) (w 0x59c2238448817b 0xf6c492858f061a 0x2c84143861b0df6 0x59615d823d0f9a))) (q (q (w 0x2c941f785330b05 0xc4440985d1096a 0x4dc15587fd08e2 0x14ec12b82590522) (w 0x201c00187cd02ca 0x59601a87f1047a 0x61625f80fd086d 0xa8c0c289971281)) (q (w 0x1504505809f0012 0x15a408e877f0842 0x16b41648a4a833b 0x7620d1c77f161e) (w 0x95c16582cd173e 0x4dc4a085cf16ba 0xf542b789970ce2 0x201c3e683ef0802)))) (q (q (q (w 0xd456a873b047a 0x11c08383208363 0x21ec3e74047932e 0x6de2968ab71416) (w 0xacc08884f50b52 0x6c402c894116ce 0x1942b4811d0efe 0x2084343861b0c5e)) (q (w 0x8f418f8b210cea 0x11c0ce87fd0f9a 0x59440d81a31026 0x1cec05e87f10046) (w 0x6c601a87b115aa 0x204c0d884710fc5 0x206c0ce87fd0346 0x1cec05e87f102ca))) (q (q (w 0x8c00187b115aa 0xd43a98035100e 0xbb41f985828047 0x24bc1eb80bd87de) (w 0x37e06f892e82cb 0xf5c1ed82ed1329 0x3d20d8c6710cfa 0x1d3a0eac4d10996)) (q (w 0x1bb403c83810026 0x144c25d84b9009e 0x9a451385350b06 0x3fc07d89e701b6) (w 0xaa43e6880707de 0x2dcc5bf84da80f3 0x9c41c381f50896 0x1a1c4b7858f0822)))))))) (q (q (q (q (w 0x199c42c8623107a 0x1e42e883d50ce2 0x1cec3a980b5023a 0x206c15d8023155e) (w 0xd44098425063e 0x1cec252875283b3 0x2bcc3e7422d955e 0xaa405c80b10292)) (q (w 0x2abc39d80b5049b 0x204c0ec827300ca 0x21a20ecc0350046 0x188c41e869b0286) (w 0x199c33682f90287 0xf541c080f50ce2 0x1d041f78a4b0ba2 0x1cec53e80b50552))) (q (q (w 0x16dc11c8aaf0b36 0xaec01187cd100e 0x11fc27c8425063e 0xd440d81d90ea6) (w 0x1dca12bc0350f36 0x97615480b90162 0x9cc23387fd0f86 0x76427c82570006)) (q (w 0xd40118807084a 0x108407487be83b3 0x160c41e880484af 0x24bc0b283ef0cce) (w 0xf5c37b896e82cb 0xcfc31182ed04e2 0x46c38d80610362 0x5b4597830d02ca)))) (q (q (w 0x1e6c15d82570ffa 0x295c40d877f022e 0x7643f884b5114a 0x1f0c01a80230552) (w 0x1241eb4165806a 0x287c08380e90dda 0x2abc11c873b0ffa 0x166c38d80610b6e)) (w 0x45c3cd81651026 0x1dfc01181d90fe2 0x12601a881b0576 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139547607003365496),(1,136350784110696),(3,1139509673046507592),(4,77077544414110445611589794),(5,119860593524871),(6,508962286787223593),(7,119860593524883),(8,991336),(16,8117540273316546453637),(17,139100301492244),(18,68915560935102388437680265),(20,5213205735017699707959269439807621),(21,349852647469154102441071668022392378335352),(23,1031448572904898709),(26,139104932003860),(27,113263121064073),(29,349852315060626723087780242079880021712917),(30,139100301885560),(34,6916581481334469716989435992997929),(35,42374274429361396038300830392501862513),(36,1144053407062884372),(39,41210530497153917227726117952742891640),(40,141298586435688),(41,93997672148147620855300116),(44,8191345248616664244371),(51,6789217063573515993140),(52,90717829898260),(53,9150242665829321703544),(54,1139543208956854392),(59,42041865914367792177240710894931050616),(60,23112760260769608978242381136458074660164453990493),(61,463926293130977321),(73,614090799720738960913690075157),(75,74357461319985226751139983),(78,55617081717369999735562260),(79,75566940541911071022358683),(80,77380587539282836839481501),(85,297266164587995140),(88,846777897163399315),(92,6936804533563372576901),(93,626472923923289546819256500324),(94,9335115476715791163461),(95,31133566336097861371199508),(96,32038969451238373185609732),(97,139103590178928),(98,15975348768584748933125),(104,9187239745015245242384),(105,450401749011308548),(111,633901773896694355119871098900),(113,11806195456741503901717),(114,66524480405536),(115,636378256888360178324358701191),(116,22886015103),(117,547232367410423296172934414472),(118,1182081069769888369595760321263255859551707144),(119,110620845065366719055847470),(120,1531355825171202101),(121,39583492415492),(122,459410047777693700),(126,7564052382712339865754),(128,77075699505508196780597405),(131,9335083938325132976273),(132,62129319936073),(134,77078356138414129206861986),(137,67103426624814251013980302),(139,9335083936124767641762),(145,42540468506039465743199196474737180831),(146,4685981958661636341798),(147,136902687924384),(148,6789217066326523355284),(149,1855517135364030496),(150,235850613129245),(153,77380587633847434367180872),(161,589439683121291127492802803957893999960084),(162,1139543212245295273),(163,92915846938676),(164,6936804533563708219540),(165,10773348923201055662084),(166,477431043424051269),(175,5132043910464413665179388437143593),(176,5050914272352038316760376348753961),(177,1026915284316102788),(181,3911007014740493189124),(183,631425893485965097210314219677),(184,1116992224732807201),(185,5192928280800835090976464826548383),(189,136904701436071),(190,628950013702569275532864634953),(191,4685981958660025819184),(192,11342266472),(194,626466879220427019224368783514),(195,9335174023511753007273),(196,32040297760945562395934791),(197,1076487318427402399),(204,15237582603822637236228),(206,42374274429362000722476996497121714296),(207,1652879341253935148),(208,3911128621277153501205),(209,631425893744305119469411475576),(210,77682818994166703393636500),(211,626472924033884436271188951188),(217,77380587593326032367927453),(219,2821381868766668937726654916596835191780139128),(220,20737073181),(221,69826371141691),(223,112163609419913),(225,262463237744585288282074816516),(226,96725502829752199701405733),(227,102266259734690),(230,108209781791927237704302633),(231,98967322140813),(232,5131957245894737787974504175272081),(234,4685981962507846737924),(238,631425893485816482270699880500),(239,62129185562653),(241,5192928284427870871769937614200989),(243,1040457416124571668),(244,8412688188944011034756),(245,15054263609028738867262),(248,175926021529617),(249,12654682629889404993544),(257,1139511872942481555),(259,38387564232378273640202288),(263,1819512527466668073),(264,227055728287782),(265,14610330271413866733609),(266,1139547611097522360),(267,136904701452469),(268,1139543212245418148),(269,11601929388159614719227006035629675949098484924436),(271,76473745397935297656569908),(276,140754200354997),(278,1116992224732577812),(279,140204713124021),(280,628950013702582811071563948189),(282,9335174030110769086648),(285,7379355234753204748360),(287,1139546507760279709),(288,1139547611097276597),(292,50581561802784),(294,42041866001022386296586151984578494584),(295,4685815304581816909828),(296,20871700553),(299,1062976521021415444),(302,2832539047179649348334543954632429415863394424),(304,633901771461422383019963752516),(305,38387564214363326784225321),(309,75264487744104474071785574),(310,6916616143655495907130797122199572),(319,1148550411634647238),(322,126035017979635242799349786),(324,1135011022027194523),(325,1080989265364385865),(326,1144046262788087982),(332,1026906483658833968),(334,815244451958128785),(335,851279847053607069),(339,1148557009375109293),(342,762601289780493551067614838788),(343,1441184868859117585),(344,8449626709239144939652),(347,628948804444721803114139844624),(350,42208039780443431003116217334363570228),(360,1148550411634647206),(369,224307217989731),(370,887298196832829572),(371,896305396087570564),(381,11953940561512800755716),(386,125358017413317),(387,112163609419908),(388,125357748953220),(389,125358017388676),(394,1468229558850879559),(397,113263121064070),(398,126457663250566),(417,170435509993525),(422,6778593309),(423,1144000075715223573),(428,140754200109225),(429,28589181542404),(431,69825901174825),(438,1387164214124494893),(449,67132261031769690205332752306324996136),(460,4665469252651981267735742023606408),(461,9445881522749001294014),(463,71939277553794800009076881),(471,62569327476830355533693064),(476,9445877016945182621798),(483,38387232159428960533610504),(484,72543519098169630454317192),(485,9224480046622621188243),(486,1144046262788145326),(489,9335083926778918805640),(492,1139511872942538909),(497,1837537925454864445),(498,76473007717332334281031812),(501,9371842310234642309262),(509,4685950433464110563357),(510,10920940892388331790341),(517,124833029180664275806887976),(531,348491185633619224809526212434719285780642),(553,274854729019115362741241004053),(554,67),(555,43984022143005),(556,6789163014883852312721),(559,130857387475110),(561,140204444623032),(587,310372082636996328438393443299808217538696),(592,12988048238191326232648),(594,1116992224732897437),(597,9445881522747994398879),(609,1080994217999302828),(610,76171182140342292813521032),(618,42540427770357328756048287724313583669),(621,13503521126143398363182),(622,9187307296807545536540),(623,13503584176538181550126),(635,828755250907422853),(637,1139514621251829917),(638,8117378109641878962228),(639,9076883578782177681577),(650,56497321884579753891575669441143308408),(660,42540468506038861280501081434192339064),(674,23623614620),(677,828755250907349127),(678,76171182104325591764893828),(680,9408979020804116619421),(681,1148557009375518910),(691,1783494729926393914),(697,9076883578784056991945),(701,76473007717346079250292900),(717,7583809553),(722,1153061708313116862),(723,138553767559237),(732,26105888772),(733,4698054685),(734,26374324228),(735,26642759684),(738,27179630596),(739,27448066052),(740,27985150020),(742,3514438),(743,3547445),(746,5132058766046046633490072185643165),(748,222108462866476),(749,139648446742621),(751,3547409),(753,1139514621721690274),(755,140754200355017),(757,1319612968828518444),(761,210015244542014),(765,3481897),(767,3547433),(768,5172640919436952374943939971743772),(769,191585238111962937160790868669086484536836755538739320),(770,1783483730447679532),(771,1819512527466643500),(772,1842030525603495980),(785,3547447),(788,27717001338),(789,12544200337575586791445),(793,16912752797),(794,3547457),(795,3187015),(801,55531511873609),(804,4685981958660025819204),(807,170982581846078),(810,1148554810352263352),(812,1144046262787883087),(813,980486596373007170792585642030),(814,62128581582868),(815,1837537925454839866),(821,1153061709319864508),(823,1148522919883980959),(827,3449175),(829,3514711),(833,900800198816596040),(838,3514721),(839,2287666510258040504352),(841,138548264091780),(844,3416421),(848,10920940921525658525704),(849,76775977105068579481714847),(851,3481959),(853,13134550210374361489413),(862,1080944183911415920),(863,633901773896662832675353378978),(868,3481969),(869,1035908187637710950),(873,810728206269186100),(875,77380587633858430155210914),(879,4624934140076169162931527503552660),(880,66524614623264),(884,16913465448),(886,1117012568181407864),(889,8449437547607555735699),(898,5131994375935777747448446611333268),(918,9445881516151260635312),(945,42540468506036744959083746163982237832),(949,125906229469331),(955,1144039663100477509),(962,3800484180132679155720),(966,8855464075059792781364),(977,9372026978707803414633),(982,76473265944715673285705885),(987,1153054011597119655),(988,9371972920119112179817),(990,1080989268317249641),(992,1135039062794510441),(994,1148544913942036646),(995,1080990362527146085),(997,1135032463845695593),(999,1116972980930379896),(1020,10921269719486788083750),(1028,27716837426),(1030,981897982156251301),(1039,22952075337),(1040,22952075343),(1041,163283651395616),(1042,1148557009911980201),(1046,3383639),(1048,3383607),(1049,1085494517682479270),(1050,130857387319462),(1053,14905478176593219559470),(1054,3383679),(1055,56826191963905616159858828),(1063,101165808386057),(1064,69825095778336),(1065,13221437460),(1066,101716973256744),(1068,3416405),(1070,188572418834464),(1072,13577312604388730732585),(1073,21542600736),(1075,9408839372927153725585),(1076,25636626554),(1077,1153060059783561318),(1084,999886538988011662),(1086,468414498119122952),(1090,12544939030731497971900),(1092,22817251348),(1097,66524010545172),(1099,9445872513898734067869),(1100,32040371606481296572317762),(1101,92369781587996),(1104,3416373),(1105,9445872508949925167261),(1106,1139540462795194525),(1108,306273915075067924),(1110,124825502048874333456580612),(1113,3514709),(1114,140204713124024),(1115,1031448572972146821),(1116,101166412488776),(1117,12544943534330320011485),(1119,3984965149814424305732),(1120,8120729620),(1121,3383655),(1122,210015244476478),(1124,123315119627687931564097602),(1127,972888031102140561),(1128,972888032779960465),(1129,999903581552386190),(1130,170432825540646),(1131,136905708208309),(1132,8707894651362471190696),(1134,762659319474213650280250245124),(1135,31434358922440823179313160),(1138,871613163358730152190274977845),(1141,8523825222),(1145,8120606749),(1146,1139500324043431977),(1147,572024227046506534),(1148,1080989266169765993),(1149,5132068672287477190466749028606100),(1150,77078356079875580388171933),(1151,8855337967673156640840),(1153,6896645738468202290431507240820884),(1154,169328817643556),(1155,1080973869852729385),(1158,8855193845888011018268),(1159,1139536614974398665),(1160,1139536614974398628),(1161,170428463489062),(1162,138553096519884),(1164,9371972902526926135401),(1167,140754200355032),(1169,10920981453922841731110),(1170,170432825565222),(1173,50581696118816),(1174,6174588960),(1175,6174277652),(1176,77380144857956366622785709),(1177,101716705206406),(1178,2695465),(1179,4169292961916815458312),(1181,186923755470921),(1182,193528072994848),(1183,9372026945722454581353),(1184,9408839379524223492253),(1190,16912711773),(1192,1080989261941514281),(1193,16912711700),(1195,349852647469154093371914213443451967381566),(1199,141303955308656),(1203,1612349146651205673),(1205,1139536614974136484),(1208,22817644612),(1209,186933889433620),(1211,8855247895680609230900),(1212,126034206367935293985013780),(1213,127001042673703),(1214,267426484283635801780595769380),(1217,15053052129185043718210),(1219,415998331756530938785947517062),(1221,23018995744),(1222,7748434239113395339411),(1223,176477790928928),(1227,9408956492908697215096),(1228,138549270929436),(1229,136904701452472),(1230,136904701575352),(1231,8855473075661977755750),(1233,66497856833787026402869393),(1234,186923755315220),(1237,344405636788797412577180640848649682845841),(1240,101167217795220),(1242,3837377684776195489828),(1244,8892159402078050222216),(1245,1040457421494231173),(1246,1035937876733272169),(1247,9445872513900143747260),(1249,1108012517093875847),(1250,6789217066326187851933),(1252,1022418282630906004),(1254,119687567306487366009823269),(1255,140754200109240),(1256,572017629976723488),(1259,131951059410985),(1262,1035953266741813289),(1263,1135039057156775977),(1264,490277454196684836151487430791),(1266,5192928283521803781958850932129951),(1267,125355601207437),(1268,8486529173794392449040),(1270,1072086299601879157687473029160),(1272,175925887369255),(1273,1117018059497611305),(1274,69826572509257),(1275,1837526928325197890),(1276,9408979023553700946079),(1277,631425893485965129097560735903),(1279,1144034165945630846),(1280,62871559003799854209179781),(1281,13577312605488242360361),(1283,3837377681476855341064),(1285,1139536614974136489),(1286,66527231909908),(1287,140204444623049),(1289,8449491592453157101716),(1290,8855473108647326589028),(1293,5172633493308612027649046307143839),(1294,108210298305266001851695142),(1295,1153060607526084765),(1296,6491133674458315069752083103498280),(1300,1819512527668027438),(1301,25636626539),(1302,25636626491),(1306,1139547611097112733),(1308,1112492474201571476),(1312,66800715437450194964250757),(1313,1148557009375428796),(1314,3837337142482669436936),(1317,9335169515514481582200),(1321,74959267587872811111186552),(1322,9445881514501053210783),(1323,9150670547930928717944),(1327,9408965504507206557855),(1330,210022760964158),(1333,1531349228101337141),(1334,77078245480477032680317118),(1337,1080983771162443888),(1338,846779546430898324),(1339,8412688185645274824836),(1340,9076838540037124849798),(1341,8412688189493968707782),(1342,88521356574736),(1343,27985027140),(1346,135805055565988),(1347,9076883578784056729766),(1349,170431214927919),(1350,62129185718345),(1352,14832050244),(1353,9408924974859943542960),(1354,2793593),(1356,1148554810150936802),(1357,10804756496),(1358,2883613),(1359,846776247694729373),(1360,210564664803378),(1362,9445872513900143747292),(1363,572019281995833406),(1366,27716804681),(1367,237588),(1369,1720444884228038718),(1370,34156213156234434437316640),(1374,1085493419445756077),(1375,8855193826645483528232),(1376,140754200355000),(1377,229254953140297),(1379,129757876101284),(1380,828755250840313989),(1381,129757876101316),(1382,1139547611433148600),(1384,136905171460325),(1389,9150413815810777915540),(1394,1148544911861473446),(1399,2801731),(1401,8892159402078049992839),(1402,8892159398779313856648),(1403,1040457421158785193),(1405,1148544913740783817),(1406,1085469776657326242),(1407,8449626707038980866180),(1408,1031427680908943508),(1409,9445881521099398504670),(1411,169328347856925),(1412,72844643581776435227148424),(1414,136905708085417),(1415,1148557009375502556),(1416,175929444253713),(1417,1842159169135198261),(1419,1121499673456427156),(1422,828755250840240273),(1423,633901773896662843122056077474),(1424,15385034957023351316500),(1427,9335083949869938016388),(1429,508962289404682272),(1431,69825901150249),(1434,25636626542),(1436,206716306792489),(1437,23624032348),(1438,9408879935013365555335),(1439,229256362475573),(1440,169328817643540),(1442,13024725444152539914280),(1443,837766848812695697),(1444,127008962543780),(1450,138549807693961),(1451,77078245219249010892857498),(1452,8892371076208741654664),(1453,1148548762367180998),(1455,1148550411634393254),(1456,8707894651362471149736),(1460,224854557499413),(1461,1080990362527146057),(1463,9150346249170507038840),(1465,1468229559052206151),(1467,13134550210374361751588),(1473,1035920832222511120),(1476,3763433053903607095300),(1478,1139536614974202029),(1480,138551888052305),(1482,841831266569043630429194174517),(1484,762601289780525077914945159208),(1486,13577312605488242303024),(1492,1819512527802212393),(1496,11363649242107862130708),(1497,8744747577974843482260),(1506,1396172513494868009),(1508,24763924560),(1513,1630329),(1520,1540371276267053282),(1522,67103426665348848495616135),(1531,1860157078929653798),(1532,207266465169446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c433381430cd9 0x50e17889a5090a 0x50c3f884b504ad 0x8b43cd835f0ffa) (w 0x1f8c01187cd100e 0x50e01a881b0092 0x8406480d700d5 0xfbc05a82a901f6)) (q (w 0x8c557865d0e76 0x166c38d812107be 0x1d4c15d81431026 0xd440d80490fc6) (w 0xf4c48881be8043 0x126210815715ee 0xaa4451899702dd 0x1dfc08a81190e76))) (q (q (w 0x2d5c35f406b8b5a 0x15a406f41438bc6 0x204c3a9806b0b5a 0x1ae01a80230042) (w 0x15a425581230aa5 0x2bcc0a140df8b5a 0x1bb429887cf07d2 0x27ec4f280af016e)) (q (w 0x2154032876302e6 0x16b42b48753132e 0x1dfc3cd810d054e 0x1024276839e816f) (w 0xf6c47e8a4b061a 0x20b43fe873b0e36 0x199c02281190236 0x1f3440383d5125e)))) (q (q (q (w 0x88c0108023006a 0x436035847f084a 0xfbc1fc88fd0e75 0x840118035021a) (w 0x5c079410d884a 0x5b423981950322 0x11c0f1802b0ffa 0x46c2ff873b0552)) (q (w 0x24bc33881150232 0x88c3f1877f07aa 0x2241628112802f 0x36c26086ed0202) (w 0x160c4a0805906fa 0x47402380ff01f6 0xfe439d80b50552 0xae2b4877f07de))) (q (q (w 0xb0c12180dd051d 0x243c2f181c70dda 0x108452f8afb171a 0x21e202cc5690efe) (w 0x292c04183bd01d6 0x5a06ec061023a 0x8c08687f10056 0x843f187530f36)) (q (w 0x8a00bc06b006a 0x5e00b8035045a 0xae4187819f09bd 0x2e7443081d7056a) (w 0xb7416d881f07b6 0x1a2c31a882d0d92 0x122c20b86910d0a 0x21e2075c3b10446))))) (q (q (q (q (w 0x35c0388091132e 0x13402b87cf107e 0x1c6c15480b50192 0x45408c811b0e76) (w 0x201c1ef80eb0123 0x4363a9831f0b0e 0x1ac0108023006a 0xfbc47e4113802e)) (q (w 0x10940ef8b2b0e76 0xd4089879a8247 0x241508a748227 0x55c210896b005e) (w 0x11f423887f10ffa 0x5c18f81130006 0xd43bf880700d6 0x2200bc0210046))) (q (q (w 0x2a7c0a785390486 0x1ff2010c2a907b2 0x11f423887f10092 0x36c0874023863e) (w 0x3d41a381ea805f 0x11b4342892d107a 0x2a7408c83f90b8e 0xd6a01ac0a507f6)) (q (w 0x1260ef80ed0086 0x1cfc2fe83b70259 0x45408e81950e3e 0x32c3ab804100c2) (w 0x88c0b68473019a 0x28c3cf88171002 0x85c120827707ba 0xf1c22189d080d7)))) (q (q (q (w 0x104030811513ae 0x9ac06680cb165e 0x3b615d827707ba 0x1d0c38581210195) (w 0xaec07687990b36 0x9dc1ee80a300d6 0x5c0008241042e 0x3b6006816a80d7)) (q (w 0x11e403d82610bb5 0x8d440087770fea 0x1f9c13b85b1042a 0x1b7c1f78a068227) (w 0xd6c154811d0086 0x28c3fa81df0e7e 0x1e7c24583b10496 0xc440b68936825b))) (q (q (w 0x8c41ad88010086 0x50e3ab824b01c2 0x50c39f811901d5 0x203c13b8757025a) (w 0x1f9c08988170f3e 0x11b41fd40eb8f3e 0x1f7439787db0fb2 0x1fa424283fa8227)) (q (w 0x44c1af87f70e66 0x8d410a8455146a 0x11ac44c411384ee 0x1e3c3c9879105e2) (w 0x85422a81130f2a 0x8ea089c277046a 0x31c00982a90162 0x1c4453e835b09ba)))))) (q (q (q (q (q (w 0x1f8423f859b07f6 0x28c3ee87470fb2 0xaec13b824b08aa 0x21c02689e0825b) (w 0x1af43a8871914fa 0x29141d883b314e6 0x160c45283ef0802 0x21f40ed81e5061a)) (q (w 0xbcc021853502c6 0xd6c58b89e70026 0x38415483d90162 0x254413b824b0146) (w 0xec422a80488163 0x5fc24d82990446 0xa2c1d88223040e 0xaec12589510162))) (q (q (w 0x1f84131812c8093 0x115402487dd0fb2 0xaa44d540498226 0xfbc393870b0163) (w 0x2a340ef889b0b36 0x1e3c3cc87910576 0x12608980a30092 0x1f6c0b684730249)) (q (w 0x166c38881210d46 0x49615d87470fc2 0x7c454e82b70a89 0x1c0c38086350d1a) (w 0x58456884c90b1e 0x9dc15d812502be 0x1a8c090870a824b 0xaec3a187930b36)))) (q (q (q (w 0x4943c7879913ea 0x12607581130092 0x2071c0e305b5 0x600b806b0092) (w 0x1ec4003806d0125 0x1ff2003c79b002e 0x541e8878501d2 0xd6c03c82f90282)) (q (w 0x1e6c05180e1023a 0x1d4c00b80070496 0xd439d40498fe2 0x1f34403831f0092) (w 0x1fc43cd82bb002e 0x199c2918628806b 0x126178893b136a 0x1f3c29885391385))) (q (q (w 0x3ec4f380d704d2 0x32402483ef01fe 0xaa408e80130282 0x1ff41fd873b06b6) (w 0x1f8c1ef835f090a 0x201c00b80a3006a 0x1c3a9824b0f9a 0x43f8879b1036)) (q (w 0xfbc2e485f6806b 0xd6c05882f907fa 0x1c6c1fd81210e76 0x204c111859b13e6) (w 0x5c05187f1006a 0xaec12587cd100e 0x1e6c40d80070ea6 0x8340f940358002))))) (q (q (q (q (w 0xc5428d816707b6 0x18dc1c0818b1066 0x123c48786ad0dda 0x13e421284410842) (w 0x12652b831f096a 0x8340308515009d 0x21640f8818f0e36 0x1c0c37d86350bfe)) (q (w 0x2cbc221830d0b1e 0x28c02487fd02da 0x1d4c08e82bb002e 0x240a024c4b5114a) (w 0x10dc37685730a56 0x28c21080e9121e 0x13e25a88a5002e 0x64c2fa883117ed))) (q (q (w 0x12402787fd02da 0x4741ad801b002a 0x92c00b80e10552 0x38a024c7530576) (w 0x24ac31a8295041e 0x4641fc85c50d22 0x3fa027c0a5153a 0x10dc183840106f2)) (q (w 0x1f8c1af87fd0842 0xaa405184b50092 0x4c3a9873b023a 0x201c3e6804f06b6) (w 0x12615d80170496 0xfac085803f14a5 0x1bc11b81fb03f2 0x20c1de80950132)))) (q (q (q (w 0x47403081070dda 0xccc49a83fc807f 0xfc3f183b10916 0x88c2cd8a1f0e36) (w 0x5402488130b6e 0x1cec1ad8013003a 0xaec3a98035009e 0x1e6c40d80070496)) (q (w 0x5c00088070f9a 0x1a1c56187e88003 0x1e49684150622 0x4e000822f0079) (w 0x1dfc080899714a9 0x290c52584e70ea6 0xaa42d682a71146 0x263c5884015807a))) (q (q (w 0x48a01ac11b076e 0x3743f183df0122 0x16a415980350e36 0xfbc2b4854109da) (w 0x18aa01aca4b0812 0xfbc01a87fd008a 0x1f34403824b11fa 0x5c01e80e10fe2)) (q (w 0x5440989f30446 0x1d4c009879b0002 0x4dc51c40158026 0x1a5c3a9842f13ca) (w 0x107445f82f5115a 0xf9c58187fd08da 0x12a41bd840507c2 0x15a40518a430cd6))))))) (q (q (q (q (q (q (w 0x2943bf87cd100e 0x16b439d83f9002e 0x196c4b34035854e 0x20b446182111042) (w 0x5b40c8897d0bea 0x4aa01fc41d08da 0xfa022c211056a 0x83402285bf139a)) (q (w 0x1f8c1df84b90a3a 0x5b420e807b132e 0x37c16287fd0b4a 0x1dfc3e688070b0e) (w 0x1d4c27481ed0b5a 0x1dfc01a82910bc6 0xfe408c8017014a 0x176407140358e76))) (q (q (w 0x924348829b0c6a 0x29408c85c5082a 0x204c01fc22307f2 0x1fc400a873b006a) (w 0x201c000803d002e 0x56009879b0f9a 0xd62a9820105a1 0x295c022c3e70b49)) (q (w 0x146428b87e303f6 0x112024c4e908f2 0x2c7c28c840503f6 0x13a42a88aa5096a) (w 0x16b42b489bf0bc6 0x15ec3fc851c808b 0x2ab41ba83710bea 0xb1429685a5132e)))) (q (q (q (w 0x1143f1875313f2 0xd43fe816d0092 0x26fc55285e309d2 0x1dfc2b485ad096a) (w 0x1260238058806b 0x204c024810d0fc5 0xf4009879b006a 0x1a42024c0150002)) (q (w 0x92c20a80ab018a 0x11cc11180e10f9a 0x13e409879b0ffa 0x1dc0378083075d) (w 0x164433810080b3 0x13c08d871b00c2 0x474154877f008e 0x5c051803d0ea6))) (q (q (w 0x4343f1802b1026 0xd440987530092 0x401e879b002a 0xfc39d402b8026) (w 0x5401a88130056 0x4c40387cd0f36 0x60008017007a 0x4e21084ed1531)) (q (w 0x5639780a70f49 0x1cca015c34f0f69 0x10c201ac7a9014e 0x17d434c883d0be6) (w 0x1a9c50e403d8bee 0xfe33e86790c46 0x93c31782f514fd 0x2a2a024c2bb05aa))))) (q (q (q (q (w 0x13e15d84d70c9e 0x35431785630509 0x87442882d70c0a 0xe6202cc5e50236) (w 0x18c0e88a010616 0x117a031c3c3023e 0x59c18680f50cb2 0x188c33b891307b6)) (q (w 0x134c2c787030dfa 0x27b2035c58703da 0x13c381806d9452 0x194066406f9566) (w 0x5c051807987ba 0x1f9a03dc00104f2 0x11c440b4091916a 0xee40be8181046a))) (q (q (w 0x22d413c8091101e 0x1a8c400409384f2 0x6043ab8471023a 0x257c015880f02fa) (w 0x24404985ab0b62 0x1ec0008279002e 0x152c4c686828127 0x474297853109ee)) (q (w 0x28c00a87470aae 0x2634365409984f2 0x1d2c08e84f70a96 0x14c429780a3006a) (w 0x13c036867c8157 0xaec3f5806d87b6 0x4743a640b1847a 0x11ac0c084d50e6a)))) (q (q (q (w 0x5c05380010146 0xaec401806c818b 0x2c411a8aa7047a 0x60c18885c5018a) (w 0x2a422a800104f2 0x155a036c2bb002e 0x2b0404c806d0156 0x1ec0008279002e)) (q (w 0x474068406d8126 0x543f087470b36 0x105a00ac2bb0146 0x26608d83b3168a) (w 0x2c742e287190be2 0xaec22a81830ea2 0x1c1c35187128157 0x2a6c063805f1706))) (q (q (w 0xaec2c382790b36 0x2ac053847108fa 0x413c80a90b62 0x162a055c0170146) (w 0x127c24d849d1542 0x2c405581808163 0x16c411e82bb002a 0x400b809300da)) (q (w 0x11ac3d3401580f6 0x1e9427c8235043e 0x1ea415e87a680db 0x1b43d7847108fa) (w 0x1e9445a87b50576 0x1ec00a87ab028e 0x163a00ac00104f2 0x1a14496883d03aa)))))) (q (q (q (q (q (w 0x29454e811907f2 0xc0402a82e480db 0x15650986f307a6 0x163a03cc27500f1) (w 0x1a14496883d0886 0x4cc3978a9d0232 0x2b343ed852b047e 0x1cba03dc5b1042a)) (q (w 0x14fc0d385d500da 0x1ec3f084670fb6 0x61c0a387d90576 0x92c03c87dd0122) (w 0x28c00082751362 0x1a036c015002e 0x51a003c11907f2 0x1ccc398807988d6))) (q (q (w 0x2b3411f80070e6a 0x61c13a824b042a 0x8fc2ea4007863e 0x1c14587fb07b2) (w 0x1ee13a831f030e 0x1cd429f85d5034d 0x11f40ef80670fee 0x26c412580bb00f6)) (q (w 0xc7c0c380170146 0x400a806d04ea 0x200c03c87ee80cf 0xaec1258067154e) (w 0xc7c0c3817d000e 0x54412806d04ea 0x16f435740078002 0xc3e681830926)))) (q (q (q (w 0x5c00080a9100e 0x5ca00ac4f9000e 0x6cc4518a4b132e 0x19e2d6877f09f6) (w 0x13a416285290b49 0x1c6a033c0670b5a 0x124106805900c6 0x2a43bf87cd0fe2)) (q (w 0x1d4c033881b0576 0x201c053873b047a 0x1c00b80010146 0x164212849480b3) (w 0x19c40d804f1452 0x2da42df85c50d62 0x60c27c80150882 0x1f8c40380030f9a))) (q (q (w 0x411e87530152 0x1c00b80a70e76 0x15043bf8602802b 0xb7414888fa80b3) (w 0x89c20b86910c6a 0x74438d811b076e 0x19e409877f0802 0x1dc52584c30f59)) (q (w 0x297c2d484fb09da 0x255c1598067132e 0x15a4409877f0002 0x1d4c08e80590a82) (w 0x28c00380a70e76 0x1d4c000819d002e 0x5c3d880a70e76 0x1dfc0f14059800e))))) (q (q (q (q (w 0xacc01d4067823a 0x1c00b8001100e 0x286c06b81b68077 0x250401d810f0222) (w 0x119c3f8804700ce 0x1dfc2b480590ffa 0x1d4c08e88070006 0x1ec4053873b0002)) (q (w 0xee0038813002e 0x23dc02485631075 0x1ac5c484911452 0x171415d823d0882) (w 0x1ff4233806e808f 0x2da42e286b1008e 0x204c01d881b0576 0x1f340c1823d002a))) (q (q (w 0x1f8c40380010006 0x1c00b87b10152 0x40c18854802b 0x2da023c0150077) (w 0x5400387e30306 0xbd40f540498002 0x216441e83d10b8e 0xfe43438685125a)) (q (w 0x1cec0528a9d0232 0x206c03282bb049a 0x11c02a87f10092 0x1dfc3e680170146) (w 0x5400387e30002 0x13bc41a8264808f 0x4a4154825d02ea 0x23a024c77f00aa)))) (q (q (q (w 0xe9c1c482270096 0x3d42ef871b0ba6 0x24b4348829d0b72 0x1663e68183082a) (w 0x1d4a033c5e30291 0x29408c83f900b2 0x119c3fe80490e76 0x204c01d80550fe2)) (q (w 0x28c3f18015008e 0x4001877f002e 0x1c6a00ac007100e 0x171402f85f10132) (w 0x1f340c182bb0192 0x265c27d88a2808f 0x11ac3fe8b030956 0x15a42d681a30fe2))) (q (q (w 0x1d4c08e80471036 0x4001877f0146 0x5418f83df100e 0x5c053873b0152) (w 0xec3d84049800e 0x2dba01dc0070092 0xaa412682030172 0x1641a6873a80b3)) (q (w 0x5c05181450fe2 0x1243d880150002 0x206a01dc03b000e 0x1d4c08e819d008e) (w 0x1fc418f83df0146 0x204c23887fd08fa 0x400180150076 0x29c39d80a9100e)))))))) (q (q (q (q (q (q (q (w 0x5e00380170f62 0x204c00b88550045 0xc0c180150076 0x600388070002) (w 0xe3a184830e91 0x27743c884690f25 0x230405e83d4800f 0x42a486dd10b2)) (q (w 0x11bc23b8798802b 0x1e7c23b8800802f 0x1d4424487428047 0x241c55f88fe8077) (w 0x12647a875a808f 0x23941fb83f10311 0x1204246879080b3 0x12406f800280d7))) (q (q (w 0x150c13d8011000e 0x25ec2c740038002 0x20f441683db17f2 0x1be15d806d8db6) (w 0x42a48011000e 0x4400180779232 0xac46040038002 0x15cc48789ff114a)) (q (w 0xbb43cf848d0fce 0x445b081e1086e 0x12d456384210002 0x15ac2b989fe80f3) (w 0x2a442c1407b8a56 0xdbc183408f896a 0x5e4499851b066a 0x71c2728a8708b6)))) (q (q (q (w 0x97c047852b0ada 0xbb4018827b171a 0x150c2108ac7086e 0x12d400080110092) (w 0x114c00a40918006 0x23142c7855f011e 0x1ccc15d88690552 0x1b943468a9d096a)) (q (w 0x20b41ed883d1456 0x24e00085490db6 0x24e04984431669 0x20b422a801107b6) (w 0x42a486db107a 0x26f413d80450046 0x1242a180030122 0x2f82001c0010022))) (q (q (w 0x12401d810109de 0x10842a1827b171a 0x24fc47c8017133e 0x1b6c41680030022) (w 0x2a72022c0010a92 0x114372890d0d1a 0x400880030a92 0xaec0368548808b)) (q (w 0x5c4cf804500db 0xe00080110006 0x105400e811906b5 0xfbc1e883d511ca) (w 0xc345af82010dae 0x20b434683db05c2 0x1b7436d86e510b2 0x1ac22080490a92))))) (q (q (q (q (w 0x1c2b485ad0aa6 0x4403b80010022 0x1cb403c40078002 0x1c21084b511b2) (w 0x23a022c0790b5a 0x2d8402281e10a56 0x108421b82ed158e 0x1160008007096a)) (q (w 0x1edc552852b150d 0x22141e885e307de 0x12d4210843705da 0x23c487807a80d7) (w 0x1cfc24682a90fce 0x1ac1fc85ad0f3e 0x152436e885907a2 0x108421b82ed008a))) (q (q (w 0x12d400080110092 0xd840694045800e 0xf541e8801d0822 0x1b941f788590d1a) (w 0xc7c2a48b0f0dba 0x4402289bd0046 0x8e00384250002 0x116011806d0001)) (q (w 0xe1c22180590f51 0x216459a82e10022 0xc7c372868d0dba 0x20f451583db137a) (w 0x1b6c4168011008a 0x24c00080230a92 0x20f402283db05c2 0x8c2a486db105a)))) (q (q (q (w 0x1e00380010022 0x12ac05083ef11c9 0x11c18f88f90092 0x23cc4868017133e) (w 0x1b7442c80070022 0x1b9434686db105a 0xf92011c0010a92 0x3ec01480a310a6)) (q (w 0x11c01188bb0af2 0x152436e885908aa 0x15a401d809f023a 0x5c4cf84210a82) (w 0x25dc479890d11f2 0x8e00080070022 0x2d8440681e11149 0x243401184370872))) (q (q (w 0x2bec4bb890f11e6 0x23e400b899f0842 0x40088007008e 0x8c036893e8047) (w 0x440038017133e 0xc6417340238002 0x80c08084ef16b6 0xa454e890c8053)) (q (w 0x1524372868d0076 0x22dc5c680030092 0x24fc02388f90842 0x1c0118017133e) (w 0x267a001c0010022 0x44003801700de 0xe00080030a92 0x1c7c11983c3092d)))))) (q (q (q (q (q (w 0x2e240f786e10236 0x1942ec891302ce 0x2a41b685c5023a 0x1ed4506823d0056) (w 0x443fa880f0f72 0x1b9c2e786230306 0x22003c4550a92 0x2d6c2038afd1262)) (q (w 0x154c2708b030586 0x117200bc5690b5a 0x13842a080170262 0x11040018001000e) (w 0x1d5c2708be08047 0x152436d882d0046 0x12ec39640238002 0x27e41618afd038e))) (q (q (w 0x400385ad0aa6 0x4d429684410006 0xe0407a40078046 0xf442068323003a) (w 0x1b5c1f783e707aa 0x2c0c1ed830d09fe 0x1c3ab85ad0aa6 0x8c2968533026a)) (q (w 0x216422080030022 0x152436d882d0dba 0x11a440040078002 0x11a43d4401d8fea) (w 0x8cc03140238f4e 0x1b8408d802993d2 0x17644898b8903de 0xd4054836d0b8a)))) (q (q (q (w 0x1f6c506823d0146 0x120423487710fee 0x188c22a80030306 0x8c2a486e70b9e) (w 0xa2015c0010022 0x72c0e98361011a 0x1f412a804b01a6 0xe0c51485d307a2)) (q (w 0x17142dc89f70bba 0x28c0548b690b7e 0x8f43ec8b211516 0x1db453584751042) (w 0x60c01587e90fd6 0x173c31184550006 0x1b7442c86e70bbe 0x8c2a486db105a))) (q (q (w 0xa60008011000e 0xd600884690e95 0x400380290e92 0xa6000806d000f) (w 0x111c492402b8056 0x188c00887e907b6 0x152436d882d0dce 0xec01580348077)) (q (w 0x1c00880290046 0xf8c59f40078002 0x2da41e8825505c6 0x1b742e78859047a) (w 0x1f542a488c10dce 0x4dc212806d0882 0x12d421b82ed158e 0x108427c80c3002e))))) (q (q (q (q (w 0x1ed2011c0010006 0x30c00b802300da 0x1c001842109f2 0x2c3c3ab40178002) (w 0x1b7442c83d107de 0x10dc17680010a92 0x5c00384b50842 0x68200bc00100da)) (q (w 0x2c3c40788011042 0x1c46083d107de 0x1b7442c8455002e 0x42a486db105a) (w 0x954054816a8047 0x200411e88931516 0x173c3118455101e 0xa4448240298dce))) (q (q (w 0x4dc01485ad0cd6 0x173c01182ed0432 0x1c25a85490dce 0x1482011c001002e) (w 0x1b94106868d127a 0x1ca408c854901ca 0x19ac0ee83ef0522 0x8c3da84fd0b5a)) (q (w 0x1c25a84250002 0x862011c00309f2 0xa44176825b026e 0x173c25a801507ae) (w 0x152436e88590dce 0x7d45c440158002 0xaec492858f088e 0xc0c1801107b6)))) (q (q (q (w 0x20b4373862308aa 0x42a486db107a 0x8c00380150152 0x20b422383da800f) (w 0xaec36d8bf9002b 0x8c00387a90a92 0x1e00b80010022 0x18d415d823d1441)) (q (w 0x5e2a486e70b9e 0x1cfc5ac80b50251 0xf541fc827300ca 0x1ee42a486dd10b2) (w 0xc3421340238022 0x20b41ea83db07de 0xc36e86db10b2 0x15042a980010a92))) (q (q (w 0x1172014c5690b5a 0xa4015c131026a 0x1c01184e10a82 0x19a011c0010006) (w 0x1ee4139806516b2 0x4400180070f0e 0xa601180a30002 0x13fc0328395006d)) (q (w 0xc139806716b2 0x16b458180a3000e 0x150401585410ad2 0x8e011802909c2) (w 0xfe444b86010e41 0xa62d6856907de 0x8ac2748b3b0a3d 0x28c13989b100ce))))))) (q (q (q (q (q (q (w 0x2164346802907aa 0x16b42a486dd0dca 0x40088023003a 0x1b400ec0070006) (w 0x12943a540238002 0xf6c54e84470e66 0x1b6c372882d0d1a 0x8c15d854917f2)) (q (w 0x40088543003a 0xc0a280070006 0x120445c4007800e 0x1f1c50a401d8eda) (w 0x283459086dc8047 0xc7c3c680298a92 0x4400384550f7a 0x11ec39c402b8002))) (q (q (w 0x841ea83f90e62 0x1bc36e87a310b2 0x7400380230a92 0x44001802b04e6) (w 0x11ec3b6401d8002 0x268c38240218ef6 0x46c38c88e507de 0x7b40f784fb0dc2)) (q (w 0x176408e89131712 0x11ec1b680f10ea2 0x173c01080a30306 0x1a3440486dd10b2) (w 0x188c22a85c50dca 0x152436d882d0dce 0x1ef418f80230882 0xc11e801d0152)))) (q (q (q (w 0x400380110f1a 0x110418f88e48057 0x1a3436d882d08aa 0x152436e88590dca) (w 0x1c00887bd0046 0x6d45cc40358002 0xd41f883e30cbe 0x173c01582e3167e)) (q (w 0x152437386dd16d2 0x8c220818300da 0xc11e801d08aa 0x400380110f1a) (w 0x150c0b880e48057 0x7fc41a82650522 0x19c0ba81ad041a 0x28c010802b04e6))) (q (q (w 0x1ef40118065003a 0x1c00180010022 0x1ebc23787a8803b 0x740f380008043) (w 0x1b4c123828e8047 0x2cf404f82c30546 0x1d142b485410012 0x1ca424387b50f4a)) (q (w 0x56401187af00de 0xbb41fc8b49025e 0x1b7442c88c107aa 0x108450580070a92) (w 0x4008801d0006 0xffc1cd8a728047 0xa8c07d81851176 0x2408e809f0586))))) (q (q (q (q (w 0x205c07887510a82 0xae2108a0b0ef6 0xd60da82931731 0xd241f882fb07a1) (w 0x121c01a80378cbe 0xb8c59f855f0056 0x1bc11e8b690c7a 0xc0c180110152)) (q (w 0x173c22a801d084a 0x152436e88590dce 0x28c2208001000e 0xf2c00740238046) (w 0x2bec59e86d3048e 0x150400489bb121e 0x121c3da87a50ad2 0x15243d7875f00de))) (q (q (w 0xc2108a0b000e 0x8c0008011003a 0x197c20d8b3e801f 0x34c09b83490876) (w 0xf4400b825505da 0x208454589f71452 0x109411e803510b2 0x5e01480a90b8a)) (q (w 0x2cfc01b82bb0815 0x18f42f7801705c6 0x2a45b480350b7a 0x173c31184250052) (w 0x20b436e88590dce 0x152436d823d1012 0x11540078b6b0042 0xc0c180010022)))) (q (q (q (w 0x2bda007c01d000e 0x74007800110a6 0x45c3f040178006 0x3c00e80070006) (w 0x11bc08b87da8043 0xbb421d81350042 0x4400b8b6b1182 0x3c0ab80070002)) (q (w 0x40200bc003003a 0x205c39c80090382 0x1dec03783f90ea2 0x1542ba81328013) (w 0x9cc45c8b01034a 0x21641e88009090e 0x28c00385490dba 0x108421c8a0b002e))) (q (q (w 0xbb40ab80010022 0x74007800315ee 0x15402d8b268013 0x9cc45c83d31392) (w 0x5c051800916d6 0x55c00380010022 0x6001801d001e 0xb52001c293041d)) (q (w 0x11540e1400784a6 0xb040b489128013 0x5e02680c6801f 0x136a00ecaef0b8d) (w 0x10da010c58903ee 0x8e1e2837306de 0x22a2014c5c50bb1 0x163a015c13d05e6)))))) (q (q (q (q (q (w 0x16cc290403589a2 0x9c26240379526 0x116c10283cc8077 0x158c2c4404588c2) (w 0x17144fb860709a2 0x2a1423040478b8e 0xc5c53d40498842 0x13608d82ae8097)) (q (w 0x15607c828901fd 0x12a02cc5110aa9 0x116c02283510722 0x16e00087b28097) (w 0xea031c0b30191 0x56421c843b06ee 0xde4013809a8077 0x1b82013c3050612))) (q (q (w 0xbbc4b840678236 0x86010858c80d7 0x1e72037c2bb03e1 0x9e457a407784f2) (w 0xe54536407980be 0xd9c069407b8636 0x2ad203ec3d707aa 0x16bc48f408d8232)) (q (w 0x24611e81cc811f 0x12a015c0a90055 0x11a43f9404b8a7e 0x122440a40938ffe) (w 0x11bc3ff40998f3a 0x78407f409f902a 0x1e72050c1cf00aa 0x2052052c7f30906)))) (q (q (q (w 0xac2053c7e5090e 0x2ae2108af702ae 0x8646486c10041 0x15407f81e10065) (w 0xba058c37106de 0x2de203802f823a 0x9a05cc80b0301 0x2c4181808b168e)) (q (w 0x544019800506a2 0x1ba2013c1c700e6 0x35c5aa80c704f2 0x12dc28d408b821e) (w 0x22c05387cb15fa 0x9c48a839d0726 0x2064139802f0222 0x35c5aa80c704f2))) (q (q (w 0x43c06c8783038e 0x2ecc57e8036804f 0x2e420180930f82 0x9c18082ff0672) (w 0x71c03981510066 0x32406c802f0f06 0x2d5406382791032 0x2e2013c10f01ae)) (q (w 0x56428d80738f82 0x1541ba837b0066 0x22448a80750162 0x9c0de820b03fa) (w 0x2064139802f0222 0x35c5aa80c704f2 0xdc0494027821e 0x2c2425e83bf02a6))))) (q (q (q (q (w 0xce40c878315fa 0xde0a982fd0091 0xf7c01987c1013e 0xe400581c70116) (w 0x1a4c5f28087010a 0x32413c8819004e 0xbc0888783018e 0x43c06b8b5501b2)) (q (w 0x27c01b80a6804f 0x1a40d440338f82 0x443c1803315fa 0xe45f280a316aa) (w 0x71c01780870016 0x3643c18111010a 0x43c06b80b30d26 0x2e01380b50f66))) (q (q (w 0x1dc0d581db0359 0x2d540c1800b1032 0x1a4c04281c70072 0x44406b80270166) (w 0x2e08780d90f06 0x207a013c1e90639 0x5b423c8311007e 0xce34c8b76805f)) (q (w 0x18a01bc9df032d 0x35c349403f80ba 0x188c31a81c48093 0x24540ad8a4080bb) (w 0x1a4c06c80db038e 0xa7c41f80f701fe 0x41400540638f06 0x10fc03940698206)))) (q (q (q (w 0xdec1ba809b0466 0x31c2a1827b06e2 0x1ce3aa812101f2 0x2e245cc84690021) (w 0xb5448981ef0396 0x24541f3800b0566 0x241400d813700e6 0x3dc07c82911682)) (q (w 0x18d431185cf00d2 0x8f42a481830dce 0x31c03187b304f6 0x20c04081210fa2) (w 0x18e2a1875500fe 0x17415c82b50011 0x1ecc5a089050036 0x1b9c148829f0b9e))) (q (q (w 0x1e7406b8b3901ee 0x18402f86930fca 0x1e0c405806300ae 0x1d5403f80810242) (w 0x47413b884e8013 0x6e0b68311126e 0x2fe436d80150ffd 0x4415d854900da)) (q (w 0x1eca00ac819103a 0x2b405a8b55013a 0x2a5444440578146 0x206402b805d8e7a) (w 0x25e436e40578146 0x205423d84870a92 0x8f440c80110fa2 0x237414b85ea80c7))))))))) (q (q (q (q (q (q (q (w 0x7c07282b90b9e 0x46c03386e70852 0x9f42a488931182 0x18c1198afd0e3a) (w 0x443c1880b047a 0x18e10681831032 0x18c3d980b500b9 0x15e051881900ae)) (q (w 0x10a400f85cf0559 0x224c460823d0dce 0x15c13987b30a92 0x206400887d10146) (w 0xc8c4bc401f8306 0x4444988c10852 0xdc404a4057847a 0x1c402f800900aa))) (q (q (w 0x102408d89150e3a 0x72c05b800b05ba 0x28840a582b30392 0x4743d9823d0306) (w 0x1f442dc85e90eaa 0x17641a18b5e8013 0x10941b687c10126 0x2202ac23d1016)) (q (w 0x1f12004c7b304a6 0x2a2c48987ff02ce 0x241414b8a290bb2 0x171402a87f30012) (w 0xf6c18680570152 0x5400887d11016 0x188c31a86dd003e 0x2c1c39e86db105a)))) (q (q (q (w 0x20642a486e70b9e 0x2613987b3047a 0x7c54e8adb0e79 0x1d54372868d0012) (w 0x9fa004c8190a92 0x29423b87ff17a6 0x54004879d0132 0x43a004c8190022)) (q (w 0x4608e803f0092 0x4439e81b9160d 0x235c2cc87b3047a 0x2429e83dd0bce) (w 0xf242cc88d28023 0xe427083dd0bce 0x14f44e1831908c2 0x1084004801315a2))) (q (q (w 0x1f940048ad10022 0x442cb85e68023 0x460048ad10fca 0x138440a848b0eaa) (w 0x56004879d15a2 0x20543f283dd011d 0x543f9847f090a 0x1f9200ac79d0012)) (q (w 0x11cc23c8815141e 0x1e7400480150ffe 0xbe417a8198802b 0x4fc5d888a90c1e) (w 0x28a4418800e803f 0x46c037868f0c5a 0x2a446785c50e3a 0x8f409f801f0146))))) (q (q (q (q (w 0x1d541ee88d70f66 0x1ffc3f2853f0576 0x1f44405846d090a 0x5440e879d0012) (w 0x163c077848e803f 0x20f45e2800f07b6 0x1b043588831105a 0xca42e640398576)) (q (w 0x13c0c78621091e 0x28a410780c1001e 0x1ac412a8293052e 0x183c2fa80a90b8a) (w 0xfe11e8b690072 0x18b401f818d000d 0x202c5b482bb0072 0x1ecc00485430fa2))) (q (q (w 0x11e40298bc48073 0x2cc050403f847a 0xfbc1768aff1692 0x9b421083d507ae) (w 0x1cf408e803f0ffe 0x1d5401c82bb155e 0x1e743e8880b0f66 0x7c3f98015103a)) (q (w 0xa7c06c80fc8073 0x1bc54e8a9b0e7a 0xc431a868d060e 0x2b2c56387030e02) (w 0x14341ee858f038e 0x267426484e5157a 0x1e0c56884211582 0x2413b87550576)))) (q (q (q (w 0x1c7454d88d08063 0x18d4346806f153a 0x163c1ee87030e02 0x2cbc23c84430fca) (w 0xaec13b80310ffe 0x7c3f980390012 0x5440e879d102a 0x242da85e6803f)) (q (w 0x11cc3f287ff0073 0x5400f84f90916 0x8241f540158f3a 0x153200fc28d012e) (w 0x11453c8351000a 0x16ec4cc403f8842 0xe401f830d003e 0x2429f8ad10842))) (q (q (w 0x27da00fc7550b0e 0x22a45b486430c92 0x202c3f285a70762 0x280a01cc7f30fa2) (w 0x12b44be403f8d86 0x11c109826f0a46 0x3c51680350b12 0x16fc01f8831107a)) (q (w 0xfc44c1813f0152 0x84a007c9f709a2 0x86a01ac5090b7e 0x260c4fb84d1001e) (w 0x3e1f8813f047a 0x183c17c882d0039 0x8f45b48bb11152 0x1aac01a403f827e)))))) (q (q (q (q (q (w 0x134434c86c90836 0x2dcc343868b0096 0x1284516830d062a 0x13e4416883d07b6) (w 0x3b201ac31f0b0e 0x183c5d882550152 0xfc323800f006a 0x1fcc09f803907ba)) (q (w 0x243e8880b003e 0x1e743ff84f9002a 0xc1a007c7b3047a 0x29e40088005063e) (w 0x14fc1ed830d0eaa 0x140200fc4210012 0x1b241eb8b691306 0x7c33a867910b2))) (q (q (w 0x12a41bb891507c2 0x2d2421c84c905da 0x1fcc0098ad10842 0x1f444058137027e) (w 0x7e3ce80150012 0x3041d881d70a09 0xf441a4819105f6 0xa041f185670426)) (q (w 0xb8c5688b3f0992 0x1ffc3e8880b0fe6 0x16fc076863d10b2 0x95412c8b690152) (w 0x19e42ff85cf0d92 0x1f44405867d0cea 0x1e7411e80150012 0xd63ff881d003e)))) (q (q (q (w 0xe63e8880b01d9 0x18bc11189f11245 0xe601c89051142 0x228412a800d1451) (w 0x2a42e280390bee 0x3611e87d11016 0x17ec0208061006d 0x169c30983dd0682)) (q (w 0x34454825905da 0xde27c823d084a 0x744fb8bc91405 0x132401583b1061e) (w 0xdc3f98ad10022 0xd41ed830d0eaa 0x1e743e8880b003e 0x243ff823d002a))) (q (q (w 0xc6c53c4011903a 0x42002c307000a 0x2fa007c7b3001e 0x3611e879d001a) (w 0x22cc0c9801900f9 0x96430986150bf6 0x4611e816d1152 0x46c1db88230321)) (q (w 0x1d54467871d13be 0xf7427c80150f3a 0x89407940198012 0x6200ec1930322) (w 0x17d4416882113ee 0x28c0548b69003a 0x202c3f2800d0022 0x1e740b680150fa2))))) (q (q (q (q (w 0x17d2006c7b3001e 0x88c0c84019955a 0x5b400a800d0032 0xba006c00f0f3a) (w 0x1f4440585c50bb2 0x18b400340198f3a 0x9c430d883112f2 0x8f440582230bb2)) (q (w 0x4f42e28139027e 0x4e400c816d0fa2 0x3c006879d027a 0xa45e240078f66) (w 0x4e409e89790c36 0x8f409f880b0fa2 0x202c2ec8bc4801b 0x1f4409e85c50272))) (q (q (w 0x360068251001f 0x1f941ee80590679 0x106c228830d0622 0xbb421d843f150a) (w 0x19ec41089f707a2 0x187c31088590d4e 0x345b4800f0c36 0x202c09b813f0fe6)) (q (w 0x205400a80090fa2 0x1ecc3ce816d000e 0x2a42e28002801b 0x17ec12a82590322) (w 0x202c30d861f1142 0x1e740b680150fa2 0x3e00687b3047a 0x6640582970bb1)))) (q (q (q (w 0x184c2fd8ba90321 0x2a42e28019120a 0x4200cc7d11016 0x230c2fd8aad0122) (w 0x6412c860f0c26 0x5b400a800f178a 0x343d9823d0f3a 0xcf428785e6801b)) (q (w 0x53422f87e507ba 0xf541f883db061a 0x183c30a882d1166 0x202c454825905da) (w 0x3e3ff8009047a 0x2d7c22f8a651039 0x20b441e83db061a 0x183c51482548023))) (q (q (w 0x8f4405826f0022 0x3c05485c502ce 0x1ffc3e8816702d2 0xc0c8401d8f66) (w 0x187c45085fb04aa 0x642e282710c36 0x8f43e8880b0152 0x1f941ee83408007)) (q (w 0xf6c0c98041064a 0x184c0bd882d0bf6 0x96400782ed0c1e 0x5400e80031152) (w 0x343ff823d0012 0x1e743d98007102a 0x14342f380048007 0x2b1c5a484e306ee))))))) (q (q (q (q (q (q (w 0x4fc3f98ad10842 0x1ffc29f8003026e 0x1ecc0038815001a 0x2352001c79d0012) (w 0x14942b186230182 0x161ed88eb0cfa 0x199c1d5883d03d5 0xc3c4fb893b0c86)) (q (w 0x50409d85c7000a 0xeac01040058576 0x27dc56186430df6 0x106c26481ba800f) (w 0x5a4230845f0c12 0x10c0c986a102ce 0xc3418780070b8e 0x148c0194007800a))) (q (q (w 0x1c1ed88eb0cea 0x1fcc2d38005007a 0x20743f280310576 0x9dc46b865507ba) (w 0x543ce87d11016 0x2427c853f0006 0x8a400140058ffe 0x32a003c0090ffe)) (q (w 0x2b92006c7e507ba 0x1ec01289e7130e 0x2a6429985391392 0x3418f84ef0a7e) (w 0x9dc3aa871d002e 0xedc431804c801b 0xa7c337800d0236 0x47436f8291054a)))) (q (q (q (w 0x243c18277016a 0x1d542da87ff0006 0x1c3ce8005102a 0x361fc873d07de) (w 0x281c05a811d109d 0x1f941d881df0e7a 0x1d5400682771336 0x2400180150fe6)) (q (w 0x3600288150ffe 0x3e080815d1389 0x3c39e83f90119 0x88c2da84ef0eaa) (w 0x1c00a879d0f06 0xec40068ad10992 0x1ffc13b899b0fca 0x1440a80090006))) (q (q (w 0x1e1ee87e4800b 0x3605180b512e5 0x3e05180b512a5 0x10408a822111bd) (w 0x233c06680cb0e3a 0x14f440e82bb001e 0x5b400a83dd11ae 0x2413b879d000a)) (q (w 0x42200ac7550006 0x118c40a801b129a 0xc440048b2f103a 0x1f945568667001a) (w 0x1e740028755002a 0xe001800904ee 0x11c443540058172 0x60c03b83590fca))))) (q (q (q (q (w 0x18cc0058754801b 0x1fcc56885990b2e 0x1f94238847d0ffe 0x13e42da84570e7a) (w 0x140048003001a 0x13e42da853d161a 0x240018005001a 0x49c09087548017)) (q (w 0xedc1d8871d0fca 0x2e00480030016 0x60c03b83dd019d 0x2b44a9401580be) (w 0x60c03b80c70146 0x31a00bc0090006 0x1dc11981af005a 0xc40a805f0306))) (q (q (w 0x94449240198012 0x1a4c0bb801b8ffe 0x543f280170032 0xc02f807902ce) (w 0x24005895f102a 0xc8c5898020802b 0x1ac1ed881f061e 0x1a1442c882d107a)) (q (w 0x1f941d984170d0e 0x243e8880b024e 0x14400a871d0006 0x24001880b12be) (w 0xc9c209400b8016 0x2164416868707b6 0x21741ed40158cce 0x541e883230656)))) (q (q (q (w 0xe8c1958b94802b 0xfc43e8880b1316 0x1f94002801507ee 0x60c03b800b139e) (w 0x19d442c80090006 0x5c40f886a802f 0x1dc00589cf0fca 0x2e00480030306)) (q (w 0x1cf200bc4631039 0x541fc80198c66 0x2abc00c401d8fca 0x60c03b80cd0146) (w 0x1941ee80090006 0x240058005003a 0x45409340058006 0x6608c80048017))) (q (q (w 0xec349802301cd 0x1fcc22c80130842 0x1c743aa85b50ffe 0x46c006847108fa) (w 0x1f9440588150302 0xc0c180770016 0x2b2434940138012 0x1dc3aa845902ee)) (q (w 0x1c7400180090306 0x6439e80050236 0x2400587e50036 0x5c0b380050006) (w 0x1dc08d871d00f2 0x4c00480030306 0x1600280190e7a 0x1fcc210803b0155)))))) (q (q (q (w 0x1f94238847d0ffe 0x14f4586400b902a 0x16c13a800b0b6a 0xc00281470012) (w 0x34004400b9016 0x202c0018005028e 0x1ffa005c00b102a 0x66c23586850022)) (q (w 0x99c3f9811b082e 0x9143b5871d1722 0x2d5402f87e5015e 0x202c0a382bb00ca) (w 0x9d40058463103a 0x24002800300b6 0x14007805a801b 0xf740138a76801f))) (q (q (w 0x1ffc3f9846b0fca 0x26e45ac815702aa 0x332008c27515e6 0xfe408c8015000e) (w 0x3c00881290e7a 0x51c13a800b001a 0x24001800500b6 0x11016)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h11 h27 h28 h32 h42 h43 h47 h48 h58 h59 h62 h64 h76 h112 h116 h122
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u12 := (R u43 (R u27 (R u11 Z522 11) 27) 43)
  have u9 := (R u43 (R u27 (R u11 Z528 11) 27) 43)
  have u15 := (R u43 (R u27 (R u11 Z531 11) 27) 43)
  have u3 := (R u43 (R u27 (R u11 Z532 11) 27) 43)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u44 := (R u48 (R u43 (R u42 Z2224 42) 43) 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4153,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1166 85),Z2375,Z3517⟩,⟨Z334,(R u21 Z1456 21),Z2661,Z3735⟩,⟨Z760,Z1754,(R Z2880 u64 64),Z3885⟩,⟨(R Z988 u91 91),Z1958,(R Z3207 u122 122),(R Z4013 u62 62)⟩⟩,⟨⟨(R u65 Z62 65),(R u32 Z1199 32),(R u121 Z2516 121),Z3578⟩,⟨(R Z455 u75 75),Z1533,(R u101 (R u85 Z2736 85) 101),Z3784⟩,⟨(R u76 Z808 76),Z1819,(R Z2911 u116 116),(R Z3940 u15 15)⟩,⟨Z1029,Z2011,Z3259,Z4036⟩⟩,⟨⟨Z141,(R u57 (R u27 Z1248 27) 57),Z2594,Z3644⟩,⟨(R u76 Z607 76),(R u27 Z1571 27),Z2797,Z3825⟩,⟨Z899,(R Z1868 u116 116),(R u121 Z3036 121),(R Z3961 u15 15)⟩,⟨(R u85 Z1066 85),Z2050,Z3322,Z4090⟩⟩,⟨⟨(R u76 Z185 76),Z1331,(R Z2644 u116 116),Z3680⟩,⟨Z671,(R u37 (R u1 Z1672 1) 37),Z2837,Z3861⟩,⟨Z930,(R u37 Z1906 37),(R u57 Z3117 57),Z3989⟩,⟨(R u85 Z1107 85),Z2276,Z3412,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4157,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1170 85),Z2428,Z3525⟩,⟨Z346,(R u85 Z1481 85),Z2665,Z3760⟩,⟨Z770,(R Z1762 u106 106),(R Z2884 u64 64),Z3898⟩,⟨Z995,(R u37 Z1971 37),(R (R (R Z3232 u47 47) u59 59) u64 64),Z4017⟩⟩,⟨⟨(R u65 Z67 65),Z1214,Z2557,Z3603⟩,⟨(R u42 Z479 42),Z1545,Z2753,Z3791⟩,⟨(R u21 (R u1 Z842 1) 21),Z1828,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3944⟩,⟨(R Z1038 u116 116),(R u48 Z2020 48),Z3263,Z4043⟩⟩,⟨⟨(R (R Z163 u3 3) u12 12),(R Z1282 u91 91),Z2606,Z3652⟩,⟨(R u76 (R Z613 u75 75) 76),(R (R Z1601 u91 91) u96 96),Z2806,Z3829⟩,⟨Z903,(R u37 Z1875 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3973 u15 15)⟩,⟨Z1076,(R Z2061 u112 112),Z3328,Z4095⟩⟩,⟨⟨(R Z268 u5 5),(R Z1339 u122 122),Z2649,Z3708⟩,⟨Z705,(R u101 (R u65 Z1703 65) 101),Z2841,Z3866⟩,⟨(R u27 Z941 27),(R u37 Z1911 37),(R u121 Z3132 121),Z3994⟩,⟨(R u85 Z1111 85),(R u101 Z2311 101),Z3488,Z4141⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4161,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1188,(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3564⟩,⟨Z380,Z1500,Z2671,Z3764⟩,⟨(R Z775 u75 75),(R u43 Z1773 43),Z2899,Z3906⟩,⟨(R Z1011 u28 28),(R u101 Z1987 101),(R (R Z3237 u47 47) u59 59),Z4026⟩⟩,⟨⟨(R u65 Z71 65),Z1221,(R Z2565 u58 58),Z3616⟩,⟨Z491,(R Z1550 u96 96),(R Z2777 u62 62),Z3800⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1843 u44 44),(R u121 Z2938 121),Z3953⟩,⟨(R u21 Z1044 21),(R u48 Z2028 48),Z3301,Z4047⟩⟩,⟨⟨(R u76 Z175 76),Z1296,(R Z2618 u59 59),Z3658⟩,⟨(R u76 Z617 76),(R u32 Z1620 32),Z2814,Z3833⟩,⟨Z921,(R u101 Z1889 101),Z3088,(R Z3977 u15 15)⟩,⟨(R u21 Z1081 21),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3341,(R Z4099 u62 62)⟩⟩,⟨⟨Z288,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2653,Z3715⟩,⟨Z713,(R u42 Z1726 42),Z2851,Z3871⟩,⟨(R Z959 u3 3),(R u101 Z1933 101),(R u121 Z3144 121),Z4004⟩,⟨(R u21 Z1131 21),(R u48 (R u42 Z2330 42) 48),Z3505,Z4145⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4165 u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1194,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3572⟩,⟨Z404,(R u32 Z1512 32),(R u37 (R u21 Z2710 21) 37),Z3776⟩,⟨(R u48 (R u32 Z793 32) 48),Z1801,(R Z2907 u116 116),Z3914⟩,⟨Z1016,(R u101 Z1997 101),Z3246,Z4030⟩⟩,⟨⟨(R u65 Z126 65),(R Z1232 u96 96),(R (R Z2589 u116 116) u122 122),Z3632⟩,⟨Z502,(R u32 (R u27 Z1558 27) 32),Z2793,Z3820⟩,⟨Z894,Z1855,(R u121 Z2943 121),Z3957⟩,⟨(R u21 Z1053 21),Z2034,Z3317,Z4080⟩⟩,⟨⟨Z180,(R (R Z1312 u28 28) u58 58),Z2639,Z3665⟩,⟨Z647,(R (R u32 Z1630 32) u64 64),Z2826,Z3854⟩,⟨Z925,(R u101 Z1895 101),(R Z3101 u122 122),Z3981⟩,⟨Z1102,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3372,Z4106⟩⟩,⟨⟨(R Z296 u69 69),(R u76 Z1440 76),Z2657,Z3721⟩,⟨Z719,(R u42 Z1732 42),Z2859,Z3881⟩,⟨Z981,(R u101 Z1938 101),Z3199,Z4009⟩,⟨(R u85 Z1156 85),(R u48 (R u42 Z2342 42) 48),Z3510,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z4154,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,(R u85 Z1167 85),(R (R Z2376 u106 106) u112 112),Z3519⟩,⟨Z335,(R u21 Z1462 21),Z2662,Z3756⟩,⟨Z764,Z1757,(R Z2881 u64 64),Z3886⟩,⟨Z989,(R u37 Z1959 37),(R Z3209 u122 122),(R Z4014 u62 62)⟩⟩,⟨⟨(R u65 Z63 65),(R u32 Z1200 32),Z2537,Z3579⟩,⟨Z459,Z1536,(R u101 (R u85 Z2742 85) 101),Z3786⟩,⟨(R u76 Z814 76),Z1821,(R u57 Z2923 57),Z3941⟩,⟨Z1032,(R u48 Z2016 48),Z3260,Z4037⟩⟩,⟨⟨Z157,(R u121 Z1268 121),Z2600,Z3645⟩,⟨(R u76 Z610 76),Z1595,Z2802,Z3826⟩,⟨Z900,(R Z1869 u116 116),Z3052,(R Z3963 u15 15)⟩,⟨(R u85 Z1068 85),Z2056,Z3323,Z4091⟩⟩,⟨⟨Z186,(R Z1336 u122 122),(R Z2645 u116 116),Z3691⟩,⟨Z683,(R u37 (R u1 Z1678 1) 37),Z2838,Z3862⟩,⟨Z932,(R u37 Z1907 37),(R u57 Z3118 57),Z3990⟩,⟨(R u85 Z1108 85),(R u37 Z2284 37),Z3441,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4158 u62 62),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1171 85),(R (R Z2429 u107 107) u112 112),Z3528⟩,⟨(R Z349 u69 69),(R u85 Z1487 85),Z2666,Z3761⟩,⟨(R Z771 u75 75),(R Z1763 u106 106),(R Z2885 u64 64),Z3900⟩,⟨Z996,(R Z1983 u47 47),(R (R Z3233 u59 59) u64 64),Z4020⟩⟩,⟨⟨(R u65 Z68 65),Z1215,Z2560,Z3613⟩,⟨(R (R Z480 u9 9) u12 12),Z1546,Z2765,Z3792⟩,⟨(R u21 (R u1 Z847 1) 21),Z1830,(R u121 Z2935 121),Z3947⟩,⟨(R Z1039 u116 116),(R u48 Z2022 48),Z3291,Z4044⟩⟩,⟨⟨(R (R Z165 u3 3) u12 12),Z1288,Z2613,Z3653⟩,⟨(R u76 (R Z614 u75 75) 76),(R u32 Z1608 32),Z2811,Z3830⟩,⟨Z906,(R u37 Z1879 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R Z3974 u15 15)⟩,⟨(R u21 Z1077 21),(R u121 Z2109 121),Z3331,Z4096⟩⟩,⟨⟨(R Z269 u5 5),(R Z1340 u122 122),Z2650,Z3710⟩,⟨Z706,(R u101 (R u65 Z1704 65) 101),Z2842,Z3868⟩,⟨Z943,(R u37 Z1913 37),(R u121 Z3137 121),Z4001⟩,⟨(R u85 Z1112 85),(R u101 Z2317 101),Z3491,Z4142⟩⟩⟩,⟨⟨⟨⟨Z35,Z4162,Z35,Z35⟩,Z1189,(R u48 (R (R Z2457 u44 44) u47 47) 48),Z3568⟩,⟨Z400,(R u32 Z1501 32),Z2672,Z3773⟩,⟨(R Z776 u75 75),(R u43 Z1782 43),Z2900,Z3910⟩,⟨(R Z1013 u28 28),(R u101 Z1988 101),Z3239,Z4027⟩⟩,⟨⟨Z87,Z1227,(R Z2566 u58 58),Z3618⟩,⟨(R u76 Z496 76),Z1553,(R Z2778 u62 62),Z3810⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1844 u44 44),(R u121 Z2939 121),Z3954⟩,⟨(R u21 Z1045 21),(R u48 Z2029 48),(R (R Z3313 u96 96) u112 112),(R Z4048 u62 62)⟩⟩,⟨⟨(R u76 Z176 76),Z1305,(R Z2619 u59 59),Z3660⟩,⟨(R (R (R Z639 u5 5) u9 9) u15 15),(R u32 (R Z1627 u28 28) 32),Z2815,Z3835⟩,⟨Z922,(R u101 Z1891 101),Z3097,(R Z3978 u15 15)⟩,⟨(R u21 Z1082 21),(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3351,(R Z4100 u62 62)⟩⟩,⟨⟨Z290,(R u76 Z1434 76),Z2654,Z3716⟩,⟨Z716,(R u42 Z1727 42),Z2852,Z3872⟩,⟨Z968,(R u101 Z1934 101),Z3192,Z4005⟩,⟨(R u21 Z1133 21),(R u48 Z2333 48),Z3506,(R Z4146 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4166,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1195,Z2488,Z3574⟩,⟨Z405,(R u32 Z1514 32),(R u37 (R u21 Z2716 21) 37),Z3780⟩,⟨(R u48 (R u32 Z797 32) 48),(R Z1813 u107 107),(R Z2908 u116 116),Z3915⟩,⟨Z1018,(R u101 Z1998 101),Z3247,Z4031⟩⟩,⟨⟨(R u65 Z127 65),Z1235,(R (R Z2591 u116 116) u122 122),Z3635⟩,⟨(R u76 Z604 76),(R u32 (R u27 Z1560 27) 32),Z2794,Z3821⟩,⟨Z896,Z1859,(R (R u121 Z2945 121) u122 122),Z3958⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2043,Z3318,Z4087⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z1314 u28 28) u58 58),(R Z2641 u116 116),Z3668⟩,⟨Z648,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2829,Z3858⟩,⟨Z926,(R u101 Z1896 101),(R (R Z3102 u116 116) u122 122),Z3982⟩,⟨(R u85 Z1103 85),(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u47 47) u59 59),Z3375,Z4107⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1442 u91 91) u96 96),Z2658,Z3722⟩,⟨Z720,Z1735,Z2862,Z3882⟩,⟨(R Z983 u91 91),(R u101 Z1939 101),Z3204,Z4010⟩,⟨(R u85 Z1157 85),(R u48 Z2344 48),Z3512,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4155,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1168 85),(R (R Z2377 u106 106) u112 112),Z3521⟩,⟨Z343,Z1470,Z2663,Z3758⟩,⟨Z765,(R Z1759 u106 106),Z2882,Z3896⟩,⟨Z990,(R u37 Z1961 37),(R Z3210 u122 122),Z4015⟩⟩,⟨⟨(R u65 Z64 65),Z1201,Z2541,Z3589⟩,⟨(R u42 Z477 42),Z1543,(R u101 (R u85 Z2745 85) 101),Z3787⟩,⟨Z830,Z1822,(R u57 Z2925 57),Z3942⟩,⟨Z1036,Z2017,Z3261,Z4038⟩⟩,⟨⟨Z160,(R u121 Z1271 121),Z2601,Z3649⟩,⟨(R u76 Z611 76),Z1599,Z2803,Z3827⟩,⟨Z901,(R Z1870 u116 116),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z3964 u15 15)⟩,⟨(R u85 Z1073 85),(R Z2058 u112 112),Z3325,Z4092⟩⟩,⟨⟨(R u76 Z187 76),(R Z1337 u122 122),Z2646,Z3696⟩,⟨Z697,(R u101 (R u65 Z1692 65) 101),Z2839,Z3863⟩,⟨Z934,(R u37 Z1908 37),(R u57 Z3124 57),Z3992⟩,⟨(R u85 Z1109 85),(R (R Z2299 u41 41) u47 47),Z3445,(R Z4112 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4159 u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,(R (R Z2430 u107 107) u112 112),Z3531⟩,⟨Z376,(R u85 Z1490 85),Z2667,Z3762⟩,⟨(R Z772 u75 75),Z1765,Z2887,Z3901⟩,⟨Z1002,(R u101 Z1985 101),(R (R (R Z3234 u47 47) u59 59) u64 64),Z4021⟩⟩,⟨⟨(R u65 Z69 65),Z1218,(R Z2562 u58 58),Z3614⟩,⟨(R u76 Z486 76),(R Z1547 u96 96),Z2766,Z3793⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1839 u44 44),(R u121 Z2936 121),Z3948⟩,⟨(R Z1040 u116 116),Z2023,Z3292,Z4045⟩⟩,⟨⟨(R u76 Z172 76),Z1293,(R Z2615 u59 59),Z3654⟩,⟨(R u76 (R Z615 u75 75) 76),(R u32 Z1609 32),Z2812,Z3831⟩,⟨Z908,(R u37 Z1880 37),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R Z3975 u15 15)⟩,⟨(R u21 Z1078 21),(R (R Z2112 u106 106) u107 107),Z3337,Z4097⟩⟩,⟨⟨Z284,(R u27 (R u11 Z1355 11) 27),Z2651,Z3712⟩,⟨Z707,Z1712,Z2849,Z3869⟩,⟨(R u27 Z945 27),Z1931,(R u121 Z3138 121),Z4002⟩,⟨Z1129,Z2325,Z3495,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4163 u62 62),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u32 Z1191 32),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3569⟩,⟨Z401,(R u32 Z1503 32),Z2673,Z3774⟩,⟨Z777,(R Z1788 u3 3),Z2905,Z3911⟩,⟨(R Z1014 u28 28),(R u101 Z1995 101),Z3241,Z4028⟩⟩,⟨⟨(R u65 Z117 65),(R Z1229 u96 96),(R Z2567 u58 58),Z3619⟩,⟨(R u76 Z497 76),(R u32 (R u27 Z1554 27) 32),Z2790,Z3816⟩,⟨(R u85 (R u65 Z875 65) 85),Z1845,(R u121 Z2941 121),Z3955⟩,⟨(R u21 Z1046 21),Z2030,(R (R Z3314 u96 96) u112 112),Z4049⟩⟩,⟨⟨Z177,(R (R Z1310 u28 28) u58 58),(R Z2620 u59 59),Z3661⟩,⟨(R (R (R Z640 u5 5) u9 9) u15 15),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2823,Z3839⟩,⟨Z923,(R u101 Z1892 101),(R (R Z3099 u116 116) u122 122),(R (R Z3979 u15 15) u62 62)⟩,⟨(R u21 Z1083 21),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3352,Z4101⟩⟩,⟨⟨Z291,Z1435,Z2655,Z3718⟩,⟨Z717,(R u42 Z1729 42),Z2855,Z3875⟩,⟨Z969,(R u101 Z1936 101),Z3193,Z4006⟩,⟨(R u21 Z1142 21),(R u42 Z2336 42),Z3508,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4167 u62 62),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u32 Z1196 32),(R u57 Z2490 57),Z3575⟩,⟨(R u65 Z437 65),(R Z1525 u62 62),(R u37 (R u21 Z2719 21) 37),Z3782⟩,⟨(R u76 Z804 76),(R Z1817 u107 107),Z2909,(R Z3916 u62 62)⟩,⟨Z1020,(R u101 Z2000 101),Z3257,(R Z4032 u62 62)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 (R u27 Z1239 27) 57),(R Z2592 u122 122),Z3641⟩,⟨(R u76 Z605 76),(R u32 Z1562 32),Z2795,Z3823⟩,⟨Z897,(R Z1865 u116 116),(R u121 Z3026 121),(R Z3959 u62 62)⟩,⟨(R u85 Z1060 85),Z2044,Z3319,Z4088⟩⟩,⟨⟨(R u76 Z182 76),Z1322,(R Z2642 u116 116),Z3670⟩,⟨Z660,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2830,Z3859⟩,⟨Z927,(R u101 Z1901 101),(R (R Z3104 u116 116) u122 122),Z3983⟩,⟨(R u85 Z1104 85),(R u76 Z2269 76),Z3385,Z4108⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u15 15),Z1447,Z2659,Z3724⟩,⟨Z721,Z1750,Z2863,Z3883⟩,⟨(R Z984 u91 91),(R u101 Z1941 101),(R Z3205 u122 122),Z4011⟩,⟨(R u85 Z1158 85),(R u42 Z2347 42),Z3514,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4156,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1169 85),Z2424,Z3524⟩,⟨Z344,(R u85 Z1475 85),Z2664,Z3759⟩,⟨Z766,(R Z1760 u106 106),(R Z2883 u64 64),(R Z3897 u15 15)⟩,⟨Z992,(R u37 Z1970 37),Z3211,Z4016⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1202 32),Z2551,Z3591⟩,⟨(R u42 Z478 42),Z1544,(R u101 (R u85 Z2746 85) 101),Z3789⟩,⟨(R u21 (R u1 Z836 1) 21),Z1824,(R u57 Z2927 57),Z3943⟩,⟨(R Z1037 u116 116),(R u48 Z2019 48),Z3262,Z4042⟩⟩,⟨⟨(R (R Z162 u3 3) u12 12),(R u121 Z1280 121),Z2604,Z3651⟩,⟨(R u76 (R Z612 u75 75) 76),(R (R Z1600 u91 91) u96 96),Z2804,Z3828⟩,⟨Z902,(R u37 Z1873 37),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R Z3969 u15 15)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2059 u112 112),Z3327,Z4094⟩⟩,⟨⟨Z258,(R Z1338 u122 122),Z2648,Z3707⟩,⟨Z702,(R u101 (R u65 Z1698 65) 101),Z2840,Z3864⟩,⟨Z936,(R u37 Z1910 37),(R Z3129 u62 62),Z3993⟩,⟨(R u85 Z1110 85),(R u101 Z2304 101),Z3454,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4160,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1187 32),(R u48 Z2450 48),Z3563⟩,⟨Z378,Z1496,Z2668,Z3763⟩,⟨(R Z773 u75 75),(R u43 Z1770 43),Z2893,Z3904⟩,⟨(R Z1010 u28 28),(R u101 Z1986 101),(R (R (R Z3236 u47 47) u59 59) u64 64),Z4022⟩⟩,⟨⟨(R u65 Z70 65),Z1220,(R Z2563 u58 58),Z3615⟩,⟨(R u76 Z488 76),(R Z1548 u96 96),Z2769,Z3794⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1842 u44 44),(R u121 Z2937 121),Z3949⟩,⟨(R Z1041 u116 116),(R u48 Z2025 48),Z3295,Z4046⟩⟩,⟨⟨Z174,Z1294,(R Z2616 u59 59),Z3656⟩,⟨(R u76 (R Z616 u75 75) 76),(R u32 Z1614 32),Z2813,Z3832⟩,⟨Z920,(R u37 (R Z1888 u5 5) 37),Z3084,(R Z3976 u15 15)⟩,⟨(R u21 Z1080 21),(R u42 Z2135 42),Z3339,Z4098⟩⟩,⟨⟨Z287,(R u27 (R u11 Z1358 11) 27),Z2652,Z3713⟩,⟨Z708,(R u42 Z1723 42),Z2850,Z3870⟩,⟨(R u27 Z954 27),(R u101 Z1932 101),(R u121 Z3143 121),Z4003⟩,⟨(R u21 Z1130 21),Z2329,Z3500,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4164,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1193 32),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3570⟩,⟨Z402,(R u32 Z1511 32),Z2700,Z3775⟩,⟨(R u48 Z792 48),Z1797,(R Z2906 u116 116),Z3913⟩,⟨(R Z1015 u28 28),(R u101 Z1996 101),Z3245,Z4029⟩⟩,⟨⟨(R u65 Z118 65),(R Z1230 u96 96),(R (R Z2588 u116 116) u122 122),Z3620⟩,⟨(R u76 Z499 76),(R u32 Z1557 32),Z2792,Z3817⟩,⟨Z883,Z1849,(R u121 Z2942 121),Z3956⟩,⟨(R u21 Z1049 21),(R u48 Z2031 48),(R (R Z3315 u96 96) u112 112),Z4079⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z1311 u28 28) u58 58),Z2636,Z3663⟩,⟨Z645,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2824,Z3841⟩,⟨Z924,(R u101 Z1894 101),(R (R Z3100 u116 116) u122 122),(R Z3980 u15 15)⟩,⟨(R u21 Z1085 21),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3359,Z4102⟩⟩,⟨⟨Z293,(R u76 Z1436 76),Z2656,Z3719⟩,⟨Z718,(R u42 Z1730 42),Z2856,Z3880⟩,⟨Z972,(R u101 Z1937 101),Z3198,Z4008⟩,⟨(R u21 Z1144 21),(R u48 (R u42 Z2340 42) 48),Z3509,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 Z1197 32),Z2511,Z3577⟩,⟨(R u65 Z449 65),Z1532,(R u37 (R u21 Z2720 21) 37),Z3783⟩,⟨Z805,Z1818,(R Z2910 u116 116),Z3917⟩,⟨Z1021,Z2009,Z3258,Z4033⟩⟩,⟨⟨(R Z139 u75 75),(R u57 Z1242 57),(R (R Z2593 u116 116) u122 122),Z3642⟩,⟨(R u76 Z606 76),(R u27 Z1566 27),Z2796,Z3824⟩,⟨Z898,(R Z1867 u116 116),(R u121 Z3027 121),Z3960⟩,⟨(R u85 Z1064 85),Z2049,Z3321,Z4089⟩⟩,⟨⟨(R u76 Z184 76),Z1325,(R Z2643 u116 116),Z3672⟩,⟨(R Z669 u69 69),(R u37 (R u1 Z1666 1) 37),Z2832,Z3860⟩,⟨Z929,(R u101 (R Z1904 u69 69) 101),Z3105,Z3984⟩,⟨(R u85 Z1106 85),(R (R (R Z2270 u106 106) u107 107) u112 112),Z3399,Z4109⟩⟩,⟨⟨Z331,(R u21 Z1449 21),Z2660,Z3733⟩,⟨Z723,Z1751,Z2875,Z3884⟩,⟨Z985,Z1957,(R Z3206 u122 122),Z4012⟩,⟨(R u85 Z1159 85),Z2365,Z3515,(R Z4152 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
