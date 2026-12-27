import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2727481 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 101716705222793) (lf 189122443157528) (lf 3178841)) (node (lf 17043571204103) (lf 103366241058964) (lf 13134550210374361710628) (lf 98966247473176)) (node (lf 118208171532435) (lf 9298023808194401632412) (lf 2089175) (lf 17046986878)) (node (lf 106113677910169) (lf 13960265924) (lf 3178773) (lf 138553766936676))) (node (node (lf 13221568645) (lf 7315365933) (lf 139103322218715) (lf 3424613)) (node (lf 1204243) (lf 101717107875993) (lf 1621361843598295080) (lf 10940022812)) (node (lf 828750302635262088) (lf 106115691405471) (lf 8255135803) (lf 126455917625396)) (node (lf 319523) (lf 5436448837) (lf 3211559) (lf 319523))) (node (node (lf 13355786375) (lf 35737416622121) (lf 69825498701903) (lf 3539315)) (node (lf 99516071190675) (lf 9150449853405433495704) (lf 1957999) (lf 13087522846)) (node (lf 8117414157133615939732) (lf 141300197695665) (lf 1720444884831944766) (lf 136352327729216)) (node (lf 125906229469349) (lf 14966989007) (lf 3473717) (lf 125906229469349))) (node (node (lf 11342520455) (lf 12953460881) (lf 9371950412022486253726) (lf 3539327)) (node (lf 17044108140563) (lf 106115557187765) (lf 140753462198480) (lf 1597603)) (node (lf 53328528793625) (lf 1876165) (lf 9482770506747171569856) (lf 15302574180)) (node (lf 127005875314855) (lf 15101206733) (lf 3227973) (lf 127005875314855)))) (node (node (node (lf 1204359) (lf 828755251310133384) (lf 104576584825608357357961242) (lf 3391835)) (node (lf 87420906365063) (lf 11437260579116744491030) (lf 15369535652) (lf 13087473688)) (node (lf 1253401) (lf 69823350956091) (lf 1761463) (lf 13087604776)) (node (lf 106113677893785) (lf 13960265864) (lf 3375385) (lf 138553901154406))) (node (node (lf 13221798021) (lf 15906218149) (lf 139103053766813) (lf 3408231)) (node (lf 10134659219) (lf 106115288703129) (lf 1941739) (lf 13087506460)) (node (lf 10404369013426366930962) (lf 105015642808479) (lf 1711436586065559612) (lf 13087719478)) (node (lf 1368227) (lf 14027432133) (lf 3424553) (lf 1368227))) (node (node (lf 13355901063) (lf 11215841098488869093392) (lf 12913153249393756454942) (lf 3219847)) (node (lf 12147925139) (lf 1548349) (lf 17114718439) (lf 15771877406)) (node (lf 86441664369572614550798350) (lf 9445602263833815416992) (lf 17249067257) (lf 15033172035)) (node (lf 8412490009117514285188) (lf 13893165199) (lf 3408183) (lf 8412490009117514285188))) (node (node (lf 11342520453) (lf 3691405331) (lf 12986944728738600517664) (lf 9663963152)) (node (lf 30238247673863) (lf 139100906021045) (lf 140753461969072) (lf 15033720928)) (node (lf 53328528777241) (lf 15369543813) (lf 3227907) (lf 16644751480)) (node (lf 1384489) (lf 15101206673) (lf 3293511) (lf 1384489)))) (node (node (node (lf 1597587) (lf 10994736881380318609442) (lf 1810525) (lf 3375457)) (node (lf 783713206245908614) (lf 1396149973036613654) (lf 13208337187768711561254) (lf 126454038577176)) (node (lf 10330573015638421454868) (lf 35738356146207) (lf 991320) (lf 126455112319016)) (node (lf 106113677861009) (lf 1679555) (lf 3522841) (lf 16912449643))) (node (node (lf 1543577607) (lf 7449485359) (lf 139103322218701) (lf 3260777)) (node (lf 15944596496403) (lf 136901614280857) (lf 68726792429613) (lf 126454307012636)) (node (lf 837756402579759250) (lf 1441187619047702576) (lf 140754468831452) (lf 126456051843126)) (node (lf 55528894308389) (lf 15906480325) (lf 3195179) (lf 55528894308389))) (node (node (lf 22541666164743) (lf 106114751783057) (lf 123710025162959) (lf 3441021)) (node (lf 99516071190661) (lf 35738221977629) (lf 16040714415) (lf 12080021539)) (node (lf 8191210140077751713934) (lf 680003) (lf 141304224751841) (lf 15435874371)) (node (lf 30239321546759) (lf 1712209) (lf 3522871) (lf 30239321546759))) (node (node (lf 11342651529) (lf 1387137825643986964) (lf 1013431976714698912) (lf 14362476560)) (node (lf 100615582834835) (lf 139101174472885) (lf 811059) (lf 15436374118)) (node (lf 53328528744465) (lf 15503843527) (lf 3326211) (lf 126458870415456)) (node (lf 10920940892388331929636) (lf 1802436) (lf 3244363) (lf 10920940892388331929636)))) (node (node (node (lf 2483200005) (lf 1532067) (lf 68725987057693) (lf 3514795)) (node (lf 7674638247921714299016) (lf 101717107974313) (lf 66527500754985) (lf 138548666662936)) (node (lf 720660063086346376) (lf 34638307647519) (lf 8389615707) (lf 13087703092)) (node (lf 8264866511433774596240) (lf 1925327) (lf 3359007) (lf 8264866511433774596240))) (node (node (lf 2617434119) (lf 11879702695) (lf 16980353181) (lf 3285391)) (node (lf 29138736029701) (lf 136901614182553) (lf 16980484301) (lf 10603487262)) (node (lf 85837127663781805736280084) (lf 106115691323553) (lf 1153060608667254972) (lf 13087801408)) (node (lf 88255274378863047984037892) (lf 5436465167) (lf 3178801) (lf 88255274378863047984037892))) (node (node (lf 92918464454791) (lf 106114751766673) (lf 123710025097375) (lf 3383707)) (node (lf 12147990677) (lf 68723839311901) (lf 17248919761) (lf 12885426211)) (node (lf 35736342749213) (lf 1613893) (lf 17249018081) (lf 16644595832)) (node (lf 88859811084653856798556166) (lf 15101206735) (lf 3440961) (lf 88859811084653856798556166))) (node (node (lf 42333143965709) (lf 103915996881045) (lf 6913040483) (lf 86871619387416)) (node (lf 118208171548823) (lf 103915996946589) (lf 2040039) (lf 16644333688)) (node (lf 88521357631633) (lf 15503777927) (lf 3547567) (lf 139653010145376)) (node (lf 97318121824421) (lf 14967038103) (lf 3178833) (lf 97318121824421))))) (node (node (node (node (lf 1106053) (lf 6789194545579406164104) (lf 189124053770264) (lf 3211609)) (node (lf 25840603766799) (lf 846777897163456660) (lf 13134568224772871192612) (lf 100065759117336)) (node (lf 118208171532423) (lf 1564735) (lf 2089143) (lf 98967321215016)) (node (lf 106113677910161) (lf 114362498449544) (lf 3195157) (lf 139653278580836))) (node (node (lf 11074117765) (lf 15906250925) (lf 123709890977949) (lf 3457381)) (node (lf 1543675923) (lf 136901614297257) (lf 893035) (lf 98966515908636)) (node (lf 17044376608787) (lf 106115691372719) (lf 2072701) (lf 136351522422836)) (node (lf 417827) (lf 7315529805) (lf 3309863) (lf 417827))) (node (node (lf 10134610055) (lf 26941189333009) (lf 69825498701855) (lf 3252619)) (node (lf 10268876947) (lf 4228358203) (lf 69826438291535) (lf 14362591262)) (node (lf 8117414157133615890572) (lf 9445602264933595545776) (lf 1720444884026638398) (lf 139650862661696)) (node (lf 125905424130181) (lf 16040730831) (lf 3506485) (lf 125905424130181))) (node (node (lf 9731907717) (lf 3691421747) (lf 1843297) (lf 83572547584016)) (node (lf 30238247673875) (lf 106115557187741) (lf 140753462198448) (lf 1753123)) (node (lf 53330676293663) (lf 1613957) (lf 3162371) (lf 15436791910)) (node (lf 127004935774343) (lf 1843409) (lf 3293509) (lf 127004935774343)))) (node (node (node (lf 1335431) (lf 828759099802173576) (lf 14967087323) (lf 3178845)) (node (lf 113809185431687) (lf 1396149973036711974) (lf 1892455) (lf 14362542104)) (node (lf 18143619768341) (lf 35738356211759) (lf 2039929) (lf 14362673192)) (node (lf 123705863938201) (lf 13960249480) (lf 3408153) (lf 139653412798566))) (node (node (lf 7231862348606289805445) (lf 15906349229) (lf 15101305037) (lf 3424615)) (node (lf 10403094675) (lf 136902151184565) (lf 1958123) (lf 14362574876)) (node (lf 87421711769747) (lf 9371806279240076607646) (lf 14020088513050138345532) (lf 14362787894)) (node (lf 1351717) (lf 14832771277) (lf 3457321) (lf 1351717))) (node (node (lf 13356032135) (lf 11215908654132681342992) (lf 123710025195735) (lf 3375485)) (node (lf 86321931657349) (lf 68723839311931) (lf 16040911055) (lf 136350046027806)) (node (lf 86441664369572614550765582) (lf 1597507) (lf 17249067233) (lf 15033983072)) (node (lf 8412526040113556504708) (lf 16040845519) (lf 3424567) (lf 8412526040113556504708))) (node (node (lf 92919001391241) (lf 1482805) (lf 12986944728738600452128) (lf 10939924496)) (node (lf 30238650327047) (lf 139100906021021) (lf 140753327751344) (lf 15301640227)) (node (lf 35736342732817) (lf 1630279) (lf 3252619) (lf 16913186940)) (node (lf 26940786663461) (lf 6107586579) (lf 3342663) (lf 26940786663461)))) (node (node (node (lf 873787397950718084) (lf 1433773) (lf 68725987057755) (lf 3408225)) (node (lf 44533509398543) (lf 11437260579116744491030) (lf 130857387475110) (lf 10201423896)) (node (lf 10330573015638421454856) (lf 69823350956079) (lf 8121024600) (lf 136350717116456)) (node (lf 123708011454617) (lf 1925325) (lf 3162395) (lf 17047576702))) (node (node (lf 4764803079) (lf 7449468967) (lf 139103322218653) (lf 3309933)) (node (lf 29139004465171) (lf 106115288604825) (lf 13429720636300764741676) (lf 15771861020)) (node (lf 981886983952629915) (lf 1441187619047702560) (lf 140754468831420) (lf 136351656640566)) (node (lf 55528088969221) (lf 14832738445) (lf 3244331) (lf 55528088969221))) (node (node (lf 22541666164741) (lf 12953460911) (lf 140202833862871) (lf 3506557)) (node (lf 10268876933) (lf 68723839311925) (lf 9372022478413690945710) (lf 12080930868)) (node (lf 1318945) (lf 811075) (lf 17249050849) (lf 15436636262)) (node (lf 56628540153895) (lf 1513254010252525584) (lf 3350935) (lf 56628540153895))) (node (node (lf 6198790635083801870468) (lf 1387141674136010772) (lf 1153045214564941984) (lf 15771762704)) (node (lf 118207768879251) (lf 106115557073053) (lf 679987) (lf 1925155)) (node (lf 53330676293657) (lf 13893165191) (lf 3350935) (lf 15772418144)) (node (lf 10920940888539839889416) (lf 1802388) (lf 3260747) (lf 10920940888539839889416)))) (node (node (node (lf 4630683653) (lf 1053944579064430754) (lf 68725718491165) (lf 3539297)) (node (lf 7674638256168252850316) (lf 106115288719529) (lf 66527500738601) (lf 139648178307096)) (node (lf 828750302635278484) (lf 69823216672815) (lf 8389615675) (lf 14362771508)) (node (lf 8265006124671624773776) (lf 1794243) (lf 3490079) (lf 8265006124671624773776))) (node (node (lf 4764917767) (lf 16040468655) (lf 9298167940976811278492) (lf 3482023)) (node (lf 29139004465157) (lf 7084382990303170461848) (lf 16980484269) (lf 10940039198)) (node (lf 85837127663781805736230924) (lf 106115557171361) (lf 2089087) (lf 14362869824)) (node (lf 99517413531813) (lf 7449731143) (lf 3375413) (lf 99517413531813))) (node (node (lf 9731907719) (lf 12953460909) (lf 122610245099679) (lf 3408255)) (node (lf 12147925125) (lf 33538661785629) (lf 17248919729) (lf 12886237248)) (node (lf 53328528793629) (lf 1459208065340948484) (lf 17249018049) (lf 16913031292)) (node (lf 100617059377319) (lf 14027448465) (lf 3506497) (lf 100617059377319))) (node (node (lf 86321394720901) (lf 103366442524836) (lf 59930430971941) (lf 10200834072)) (node (lf 100615582834823) (lf 139100905971885) (lf 2040023) (lf 16912449571)) (node (lf 106113677910173) (lf 118211393151111) (lf 3383707) (lf 126459138850916)) (node (lf 92919941079177) (lf 122060220711062) (lf 3293521) (lf 92919941079177))))) (node (node (node (node (lf 1204357) (lf 828759099802173604) (lf 6376104027) (lf 3227993)) (node (lf 43432789811215) (lf 1499191) (lf 15839568068) (lf 105563317338136)) (node (lf 6715326495144419672198) (lf 35738356244535) (lf 1892567) (lf 100066832859176)) (node (lf 123708011454623) (lf 114362498449544) (lf 3211543) (lf 15772467302))) (node (node (lf 11074183301) (lf 12684992677) (lf 16980353243) (lf 3539301)) (node (lf 1812111379) (lf 136901614297241) (lf 909419) (lf 100066027552796)) (node (lf 32437673631771) (lf 106115691307167) (lf 1711436586065690716) (lf 139650057355316)) (node (lf 811043) (lf 7315497029) (lf 3375401) (lf 811043))) (node (node (lf 13355835527) (lf 35737416622097) (lf 69825364451359) (lf 3449251)) (node (lf 99516339626131) (lf 4094124083) (lf 69826438291503) (lf 125354929586206)) (node (lf 1302559) (lf 9445602264933595545760) (lf 14093884496544365527102) (lf 1753155)) (node (lf 125906229436549) (lf 14966972615) (lf 3522869) (lf 125906229436549))) (node (node (lf 92919001325701) (lf 3959857203) (lf 53332690051105) (lf 85771570872336)) (node (lf 17044108140551) (lf 139101174472891) (lf 130857723101360) (lf 1753251)) (node (lf 18143888220177) (lf 15369543813) (lf 3187075) (lf 1753195)) (node (lf 8486322024707362447522) (lf 15101206673) (lf 3342661) (lf 8486322024707362447522)))) (node (node (node (lf 1597575) (lf 828759099802157192) (lf 14832853147) (lf 3211615)) (node (lf 113810124972175) (lf 1396149973036711958) (lf 61029942616103) (lf 123155503644696)) (node (lf 48929945346057) (lf 35738356211743) (lf 8121024600) (lf 123156577386536)) (node (lf 123705863938193) (lf 12175328519692063703106) (lf 3424537) (lf 16643981419))) (node (node (lf 1105927) (lf 3288719399) (lf 16980386013) (lf 3457383)) (node (lf 84672462880915) (lf 101716973658265) (lf 1941613) (lf 123155772080156)) (node (lf 120407194837147) (lf 1581121) (lf 141304224653533) (lf 123157516910646)) (node (lf 29140078370853) (lf 15906513101) (lf 3522857) (lf 29140078370853))) (node (node (lf 7305658333200028598407) (lf 106114751783081) (lf 140202833862875) (lf 3391869)) (node (lf 99516339658901) (lf 68723570860061) (lf 16040911023) (lf 11274616867)) (node (lf 8191075032088930599054) (lf 565315) (lf 17249067201) (lf 15301640259)) (node (lf 1368103) (lf 14966972559) (lf 3473719) (lf 1368103))) (node (node (lf 10268844169) (lf 1387141674136125476) (lf 12986944727638820388896) (lf 105562780467216)) (node (lf 10256524826167014998022) (lf 106115557138605) (lf 1007715) (lf 15302156388)) (node (lf 53330676293661) (lf 1468216364241534982) (lf 3260675) (lf 17047404670)) (node (lf 57727112241189) (lf 1522266157645053970) (lf 3162443) (lf 57727112241189)))) (node (node (node (lf 1409359877) (lf 1532077) (lf 68725718605853) (lf 3440993)) (node (lf 114910844690577) (lf 855785096552431766) (lf 66527500755045) (lf 15771828248)) (node (lf 10330573015638421438472) (lf 69823350956063) (lf 17181909176) (lf 138549740404776)) (node (lf 123708011454609) (lf 1695939) (lf 3277083) (lf 138555109113976))) (node (node (lf 1543626759) (lf 7449600047) (lf 16980353229) (lf 3162479)) (node (lf 15944596496389) (lf 136902151184553) (lf 16980484325) (lf 136349911810076)) (node (lf 51129237069845) (lf 1441187619047604256) (lf 140754468700348) (lf 138550679928886)) (node (lf 55528894341157) (lf 1695823) (lf 3260715) (lf 55528894341157))) (node (node (lf 22541666230281) (lf 106114751766697) (lf 123710025162911) (lf 3539325)) (node (lf 12147957909) (lf 35738221912093) (lf 16040960209) (lf 12214255651)) (node (lf 18144022470681) (lf 1614019) (lf 17249050817) (lf 1925187)) (node (lf 56628540203047) (lf 15101206735) (lf 3375425) (lf 56628540203047))) (node (node (lf 15944059559941) (lf 103916265447573) (lf 1153045214564843680) (lf 136349106503696)) (node (lf 87421443301511) (lf 139101174472877) (lf 1666398938913718322) (lf 1925283)) (node (lf 53330676293649) (lf 15503909063) (lf 3416479) (lf 136354475212896)) (node (lf 10920940892388331929608) (lf 1605780) (lf 3293515) (lf 10920940892388331929608)))) (node (node (node (lf 10000343173) (lf 4094042157) (lf 12839366271999406604316) (lf 3375461)) (node (lf 7674638256168252850312) (lf 106115288719513) (lf 1621361843598311524) (lf 86871887822876)) (node (lf 828746454143238280) (lf 69823216672799) (lf 8523833435) (lf 123157382692916)) (node (lf 1335331) (lf 1925339) (lf 3522847) (lf 1335331))) (node (node (lf 10134560903) (lf 16040452263) (lf 1826911) (lf 3359091)) (node (lf 10182728842672787832836) (lf 9150449853405433594024) (lf 139104127590573) (lf 100066161770526)) (node (lf 103914654638229) (lf 106115557105825) (lf 1720444884832075870) (lf 125357211287616)) (node (lf 125905692598437) (lf 7449862223) (lf 3391797) (lf 125905692598437))) (node (node (lf 92919001325703) (lf 12953460905) (lf 122609976598687) (lf 3441023)) (node (lf 6641530511650192507012) (lf 68723570810909) (lf 15906513073) (lf 1597475)) (node (lf 18144022437905) (lf 1679557) (lf 141303956119745) (lf 17047249022)) (node (lf 96218610196615) (lf 15101206733) (lf 3522881) (lf 96218610196615))) (node (node (lf 918828892453732493) (lf 103366442524820) (lf 13134568226422340206660) (lf 10939990040)) (node (lf 118207768879239) (lf 139100905906333) (lf 2039991) (lf 16912769148)) (node (lf 123705863954589) (lf 8486466157489704943750) (lf 3178761) (lf 15772450916)) (node (lf 97318121808009) (lf 66526963769369) (lf 3277139) (lf 97318121808009))))) (node (node (node (node (lf 1597573) (lf 792726454291169416) (lf 6376087635) (lf 3277145)) (node (lf 9961593105863934074886) (lf 34638307581975) (lf 15839568036) (lf 10201096216)) (node (lf 7896026205551422750854) (lf 35738356244511) (lf 1892535) (lf 105564391079976)) (node (lf 88521223381137) (lf 13289160840) (lf 3277079) (lf 136354877866086))) (node (node (lf 13221666949) (lf 11611185293) (lf 14832853149) (lf 3359079)) (node (lf 5570207763) (lf 106115288703145) (lf 1007723) (lf 105563585773596)) (node (lf 50029859676187) (lf 105015911309471) (lf 1711436586065690684) (lf 105565330604086)) (node (lf 1351843) (lf 7315628109) (lf 3408169) (lf 1351843))) (node (node (lf 11208417415) (lf 35737416572945) (lf 69825364353055) (lf 3187075)) (node (lf 10537312403) (lf 12685107355) (lf 13503516619794991923246) (lf 126454441230366)) (node (lf 86441664369572614550798358) (lf 9445602264933327044768) (lf 17249067261) (lf 1753283)) (node (lf 6641602578041397330052) (lf 16040714439) (lf 3359031) (lf 6641602578041397330052))) (node (node (lf 10268778629) (lf 3959873587) (lf 53332690018337) (lf 86871082516496)) (node (lf 30238650343447) (lf 103916399665309) (lf 1153052362329948336) (lf 15033172003)) (node (lf 35736342732825) (lf 15369609413) (lf 3195139) (lf 1925334)) (node (lf 8486322024707295297670) (lf 1712273) (lf 3211591) (lf 8486322024707295297670)))) (node (node (node (lf 1335443) (lf 385069) (lf 122060556427418) (lf 3318163)) (node (lf 96217938911367) (lf 1396146124410372118) (lf 13208364209916567371814) (lf 125354526933016)) (node (lf 10330320810210796666888) (lf 69823350956087) (lf 991336) (lf 125355600674856)) (node (lf 123708011454621) (lf 1695949) (lf 3490073) (lf 16644923512))) (node (node (lf 1006706695) (lf 4228259887) (lf 15101304989) (lf 3539303)) (node (lf 1220629) (lf 136901614280873) (lf 68726792429645) (lf 125354795368476)) (node (lf 120407194820755) (lf 11806208975238779502624) (lf 139104127525053) (lf 125356540198966)) (node (lf 55528357437477) (lf 14832738501) (lf 3162411) (lf 55528357437477))) (node (node (lf 1122313) (lf 11879702697) (lf 123710025195679) (lf 3416479)) (node (lf 10537345173) (lf 35738221977645) (lf 17114718415) (lf 11275624488)) (node (lf 8191210140627843104918) (lf 581699) (lf 17249050873) (lf 15302418532)) (node (lf 30239724216359) (lf 8781650092566125265038) (lf 3506487) (lf 30239724216359))) (node (node (lf 11342585993) (lf 1387141674136125460) (lf 1153045214564942032) (lf 13087408144)) (node (lf 87421443301523) (lf 106115557138589) (lf 1007667) (lf 15435874339)) (node (lf 35736342700049) (lf 14430101703) (lf 3293443) (lf 125359358771296)) (node (lf 10920688686960707141640) (lf 14832672917) (lf 3195211) (lf 10920688686960707141640)))) (node (node (node (lf 4630585349) (lf 1532079) (lf 68725987057741) (lf 3490145)) (node (lf 7674566190327676371080) (lf 106115288719541) (lf 57731273498665) (lf 136349643374616)) (node (lf 101715631349909) (lf 69823216705591) (lf 8523849851) (lf 139649252048936)) (node (lf 7084274890716363292816) (lf 1794255) (lf 3490077) (lf 139654620758136))) (node (node (lf 4764852231) (lf 7449468943) (lf 14832738461) (lf 3211631)) (node (lf 29139004497941) (lf 136902151184537) (lf 15906676909) (lf 139648446742556)) (node (lf 51131384569883) (lf 1441187618913386528) (lf 139104060407996) (lf 139650191573046)) (node (lf 55528894275589) (lf 7449747535) (lf 3309867) (lf 55528894275589))) (node (node (lf 9740061023700435124228) (lf 11879686313) (lf 140202833862863) (lf 3359103)) (node (lf 10537312389) (lf 68723839311917) (lf 17248936113) (lf 12215148598)) (node (lf 18144022470673) (lf 1630403) (lf 141304224555201) (lf 16643981379)) (node (lf 56628540137479) (lf 1712335) (lf 3408193) (lf 56628540137479))) (node (node (lf 24740957921293) (lf 101716973625493) (lf 1153045214430625952) (lf 85772107743256)) (node (lf 100615985504407) (lf 139101174472861) (lf 2089209) (lf 16643981347)) (node (lf 88521357631641) (lf 14430036103) (lf 3514795) (lf 138553498501216)) (node (lf 10920940892388331913224) (lf 14765555860) (lf 3342667) (lf 10920940892388331913224)))) (node (node (node (lf 11074084997) (lf 7315267629) (lf 15101305051) (lf 3391845)) (node (lf 7674638256168252833928) (lf 136902151184567) (lf 1621361843598311464) (lf 10469269532)) (node (lf 828750302635278472) (lf 106115691405495) (lf 8523833403) (lf 125356405981236)) (node (lf 303139) (lf 1053962173398220994) (lf 3195173) (lf 303139))) (node (node (lf 11208302727) (lf 1450033) (lf 69825498701915) (lf 3391859)) (node (lf 86321931657363) (lf 9150418326558640242840) (lf 9298226494919463764140) (lf 105563719991326)) (node (lf 121508719730829) (lf 141300197728417) (lf 1720444884832075838) (lf 126456722931776)) (node (lf 99517145063557) (lf 14027448519) (lf 3424565) (lf 99517145063557))) (node (node (lf 10268778631) (lf 11879653521) (lf 9371954918371161129118) (lf 3506559)) (node (lf 1237015) (lf 68723570745373) (lf 17248690353) (lf 1335363)) (node (lf 35736342749209) (lf 15369609413) (lf 17248821441) (lf 15034138720)) (node (lf 100616656707719) (lf 1712333) (lf 3547567) (lf 100616656707719))) (node (node (lf 918828892453707908) (lf 101167217803412) (lf 13134568226422340206628) (lf 92369177608216)) (node (lf 118209782161559) (lf 7084401006900703232156) (lf 2089191) (lf 17046683683)) (node (lf 88521357598865) (lf 14027382921) (lf 3326223) (lf 136354743648356)) (node (lf 101716168319113) (lf 189124053827673) (lf 3342675) (lf 101716168319113))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e660ac830d0665 0x16362c686450c29 0xc7430ac5170a81 0x187e327861e8f37) (w 0x16243cec6590b8d 0x1e7e221879a8b13 0x184c3d0c64f0c99 0x14402980008f47)) (q (w 0x1fc04580988f4b 0x196432b408b873e 0x9f23d4c64b0f4f 0x4a3d5c28103fe) (w 0xfea3d6c0ef01ea 0xfd23d7c45106de 0x1ece06d87b186c6 0x1c1a3dac0b704dd))) (q (q (w 0x86a383c7410572 0x47a190c321064a 0x3541f947b78302 0x1eee32785d68f73) (w 0x17ba3dec2b70e0d 0xacc38947bf8c92 0x11ba383c7070f7a 0x196430847bd87c6)) (q (w 0x18f427a47c18cae 0x19142df463d8af6 0x1361bb804c8b7f 0xa2c3e1c79d0b75) (w 0x1f1e25a84848f8b 0x185a3e4c57b0b75 0x1eec2de46178c32 0x1a1415a86968f97)))) (q (q (q (w 0xfc2383c7070cfe 0xddc1fd47cd86ba 0x1f4618785408f9f 0x17523e9c2af0a29) (w 0x12543b747d58cb2 0x1f661f183888faf 0x9ca3edc79d0ba9 0xcbe19785d90b7e)) (q (w 0x3b23eec0d50d45 0x95410d45858b0a 0x1f861ae83f68fbf 0x11da2e3c5c70515) (w 0x98c13847e387c6 0x1f9e27d876c8fcb 0x15dc2cb47e989ee 0x16dc30785f48aef))) (q (q (w 0x9f22cbc211071a 0xddc00947eb8192 0x1fbe17885348fdb 0x1f1613187c50fc9) (w 0x1e6a3f8c1df0529 0x1c6a3f9c46b0f82 0x1f723fac70b055a 0x10e41f947dd819e)) (q (w 0xe1c1d483888fef 0x1fe632785bc8753 0x1d6637c87590025 0x1fee15082b90e65) (w 0xd7421b80c707ed 0x1f563ea86568ffb 0x1cea3f6c3570fd9 0x8323ffc75f0326))))) (q (q (q (q (w 0x12b429c480184ba 0x201622587ce9007 0x1502313c6590c4d 0xb44197451d8a3a) (w 0x16de2db8210865f 0x1382403c55f09d1 0xebc1cf48098762 0x11d423b83c50816)) (q (w 0xa342ba85c89017 0x1f963f282630b7a 0x3360c480cd0241 0x3cc35d86c10025) (w 0x1b0a360c0f901fa 0x1b0437287470f5a 0x1eb612e820a8d83 0x1942406c7db0665))) (q (q (w 0x14a4137880f8b7e 0x204605b841905ba 0x14a2328c6450ca1 0x1b408c4813901e) (w 0x205e2088528902b 0xa223d4c7a90a4d 0xa2618687990fb6 0x14a4145879d0c95)) (q (w 0xa2a40cc517061e 0x2034145481b861e 0x1eec326480d861e 0x48240ec3330f77) (w 0x19142ec481f8196 0xd8424448218b52 0xd741ef838a9047 0x1064409826c904b)))) (q (q (q (w 0x54433c482785ba 0xe343df86369053 0xc5419a482b898e 0x19142e5482d82c6) (w 0x150414585cb8cba 0x16cc3218568905f 0xbec10d48318002 0x16a632285a885f7)) (q (w 0x14a217dc2e905f5 0x14a2419c5750c9a 0x98c13647a38f46 0x20de131828a906b) (w 0xbae17582fd0435 0x150217ec1b10901 0x15cc2b847c18f82 0x121c26d820c8ae3))) (q (q (w 0x20da26dc2af0382 0x145c2944573861e 0x110c18e882e9073 0x2074294483b8a2e) (w 0x20fe3e58332907b 0x1e8c234484184de 0x13a411184e08f47 0x149a111c4e1097e)) (q (w 0x15e42c848438f76 0x2422c1150b23 0x171a423c56b0ad2 0xeb425f457b8af6) (w 0x16b21d6c4e309d2 0x15e42e845ad8af2 0x15e62bc85c48b8f 0x8422e2c8310421)))))) (q (q (q (q (q (w 0x13c414545b38b66 0x17c62f8838c8ba3 0x86a418c2e10435 0x9f217cc2f905ce) (w 0x13bc3e84849844a 0x4542c6846c9097 0x15ac2b487a48b1b 0x15ae07382908ad3)) (q (w 0x1e960b981690d4d 0x2426c4ef0a81 0x15aa2b1c5650ac6 0x18ec2d54565863a) (w 0x213e18682908b57 0x2bc428c41107e5 0x21561b4848890a7 0x215e28b830f1079))) (q (q (w 0x14a20a0c12b0281 0x193442cc26f09de 0x164a2bac5750b7a 0x211430d45938c8e) (w 0x194c2e188588b7b 0x19362a784e88b87 0x9b2329c2b90a29 0x17ec1e9483f907e)) (q (w 0x1efc30645fb8c1e 0x1c4090460d871a 0x20c2422c2b90f7f 0x1f6c148483185da) (w 0x5dc4224859866a 0x9c4278847e908b 0x494093859690b7 0x1886328862090bb)))) (q (q (q (w 0xb8e17182f30435 0xbce10a81c904f5 0x165a328c18f0691 0x9fa42fc4c3098a) (w 0x21860688121003e 0x17342a284ef0525 0x18b4322863b0cba 0xf7423b42938c56)) (q (w 0x123a218c43110c7 0x188423f42938526 0x188625881af0a56 0xc8232bc7c90cad) (w 0x1f261a2834904b6 0x11d2316c63b0c59 0x115423a486587b2 0xb7e16f862090cf))) (q (q (w 0x18861ec845108e9 0x217240fc067103d 0x20c2e248698106 0x52c09281230102) (w 0x188a040c157028e 0x156428a40838c76 0x18ee18f821a8c47 0xfd2435c4b50a65)) (q (w 0xf8c274486d81aa 0x15c62b8800090df 0x4e409d807710b9 0x112c1fd413982ae) (w 0x226044809c90e3 0x123a04ec2170601 0x212413f430188f2 0x1400181069093))))) (q (q (q (q (w 0x17762ef85dc820f 0x9fc1fa83610391 0x614190834690e7 0x18ae322862a90eb) (w 0x69c322c0d504fd 0x21e621683f290ef 0x86a43dc43d08e5 0xfd243ec2f505ca)) (q (w 0x177c2ce487f8042 0x177e3d486148b3b 0x1f623d4c5170a7d 0xb64358488186f2) (w 0x96c1a448838f12 0x89c0e442ed85da 0x792011c1a70046 0x12ac26941e58352))) (q (q (w 0xdf61ab837c844f 0x12fa0d4c1a903cd 0x69c0e441e78952 0x71e0d381c68393) (w 0x12ca0e5c1a70395 0x6840ec44ab8946 0xfb61a883ec83b3 0xd6a1a7c34f06d9)) (q (w 0x1294263434d869a 0x6e60cf81b886b7 0x202a066c2a90199 0x864179436d86aa) (w 0x12ce252885e85e7 0x2045c00d0115 0x159c00044bf8ade 0x62b68000898f)))) (q (q (q (w 0x842269c5af0421 0x16d410845678b62 0x15b62f6838c8423 0xe322b7c5ef0719) (w 0x17d41c645af8be6 0xe362fb838c8b63 0xfb22dac5fd07d9 0x182420443ed8bfe)) (q (w 0x17b631f84f48813 0x166227ac64109e9 0x193c20445998cb2 0x17b632785ec8813) (w 0x166a2c7c6190b1d 0x191c31a459b8c32 0x134e32384d28bdf 0x160a2b6c6470ad9))) (q (q (w 0x19242cf45838c92 0x131e32484c68b3f 0x15ba2b3c6490acd 0x190c2f0456f8c92) (w 0x17ce32186048bc3 0x22fac6390c61 0x18e410840018c72 0x16be31c85ae8423)) (q (w 0x17a22f1c60f0bc5 0x183c25f45e98c1e 0x16c630785b0897f 0x4a2bfc5d30afd) (w 0xd540094395872a 0x174e36e801286ab 0x4a1a5c34b0025 0xe44009435786ae))))))) (q (q (q (q (q (q (w 0xe6e1cd80128723 0x4a2fbc7090025 0x1ce400945fd8e9e 0x18163ad80128bff) (w 0x4a304c75d0025 0x1ca4009460f8e8e 0x18c63a980128c33 0x4a31ac6890025)) (q (w 0x1c6400946398e96 0x190633780128c7f 0xe7a009c6a90025 0x1b841cf40118022) (w 0x1e003839e8c87 0x190a006c00d073d 0x6742e9439f8dea 0xd2e36f834a8ba7))) (q (q (w 0x17f22fbc6cf0bed 0x1b6c2ff45fd8dda 0x181637e86048bff 0x183a304c7010c11) (w 0x1b5c30c460f8dca 0x18c637886308c33 0x18e231ac67d0c69 0x1b4c31f46398dd2)) (q (w 0x190633586408c7f 0x22a009c6a10025 0x6c442d408b8006 0x191e02f88808c87) (w 0x19261f183610715 0x9fc424801f0391 0x3400887588c9f 0x9fa32cc78f000e)))) (q (q (q (w 0x34c2fb466b8382 0xc3439b466f8186 0x6fc13f467d862a 0xb4c16c86a28d13) (w 0x1aa61ec846e8d47 0x2140a388690295 0x96431d40858296 0x18ee1a4834504a2)) (q (w 0x21f41288323068d 0x130429f463b8c76 0x1b5e012827a8d9f 0x86a179c27d05e6) (w 0x27a128c25904a2 0x6ac01181f7009e 0x38c423425983d2 0x147621f851c8db7))) (q (q (w 0x7d236ec1d30601 0x1712143c113050e 0x7cc14581b304ce 0x6840cf81f08dbf) (w 0x1ba608080ac8dc3 0x31606286f58256 0xa1e2d68591050d 0x9461a082f304a1)) (q (w 0xd0607182690519 0xfca37ec5090e65 0x1c6621c870981b2 0x44607180b10221) (w 0xa1e14385690b65 0xb5419a83050616 0x16b437085dd066e 0x124216ac5910222))))) (q (q (q (q (w 0xebc32c456983a6 0xa1e18b82868dc3 0x1962394c4350f99 0x182239cc45d08b6) (w 0x1d1e3c98007001a 0x18e03d8063013d 0x1b6a03dc05b0111 0x39c146408981d2)) (q (w 0x1b6e08187ce81d3 0xfcc1b180c90eb2 0x110c365474b87e2 0x129c29387908e9f) (w 0x129c29247538946 0x1d6e22e83fa894f 0x1d760818377001a 0xb3428dc51b0a51))) (q (q (w 0x18c03d8758859b 0x1ee3a7879680c7 0x1d3e08081030eb1 0x16e23c8c4c109cd) (w 0x17e2125c24b09a6 0x17921e9c3d30ada 0x17aa2f2c34d0ae2 0x8b414845f98ae2)) (q (w 0x128c25347cf845e 0x146e165851a894f 0x144a2fdc5fb0b6d 0xec248480b87fa) (w 0x8c411683008077 0xee01c803a845b 0x9ea180c47908f9 0x150214bc29705e2)))) (q (q (q (w 0xe1242dc3090a3e 0xc24199438587ce 0x217e02583fa8613 0x722434c02906a9) (w 0x640f948858976 0x6cc02981f6910f 0x21a60d3886883ef 0x14fa444c4410a81)) (q (w 0x39c147488b8a3e 0xfd41d7843a911b 0xf9c12c8280911f 0x1aec33382511123) (w 0x224235dc1e90d92 0x1902364c0d904c2 0x1b2433987b30eba 0x109c21b86bb018a))) (q (q (w 0x16c1c1467381b2 0x3241f7801306ee 0xf9c3d982590502 0x1acc350866504a2) (w 0xd5a128c1e90ce6 0x14143bd42598022 0x1996405849b0932 0x144a184c2cb0611)) (q (w 0xff433287610936 0x1c006860e8ccb 0xa02339c7670022 0x3640a180238046) (w 0x106438486b48287 0x1eec18446a18822 0x20840fa43098a36 0x73c185851b866a)))))) (q (q (q (q (q (w 0x13ac1f386748617 0x21ca359c23f048e 0x1aee3d980c91092 0xfec280810300f5) (w 0xb0435d875906ee 0x1ecc37c843d0a12 0x149425686b280f7 0x196c2ee87a1066a)) (q (w 0x145c18787d10cc2 0x1ccc28087970ac2 0x148c350807b0a12 0x1da40f484630212) (w 0xcca359c6650e82 0x1ce41fd46c98bb2 0x16c1c4475d8e9e 0x91c33a876787ce))) (q (q (w 0x212c14647bb8e82 0x1754410c79d0f4e 0x1b2c07387bb066a 0x1aec3ac83770eba) (w 0x1ca439982c1061e 0x1e5c03d85090f66 0x1d0435987950a02 0x1da437c81e90212)) (q (w 0x1e9c2a0407b8cca 0x1b7425687908583 0x1e4628087968d67 0xc5c2db47bb8ed2) (w 0xfd420686e09097 0xddc3ac80c9015a 0x1d2c3a783fb06de 0x110c36586e18f66)))) (q (q (q (w 0x19943b4843d0f76 0x1b741dd849090e7 0xeee0e98479092e 0x99c13483190b89) (w 0x9a6073888d0522 0x6bc0f8821f08fd 0x171c2d6861f04d2 0xfd2134c62f0c52)) (q (w 0x19943dd431986ba 0x94408882868c53 0xc6c0c1874b0496 0x150425886cb062e) (w 0x1e843d385250f3e 0x184c30885910b5a 0x1e8c23482c90c36 0x15543ca85170d42))) (q (q (w 0x1dfc3ab878d0dee 0x44633a86fd065a 0x1e8431386b30a49 0x1a8423486130c22) (w 0x221414042518a2e 0xdbc1c183ef0a66 0x1ca429a84250cb2 0x1e1c128879505e2)) (q (w 0x7a43d981110a0a 0x98402786fd0efe 0x44602a867507ce 0x1e9c27484c10a79) (w 0x145c35084690c22 0x1da4439811084a3 0x446332807b0c52 0x17ac0a5857f010d))))) (q (q (q (q (w 0x13142e7834f0b36 0xa4c2b283bb0922 0x1e1c23c81d304d2 0x1b843658505063a) (w 0x1e3437b8111021a 0x21cc37e877f0eae 0x14c31486650ed2 0x1e1a043c05500a2)) (q (w 0xa1e24b81118a0a 0x19943b4877f010e 0x11a43508794810f 0x1a8423445338aaa) (w 0x44c2c485648a7b 0x17e41a7457f81ce 0x51c0d98037014a 0x7cc248810f0296))) (q (q (w 0x16ac316858f0b36 0xa4c2e685cf0986 0x1e1c23c81d30aca 0x1b2c282831d01ce) (w 0x1da43ab86f70dc2 0x1dfc37e8087050e 0x18a443986650ed2 0xa1e1ba8388810f)) (q (w 0xd3c18b85e90b6d 0x12442a084b1098a 0x1e9c29286dd0776 0x145c35087a10c4e) (w 0x14cc3ca86130c22 0x11e43c686f70aaa 0x12ec03f453383a6 0xf2c1e684e70132)))) (q (q (q (w 0x14d439c842508be 0x1e5417887290e32 0xa1c3c3853304a2 0x14ec3b484630f66) (w 0x1bf43bf83e704c2 0x18a43b48873010e 0x19d403d8051009e 0x1e1a128c66500aa)) (q (w 0xf9c1288497050e 0x1dfc02780550cea 0x1962128c6650ed2 0x14f222fc3d707be) (w 0xfd43ca80af0b7a 0x1b2c39c835d0e52 0x14143c381d30afe 0x21cc04386fd04a2))) (q (q (w 0x94631486650ed2 0x1594273c5cb0f3d 0x27c1d983f08a67 0x27e39c818306ba) (w 0x179c35a8123098d 0x166c1a78719028e 0x173c1dd84910f2a 0xc742b282690a66)) (q (w 0x11e40e9809f0d96 0xf9c1438787092e 0x154086867504c2 0x1bdc027805300a2) (w 0x1463b487570f1a 0x6cc36f84bf1095 0x16b40fa81f30486 0xeec1a740538b8e)))))))) (q (q (q (q (q (q (q (w 0xb3426285b70bd2 0x18bc32a86dd0922 0x125c23c82df03a6 0x38c087409f8a2e) (w 0x19d404f859100a6 0xb41bb838300b6 0x32435a875905be 0xfc41fa8437015e)) (q (w 0x116c39c845f06ba 0x145c35085330d96 0x1ecc3ab878d0dee 0x74c23c84970ed2) (w 0x49401b85c4805b 0x52c0d981af0162 0x7cc248810f028e 0x16ac316858f0b36))) (q (q (w 0xa4c2e685cf098a 0x1b2c18e80e70aca 0x1ca438c87390d6a 0x11e40e9802d0f2a) (w 0x1442828787092e 0x18a404386fd04a2 0x1e3437b807b10e6 0x19943b4877f0eae)) (q (w 0x9841f38062805b 0x1d043658675018a 0x5cc0b081710d6a 0x1da4016815302d2) (w 0x5e404b402d8cca 0xe5c04683db0876 0x14640e8838806f 0x14e14585c70c5d)))) (q (q (q (w 0x16e20c82d91079 0xc2a031c8430665 0x10fc2f8407b8482 0x15ec2d240878882) (w 0x1e4c0088746812f 0x96c129821a813f 0xdbc1bb82588163 0x12c41dc85fa824b)) (q (w 0x14942358267095e 0x185c146814b094e 0x197c2e3859d0f42 0x6840e786610cb6) (w 0x110c28b85330f36 0xa320b0c31d01ce 0x20820c1c5d50f3a 0x11b20d7c30d0886))) (q (q (w 0xc3c41041b38c36 0xe2401083808487 0x9460e988588043 0xfd212cc79d0521) (w 0x1b5c13e425b8192 0x9a627d802c84c3 0x14c2149c4cf0445 0x1caa166c4b9086a)) (q (w 0x9a401682df89fa 0xd3e1b887628617 0x11ec2cb81cf03dd 0x4fc01141ef895e) (w 0xfcc2138673006e 0xf9c361838b06ba 0x13c02a867102c2 0x36442881e908c6))))) (q (q (q (q (w 0xc3c3b0805b0d56 0x1dac27b876d0a2e 0x9a439d81730616 0x8c04d4037805a) (w 0x10dc2138673011a 0xf9c36181790286 0x8fc123867102c2 0x16c35580d903d2)) (q (w 0xc3c02882c90a2e 0x5cc3b587610616 0x211a011c2690e76 0x16cc28d81d103ee) (w 0xcd42ec85a900f6 0x1474444852503de 0x1e9c3d085a90682 0x17542eb85d90f3a))) (q (q (w 0x14416b8023066a 0x3644288309006e 0x145c187805b0d56 0x1b8c01684f70eda) (w 0xc2c0b987650e8a 0x9a43b0876b0e76 0x14d413a83f28047 0xfbc14040378a2a)) (q (w 0x14bc1e381c90702 0xdc275864d0976 0x1ee1eb854f0f66 0x13c248836b0711) (w 0x8fc16a851b0c5e 0x125c23c81d300f6 0x1aac187876307ae 0x10e43b684f90ce6)))) (q (q (q (w 0xdc27b8435084a 0x1d843b2874503d2 0x1cec0b9802d0a9e 0x236011830b04d2) (w 0x146c2ea810d04b1 0x19cc03d823f066a 0x1d8c212849703a6 0x13e401b830f0e52)) (q (w 0x7a404684f70eda 0x9a439d81730ec2 0xb4011854f0616 0x8c15585148047) (w 0x39c3614037805a 0x8c2ad803680f7 0x75c1474023805a 0x16dc2d984bf0112))) (q (q (w 0xde073884e805b 0x1452046c2d30a4d 0x1164432409b8ab6 0x4fe2f6865a821b) (w 0x14c20a1c3c506f9 0x12bc2954161896a 0x746164881682f3 0x185428b88330cb5)) (q (w 0x14520f7c41905ba 0x3d408f41f78a92 0x9a642481c884b3 0x1f0423442d584fe) (w 0xc2e1b083f08613 0x18ea1d9c3e309d5 0xf8c23a43db832a 0x11061b183f0887f)))))) (q (q (q (q (q (w 0x19842ce831d028d 0x143a236c79f0886 0x12e63a684a7892a 0x35e06b836307ed) (w 0x1d42267c3fd0a21 0xd843a684a70a0a 0x1c415e451b87ea 0xd2a297c1190236)) (q (w 0xf64299c011000e 0x15260c0811a8a7b 0xfd22bdc0670241 0x8a40e3457f86c2) (w 0x16f6038811c8b13 0x1d221f0c3e10a79 0x126c287453d899e 0x17a628287448bcf))) (q (q (w 0x11021bac375070d 0x13ec3a245eb885a 0x18922fdc7570bf3 0x120c13886118af2) (w 0x186e0bf88148c27 0xfca074c26301d1 0x60c1994629911e 0x18be12383348307)) (q (w 0x1f421f0c75507c1 0xb6442b463b8a2e 0x197e18e80e88c9b 0x173a1bdc37b07f5) (w 0x12d424346658b36 0x1ace1b084848d43 0x1fda36bc26304dd 0x117436d46df819e)))) (q (q (q (w 0x1d1e1bc83868dc3 0xa323a4c0cf07e5 0x12e2332c1470cca 0x1d1428287510616) (w 0x115622a86da8973 0xd7e1ee835f0705 0xc343a5c15f0665 0xf8600683e08f27)) (q (w 0x1e6e07980c10159 0x1e8e3d788050019 0x14ca3e0c03d0711 0x1d541f04533801a) (w 0x14ca1f0c3ab07b2 0xab409045338eaa 0x1d423aac07101aa 0xdea2f4c4950bd2))) (q (q (w 0xd7c3d1437b81fa 0xd7e02f80fd06ee 0x1d123d1c45908e1 0x17a43a647d186de) (w 0x14cc3e8838106c2 0x14ce287842b083e 0x12e4299841f07c1 0x12e621587cc87c3)) (q (w 0x14ce131830f0519 0x9b21f0c3e10bf5 0x1c432745e985a6 0x1d5c1f0853c8bf7) (w 0x98c3da453d8bf2 0x1ed61b083808c9f 0xcca3e6c36f07ae 0xf041c147d182da))))) (q (q (q (q (w 0x1d5c28d8744900b 0xddc1c3451b8bf2 0xfbc1a5881580be 0x14f434380d30186) (w 0x129c3ab434b8e8a 0xd2c28d453d8bf2 0x146e02f81188697 0x1d441b0853d0e99)) (q (w 0x1d141a5850507e2 0x14f624c850e8697 0x12122fcc0d30239 0xe2a2c4c4890b12) (w 0x30c2bf468787c6 0x3ec02f811e8e9b 0x205e21587e08ea3 0xfc240ec0710715))) (q (q (w 0x30413f4821885a 0x1c408f48338382 0x17ee2fd811c907b 0xa4a421c2d30665) (w 0xa4e2a5838f07b2 0x203440c8465105d 0x9ea1ecc30f0a2e 0x9343ef44658382)) (q (w 0xf1c020837c8fbf 0x71a424c3810716 0x121c24282250052 0x213e15185149097) (w 0x1c00680110c69 0x32405646958d2a 0x67c0d185e8815b 0x216606485d28bd3)))) (q (q (q (w 0x174a344c0db0d11 0x1b8a432c0c101a2 0x143c37b48738a12 0x222628b86fe910b) (w 0xa22447c5110ded 0x9f435c869f0592 0x48406f80f90316 0x68c0d08071023a)) (q (w 0x62e43288730daa 0x206c144c5010dfd 0x1a82432c1a30342 0x442e948918382) (w 0x1b8a449c007001a 0x2bc43c486590ca 0x154c21687ee912b 0x226627d86e2912f))) (q (q (w 0x1bfc44dc5010dc5 0x227e28286e2913b 0x1bba2d7c5af0b69 0x224a2dac89f0932) (w 0x2286379845b08ba 0x2162451c2ab0135 0x1bac324857f00c2 0x1bbc24c84950d9a)) (q (w 0xff437387b30a0a 0x1bdc33d85110a1e 0x2212452c6e31132 0xd7c0c548859132) (w 0x229415686e30de6 0x126424a86cd0dd6 0x62e44c86f7110a 0xfec1d488a10335))))))) (q (q (q (q (q (q (w 0x3f41bb82f9023e 0x97c12781a908ca 0x7040388209041a 0x125436686eb055a) (w 0x21cc379819d0932 0x1b8c19688990dee 0x143c377818b114a 0x1b8c28288990dee)) (q (w 0xa9c17084648317 0x1b64153866a85f3 0x7442c435f8316 0x834102803f06be) (w 0xa9c0e082f90fbe 0x62c36c86f3033a 0xbe629e86cc8317 0x1bdc44f86ef0316))) (q (q (w 0x129c375418b9132 0x1bdc44f86ef0316 0x17a4368418b9132 0xa3c36a435f8316) (w 0x17a6164880288cb 0x1baa335c4390a69 0x1f7e1ac84ad0906 0xcca401c3c108ed)) (q (w 0x12543774859862a 0x142436a48738dd6 0x22861918294910b 0x1192449c6f31125) (w 0x68c0d080df01fe 0xf0c11344658dc6 0x86c25d84e309d6 0x1bcc0ce8323063e)))) (q (q (q (w 0xa540ed887c8787 0x97428183c30686 0xbe414e86f3033a 0x227c44c86f70dde) (w 0xacc05785bc833b 0x1ae418e82888787 0x1f1418183470302 0x684159825d0786)) (q (w 0x1b8c0c586d1033e 0x1bbc17c819d0daa 0x67644c86f7113e 0xb44144c6df0d3d) (w 0x1b440cf81a304da 0xb443e842f98316 0x62c36886df0d3e 0x1ae41f488668787))) (q (q (w 0x54c0b581590cd2 0x62c36882d10666 0xf0c37382890dc6 0x1b6417c87f90bae) (w 0xc3c44242f9833a 0x1b6417c85010dfe 0x1ec20cec6e3033a 0x68c3fc8271015e)) (q (w 0x17240cf818b0da2 0x3f407984650ba6 0x5820cec6e3033a 0x219444242f98872) (w 0x9b436c85bb0f3a 0x67c0d182c905ee 0xf0e0c586d10dc6 0x184a1f4c899111d))))) (q (q (q (q (w 0x21e41f880af06b2 0x12b41f483fd0dce 0xbe437583c30a72 0x6940cf81a30872) (w 0x226437b819d0cf6 0x1bda17cc18b0da2 0x14c21e1c899099e 0x10b41f8830b0fbe)) (q (w 0x9c42e08083034a 0xf0c373819f0346 0x1b4417c869f016e 0x6760ce867b0316) (w 0x67c0d1889504e1 0x1bea0d2c18b0da2 0x15fc439419d833a 0xff433d80cf0a0a))) (q (q (w 0x1bdc371850f0a22 0x104418542f99132 0x1bac44d86ff1072 0x1b44169850f092a) (w 0xd7c2bc86550316 0xf0e0ce88990dee 0xf0e1e1889f0ddd 0xfa60c7842f0fc5)) (q (w 0x68c41382f90d3d 0xbe60c586d1033e 0x67417c889b1111 0x10ac20f889289c7) (w 0x1b9c37186210fc6 0x223444245d389c6 0xb7413685bb0f3a 0x61433d869f0d72)))) (q (q (q (w 0x1b9c2e98193031e 0x67c0d181a109c6 0x6740c586d10dc6 0x15540cec3c30db2) (w 0x157c17c86e68787 0x6741e186fb0a2e 0xb4414486fa833b 0x1fe4144c26d06be)) (q (w 0x67c0d184650b92 0xa2217cc18b0da2 0x1b440cf81a30b76 0xa260ce86d90316) (w 0x206c36a82a10b79 0x68417c82890f3a 0xa260ce86d90346 0xbe63ce881b1109))) (q (q (w 0x1b8c36c81a30342 0xff40d286e68787 0x16ec1af85110df6 0x19ec1e188990dee) (w 0x67436c80af0512 0x9c417c85ba834b 0x6840ce86d9034a 0x1b44371819f0346)) (q (w 0x1bda0c5c89d0316 0x62c36688990b6a 0x62e44c86f70a1e 0x19120cec2ad1065) (w 0x3c35d419f8562 0x68e1cc82928343 0xf6a02dc16d00b5 0x125c36e41a58aae)))))) (q (q (q (q (q (w 0x126424d877a8513 0x1c4c03087588527 0xa5e0dd829685f3 0x171217ec47905f9) (w 0x8bc16180a30076 0xa3c0f8827104da 0x171c2d68579106e 0x8be0c581d304c6)) (q (w 0x8bc0f8821d04d9 0x74c13185ad0af2 0x8d404b81f0843b 0xa240e98497045a) (w 0xec05184be812f 0x9c4240828f0036 0x16943fc861f0f3a 0x11e41a582630b4e))) (q (q (w 0x62c0e984970362 0x87400a8270845b 0x8761a582630af2 0x11fc00b83a50699) (w 0x7cc10e86250902 0x125c2db85e3045a 0x98c04b847903a6 0x62c14484a50362)) (q (w 0x14841f584f4812f 0x17c42f0834c845b 0x8b42f2422f874a 0xe9410f8097045e) (w 0x874312848108fe 0xa2425283bb0696 0x12440f9803303e2 0x62c23c81d3092e)))) (q (q (q (w 0x8760db82708067 0x11da116c3b10a71 0x1844240422f87ca 0xb14145423584e2) (w 0x174424742898586 0xb0e2af83e8851f 0xb1602e81df0411 0xd3607e80f30c11)) (q (w 0x19121afc49b0e2d 0x482134c0d504d2 0x110c3b643a58326 0x7f409043b18d86) (w 0x1c410541fd867a 0x7f606a82a903fa 0xcf610d823d0759 0xcf21d6c2a90c89))) (q (q (w 0xb8419f8629073a 0x6ec0e081a705e2 0x7ec09080cd03f2 0x9f415480d5075a) (w 0x9f2066c2a901aa 0x3340fe82a901aa 0xb4c1ec40cd875a 0x200c23941f984c6)) (q (w 0xa2c01c80ec83f7 0x11c42f40ed851a 0xf402083fa83fb 0x2060c58080867b) (w 0x4e219fc18b10b9 0x62c25941398316 0xeee0c58562875b 0x131a000c18b0001))))) (q (q (q (q (w 0x62c2b843c38316 0xf6e0c5884687b3 0x2121f2c18b097d 0x62c2d940858316) (w 0xfae0c584d287d3 0x842232c18b0acd 0x62c2cb42118316 0x92e0c5824a8903)) (q (w 0xb2044c18b0111 0xc543a5402d8316 0x12ec01481ca8317 0x1394106838b096a) (w 0x1740ef820a8053 0x124636f86b083bf 0x1d62259c54f109d 0x47c0cd80bf0196))) (q (q (w 0x12ee3b480ff023a 0x110c42681631081 0x97c25d44bf862a 0x118c0a282c5041a) (w 0x12ee0d5832d0d2e 0x1ccc2b981cd0411 0x17543ce81ab0976 0x12ee0b183150666)) (q (w 0xfa40da86a10efd 0x28c075823307b6 0x12ec3fd82430ae6 0x129434b879500e2) (w 0x150428f86150a86 0x1e7400c81ab0886 0xc5425f83330baa 0x76225dc34b02c6)))) (q (q (q (w 0x8cc24683e50b46 0x90c2b980a301d6 0x1a52075c79d0886 0x1ca4212838906de) (w 0x125439843e58d16 0x15fc14384c78e5e 0xf441f282a10e56 0xa1e1f9841108d6)) (q (w 0xf9634c82a10e69 0xf44272852d09d1 0xa1c208820108d6 0xa1e26083e507e6) (w 0xf9634185090d15 0x1c4014825f0335 0x118c1e886df0f7e 0x214423540298982))) (q (q (w 0x472014c3e50052 0x1cd43b5807101fe 0x3ac14380290d32 0xcb41a584bb0a1e) (w 0x18542a1814504d6 0x640f480af0886 0xccc2ed86170baa 0xa60b18315097e)) (q (w 0x133c3ca87f70d69 0x110c30a8029016e 0xa625f80af062a 0x213401485bf04d9) (w 0x58c36483150886 0x14243824029862a 0x1c4c28780eb0e16 0x208c3b040eb8696))))))))) (q (q (q (q (q (q (q (q (w 0x15fc39742878a12 0x143c0f68837050e 0x1dfa0f6c1b10356 0x3ac0d881ed0afe) (w 0x2bc18a84430a86 0x9b400c85d50f3a 0xa419985d70ff2 0xc54221884d02c6)) (q (w 0xd843b04029897e 0x1fdc27e86a481d7 0xa1e27d876a83db 0xc5405b80e903da) (w 0x17d430341ed815e 0x17c21f2c4030942 0xae434144a18be6 0x134e27e87048977))) (q (q (w 0x153c42784bb0a29 0x2940a344bb89a6 0x164c2c040a58146 0x12ea0a3c0bd0252) (w 0x147c25283eb035a 0x58c0a582370a82 0x12ee22183150a86 0x134e300850b0805)) (q (w 0x7b414381af0976 0x110c30a85990f3a 0x12740fa41af862a 0x127c23e41b98372) (w 0x7b426941f58362 0x11f618a84430c2a 0x131411881f50371 0xf9401d41b9841e)))) (q (q (q (w 0xfa41ad81b5035a 0x17cc2cf85f50372 0xe8420186030c0e 0x11ac1db856d0746) (w 0xd40a48147026a 0x17bc1dd80390062 0x13b425281af08fa 0x29431380190a16)) (q (w 0x16643ce81ed02c6 0x150428f85430a3a 0xd2c18a84430c2a 0x176c30f85a90c2e) (w 0xccc2ea85d70bb2 0xa425f831502c6 0x110c0b1884d107e 0x21442344029862a))) (q (q (w 0xa419985db0c2e 0xc540b184bf015e 0x6c438540298886 0x177419940318ec2) (w 0xc5401480358cc2 0xeec2be402982c6 0x3431c403b80ae 0x15e3b98011000e)) (q (w 0x8b2052c2e30ca1 0x6c41384135875e 0x82c00f8204828f 0x15b4305841c803f) (w 0x84c10b82fe8293 0x6be3ed8798835b 0xfda0dcc30d051a 0xe0a0f6c36301a6))))) (q (q (q (q (w 0x7d61b183f7003a 0x46a116c4a90d65 0x2a409042718186 0x34c2bd42ff823e) (w 0xe860e98836861b 0xeb21d1c1d30ad5 0xeb629f8615088a 0x25a1d7c4970a1d)) (q (w 0xe8413683170442 0x189c3ce87f904c6 0x169c30f847f0b4a 0x88624b84790362) (w 0xe641ce84fb0ce5 0x9a21dbc78f0726 0x8840f843e58f66 0xe4c282867283e3))) (q (q (w 0x121a1c9c39d0732 0x30c08e43998356 0x2ac1ab439d81e6 0x21341454027804e) (w 0x3dc14a43f78f4e 0x10bc38440f78542 0x8b4253877c852b 0xcc2116c3930f0a)) (q (w 0x8b41db43938f96 0x74c0d881f0845b 0xddc3b341f1892e 0x10761e18584876f) (w 0xfc41fa80cf0875 0x11ae067811a88d3 0x210a23ec1b104d9 0x11942d0448782e6)))) (q (q (q (w 0x13b424741d983b2 0x20dc0f5826c891f 0x17742e385790662 0x3b4000858683d7) (w 0x3b60c4846a8003 0x532235c1750c5d 0x155c29a414d808a 0x127e1f18380893b)) (q (w 0x13aa252c05f0c09 0x5444344a9896a 0xc1c18883e88977 0x996132863c860f) (w 0x86a188c4bd038d 0x8b4045421b845a 0xdb6116836c8117 0xbaa190c22d0641))) (q (q (w 0x8b441842eb845a 0xb8e11682e2897b 0x1f22111c22d0445 0x8b443a44bf845a) (w 0x134e116887c898b 0x1a17dc22d05f5 0x8b40064007845a 0x461168010801b)) (q (w 0x492058c22d0161 0x8b40d24125845a 0x29611680a4834b 0x27a116c0070c7d) (w 0x18c21eec3dd07aa 0x138e0038011001a 0x8b6008800d0459 0x13ae00380110bed)))))) (q (q (q (q (q (w 0x82a276c47908fd 0x3ec3f844f584be 0x93c12b821a8a3b 0x86a103c207049f) (w 0x1022193c329064e 0x6d413643298a32 0x3427541b5859e 0x86e18f821a859f)) (q (w 0x21ba18fc0a90c7d 0x86a204c25d1092 0x174101421b8646 0xc9c07b420383ba) (w 0x7c0e5820481ef 0xc9e26f820a8647 0xa3226fc55302c1 0x153c28a44eb8b92))) (q (q (w 0x99c09f888a8a33 0x1240a6413f8a3e 0xe2c1df837c829b 0x70c42a43bf870e) (w 0x82411c81a88387 0xf6c18341a9841a 0x147e15c8622860f 0xca175c2eb0a69)) (q (w 0x189430e85ad0c4e 0x98c23c81b108fe 0x9cc2f4864288ff 0x158e26584e88a43) (w 0xc4624283110911 0x7161b281c50911 0x1f121afc35f0f05 0x4e21b2c1cd0356)))) (q (q (q (w 0x86a03cc13b00f2 0xf8c2544139852e 0xa6c0ed83228437 0xa5e1eb856283b7) (w 0x2132191c49709d9 0x203419984a98faa 0x212c43544ed861e 0x14da2b1c54f096a)) (q (w 0x116423744298852 0x12a4420456787aa 0x1476150851c8953 0xbf2162c2a10589) (w 0xa840ef42fd892e 0x15ae2ac843e83bf 0x11fa10dc5530435 0xc5c09f447f892e))) (q (q (w 0xce0d88032827f 0x21ea042c1570109 0x1344274431782a6 0xa8c34144d187ae) (w 0x16ac01942a38572 0x17c1c4456d8c4e 0x4841f783828ae3 0x12a625483328af7)) (q (w 0xa421fbc79d07ed 0x125438842918b96 0x1dc2149c2930e1e 0x1a422bec70d0932) (w 0x1e2a2c2c67f0932 0x1e8a2c3c7170932 0xde41ab459387aa 0x1e0c24a878a8b2f))))) (q (q (q (q (w 0x1c7c24a87208b33 0x16863eb87708b3f 0x168e34784950d21 0x1bc217dc2fb0a69) (w 0x14822d2c6ed092a 0x14860d887f90c3e 0x72a2d4c0c70fed 0x7e102801f0452)) (q (w 0x16ce21284350cb1 0x1f8a254c3150951 0xc2a2dac553085a 0x31c0a045b7885a) (w 0xb9617280b08283 0xd522dfc42d0f79 0xd9c1cf800d0022 0xbdc335436786d2))) (q (q (w 0x127617b849c86d3 0xd2c1dd85810179 0xc6c0e788368777 0xc6e1c9847c839f) (w 0x1d0a1c9c26308f9 0x87223ec69b056e 0x10941f8421d8176 0x51c05d80328b03)) (q (w 0x17343fc85ab0c5a 0x1eb22e2c2630b92 0xd0a2e8c2b300e2 0xcaa2e9c25d054e) (w 0xe822ecc213042a 0x12ec0a345db8b8a 0xc8c31285ad0af2 0x98c24b81b108fe)))) (q (q (q (w 0xae428c432383a6 0x14d419d87e288ff 0x64c2da44bb885a 0x16d630882728b5b) (w 0x1c00883551041 0x178e26985348bc3 0x21ba2f2c3d70711 0x9740ed45ef84ba)) (q (w 0x2a406e41db8426 0x17de1b388208beb 0xa5a300c2410669 0xc4c3004607847e) (w 0x1806036838a8627 0x174a305c3611039 0x4e617881390aaa 0x1d341b08597070d))) (q (q (w 0x1cf22cbc1c300e2 0xfca2e9c73f092a 0x3dc0cd46118192 0x184e0d3882281ef) (w 0xe0230bc2930a1d 0x143a020c38b0082 0x36c31a461d8b42 0xf5c1ef80068c43)) (q (w 0x86410b82fa8c4b 0x28e05183ba8c5f 0x18f62a785550e81 0x18fe168816d107d) (w 0x57c18a82d300c5 0x9425b81c68c87 0x10541dd44b7890a 0xeee1a583db0be2))))))) (q (q (q (q (q (q (w 0xf6e227841f08e1 0x12fc26282e10161 0x86409844c585da 0x86621087bc8263) (w 0x5be0b7815f0ccd 0x5bc35f815d0cd9 0x4c6007813082bb 0x5be2ab844b0431)) (q (w 0x14d426984df03b5 0x8662ab84210fde 0x1d8401885b50601 0x1264410830b06b2) (w 0x1da43858763016e 0x12b438d86ab0d16 0x86429a85310592 0x10843f784fd0a0e))) (q (q (w 0x1b940c9816f0aae 0x10843f1416f82de 0x155c1b4816f0aae 0x4e40ed85e282df) (w 0x178a09cc42d0aae 0x7cc06f81cd1142 0x14842c585a7021e 0x1aac24d80b702ca)) (q (w 0x13f402a849d0ed2 0x19c43b08031085a 0x142438d868b0e16 0x6960d288970aae) (w 0x76e2f580dd10f1 0x63c09a81fb073d 0x20840ed842d05ee 0x12ea09ac557001e)))) (q (q (q (w 0x225c09a81a50aae 0x4e209ac5b702de 0x14242db81350dca 0xd54092849e826b) (w 0x4e60068011000e 0x1c2c3b4849b0ec1 0x7ec1cf85e0834b 0x155c3a88431085a)) (q (w 0x4d414e819302de 0x5be16e864e826b 0x9f20edc2f50641 0x9ac16482d90fba) (w 0x86616085d483f7 0xa214ec2d10051 0x33c07b42c185a6 0x4740de8339012a))) (q (q (w 0x147416281df0ea2 0xe1c1df804b0092 0xa841b085970c16 0x1414372409580e2) (w 0x1be427d86e481ef 0x5261d38148837b 0x1bc20efc60d0891 0x169428742a181ee)) (q (w 0x122c0d38823058b 0x77a0d3c1bd0542 0x10ac43141bd8986 0x10ac2af87e283bf) (w 0x26e15b809a8543 0xade36982a910ed 0x98c2dd856d0b81 0xad615a85148603))))) (q (q (q (q (w 0x107c23943398aba 0x10ac20f839e8843 0x98c16981828863 0x11ce06983f48893) (w 0x30606080d10c1d 0x34607880fb0c1d 0x3c602e80650c1d 0xe2207dc7e90f2d)) (q (w 0xb4c41f449d809e 0x137e312838a8977 0x147608081030c11 0x1822290c45b013d) (w 0x14c61b0874d102a 0x2a4284803d0209 0xf743d783830a3a 0x12e420f8125013e))) (q (q (w 0x133c3bc409f8e02 0x94298869b013e 0x3ec2bf83610616 0x10dc2138006813f) (w 0xd7e1af850e87bb 0x141428ec5990a1d 0x27e3b680fb013e 0x3ee16c816b066d)) (q (w 0x11ca19bc5870a1d 0xf5c290447386c6 0x33c2b883a90336 0x20f42de837703fa) (w 0x1c41ce834d0c12 0xd8c1ba81a883fb 0x97412f81fd0006 0x14240388209041a)))) (q (q (q (w 0x6a428283368353 0x1e5c1fe869b0eda 0x6a6231809f0fd2 0xaf20fec09f1045) (w 0x9ac0d4832d0fd2 0xd7c3cb4337850a 0x7a419b847d069b 0xcde0fe81a90212)) (q (w 0xa1419b84fb057d 0x7a4135876d0352 0xff427d8796857f 0xa941a643378eda) (w 0xafc39b83370d36 0xafe0fe81a903d2 0xae43c584a70f2d 0x1e0c3b681a90a0a))) (q (q (w 0xafe15f871703fa 0xafe15f83370d35 0xab43cb83fd0d35 0xebc3cb4337855e) (w 0x1a6c28282b10f16 0x1c9419b87170046 0x7f43c1876d057e 0x2dc42041a98352)) (q (w 0x14fa0fec26302ce 0x1e9c1dd863b077a 0x175400c80b30072 0x12ec42081830836) (w 0x98c40688570666 0xb6418781fd0a2e 0xe3c1cb843a857f 0x4941b78006866f)))))) (q (q (q (q (q (w 0xf041d5822c824b 0x1f741f9434d8816 0x8b21afc4110832 0x32c08c4375883e) (w 0xb6418a80508197 0xe3e27d871a80a3 0x3721d7c2430ba9 0x18ac14743bb8006)) (q (w 0x9540e5428f8b8e 0xe3e1c7872284ab 0x14fc330828f0cb9 0x94c269886a851f) (w 0x1f3425c83748783 0xdd6282859f0616 0x1a4030831f07f5 0xc7e1c08387069a))) (q (q (w 0x1d341a6c4cf0d01 0x11f40e1839a88fb 0x1f3436983df045a 0x15fc185831f06ee) (w 0x182c1a641c386c2 0x1c8424c87030386 0x14142cf41c38a0a 0xdd438e41c38386)) (q (w 0xe1a0e1c71b0386 0x110c3f9422d8096 0x70e0e1850e863f 0xe3a1a6c30f0a7d) (w 0x136429b41c38386 0xe3e2aa83c086eb 0x8221e0c0f90c35 0x16ba12ac20b04aa)))) (q (q (q (w 0x178a053c407014e 0x34c43f44078aaa 0xeee00483ba88fb 0x9e1f88027081d) (w 0xb32290c12f0dd1 0xc3c23542cd8a8e 0xcd6187833488d7 0x1eda28dc0fd0a35)) (q (w 0x2dc355453181f2 0xae427a45378d16 0x394183406b80d6 0xd9c24240e181c2) (w 0xd441a9826481cb 0xd6c31b856f08ca 0x101411883a7043e 0x20e40468753077a))) (q (q (w 0x19542a0853f0662 0x1fe42bc87a70bae 0xb4c28b85230b76 0x107c21582ce811b) (w 0x99606486208463 0xb3e1ab8355070d 0x342183c1a50a1d 0x35413240d181fe)) (q (w 0xce131803281ff 0x4e2132c55f0989 0x55c03c4139873e 0x1b1c24a86c480f3) (w 0x1e2424a878082af 0x97414d82048663 0xd4640482228537 0x186204ec2130139))))) (q (q (q (q (w 0xebc42c43538a12 0x8be2ac822e86b7 0xc0400b80150469 0x74c110883503e6) (w 0x560d8847904c6 0x12b43d386cf09c9 0x145c19980630baa 0xc3c01a834c86cf)) (q (w 0x31c1f9403582ce 0xbbc2ae8344875f 0x86442c44658556 0x113c21044c5862a) (w 0x79c10982268843 0x80411183b30796 0xf8c27c87d90f6a 0x19c06544e58972))) (q (q (w 0x51c05c80328197 0x18b42d585c90ff2 0xdb434344f58b9a 0x4b4211840e86db) (w 0x108e20f830a825b 0x12922a0c4cf0d31 0x14143b5406780ce 0x129638a84990f12)) (q (w 0x151e07e80f30c09 0x1e5415684a50a1d 0x107c3dc44a58562 0x10ac06a87e08abb) (w 0x15be198850e8adb 0x19a2b8c6250705 0x35408e85bd0342 0xd8c2a34067894a)))) (q (q (q (w 0x19e3b5806710da 0x1ef20d0c0cf0241 0x99c0c144a58a96 0x1a41c545478596) (w 0x58c22183088a97 0xc3c3e84309862a 0xe3c17980b08af3 0x209a058c25d05e2)) (q (w 0xe3c10d42f38a2e 0xe3e25e81c28437 0x125427484cb0ec5 0x10261f18408897b) (w 0x19ca2c3c2f10385 0xb8a226c44d08ae 0x17c12c42e3864a 0xbc4058834884b3))) (q (q (w 0xbc645181c28163 0x177a125c0550495 0x12dc41143258a2e 0x92a22bc3610afe) (w 0x128c10f81cf0512 0x88427a801503e6 0x6c424b832303e2 0xe820e7c1d304c6)) (q (w 0x21a0f8c26309ea 0x13ec3b140878112 0x13ec3af408989f2 0x886273865e843f) (w 0x222125c26b08ad 0x1cac3858761039e 0x13ec27b876d065a 0x92c2ad8515053e)))))))) (q (q (q (q (q (q (q (w 0x1a2a044c55b056a 0xbc404d808909f6 0x4b6227812c8113 0xf3a125c3730701) (w 0x127a144c36f08a2 0x102c23b429f86e2 0xd5c1c042b588ea 0x132c14942f186aa)) (q (w 0xa6a1b8c7b50446 0x84c114822703c2 0x97443783b303ce 0x108c183855f026a) (w 0x21220f0c3970a06 0x21bc14b84bd01d6 0x3ae1f1855f04ba 0x1c2c1b88499069d))) (q (q (w 0x143c1f1855f01d6 0x2240f08673026a 0x1fba075c4b90a12 0x19c34c41e18aaa) (w 0xa5e2be850c80cf 0xe5214dc4cf0d15 0x116c34a434f803a 0xdce219853886e3)) (q (w 0xdb2011c0230385 0x57c254436d87c6 0xf761ee8440879f 0x10ce24387d50c29) (w 0xa02115c22b03cd 0x6c411a444f8192 0xc142a341b184c6 0x64059841c846b)))) (q (q (q (w 0x7aa20ec63f1082 0xc6c25541eb84c6 0x20ac319820f0482 0x10141d383bd0b62) (w 0x1d4c293863b0a7e 0x7ac32a86611072 0xb4c131834b0a2e 0x83e13e81c283d7)) (q (w 0x7aa120c0f90eb5 0x145c18441eb861e 0x7ae29181ea84fb 0x124a184c4390d55) (w 0x59c42b403f807e 0x1cec16c86aa8637 0xd362e5834c874f 0xef632f87c3028d))) (q (q (w 0x110420780ab06a9 0xd34299440587e2 0x105c0bc434d8a2e 0x12ec256839882f3) (w 0x1b5a1ccc2d300c6 0x2dc16e8527101e 0x11de15781c288af 0x65c4378459044d)) (q (w 0x50c3ec806f0402 0x1f8c09e83bb035a 0x13ec21683f30a6a 0x1f4c311851f09f2) (w 0x79c1d9413d8ab2 0x1a1a0d6c23b0426 0xf8c27483510402 0x79c0d6822683cf))))) (q (q (q (q (w 0xf1425c80610c92 0x4f427d84e50286 0x156427b84f90c46 0x147c342413d8112) (w 0xa1c15f8676835b 0x11bc0e1842d085e 0xf8c3e981530546 0x1a4c2ac856b0c46)) (q (w 0xce409e81ad0a3e 0x6b428f869a835b 0x32413f41ad89ee 0x10bc1d741e7855e) (w 0x89e18784488403 0x8ee131830f1081 0x54c35188570e55 0x1f4c208842f0e76))) (q (q (w 0xce42ac856b0f7a 0x4f427d84fd0fd2 0xa1c2a885be8547 0x19ba09ec13d0546) (w 0x1c2c1b0857f102a 0x63411742a38526 0x8be21c80d6831b 0xabe212802707e5)) (q (w 0x70a15fc2ef0385 0x5341be42ab8556 0xbbe07c8548829b 0xa4a130c2610385) (w 0x90219cc7cd0a0a 0xb941a2424186de 0x1f0c0b742e5868e 0x4041fd40e981d2)))) (q (q (q (w 0xff4151867e82df 0x8c438685110a1e 0x1c2c30b830b0f9a 0x1c2c27d85050e26) (w 0xa5614a81c28463 0x70a06cc0d90385 0xaa40e142a38f72 0x6ee0dd81c28553)) (q (w 0x70a158c2b10385 0x9fc0e1427b84f6 0xb8617081c284ff 0x70a06ac0d50385) (w 0xa0c0e142818502 0x37613580dc8507 0x70a064c0c90385 0x36c0e1427584ea))) (q (q (w 0x9de13b81c281b7 0x70a153c2a70385 0x6fc0e142ad855a 0xd163d581c2837f) (w 0x70a14cc2990385 0xba40e142e785ce 0x7060e081c285d3 0xaf215dc26b0575)) (q (w 0x9ac0e342bd84d6 0x72e13581ca838f 0x70a13cc2790385 0xbb40e1434789b6) (w 0xd4643681c285db 0x70a224c8610385 0x3140e1446f8e32 0x121e3d981c2818b)))))) (q (q (q (q (q (w 0x70a249c7090385 0x1e6c0e144a98fde 0x12de34481c28957 0x70a25ec5fb0385) (w 0x6740e140ad815a 0x67e0cf81c2833b 0x70a066c0cd0385 0x1d540e1426984d2)) (q (w 0xc4613583108997 0x70a26dc26b0ac5 0x22440e141c5838a 0xbee17d81c289cb) (w 0x70a00fc26b003d 0x18bc0e143e587ca 0x7ee0fd81c289cf 0x1622132c2650385))) (q (q (w 0x9ac2fa44e984d6 0x140e135852e89eb 0x70a297c6110385 0x96c0e142d585aa) (w 0x14ce3f581c284b7 0x70a12ac26b04a9 0x9ac1dd40ff81fe 0xeee2ae81c284d7)) (q (w 0x70a232c4650385 0x2c40e1406780ce 0x30606081c28163 0x70a227c44f0385) (w 0x15b40e141e183c2 0x70e0f381c28a73 0x3020f3c5110ed1 0x30608d811f00be)))) (q (q (q (w 0xf8c2af857b0fc5 0x13fc3b1411b8326 0x151e28b88108a7f 0x14ac0d582c90501) (w 0x4ce20681328503 0xb41f684c3027d 0x5e42588413071a 0x11e428b85270a52)) (q (w 0xbc040803a805b 0x9bc087814b05b6 0x98c2a3402f843a 0x18c23d84ba8077) (w 0xb4c28b830f04c6 0x4fe1b1854a8103 0x1f620bcc5a30a1d 0xfcc202833d06ee))) (q (q (w 0x876282844b0de2 0x2a4318833d0711 0x14141b781f507e6 0x7d63d783d508a2) (w 0x12e40fa821d0271 0x3c01380108273 0x13d406e87af07f6 0x103a013c4b90882)) (q (w 0x1ebc098839f0896 0x32098c10506aa 0x7d61bb87af10e2 0x11c42af83b7032d) (w 0x7d41fc83e30f7a 0x142422083f10262 0x112c01341318972 0x14bc05487af0022))))) (q (q (q (q (w 0x17f2013c4b90012 0x110410ec759094e 0x115409c830b09f6 0x7d2013c0270262) (w 0x69c1f8835501fa 0x4c625c81ed0186 0xddc0fa803d0fb1 0xc2c27d821d0972)) (q (w 0x9c06380d70272 0x3a2013c3f30262 0x1a3c3c0803d863a 0x129c3c186c50d5e) (w 0x4e6263850e8263 0xf43ca41318262 0x1ccc35a87970d96 0x43a01ec1310d2e))) (q (q (w 0x4c62e7858f093a 0x52c2a28237067d 0x12c425780a70cca 0x120a053c31d0a2e) (w 0x7b63d0861f0502 0x29e28b80a70bd9 0x29c13385170759 0x171c2cd86610262)) (q (w 0x37c1ea83b50b9e 0x55423c878d0f5e 0x29e25784b1063a 0xcfc24084450651) (w 0x1594279826703aa 0x12c425780a7051a 0xf41da834b03da 0x141406f83f506b2)))) (q (q (q (w 0x1a5c3c68411024a 0x11e421786b501e6 0x145c054857f0efe 0x1b2c18e842d0f2a) (w 0x14043cb87af0202 0x107c00884fb0e66 0x3c013842b0a12 0x2d41e18602814f)) (q (w 0x13c089810f07fe 0x162c2b281d70fb2 0x28423180a70b92 0x55406f834b024a) (w 0x3cc34b842f0d6a 0x1e5c3d781010d96 0x4427d87330a02 0x9c2158509083e))) (q (q (w 0x9741d940a7801e 0xd9c2b740b58abe 0x129c39e4113861e 0x14740bc815d0226) (w 0x11d4048828909ae 0x8ac05a8197013a 0x1f6403783450592 0x40401e80a70012)) (q (w 0x14041ea84510a0a 0x15fc217812509f6 0x443d780f30152 0x10ac0078509083e) (w 0x143a004c027085a 0x29c004803d8672 0x9c215841f0022 0xcec05a82d48013))))))) (q (q (q (q (q (q (w 0x4e2048c55f08ea 0x141428480a70012 0x443d780a90afe 0x26013842b083e) (w 0x8ac42b80910e7d 0x215a048c7890592 0xf204ec7891106 0x83c04e873f054e)) (q (w 0x55418e80e90122 0x1e2c39886c70d22 0x243c486b10f0e 0x14217842d0822) (w 0xf5428084fb0a12 0x15fc07981010a0a 0x443d780a908a2 0x16013842b083e))) (q (q (w 0xfbc1c1833d069d 0x143e081048013 0x14241b787af07c6 0x243d88394807b) (w 0x1154162800986de 0x141f18451007a 0x1be43e68505004e 0x9c01e84550012)) (q (w 0x114427d83e3000a 0xdec0d38008807b 0x140138451007a 0x1c178400987c6) (w 0xf8c004800d0862 0x9c20f842b000a 0x2620a81bc800b 0x189c14584f10ad1)))) (q (q (q (w 0xb242088856804f 0x246002872a807b 0x27613182d10305 0x85c0b081cb040d) (w 0x7342a782eb0426 0x1b7c3458173101a 0x8bc307876d00c2 0x1b942d484f70872)) (q (w 0x1cec131813d0ebe 0x29e27e872b0112 0x1e841ec802d0ed5 0x38c05c80a70f3a) (w 0x17542eb81d703aa 0x60c42086ab0e16 0x7f40f88333101a 0x1d8c3a2876502e6))) (q (q (w 0xb6187826309f2 0x2bc01888450d55 0x210441f81d7083a 0x1d8c3a2880d0306) (w 0x1b0c187826309f2 0x1b02053c68b0052 0xf9c30d860106c6 0x5d43558671019e)) (q (w 0xb434580a702da 0x1db401486c30ec2 0x33c2bf402989ee 0x29e0b686ab005b) (w 0x182c15c8071064d 0x7340e9870b0ca6 0x29c27c8763101a 0x38e27b876c814f))))) (q (q (q (q (w 0x71a053c263014e 0x12141fa80250452 0xc243b540258912 0x215a079c2d305a2) (w 0x14b4208876b074e 0x1fa424283f10e56 0xd84196851509fa 0x1a2c06c86ab02ce)) (q (w 0x208a082c57f01aa 0x4162bf810504ee 0x1c2c16f81d303f1 0x44c29e87688227) (w 0x141c39541138e16 0x1d8c38581eb0263 0x56c18f41138226 0xb940ed84be82bb))) (q (q (w 0x22439d41838aaa 0x1aac1b9876a832f 0x6f616482d105a6 0x20c0f9801705f9) (w 0xe4c2e083010b56 0x74c19184ad037a 0xc42ac82df092e 0x1d8427c87630e16)) (q (w 0x5e3b48109035a 0x5c28f82b107c9 0x5e3b481970ed2 0xc5a041c0890ed1) (w 0x2064406882f0822 0xb4c071830f0a2e 0xac413184db0ed6 0x13f439581d30c46)))) (q (q (q (w 0x1cec38584f90ec6 0x1da400b80830ab2 0x6740788346802f 0x1da428f801681e3) (w 0x5d40358670802f 0x98c0fc8399039a 0x145c18780170ebe 0x1ae3b480f10ed2)) (q (w 0x192c36087a70f3d 0x35425b8839097a 0x1ac15c875f03f6 0xd7c3b4873b002e) (w 0xa2078c0170ebe 0x1d7c03580f105a6 0x194c39d8769002e 0xae40fb406b8ed2))) (q (q (w 0x1ae035876d0ed2 0x1da4035847f0ed5 0x1da42ad876905be 0x1752035c7690ca6) (w 0x20c39d846b07ee 0x1c2c0e980170ebe 0x1da427c876300d6 0x5d6158851881e3)) (q (w 0x61c39d86ab053a 0xc7407886710322 0x5c3af84430ed2 0x1dac3f4876905be) (w 0x13dc3b440f18ed2 0x67627e87688323 0x13b43388187074d 0x1774041873b08d6)))))) (q (q (q (q (q (w 0x1cac0e9879f0cc2 0x6443b683b1033a 0x13e43b1814501e2 0x1c2c00b875f0ed2) (w 0x1db2078c15300d6 0xe9c0a9885703ee 0x67439587690832 0x60439d81770d56)) (q (w 0x5c3af80f10d86 0xe4c0538760828b 0x175c3fc81450562 0xe9c0ce872b01f6) (w 0x1aac00b875f0ed2 0x5fc338824702ee 0x60439d806b0e16 0x1fa2053c0f10d86))) (q (q (w 0x74c1688263101a 0x1db20a2c4f90ec6 0x5d43b441ad8322 0xb7a053c0a70ed6) (w 0x1cec35580a7028a 0x3c4361818102ee 0x1ac385876902a6 0xbf400d8032814f)) (q (w 0x1d8200dc263028e 0x16ac316801b09b6 0x17242e687f90c3e 0x1cac0e981ad0ae6) (w 0x1da427c8763033a 0x25a00dc06b0e16 0x1e743138837060a 0xc8c1c984b10b76)))) (q (q (q (w 0x44c0d6403383a6 0x5c3af801b0ed6 0x5d43b5401b80d6 0xa4204bc7690036) (w 0x1cac18a879f03a6 0x1db406f80d10d82 0x25c0c880c10892 0x5c3af84f90ec6)) (q (w 0xac4053806b0e16 0x1da40cb87690036 0x1c2c24c853e802f 0x15fa035c50f0037) (w 0x14f43b1409781aa 0x6c2878016814f 0x129c3b0401b802e 0x1c411683be8183))) (q (q (w 0x30427f83610ba2 0x5c00d84ff0ec6 0x129c3b1401b8e76 0x1d7a078c4c90183) (w 0x1a2c1fe83610812 0x132407887610a22 0x3c639d801b0a9a 0x1d7a089c50b03cd)) (q (w 0x44c34583fd10de 0x1cec078854d04ba 0xf8c3af401b8036 0x1aa078c68b07fa) (w 0x6e39d80830036 0x108408681df0ce5 0x86c3b5406b830a 0xc743f280e90062))))) (q (q (q (q (w 0x14dc03586c300f6 0xff43af82c30d56 0x1b9404487690a22 0x992018c1090e56) (w 0x3cc39d406b830a 0xb7420c85748107 0x3a63af86ab0ed6 0xe2c1c0805f06ad)) (q (w 0xe1c03884e8821b 0xd443a6861306ae 0x5a089c47306c2 0x44c02f838706ee) (w 0xcbc39d411386c2 0x82411f81ab0d56 0xc0c0a981170416 0x45e0578151029a))) (q (q (w 0x20c36185d70f31 0x1cec39586ab01d2 0xd4404a85d1022e 0xf8c2bf80af005a) (w 0x34212840d0816 0x11cc08683d70756 0x12418586130e9a 0xe1c1bb80450096)) (q (w 0x1161b0805f0e8e 0xddc02280a70e15 0x44c02f8747070e 0x1c4188404586c2) (w 0xd5c1cd83870876 0x4341d583e3008a 0xd44016830b08e6 0xb61b086130e9a)))) (q (q (q (w 0x11621d84b501c9 0x14543b4829b0ebd 0x121441184d903fe 0xfec1b083e3005a) (w 0x15fc00e807309ea 0xf9c1eb80450816 0xe1c1c083ab07c6 0x1a0a024c02d06c2)) (q (w 0x12e26782f304c6 0x150402584cf0ced 0xa6c2808509013e 0x122424281ab096a) (w 0x112025c02d06c2 0x1f341b087290b02 0x27e216875e812b 0x1b0a053c04b0ebd))) (q (q (w 0xccc18180e102a2 0x1022070c7450eca 0x38439d80e58abe 0x43c09d807700ea) (w 0x15fc05580a902ca 0x4fc03783570ce2 0x175c28784990e16 0x15d43b1858f0aee)) (q (w 0xa7c1e283c90b86 0x1aac3b5867305ba 0xb41b086130a6e 0x1924027842307c6) (w 0xeb 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51508923629220520531486887898215661572),(2,1843415),(3,119860593524869),(4,1416267479735343670697610428981486495205670941),(6,119860593524871),(8,119860593524883),(9,702641815212294172),(10,314468205850280745918492221481),(11,14362550392),(13,17114513472),(15,71637267356223489959051317),(16,13960265861),(17,1026874044844417049),(18,125907236094005),(19,8377402720568368475406257415856166),(20,616563056231480759212420030517),(22,1876121),(23,1038075614322505839287945936798882025070865556605525682705898863230994),(24,633889984766727043360766730265),(25,309516143387735215280178503721),(26,314473646274561299195126587417),(27,11437274089914821238809),(29,38388006895662307666534425),(30,66800124974994000628342816),(31,1071983718195863687),(32,13960249479),(34,69219268309697920373457052),(36,8449604190138744750133),(37,1031410084695777333),(38,7932847631706153353351),(40,38388006873149805678551069),(41,1616826354777866278),(43,1008926177124515936),(45,4612235510912603635741),(49,37783433354935644885319712),(51,138546787024920),(53,8301904129063323426868),(58,2810205631051836417711659180333079165955121177),(60,386578382959305066761281567924922548912145),(61,963857185367072791),(64,314474552784620701765276704800),(65,995413178278453301),(66,389300641935232441916208542080267184160785),(67,21103644608692608973194863281422131204),(68,2040001),(69,4422080338314117699579800034803847),(70,93394205601230858849075253),(72,15100985398),(74,9335083948771836092572),(75,15369183284),(77,16711688345),(78,19647332212729982784610326),(79,139103053725792),(81,1033125767164584837124),(82,633893309312739995191453434013),(83,8449617709733719777333),(86,84672462872628),(88,77380587377133458239520820),(90,129757473153193),(96,126458199482469),(98,968361341596360756),(100,10000425012),(101,720662262310944901),(102,1008912430745722932),(104,100615582834820),(106,10268876852),(107,14765236357),(108,10537312308),(109,10000310324),(110,5756068780064155664437),(113,16711860350),(114,8486515701483451195561),(117,123708011634809),(118,869295893689606294),(120,963885229423927385),(121,995413169755627573),(123,1892515),(125,11806479192864883712017),(127,81922609283096),(130,1121522215658463284),(131,963870386419851397),(136,136353871233126),(141,8301926652010738950280),(146,981902929958592674),(150,123709756268701),(152,15503900726),(153,995397782834741403),(154,139103321989303),(156,1035953270835585078),(158,16711950505),(159,13960028293),(160,8117414157133750182035),(161,1035950524204638342),(164,269902968640626434001976442908),(171,8486529181490973843486),(174,314474552489432272435614572573),(176,140754468774108),(183,999917328065093779),(188,1035953268822319128),(193,9334921797191058325663),(197,11806488200064943775769),(198,1121520017038614673),(203,16711860288),(207,136900204765236),(208,828750302903738504),(209,1148556458747240655),(210,1117018066276122729),(211,163),(212,139646433239129),(215,11474167580812160262173),(216,257522057164172480027539349524),(217,15938423779432348647456),(218,11363649248705133297709),(220,19647258425752038611853334),(221,95119098552372),(223,92919806599220),(224,125905424130100),(225,1121489226954858548),(226,15369019444),(227,774711505958502453),(228,1026915284316102788),(229,1026915284114505781),(231,314467903544872230031234244633),(232,1711489367120257146),(236,262474118076930293647676858374),(239,140752589529248),(240,139102986444852),(242,1035927981531660455),(247,38388006895683748747452445),(248,31133566376633007601950745),(251,17114800312),(252,38388006895667805359087654),(253,6789090938591941992500),(256,15100780691),(257,55617081744409742328144007),(263,103366442254388),(264,1806001728584532012),(268,1445725307562344510),(271,16711942240),(272,38388006895662307666550809),(273,9445868003702574022860),(275,38388006751547119590703126),(279,16979828869),(280,1376296),(282,4611978784842451255318),(285,38385793119740276307656724),(288,118211392823449),(289,15237582613718174720022),(293,114363102429319),(295,102266461036706),(296,255035295425001063863829135382),(298,564558995374092829942413819957),(300,828750303037956231),(301,13154541620),(304,103366442131508),(308,8412544052312237178932),(309,702645114753835061),(312,828750302635278483),(314,103916265185332),(315,101715899752500),(316,103914923008052),(317,103366442385460),(318,38388006895682650980753439),(319,101166076821556),(321,846777896022474804),(323,16913473660),(327,314473646274736963220564008998),(329,1035953269896061033),(330,15100780596),(331,8486511172590022426712),(332,101717107875892),(334,4685909879623765975069),(335,127008694198468),(336,123708817023136),(337,14765203508),(339,106115288604724),(340,106115288473652),(341,136902151184436),(342,101716168220724),(343,9335052420824188600454),(344,136901614051380),(346,1153045214363517088),(347,106113812078644),(349,7084382990302365024309),(350,9150449853405433495605),(351,106115556941876),(352,4686035998006323879967),(353,15101075613),(358,17114833101),(359,729663413110751364),(367,16711860278),(368,106115557187636),(369,7121303503895436451997),(371,103916399468596),(372,139100906020916),(373,9445872497402972487837),(374,9445602261634053832756),(375,7932969247588931018900),(380,9150242661430939549736),(381,9445872497402972487732),(383,828750302635253896),(387,1117018066276122745),(389,1876188),(390,101165808427141),(393,11806488200064071442464),(395,1153045214429700129),(396,1679508),(397,314474552304843223513463758873),(399,314474552489432272435614580767),(400,869299742987010207),(401,3984960646211910934569),(402,4686036004055584063548),(408,9298194966416557285481),(410,11806488200064608370720),(411,1135030266232430748),(414,122060220211335),(416,1396149973036507155),(421,67),(422,38388006954214600514904086),(424,13154590772),(425,968354193227153462),(426,887298196832829572),(427,896305396087570564),(429,314465182133594509408584589334),(434,6161955648646058254356),(436,140754468479133),(438,1153045213020946568),(440,67405547471320955692974104),(442,1157564207220793532),(445,999917328669024391),(446,1035945575865442438),(450,108864805675144),(455,869298643609600052),(456,923326993851793540),(458,932334193106534532),(461,986377388634980484),(462,968375085223272584),(464,11437445230550093045801),(465,93695551328666361425813529),(466,8301904129062719357064),(467,963875883843559485),(468,13758939272),(471,14765236371),(472,1144031963700273247),(477,123709756219444),(478,2576116100176383390432318338572308),(479,1035945575193837702),(480,968361341327933585),(487,314465182133594508309005803540),(489,32039854998555396720312336),(493,1013430326641557663),(494,13825712261),(496,1843267),(500,1783483730447679532),(501,1751958533056086060),(515,1139531664957227170),(528,1153045214363123871),(529,15369773275),(532,1139540462795194525),(537,314474552489441271389002047513),(543,140752589668512),(544,1802373),(550,1148541615004631244),(551,103365100068916),(555,37783433354930146722947097),(559,136354073288824),(562,75263934175143027849535540),(564,9298167939326604247193),(565,96718751479049957876768785),(566,314474552489265612859512143894),(567,16979828788),(569,1253509),(571,136901614182452),(574,10268778629),(576,262470492037476332793191841836),(579,1089588),(583,13208422760010325221414),(584,1139537159830421532),(585,14765236276),(591,15101116612),(592,12728730841903350251586),(594,140202833854684),(595,8121016421),(596,1153060607593291828),(597,968358592548855860),(601,139104932520105),(603,101166412242996),(606,8412544044065698775092),(610,38387896201692564555038751),(611,8486529194685113376822),(613,92919471218740),(615,8120967193),(616,140751381332143),(617,1139516821281816738),(623,119859921879173),(625,1035947774888738918),(626,139103590228020),(627,1153060607593242676),(629,1873531533537984534),(630,38386863053417298511839264),(641,614076294640225621443714646069),(652,16980582584),(653,968361891083747463),(656,986406526565646483),(663,14765154356),(664,7932969247588931018888),(665,103366442246196),(667,963856092365234197),(668,123708816695348),(670,8121016361),(675,38388006895661207953580057),(691,1153045214430617759),(696,981893583572369541),(698,15385147558008749203476),(699,3514653),(700,96718751479049958212427805),(702,8486511172590022500448),(703,1876116),(705,3219733),(706,8486258962214796730392),(707,139101174472756),(710,240188176162202172338382995464),(711,3514649),(712,3547417),(713,1013430876330262687),(716,9371981942711529709673),(717,3514655),(718,3547423),(720,8486529217774857560160),(721,8486529178192438960152),(722,1035953269560516713),(726,139103321989273),(729,1139547059999326328),(737,15790975927630359339028),(738,93997782959210404992327709),(739,3547447),(745,8486529200182671515712),(748,1144019320927789214),(749,31133566376633007601950749),(750,3547457),(754,13893157000),(755,8120999977),(756,1153060607592603709),(759,1153052361591627945),(761,3252569),(763,1139536614907396302),(764,828746454143139973),(766,1026900988382969956),(767,864771401797632064),(768,114362363879569),(770,1134987379439861884),(771,140752992198705),(775,117657543164036),(777,1876131),(778,1720444885033271358),(780,819735405523927094),(782,1035953273654157408),(785,16711950520),(788,1135030266030686356),(792,1035908187637710950),(794,684627416702812184),(796,1008886589873487968),(797,14093884498192558989367),(798,141304223694912),(800,657604719426961424),(801,314474553411841525468658655257),(803,127008693756039),(804,15369773192),(806,38388006873149807222063133),(811,3137845),(812,1117012568181407864),(815,11437553313092724842521),(818,232751467765222564116929134614),(830,1144014365272825887),(835,15101100168),(842,981897982155882520),(852,1153045214564942031),(864,84122774044702),(875,1387141674270367764),(877,122060220391559),(879,16979828889),(880,118211392823431),(890,968361341596369043),(894,136353871233078),(899,833231906056503320),(916,2072781),(924,9150589481488032718968),(931,127006747459719),(932,14765236377),(935,9150553421901131186296),(940,1116972980930379896),(942,74961333834901890245099640),(968,136353871282296),(969,11806208974138932191257),(974,3383607),(975,14093884498192760234015),(976,3416445),(978,864776896871931929),(979,3383679),(980,1720444885033402430),(982,869295894495019144),(989,16644030584),(990,140752589668572),(995,16980418756),(999,1396146124343336982),(1005,2629943),(1009,140752589652128),(1011,17047691390),(1012,2039934),(1014,968383332164452484),(1018,963872035350937640),(1019,16979828884),(1020,3416373),(1022,13758603411),(1023,963858841211764800),(1024,869295894495002760),(1026,1004416529646256264),(1027,1071980420332527792),(1029,66527433596953),(1030,38385793119740276106379296),(1033,1391681012522254396),(1035,15101173908),(1037,11437553318590417354790),(1039,828750302903738501),(1040,16980385988),(1041,1876132),(1042,1679496),(1043,37783433305389451108974621),(1044,549702807101422341259813699608),(1046,11806488217657465503775),(1052,1711437685778513980),(1053,38388006895662307465281567),(1056,19647332235247982129446932),(1062,1720444882952634419),(1065,761877),(1067,38388006873149807557795872),(1069,1720444882952659003),(1076,108312969494662),(1079,140753462108336),(1084,16980385940),(1088,127008693616775)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2727481,get4 s2727481 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2727481 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x6542bf801d00e5 0xd840a180e508ea 0x157c32483e3005a 0x27c208807480ef) (w 0x124053842b0096 0x7600e857e80eb 0xccc03c83031051 0x198c07d816b048a)) (q (w 0x15dc2eb858500de 0x1a142e185750a1e 0xf141e482dd00ee 0x19dc05783b5053e) (w 0x441a586990d26 0x1d42bf80ab0152 0x108c215801d06ae 0x184c04f80a70c92))) (q (q (w 0x124208802d06c2 0x12b422b40758096 0x1cb43bc84850a2e 0x1a341b085090a02) (w 0x2543bb802d000a 0x12c03a80050d5a 0x1ccc01d87968097 0x1a5c3ca87750d6a)) (q (w 0xb427d85090a02 0x12c0028095000a 0xec02587688077 0xd8409e80248097) (w 0x12d42a784e0804b 0xdfc1e38025066e 0x12c27c83bf06fa 0x961b080490076)))) (q (q (q (w 0xb4012826b0afd 0x92a012c36107e2 0x1d6201dc00d07ae 0x1cc0ff8515099e) (w 0x208c24283e709b2 0x18d431c83870702 0x184c2bf80c706ae 0x109c01d842f005a)) (q (w 0xd84012830b086e 0x12400e84de8093 0xd84012830b084e 0x7406c857e803b) (w 0xfc41f18044804b 0xd5c1c883950702 0xd8400e825b0c26 0xf7c0204045804a))) (q (q (w 0xd84022803b8076 0x1caa022c01d038a 0x6cc2be404980f6 0x12e08a85130b22) (w 0x1ce1bb833d070d 0xfe1bc803f0e8d 0x1d60a983490f49 0x1c2c33880550095)) (q (w 0x1a2c078829700ea 0x14540398769007e 0x9e426e84d509b2 0x208c24281c104ee) (w 0x102c02083d107ce 0x15fc1f880af0822 0x71402284230736 0x184c00e825b004a))))) (q (q (q (q (w 0xa4c012c02d06c2 0x1162848502807f 0x1db2025c54f02c1 0xcb400d4055800a) (w 0x1a2a02ac00500aa 0x12a2039c0050b5a 0x17ba03ac42d0aae 0x10b42ab86a90796)) (q (w 0x1e621185f680ef 0xcec269823d003d 0xfcc06e8535001e 0x2d412e85ef027e) (w 0x1e41f182c30fc6 0x1cc084855700ee 0xc2007c075085a 0x1cc02a8557050a))) (q (q (w 0x3e0078075000a 0x1a5a00fc2b30461 0x214c294403182f2 0x1ce159880080ab) (w 0x21e421682750a69 0x1d8c3b081f10c46 0x5c345854f09f2 0x10b402540758a16)) (q (w 0x3c39d830f00ea 0x4f4118404b8fd2 0x12e16f804b00eb 0x7a428a84fd0575) (w 0x142c00b854f065a 0x1a2c082802280ef 0x12c3af850b002e 0x11dc28a407780ee)))) (q (q (q (w 0x1e603b82310a9e 0x153c16480830a69 0x1d7a03dc079065a 0x12cc395804b0052) (w 0x1e403d80770462 0x1db2041c54f02c2 0x1fe42eb84f70af2 0x10e429b86ab04e6)) (q (w 0x6ac03c807b0106 0x12cc395804b0ebe 0x142c00b80770462 0x3cc29b884080f3) (w 0x1db423b830f04c6 0x1d7c0b984f70a32 0x1a2c259872b0096 0x8c421c850b002e))) (q (q (w 0x774307407b80ee 0xbec12784b7040a 0x1b9423b81c309ce 0xb2401440838a9e) (w 0x1d7c2a7853502c2 0x20c259872b0096 0x1dc118807900f6 0x4d43954029832e)) (q (w 0x1134252404b801e 0xba203bc42d059a 0x21bc0ec824f036a 0x150c01c84c10466) (w 0x90c3fc885b109a 0x126c24a81a50f4e 0x143c27685d50bae 0x1b943b282c90666)))))) (q (q (q (q (q (w 0x1cec18785530a16 0x10f429a87610096 0x10b43f187bd02a6 0x1cac03b876d0aa6) (w 0x6c3b6404b804a 0x142c06683068037 0x118c00b873b012e 0x132c1344077865a)) (q (w 0x1ffc06a83a508fa 0xcb404b80770ebe 0x4cc25540778552 0x83c1aa82bf05c2) (w 0xbbc1a882a3056e 0x8c203cc0d50552 0x94c1a4407b841a 0x11f403c40838abe))) (q (q (w 0x1e204ac07700be 0x1de03b80fd090e 0x1dc15480d50239 0x15540584077812a) (w 0x256012877e80f3 0x8c204bc24d0405 0x15436b405d80ba 0xea02ac7f90f42)) (q (w 0xee203842507de 0x1dc10981cb012d 0x1ccc0168138812f 0x27e282809b0a12) (w 0x8c201dc0970075 0xc741b240978f5a 0x55c2cc825500e6 0x14c403b850f007e)))) (q (q (q (w 0x1404016811d015e 0xec08e403f81fa 0xc740f78795005a 0x64c3ba85310d96) (w 0x1dc07686b5023e 0x14043cb83fb087a 0x3f4005839d0fda 0x176c118400b8136)) (q (w 0x1dfc3cb831d0016 0xfc35a87870d96 0x1414076802d0a02 0x14c404d807701fa) (w 0x69c167400b813e 0x168201dc39d0016 0xabc092403f804a 0x14d2039c3770e52))) (q (q (w 0x64051409f8b66 0x28e27c87628033 0x29e0b681630d39 0xb3a054c0050ef1) (w 0x179c2fe40ab80e2 0x3c30c40b18462 0x69c1aa400f826a 0x3362678638816b)) (q (w 0x38628680f70b49 0x332072c7c70045 0x1962007c605001e 0xe6c1ca800f0112) (w 0x2c2007c1a70722 0x26c3ac81a70156 0x2d400786950f8e 0x69c1c8839b072a))))) (q (q (q (q (w 0x14040d4400f8c0a 0x13ec3ac85110af2 0xb4413787f90bae 0xfd40098263015e) (w 0x208436f863906a6 0x3c2ff8605016a 0x3e05a83510c1e 0xfd41f8843901b9)) (q (w 0x125428284e28027 0x8c427285fd1016 0xe441cd839501ca 0x3c31a84fb0eb2) (w 0x2d44108639034e 0x3c009860f0c0a 0x1132007c605016a 0x63c232401388a6))) (q (q (w 0x2c616981fa8157 0x52066c5170c85 0x95c1184015892e 0x3960dd823081bb) (w 0x8c2074c25d0461 0x97c11840ed854e 0x1be037823081e3 0x8c2038c0710461)) (q (w 0x164118406580ca 0x186030823080b3 0x8c2079c1bf0461 0x77411840f78532) (w 0x4160f1823081f7 0x8c2034c0690461 0xab4118410d83fe 0x44e23b8230821f)))) (q (q (q (w 0x72208ac1e903c9 0x7a40e3411783d2 0x4d60f482bc823f 0x12142448229023d) (w 0x4e60388386823f 0xfd420880af0b19 0x4ee1fe80b507e2 0x4ea037c06f0709)) (q (w 0xe1c1c0804f07a2 0x18d4037864102e2 0x2d424f80570272 0xe541cd839106ae) (w 0x15e016873c809f 0x4e2037c0250bf9 0x4e605a81a706ae 0x143c037c49b00dd))) (q (q (w 0xcc2fe413b8272 0xac430c811f05a6 0x18c405a800f054a 0x1d6404d85ff09f2) (w 0x11a2019c1390276 0x2d401985150ab2 0xe6c1c8800f0a46 0x3e09d8759034e)) (q (w 0x18e41fe84fb0eb1 0xce0078635000a 0x1d64019806f0a25 0x94070406f89f6) (w 0x13ec3ac8033009e 0x1ea019c60f00de 0x3b41a1404f81d2 0x26e038838880df))))))) (q (q (q (q (q (q (w 0x19842e3865f0df9 0x2e02e800a816b 0x1dba02ec0c30065 0x14043bc40e18bce) (w 0x1d7c28285a0823f 0x4e628783fd004a 0x3be07a80ef0065 0x17e207ac4f70ee9)) (q (w 0xf5c045406580ca 0xfcc0e8820e8277 0x4fe012861c827b 0xe001801f0015) (w 0x122c10f813f0ee9 0x2c28287708017 0x1ea09fc75f0017 0x9419840dd81ba))) (q (q (w 0xd0c0c085d88287 0xea0a2c2f50692 0x7c01dc07108e6 0x340038032828f) (w 0x360ef80078022 0x462108459000d 0x5360ef8013087d 0x88c00883cb08c1)) (q (w 0x461508475056a 0x46a06ec0e501b9 0x1c400f819306da 0x1c9c03b86828237) (w 0x1cf403b868e82a3 0x596212800682af 0x382005c3fd0015 0x34c00740e1804a)))) (q (q (q (w 0x34e06a8318801f 0x1afa0b5c0711049 0x29e05386a702b6 0x69c00f81810305) (w 0x10a426c809e82b7 0xe24164845f07ae 0xbe43f687330476 0x8bc28483af015e)) (q (w 0x69c280879707e6 0x1a5c0b9841102e3 0x1d720bac4fb0dbe 0x1ca4220873900e6) (w 0x1e5c14e86cb0303 0x10440d386b50a02 0x8ea0bac4fb02ea 0x2e4043418385a2))) (q (q (w 0xc3c11d82270866 0x112043c17305a6 0x1bf2022c0cf02ee 0x1d3c0228697010e) (w 0x1e4416086cb01ae 0x1d5c3c6832d0822 0x1e5420c86b5082e 0x1a022c4fb02ea)) (q (w 0x33c34840b988b6 0xd640d841758d62 0x1ccc1f8849708f2 0xfcc284877f015e) (w 0x1142088111004a 0x8e408a404589f6 0x64610c83328223 0x13ec02280050ee9))))) (q (q (q (q (w 0xc8c2f48014808b 0x1141b487408327 0x6020cac0450c7a 0x4dc1374181834e) (w 0xc742e486650ff2 0x2dc131865f01ce 0x10440c086cb0886 0x1ad43ba86fd02d2)) (q (w 0x1e4427d8697032a 0xb8c0a7413789f6 0x5ec080812b0282 0x1fb41fd4101834e) (w 0x4060d380d70202 0x1ce43fe82f91049 0x35e06b874f0202 0x1dd437e82210d96))) (q (q (w 0x1143a084110f2a 0x1dd43ca84190d6a 0x1e1c0e786fc8203 0x4ae012877f0a0a) (w 0x1a5c09b8101008a 0x40627d879109f6 0x40209bc4470901 0xc02e4101800a)) (q (w 0xe20883f30882 0x17631e841102c1 0x11e424b81b10e65 0x14141ac87870a12) (w 0x10441f983f1015e 0x1e54001805d0efe 0xe02287410202 0xc20c87490d69)))) (q (q (q (w 0x1408084110eea 0x843ae400389f6 0x1094039802188be 0x69c39481810e72) (w 0x166c091802e808b 0x173c33287f90b1e 0x197c221831d0b92 0x39c13180b702d2)) (q (w 0x1e3402286cb0f22 0xbe012877f0eae 0xbc3ca85470f21 0x1dd437e86b504c6) (w 0x1344175402f8d2e 0x18f40d38439013e 0x3a401782f7065a 0x17640986d6808b))) (q (q (w 0x1ce21b8427000d 0x10dc21381250041 0x8601781a701ae 0x8436582210f21) (w 0x1143ca87750d2e 0xe5c1b785708043 0xbe1ee806906c6 0x215a010c0210df9)) (q (w 0x8ec37e404585a6 0x1dd40b9879701af 0x2dc010874105a2 0x5c2080c5010d2e) (w 0x215c37e41238872 0x1e5c091879505a6 0xc08086b50a02 0x1dd4010874102e6)))))) (q (q (q (q (q (w 0x1a5c09580218d2e 0x35a080c5010f2e 0x14043cb810105a2 0x1a5c05b877502d2) (w 0x4ac3cb40d78d6a 0x10e40c041238a02 0x142439980450f2a 0xef439940038006)) (q (w 0x110c05a8509109a 0x1e5c00186cb062a 0x5cc01285010efe 0x843ba86970202) (w 0xb0436540b581ae 0x1fdc3cb87950006 0x2bc09181730a02 0x1dd434b80d7016a))) (q (q (w 0x69c19040038042 0x2d60d3838e8043 0x49206bc1a70729 0x69c0524101834e) (w 0x1e60d38078814b 0x1fb2035c1a700d5 0x140014123834e 0x4962f983e88007)) (q (w 0x2095c16d0305 0x613180b30176 0x17540eb879d0256 0xa741878579101a) (w 0x4243ab85010f2e 0x5b413182d10006 0xec00140b38d6a 0x1d0400181090e0e)))) (q (q (q (w 0xc7412086ca8077 0x17140c983a10b66 0x1ad400180250efe 0x1e5c3a085550e66) (w 0x25205dc03b0f0e 0x2ec3ca82dd002a 0xec3c386b50e66 0x5628085090f2e)) (q (w 0x543c380b30df9 0x5600285050eea 0x5404ac6df0f29 0x33c00a40b38006) (w 0x1bd43ac40bb8006 0x3e406580bb0a36 0x1e5c059883b0d96 0x74c13181890eea))) (q (q (w 0x543a085090e66 0x14043c380030076 0x48c1d4875c8077 0x140c06580bf0167) (w 0xc00a817701f2 0xf5c1b7809a8177 0x1b2c16080948137 0x1c400a85090176)) (q (w 0x1dd43cb832d0006 0x207c09140958a02 0xf9c0c382ff0712 0x1754235867500da) (w 0x74c09a881b0f3a 0xc00a828504c6 0x2543cb86fd065a 0x14043c387750076))))) (q (q (q (q (w 0x35a001c505000a 0x42c27540158dc2 0x114187805d00aa 0xee16982630a2e) (w 0x15e202ec42b000d 0x1424398406d85a2 0xe27d8002812b 0xf8c012814d0021)) (q (w 0xc3b440118abe 0x20e40a485268177 0x41c03240bf8a2e 0x682032c1450396) (w 0x30c00740cb8312 0x30e2af811a801f 0x33e348802d0ef5 0x1daa06bc0170d15))) (q (q (w 0x184019410b8052 0xf6c003406980d2 0x2ec00181968237 0x21c20b80448257) (w 0x1d943a282df02e6 0xc09580bb0216 0xccc18b863a808b 0x15420885d70cb6)) (q (w 0x13f4395830f0076 0x145c022875f0ab2 0x4ac05d810b05a6 0x2ec00180e30006) (w 0x11601287608077 0x5f409685670019 0x35a006c559085e 0x1aba001c0030076)))) (q (q (q (w 0x1041be403b8dbe 0x144400140418702 0x1e2c280876280ab 0x2ee08f875e810f) (w 0x1d82071c43502c9 0x1d8a08fc7830a02 0x143b5412b800a 0xff4002813e826b)) (q (w 0x141c02541418006 0xc1fe813f0282 0xff409f812b026a 0x1d8209ac00300aa) (w 0x51601281418bce 0x133c00141498006 0x53e2878002829b 0x5342458005007d))) (q (q (w 0x11409a8003029e 0x4d4001814f092a 0x2a628080a8826b 0x1aaa05cc45d0171) (w 0x1d8a0b0c6b70a02 0x4b40034095812a 0x4b621788170b26 0x1cec36181850021)) (q (w 0x4d4291813f000a 0x3a44034011829a 0x5c6002873a82cb 0x3ac048417b82ca) (w 0x13040bd40eb82e2 0x197c2e386610f52 0x4fc07583e3063a 0x440a681350006)))))))) (q (q (q (q (q (q (q (w 0x44054801a8023 0x5f40964011829a 0x111422380be8037 0x175c25181910f42) (w 0x57c0c580cd062a 0x3ae28b80b705a6 0x1db440b80130949 0x2a60b080a9085e)) (q (w 0x1429b801b0d85 0x441f080eb015e 0x5340548135029a 0x53409f80b7015e) (w 0x1e841f080be8153 0x175c2518445088e 0xb4c0c580cd079e 0xf8c412811a815f))) (q (q (w 0x5f4063859300d2 0x1aac361842f0036 0x17200dc0af000a 0x141c04a405d883e) (w 0xb4c0b3823b0122 0x44054814d0036 0x129c0014011826a 0x14008801b808a)) (q (w 0x172008c14d027e 0x11601284a50346 0x13fc020835d0025 0xf8c01281a3008a) (w 0x148c002876d000a 0x53400880bb026a 0x4400281488023 0x4e09c85108023)))) (q (q (q (w 0x5e2008c0110006 0xc020c0250a0a 0x46008868b0022 0x1174370816f0065) (w 0x109407183630202 0xca022c3f307ea 0x1a4343888106c6 0x256095877080bb)) (q (w 0x6e405e40a98a0e 0x6dc06f86c10b06 0x9b413781190c06 0x144404681530802) (w 0x13fc3b6830f0102 0x1cec1b180a105a6 0x1a1c02e8263001e 0x1d8439586470186))) (q (q (w 0x2a408480030ebe 0x12c3b5801100e2 0x2a400185050ebe 0x3e0a7801d012a) (w 0x9ba00ec5050261 0x44084826d0032 0x11ec23383248033 0x13fc3b640818102)) (q (w 0x1e7400040958a0a 0x203411d85d50072 0xb4414e806d013a 0x44084834b02da) (w 0x1aaa000c30f04c6 0xe6008876b0dbe 0x23413680810a1d 0x1d84000803905a6))))) (q (q (q (q (w 0x98c245800f00aa 0x44282802d0006 0xe600e8095061e 0xe601c85050e75) (w 0x1aac41381ab009d 0x7c28280710196 0x3c00885170072 0x3e13180950916)) (q (w 0x15540ad806500f5 0x1dac008801f01d2 0xe4016850500e2 0x14ec0088285001e) (w 0x143a007c01d012a 0x6c3b1401d8ba6 0xb401d401b801e 0x3c00880030286))) (q (q (w 0x1e2200fc003092a 0x3c008801f0922 0xfa00fc14f0002 0x6c0028003001e) (w 0x7e0a7801f0073 0x53c01dc02d098d 0x7c008800f0006 0x1cfc24a8056803f)) (q (w 0x44001800f007f 0x6200fc14f003e 0x12341a687a90cae 0xc3c13182d303ae) (w 0x142c28180108033 0x5d407c81770006 0x400c86c70d62 0x4408481f90582)))) (q (q (q (w 0x7c0a7800f0036 0x4401d814f0072 0xfc0a78003001e 0x53c00780030022) (w 0x401685988003 0x14040078011029e 0x42000c0030036 0x1424000801b028e)) (q (w 0x141406740018036 0xc24c849b0212 0x3e0a780110002 0x2008c7290089) (w 0x60078003028a 0x1e74013400388de 0x660d78036801f 0x1ca00dc4430989))) (q (q (w 0x424980c5002a 0x7e0008294802b 0xe22013c41902b9 0x1dc39d402d8246) (w 0x9ea01bc0010d16 0x9ea01cc00105ce 0x413f403b8002 0x116000820e807f)) (q (w 0xa0a027c0010555 0x406c40558002 0x19600080c880af 0x161a036c00101b5) (w 0x415140818002 0x25600087f4811b 0xbb204ec0010169 0x424340a18002)))))) (q (q (q (q (q (w 0x8e00080228153 0x124a057c00104c1 0x425440b58002 0x2ee00084aa816f) (w 0x2b205ec0010979 0x40cf40ad8002 0x30e000852e817f 0x3fa062c0010a65)) (q (w 0x405540c78002 0x19e00080668157 0x113a03cc00100f1 0x40f040c98002) (w 0x33600085388197 0xac2067c0010775 0x406a40d98002 0x36e00082be81ab))) (q (q (w 0x44a035c00100d5 0x403b40eb8002 0x3fe000810e80ef 0x3ca076c00101d9) (w 0x407b40f38002 0x39600080e481ef 0x372037c00100dd 0x409e40dd8002)) (q (w 0x42600081568203 0x34a087c00102a1 0x74c00740018002 0x1ae027806a801f) (w 0xc3407782710065 0x1f6c1d140d384b2 0x1e52089c30f0316 0x14c2474119850e)))) (q (q (q (w 0x1da2029c28f09de 0x84c04540a38146 0x1340cd81150222 0x32202fc51b00be) (w 0x4cc10a82c7022e 0x22e012808d0176 0x3f41bd83cd00bd 0x2a41eb808b0066)) (q (w 0x38c02fc00101aa 0x38a045c08d084a 0x22e045808d0136 0x9424580030062) (w 0x1e3409284028063 0x19842ee83130a7a 0x6c30a82d70596 0x14ec0b1867d0886))) (q (q (w 0x14f436540bb8a2e 0x1d0205dc0bb01fb 0x9f200ec025003a 0x7600e80fd0176) (w 0x743bd85e70f0d 0x19c00ec505004a 0x104407f84390177 0x141402f40fd811a)) (q (w 0x234071842501fe 0x3fc20880fd0176 0x1414348405f811a 0x181c41640318062) (w 0x19dc2ee80b500e6 0x143c02d86610b46 0x19c2b085170f3e 0x1a5c33c830f0062))))) (q (q (q (q (w 0x14ec02f86830d0a 0x26c0394031804a 0x2c400d405f811a 0x193434e40738a2e) (w 0x23420880730d7a 0x7402f4073814e 0x40200ec08d0822 0x1afc3cf865b0f42)) (q (w 0x145c00e8073021e 0x22a00ec0d500ce 0x7600e86df0a0a 0xc400e80410d2d) (w 0xb2404a8044803b 0x145c287801b0936 0x940b1876101aa 0x10c06288688063))) (q (q (w 0x264164807b0c02 0x1fc1ad80f107ce 0x37406f81070336 0x1c40b5811d0242) (w 0x19c0018145012a 0xec406a81630062 0x1cec06b868b0d86 0x4fc29d801d0e56)) (q (w 0xc62678794803b 0xc7a005c00b0a21 0x92409480930826 0xfac10885b90b2a) (w 0xcd41a087cf0296 0xb5c2ea85c70b3a 0x11b411a82430cc2 0x110c3cf801b00b6)))) (q (q (q (w 0x1e34365830f01ce 0x5cc28b800b0e66 0xf5c1ba809e8037 0x30c09182f90712) (w 0x32417c40418152 0xf5c1b78389021a 0xb2405480410b66 0x110c12185d50f26)) (q (w 0x2c39986cb01ce 0x1d02021c01b0062 0x17942d9405f899e 0x2a4020812305f2) (w 0x17543c982c9018a 0x110c00d82430062 0x2c39986cb01ce 0x6e01280230086))) (q (q (w 0x17c00d84cf0ed1 0x5200dc13f003a 0x1b6c019401d805e 0x7433b402f8152) (w 0x145c187805b01fe 0x54358401d80ce 0x7429e80a90a0a 0xc3c033851700b6)) (q (w 0xc606a8010803b 0x31c01786e106e1 0x106008872900ca 0x2f200ec01d0062) (w 0xc601280d501f2 0x2a400a40418082 0x145c02d8677002b 0x74018804100ce))))))) (q (q (q (q (q (q (w 0x179c07f401d861e 0x1cbc34180418062 0x19d200ec025003a 0x3c2ea846b0782) (w 0xfec3c3836b092e 0xc439c80ff0a0a 0xc3c06a800101f2 0x74399877f0d2e)) (q (w 0x179c04a4001804a 0x9434580d70ec2 0x3cc1b1802a801f 0x5dc0bf80ef00fa) (w 0x5ac069811d01ba 0x179c00ec0d500e2 0x35c3458761001e 0x1a12000c0250002))) (q (q (w 0x1cf43a0873b0082 0xba000c0250002 0x4439480650172 0x1e5428b805a801f) (w 0xc3c00a800f0d6a 0x6c000800b0e66 0x3c0098768801f 0x1d02007c01b0002)) (q (w 0x4007873b0016 0x45a000c13f0036 0x3cc01f400b815e 0x1424000400f80da) (w 0x5600e86c28023 0x1d8400dc5070181 0x40088769004a 0x9400580388003)))) (q (q (q (w 0x15c06d80448017 0x2014071401181da 0xfec02280cb07de 0x204062812300d2) (w 0x25a00ec0a901da 0x74023802b81da 0x31405480690066 0x1ba00ec0ed0102)) (q (w 0xc604080e90aaa 0xcc01cc0f300a9 0x19a01fc0c5018e 0x1a4016401d803a) (w 0x1e8429482c9018a 0x1e7c013865b07a2 0xb605484190a2e 0x1b8422d83a9000d))) (q (q (w 0xfc0348123005e 0x18a2017c0a9018a 0xfe06380330a42 0x40c07d808f0099) (w 0xbc04e803f00c2 0x74291801101da 0xb433c402f8152 0x4433b80ed005e)) (q (w 0x1424087801d00ee 0x4bc314401d865a 0xcc0368038805b 0x4267801c805f) (w 0xbe062802e803b 0x42200ec01d027d 0x419680230bce 0x74070801d004a))))) (q (q (q (q (w 0x184082802a803b 0x84072803a8057 0x8604080ed0062 0xcb400e8013006d) (w 0x2141e9401d8002 0x14941dc84b1095e 0x49c2ce87a10296 0x9c23686610cb6)) (q (w 0x110c073831d0f3e 0x9e20c81690a2e 0xce05482f90165 0xcc032802d0159) (w 0x1ad401386cb0e9e 0x1dfc3c687570022 0x142439980a90f2a 0x943ba80770d2e))) (q (q (w 0x8c00e87690002 0x1dc00e86970eea 0xc008c0250002 0x10d4212813a8007) (w 0x176402c80b701c6 0x3b40408509005e 0x84018855501d2 0x14ec01080790332)) (q (w 0x443b480ed00ee 0x8c00e80030002 0x1dc00e87750d2e 0x13ec000c0250002) (w 0x11401e80b48007 0x42c0b980eb00ae 0x428580170d16 0x4001873b05be)))) (q (q (q (w 0x17742bc82de8023 0xe9c20c88390caa 0xc39d810b0d56 0x2008c0010022) (w 0x40448011043e 0x13b425780088023 0x18c42b811300a6 0xc3c24b851705b2)) (q (w 0x8c345400983a6 0x1d7c000850b002e 0x601280030022 0x45a001c0d90089) (w 0x2fc00182250152 0x2001c02501aa 0x943b08011800a 0x76002804a802f))) (q (q (w 0x1aaa010c0050d15 0x12842004027800a 0x106c20a84a3088e 0x144442b80630322) (w 0x118c01382d902b2 0x7c28b830f0696 0x1400a401f8002 0x200ac00101fe)) (q (w 0x19c00f80150042 0x179c0008285003a 0x35405e4015802e 0x3dc007868b01a2) (w 0x9400080910a12 0x3e00b80150bce 0x3e007801101ad 0x3e0078011006d)))))) (q (q (q (q (q (w 0x63c06d80830149 0x5607480ed0abe 0x44000804b0ed5 0x104418d401d850a) (w 0x80406186ab074e 0x125424d876300ba 0x5c00780010a1e 0x76008873b003a)) (q (w 0x1334015809d005d 0x126c0b2876301da 0x5c1f1850f092a 0x760088001003a) (w 0x74395801b002d 0xa43b4401b8022 0x7600d81190022 0x10542588233026d))) (q (q (w 0x6401a81910836 0xb64028823500c6 0xc7407381550a2e 0x4403a87688033) (w 0x63200fc0010036 0x9441238671085e 0x3c000815f003e 0x6c00880a30ed2)) (q (w 0x2c195401f863a 0x5405580830142 0x1cec027818f01b6 0x14ec3958049003e) (w 0x6c3b48559001e 0x3400886c30002 0x4400d876909fa 0x640cb400b8002)))) (q (q (q (w 0x1d1400b801d0d86 0x1da427e872b0eca 0x2c355800f0036 0x1d4000400d8022) (w 0x118c0b38008802b 0x1ac39d40098002 0x1aac00680150012 0x1d1400b801d0016)) (q (w 0x13f439580a30eca 0x4007801b0ed2 0x9408f40018022 0x1eec25380098002) (w 0x14143c5400b8002 0x13fc000876d0016 0x2e000800b010e 0x7dc006c0010fce))) (q (q (w 0x1e5a005c00b01d6 0x1de40d480030a22 0x3e00580010d36 0x2c28085e70ed1) (w 0x3c27b800f0012 0xc2f387968013 0x2c00087830d36 0x21e40d14001804a)) (q (w 0x35406780cd000e 0xe01280010012 0x1a3c27b85e70d2d 0x9400580010006) (w 0x9400580230003 0x600980008007 0x34000800301e9 0x140a087688003))))) (w 0x3427b80250016 0x2 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h36 h42 h43 h56 h58 h59 h64 h100 h106 h108 h116 h120 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2727481 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1032,(R (R (R Z2245 u36 36) u42 42) u43 43),Z3725⟩,⟨Z305,(R (R Z1339 u89 89) u122 122),(R Z2565 u58 58),Z3923⟩,⟨Z551,Z1550,(R u123 (R u121 Z3037 121) 123),Z4016⟩,⟨Z809,(R (R (R u100 Z1865 100) u108 108) u116 116),Z3412,Z4146⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1085 21),Z2358,Z3778⟩,⟨Z406,Z1428,(R (R Z2673 u36 36) u56 56),Z3942⟩,⟨(R Z617 u108 108),Z1582,(R u57 Z3124 57),Z4043⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1906 37),Z3500,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1187,Z2390,Z3841⟩,⟨Z488,Z1445,Z2806,Z3968⟩,⟨Z720,Z1650,(R (R Z3234 u59 59) u64 64),Z4076⟩,⟨Z924,(R u101 Z1986 101),Z3568,Z924⟩⟩,⟨⟨(R u100 Z177 100),(R u120 Z1228 120),Z2434,Z3886⟩,⟨Z513,Z1527,(R u120 (R Z2906 u116 116) 120),Z3992⟩,⟨Z784,(R u106 (R u100 Z1752 100) 106),Z3313,(R Z4125 u43 43)⟩,⟨Z971,(R u120 Z2051 120),Z3635,Z971⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1039 u116 116),Z2299,Z3735⟩,⟨Z331,(R Z1362 u28 28),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3927⟩,⟨Z565,Z1557,(R u123 (R u121 Z3041 121) 123),Z4021⟩,⟨Z815,(R (R (R u100 Z1869 100) u108 108) u116 116),Z3432,Z4152⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1109 85),Z2365,Z3786⟩,⟨(R u65 Z434 65),Z1432,(R u101 (R u85 Z2736 85) 101),Z3948⟩,⟨(R Z643 u5 5),Z1596,(R (R Z3181 u58 58) u64 64),Z4052⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1932 101),Z3510,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1205 u56 56),(R Z2404 u43 43),Z3868⟩,⟨(R u106 Z495 106),Z1500,(R u120 Z2837 120),Z3976⟩,⟨Z748,Z1658,(R u120 Z3295 120),Z4085⟩,⟨Z932,(R u101 Z1997 101),Z3574,Z932⟩⟩,⟨⟨(R u100 Z183 100),(R u57 Z1251 57),(R Z2458 u64 64),Z3898⟩,⟨Z520,Z1533,(R u120 (R Z2910 u116 116) 120),Z4000⟩,⟨Z790,(R u106 Z1758 106),Z3321,(R Z4130 u43 43)⟩,⟨Z989,(R u120 Z2057 120),Z3649,Z989⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 (R Z1059 u5 5) 21),Z2329,Z3758⟩,⟨(R Z347 u69 69),(R (R Z1366 u28 28) u59 59),(R Z2618 u59 59),Z3933⟩,⟨(R Z588 u28 28),Z1561,(R (R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64) u188 188),Z4027⟩,⟨Z820,(R u101 Z1890 101),Z3439,Z4158⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1133 21),Z2369,Z3797⟩,⟨Z460,Z1436,Z2771,Z3954⟩,⟨(R Z665 u69 69),(R (R Z1628 u28 28) u64 64),(R (R Z3205 u122 122) u125 125),Z4058⟩,⟨Z898,(R u101 Z1937 101),Z3519,Z898⟩⟩,⟨⟨Z149,Z1216,Z2413,Z3876⟩,⟨Z499,Z1512,(R u120 Z2842 120),Z3983⟩,⟨Z776,(R u37 (R u1 Z1677 1) 37),Z3302,Z4089⟩,⟨Z944,Z2011,Z3579,Z944⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z1312 u28 28) u58 58),(R Z2483 u108 108),(R Z3908 u43 43)⟩,⟨Z541,Z1539,(R u57 Z2927 57),Z4004⟩,⟨Z795,(R u100 Z1797 100),Z3327,Z4134⟩,⟨(R Z1011 u28 28),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3665,(R Z1011 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1069 85),Z2345,Z3763⟩,⟨Z402,Z1422,Z2656,Z3938⟩,⟨(R Z613 u108 108),Z1570,(R u57 Z3111 57),Z4037⟩,⟨Z825,(R u101 Z1896 101),Z3460,Z825⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1156 85),(R u106 Z2374 106),Z3823⟩,⟨Z473,Z1440,(R u120 Z2793 120),Z3961⟩,⟨Z694,Z1640,(R Z3210 u122 122),Z4066⟩,⟨Z906,(R u37 Z1962 37),Z3545,Z906⟩⟩,⟨⟨Z173,Z1222,Z2417,Z3881⟩,⟨(R u106 Z504 106),Z1516,(R u120 Z2899 120),Z3987⟩,⟨Z780,Z1712,(R u120 Z3307 120),Z4098⟩,⟨Z959,(R u120 Z2045 120),Z3616,Z959⟩⟩,⟨⟨Z262,Z1331,(R u57 Z2490 57),Z3919⟩,⟨Z545,Z1543,(R u123 (R u121 Z3027 121) 123),Z4012⟩,⟨Z805,(R u100 Z1801 100),Z3339,Z4140⟩,⟨Z1016,(R u123 Z2215 123),Z3689,Z1016⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1036,(R (R (R Z2247 u36 36) u42 42) u43 43),Z3726⟩,⟨Z308,(R Z1340 u122 122),(R Z2566 u58 58),Z3924⟩,⟨Z556,Z1553,(R u123 (R u121 Z3038 121) 123),Z4017⟩,⟨Z811,(R (R u100 Z1866 100) u108 108),Z3413,Z4147⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1106 85),Z2359,Z3780⟩,⟨(R u1 Z408 1),Z1429,(R u37 (R u21 Z2710 21) 37),Z3944⟩,⟨Z619,Z1584,Z3158,Z4047⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1908 37),Z3505,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨(R u65 Z125 65),Z1188,Z2392,Z3854⟩,⟨(R u106 Z489 106),(R u21 Z1449 21),Z2823,(R Z3971 u43 43)⟩,⟨Z723,Z1654,(R (R Z3236 u59 59) u64 64),Z4078⟩,⟨Z925,(R u101 Z1987 101),Z3569,Z925⟩⟩,⟨⟨(R u100 Z180 100),(R u57 Z1239 57),Z2435,Z3895⟩,⟨Z515,Z1529,(R u120 (R Z2907 u116 116) 120),(R Z3997 u43 43)⟩,⟨Z787,(R u106 (R u100 Z1753 100) 106),Z3317,(R Z4126 u43 43)⟩,⟨Z972,(R u120 (R u100 Z2054 100) 120),Z3639,Z972⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1040 u116 116),(R u101 Z2304 101),Z3742⟩,⟨Z333,(R (R Z1363 u28 28) u59 59),Z2594,(R Z3930 u43 43)⟩,⟨Z566,Z1558,Z3052,(R Z4024 u43 43)⟩,⟨Z816,(R (R (R u100 Z1870 100) u108 108) u116 116),Z3433,Z4153⟩⟩,⟨⟨Z87,(R u85 Z1111 85),(R u106 Z2366 106),Z3787⟩,⟨(R u65 Z437 65),Z1433,(R u101 (R u85 Z2742 85) 101),(R Z3951 u43 43)⟩,⟨Z645,Z1605,(R Z3183 u58 58),(R Z4055 u43 43)⟩,⟨Z883,(R u101 Z1933 101),Z3512,Z883⟩⟩,⟨⟨(R u65 Z130 65),(R Z1206 u56 56),Z2409,Z3873⟩,⟨Z496,Z1504,(R u120 Z2838 120),Z3978⟩,⟨Z749,Z1659,(R u120 Z3298 120),Z4086⟩,⟨Z934,(R u101 Z1998 101),Z3575,Z934⟩⟩,⟨⟨Z184,Z1288,(R Z2459 u64 64),Z3899⟩,⟨Z529,Z1536,(R u120 (R Z2911 u116 116) 120),Z4001⟩,⟨Z791,Z1765,Z3322,(R Z4131 u43 43)⟩,⟨Z990,(R u57 Z2083 57),Z3651,Z990⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1060 85),Z2332,Z3759⟩,⟨Z363,(R Z1367 u59 59),(R (R Z2643 u113 113) u116 116),Z3934⟩,⟨(R Z590 u28 28),Z1562,(R (R (R (R Z3077 u28 28) u59 59) u64 64) u188 188),Z4031⟩,⟨Z822,(R u101 Z1892 101),Z3441,Z4161⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1142 21),Z2371,Z3816⟩,⟨Z465,Z1437,(R Z2776 u56 56),Z3956⟩,⟨(R Z668 u69 69),(R (R Z1629 u28 28) u64 64),(R (R Z3206 u122 122) u125 125),Z4062⟩,⟨Z899,(R u101 Z1940 101),Z3521,Z899⟩⟩,⟨⟨Z155,(R u120 Z1217 120),Z2414,Z3878⟩,⟨(R u106 Z500 106),Z1513,Z2858,Z3984⟩,⟨Z777,(R u37 (R u1 Z1678 1) 37),(R u120 Z3304 120),Z4090⟩,⟨Z945,(R (R Z2034 u36 36) u56 56),Z3613,Z945⟩⟩,⟨⟨Z188,(R (R Z1314 u28 28) u58 58),(R Z2484 u108 108),Z3913⟩,⟨Z542,Z1540,(R u57 Z2928 57),Z4006⟩,⟨Z796,(R u100 Z1798 100),Z3328,Z4136⟩,⟨(R Z1013 u28 28),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3666,(R Z1013 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 (R Z1075 u69 69) 85),Z2349,Z3764⟩,⟨Z403,Z1425,Z2662,Z3939⟩,⟨(R Z614 u108 108),Z1571,(R u57 Z3112 57),(R Z4040 u43 43)⟩,⟨Z827,(R u101 Z1898 101),Z3465,Z827⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1159 85),Z2379,Z3830⟩,⟨Z476,Z1441,(R u120 Z2794 120),Z3962⟩,⟨Z697,Z1644,Z3211,(R Z4069 u43 43)⟩,⟨Z920,(R u37 Z1970 37),Z3563,Z920⟩⟩,⟨⟨(R u100 Z174 100),(R u120 Z1223 120),Z2421,Z3882⟩,⟨(R u106 Z505 106),Z1517,(R u120 Z2900 120),Z3988⟩,⟨Z781,(R (R Z1734 u36 36) u42 42),(R u120 Z3308 120),Z4100⟩,⟨Z967,(R u120 Z2047 120),Z3618,Z967⟩⟩,⟨⟨Z284,(R (R Z1336 u89 89) u122 122),Z2554,Z3920⟩,⟨Z546,Z1544,(R u123 (R u121 Z3028 121) 123),Z4013⟩,⟨Z806,Z1809,Z3341,Z4141⟩,⟨Z1018,(R (R Z2218 u105 105) u108 108),Z3694,Z1018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1037 u116 116),(R u37 Z2278 37),Z3727⟩,⟨Z309,Z1341,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3925⟩,⟨Z559,Z1554,(R u123 (R u121 Z3039 121) 123),Z4018⟩,⟨Z813,(R (R u100 Z1867 100) u116 116),Z3424,Z4149⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1107 85),(R u106 Z2361 106),Z3783⟩,⟨(R u1 Z411 1),Z1430,(R u37 (R u21 Z2716 21) 37),Z3945⟩,⟨Z621,Z1587,(R (R Z3179 u58 58) u64 64),Z4049⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1911 37),Z3508,(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1190,Z2398,Z3861⟩,⟨Z491,(R u21 Z1452 21),Z2824,Z3973⟩,⟨Z724,Z1655,(R Z3237 u59 59),(R Z4083 u43 43)⟩,⟨Z929,(R u101 Z1995 101),Z3570,Z929⟩⟩,⟨⟨Z181,(R u57 Z1242 57),Z2439,Z3896⟩,⟨Z517,Z1530,(R u120 (R Z2908 u116 116) 120),(R Z3998 u43 43)⟩,⟨Z788,(R u100 Z1754 100),Z3318,(R Z4127 u43 43)⟩,⟨Z984,(R u100 Z2055 100),Z3641,Z984⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1041 u116 116),(R u101 Z2311 101),Z3752⟩,⟨Z335,(R (R Z1364 u28 28) u59 59),Z2601,Z3931⟩,⟨Z574,Z1559,(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),Z4025⟩,⟨Z818,(R u37 (R Z1888 u5 5) 37),Z3434,Z4156⟩⟩,⟨⟨Z88,(R u21 Z1130 21),(R u106 Z2367 106),Z3789⟩,⟨(R (R Z455 u89 89) u105 105),Z1434,Z2753,Z3952⟩,⟨Z648,Z1606,Z3198,Z4056⟩,⟨Z894,(R u101 Z1934 101),Z3515,Z894⟩⟩,⟨⟨Z139,Z1213,Z2411,Z3874⟩,⟨Z497,Z1510,(R u120 Z2839 120),Z3981⟩,⟨Z772,(R u37 (R u1 Z1666 1) 37),(R u120 Z3299 120),Z4087⟩,⟨Z936,(R u101 Z1999 101),Z3577,Z936⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z1310 u28 28) u58 58),(R Z2461 u64 64),Z3903⟩,⟨(R Z534 u43 43),Z1537,(R u57 Z2923 57),Z4002⟩,⟨Z793,(R (R Z1787 u36 36) u43 43),Z3323,(R Z4132 u43 43)⟩,⟨Z993,(R (R Z2086 u42 42) u43 43),Z3661,Z993⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1062 85),Z2339,Z3760⟩,⟨Z399,(R Z1388 u89 89),Z2649,Z3935⟩,⟨(R Z591 u28 28),Z1563,(R (R (R Z3104 u108 108) u116 116) u122 122),Z4032⟩,⟨Z823,(R u101 Z1894 101),Z3446,Z4165⟩⟩,⟨⟨(R u1 Z99 1),(R u21 Z1144 21),(R u106 Z2372 106),Z3818⟩,⟨Z470,Z1438,(R u120 Z2790 120),Z3958⟩,⟨Z678,(R (R Z1631 u28 28) u64 64),(R (R Z3207 u122 122) u125 125),Z4063⟩,⟨Z901,Z1958,Z3522,Z901⟩⟩,⟨⟨Z158,Z1219,Z2415,Z3879⟩,⟨(R u106 Z501 106),Z1514,(R u120 Z2888 120),Z3985⟩,⟨Z778,(R u101 (R u65 Z1692 65) 101),(R u120 Z3305 120),Z4092⟩,⟨Z954,(R u100 Z2042 100),Z3614,Z954⟩⟩,⟨⟨Z258,Z1326,(R Z2486 u108 108),Z3915⟩,⟨Z543,Z1541,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4008⟩,⟨Z797,(R u100 Z1799 100),Z3331,Z4138⟩,⟨(R Z1014 u28 28),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3668,(R Z1014 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1078 21),(R Z2351 u42 42),Z3775⟩,⟨Z404,Z1426,(R (R Z2668 u36 36) u56 56),Z3940⟩,⟨(R Z615 u108 108),Z1572,(R u57 Z3117 57),Z4041⟩,⟨Z830,(R u101 Z1901 101),Z3467,Z830⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1168 85),Z2382,Z3833⟩,⟨(R Z481 u42 42),Z1442,Z2797,Z3965⟩,⟨Z709,Z1646,(R (R Z3232 u59 59) u64 64),Z4071⟩,⟨Z922,(R u37 Z1972 37),Z3564,Z922⟩⟩,⟨⟨Z175,(R u120 Z1226 120),Z2426,Z3883⟩,⟨Z506,Z1519,(R u120 Z2901 120),Z3990⟩,⟨Z782,(R u106 (R u100 Z1749 100) 106),Z3309,Z4102⟩,⟨Z968,(R u100 Z2048 100),Z3619,Z968⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z1337 u89 89) u122 122),(R Z2562 u58 58),Z3921⟩,⟨Z547,Z1546,(R u123 (R u121 Z3029 121) 123),Z4014⟩,⟨Z807,Z1817,Z3351,Z4143⟩,⟨Z1027,Z2242,Z3703,Z1027⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z1038 u116 116),(R u37 Z2287 37),Z3729⟩,⟨(R Z323 u5 5),Z1358,(R (R (R Z2589 u113 113) u116 116) u122 122),Z3926⟩,⟨Z564,Z1556,(R u123 (R u121 Z3040 121) 123),Z4019⟩,⟨Z814,(R (R (R u100 Z1868 100) u108 108) u116 116),Z3427,Z4151⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1108 85),(R u106 Z2362 106),Z3784⟩,⟨(R u1 Z415 1),Z1431,(R u37 (R u21 Z2720 21) 37),Z3946⟩,⟨Z622,Z1591,(R (R Z3180 u58 58) u64 64),Z4050⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1913 37),Z3509,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1199,Z2402,Z3866⟩,⟨(R u106 Z492 106),(R u85 Z1481 85),(R Z2829 u56 56),Z3974⟩,⟨Z747,Z1657,(R u120 Z3292 120),(R Z4084 u43 43)⟩,⟨Z930,(R u101 Z1996 101),Z3572,Z930⟩⟩,⟨⟨(R u100 Z182 100),(R u57 Z1248 57),Z2442,Z3897⟩,⟨Z518,Z1532,(R u120 Z2909 120),Z3999⟩,⟨Z789,(R u106 Z1755 106),Z3319,(R Z4128 u43 43)⟩,⟨Z988,(R u120 (R u100 Z2056 100) 120),Z3644,Z988⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1044 21),(R (R Z2325 u105 105) u125 125),Z3756⟩,⟨Z343,(R (R Z1365 u28 28) u59 59),(R Z2616 u59 59),Z3932⟩,⟨(R Z586 u28 28),Z1560,(R (R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64) u188 188),Z4026⟩,⟨Z819,(R u101 Z1889 101),Z3437,Z4157⟩⟩,⟨⟨(R u1 Z89 1),(R u21 Z1131 21),(R u106 Z2368 106),Z3792⟩,⟨Z459,Z1435,Z2770,Z3953⟩,⟨Z657,(R Z1627 u28 28),Z3204,Z4057⟩,⟨Z896,(R u101 Z1936 101),Z3517,Z896⟩⟩,⟨⟨Z141,(R u120 Z1215 120),Z2412,Z3875⟩,⟨(R u106 Z498 106),Z1511,(R u120 Z2840 120),Z3982⟩,⟨Z773,(R u37 (R u1 Z1672 1) 37),(R u120 Z3301 120),Z4088⟩,⟨Z941,Z2009,Z3578,Z941⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z1311 u28 28) u58 58),(R Z2482 u108 108),Z3905⟩,⟨Z539,Z1538,(R u57 Z2925 57),Z4003⟩,⟨Z794,(R u100 Z1796 100),Z3325,Z4133⟩,⟨(R Z1010 u28 28),(R u106 Z2161 106),Z3663,(R Z1010 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1066 85),Z2343,Z3762⟩,⟨Z401,Z1421,Z2651,Z3937⟩,⟨Z603,Z1566,(R u57 Z3106 57),Z4033⟩,⟨Z824,(R u101 Z1895 101),Z3456,Z4166⟩⟩,⟨⟨(R u1 Z101 1),(R u21 Z1145 21),(R u106 Z2373 106),Z3820⟩,⟨Z471,Z1439,(R u120 Z2792 120),Z3960⟩,⟨Z681,(R (R Z1632 u28 28) u64 64),(R (R Z3209 u122 122) u125 125),Z4064⟩,⟨Z903,(R u37 Z1961 37),Z3524,Z903⟩⟩,⟨⟨(R Z164 u36 36),(R u120 Z1221 120),Z2416,Z3880⟩,⟨(R u106 Z503 106),Z1515,(R u120 Z2894 120),Z3986⟩,⟨Z779,(R u101 (R u65 Z1698 65) 101),Z3306,Z4097⟩,⟨Z956,(R u120 (R u100 Z2043 100) 120),Z3615,Z956⟩⟩,⟨⟨Z261,Z1328,(R Z2487 u108 108),Z3918⟩,⟨Z544,Z1542,(R u123 (R u121 Z3026 121) 123),Z4011⟩,⟨Z804,(R u100 Z1800 100),Z3337,Z4139⟩,⟨(R Z1015 u28 28),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3670,(R Z1015 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1080 21),(R u106 Z2356 106),Z3776⟩,⟨Z405,Z1427,(R (R Z2672 u36 36) u56 56),Z3941⟩,⟨(R Z616 u108 108),Z1580,(R u57 Z3118 57),Z4042⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),Z3489,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1182,Z2385,Z3835⟩,⟨Z486,Z1444,Z2804,Z3966⟩,⟨Z717,Z1648,(R (R Z3233 u59 59) u64 64),Z4072⟩,⟨Z923,(R u101 Z1985 101),Z3566,Z923⟩⟩,⟨⟨(R u100 Z176 100),(R u120 Z1227 120),Z2432,Z3885⟩,⟨Z512,Z1520,(R u120 Z2905 120),Z3991⟩,⟨Z783,(R u100 Z1750 100),(R u120 Z3310 120),(R Z4124 u43 43)⟩,⟨Z970,(R u120 (R u100 Z2049 100) 120),Z3620,Z970⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1338 u89 89) u122 122),(R Z2563 u58 58),Z3922⟩,⟨Z548,Z1547,(R u123 (R u121 Z3036 121) 123),Z4015⟩,⟨Z808,(R u100 Z1851 100),Z3390,Z4145⟩,⟨Z1029,(R (R (R Z2244 u36 36) u42 42) u43 43),Z3706,Z1029⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
