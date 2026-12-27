import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2608010 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 12148170901) (lf 16846151899) (lf 3375401)) (node (lf 936828446616682632) (lf 105015844192430) (lf 123709890961617) (lf 3539287)) (node (lf 1286173) (lf 972891882211819656) (lf 140203773452463) (lf 123154966773776)) (node (lf 163831125229612) (lf 6107603027) (lf 1153060609606779068) (lf 139650191573046))) (node (node (lf 13221798021) (lf 12282290327) (lf 105181121531399715726917660) (lf 3506485)) (node (lf 29139004465171) (lf 117111747289221) (lf 15839297700) (lf 3359079)) (node (lf 204817) (lf 15906513101) (lf 1153054011731837136) (lf 138548666662936)) (node (lf 15906218125) (lf 12544200348022960848916) (lf 140203773386943) (lf 131955757547606))) (node (node (lf 13356032135) (lf 16845856923) (lf 139103053652125) (lf 3547567)) (node (lf 86321931657349) (lf 113812943986823) (lf 62129453998121) (lf 3457393)) (node (lf 56628003282983) (lf 16040730831) (lf 1728691) (lf 1490998)) (node (lf 3288719401) (lf 1540282755446259734) (lf 1157564759124345056) (lf 3288719401))) (node (node (lf 110512261111943) (lf 139100905971869) (lf 123710025195735) (lf 3260747)) (node (lf 10256632912558071889926) (lf 12101532530700077023300) (lf 1957999) (lf 3506557)) (node (lf 1384489) (lf 132505178595529) (lf 1144052860663316666) (lf 138549740404776)) (node (lf 3691405331) (lf 14564384921) (lf 3326217) (lf 3691405331)))) (node (node (node (lf 9798992004) (lf 1499191) (lf 1810525) (lf 3506473)) (node (lf 936845489248239752) (lf 1613893) (lf 1153045214564942040) (lf 3178845)) (node (lf 51129237069845) (lf 1695949) (lf 1144045712428351662) (lf 139647641436176)) (node (lf 12483674284) (lf 14430150867) (lf 69826438225983) (lf 126457259802696))) (node (node (lf 2617319431) (lf 1499289) (lf 139103053766869) (lf 3424567)) (node (lf 29138736029701) (lf 1630279) (lf 13208337187768711561254) (lf 3506535)) (node (lf 1351717) (lf 15906611405) (lf 1007715) (lf 98966515908636)) (node (lf 4228243495) (lf 117112149942421) (lf 1153061708313116862) (lf 131956428636256))) (node (node (lf 40134925950983) (lf 8389107771) (lf 9298167940976811278492) (lf 3342661)) (node (lf 117110136348821) (lf 127008023109831) (lf 1639371844329504812) (lf 3359091)) (node (lf 56628540203047) (lf 16040845519) (lf 2056315) (lf 1835104)) (node (lf 7583703085) (lf 999917878962176198) (lf 3219847) (lf 7583703085))) (node (node (lf 110512261111941) (lf 1135011022429913244) (lf 140202833862863) (lf 3178833)) (node (lf 118209782145159) (lf 12101532530700077006856) (lf 69826572574799) (lf 3408255)) (node (lf 10920688686960707141640) (lf 123709085556937) (lf 1711436586065559612) (lf 117659824472116)) (node (lf 12282388627) (lf 119311307448473) (lf 3375385) (lf 12282388627)))) (node (node (node (lf 4630814725) (lf 1396149973036711958) (lf 53332555767885) (lf 3244331)) (node (lf 12013707411) (lf 1459208065542299652) (lf 1859683) (lf 3244383)) (node (lf 990895282651873428) (lf 1679437) (lf 13577312605488510992432) (lf 98966247473176)) (node (lf 11879686309) (lf 14430134419) (lf 1720444884026638398) (lf 117661971955796))) (node (node (lf 4765048839) (lf 100067639099544) (lf 139103322218709) (lf 3359035)) (node (lf 46732801187861) (lf 47833655336967) (lf 130857387704518) (lf 3309933)) (node (lf 1315075283132653572) (lf 6376005711) (lf 811059) (lf 117658213859356)) (node (lf 11879702671) (lf 972894631594852500) (lf 141304359002337) (lf 138553901154406))) (node (node (lf 22541666230281) (lf 8389107765) (lf 53332690034775) (lf 3408201)) (node (lf 1237015) (lf 963883583378350214) (lf 16175177901) (lf 3449251)) (node (lf 127005338443943) (lf 62127843434569) (lf 8523833435) (lf 2080894)) (node (lf 91882494582086001678942224) (lf 123709622509781) (lf 3326211) (lf 91882494582086001678942224))) (node (node (lf 7379454317793297612932) (lf 8523341883) (lf 1144037465621479630) (lf 3473749)) (node (lf 1677910025) (lf 119311039013063) (lf 13503521126143398363182) (lf 3539327)) (node (lf 10920940892388331913224) (lf 123709085556881) (lf 141304224768221) (lf 139650057355316)) (node (lf 33538661834773) (lf 14564270233) (lf 3195163) (lf 33538661834773)))) (node (node (node (lf 11074117765) (lf 12282388647) (lf 68725987057693) (lf 3375413)) (node (lf 14161240211) (lf 14295834821) (lf 15839543492) (lf 3490145)) (node (lf 237593) (lf 7315497029) (lf 141303419363565) (lf 117657945423896)) (node (lf 12684992677) (lf 51132995510293) (lf 141304358887647) (lf 138552693194836))) (node (node (lf 11208351879) (lf 12819341499) (lf 139103322218653) (lf 3375425)) (node (lf 86321931657363) (lf 56630687883271) (lf 1071983720075411622) (lf 3342703)) (node (lf 12148056197) (lf 7449731087) (lf 2056403) (lf 138548935098396)) (node (lf 16040452263) (lf 52232641372183) (lf 17249050865) (lf 139654889193596))) (node (node (lf 79791760533807327459983364) (lf 68723570810909) (lf 69825364451415) (lf 3539273)) (node (lf 47830433718279) (lf 44535120453701) (lf 16980484269) (lf 3391869)) (node (lf 127005338427527) (lf 62128917192777) (lf 16980598971) (lf 116559507521576)) (node (lf 3691421747) (lf 123709622509769) (lf 3514795) (lf 3691421747))) (node (node (lf 112710479093893) (lf 69823216705591) (lf 6510338129) (lf 3408215)) (node (lf 972861642219094152) (lf 972891882211819716) (lf 132507192058031) (lf 100065222246416)) (node (lf 11879653541) (lf 132506252353681) (lf 141304224653501) (lf 123157516910646)) (node (lf 1387137825643986964) (lf 104576584825608357357961242) (lf 3227941) (lf 1387137825643986964))))) (node (node (node (node (lf 1106053) (lf 12685058213) (lf 14967070875) (lf 3408169)) (node (lf 7674638247921714299016) (lf 516157) (lf 141302345474257) (lf 3391835)) (node (lf 1946378261) (lf 972891882211803272) (lf 131407143362735) (lf 126453501706256)) (node (lf 1433773) (lf 5704933395) (lf 1139548160517701820) (lf 116561655005256))) (node (node (lf 7231862348606289805445) (lf 855784546461073558) (lf 123709890978005) (lf 3522869)) (node (lf 46732801122323) (lf 13758931077) (lf 1892455) (lf 3408231)) (node (lf 6509764625) (lf 14832738501) (lf 1085498367919390896) (lf 139648178307096)) (node (lf 1433647) (lf 1531274456545656852) (lf 1153061709118554334) (lf 138552827412566))) (node (node (lf 1122313) (lf 9224227824150620029082) (lf 9298167940976811344076) (lf 3178821)) (node (lf 117108525703317) (lf 127008023060679) (lf 1941613) (lf 3482023)) (node (lf 30239321546759) (lf 14966972615) (lf 137454121795762) (lf 1638472)) (node (lf 62125695688745) (lf 122610110882003) (lf 3162371) (lf 62125695688745))) (node (node (lf 84122371432581) (lf 139100905906333) (lf 140202833862875) (lf 3293515)) (node (lf 118207768879251) (lf 12101424440460528091144) (lf 69826572574823) (lf 3539325)) (node (lf 26940786663461) (lf 114912858284177) (lf 2072701) (lf 139649252048936)) (node (lf 12550840499) (lf 123709622493385) (lf 3178773) (lf 12550840499)))) (node (node (node (lf 2483101701) (lf 34638307680295) (lf 53332555817045) (lf 3522857)) (node (lf 1543675923) (lf 46734412161093) (lf 1153045214564942032) (lf 3244381)) (node (lf 6241361941) (lf 1794253) (lf 1974385) (lf 85772107743256)) (node (lf 7315267629) (lf 14698586323) (lf 1720444884832075870) (lf 131954818023496))) (node (node (lf 4764803079) (lf 1482921) (lf 121510733455517) (lf 3473719)) (node (lf 46730922074117) (lf 47834058006599) (lf 13208364209916567142438) (lf 3539303)) (node (lf 29140078370853) (lf 15906480269) (lf 1007699) (lf 100066027552796)) (node (lf 7449468967) (lf 121510599237829) (lf 1148555359906676926) (lf 138553498501216))) (node (node (lf 22541666164741) (lf 68723570860085) (lf 9298154428528259072156) (lf 3227975)) (node (lf 117110136283269) (lf 118211393151111) (lf 1639378441399271468) (lf 3391859)) (node (lf 56628540137479) (lf 16040714383) (lf 8523849851) (lf 1884262)) (node (lf 3288670225) (lf 999917878962176150) (lf 3227907) (lf 3288670225))) (node (node (lf 110511187435657) (lf 1135011022027194524) (lf 140202699612375) (lf 3375445)) (node (lf 819738705199775878) (lf 114912455614661) (lf 69826572574767) (lf 3441023)) (node (lf 10920940892388331929636) (lf 132505178579145) (lf 14020088513050138345532) (lf 123157382692916)) (node (lf 12550824083) (lf 14564368537) (lf 3408153) (lf 12550824083)))) (node (node (node (lf 10000343173) (lf 1396146124410372118) (lf 68725987057749) (lf 3309867)) (node (lf 14161191059) (lf 1459212463857246212) (lf 23757373539) (lf 3318163)) (node (lf 8117414155484147122316) (lf 5436448837) (lf 111225344864161882050265136) (lf 100065759117336)) (node (lf 12685025453) (lf 14698569875) (lf 14093884496544365527102) (lf 123159530176596))) (node (node (lf 10134560903) (lf 4228358203) (lf 123709890928797) (lf 3391803)) (node (lf 46732801122309) (lf 56629748359175) (lf 130857387704486) (lf 3211631)) (node (lf 11611218085) (lf 6375989319) (lf 679987) (lf 123155772080156)) (node (lf 16040468655) (lf 990909030104334484) (lf 17249067249) (lf 139653412798566))) (node (node (lf 40134926016521) (lf 8389107757) (lf 53332690001999) (lf 3424585)) (node (lf 30238247673875) (lf 1035941177416278150) (lf 139104396091597) (lf 3187075)) (node (lf 127005875314855) (lf 62128917192783) (lf 8523833403) (lf 98967321215016)) (node (lf 797232803100295312) (lf 119311441764553) (lf 3350935) (lf 797232803100295312))) (node (node (lf 86321394720901) (lf 4228309039) (lf 1144037465621446862) (lf 3490133)) (node (lf 1261021641035644936) (lf 114912455614601) (lf 13503584177088541343790) (lf 83572547584016)) (node (lf 11342766245) (lf 132506252353737) (lf 139105067180253) (lf 109963377180726)) (node (lf 33538661720085) (lf 8265118743802991411352) (lf 3293467) (lf 33538661720085)))) (node (node (node (lf 13221601413) (lf 12282388631) (lf 68725718556749) (lf 3391797)) (node (lf 1220629) (lf 117111478853765) (lf 15839543460) (lf 3514795)) (node (lf 6509797401) (lf 7315628109) (lf 132507192107217) (lf 123155503644696)) (node (lf 11611185293) (lf 1531274456545771588) (lf 141304358887615) (lf 139652204838996))) (node (node (lf 13355835527) (lf 12685107355) (lf 139103053717709) (lf 3408193)) (node (lf 117108257235091) (lf 12027736546106405347334) (lf 62129454243913) (lf 3375473)) (node (lf 810742502202318980) (lf 100949364644900102929432590) (lf 2056371) (lf 139648446742556)) (node (lf 16040583343) (lf 1540282755446358086) (lf 17249050849) (lf 16040583343))) (node (node (lf 84122371432583) (lf 139100906021045) (lf 69825364418639) (lf 3162443)) (node (lf 47832447000599) (lf 57729259987013) (lf 15906480301) (lf 3416479)) (node (lf 127005875298439) (lf 62127843385361) (lf 17114816731) (lf 117659019165736)) (node (lf 3959857203) (lf 15101272279) (lf 3547567) (lf 3959857203))) (node (node (lf 918828892453707908) (lf 69823216672815) (lf 1585320401457348688) (lf 3424599)) (node (lf 1270046982634954770) (lf 7969930299079227113608) (lf 140203907735759) (lf 109960827043856)) (node (lf 11342749833) (lf 8855446076609906966728) (lf 139104127525053) (lf 126456051843126)) (node (lf 11363464594523139899412) (lf 14967087323) (lf 3211559) (lf 11363464594523139899412))))) (node (node (node (node (lf 1204357) (lf 12148056213) (lf 14698569883) (lf 3424553)) (node (lf 936845489248256140) (lf 499761) (lf 9445746397716005191888) (lf 3440987)) (node (lf 6241361947) (lf 647245) (lf 1080995317645164718) (lf 131951059927056)) (node (lf 1532077) (lf 6107619411) (lf 1153060608667254972) (lf 117661166649416))) (node (node (lf 1105927) (lf 1499317) (lf 139103322218715) (lf 3359031)) (node (lf 29139004497941) (lf 14295801989) (lf 13208364209916567371846) (lf 3424615)) (node (lf 794649) (lf 15906480325) (lf 1153054011731607728) (lf 1277980)) (node (lf 4228259887) (lf 119311307530437) (lf 1153061709118554302) (lf 139652339056726))) (node (node (lf 22541666164743) (lf 1548349) (lf 8265136760400524181660) (lf 3227973)) (node (lf 117108257235077) (lf 118210990497927) (lf 68727060930637) (lf 3506545)) (node (lf 56628540153895) (lf 16040714439) (lf 2105561) (lf 1736788)) (node (lf 7583703087) (lf 122610110881991) (lf 3187075) (lf 7583703087))) (node (node (lf 110510650499205) (lf 851282596235411612) (lf 123710025162959) (lf 3342667)) (node (lf 118207768879239) (lf 12101532526851584983048) (lf 62129856897103) (lf 3359103)) (node (lf 22542605918217) (lf 132506252353743) (lf 1711436586065690716) (lf 100067638165556)) (node (lf 12148170899) (lf 15101272277) (lf 3227925) (lf 12148170899)))) (node (node (node (lf 4630585349) (lf 34638307680279) (lf 68725718605909) (lf 3162411)) (node (lf 1812111379) (lf 42336097181701) (lf 1153045214564909264) (lf 3277149)) (node (lf 846763051944411276) (lf 1794255) (lf 62129856946225) (lf 1245208)) (node (lf 7315234853) (lf 14295916691) (lf 1720444884832075838) (lf 138551887888456))) (node (node (lf 2617434119) (lf 1482905) (lf 139103053766813) (lf 3506487)) (node (lf 46732801155093) (lf 56630151028807) (lf 127008828350631) (lf 3178861)) (node (lf 29139809902597) (lf 8707854109071898083468) (lf 1007667) (lf 109961632350236)) (node (lf 7449600047) (lf 990910679573217476) (lf 17249067261) (lf 139653010145376))) (node (node (lf 40133852209157) (lf 4094074925) (lf 9298167940976408625308) (lf 3342663)) (node (lf 6641530511650192507012) (lf 127007486173319) (lf 16980517101) (lf 3506547)) (node (lf 10846928735012546469894) (lf 1712209) (lf 8389615707) (lf 1966192)) (node (lf 7583703081) (lf 972895731106496662) (lf 3252619) (lf 7583703081))) (node (node (lf 110512261177481) (lf 1564735) (lf 140202699579599) (lf 3391829)) (node (lf 1253401) (lf 119310502125765) (lf 69826438291535) (lf 3473791)) (node (lf 10920940888539839889416) (lf 114912724066449) (lf 1711436585126035516) (lf 131953475846196)) (node (lf 837769598330101906) (lf 15101272265) (lf 3490073) (lf 837769598330101906)))) (node (node (node (lf 11074084997) (lf 1396149973036613654) (lf 53332555767837) (lf 3326251)) (node (lf 12013723795) (lf 117111747322053) (lf 1892579) (lf 3375457)) (node (lf 990895282651824268) (lf 7315529805) (lf 13577312605488242360368) (lf 109961363914776)) (node (lf 11879686285) (lf 981902380739747986) (lf 141304358985967) (lf 126458065109076))) (node (node (lf 11208302727) (lf 8254890043) (lf 139103322218701) (lf 3522875)) (node (lf 83417800140907063963435012) (lf 56630687948871) (lf 127008761233574) (lf 3244399)) (node (lf 11342749829) (lf 5302181903) (lf 1666398938913718322) (lf 126454307012636)) (node (lf 12819226791) (lf 990910679573102740) (lf 17249067233) (lf 138554572243056))) (node (node (lf 40134926082057) (lf 33538661785629) (lf 69825498701911) (lf 3457353)) (node (lf 47830433718291) (lf 1035945575865442438) (lf 139104396091565) (lf 3219847)) (node (lf 127004935774343) (lf 53331750395977) (lf 17114833147) (lf 100066832859176)) (node (lf 1080961229026328744) (lf 14564384981) (lf 3416479) (lf 1080961229026328744))) (node (node (lf 95118293082253) (lf 8523341879) (lf 1843297) (lf 3539285)) (node (lf 10268893333) (lf 119310502125705) (lf 140203907735783) (lf 1179664)) (node (lf 11879653543) (lf 123709085524113) (lf 139105067049149) (lf 116560447045686)) (node (lf 1387141674136125476) (lf 6376104027) (lf 3178789) (lf 1387141674136125476)))) (node (node (node (lf 11074183301) (lf 12819292327) (lf 68725718556701) (lf 3424565)) (node (lf 29138736029715) (lf 13490495621) (lf 15168209060) (lf 3228003)) (node (lf 237585) (lf 14027432133) (lf 141303419363537) (lf 126454038577176)) (node (lf 15906218149) (lf 1531274456545771540) (lf 140204578824415) (lf 123159664394326))) (node (node (lf 11208417415) (lf 16845873339) (lf 121510330736797) (lf 3473729)) (node (lf 117108525670547) (lf 118211393167559) (lf 62129454243881) (lf 3408241)) (node (lf 1368103) (lf 14027448519) (lf 1859795) (lf 1376296)) (node (lf 16040452239) (lf 1540282755446358038) (lf 141304224686305) (lf 16040452239))) (node (node (lf 110510650499207) (lf 139100906021021) (lf 12913153249393756520526) (lf 3195211)) (node (lf 47832446984211) (lf 40136939708425) (lf 139104127393965) (lf 3441021)) (node (lf 819750800968704134) (lf 101553901350691461298487312) (lf 17114816699) (lf 123156577386536)) (node (lf 3557187603) (lf 14564384969) (lf 3383707) (lf 3557187603))) (node (node (lf 113261375774854) (lf 140200551866551) (lf 123710025212121) (lf 3473751)) (node (lf 1270064574820999186) (lf 936859236700815496) (lf 140203907735727) (lf 116557896908816)) (node (lf 792726454291169416) (lf 8855446076609906966672) (lf 1153060609606910172) (lf 131953610063926)) (node (lf 1387141674136010772) (lf 14832853203) (lf 3227943) (lf 1387141674136010772))))) (node (node (node (node (lf 1204359) (lf 846776247694688404) (lf 9224371956933029675162) (lf 3457321)) (node (lf 936845489248256136) (lf 175926021685296) (lf 1013431976714764496) (lf 3490139)) (node (lf 33537051025429) (lf 181425459019852) (lf 1144046262788145326) (lf 138548129792016)) (node (lf 1532079) (lf 5839151123) (lf 2089087) (lf 123158724870216))) (node (node (lf 1543577607) (lf 1499305) (lf 123709890977949) (lf 3408183)) (node (lf 46731190542357) (lf 954875284611965060) (lf 13208364209916567371814) (lf 3457383)) (node (lf 794641) (lf 13758931085) (lf 1153054011597390000) (lf 92369446043676)) (node (lf 7449485359) (lf 121510330785989) (lf 1153061709118423230) (lf 126458870415456))) (node (node (lf 40133852209159) (lf 4094124085) (lf 9298167940976811344028) (lf 3293509)) (node (lf 117108525670533) (lf 127007083520135) (lf 68727060930605) (lf 3539313)) (node (lf 56627600613383) (lf 13893165199) (lf 2097368) (lf 1753174)) (node (lf 3288703017) (lf 118211661586583) (lf 3195139) (lf 3288703017))) (node (node (lf 110511187370117) (lf 1135011022429913260) (lf 140202833862871) (lf 3359055)) (node (lf 118209782145171) (lf 12101532530700077023240) (lf 62129856897071) (lf 3383707)) (node (lf 57727112224777) (lf 123709085573265) (lf 1711436586065690684) (lf 109963242962996)) (node (lf 12550856883) (lf 14564368585) (lf 3211543) (lf 12550856883)))) (node (node (node (lf 2483200005) (lf 1396149973036711974) (lf 68725718605853) (lf 3195179)) (node (lf 10134659219) (lf 46734143692805) (lf 1153045214430691536) (lf 3211615)) (node (lf 990878240020267148) (lf 14631420108) (lf 13577312605488510992464) (lf 92369177608216)) (node (lf 7315365933) (lf 14698602707) (lf 1720444884831944766) (lf 139651399532616))) (node (node (lf 4764917767) (lf 1384601) (lf 123709890928845) (lf 3522871)) (node (lf 29139004465157) (lf 56630687899719) (lf 131407143297191) (lf 3244397)) (node (lf 29140078338053) (lf 1695823) (lf 811091) (lf 116558702215196)) (node (lf 11879702695) (lf 990910679573217428) (lf 141304359002353) (lf 131956831289446))) (node (node (lf 40134925950981) (lf 4094074909) (lf 1826911) (lf 3375433)) (node (lf 7822230218758660702340) (lf 127008023044231) (lf 16175177933) (lf 3252619)) (node (lf 10847144907794660253702) (lf 53331750412361) (lf 8389615675) (lf 2064508)) (node (lf 62125695639569) (lf 999917878962077846) (lf 3293443) (lf 62125695639569))) (node (node (lf 6198790635083801870468) (lf 4228341815) (lf 1144037465621479638) (lf 3424597)) (node (lf 1677910037) (lf 110514274869385) (lf 69826438291503) (lf 3506559)) (node (lf 10920940892388331929608) (lf 132506252353741) (lf 141304224768237) (lf 138550545711156)) (node (lf 1482805) (lf 15101272217) (lf 3522841) (lf 1482805)))) (node (node (node (lf 13221568645) (lf 12819292339) (lf 68725987057741) (lf 3211569)) (node (lf 12013756563) (lf 13758963909) (lf 15906414757) (lf 3408225)) (node (lf 1946361873) (lf 6241755205) (lf 13577312604388730732592) (lf 116558433779736)) (node (lf 15906250925) (lf 1744981) (lf 141304358985951) (lf 131955623329876))) (node (node (lf 13355786375) (lf 94905178124558541550665754) (lf 123709890863261) (lf 3350935)) (node (lf 83418980732527781374738436) (lf 56630151012359) (lf 130857387475110) (lf 3285391)) (node (lf 12148121765) (lf 7449862223) (lf 2056419) (lf 131951865233436)) (node (lf 11745419407) (lf 1761367) (lf 141304358904033) (lf 139654083887216))) (node (node (lf 79790579942186610048679940) (lf 68723570810925) (lf 69825498701903) (lf 3490121)) (node (lf 30238247673863) (lf 1646665) (lf 16980484301) (lf 3375485)) (node (lf 127005875364007) (lf 62127843418185) (lf 16980599003) (lf 109962437656616)) (node (lf 1466419) (lf 119311441764505) (lf 3449251) (lf 1466419))) (node (node (lf 112710479126669) (lf 8523341871) (lf 6510338141) (lf 3359063)) (node (lf 14563877001) (lf 119311039013061) (lf 132507192058063) (lf 98965710602256)) (node (lf 11342766217) (lf 132505178546321) (lf 141304224653533) (lf 117659958689846)) (node (lf 1387141674136125460) (lf 6376087635) (lf 3195173) (lf 1387141674136125460)))) (node (node (node (lf 13221666949) (lf 12819292311) (lf 105180088500219139439820828) (lf 3473717)) (node (lf 46730922074131) (lf 14295867589) (lf 129757540286628) (lf 3342691)) (node (lf 794653) (lf 14832771277) (lf 141303419347153) (lf 131951596797976)) (node (lf 15906349229) (lf 1531270608053633044) (lf 140204578824383) (lf 126458199326806))) (node (node (lf 13355901063) (lf 12550824091) (lf 139103053717661) (lf 3522881)) (node (lf 117110136283283) (lf 127007486189767) (lf 57731273269289) (lf 3441009)) (node (lf 30239724216359) (lf 14966989007) (lf 1859763) (lf 1474612)) (node (lf 1450033) (lf 1540278906820018198) (lf 17248952545) (lf 1450033))) (node (node (lf 110511187370119) (lf 139100905971885) (lf 12913288357932669026382) (lf 3244363)) (node (lf 47832446984199) (lf 57729796874311) (lf 1135039063399170220) (lf 3473789)) (node (lf 1035923583082487942) (lf 123709085573321) (lf 16846119099) (lf 131952670539816)) (node (lf 3959873587) (lf 119311441666201) (lf 3211529) (lf 3959873587))) (node (node (lf 792713258540826760) (lf 140200551833775) (lf 123710025179345) (lf 3490135)) (node (lf 119859250946194) (lf 972888033719779464) (lf 140203773452495) (lf 117657408552976)) (node (lf 385069) (lf 5839167571) (lf 1153060609606910140) (lf 138550679928886)) (node (lf 12148170917) (lf 16846135515) (lf 3309863) (lf 12148170917))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeea3ddc2af0775 0x163a3dec2b508a6 0xdfc1de47bf8a96 0x6640cd810c8f83) (w 0x1594295839a8f87 0x1f1e295858e8f8b 0x1f2602f80670011 0x7643e5c0ad03ed)) (q (w 0x1f3e23683c88f9b 0x193c3e8c6e70ced 0x12fc17283c10fa7 0x1b9c31247d5855e) (w 0x1f6636d86d88faf 0x1f6e19383230225 0x60413d813f041d 0x17342fa86110262))) (q (q (w 0x42e185cb0b8a 0x1f7e271858c8fbb 0x15f23f0c5390b45 0x8ec07f47e3899a) (w 0x17a23f2c10f022a 0x14b410847e78fa2 0x1bac316858f0fd3 0x19ec33f85d70bb2)) (q (w 0x1fb629983bc8fd7 0x7c3f7c0bd0011 0xeba3f8c3ad075e 0x15542be47f38a72) (w 0x1fde1bf839c8feb 0xf3a3fcc6e70dc9 0xec23fdc465057a 0x1fd23fec0cb0536)))) (q (q (q (w 0xfc43c147f58b5a 0xf9c38b47ff87d6 0x1e1a3ffc7ff0e2a 0x1c6a400c3f107de) (w 0x2006400871507da 0x200e33b86e70cd5 0x1972402c6db0c75 0x15542c048078daa)) (q (w 0x202e37386949013 0x1b262ee86c90a69 0x1872406c5ad0a8d 0x1b0c33e480f8da2) (w 0x1f5c30c48118d4e 0x205636d866c9027 0x202c33b48178d2e 0x20662ee86189017))) (q (q (w 0x1a6240dc2c30969 0x201430d481d8d36 0x207e368866e900b 0xeec410c52b0b15) (w 0x209614a83ac9047 0x1d4e116822f0ea5 0x163a413c5550afd 0x1b9c31c482984ea)) (q (w 0x20b62d888089057 0x3822f8c6d50be1 0xa541da40e18bce 0x20be1b9848e8bcf) (w 0x1a84418c6e70d75 0x20d626685849067 0xc1c30986930cc5 0x2fc00448378302))))) (q (q (q (q (w 0xcd419c88229073 0xce61228580866b 0x18560c085d30c29 0xeea411c389075d) (w 0x9842c0483b8f8e 0x20fe21f83ae907b 0x2106215843d061d 0x210e17f831d0601)) (q (w 0x1882422c6db0c35 0x7e4423c6730d36 0x764425c39f1093 0xfc41f08784909b) (w 0x214613e8188909f 0x19ca415c82b0dc9 0x1b9c35048538d36 0x215e2ab840690ab))) (q (q (w 0xe7a42cc42d061d 0x184c0c0485b8a66 0x20c641886e48c27 0xc3a42ec4391079) (w 0x129242fc3fb0646 0xef2350c5dd0d42 0x38c00447c78f8e 0x203c36e486181ca)) (q (w 0x1fc2431c1f7101f 0x203c2b447f19082 0x20e2433c1fd10cb 0xa7c18748398196) (w 0xc0c18f83b490d3 0xe3418787c9052a 0xa641d842958716 0x2214ac29510d7)))) (q (q (q (w 0xa54436c0c50176 0x21be03580f8852b 0xc0a438c4c30935 0xffc22448738086) (w 0xec41d787f10542 0x21840f685430543 0xeba3f8c0f501c6 0x217e43683b110be)) (q (w 0x61c20085970ac1 0x21b63eb86d68b2f 0x21d61c4885f0795 0x9d42b4886d041d) (w 0xc8424c486d8a96 0x21e61bd831d10ef 0xe2407a82a110c1 0x1c4411287128543))) (q (q (w 0x8a4116876490f7 0x8a43ba476590f6 0x15c42a1487b8e2e 0x3d407183af03da) (w 0x83a07ac38910ea 0x2e4004457184ea 0x94443640b98182 0x186c36d860290fb)) (q (w 0x10415f829490ff 0x220614c849c852b 0x1b8a441c55f0a85 0x23c00448858bb6) (w 0x22260c38560910f 0x13c418388070d65 0x1bac33f883a8d67 0x18a431685d70bb2)))))) (q (q (q (q (q (w 0x20ee13a8455041e 0x1bac445c6d10cf5 0x14cc414888d8776 0x20ee22a883b0a5a) (w 0x159a447c6d10ca5 0x168a442c62f110a 0x1b4431448918aaa 0x163c10786298dd6)) (q (w 0x225602986f29127 0x184444bc6cf0b95 0x67426f48998002 0x62244dc499093a) (w 0x1b44302425f84be 0x97e12d825e8c0b 0xc1c00088970cbd 0x171c2e480e0912f))) (q (q (w 0x1b642b440e18002 0xa9444d45c98baa 0x227e0ec81f4913b 0xeea450c6cf0cbd) (w 0x1b6c32848a388aa 0x135c24c48a58cda 0x22a626b849a914f 0x622455c1d9041d)) (q (w 0x2162456c25d04c6 0x174c2e848598882 0x82412887648ba3 0x22be0f385428ba7) (w 0x19fa458c7d10dad 0x22d631688b38d36 0xa42032c0650605 0x196c45bc5c50c86)))) (q (q (q (w 0xa0c3df48b9860e 0x175c36b86eb0ad2 0xeec33b867b0bba 0x1776209854b06fe) (w 0x224a33dc2751155 0x155c2a148bb84ea 0x22fe144849c917b 0x15a2460c4d7061d)) (q (w 0x9443e648c38a96 0x231e1e28546918b 0x1c32464c37f0775 0x65c29048cb824a) (w 0x231c2d448cd8a4a 0x233e1ea8546918f 0x1d12438c8710acd 0x5d40ae48d1919e))) (q (q (w 0x15740c44175835e 0x235645a821291a7 0x235e06d81d90782 0x94446cc4c70acd) (w 0x182434d865691b7 0x195e0b782e70c13 0x23760e684c106b2 0x1ca22f7c5db0bdd)) (q (w 0x207c36e48df814e 0x15a4295839c91c3 0x176436e867311c7 0x176630e86210bae) (w 0x172e2e685cb0001 0x14cc2eb866f0739 0x17642b481f70dba 0x130c09484a08b9b))))) (q (q (q (q (w 0xe7440188a28baf 0x9442e6461d86fe 0x7e4299839c8cdf 0x1cfa472c61b0cda) (w 0xe3c44148e7844a 0x23ae010813a91d3 0x1592337c0ad0cdd 0x1ab426448ed8632)) (q (w 0xc1c32d85c511df 0x23ce04d83a291e3 0x18ba305c5db0c15 0x23d6107862f8bb6) (w 0xb9a47bc1510311 0x188a47cc3590982 0x22640c046238bb6 0x23ee26185649133))) (q (q (w 0x22fa472c0ad11c9 0x19b447283a30252 0x17640fb48bf815a 0x2b447ec52d11cb) (w 0x104c47fc66f04a2 0x240e1ac82e09203 0x83a308c6110301 0x15417249058a62)) (q (w 0x197e32f8306920f 0x1b641cd852b0ad1 0x1b02484c5d50cda 0x16cc3da46c18d86) (w 0x136c24d490b8b5a 0x15740b9830f0312 0x8742d1815d0ab6 0x151c46383c5036a)))) (q (q (q (w 0x8415343c58082 0x243e0cc813a921b 0x18fc28b85db0d8d 0x244640985708bb7) (w 0x170c2e285f50261 0x1b0c32a45f58002 0x237e05688de8cab 0xe7a04bc09703d9)) (q (w 0x136424d4913914a 0x245e296858e922b 0x248cc4110735 0x18622e2c5c50b86) (w 0x1b0c303491b8fa2 0x445b85c28c0f 0x22de3f383be8b87 0x76448ec8d5077d))) (q (q (w 0x11542ee491f81b6 0x1264144839a8bbb 0x15b42b484c30a56 0x16b43a8466d8cda) (w 0x248e41d87409243 0x1d1a492c5550b49 0x1054395492781b6 0x24ae0ec82129253)) (q (w 0x24b604d8409075d 0x24be21d8429061d 0x84a498c1390011 0x1272499c3bf0a66) (w 0x24de0048935854a 0x24ca49cc533077d 0x3aa499c6250cee 0x8400440eb83ca))))))) (q (q (q (q (q (q (w 0x7dc29685689277 0x175430d86d9127b 0x186e1ac87428bab 0xed236cc80b1145) (w 0xa64181493f854a 0x250e14c83ac9283 0x150a30dc61b0e99 0x7a42a149458432)) (q (w 0x188449e4947871a 0x1dc1bd493d8dc2 0x1ca24a4c07f010e 0x14c37b8949023e) (w 0xb243b388dd0086 0x1dc441d87690586 0x16e42d681b70eda 0x1d4c0ba876f02ba))) (q (q (w 0x8a43b2822d045e 0x11d402082a9027a 0x1dc2394c8cb01da 0x1da41a188911076) (w 0x1d9411682d10ede 0x1ca42a383e107e2 0x12bc02082a9027a 0x202394c8cb01da)) (q (w 0x14c46e475380c6 0x213c3d086ff0ecb 0x8a446547678eb6 0x22ee0ec88ba909f) (w 0x22a44a4c8eb0931 0xa9c24e494b89ae 0x150c0f680050276 0x25364a5830f0aae)))) (q (q (q (w 0x25344a7c38f061d 0x1b9c300494b9296 0x252a312c625129b 0x5740c1818701ea) (w 0xf841648547045e 0x7bc46584ad0082 0x248a07ac84f0e52 0x213c3a382a9027a)) (q (w 0x16e4292472981ea 0x1edc3b287089297 0x3dc3b1894b010e 0x151c11781750f1e) (w 0xd1c39489211122 0x3d41688343067a 0x12bc02082a9027a 0x1d1a07ac84f1196))) (q (q (w 0x1d4415489230586 0x3d41f885470b5a 0x1d3c09e88cb109e 0x96405888e481eb) (w 0x1d040ec887c8e53 0x104c09e884f10fb 0x22ec3a0492381ea 0xb424a5c13d1177)) (q (w 0x213c4a5495187e2 0x21d24a5c0f50a96 0xfac3a388758592 0x11543a288cb0082) (w 0x22ea491c9231296 0x1d1c2a5813d08aa 0xb241c487f09177 0x8bc0ae81871176))))) (q (q (q (q (w 0x12b402083eb0452 0x3d42b188cb08ea 0x21f23f8c92303de 0x150a43ec13d0452) (w 0x21f2120c241047e 0x232c3f887450826 0x11ea3f8c75101ea 0x1a6c49e480b9016)) (q (w 0x201c34746738ce6 0x1cc3a94807860e 0x8ee11d82668ea7 0x21408a810f0326) (w 0x57413e85aa90fb 0x126213ec1870aba 0xa9c43e807509be 0x7bc2b180b90ea6))) (q (q (w 0x1c9416b83970b66 0xd1c22186f5023e 0xb44184830d067a 0x158c23a804105ae) (w 0x1bd203ac127072e 0x2e4088455d824e 0x16ac1fd84030e4a 0x21c1b6830f0ab6)) (q (w 0x6bc0db81b504ce 0x2e60358183030e 0x446117822902b9 0x12bc02082bf0172) (w 0x3d40f785631196 0x1fc403a855d0e86 0x47c07a84ad1196 0x2e645a83be80eb)))) (q (q (q (w 0x1bd4201c043010d 0xb4419e876511ba 0x21f63a682a905ae 0x1cf443e82950e85) (w 0x4f411781750a8a 0x16cc10488cb0082 0x21f603a87450fe2 0x8bc43e81b702b9)) (q (w 0x21f610488cb0082 0x1d9446e84030df1 0xa541688773067a 0x1df40ae8755036e) (w 0x8bc0ba854510f6 0xaa409e887d0452 0x16cc46580ed0082 0x1d0203ac0750fe2))) (q (q (w 0x1e408642958452 0x38c43080ff0e4a 0x14e42ad83cb061e 0x60c0da82670b56) (w 0x158c117827d02ba 0x2394394809b07c2 0x7bc114829503b2 0x11ea03cc41304a2)) (q (w 0x1b8433642678c36 0x1a6434b869b0db6 0x104c03c844f04ce 0x1e612885b30082) (w 0x21d442f82a10b55 0x8a4117815d036a 0x11d425780410712 0x232c1f080f50ac6)))))) (q (q (q (q (q (w 0x8bc0ae42678592 0x99c03c874484fb 0x1fc403a82c30592 0x3d446584af095a) (w 0x1e6116873e80eb 0x1d4203ac0751196 0x614135426788aa 0x10413e426984d2)) (q (w 0x20c4288426b9196 0xfac2a3427d8b16 0xaa409e883a8543 0x151a201c2a10eea) (w 0xa84201879107c2 0xd0c4a885468807 0x1e6a30dc8c70b52 0x1d9a201c2a10806))) (q (q (w 0xf8407b80870bba 0xfc4168833d0a4a 0x4f42a382a907c2 0x6d430d8403036e) (w 0x9ac0d781510082 0x12bc4658075109e 0x6d430d875101ea 0x232c03a884f04d6)) (q (w 0x151a03ac4af0082 0x3de3d680f587de 0x3dc30d81b50221 0x14438040f78082) (w 0xcac094808302d2 0x18040e68499093a 0x36c3d489330dce 0x1d743bc879d0a4a)))) (q (q (q (w 0xbc417682f50e36 0x151c18782d107da 0x16942d4855b0686 0x5740db81b5118e) (w 0x1040ba82a9027a 0x1b9c36b88708223 0x1dac06d82511266 0x6d638d87790f3a)) (q (w 0x1bda135c37f123d 0x21c20486fd0cde 0x22aa178c1210916 0xbc43888251110a) (w 0x1776204848a8807 0x130c20182f10e25 0xd1c2d4826d0936 0xfb41688343067a))) (q (q (w 0x151c15481b507ca 0x247c1bf8798836b 0x1dbc3bf87a307ca 0x151c0da87210f56) (w 0xaa409e85490aaa 0x204c0fb41b58082 0x100e1f6854685e3 0x6d42d1834305a2)) (q (w 0x444115817702e6 0x12bc256807502ea 0x235c3b5461b8082 0x186c38d87790f3a) (w 0x4f40da85a3089e 0x8ac02081750552 0x1d4088817302ee 0xf12088c4ad095e))))) (q (q (q (q (w 0x12bc25681110592 0xbb426d84988223 0xd0c2a3830f05a2 0x16942d4855b11a6) (w 0x4440ab821d118e 0x44625784ad0082 0xf943d2826b0f35 0x6d6154854707b6)) (q (w 0x18040e684c102dd 0x24cc29286e70f6e 0x1e9416880db067a 0x151c0d7805507b6) (w 0x1dc4115815d0ec6 0x100c3c782a9036a 0x10439187ad0f02 0x1d407b8111027a))) (q (q (w 0x6c04041af895e 0x5a20dac2a7002e 0x127409481fd10fe 0x13343dc8251036a) (w 0x233429081bf03a6 0x1543cd80ad0a4a 0x22fa0dac7630f1e 0x5bc30186db0bba)) (q (w 0x6d43db81cd0982 0xd0c19e834700aa 0xb443cd878f0612 0x151c1ed83e507da) (w 0x55c3b182250ee2 0x1c8c3d681af02a6 0x10409e80f70222 0x3de03a84af095a)))) (q (q (q (w 0x126a088c3250935 0x54e26f889b11d6 0x1cea0d7c60905c9 0x1d43a441b58866) (w 0x3de07b87510b6a 0xec20dfc5b50e91 0x1074394426b8712 0xd1e470856885db)) (q (w 0x964058841d0fee 0x12b602a816e878b 0x14a42c945dd8982 0x14bc2524593894a) (w 0xd1c1ce4609877e 0x186e271858a868f 0x1452336c41d0739 0x1a662c5866f9062))) (q (q (w 0x12d2394c6d10dd5 0x22941744755892a 0x1d9e23283c88ecb 0x1dae1c784610791) (w 0x19da3b7c0e70011 0x200c1ce4677929a 0x14437d47718f82 0x1a6c354405180aa)) (q (w 0x141a33fc67f0956 0x66c08a46fb868a 0x13b427788368eff 0x1ee629784a88f4b) (w 0x1fc628888330949 0x1afa418c4950965 0x1aec28a485f8da2 0x1fdc40183be90e3)))))))) (q (q (q (q (q (q (q (w 0xeea43ac37f055e 0x1b9233fc4e30cfe 0x1ca435246e59032 0x1a662a586988e53) (w 0x194a353c6c30d4d 0xba428b865390be 0x12d2361c05306b6 0xefa40cc13d0552)) (q (w 0x1bc180485f8f72 0x21f6266857e90f7 0x169245dc0370969 0x174400048bf8a6e) (w 0x231e23383ce8ba3 0xb9a13fc27f10a1 0xb1c18048518ca6 0x247e48982e491cb))) (q (q (w 0x1c12491c4e30a21 0x18fa0e5c1cd0396 0x6440ea463f8c82 0xd401c807e8e0b) (w 0x24ce39485908073 0xeba352c6d10d49 0xa5c24c46d18862 0x113c244493d899e)) (q (w 0x2536058866c9297 0x1dc24a8c4950961 0x152c2c6477186fe 0x84413685a692a7) (w 0x19124aac52d0a92 0x22e2450c3071142 0xf643fd4957898a 0x25e11f80968ff7)))) (q (q (q (w 0x1b0a11fc45b0669 0x173c00041cf839e 0x62e38000866b 0x6022e3c60d0301) (w 0x18c411b41818c1e 0x183631982368b9f 0xc1a11bc635046d 0x1974183460f8cb6)) (q (w 0x18ce33083068c63 0xc1a31ac663060d 0x199c19d43078cca 0x196e34183f88677) (w 0xfe232ec68707f1 0x1a7424943f98d0a 0x124e34f84928cc3 0x14d2331c6cb0a69))) (q (q (w 0x1b9c2e745358d9a 0xcee373833a8b9f 0x196a306c6db0c19 0x1b6c331465b8db6) (w 0x17b634d85ec8cc7 0x8da32ec69b0cb9 0x1b4c2e342378c82 0x183e369860e8b8f)) (q (w 0x22fbc6d50bed 0x1b540c040018daa 0x18c636a86308303 0x17e22f2c6cf0bc9) (w 0x1b3c2fe45f98d9e 0x190636786448bfb 0x1982322c6cf0c95 0x1adc319464b8d9e))))) (q (q (q (q (w 0x17ce34985f28c67 0xcd2323c6930c8d 0x1a4c31a43358d26 0x178631b85e08c6b) (w 0x25320e7c4c1039d 0x18de058841d0ce6 0x198612782510e71 0x19960ee81db1131)) (q (w 0x199e0fe81f7025a 0x842339c3731281 0xc3a341c6f10c5e 0x6ec140468588d2) (w 0x1a1e2aa88910b4e 0xf041c382b10b95 0x1fac3e04693877a 0x1a760de807e8d37))) (q (q (w 0x1a7e1c18381112d 0x211440a885b03ed 0x173647e85cc8d6f 0x1b0e0a081471131) (w 0x172a365c5550b4d 0x14e41e640d381a6 0x138422785a28d9b 0x1b4e20583068d9f)) (q (w 0x132e31a86b10995 0xc3a36ac1e10421 0x14cc10846db88d6 0x23f62ac85808dcf) (w 0xbea4a6c1450951 0x3241d749598582 0xca42c0495b887e 0x209621d882492bb)))) (q (q (q (w 0x34a4afc1430425 0x153c2b440d381ae 0x1dbe074876e92c3 0x6960d281a70b19) (w 0x2242334c60f0cd1 0x14c425445af8b5e 0xb401784a892c7 0x259e136820e92cb)) (q (w 0x25a6103853b0b01 0x25ae13885530b1d 0xb9a4b6c2c30961 0x13242b2496f80aa) (w 0x154e2a9858c92e3 0x25ce0e081c70c25 0x25d627c81570965 0xe6a4b5c96b106d))) (q (q (w 0x5140b649778702 0x25ee2ab830e92f3 0xc3a4bec27b0c25 0xb924bfc36106d6) (w 0x18bc35549818512 0x2616364866a9307 0x261e1c483d5075d 0xc3a413c5ad104d)) (q (w 0x1f5c1084989857a 0x6e40ae498b8c72 0xdf24c6c4b50962 0xbe24c7c3011086) (w 0xec24c8c301002e 0x6ec2824993817e 0x265e3658891132b 0x15824aec95d104d)))))) (q (q (q (q (q (w 0x3a41e7499987fe 0xe4400440e9858a 0x266e2a5858a858b 0x150a4cec5b30a8d) (w 0x18940b6499f87fa 0x26861a085068c4b 0x132414886470d61 0x9cc0a4820e8523)) (q (w 0x191e23583c88293 0x268e25880f70965 0x9442b349a58b0e 0x26a61a282d2934f) (w 0x111e226830b088d 0x1232226c5c711dd 0x152c13e48ef86be 0x1bbc2c8427d89c6))) (q (q (w 0x26b601b82d29357 0x57a45dc0351175 0x57e02081b9095e 0xb4a257c7d10f75) (w 0xe441e683cb0686 0x139415684a4935f 0x26ce27185909363 0x126a419c8330955)) (q (w 0xeca4dac4d1026e 0x1d425943b3892e 0x22cc4d540758962 0x26e624a849a936f) (w 0xf324ddc4950931 0x56c3aa49bd8712 0x270624a8074937f 0x270e06a80d90ba1)))) (q (q (q (w 0x13a4155823f0675 0x129211fc7f90fa2 0x2044254433b9022 0x271e1c483ac938b) (w 0x208a4a1c3e31285 0x2154304482387a2 0xdcc24646098fa2 0xfd41fb839c9393)) (q (w 0x272e06d83be87ef 0x7da4e6c4950a85 0x7c1d749cf83b2 0x9d43f549d1875a) (w 0x13844e049d388aa 0x275e42381f693ab 0xdce1b983d90909 0x2766063829b0769))) (q (q (w 0x12c24edc3790915 0x277627f82bf857e 0x277e27d84690b51 0x4ea4f0c0b103ed) (w 0xb0c17f49e3833a 0x279e21f858293cb 0x21724f4c55510b9 0xd0c1e6485d8b76)) (q (w 0xf541e549eb8796 0x27be2d686ca93db 0x27c61d783230761 0x151a4f9c54b1051) (w 0x1ca425249f58b6a 0xf2401f83ca8e53 0xb2e16583ce93ef 0x27e61c483d513ed))))) (q (q (q (q (w 0x12c40ac83490a0d 0xcfc4a749fb896a 0xc0442183cd079e 0x253e01a803d07ba) (w 0xf6c4fec5bf0a8d 0x231c1e789fb13ff 0xb3c25a803d07b6 0x2806266849a918f)) (q (w 0x169a501c2030935 0x15c22d1c5a3132a 0x281e3558a058c5e 0x27ca41dc1451075) (w 0xf4c4124a0988aa 0x30c41f48258712 0xc0a1ebc38907ae 0x55425a4a0b86c2))) (q (q (w 0x27da506c2c7092a 0xda42434a0f8a72 0x284e1c683ae9423 0x137a165c0e50595) (w 0xe344354a158342 0x286624a849c942f 0xbe24ebc9d7073d 0x94c46c4a1b8532)) (q (w 0x76413a821091b3 0x27da50fc0db143b 0x73428a4a21871e 0x1d544a7898c9447) (w 0x20d24a7c4950586 0x91443e4a2584c2 0xaf41b08a1a944f 0x271e14c89c69453)))) (q (q (q (w 0x1262515c38f0795 0x278c24c4a2d8a7a 0x28c629e8a2f893a 0x4ea519c0bb142d) (w 0x1fb41094a358336 0xf2c16782c4946f 0x22c44c42c5879e 0x83c0a4821304de)) (q (w 0x21b423b88929473 0x141a51dc2750a96 0xfd41834a3d8366 0xf942a34a3f8636) (w 0x12640cc88ea9483 0x14dc521c49b11d7 0x16e426688350afa 0x12a40d5814c948b))) (q (q (w 0x12ec4d841ab894a 0x28c05985d09363 0x29262098908948f 0xd7c525c369061d) (w 0x36c3f68210949b 0x622527c7d10fae 0x16042be819f0472 0x3c2e88a3e94a3)) (q (w 0x7d42b481f70ace 0x199633281f6947f 0x4c2323c38f0c8d 0xcd42fc80df12be) (w 0x15b2529c6130c22 0xd2c2824a55831a 0x29540fa4a57837a 0x29563ec884504ae))))))) (q (q (q (q (q (q (w 0xef2418c1571061 0x23541de48219042 0x296609b891491ab 0x296e1c483d310d5) (w 0x129a52ec49512d9 0x18a42c649339266 0x11542c54a5f84ea 0x104c3fb4a618a96)) (q (w 0x29961f4886a94c7 0x12d2533c34505a1 0xc0a534c155058e 0x13d44d24a6b8642) (w 0x29be21c858094db 0x123a538c6230d55 0x15443314a73867e 0x152c371856894eb))) (q (q (w 0x29e6233848894ef 0x29ee1c483d10da1 0x27b250ac32b1429 0xf4c4e349ed8712) (w 0x28ce1f48a32938f 0x28a2339c3e30ce5 0x1c4d743d387a6 0x25762aa895c935f)) (q (w 0x8fa31bc2590c6d 0xc34239423f88b6 0x16b44ae446f88de 0x8fe1a8823e88e7) (w 0x1a7c52386d30735 0xb941aa834f0092 0xc1a369c0b305c2 0x28924aec40b0822)))) (q (q (q (w 0x14e41d94a258872 0x10fc2c0858512d2 0x1c521d9c0c904c2 0x192a028c051112a) (w 0x6b411986110f4a 0x15943df858b031e 0x1f64331865b0dde 0x2343e086791166)) (q (w 0x2361bf81e101ba 0x63c0d682330c21 0x1bbc2b287bf0b16 0xefc33c88b30fb2) (w 0x17942e282b101be 0x8cc4be45e58bc6 0x1bbc2b287bf031e 0x192e33c88b30fb2))) (q (q (w 0x1b5c2b2818f0c21 0x834119827b0d92 0x2d4083865c912b 0x1bbc33181f1060e) (w 0x124c44a858f0dd2 0x192c1dd82ab055e 0x36c2e583350ba2 0x3ea05ac5e501be)) (q (w 0x13a431a83f9020e 0x9ec2e386ad0992 0x1efc2c5818f0466 0x1f6437785f30aca) (w 0x19e4459888b0c96 0xdfc04680b50f82 0x1b22046c28b051e 0x37410685d10926))))) (q (q (q (q (w 0xef43df82b1055e 0x2d63e887f90776 0x19ac2b4808d0739 0xdfc14780b50dae) (w 0x14d430a8492811b 0x834119827b031e 0x1efc2b28569055e 0x1fe437083bb077a)) (q (w 0xe6c33588530fa2 0xe6a046c37f011a 0x16c444840b58eca 0x8362db89da820f) (w 0xe74119c84703f9 0x15f42bf8409048a 0x14d606d877087f3 0x171e2ab842d1079))) (q (q (w 0x28da2f2c3250b09 0x272a325c7d70fa2 0x15415780f30fce 0xc8c486465d81b6) (w 0xefa356c49b0cc7 0x1d96157838701aa 0x14cc2b488e10cd9 0x2414253466d8a5a)) (q (w 0x241615784a4912b 0x150a4bec0db01e5 0xa40a649db8aaa 0x29f615a88969453) (w 0x18c6318868f08bd 0xe6a347c2af077d 0x17442e18307081a 0x3740f0821294ff)))) (q (q (q (w 0x106c476839a9503 0x150a541c7d9102a 0x94451d4a858b2a 0x29cc2444a3b83b2) (w 0x2a1e2d6889094e7 0xa1a544c2530ad1 0x9d40ec898b9316 0xcc01b83ce9517)) (q (w 0x19be33785908067 0x2a362a884590b15 0x20da547c64d0575 0x1f2a548c45908b6) (w 0xd9c18747cb83b6 0x13642be436786e2 0x2a562dc85469527 0x2a5e1ea83eb0e31))) (q (q (w 0x17fe19a85ff029d 0x148a54cc2b30951 0x532291c19d0322 0x14520a6c6110bfa) (w 0xaac1704a9b86b2 0x14c42534a9d869e 0x2a7e31788550426 0x39e1c880e70795)) (q (w 0xbb22f2c3230bc9 0x4521e2c3c50a5a 0x107a550c1a1033e 0xf3a20fc60f0d12) (w 0x17d2307c2c505a6 0x17d60fa81f7001e 0xabc1588a470925 0x60c0c382648d13)))))) (q (q (q (q (q (w 0x55416784b49547 0xf7e1ef886e82ab 0x21be22984510cbd 0x225a4f0c24f13c1) (w 0xfa41da4aa58516 0x842553c29b018a 0xb42554c1d901b6 0x1042584aab806e)) (q (w 0x191415d4aad8966 0x115404646458cbe 0x514455408d8a96 0x2ac62a587de955f) (w 0x3ca559c0ad01e5 0x131c41b4ab58bde 0x2ae62988904956f 0x7f255dc2af05c1))) (q (q (w 0x7d255ec8b90022 0x36c325487f90fe 0x2b0606d83c0957f 0xa9a547c5d1151d) (w 0x14cc4e5401f803e 0x252424d4ac38426 0x2b1606e83bc9293 0x2b1e1ed83ed05a1)) (q (w 0x2b26218838913a1 0x217a402c805050d 0x83a42fc2b901be 0x1540b8496392c6) (w 0xf344d680f89597 0x2b3605180e0935b 0x17d2567c4e7106d 0x2abc0fb82110116)))) (q (q (q (w 0x19ec46c814b03b2 0x188c317854b04a2 0x2ac437487d90de2 0x14bc48245f584ea) (w 0x115423d4ad18f76 0x2b435b4ad386b2 0x1fac3f6868295ab 0x9d4341c0db13e6)) (q (w 0x1fb6446861a8fd7 0x2412329c65312dd 0x1fb4375852f0d4a 0x2b5e15784e30c36) (w 0x2ac6558882b050d 0x7d2560c4551581 0x77c1074ad983b6 0x115c276858a95b7))) (q (q (w 0x2b7e36184a895bb 0x3ca1aec66906b9 0x197a334c0d5013e 0x2b862e5845908b6) (w 0xba22a9c2710aa5 0xdd424342e980aa 0x18440a185ca95c7 0x2b9e2a5861a95cb)) (q (w 0x2ba628a818b0a1d 0x36c01580291585 0x9dc13886128053 0x2bae1bf8a829587) (w 0x129a576c0c7127d 0x138c30d8aef8a52 0x2bc606f85ca8c37 0x7d242fc14b10bd))))) (q (q (q (q (w 0x188c14388ab02c6 0x172a0b1c63f0c5e 0x3640794af38166 0xcc428a4af5808a) (w 0xae41df4331866e 0x1eca57bc9c30ba2 0x1e9c39a87b113d2 0x18cc346842093d3)) (q (w 0x109c21b830e8c67 0x2be602280f28d1b 0x2892018c03102d9 0x7340b745bd8b7a) (w 0x2bee13a858c944b 0x22e257ec459060d 0x3cc199800d05ba 0xc5c3e083f7077e))) (q (q (w 0xb761bf839d073e 0x245a1fbc0ad0e7d 0x118c18748b98506 0xa3c1558896922f) (w 0x8d611a86c8912f 0x7f257fc15b0969 0x2b32580c12b049a 0x15441834acd8166)) (q (w 0x2c160c581709607 0x225c34485510d91 0x1a26051837f0516 0x2c1e0ec812b0fb9) (w 0x2542584c5d10925 0x103432f4b0b89ea 0x92c56c4b0d8836 0xe7c18b85c295b3)))) (q (q (q (w 0x15ec24f4b0f873a 0x2c46523895c8af7 0x225e14582b1112d 0x5b2018c02b0061) (w 0xc41df802d004e 0x6600c8a348063 0x5b6095825503f9 0x12aa12ac0dd077d)) (q (w 0x16260a28aaf0b12 0x28d624a84f50965 0x2c4e158804905c9 0x41a58ac1450955) (w 0x37436a4b178a02 0x2c6626c813a8dab 0xc3a58dc1cd0a2d 0x6b41074b1d886a))) (q (q (w 0x2c5425484f30a62 0x77c11a4b1f828a 0x2c861398612846b 0x126a1fbc3f70e19) (w 0x1442591c13309a2 0x25940d54b258d82 0x8e03980228357 0xefa4b2c2510ad9)) (q (w 0x14b40fa402b8056 0x91c1268612964f 0x2c9e59385688c27 0x140427f8b1d14a1) (w 0x16c42aa81070d96 0x1c7c056876c820f 0x1c2c05887108edb 0x7bc1fb48df91be))))))))) (q (q (q (q (q (q (q (q (w 0x2c3e0088b0e963b 0x1602594c1990b09 0x153432d4b2b84be 0xe7c58781f88cb7) (w 0xdc61b8830e961f 0x53a596c4e70a29 0xa3c552414f8352 0x2a9606d870c8353)) (q (w 0x29d2597c4eb0b19 0x6340fa4a758926 0x163428682869663 0x9442b388db1586) (w 0x6941434b338a96 0x6a42e88a74834b 0x29c38645d1851e 0x2046408868e814f))) (q (q (w 0x18ca053c0a70e49 0x16b44044a75862e 0x1a9c377861a9013 0x29ba59ac67d1166) (w 0x4cc48a4a6f8b76 0x2cde27c84b28267 0x1f024e2c9c51395 0xb7259cc45513a6)) (q (w 0x20542f68b3b9166 0x62259ec6270c5a 0x104c0464b3f89b2 0x205e40b8ad2811b) (w 0x84236cc6d915a5 0x2ad43404b418c4e 0x2ade2628ab6956b 0x193c54e4b438a9a)))) (q (q (q (w 0xd4455b4b45847e 0x2d26153889a968f 0x164a5a5c22b0e7d 0x19f445986a70dde) (w 0xad422d84ed0776 0x133c14b84a08b27 0x2d3e12f887c969b 0x2cde0c488f7166d)) (q (w 0x18bc3538ab90421 0x2ae634786810cfa 0x6925a8c2c1061d 0xcf416a41a584ee) (w 0x12da5a9c2ff0606 0x270c1834b5589c2 0x17b442982dc9387 0x1f3430c86210fa2))) (q (q (w 0x278216ec0ad01b6 0x1f4c1704847908e 0x2d5e117870c8fa7 0x27325acc19709bd) (w 0x4f41094b5b872a 0x106c206883696bb 0xd6440587ba96bf 0x2a3e2748a8e9017)) (q (w 0xabc3dd85290675 0x138c22a833b95ae 0x2d8e1b782a696c3 0x2722417c3ed105d) (w 0x8bc39049c987da 0x2cf41418aa896cb 0xae453e42dd85ba 0x2d561548b5494fb))))) (q (q (q (q (w 0x19543ee800b05c9 0x19c412682470c5e 0x21341cf89d70cea 0x154456b400b83b2) (w 0x37400581a908b2 0x138c2c98ab901be 0x2e13a837f055e 0x164e4228815161d)) (q (w 0x3ca2edc5db050d 0x3642f586790056 0xe7c53a839c8057 0xd5c02689c28fbb) (w 0x19c432a82e105ca 0x3541bf81a9073e 0x270e1a0830e909b 0x52e0a582b91239))) (q (q (w 0x226613782731131 0x20b255cc26f1641 0x452587c439115a 0xdbc1874b21848a) (w 0x2da6113874096cf 0x1dea5b5c3ef0e91 0xd5c3194b6d8452 0x193c170839b0c67)) (q (w 0xfbc2464b6f8cd6 0xcee271833a96e3 0x1d2a400c8010a8d 0x46453a4b7396c2) (w 0x21d433c8815073e 0x294253ac37f0d1e 0x1b2c0838b17084a 0x2b416e41078aaa)))) (q (q (q (w 0x2da45ab82dd81b6 0x4b45834b179696 0x52e06f814a960f 0x1f4442a85890775) (w 0x8d458345898fae 0x8d633a866b0c5e 0x8d2424c8490739 0x7dc0fc812d1612)) (q (w 0x8d60ec86750c46 0x2c260a182b11239 0x122a5b4c503061d 0x151a5bac343067a) (w 0x2de63b98b7787e2 0x1d0a547c02f151d 0x205c1ce4b7b87e2 0x14c47c481786fe))) (q (q (w 0x16941a486ca80a7 0x299c4c645a58aaa 0x299e55a87c08d97 0xaa45bec13d0ea9) (w 0x21361dc884c96ff 0x6a255acab50d1d 0x6a25c0c45b08b2 0x199a5c1c0d901aa)) (q (w 0x135c2be416d82da 0x2e1e58381f8970b 0x235606f814311a9 0x2c6624c8b190939) (w 0x2e2614e81390939 0x12ca01ec03d0969 0x4d450c4b8b8a02 0x1bc430d4b8d853a)))))) (q (q (q (q (q (w 0x21543fc861a971f 0x6ce0d988308c37 0xe7433a8a9f0cd5 0x62447b8b8a953f) (w 0x229e14b88a691ef 0x16025c5cb770461 0x13540c44b91885a 0xafe27b82be89ab)) (q (w 0x2e4e3c783ed0f59 0x1cd25cac3ed0f4d 0x1e225cbc7a714de 0x6442934b95972a) (w 0x252424d82f71733 0x2e6e24a89bb05ef 0x1ab25cec4030e85 0x12544dd85471736))) (q (q (w 0x2e6e5ce87488d5b 0xbdc24c4b9d8b72 0x2e7e08c873285ef 0x294a5cec84f1739) (w 0x2abc0a48a8104de 0x19d4095812d0c5e 0x7641bf839d1092 0x2dec1184ba1828a)) (q (w 0x2dee2dc8547173a 0x2e664a48b990935 0x6464a481910935 0xfca5aac13d16a9) (w 0x2b7a5cec5470452 0x2b7e29881dd03b6 0x163c2c582710f49 0x2e8e157883a8f4b)))) (q (q (q (w 0xeea5d2cb6d0e39 0x1f44015866915c2 0x19d433588150bde 0x17944864ae186fe) (w 0x21f429b84990936 0x38243ec4cd0b72 0xa240ee81d91626 0x188c32a84a103ee)) (q (w 0x19d43388129025a 0xdfc1ce83f910ea 0xcfc290490d897e 0x10b434384fd061e) (w 0x1cac456825d0882 0x7d2216c4cd0f02 0x124409484a914e2 0x2c7a538c4990942))) (q (q (w 0x18bc3e888550f7a 0xa241cd86750cd6 0x52c52386b914e2 0xdfc21681d9028a) (w 0x16e420484cd0a16 0x1d02216c0b1048a 0xabc486842d1746 0xfcc076874b097e)) (q (w 0x13341db8475173a 0x9142dc85470812 0xe5c16b887d0aea 0xc3c1a58080885b) (w 0x1284153801b002e 0xfe40c981d30252 0x237c55185210a4e 0x10d421284390902))))) (q (q (q (q (w 0xdfc1db8b9d0452 0x15d42dc8547099a 0x64e522839710fa 0x10b40c98b6b0461) (w 0x151c2668a450d5a 0x1cfc1cb82d70b72 0x1ada0c9c73d16f6 0x195433c88150da6)) (q (w 0x102c4b541d38cfa 0x115430e8b010822 0x7dc2968adc87f3 0x2c0433343f987f2) (w 0x1fe422a88b8885b 0x21241bf839d0cd6 0xe7433a862303fa 0x684086452786fe))) (q (q (w 0x1ab631186668aeb 0x291c30587d10061 0x141628289248da7 0x22404081b103a9) (w 0x180c33c803083ab 0x212631d82868063 0x1c3245cc559167d 0x1d0c092854707e2)) (q (w 0x25ae2018748921b 0x2436490890d1735 0x110626b84410af9 0x2e2c538c2290e19) (w 0x138c4e0871c95bb 0x14dc4a44b1f89c2 0x2c1c0704b3f8afa 0x19d4096802f0c5e)))) (q (q (q (w 0xe74293861d0ee2 0x91412385810812 0x2c92293c45506fe 0x2b723b8c4bd09c6) (w 0x15242934add824a 0x18ec37482871052 0x2ce406f80dd0b26 0x11541bf81d904ea)) (q (w 0x149c5ce87728a4f 0x1d5c3c581cd024a 0xedc1cb847515ba 0x3640228a668a4f) (w 0x1d0c293896a808b 0x1d5e13a87408a4f 0x12f40a382b90cfd 0x2e940ec88d48cff))) (q (q (w 0x149c486467f8cfe 0x2b0c4db45278326 0xdfc5668335077a 0x115405680a30166) (w 0x228c33b816892d7 0xbe017802d004e 0xef445982831355 0x8a458f896b005e)) (q (w 0x1154056837f0412 0xbe12681f3039a 0xa0e0568b790e25 0x29c2017c02f1715) (w 0x13a415d4677815a 0x1fe455788a30b22 0x18e432687d70fa2 0x9d446a8287148e))))))) (q (q (q (q (q (q (w 0xbc33b828303b2 0x11541bf874d039a 0x1644314867a805f 0xa0e30984eb027e) (w 0xbe39e802f0e85 0xaee55786291365 0x2002326cb0703e9 0x64c29380ad005e)) (q (w 0x213c3a0402f921a 0x18544ae839c8a4f 0x91c09f823509d2 0xa1c33d8591049a) (w 0x164c31d86270dd2 0x2ce446a82bb01ba 0x73429381d904ea 0x1cf422a837f0e9a))) (q (q (w 0x144418a84ca8577 0xaec3a445939446 0x13ac4b542bb8b76 0x28c05983350c26) (w 0x2cc19a8283049a 0x1d02126c4550146 0x7c4126845511aa 0x26cc54741f186fe)) (q (w 0x1fe445187c10b22 0x7c414386390fa2 0x115405180b306fe 0x19dc3ab8677039a) (w 0x1d2415d874d0e7a 0x64c486802f0b76 0xc365402f8e7e 0xe7c1448b1903e3)))) (q (q (q (w 0x138451186bd102a 0xe5c24a89c1173a 0x11d416b837f076e 0x1d2a126c3590982) (w 0x1aec141c7d10f76 0x188c58042bb86fe 0x104420586810996 0x158c40587bb09ca)) (q (w 0x145c28a874b06fe 0xd640e6824d0576 0x2c42126c74d0982 0xaee1cc8b13153a) (w 0x1b14447881d08f6 0x27042708a230d7e 0x1f4a275c3590982 0x202c15787bb0732))) (q (q (w 0x13ac3a5835906fe 0x936126874d0982 0x1af440a84770fed 0x13ae54384e11446) (w 0xe6c0b880490351 0x2054143847703e6 0x1b1c35e863f0c16 0x27bc270826d1446)) (q (w 0x13ac13341f3950e 0x13ae1ac84c1089e 0x13ac05181f304cd 0x1d342608359039a) (w 0x934227845308a2 0x22b45c841f386fe 0x7cc39e424d861e 0x624281883083e7))))) (q (q (q (q (w 0x156426b84d9061e 0x22b42c085850aae 0x214428942678872 0x1d5427084c30552) (w 0x60c0ab88311292 0x21c38444eb892a 0x6f41a6835b1556 0x6cc27587550a06)) (q (w 0x1cec13381571062 0x1c8c11880550232 0xb5c1db854707de 0x7cc3d681cd0982) (w 0x110412642678e9a 0x269428084ff0aaa 0xb64289424d892a 0x1b044dd83bb0986))) (q (q (w 0x186430f82890fa2 0x93c0ec89e113ae 0xe5c5ce87330ef2 0xd6e16b837f076e) (w 0x118c23e8b85061d 0x13fc126835b020e 0x151c24a89a509c2 0xd6e2aa81cd0982)) (q (w 0x1cca275c3ef091d 0x934289c8df07de 0x7cc1ad80b10a8e 0x1fda1adc2670e9a) (w 0x1de420481d9108e 0xe5c3998b9d14a2 0x1c922c8c2d7076e 0x41c2c846778232)))) (q (q (q (w 0x2a1c28089ef0aaa 0x2c42894107849a 0x113c2a3824d020e 0x41e0f9826706b6) (w 0x22b42c088b90b09 0x199c12386c2849b 0x15402285dd0cd2 0x2c0430585ef039a)) (q (w 0xe7c14786810c46 0xabc1dd8679102a 0x51c0b7404586fe 0x68c12286670092) (w 0x1fdc204824d0b02 0x182c31188151602 0x1de2133c6810cf2 0x209c5d084d904fe))) (q (q (w 0x6ec52888ad0812 0xeec2278a8713de 0x15543d382af04ce 0x1143a5435b86fe) (w 0xabc13383ba808b 0x2c3c0d180450e3a 0x15540e684c106fe 0x29cc48b8686808b)) (q (w 0x97421c83ef0452 0x9762aa844114de 0x2a1c4f781bb161d 0xd6c12e8045089e) (w 0x1163a684c1039a 0x2c044f0828f15bd 0x19f431186b70d4e 0x99e12786810cf2)))))) (q (q (q (q (q (w 0xc24186844514a1 0x2a1c4f785a30376 0xabc13383bb089e 0x1ea439987a70982) (w 0x99e2aa837f072e 0x1fda1adc5a50a09 0xabc20483bb1006 0x15541bf874b14a2)) (q (w 0xa0c335450586b6 0x2a8c41684090fee 0xa0e133837f0a0a 0x141639a81190e39) (w 0x91c09680d50d85 0x27840fb81f90e16 0x2c0448284ab0a62 0x19d4335862310aa))) (q (q (w 0x7e615787f710ea 0x2a4c289c23904c9 0x14122c8c555105a 0x16442048b7103f2) (w 0x27bc2d184e10682 0x1304141844f150e 0x155402282670e9a 0x7e60d48b6e808b)) (q (w 0x1143a4825d1639 0x1d4402280b10e4a 0x11639e81f3020e 0xd640e687570cdd) (w 0x2e74270874d0982 0xb5c1db83971382 0x152419c410788aa 0x2c040d187a507f2)))) (q (q (q (w 0x102c31186ef049a 0x1a0445984090822 0x1ebc15787bb0c3a 0x20da0f9c45506fe) (w 0x976311823f1602 0xdfc0f984c116e5 0x1cd42608b6083e7 0x47c08381f30e6e)) (q (w 0x2c042c941f386fe 0x19d433886230d82 0x7cc3a44267839a 0xa9c58c41f3808a) (w 0x135c16880030507 0x20c459f87550a06 0x8c4126818302ae 0xedc1cb8339892a))) (q (q (w 0x3d40f9843905ae 0x46438f43f983e6 0xa2458945918e6e 0x9dc094842d093a) (w 0x1c2c127828703fa 0x18fc31186550cee 0x10243fb86750ce2 0x16440e684c1092a)) (q (w 0x56c168459387de 0x169628384b30962 0xe5430ec0050505 0x99445785a5061a) (w 0x160426c84d71546 0x2452132c4950afa 0x20c226cc4d91652 0x2cfc0c484d716d2))))) (q (q (q (q (w 0x9942ab855909b2 0x12541f782310b26 0xedc1cb83f90a8e 0x7cc022858705ae) (w 0x116413387dc84cb 0x1164257426788b6 0x1fdc21684210c32 0x172c57086130d16)) (q (w 0x354145828f066a 0x68c55a891f01b2 0x93425f82af00aa 0x158c1bf87af0e3e) (w 0xb641cf43f98202 0x1b0442983bb1636 0x186430f86210fa2 0x15f412284c3085a))) (q (q (w 0x1086260837f172e 0x13041bf833b0e95 0xac42680f2885b 0x1f7433a88150bde) (w 0x10b422d845906fe 0x40423a856300aa 0x99c19d402b8982 0x1304015871d09c6)) (q (w 0x10e41bf856307f2 0x1a02015c4750202 0x1eec0ec8145140a 0x1ba2133c7af0efa) (w 0x15241cf88290ba2 0x37421084e9046a 0x9d434d81a30cde 0xcec5b6824d03b2)))) (q (q (q (w 0x99c26081cd0cfe 0x13ac244834d089e 0xac07683ef0452 0x11d41bf81010872) (w 0x29d45c1891e8057 0xabc2b1837f00aa 0xcec22d84590e1a 0xdfc2c884c10a0a)) (q (w 0x162430c89e0846b 0x1df425f82af03b2 0xfe61bf87af0e6e 0x2db4210c1d913c1) (w 0x9d4402442d8e6a 0x1cd45b6842d049e 0x10b40058740885b 0x8a41fc84c1039a))) (q (q (w 0x11d4132802b046a 0x2b32005c04503e6 0xe6c3e0868903b2 0x1a5415888150fa2) (w 0xdfc56986d90d2e 0x1d22015c455015a 0x228a083c045020e 0x291c30982b103a6)) (q (w 0x2d1418386350346 0xe64208840b049a 0x2d8401587350812 0x74e26080b106fe) (w 0x1d220f9c14b03f1 0x114083874d03a6 0x10e419c41078016 0xb5c1db839711be)))))))) (q (q (q (q (q (q (q (w 0x41c07a81070016 0x99c21c894a81eb 0x15242be41d38e6e 0x176c31c84c30d92) (w 0x124c0d18613050e 0xcd412681d904ea 0xcec33f8ba5148e 0x13ac244834d089e)) (q (w 0x28c059837f0872 0x13040e683ef015a 0x116c22c81f28347 0xabc19d81d90b12) (w 0x13040d187350e56 0xfdc1f7822903a6 0x28c083847501ea 0x158c1bf800b0162))) (q (q (w 0x23e2005c73d008a 0x11440d488970092 0xaec1cd847b08a6 0x1b1440a888f103a) (w 0x13041bf86bd0d7e 0x972022c0a306b2 0x1b1c35d827104ee 0x7342608a9b0cde)) (q (w 0x102c4ea835908aa 0x2d843a588170822 0x24843a4837f0982 0x4ac36940f58b76) (w 0x132c18386590c9e 0x104420582bb09d2 0x1140158a230a2e 0x734260856306fe)))) (q (q (q (w 0x13a4438402b86b2 0x1d22022c351047e 0x24843a680f50056 0x1cfc39e800b0b76) (w 0x932005c193005e 0x194c511402b8872 0x3d62808830805f 0xcb2083c4e5159d)) (q (w 0x4ac0fa407780ee 0x26420283948327 0x79c45782430133 0x9d440281f68347) (w 0x16c00441d383b2 0x7ce06f8b0880b7 0x27220fcc3d11591 0x107433642358b7e))) (q (q (w 0x90e25d8ad6847f 0x29fa126c4bb0675 0x16ec201425d8d3e 0x78c4cf830e84cb) (w 0x97c0c484730b02 0x13fc28085ad0aaa 0x1544be4267934a 0x125452c82668577)) (q (w 0x2a133c00b0ea2 0x4943d3432d844a 0x113c2708a868673 0x36c1bf8535153e) (w 0x13f45a7433b828a 0x113c25e8a870f52 0x4942aa85350676 0x20f45cf433b8b5a))))) (q (q (q (q (w 0xce4092833b0812 0x1cb219cc5ad0aaa 0xce442e84030232 0x1c343a085ad0aaa) (w 0x99c19687510e7a 0xcee005822d0016 0xce423a811913d1 0x16b41bf85630cba)) (q (w 0x8b438643398e82 0x1cf43a8833907f3 0x2c133832d0676 0x2ce4132874884cf) (w 0xce63a1874101b6 0x24cc378853111e9 0xfe219dc4e31366 0x2c133832d0672))) (q (q (w 0xce61128740865b 0x1b544e58897073d 0x116440a87d70fa2 0xaec53385eb0bd2) (w 0x15419c827501b6 0x1eba202c3f906fe 0x1cf2205c4c1097e 0x2c133832d080a)) (q (w 0xcb6092874884cf 0x156426a44058e1a 0x104645685810b0a 0x1c8a133cb1704cd) (w 0x204c557441d93ea 0x12be191857c885b 0x5aa254c9830951 0x11a4477416b897a)))) (q (q (q (w 0x1356092870a88d3 0x14c448e44d9823e 0x1d5227ec0db138a 0x2a282c2c702b2) (w 0x3e229ac405045a 0x13fc4d2457d80c6 0x2dd42584589892a 0x10e42dd830f0a06)) (q (w 0x51415784fc8b23 0x164e5c989e90816 0x5143ef86290429 0x169613a8b950f16) (w 0x1d2a2e8c6250429 0x15420585d1028a 0x16442c982750b4a 0x11d41bf856301b6))) (q (q (w 0x152429b85c70202 0x1cf42dd885d0a8e 0x100c26b802b0e1a 0x9844b485850252) (w 0x29c2dd84390b7a 0x14d4133809b0672 0xae005822d0016 0x8b42aa885d014d)) (q (w 0x14d4133800b0056 0xd6c11c82808017 0x1a9c4b1402b9546 0x29e340867d0c5e) (w 0x38211ccaef0fbd 0xfdc13340e18572 0x2c115800b045e 0x7240e286148017)))))) (q (q (q (q (q (w 0x125447589b884cf 0xce616380088503 0x14d612f88fd0311 0x16b42c8c3e70a8d) (w 0x16962dd8a408b27 0x2a542dc84cd05ed 0xaa44c042f7892a 0x1d142d287488b8f)) (q (w 0x1746386800b024a 0xa9449a801d0769 0x195624a88808c4b 0x127e26b829f093d) (w 0x24d225bc2d1096d 0x1cba32ec495026a 0xc0a334c4310872 0x2d54410466d86ea))) (q (q (w 0x1d12325cac10c96 0x1fe4325466f8b4a 0x192e22a80db0fa2 0x9e41de8387170d) (w 0x764109814308aa 0x21143eb87d1149e 0xc3a2f5c5eb0bd2 0x4ac5294677867a)) (q (w 0x5a609581688cff 0x28744e986290f8d 0xba2314c45504ea 0x76433f42e98982) (w 0x17142f180b68cff 0x178e1c38ac4816f 0x257a343c31d1385 0x16ec2a3468981be)))) (q (q (q (w 0x21aa34dc3ef0d17 0x1a7e2668299145a 0x10a6214838b0759 0x150a140c4cd0501) (w 0xeac24c46c58716 0x84c29784a88757 0x2d7425a44a9923a 0x11542f582ba8a5f)) (q (w 0x14cc25442bb81b6 0x138456844fd89fa 0x13f606d84fc8bd7 0xabc27e46d3828a) (w 0xbc455444fd828a 0x291429b8a0285e3 0x1b5626687e3106a 0x1460e5805102e1))) (q (q (w 0x102c3c584bd0f11 0x13f625f84fc8817 0x9fa269c4d3061d 0x32438546d9919a) (w 0x1d5e08f87248e5b 0x90e121852b0499 0x93614c83e90759 0x13c23e3cb5105f5)) (q (w 0x190a0d6c58b035a 0xd8c18744f18b8a 0x30c392436d86da 0x190e2718a8c8b8b) (w 0x2bc23e9c00f016d 0x3414947dd81ba 0x9523efc2e705c2 0x15c2ef8001070e))))) (q (q (q (q (w 0xaa41dc852e84ab 0xb9c0068254870f 0x956157885f05c2 0xbf2297c00f0261) (w 0x10a418742fd8532 0x200615789068fef 0x200e181803705f1 0x201606c82b90c11)) (q (w 0x29a2409c17b0605 0x15e452148178a7a 0x125e24b82068af3 0xf22410c3db13e9) (w 0x25421e8c38907a2 0x2644004482789ee 0x73425e87f09053 0xdac2848522905b))) (q (q (w 0x2b92284c1830612 0x173c107813f827e 0x18e43eb85690212 0x7d4096812b0fb2) (w 0x21140ec81f70142 0x4260e682870c76 0x4242a7813f1155 0x7dc31c87d70142)) (q (w 0x7640fa812d0256 0x734143863b108a 0x152c26189a68213 0x16d424a873b0936) (w 0x4a408487330e6a 0x1f6442281d903ea 0x18e43eb8aaf0c76 0x1d3c33081cd050e)))) (q (q (q (w 0x103c05b410980f2 0x103e2e5865f161a 0x148e39985bf0e6d 0x1cd63d585bf0f69) (w 0x18bc31182370c99 0x21b437181030286 0x764050810b1186 0x173c41b41038a96)) (q (w 0xfd419b831b020a 0x27cc2c688c3134e 0x7040e387f90dc6 0x7dc0e986190c46) (w 0x1edc081c54b0206 0x4160ec85b50b7e 0x1ea42d981030f59 0x4242918735020a))) (q (q (w 0x40e03c81d90cc2 0x1b8c2c6850d134d 0x74c30c86230ff2 0x4162a581d903ee) (w 0x17fa084c10b1185 0x287433d8b2f005a 0x1b8c36b862f0ff2 0x41405080af0212)) (q (w 0x1d8c3af854b0bea 0x1c9c3ae85b50b7e 0x198411781030ec2 0x19fc0fa410380f2) (w 0x4260ec862f0c46 0x1d420e0c9f50e91 0x1d040818275037e 0x130454d41038452))))))) (q (q (q (q (q (q (w 0x8de3ab810283a7 0x84a264c3190991 0x274054813f01a6 0x1040ae40d383b2) (w 0x2cea0aec4b30962 0x212a291c5ed10a6 0x265a2e7c12d051e 0x2c3a3464d8b62)) (q (w 0x1c9e11084b28cc3 0x1bd239ac4250911 0xc84187475f8242 0x66c4a447ab867a) (w 0x39c414419b8936 0xf641af82bd01d2 0x118439a40e788ca 0xaf614c84a081d3))) (q (q (w 0x2a4239ac4bb1575 0x262a3dac2530492 0x10451a48299572 0x95c0c948359616) (w 0x20f62a089f08327 0x90a411c0c91045 0x153c5a1484788aa 0x213e1288286909b)) (q (w 0x74e25e883303a5 0xf02419c1cd1561 0x18263e886090d9e 0xe161c284590f75) (w 0x1b6a178c1d905e1 0x3c2ff46cf88da 0x26e2007c02d0116 0xc6c20f45ff899a)))) (q (q (q (w 0x1176403845c883f 0x2bca36dc4371421 0x13143e248078146 0x246c4e547c58516) (w 0x12cc4fa86fa90a3 0x10cc411485d8eaa 0x217e5ba82d09047 0x1f12438c40d0ad1)) (q (w 0x6e428347c58836 0xec2451c4b50962 0x1a9c5c748ab87aa 0x2aca456c62b0c5e) (w 0xf9c1d648b980aa 0x1dfe0cc877e919b 0x27da46ac4e31209 0x156c36248eb88c2))) (q (q (w 0xe6c45287348d8b 0x21dc44d48a586fe 0x23be06283b090ef 0x21144f080b110b5) (w 0x118c525485b902a 0x16d42448a73091e 0x21443e648f587da 0x14cc1a3485186fe)) (q (w 0x7ee2ec81fb0a5a 0xd1e42287d9164d 0x209a2ecc5290ad1 0x51449548fd8592) (w 0x243614c8a30920f 0x21aa48ac4cf0931 0x7340b5490d921a 0x51415784a882d7))))) (q (q (q (q (w 0x213e0e6884e922f 0x22aa48dc3891155 0x22ae1c48021003a 0x21a248ec1830a0d) (w 0xb141e683fb0686 0xd241e443438712 0xd241e7491f8962 0x1544bc4921868a)) (q (w 0xf601e898c9257 0x13ca3b3c2c90ecd 0xe344c94933866e 0x19161998644926b) (w 0x8ee087823b0229 0x18ca149c3130525 0x1184515463386a2 0xd942df848492bb))) (q (q (w 0x23be14d88ee86cb 0x12724afc51f0605 0xf9c14c886b0a7a 0xe3405f83ae92c7) (w 0x25a624a89a2817f 0x1d4a033c0670605 0xc34224496b80fa 0x23c52d49798612)) (q (w 0x2afc40c83c092fb 0x2ac240cc0db0fa2 0x6f403e498184ea 0x264e2dc85909317) (w 0x12f459a88ad146d 0x51419d48ad828a 0x33219dc4bd04ea 0x1a9444a49978006)))) (q (q (q (w 0x22fc03a46a58c5e 0x90604c824080eb 0x163437886a50dd5 0x1a0e22a86828d4b) (w 0x2544259804110bd 0x5d244ac403092a 0x5d625884b30082 0x2441e584010a85)) (q (w 0x2542a1408f811e 0xebc1d883ff0686 0x23e24a8389011e 0x21a404ac4cf1375) (w 0x191c51082d28687 0x10061a5898a87ff 0x20d6585883505a1 0xd0419e87e10f9d))) (q (q (w 0xf541c483c8917f 0xa6429e889a9317 0x1a3a4cfc3e710d6 0x262c22147b98f72) (w 0x110e18f830d067a 0x2bea4c5cb8d0011 0x119c32647e98fd2 0x12be19284ae8c9b)) (q (w 0x16be27d846d0b5d 0x163a48cc28b1231 0xd3c23d41ad835a 0x12540aa434f88ae) (w 0xf3616783cc82ab 0xbf603082c105f9 0x27b2063c0c70fdd 0xc3a22bc9f9110e)))))) (q (q (q (q (q (w 0x1c4cb458f885e 0xb9c14982e4910f 0x230623588c08527 0x22424cbc55b0b45) (w 0x15542d38a510376 0x274422b89868377 0xeba4d1c38907aa 0x125409949ab952e)) (q (w 0x6c19382a68267 0x1d865b287608037 0x5ec25a82ef1431 0x2d620bbc49502ee) (w 0x5f6259817d0a32 0x116c561831b0c69 0x266c2c685670ad2 0x188c3fc86e3151a))) (q (q (w 0x220a4d9c54b0c32 0x67c10348838726 0x1e724dbc1370936 0x270e38c87310236) (w 0x2bfa498c931126d 0xe3c45e4937859e 0x15841868506917b 0x10ee21d8582938b)) (q (w 0x27263ad8a250f41 0x13fe27f86c5061d 0x1b163ac800b0eb5 0x15ea4e9c6610e89) (w 0x6ec2bf8323121e 0x135c2aa85a10b36 0x127c487843a8af7 0x15ec25c82cf072a)))) (q (q (q (w 0x276c111827f0266 0x15540ad8225092a 0x135c4dc413389ae 0x243c0cc88f68877) (w 0x89424a843b08e6 0x4ce187813303ce 0x56c099803f0ea9 0x150c2cf82228267)) (q (w 0x1d7451187a88877 0xbb4058823e893f 0x8fe4df80088163 0x1cc225cc8690931) (w 0x1e443b487a305da 0x1c4409086f685db 0x1d1446f837f1096 0xa2409482ed0af7))) (q (q (w 0x66c0c8807f0fca 0x136c23e84990936 0x79c10b81890b4e 0x3d421d81d70a76) (w 0x89c4d28395019e 0x89424a83e50b6a 0xb3c099830f02b6 0x8fc01d803f006e)) (q (w 0x278c4dd407f8012 0x89c43481339432 0xb3c112807f07e6 0x8a4004823f058e) (w 0x4ce112813280ff 0x270a10bc1250f25 0xa2407f87db0af6 0x75c094890f0106))))) (q (q (q (q (w 0x2a1424d8191115e 0x151c4d289f50b2a 0x8940678395092a 0x4cc1938325063a) (w 0xdc167807f061e 0x33e11480090076 0x20f41d6843d110d 0x136c4dd41338a82)) (q (w 0x21a4099822304fe 0xc3c0ad8225019e 0x8a4004803f00fe 0x10ac443403f844e) (w 0x1fe1c583b1075a 0x33e19583271375 0x1ed2099c8890df5 0x2bac3778287165e))) (q (q (w 0x1a0433c88b30c7e 0x103432d41d78a96 0x19c09d423f8702 0x26ec33185fe80cf) (w 0x208c39f42ed899a 0x8440a78212864f 0xa1c0c58566829f 0x8cc1cf418b84a6)) (q (w 0x36c05c82148467 0xe3c47540b986fe 0x10ee1f38a1a8657 0x247a29dc46d117d) (w 0x12fc400457b8592 0x166e25d88d48aff 0x2c219fc33f0885 0x125442e40b184b2)))) (q (q (q (w 0x167e25f892a8887 0x26b22d0c4bf122d 0x2cc2e745ff93d6 0xae01582688b9f) (w 0x22404081b100f9 0x196e506898a8363 0xe644b285d7068d 0xe6612887d90512)) (q (w 0x6411d81990229 0x2854550823a822b 0x175e005874e8333 0x1d3a331c2970129) (w 0x18de1bf800b0c6e 0x2c0c35c8afd0359 0x15341fa8568835b 0x152c0c589708d73))) (q (q (w 0x1f64378863f0826 0x1c03846f78dd2 0xa7424e4711800a 0x1e8e07280088ed3) (w 0x1e1a3dac4951035 0x258c3ce87a709fa 0xa94065891b1432 0xb3441347db8272)) (q (w 0x24187889b0fcb 0xec449a83290716 0xc3a400c495076a 0x1f9624a89150fca) (w 0xef240dc0bd1425 0x191606d89cb0c8a 0x12e02580ab01e5 0x14b4105818b027d)))))))))) (q (q (q (q (q (w 0xb4a09fc1e103be 0x121450783c906d2 0x8520f0c5390612 0x4fe13a8211027e) (w 0x100a105c53b0919 0x1bb43f4448d8b6a 0x9d435586a70c5e 0x208e19489ba8fd3)) (q (w 0x209e25984e115f5 0x195241ec50111a5 0x1f9c45c484b840a 0x15fa3f3c37f0d1e) (w 0xa4a42ec37f1226 0xb44451429389e2 0x222625e892289e3 0x250a45cc43313b1))) (q (q (w 0x2d2245fc38b0846 0x228c4c683090006 0xb444c648d5892a 0x36c22a88ac91bf) (w 0x16cc27a8074915b 0xe041c181a880eb 0x18ca1c1c3a3073a 0x41c482439d8702)) (q (w 0x139c0a084a6820f 0x23ae22a87ea894f 0x1f5c3e889390421 0x1fac0eb83be8423) (w 0x28620ebc0db06fe 0x4f409487550b8e 0x223c302816f1596 0xc8425043bf80aa)))) (q (q (q (w 0xa5c42182f902f6 0x28c400a88808b8f 0x20444a649058a7a 0x20462d085310a66) (w 0x243e55588bb1319 0x226c0ce832100cd 0xe6a033ca191376 0x17221cdc41306fe)) (q (w 0x20d22e4c6970a56 0x25c2a148358b12 0x2a2456140978132 0x152c37486f70fb2) (w 0x234c45746b18d62 0x3042be46f78312 0x11ec18a85648afb 0xc344cb4315882e))) (q (q (w 0x12643d582fe9227 0xc5e18b88ec8f57 0x169a476c4951369 0x10543cc49158ab6) (w 0x246e07283cc922f 0x1d3a48fc8bf061d 0x7451746618cc2 0xf9c14c886b1102)) (q (w 0x13d627a89689103 0xa42491c3ed0e91 0x11ac51542918632 0x179e21785e68633) (w 0xbe2373c62f0dcd 0x57c43d492b8582 0x2574187415f82b6 0x39e1ec80e70ede))))) (q (q (w 0x179a1b9c46106e5 0x106439743e387c6 0x4c00445e78826 0x24e6056879490f7) (w 0x286424d829f09bd 0x203c0fe4943892a 0x4ec4a1480f934e 0x126c0cf857492c7)) (q (w 0x20044dd419f8f86 0x195414c8b89040a 0xf41e64575892a 0x60c4a443cd859e) (w 0xbb436a46558a0e 0x14960ba852485db 0x3e1c02116c5 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242866692),(5,16979255381),(7,30829305680793253288534037),(12,98967322140813),(13,116561655931021),(15,954875284611965077),(17,59243416400319521383055493),(20,103374594950219900188172295),(21,633902377990588220569183223964),(23,279807698175818439868155240473),(24,125732122554547016065908743),(25,999917878961578119),(28,792725353370058887),(30,8523413684433464918167),(31,631419243545334952107684544644),(34,38387564205347329960124464),(37,10330559509787341668357),(40,732933046185504256289761730596),(41,99136086609449551411879953),(45,689131017068421252),(50,7969930299079092478085),(51,41875550217526336825924354422754050201),(58,1148550411634327649),(59,71334740861516989099909265),(60,1253428),(63,66196658576715274691739783),(70,38388006895679902000422967),(71,69823546729544850930294916),(74,132506654974148),(75,75566202618122520841584795),(76,117661972979867),(83,103669226418631032005124134),(88,68725181423645),(90,257519336601526065335468851208),(91,25388475337673277540712452),(92,26297272838396777641328665),(95,990910679572979859),(99,117108525670534),(103,15503827085),(105,8052884153005523859052699559600149),(112,255041944849045820856086970372),(115,8302003219252859297924),(116,9445872500154771898583),(117,6715430092779323318406),(122,140203236188335),(123,127006949040254),(129,1157563653169553504),(130,314474553079592963810383011860),(131,487303126885849985666127102890798314111020),(132,71946229990064425484256049839284043780),(136,124258572869796),(138,76170444013854373186871444),(153,76776087835077566113988807),(159,7708108024709214460584566936748036),(164,1396172513025081391),(165,3800421137435417001991),(166,17531416839961858464342022),(167,767611684168060962188527058950),(169,76171182090802696644034728),(170,127008022798471),(174,8781690634856698331304),(175,325348328616310978717194452563250864324740),(177,130868507639794965915516969),(180,89462466222551896017911816),(181,10920981455021548027940),(182,762589200042650528713487319046),(186,1071983720075280561),(187,127007083274377),(190,42706561118663945064181780216429183112),(192,216057927548972),(197,14020966716627682312237),(200,1062973768954421416),(201,11363757328498919055401),(204,76171182140351088638009492),(205,1062973768954347661),(207,1017908634078888084),(209,619038331847659695132846284983),(210,14094753694022032130095),(212,27203967239142594794635270),(213,7261830578286269596025549368918039),(214,1010274529158620955365293539404),(215,10957834394281592782856),(216,7674773355910401163398),(217,127005875380399),(218,9371959420870940672028),(221,1153061709319749852),(223,17249067104),(224,17114529888),(229,131951059410985),(231,4169450589554852831249),(233,2292184663154700393794777030926374),(234,72543223797123918272233608),(235,21104030014086742092485269393204707353),(240,5192918373956085552022920585994445),(248,591805162583386717836973244549),(249,26297162171439285639913479),(252,1139534415213011077),(253,37782326446705681499455508),(261,77380661308245835498840271),(262,9408924968812025708689),(264,15237402456538739040278),(267,123159530078233),(281,25692699239116721896062996),(282,132506252460233),(283,141304156881049),(284,7748766872050630666602952947908646),(285,76170444013856571673182348),(287,15385147559110341468186),(288,1017931177758515355),(289,4685981958111276752969),(294,990909030104375449),(298,3992298951315386838975187211220002973461708816),(302,6896328775943940990410314177626116),(303,139100905971886),(306,16980385993),(307,224857711657009),(308,138551150149788),(309,972895731307806868),(318,314474553079800153585719427120),(319,140200551833772),(320,9335137995813507465384),(321,626465972009548977187404972164),(328,4132561604457372418052),(329,6652887866916055009955721760522244),(330,1253430),(336,17181614233),(349,2576106206328213556594696803000340),(350,129756667912356),(351,1085494518957596873),(354,8523395679932774531204),(357,8191327264457945718919),(366,391859900516835353),(372,99136086532888357612363801),(374,77380587593332082232328360),(376,26296424243129542303227924),(379,9335137995814312771752),(382,7859249837935705792647),(387,224306412503116),(394,114860939934234693262360653),(395,1711436586065436741),(396,1148538315999994006),(403,1013428127953821748),(405,1013430327178879111),(406,1835033),(408,13577312602189103489072),(410,222652312633348),(412,1040442028197036164),(413,4685981958111276490793),(415,9298167940976609992911),(417,8892371094902989766861),(419,15385147558008749203492),(423,12987079838376689000521),(429,77380661434356521609183406),(430,33853465129440271045066768),(434,8892344075504718643407),(435,123709689569425),(438,119860794826897),(440,1013429776953229457),(441,77380144799410672321093833),(449,102762089251001896586608646),(450,12618144960200965808201),(451,767592648161374726387134816306),(460,15385147554161062486037),(461,12544348973408069525572),(462,2515298594319336776512000026550300),(469,1062973771706212565),(473,1153060607123431581),(479,127247965378616271093178393),(482,562997787881807901),(486,571996610428615742775113351303),(488,1013431976379195590),(489,1085485721992159433),(491,1139528917520195737),(495,7933005259342915731601),(497,1013427027905683604),(507,98966247743509),(508,1482776),(511,631418941461512557183219908808),(512,16040190086),(513,17181712585),(514,1835160),(517,1080990367828746281),(519,2535531480880623379406947543465988),(520,9445872508950931685533),(526,1013428673615740952),(527,32946770778245046251143196),(528,1387155418165714973),(532,1139531116745236676),(534,11400551742402673942569),(541,117111948648646),(544,1153060609606656157),(545,8855477610604062425254),(547,1135030266232471708),(550,4132561606655657492524),(555,999917329071644804),(558,3542202753600629358668),(564,9445881507353825239241),(567,139653010940118),(569,140204712763580),(582,17114603721),(585,27381252195),(587,8744644003431160627348),(591,911196412728114770315634802768),(595,108203030288100962167283753),(596,257522661221262924919569956886),(598,89464347903039054343880729),(599,1153060609606656197),(603,71939609626716073085943942),(604,1062973771504853198),(612,1639371844329447468),(613,4575283472122610548780),(617,1139543212782469326),(618,85772108308508),(620,10470228065),(629,1153045214430625945),(632,628946084029563750630406291590),(634,140203907670142),(638,3800421132487614603289),(639,77077839584555616085573810),(642,127007083323527),(644,76775681912113108325081253),(649,860291444757594268),(657,15827698275141298602004),(658,77380144857963515260567734),(659,794678),(663,1315075283132653589),(666,9445872497403442348204),(669,9445881502405955821775),(681,210015244632123),(686,1179745),(696,1396185707164614694),(698,9298199463425088233653),(700,9482765988849933254824),(701,8523413694331284504783),(702,7969700589106730508421),(703,99135717629532080812924953),(708,17114652879),(711,1013431426824708302),(712,17181614281),(713,140204712829129),(715,1157563659545469103),(717,108203546837467422681391177),(719,89464311009554755215458329),(720,31133049917338539434254358),(721,77380661420845722727334094),(722,16980386005),(727,1148557009375387855),(734,1139543211976859805),(737,2804229396311381688324),(738,117108257234972),(739,972890232944378025),(740,1589839394113216572),(741,218254266122244),(742,4612100396326377136148),(743,25692699261630871540932613),(744,16979787863),(745,100613703049240),(746,15385147558008749203476),(747,8322211925),(748,1711436584522055740),(749,34156139369251541321482288),(750,89464679944432381115809817),(752,3350793),(753,1540282755446136851),(754,1153060606586691772),(755,954848891298914397),(757,886468440103921425847780302921),(758,3514649),(759,3547417),(760,3219739),(761,3318043),(762,4686036006804967055413),(763,3219749),(764,3252517),(766,3252519),(767,569517707998579934007317938324),(770,3449129),(771,3481897),(772,8377269068686498840691419730460694),(773,3547433),(774,126035017979635242799349786),(775,549710667369995835210221011076),(776,217707194990636),(777,222105442885678),(778,224854020571180),(781,124826276857169123925016614),(782,626465972009548977187404972179),(785,3547445),(786,1017934476562047109),(788,4685909891718528278550),(791,3547447),(792,4649011904371877331020),(793,307043285439372167850207289372),(794,222657145061452),(795,47834460495901),(799,3547457),(800,3252549),(801,14093884491596093415511),(802,56826565848440230270574403359164538886),(803,1148538315999994054),(805,124830113842983000930181145),(806,77078356133924276428005582),(809,111527244142544980015390745),(810,628946084324756698403102425256),(811,257515709381291302889053274120),(813,127007083274386),(814,127007888580741),(815,217709342736460),(816,14362312789),(817,132506654974153),(818,762589200042650530362150666244),(819,762589200042650530363560067078),(820,1139534415614607388),(822,8302007721202883371144),(823,16980385876),(825,1085491219550249096),(827,119860794851527),(829,1396185707164639270),(831,51509349549918677013035279974718914564),(833,38388006895679900456771609),(834,1148541615004664012),(835,131406270963909),(836,11437373169107428777991),(837,16980386008),(838,123709890871453),(839,12618036865013211799574),(841,119998505593084561550655492),(844,314474553079809160784370073648),(845,16980385945),(846,8818336396984582242440),(847,9335137987568781041812),(848,15237506058024618049606),(850,314473646274736963220564008998),(851,3481959),(854,1072074209863995599088341123078),(856,8195041780333374415804656687685708),(857,33854018585810625662386222),(859,15384967400829514850324),(860,1711436584253612092),(864,3481969),(865,31131979875570177766735876),(866,1139528367697362984),(868,1860053722890649650),(869,591805162583386717836973244550),(870,1130522268155822230),(871,140202699579596),(872,9335065929974743187604),(873,31435871731111196889522201),(874,1153060609002799272),(876,77380661380312225092722871),(877,8302034751047589240989),(882,3137845),(883,1950104272545177622),(891,9408857406568660320428),(893,1144046262788087982),(898,1080961229026295973),(904,900812294652584073),(915,1071983720075288727),(916,14130701413602044952646),(918,7859128210505706209304),(922,99136086636478846428848196),(937,7674552683927042113669),(938,15503769766),(939,1278049),(943,1179673),(944,138546786926616),(946,12618036865012607426579),(947,8523409190731657134287),(948,124258304163973),(949,1013430327178879174),(950,8855247886883912065045),(951,118209782145156),(952,128453054316015210472013865),(959,990887036851560596),(977,968358042658816132),(978,945824577910272770929064509484),(981,68312352561535117703020680),(986,127008023060646),(988,7261949420530040942993994124935190),(989,12618036868861838114889),(990,12618036870511105556559),(991,1720444885033271358),(992,1540282755446382614),(993,72846082621492610465308837),(994,114860497212371975625351241),(995,539807146797449369332682391687),(996,110511187443849),(997,11363577188362718978073),(998,11363577188362450542617),(999,9408812373322977894598),(1000,3383639),(1001,25388807397082652290990086),(1002,255044061059611549399232200712),(1003,3383607),(1004,3416445),(1005,554661519578065228371908173849),(1006,1787976884513071108),(1007,812186592599899358982828531782),(1008,1153061708313116883),(1009,1153060609606951132),(1010,1085494518420635783),(1011,255041945365640239257001074710),(1012,1616862092596797462),(1013,4686035996358532849689),(1014,314473646385412919117069566022),(1015,959353042293014660),(1016,279807698323500495343442247728),(1017,1130524467246309524),(1018,140204713017564),(1019,9335025395928359600324),(1020,3383679),(1021,1013428127551529110),(1022,7969952822025367494789),(1023,119302649348120),(1025,972891882211803271),(1026,124825649627337670323806215),(1027,1787975784867209222),(1028,140204712886460),(1029,279805582297442758076450619465),(1030,17114833112),(1031,37783433354932895502073876),(1032,257522661221276443965124845590),(1033,7969930299079092674725),(1034,3416405),(1035,1040447525889581191),(1036,124830114288837714772418585),(1037,990910679572783251),(1038,3514721),(1039,3449173),(1040,17114603735),(1041,127008425746628),(1042,1139528917520589001),(1043,115460939186863923771949111),(1044,122103721638091862309175318),(1045,3137857),(1046,34156213174254881468891177),(1047,1153054010859290825),(1048,130857387352239),(1049,38388006967746290587762729),(1050,1148550411634524360),(1051,3320765255823988736044),(1052,117110136283270),(1053,38387195238940657773371433),(1054,1148555909729673388),(1055,9335025395928627650708),(1056,121510330744989),(1057,972890232944377992),(1058,3416373),(1059,4685981958111478079561),(1060,228702579818544),(1061,1040448625401307285),(1062,4612240023311276949550),(1063,11806479219254102499369),(1064,26297272838395678129823769),(1065,3514709),(1066,3383655),(1067,9335052421375286984858),(1068,139103053660317),(1069,1878047778421514269),(1070,255041945365640247503338283028),(1071,77379554481079015668506758),(1072,118207768879236),(1073,1715904446934171668),(1074,1391681012522254396),(1075,37783433282875301464145940),(1076,119861063303365),(1077,972894631594893460),(1078,38388006873147058443141158),(1079,1783478785128718412),(1080,14020088513048997437500),(1081,972891882211803145),(1082,31133234447846165530722324),(1083,1135039062661013700),(1084,8855455092055700259016),(1085,81923415285894),(1086,1139543211104600252),(1087,1337602078235050020),(1088,8338887703499558518952),(1089,1017933924859789459),(1090,1400688211777126460),(1091,810733705035423879),(1092,111225861386506744732450857),(1093,3449175),(1094,1724930340168548422),(1095,3449161),(1096,1153061709319880926),(1097,38387896201690914952200230),(1098,9445804949459298910422),(1099,27204041057644087159070738),(1100,2324537475457372700676),(1101,1135039062660972740),(1102,9298240001319292731525),(1103,1387141674270367780),(1104,178676679950412),(1105,9372026980363782439110),(1106,279805582112943788293202976836),(1107,139103389196489),(1108,139103389196452),(1109,118211795525765),(1110,314470925933356879279032705049),(1111,1126024165750956215),(1112,3121495),(1113,3514711),(1114,2810167),(1115,1265559329550417942),(1116,8302007727800288780421),(1117,127008760733831),(1118,1139534965237276850),(1119,123709756711113),(1120,9408979018604690989262),(1121,1711437685778513980),(1122,11363757346091440709657),(1123,1040455773837779079),(1124,1540282755446382662),(1125,1245281),(1126,990909030104375492),(1127,17181630677),(1128,17181630548),(1129,140204578291884),(1130,5152356033651396646854040734843048),(1131,28412966809694825110355993),(1132,1711436586065731629),(1133,14020088513050473570349),(1134,34155733401264832295256072),(1135,571996610354788228586070671494),(1136,3121493),(1137,114860497212360430753120276),(1138,8523368653936024158343),(1139,1499188),(1140,1017933926738911410),(1141,4686035998007800291353),(1142,132506654777517),(1143,7969952822025367265413),(1144,4132561614353581309996),(1145,1531305793096949828),(1146,140202833838281),(1147,9408879933363091505321),(1148,99136086609449551411879944),(1149,1711498158918287452),(1150,132506655056079),(1151,563000536660877337),(1152,563003285439946777),(1153,99136086640987943144570948),(1154,64383085325809398305849481),(1155,11437445226701668032534),(1156,15385147558010427047996),(1157,141304357945456),(1158,65289853477487868126593156),(1159,571996610354788228586070671497),(1160,1391682107537244198),(1161,9445881515601102094555),(1162,1153061707239350462),(1163,9298113844446847803421),(1164,12544222866021097775177),(1165,8523368657784918974599),(1166,1144046262788145325),(1167,1013427027972817097),(1168,1076479072627450006),(1169,14564270176),(1170,1153061709319880894),(1171,117651435364375),(1172,6715317457704702353462),(1173,7969930302377963323527),(1174,972894631594008597),(1175,139103053717710),(1176,1017930625921990790),(1177,13503584177088541483054),(1178,972894630655205523),(1179,1040455773166428295),(1180,8486457093106046279701),(1181,108312969494662),(1182,132506319429833),(1183,990910679572709509),(1184,972894631460675720),(1185,9298240004068071538852),(1186,1126024165750923431),(1187,1126024165952250003),(1188,1062973768954380456),(1189,1153045214430691423),(1190,108202698242201285109932073),(1191,1040449724912943272),(1192,15973802182),(1193,1720444885033402430),(1194,93701196901639459355156502),(1195,309519165997544756919897989124),(1196,65289669037080275546341511),(1197,9335025395928627847325),(1198,1013430327178879126),(1199,77682376308355324911845512),(1200,1711436584052031547),(1201,623994323872363664041674342532),(1202,1711436585126035509),(1203,1396220891536703526),(1205,515045322442602434675325583493),(1206,1071983720075550921),(1207,99135754491495030974652441),(1209,222105241526313),(1210,1085494518957400239),(1211,1531274456948449348),(1212,1135030266232430748),(1213,139105066926284),(1214,968391031363133587),(1215,132505782591689),(1216,38388006967746290453504048),(1217,2941239),(1218,1535794549719973938),(1219,120960709206164),(1220,981902929958609095),(1222,8523413684433464918150),(1223,594278926672802243065335120008),(1224,972891882211819653),(1225,139104395894985),(1226,1080995317645164735),(1228,1144052860663341242),(1229,1720444885033402462),(1230,17114734808),(1231,9298239994171863146644),(1232,1144046262788169902),(1233,122060556394709),(1234,140203706343650),(1235,1711436586065690677),(1236,1076486768202145926),(1237,8117526774611486359576),(1239,8486475169636828758163),(1240,13208377720165357969481),(1241,93394205601235258371964972),(1242,132506319233197),(1243,1017913033534840980),(1244,15839584420),(1245,15839584452),(1246,972895731307823254),(1247,127006882062471),(1248,15973802081),(1250,76776087835077566113726638),(1251,120960709206217),(1252,732933046702085125956226564104),(1253,12617964804669589348377),(1254,137454457340082),(1255,1387141674270367764),(1256,990910679573217413),(1257,16980295892),(1260,8117540287063193264261),(1262,1148544913740783817),(1263,9445881516150522241214),(1264,1387155418031472669),(1266,8523368657784315347080),(1267,9335178530960543547549),(1270,122060220833942),(1272,972894631594926228),(1273,1720444885033271351),(1274,17114603736),(1276,122060220833927),(1277,76775645023140106882039943),(1278,16175079640),(1279,16175079639),(1280,139104396001444),(1282,1950128461331185702),(1283,1616862088905768998),(1284,14093884498192760496183),(1285,8892303534860459868296),(1287,1130525566757953671),(1290,138554573168781),(1291,972894630990479507),(1292,15503753380),(1294,1396185707164639254),(1295,11437553330685045284889),(1297,13577312605488242360361),(1299,1153060609606950973),(1300,10846928735012546469897),(1303,1017921280006226052),(1304,950367285595668612),(1305,117111478493331),(1308,6287802009404685512048074960191492),(1309,4686035998005652791334),(1310,1144046262788145329),(1311,517280375533267470266346813816649917022214),(1312,17181712597),(1314,1139543211641307304),(1315,1842018980395655174),(1316,15385147560759206117436),(1318,123709689569481),(1322,15385147558008279416877),(1323,131957436235919),(1324,139103388999853),(1325,118211795820692),(1326,130857387614409),(1327,1400689311288770615),(1328,14093884498193632993367),(1329,12544348973408069525524),(1330,959382182840967316),(1333,8744729581171271827592),(1334,140203907670242),(1335,1139548159779242141),(1337,1153045214430691535),(1339,1945624866401779772),(1340,9445881507354093748439),(1341,1139534415213011092),(1342,31133160660864922755940356),(1344,1396163716931960851),(1345,15385147574503101579341),(1346,9482775003198496850098),(1347,140204713033950),(1349,4685743240939995267094),(1352,38386900045993434027507756),(1354,16980517080),(1356,108202698242201285311119367),(1357,111225344864159682557190192),(1361,103915929854108),(1362,83568722632727),(1363,990909029500002437),(1366,130857387704455),(1367,11437445230550093045801),(1368,38388006967746290587762736),(1371,37783101318059662709833774),(1372,222105577119788),(1374,6247205010708643570906818345869332),(1377,222109872152620),(1379,1013429226996031622),(1381,89464347903039054343864345),(1386,15384967400829514850329),(1388,1387177408666705956),(1389,1396149973305188390),(1393,8302034753247350694033),(1395,14093884498193834369118),(1396,13577312605488242360365),(1397,15385147574503235821645),(1398,990910679572783237),(1399,13208422760010325221414),(1402,10330568516986596392967),(1403,1012738319093439253095324467204),(1404,10330361342607443001351),(1405,1720444884832075831),(1408,1387137825308483604),(1410,89464532510089730620424200),(1414,1783494178157273166),(1418,108202919607636518030991401),(1420,9335070422577039343748),(1421,13577312604388730732585),(1424,990878239617548349),(1425,132506319167657),(1427,114859316620739711664037924),(1429,9445872513898734067886),(1430,111225344837137533896097839),(1431,14093884496544566591535),(1432,11363685274753373192237),(1433,1000371018179327176932072497205),(1435,8892371099299224060073),(1438,11474266673745844420628),(1440,1873531533537984534),(1443,309519165997544758569232449582),(1444,76171182090807096301387908),(1445,1384500),(1446,132504910110884),(1449,69521204585161854402232454),(1451,1384472),(1453,75566387103578757971460242),(1455,37782363340203724858834988),(1459,1085491219885859022),(1464,1153045214564843673),(1467,17181515929),(1470,15503769639),(1471,15502729255),(1472,314465485176818752197870370822),(1476,124258304303237),(1478,127007083274373),(1484,77380144848953566018568360),(1487,123155772080153),(1489,38387195238940657974698025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2608010,get4 s2608010 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2608010 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9c24d81391291 0xb44184889b09be 0x12cc258818302b2 0x1f2a400c49502ba) (w 0x220c1874247848e 0x220e1f5870c8f97 0x189444e82a51045 0x251c0048823892a)) (q (w 0xe64484489d892a 0x251e1c989cc8733 0x15142d3455b8ab6 0x1bdc469827f0786) (w 0xdea1e1c49501ea 0x3d437b437b8682 0x25c61ee89e492d3 0x24824c5c5d10e8d))) (q (q (w 0xa0443e49978442 0x2732140c225044e 0x24dc49d81e90722 0x73c3c141e9892a) (w 0x1bf63ac87970dfa 0x4ec184800309e1 0x26ec50c889b033a 0xefc36e44f1892a)) (q (w 0x26b60e689a70982 0x26b4565852d10fd 0x1cfc2608251039a 0x203e2a5880e90ff) (w 0x1e5c3db876d04a2 0x2b4407476d8e7e 0x1e0c3c789ad84a2 0x21fe39f874f10fe)))) (q (q (q (w 0x1b8c30581d500a1 0x174c2a584c10ace 0x6443f87230e2a 0x1db424a889b0642) (w 0x22ac00a89710e9e 0x2864094819d0276 0x89411489bb0986 0x1d644d6876280a3)) (q (w 0x8a43a780510e1e 0x22ac09484c30e7e 0x8944dd819d0276 0xf6c07440519432) (w 0x48438040e98b76 0x1c6c43c80830ba7 0x6cc41881bd01d2 0x155c1c788af0312))) (q (q (w 0x8a424a84d7061e 0x4ec00a89710032 0x286411289bb033a 0xf1c11140e98592) (w 0x1bdc13f80f70a82 0x3a4028858701ea 0x26ec50c819d092a 0x166411083ce80a3)) (q (w 0x12c425a83c30a8e 0x174c38d40e9892a 0xd2c041899707b6 0x1c1407488a31342) (w 0x14425a84b102ae 0x640ce813b002a 0x89424a89bb1432 0x60c0a940518452))))) (q (q (q (q (w 0xc3c54288bd0df6 0x8843aa82c9078e 0x89424a85470436 0x3de1ed874881d3) (w 0xa8c07b80e90e4d 0x3a602884950ede 0x6ce45e895d0b81 0x11c20dec2a3061d)) (q (w 0x25240c285610b76 0xb141c883250a86 0x21a40de8009054e 0x24dc2a382190366) (w 0x25b40748051044a 0x12c416489a50966 0x6bc2ee41b3892a 0x1e1c0e680550982))) (q (q (w 0xf6c3ae87a90e36 0x12c409e82a90366 0x8a424a896d0966 0x127a0d7c0510512) (w 0xe8c12883810c66 0x205442d86b7073e 0x1d7426080ad0ca2 0x9441ce41b38f52)) (q (w 0x205435b839f0746 0x4f42ee81190c06 0xba417282a9096a 0x13041df86bf0366) (w 0x1e1c0e680ad00aa 0x1d743d4871b0f26 0x12541ed83dd07aa 0x1b342ca86fa8367)))) (q (q (q (w 0x126c4a481e90306 0x7a62a38225092a 0x54c45181830df5 0xc943a485bb13ea) (w 0x6cc2a3892103d2 0xa2407481af09c2 0x1cfc24a822900a2 0x1463a08527044a)) (q (w 0x2165a4808502bd 0x22742a18395000a 0x26fc10c830d0696 0x110c28389a1138a) (w 0x60c0c281970df6 0x12542dd8a1502a6 0x3a62a382250452 0x57e3ce85d10b81))) (q (q (w 0x212074c32501d1 0x26fc184834b113a 0x110c28389a1138a 0x840c181850df6) (w 0x64424d89490336 0x12540af85bb01d2 0x21611282290a8e 0x130c074c52d134d)) (q (w 0x188c370849b03ee 0x8cc33a88530252 0x944056837f073e 0x151c0df808482bf) (w 0xc0c4b484f0810b 0x208c1858321072a 0x5400284951136 0x8944dd819d0276)))))) (q (q (q (q (q (w 0x16ec3ce41af9432 0x57c3a241b38ba2 0x1cfc24a82990e1a 0x145a441e98512) (w 0x15842a1889d072a 0xc241868153030a 0x1d3c3a381e905a2 0x12c44d2815b0432)) (q (w 0x6cc0d780850966 0x89424a82290a8e 0xe542b08944810b 0xa9c0a98005030a) (w 0x2b1c2788309061a 0x12c411283e507da 0x1d2424a84b302b6 0xd14563415b810a))) (q (q (w 0xe5410c89cc835f 0x2d240c28005138a 0x55c184830d02a6 0x89424a84b51146) (w 0x54a0f4c3ed07ca 0x1bec0c18949064a 0x12541f684f103d2 0x75438041e9844a)) (q (w 0xc84278812105ea 0x25240a98a15064a 0x86e24a86fb0306 0x27143c983a50a85) (w 0x54c144818502be 0x55c10c83091136 0x1c6c10d84b51146 0x21424a815b03d2)))) (q (q (q (w 0x55e112873f0e9e 0xc5a4830b007d 0x26942c481af000e 0xfe1f683e5092a) (w 0x122a0adc4631229 0x136c24c8323063a 0x57e2da85a711a6 0x1d7c3a283c50e15)) (q (w 0x1c440498081021e 0x150c03e8099072a 0x57c23f847d0b3a 0x8740ad830f019e) (w 0xfc25a89bf0432 0x1d241f283ed0b6a 0x55c2c489a501ea 0x1d3c0288085092a))) (q (q (w 0x1d04112873f0a4e 0x27245bf82e4807f 0x15456a86030ca2 0x1f63d0875b0982) (w 0x8a4028803f0e8d 0x2c3ce403f8e82 0x156407f40938e8a 0x29bc00281130aae)) (q (w 0x1cc400f82a70872 0x1f4122824f0bca 0x1e143c882890036 0x10e459081fc80fb) (w 0x4643018731108a 0x4a400c801d02e2 0x130403e8a191632 0x1e443c280ad00aa))))) (q (q (q (q (w 0x1e740e683e507da 0x6cc3d0875b0e32 0x21401f82290ba2 0x89439f849500a2) (w 0xa0201fc7410a4e 0x2a5436a82f70756 0x89424a85b9099a 0x1f61f2874880a3)) (q (w 0x1d443a283f7101d 0x68a042c73f04a2 0xfbc04240998abe 0x286426181290e92) (w 0x125453682251376 0x21603e80510e9e 0x3d624d87c31731 0xf6c240851b1129))) (q (q (w 0x87404c40ff8b7e 0x9a41a484b5061e 0x8ec245889510be 0x1440018225092a) (w 0x133c153801f0036 0x3d4268818901fe 0xfb44ba82250b7e 0x273204cc49507b6)) (q (w 0x43207fc55f07fa 0xe5422588af047a 0x14120809901fe 0x62400f82a703ce) (w 0x6c07a84d1099e 0x8941f683db0b7e 0x1d24028849512ea 0x1d22002c08500fa)))) (q (q (q (w 0x1d0401f800513fa 0x163a082270a4e 0xf200fc81b0011 0x11943b383cf0a7a) (w 0x94c30a403f8592 0x21607481f680a3 0x266397800b0e61 0x17b4322802901e5)) (q (w 0x106c20687d70fa2 0x1f3447f86190c42 0x9441bf80db015a 0x2682014c00b0e9e) (w 0x6e401a83010a3a 0x141048755131a 0x298c3a74035892a 0xa9c51740e98016))) (q (q (w 0x4364ff87ac81eb 0x2a9c1da80cb0461 0x3e42be805a821f 0x3e6230886880b7) (w 0x55e1c483d50759 0xf020adc251139d 0x209a0afc0df0562 0x21b436b813d0ff2)) (q (w 0x4120d1c54b1186 0xe642e641af84ea 0x22520d9c41304a2 0x1410485250902) (w 0xd20dcc547092a 0x14104815d0df6 0x23c20f3c547092a 0x5720bfc6b302fe))))))) (q (q (q (q (q (q (w 0x1d420f4c1830a0e 0x27d210cc00504ea 0x8643a4821b87de 0x7640b142198e1a) (w 0xc6c19b817e82c7 0x159c4f9858d07ea 0x58c37186f11186 0x1d420bfc2510a96)) (q (w 0x128c0bf821d93ea 0x1a6c3a783ef000a 0x1cf438682190e92 0x1e8c162422196ae) (w 0x1c3411080788447 0x13a40a18a3e8443 0x21144f98afb0cf6 0x1b8c378808b0fae))) (q (q (w 0x58c54586390c76 0x7642a581cd109e 0x40a045c251020a 0x12542a3849b022a) (w 0x269c2b484c30812 0x1cfc128854b07de 0x3a08ac74f045a 0x287433d81f5165e)) (q (w 0x1b5c31786230ff2 0x26c04581150dc6 0x1cfc0ec8251020a 0x14251854b045a) (w 0x1d2434d874f0442 0x3e5ab870d0432 0x123c539846306e1 0x3c10e408b8912)))) (q (q (q (w 0x3e386874907de 0x274405d891b0011 0x19a05dc389130e 0x7b2033c495045a) (w 0x38c1624115830a 0x136c0c841438446 0x26aa044c1d50112 0xe2420484190e5a)) (q (w 0x8244a742198e32 0xf9c2ba421d800a 0x6460cb81908443 0x28520cbc27502fd) (w 0x151c116819b0a32 0x13fa0cdc49507e2 0x14642e08963022a 0x126c153822d0542))) (q (q (w 0x2d5c00282091432 0x3c4e0849508ea 0x1fe45044115800e 0x9440fa87510c32) (w 0x1cfc07a84ff03b2 0x8240c2813703da 0x270424a8b57000a 0x3d60948007001e)) (q (w 0x45407a822d0275 0x286207ac56316ae 0x22ec47241118222 0x82436589a4822b) (w 0x1a2444c4185800a 0x88e0ec862f02c6 0xb1c3aa8039131d 0xe61f884951176))))) (q (q (q (q (w 0xbac17780830ab9 0x64401c898d0802 0x1624033829702a6 0x151c0cd822d0b82) (w 0x2d5c002820907e2 0x1254386856308ea 0x157201cc00f1382 0x21e40678b570112)) (q (w 0x125400784750612 0xc45d80f5045a 0x1410480390d96 0x270424a870d16ae) (w 0x5fc39e4039801e 0x9d41fc80678e7e 0xe42858a6d0ea2 0x2d5c00284a3092a))) (q (q (w 0x1d43a840398e8e 0x3c002826d04ea 0x50c001896a80eb 0x1624280859910f2) (w 0x27044a785470b82 0x1c942ae83e1092a 0x2d5c00282090e1a 0x47c01c856308ea)) (q (w 0x86438b4089801e 0x8b403340f58826 0x142c0028b570946 0x18d2033c08900ea) (w 0x1c5c358834f12ee 0xc4404a83430512 0x1bbc1878815103a 0x16340f188e90dd2)))) (q (q (q (w 0x13e438a80f50312 0x253c39f89b509c2 0x5fc24a89c111fa 0x128c2a580670e1e) (w 0x3c0028b570412 0x1d42858039076e 0x13d43a840398112 0x6c201cc0890072)) (q (w 0x10c383873900e6 0x223c47c805313c2 0x1b1c35f82a90c46 0x208c28a898d0f32) (w 0x13040e681d90006 0x242c39f814306b2 0x16643c688790ec2 0x151c116880d09c2))) (q (q (w 0x12544e0894f0b12 0x1410483e1133a 0xe4007847516ae 0xe4406874e8087) (w 0xa0c2578b1880a7 0xc2aa85ad045a 0xfc41f581850e9e 0xe45ab849500a6)) (q (w 0x3fc18740438086 0x2cac0c4847303c6 0x14041188a5904be 0x27042c485550b5a) (w 0x8240218721092a 0xe40078b57000a 0x14b45be820e8087 0x1aec31787f90b1a)))))) (q (q (q (q (q (w 0x9d42608a9b0d8e 0x1d4400781cd068a 0x1d0c27080050086 0x13dc3a68b570e7a) (w 0x1952029c00f1382 0x19e24a822d152a 0x8b44a48a451239 0xc3c26b89bb0646)) (q (w 0x10c01c8b570e9e 0x270424a80530e1a 0x198c2e04053801e 0xd41a2830f114e) (w 0x2d5c24a89c10a8e 0x14c1f8800f08ea 0x2202029c70d0086 0x11bc42b40738716))) (q (q (w 0x8242ab809708ea 0xc340338577000a 0x8b4039874f0a8e 0x10c01c8053092a) (w 0x27045ab870d07e2 0x47c04c4075801e 0x1da400e80190226 0x15dc03a83930012)) (q (w 0x155c0338579012e 0x8b416380730e9e 0x8241f88547006a 0x10c002803916ae) (w 0x1254029830d0e1a 0x273200cc00f1382 0x141c1c5818703da 0x82454a85570506)))) (q (q (q (w 0x1254185830d000a 0x10c01c822d0e9e 0x1c00789c10e1a 0x125400c88df0006) (w 0x8245ab8053061a 0x21c2ae4073800a 0x228c51e837b0076 0x1d3c15389bb099a)) (q (w 0x243c001807307d6 0x11d4104801911be 0x14021803916ae 0x14c185830d0e1a) (w 0x6600789c1092a 0x61c05d861d03d9 0x19c45e85070aee 0xc2c1868043152a))) (q (q (w 0x3c4e0849500a6 0x2d5c0028209129e 0x641f08547045a 0x23c15340398e1a) (w 0x126c4dd80211276 0xf3401c85c10a32 0xf844a7838f0a8e 0xc2c24a89c10032)) (q (w 0x824021870d00a6 0x3c23a8b57000a 0x662d681ba801f 0x251a01cc22b0439) (w 0xc3c004855703ca 0x79c45385050a06 0x8ac24a89c11712 0xe4049880d152a))))) (q (q (q (q (w 0x3a01dc5470b76 0xd44a84043824a 0x9d40eb8744806b 0x1401a81cd0552) (w 0x1d1c3a7822b001e 0x1cfc01d85470ea2 0x1cfc115873d0e9a 0x12e025813e80a7)) (q (w 0x18e436b85e90c5e 0x36c4e582110d02 0xd2033c37f04ea 0x1e4c3ae80670552) (w 0x8ac3a880530b7e 0x1d1c01d874f0a8e 0x14007873f0086 0xe42a38043037e))) (q (q (w 0x14f449840398e7e 0x22ec17f403b871a 0x14f41d3803b058e 0xa6441c83b08077) (w 0xdf201dc03b058e 0xbe417f831f00ba 0x151c2d6822080a7 0xec2a3822b006a)) (q (w 0x43a01ac73f0072 0x1a1c258403b8536 0xebc1da853d0716 0xec19c843b1096) (w 0x82401c8035017e 0xd639f822b000a 0x2fc00480cb127d 0x15bc28c85c08073)))) (q (q (q (w 0x81454289cd0936 0x12542a383af0402 0x13dc43487e48077 0x15041d4849680e7) (w 0xed41028a1880eb 0x96c03a85828113 0x26dc27f81890b82 0x1cc04483a9053e)) (q (w 0xec29c85410716 0x12544a8875502b2 0x222039c0390a8e 0x1cc166838b10d2) (w 0xec25940938072 0x1cc0208093092a 0x8144a140398072 0x110c1c58183075e))) (q (q (w 0x24c4166804110d2 0x2244fe80bf092a 0xd04243403b8d16 0xec451895113f6) (w 0x2fc24a893113ea 0xe639f803913fa 0x5744e681871331 0x82400486cb03ca)) (q (w 0x1d7a01dc495000a 0x22ec007807b03aa 0x2043af4041892a 0x10409b849b0342) (w 0xec55688bb0696 0x226c1d388690ece 0x16d424184951046 0x108c4fe822b001e)))))))) (q (q (q (q (q (q (q (w 0xee2188433085e 0x21c040819500f5 0xee01d85468083 0x1ce021800f173e) (w 0x12e40c481ff01fd 0x125427c85191372 0x1cc01c407b91da 0x2732039c73f006a)) (q (w 0x61c0f2838d1332 0x13dc556815d0012 0x8243ae87db061e 0x20624a800f000a) (w 0x2044e084f700f5 0xec11585470b66 0x17042c4886880f7 0x1ec24a85471136))) (q (q (w 0x1cc21f842b087a 0xd439f80390076 0x20040f88b488073 0xcb4007403b892a) (w 0x1ee092878680e7 0x2bea040c0390e89 0x20041df84e10dd6 0x152c00780050412)) (q (w 0x21e0e684c10e9e 0x19e03382a911a9 0xd439e80050412 0x1cfc4fa87510456) (w 0xe4039868b0e9e 0x1e82040c081001e 0xe439e8081010e 0x1d44345822b006a)))) (q (q (q (w 0x20639f807313ea 0x2043c280670f05 0x1a2c4fa874f0ea2 0xe401a873d00e6) (w 0x14104822b001e 0xf41e740678e7e 0xf1c0758a84807b 0x4e40de8a188103)) (q (w 0x162418c82c5010f 0x22416780808113 0x3b44d28599007a 0x14104822b001e) (w 0x57201ec4950a8e 0xe444e685970266 0x21c004860f03ca 0x82401f854712ba))) (q (q (w 0x1254463822b000a 0x15840c3815c8103 0x79418589cd0266 0x235424a80091692) (w 0x137a044c0050412 0x21c24d830b03d2 0x2041e380890272 0x170446a803f118e)) (q (w 0x141048495007a 0xe401a85470456 0x1ca01ac0670e7e 0xd42a380398b76) (w 0xd44fe8072806b 0x8545bf89ca806b 0x1bc4375862f1116 0x3c06d827515f6))))) (q (q (q (q (w 0x1b9c378403d800a 0x36c13a8afb007a 0x12a01ec005001e 0x18bc2f787d9124e) (w 0x2bec37886e90c7e 0x1401e875b0f22 0x8ac270854b001e 0x1cfc24a8a6d0ea2)) (q (w 0xf42df81b8807b 0x16fc11582ed0e9e 0x3c07683f30e7e 0x1254088403d806a) (w 0x20f409988d4807f 0xfc09b81ff139a 0x1c01d830b072a 0x82424a822b0d96))) (q (q (w 0x80c2c2403b800a 0x12e45484d7086a 0x14d42c0850312f5 0x10942b98b5a80cf) (w 0x26ec0ff820300ce 0x296402582a71432 0x1b2c00380030076 0x8ac24a80050412)) (q (w 0x10e4020875e800f 0x12c0388895001e 0xcf40ae84b3036e 0x254424a8aad158e) (w 0xfcc2a280071002 0x8ac01a800f01da 0xee39f80050412 0x1e843c281cf0dfd)))) (q (q (q (w 0x5c04186fd0016 0x286426182890036 0xcf401d81390936 0x5d43628ac7036e) (w 0x2544556815d0966 0x8ac2a280071002 0x125439f80050412 0xd400780ed07e6)) (q (w 0x248c01a4007807a 0x3dc01a4007800e 0x49401a807d000e 0x2ac12e4007801e) (w 0x3b44c5401b813e 0xf6c0394035801e 0x3a01ac547006a 0xe401a403b8232))) (q (q (w 0x2684323830e806b 0x544180851d0682 0x29743da85c702ee 0x1410482c3129e) (w 0x67c22340398a8e 0x2440f5840711ee 0xa642ad8393012e 0xe401a889b061e)) (q (w 0x26942cc859513ba 0x151c118865b092a 0x1c0f780050412 0x26ea01ec00f01da) (w 0x5dc01e829714d6 0x3b400282090462 0x170400381ef001e 0x26ea01ec547006a)))))) (q (q (q (q (q (w 0x8c40bb854712be 0x1c0f780050412 0x2542020c00f01da 0x1f2a025c2eb0a3a) (w 0x4540048b3703d6 0x2e3459180410096 0xf433182bf0462 0x3b410484950a8e)) (q (w 0x3c002800703de 0x152c52f8a1c807b 0x128c01487448083 0x1c16b800f000a) (w 0xe1c40c40298e8e 0x21443e686190fae 0xf8c4cf404b83b2 0x9444fe81050136))) (q (q (w 0x1d3c4fa875104ea 0x140038035007a 0xebc40b800880cf 0x10cc45c881b0136) (w 0x19c3d0873705e2 0x1d4412882750232 0xa44fe89f50462 0x3c07680050412)) (q (w 0xd401e874f03de 0x85a014c039000e 0x3c01483e707da 0x1254128804a8073) (w 0x1d3c00780050072 0xf743a38007006a 0xd43a740298052 0x1c480800e8073)))) (q (q (q (w 0xca40ab403d8072 0x23c434830f0972 0xe2432e857b0012 0x1d140aa849507aa) (w 0x3b41048231007a 0x3c002800703de 0x19e12881ae807b 0x231c392865d003d)) (q (w 0x125412881a30812 0x1c0ec88210ea2 0x1d7a00fc00507b6 0x5ec22184b30d3a) (w 0xfc067817902e6 0xa401a800f1692 0x1c61ed849513fa 0x159c09e8a050dc5))) (q (q (w 0x126c00b84c302fa 0x1c409a8a19007e 0x140ec8251003e 0x151c24a8007006a) (w 0x20843a8854b07b6 0xf43a787490462 0x3c07680050412 0xec01a800703de)) (q (w 0x143444240178e8e 0x9445458a1f0082 0x1d1200fc54b01b6 0x1d242da803b9482) (w 0x94400f804b0ea2 0x1c0028043092a 0xd43a7800f002e 0x34c45a8692803f))))) (q (q (q (q (w 0xd605480db0c22 0x11c34988b5029d 0x12da01ec0db009a 0x6b409e84e1065e) (w 0xac437788d714c2 0x1a4c2e588b3004a 0xedc25186150c22 0x1a0c13d827901b6)) (q (w 0x11542a586d7062a 0x2a404e864b0d2a 0x95c5988566807f 0xfc01e80f2808f) (w 0x17a422a80db0946 0x11c0c085fb0c22 0x152c32586d70c32 0x1a0c13c827b03b2))) (q (q (w 0x148c3168a1e807b 0x29043a280db015a 0x1400780170b7e 0xaea01fc751000e) (w 0x186401e8047006a 0x192c13c827b0dae 0x152c0ec84550d06 0xa400780070e92)) (q (w 0x1d4400f8005002e 0x1e1a01ac03f0072 0x1401f803511d6 0xe400b8029001e) (w 0xd600f874d0ea2 0xd41db80291069 0x18844624029802e 0x29043cb80ad0a46)))) (q (q (q (w 0x10c01487a90b6a 0x14007801701b6 0xd40038039003e 0x23d4234868c800b) (w 0x1d2a003c3ed0b6a 0x17d43a0400f800a 0x7e2df8402802f 0xdac14b88131699)) (q (w 0xd60a2816a8053 0xe600284631225 0x55a01ec4c50fbd 0x224201fc92f10d2) (w 0x10e23687cf068a 0x11ea025c2a504d5 0x2992026c35308a6 0xd7c48f40718186))) (q (q (w 0x1ae422f407386d2 0x206064873e80fb 0x201a041c46506c9 0x9442e640878296) (w 0xc3423583fe8113 0x19d437188e2811f 0x24e103873e8123 0x1cfa04ac1ef0199)) (q (w 0x7bc1184097840a 0x2a60f7813a813f 0x1cfa055c2610e7d 0x1ff439f40bb92b6) (w 0x32641c873e817f 0x1cfa065c1ef1461 0xecc39f40cd8b7a 0x34e0f78aa2819f))))))) (q (q (q (q (q (q (w 0xaa075cb890e7d 0x7bc289402b83de 0x3d649a873e81e7 0x1fa07fc9310e7d) (w 0x7bc443407f83de 0x4460f78198821f 0x2432089c1ef1209 0x1d439f411583de)) (q (w 0x4ce002879480eb 0x117206bc0d715f1 0x152c2c687bf066e 0x8e0608022826b) (w 0x306099800b0f3d 0x32407f853d10d5 0x3d417c8303006e 0x1461248050806f))) (q (q (w 0x32623184270419 0x21642287d90109 0x108c187897d0ff5 0x21ea07fc9c7085e) (w 0xa6443582fb0066 0x29344c484650712 0x10bc21183d9061e 0x82a019c0ff138e)) (q (w 0x13a420740ff88ce 0x4e60958b04826f 0xc0a09dc1451475 0x281c577413d92fe) (w 0x4fe13a86a50a5a 0x18ac35286a715dd 0x50e13a867b09c6 0x53e0a282750d49)))) (q (q (q (w 0x28cc3e483e91281 0x54e18f844882a3 0x4b429884a70cc9 0x5560fe81f70256) (w 0x1eaa0acc1c31659 0xe2c29e83e90532 0x5460a88a330f92 0x22fc2178a4d0f8d)) (q (w 0x2402f824d0532 0xfa40a888ef1466 0x5ae1b1895882bb 0xcf449782370a8d) (w 0x544126807107d2 0x28cc004805f05fe 0xa640a883e911de 0x28cc004805f0606))) (q (q (w 0x5441f488ef0532 0x1c628f859080bf 0x1bc038817b0579 0xc3c1c5886b0026) (w 0xbe418f837706c2 0x1be02f829905fe 0xf4c14c88250fed 0x4c089886a80e3)) (q (w 0x233a089c29900d2 0x7418184a10a3e 0x115c52d82990026 0xa4054401394b6) (w 0x545a6899d0a12 0x11240a98b4d0606 0xb0c038801307f6 0x4e03782990066))))) (q (q (q (q (w 0x148200ec5bf0b21 0x744bc84cd0b72 0x2d4c16a82f3068a 0xa640378013000a) (w 0x24f433984488027 0x1a7c08a853d00c2 0xc087807f10d6 0xe02f82990026)) (q (w 0x14f41c686250129 0xa6400183ad076a 0x282c187400380be 0x32c004893d00c2) (w 0x2bb440d853d0716 0x4e0018299075a 0x32c004836105f9 0x7614c838d061e))) (q (q (w 0xa618783611255 0xa400e87ef10d5 0xc009843d0856 0x44c09e401d8532) (w 0xc009842b003a 0x3d400440038532 0x200a009c2990006 0x2fa00ec02906d6)) (q (w 0x4a014c0eb0a7a 0xc0148299003a 0x147c04b84a08027 0x200c1c5886b0a8e) (w 0x3d401480130012 0xe1f382990006 0x5aa009c0bd142d 0x5040b6401d80ba)))) (q (q (q (w 0x1b8c2558623028e 0x152c2ea85690d46 0x277a014c25909c6 0x10c01f405d8b6e) (w 0x26cc37188da807f 0xa1a021c54b0c46 0x1be0e48511031e 0xb4a038c46d1181)) (q (w 0x1fe1ed876b0656 0x256145835505c1 0xf2424281e10ced 0xc3403f40978a72) (w 0x23cc049407f800a 0x2f61ec868a8127 0x1602065c4fd0f05 0x34e2aa835b01a6))) (q (q (w 0x1c52046c08d0bad 0x1fe411c40eb8006 0x15a2087c4e310aa 0x15344384113925a) (w 0x5543618a98822b 0x14c40ed81dd025a 0x4f625f81f703fa 0x119c10f87e10795)) (q (w 0x26520a0c5b507b6 0xf6c0a0821f1242 0x245c39c4141800a 0x24a43ba41518bce) (w 0x556087860082a7 0x2532078c0f10fd1 0xe6c2eb416b9306 0x5ce114878082db)))))) (q (q (q (q (q (w 0x26ba0bac1450cad 0x38e1f0800501c6 0x21143ec8113139d 0x5de02f87728227) (w 0x1c940bcc1190e19 0x13645cf871a82f7 0x5fe2ae874882fb 0x61637981250e01)) (q (w 0x61e09081270e35 0x1daa0c4c5b71481 0x16d401c418f87b6 0x6160c381848073) (w 0x168a011c0630045 0x2bac2eb4063800a 0x646001899e830f 0x2120acc4bd02b1))) (q (q (w 0x944082408584a2 0x6562a581a4820b 0x20a20ccc12d0cfd 0x8bc39e419b83b2) (w 0x686113873c833f 0x1cf2036c06d0e79 0x1a439e406180c2 0x68e5a5873c80d3)) (q (w 0x27a054c1610151 0x12f4014409f82c2 0x12640ce80a88053 0x104c4b24161893a) (w 0x188c3708b26833b 0x20a0d2c67510a6 0x44149408387b6 0x1d942568171028e)))) (q (q (q (w 0x154157888b0c0a 0x7da008c88f0afe 0x92c0ed8ad90a5e 0x1e4a0b8c5f70302) (w 0x6b604d80ad14b6 0x18603480610011 0x197c31a87dd0335 0x15b42a684c500d3)) (q (w 0x6620d7c2510ad2 0x2a040a4803504de 0x187c3eb8607041e 0xd60a281d90c32) (w 0x40a01fc389007d 0x2532081c547101a 0x188c42a86e30bb2 0x259c2d541998c32))) (q (q (w 0x2c544a684e10a62 0x6c60a287d710aa 0x5ba0b5c16b155d 0x14f40b041b78c02) (w 0x12f430d81b682c3 0x12f40aa816e836f 0x2c342b54155839a 0x2c5424d83370986)) (q (w 0x1a9c29484911192 0x18ac0b580a70fb2 0x28e455c81290c4e 0x5140ad8193113e) (w 0x29e2eb825103b2 0x52446489331629 0xd43eb87d110aa 0xd720dcc1d90c32))))) (q (q (q (q (w 0x138c02141bb8626 0x6fe1ab84ca837b 0x71c4b98ab915b5 0x9dc27789528387) (w 0xae445b8af4838f 0x5140a141cf81b2 0x5844664143897a 0xc3c741618532)) (q (w 0x8601080a883ab 0xf220ebc267060d 0x16a429c8a0f1352 0xadc25241db8b4e) (w 0x153c0ef860c83c3 0x185c2f8818101fa 0x14fc04940fd83a2 0x24e250849b0512))) (q (q (w 0x45432f84c50ad9 0x13940f04181961a 0x13144ab85290b86 0x292408a856d0ad2) (w 0x1d3a0e8c7d90826 0xaa40d841e193a6 0x3441e583cf0a72 0x3fc32641b1920e)) (q (w 0xcc403e41e38b62 0x2954148819c80fb 0x2924264856c83cb 0x64a0f3c4130fb2) (w 0x94442441e983b2 0x92c4b041eb8366 0x7be226856483db 0x19920b1c25102c5)))) (q (q (q (w 0x31402541f18c26 0x155422086ce818b 0x1c520ffc0190b5a 0x67c3864201833e) (w 0x211455e86b68407 0x81e0cf8712840b 0x2342105c1250405 0x1c400c420d8b72)) (q (w 0x12ec38a40718fea 0x11ac269420f8e3a 0x8462d787f50032 0x1b3c06984dd01e5) (w 0x1fd400c88090b5a 0x1c32069c211000a 0x4943a289870b8a 0x3ce20484130832))) (q (q (w 0x14dc50080210931 0x60c010c4cd0fc6 0x49439041838822 0x8463cc89870186) (w 0x102410883d71195 0x84607987570e8a 0x1d3c20481ff0ea1 0x7fc0a1852683ff)) (q (w 0x8a40a941ff8e9a 0x1cec09281430e16 0x7fc0a8873701a6 0x10241088397082a) (w 0x34e00780f30416 0x3cc069820d0e9d 0x7fe1f08a9482a7 0x60a010c5b90041))))))))) (q (q (q (q (q (q (q (q (w 0x8363a784090b72 0x5440ff841509a9 0x34c0a98397041a 0x1d22069c20b01e6) (w 0xdcc03f40f38d16 0x13ac5b381518b7e 0x3e20a9c0830b7e 0x268c3a480f988ca)) (q (w 0x25c031420b82ae 0xe423384850a76 0x82c3a240978b6a 0x8362da8a788417) (w 0x82e06984090415 0x1a2a108c0d30e91 0x1a6210bc21107b6 0x866271827d168e))) (q (q (w 0xd4419986530661 0x9dc25e821908ba 0x1d0c0e6883304e2 0x1c3412882198e9a) (w 0x131c0a386ac843b 0x9f40db82770de2 0x12f40e6883315ce 0x51e12880ad0e9a)) (q (w 0x51c14b8a4d10e5 0xc3c3a5870d043a 0xedc227846508c2 0x1d7a0a3c3db000a) (w 0xedc386821915c6 0x1d2c0a383db04a2 0x1404b4147800a 0x51c04bc75107b6)))) (q (q (q (w 0x106c206840913fe 0x82c06982170e9e 0x26043a040d38422 0x9443a68147839a) (w 0x54c11480050e96 0xf6c10641538812 0x102406981530ea2 0x34e10882170e9e)) (q (w 0x544187836f091d 0x20e1ed80830b7e 0x17d40a8c1a10e81 0x20c002874b0e9a) (w 0x8440698083012e 0x20e20482170e9e 0x55a04bc0bd0e85 0x9d421640bd81f2))) (q (q (w 0x12443f840d38842 0x54250849d0986 0xa744c883030552 0x1aec15486a0802b) (w 0x21dc28a818f0922 0xa7400a834d149a 0x21944e7401587b6 0x17fc1c8805a81f3)) (q (w 0xd1c09581e680b7 0x3de46580f682a7 0x180c40387d90301 0x23740b782b3055a) (w 0x189a0abc1cd04a2 0x6843bd416f94aa 0xfe2d6803e831f 0x3ca0b7c16f0335))))) (q (q (q (q (w 0x2d020cdc0f71196 0x9d407c811301de 0x44e12881d90a96 0x5244d8884d12c9) (w 0x14a431386a30dc6 0x56c07c85d50c46 0x261a0dbc25103b2 0x6dc04d80a5036a)) (q (w 0xe2400281130f66 0x151c2e08151036b 0x7043a6870d0e9e 0x20c07b88cb0336) (w 0x6de47f879482a3 0x1dd20e0c8ff0f35 0x6dc0e085f511fe 0x6de3a780050342))) (q (q (w 0x1c8c0d085f50e25 0x1404181b70e3a 0x6de0a8819b0e9e 0x6dc38f88ff0f2d) (w 0x5440cd874f0106 0x27d447f8792836f 0x7044fa871a8383 0x66c3a78151036e)) (q (w 0x54646580f70106 0x1e240d085f50ee5 0x1e3c345878d000a 0x5443c389f50f16) (w 0x115a0a8c8cb01ee 0x6de0fc8431017a 0x7061c487490da2 0x2f6232858f0179)))) (q (q (q (w 0x20c0da81130f6d 0x29401441138712 0x1df43c0872b0ef6 0x4ac311813c814b) (w 0x15a443386a30dc6 0x1cea09ec54b0baa 0x9443a5813d0232 0x1dbc025809b0e9a)) (q (w 0x10cc1548113014a 0x2f44d189ed07a2 0x7043a7874900fe 0x1446580f70106) (w 0x241c38940a582a2 0x12c371876f0c5e 0xa42a5809b0ad2 0xaa4385874f04b2))) (q (q (w 0xf44219843101a2 0x1c7c05e89a313da 0x1fc002871d0e36 0x20c052871b0e46) (w 0xa60a888cb01ee 0x66c3a788ff0e89 0x1d0c38680290106 0x76c0a0809e8053)) (q (w 0x101400284670b6a 0xa607b81510052 0x6644e7404b833e 0x2960a1875080ff) (w 0x58c53b40bd801e 0x12a07bc27504a2 0x1d340148295017a 0x11140158472817b)))))) (q (q (q (q (q (w 0x1fa015c5ad000a 0x27c4154809b04a2 0x27e407286cf137a 0xf841c480c50012) (w 0x295c3a9817e80ff 0x14ec1658a870012 0xac22088590d9e 0x15542d68071007e)) (q (w 0x141f0808f01c6 0x1fc3a7402b8412 0x5bc109403f801e 0x16c02480d1066a) (w 0x26c05180b302ae 0x94404486f50e4a 0x1d143a78127023e 0x5140ec81cd0816))) (q (q (w 0xac01f874b0e92 0x1420580e307c2 0x3fc031402b852a 0x18ec3ec85690a92) (w 0x78c3a78251109e 0x119c2da81db04da 0x1d341f080050056 0x12c0148083017a)) (q (w 0x24e438e40298e86 0xae13a85f5020a 0xa2401fc06d0cd9 0x14ac09083a10e12) (w 0x2b431080f910a6 0xac391879b0f9a 0x6843ba404984a2 0xfc0d086f88097)))) (q (q (q (w 0x7dc29983a10512 0x1b8c3118121015a 0x94446186dd103e 0x1c4a01fc68b0e9e) (w 0xfc025405b8342 0x12e0d08780807f 0x1d3c024805b007e 0x20c20280330d16)) (q (w 0x1d3401483dd000a 0xfe41084048067 0xca024c9010e89 0xcfc4014033807e) (w 0x296c1ee8841018e 0x19201fc9c70532 0xa7400a81cb06ea 0x3ca00ac4bd07ba))) (q (q (w 0x1b6c073405b87ba 0x2b9c00a844f0e4a 0x1fe408c800f09c6 0x170412888c30dae) (w 0x151c04f805b0e9e 0xa4019808307ba 0x1d443a6870d1196 0x1e4c01f817c802b)) (q (w 0x6b42d6874f0112 0x4941ee8547091a 0x232c246871a8067 0xa404180150066) (w 0x6c442186ce802b 0x18640cc86270552 0x1d02019c9cf0baa 0x3c3a68229014a))))) (q (q (q (q (w 0x4a41a3403f833e 0x241c14e86270046 0x26c1ef80d110c2 0x9440bf806b0066) (w 0x123414a84bd0e9e 0xfc2d6874b046e 0x140cf83dd0a8e 0x20c01480150e9a)) (q (w 0x1c344ff832c802b 0x14a44494023802a 0x65c3d8402982d6 0x1d3a01fc77b0067) (w 0x1d4401f87410276 0x142c00281ff0452 0x27fc3bc405b833e 0x7fc3a780f70452))) (q (q (w 0x16c086819f00b6 0x5401183e1133a 0x22cc3de40158106 0xad422d87ec8047) (w 0x4bc33c8af680b7 0x7745588ac3040a 0x91c0fb81fd03ae 0xdfc0568251037a)) (q (w 0x1afa031c3070c6a 0x460e68a230022 0xad43e886310f81 0x94446288510c32) (w 0x11c07e40658bae 0x69c42287d9013a 0x2a2c020862705e2 0x76406d8a1f04ea)))) (q (q (q (w 0x159a020c54b04a2 0x11e2a588c3083e 0x1ae0ec81450951 0x202a036c1a91149) (w 0x1c61ac847b0b92 0xabc25f81450051 0x22342c5402983b2 0x178c0af87d280ff)) (q (w 0x1f640f289088107 0x104c04480b304a2 0x26e3718180811f 0x27625f82af02e9) (w 0x2ccc3e281150c69 0x18f436f86710dda 0x20ac4a940a584a2 0x211c3a640bd850e))) (q (q (w 0x223c12a40c5801e 0x1d1a068c7d110aa 0x17c2e840e3802a 0x30600280150182) (w 0x1ec2072c1770e25 0x1c82060c0050182 0x8a439140e780be 0x3e63ab874881e7)) (q (w 0x2ada07ec5a50e9d 0x175c33740ff88b6 0x41600a87470e9e 0x107200bc017001d) (w 0x5e1f28017033e 0x5c086c6370e89 0x3dc0858066802f 0x4be12781468227))))))) (q (q (q (q (q (q (w 0x2534294810b0ad1 0x2bc11186ab0dc6 0xd40c981f70142 0x2dc2050c24f03b2) (w 0x22c1b3842f0d0a 0x1be2057c5b507ca 0x1e0401c80af023a 0xabc09780a10e26)) (q (w 0x5c205810d001e 0x1d1c07c8005020a 0x5e3a180150232 0x5c01cc22902f1) (w 0x9943a740178e9a 0x1c72050c01701f2 0x1d42057c005033e 0xfb4082c9f50bea))) (q (q (w 0x3e408c80af0e82 0x6843a680a1002e 0x3e40ae809e815f 0x1eca085c0af002e) (w 0x1082086c77b0226 0x44e2fa879b006a 0x43408980b10ee9 0xfb400280e313ea)) (q (w 0x1c7c08187b68163 0x1df43cb811901a6 0x1408580b10f5e 0x3e400b83ed08ea) (w 0x1c9401c80af0142 0x2adc3b880a4802f 0x9dc138804508b2 0x73412882431066)))) (q (q (q (w 0x14f443b4039897a 0xf9c14c8303119a 0x2861968202808b 0x1c8a057c9d902c1) (w 0x1aec28b40b182e6 0x16b43fa86090986 0xd6403580b10aaa 0x10fc0e682af108e)) (q (w 0x2bc3a140d3897a 0x28400b87ff087e 0xcb400a87470bae 0xcd458081f081f3) (w 0x74c02784e7016e 0x37c04e80dd006a 0xd6415781cd028a 0x21542f58924809f))) (q (q (w 0x176c35d826d0fa2 0x91422784c30a2e 0x16b440480190fea 0xd64069804f0162) (w 0x3c25e80f9108e 0x175c00b8101087e 0x1d2405081cd0e8e 0x1e3200cc015065a)) (q (w 0x643a7409d81ce 0x6400a81e08033 0x175c3a280fd0e9a 0x228200cc0150e8e) (w 0x1cd4287803d062e 0x12ec15784e30a96 0x1b5c121845b08b2 0x210201ec6bb0c9e))))) (q (q (q (q (w 0x11417f8b530582 0x1414c801300c2 0x7b441b401387ce 0x18bc3ec8a550292) (w 0x19043ef86590ca2 0xabc229845110de 0x34436e404583b2 0x11426289650dae)) (q (w 0xcb4441404586b2 0x25940c6852e80c3 0x19443ec85d5068e 0x21bc2fc86410fbe) (w 0x9c3dc40a184a2 0x177c2fd80571452 0xa340e281c902e2 0x1b0448182e70a2e))) (q (q (w 0x188c3e88855111e 0x1b8c36b86dd0dbe 0x11405084c512ca 0xabc1ac812708ee) (w 0x1d0c25d83970402 0x543a38749001e 0x7da022c019065a 0x188c3e8889f0106)) (q (w 0x20e0ec86590c9e 0x192400685e100ad 0x9448187df05ce 0x2bb438980090106) (w 0xd641cb81010342 0x105c093819f1036 0x1c415784bb0812 0x5c1008251001e)))) (q (q (q (w 0xcb43a480190e8e 0x4c0308045002a 0x5400c8563002e 0x76402785a0801b) (w 0x3c3868101052a 0x543a4800d0e8e 0x1d0c00b8397065a 0x31c00e8184804b)) (q (w 0x2bc420843d0322 0x17c1f385630532 0x6400b800d004a 0x414007400d8e9a) (w 0x7600c800d07ca 0x9600a81a10eed 0x532022c005031d 0x12ac0e3855315d2))) (q (q (w 0x21543fc88050d82 0xabc023803d0dbe 0x116c22c84e30976 0x113c243834d0486) (w 0xf623a81010486 0x11401e89f50095 0xe5c2198251004a 0x341f2801d002e)) (q (w 0x6843b940258032 0x76101801d004a 0x113c243834d0021 0x10cc3a884e30486) (w 0x22c37a4011872e 0x10cc09080110b6a 0x1d0c002840b07ca 0x3400b80e3001e)))))) (q (q (q (q (q (w 0x1dfc0544011803a 0xebc29e8aed0936 0x30c08883e50866 0x74008870d0866) (w 0x5c00680190ac6 0x5c00a80128023 0x2bc00880190ac6 0x3421983e50022)) (q (w 0x484020400d802e 0x1d32008c7eb08b2 0x21c43a400d801a 0x4e1bf81d90fba) (w 0x4c437084c70339 0x94407481fb10a6 0x14a4083401d8826 0x6742b481ed098e))) (q (q (w 0x19e433e87d90d4e 0x229414584bb04a2 0xdfc405845106b2 0x14a40d540258826) (w 0x193c3ec88550ad2 0x1a3c01382e70ca2 0x4c00e8a47004a 0x21bc18385f90bfa)) (q (w 0xa2c147845108a6 0xdfc20988a51016 0x12ec15783590e8a 0x64006874304a2) (w 0x3c00a87470e92 0xf60068744803b 0x1b4013802d02ad 0x1ef434780a308a2)))) (q (q (q (w 0x104c01280891016 0x1d1c1ac803d06fe 0x64002840b002a 0x7443134025801e) (w 0x7a41118a390d56 0x7640a280350296 0x2cc051837f04a2 0x1d0a013c4130112)) (q (w 0x763a4801d004a 0x2d7c54882b50fd9 0x962a5837f0836 0xb600c800d0091) (w 0x3b401580db00c9 0xae47f840d0836 0x26a016c02d0e91 0x1a240268109100e))) (q (q (w 0x189c34b826f04e6 0x1dec0d981eb03b2 0x22405180b30452 0x1438e819f039a) (w 0x1c32020c41304a2 0xeea022c19f005a 0x7b2024c3bd01c2 0x255c55b816d11c2)) (q (w 0x114423c8b1b02b2 0x19e435e87bd0092 0x2cc05184bd06fe 0x255a025c4130112) (w 0x67408a86a90046 0x9443ec81d11492 0x9c025402386fe 0x22405180b30046))))) (q (q (q (q (w 0x104c0208045097a 0xb43a48747007a 0x6400a801d05ae 0x54c313401d8e9a) (w 0x4c0c98a390d5e 0x7640a581450332 0x224059825106fe 0x70c02c81688027)) (q (w 0x180c2ef81271472 0x23c19a80010c4e 0xdfc0ec814b028a 0x605980a31202) (w 0x11d4002802b0e81 0x14c4353859a8047 0x10c03181f7014a 0x103420d80ad04a2))) (q (q (w 0x152c02d84e311fe 0x684011402786fe 0x74006803d001e 0x81a011c0e30032) (w 0x8c101402b8342 0xb6246879a8047 0x6a41a884e5005d 0xabc3f3885d01aa)) (q (w 0x10340e78743015a 0x1d1447f837f015a 0x6400680e3001e 0xbe00280230816) (w 0x3c3a280390e85 0x1d1c0118019001a 0x1f43dd4039802a 0x1a4434086c70dc6)))) (q (q (q (w 0x3743ee81e90446 0xabc03585cf006a 0x9440ec837f039a 0x1420584750e86) (w 0x1d1c01c800f0e8a 0x3400e8023002a 0xa5438640398032 0xbe0178039007b)) (q (w 0x38c00780270e89 0x1d42013c019001a 0xbc0138039891a 0x37c09b4027803a) (w 0x106c05180b3017a 0x3dc03382751516 0x1438e82290ef6 0x1ca2020c1cd04a2))) (q (q (w 0x2a443d2812d14fa 0x2c040fe853103ba 0x12f42a581bd03ee 0x2ac4138827709c6) (w 0x8fa021c251039a 0x131435180431522 0x17cc41684a501f6 0x7743338ac30572)) (q (w 0x12f40fb8b010a62 0x2ac4138827709c6 0x10e12881bd039a 0x4ac46c87d90061) (w 0x106c02d8025081e 0x9dc25e837f0a96 0x9440e68ab104e2 0x2222012c0b30146)))))))) (q (q (q (q (q (w 0x1b04573864301fe 0xc636b86df0ff2 0xc446180250085 0x104558827704e2) (w 0x960e682510e8a 0x29f403484e50955 0xc1420d81ae8063 0x1aac37181150062)) (q (w 0x56c09680a30446 0x51401a819303ea 0x3cc25e878103b2 0x9401680070f66) (w 0x73401780270e8e 0x1400a82510046 0x3400c80170202 0x56a003c74d003a))) (q (q (w 0x360ec81451222 0x1eb200bc209013d 0xec1964019824a 0x38c16e8740803b) (w 0x1de200ec1a1003a 0x1d3c09281190022 0x742df85b90a16 0x16cc00c80e3000e)) (q (w 0x684003801d0b7e 0x661f9899c8023 0x7600880ed013d 0x1c2dc843f0305) (w 0x962df8a408047 0x1c00281250f4e 0x861318020804f 0x440118a410e65)))) (q (q (q (w 0x49408c80070b72 0x15fc0dd896e8047 0x116c02386dd111e 0xb615784bf08b2) (w 0x1efc09c82710899 0x1bbc4d38317032a 0x22cc31f860b0fb2 0x1f541e086810cf2)) (q (w 0x152c12882af097e 0x11c2998862805f 0xc612883850f76 0x1bbc09c81950ccd) (w 0x18fc3058623010a 0x94434086791166 0x7dc372899a806b 0x1eec018853309da))) (q (q (w 0x15406c80ef006a 0x4641288125097e 0x464090802d005e 0x8c016c74f04a2) (w 0x1541cb80070a16 0x38c0088027024a 0xc01287868047 0x8e0038023024a)) (q (w 0x1c39786690041 0x44003887d0232 0x8c092879305ae 0x142c0028795005a) (w 0x38c0928023000e 0x1eea010c01100aa 0xdfc2eb8b81006a 0x21740e780d5097e))))) (q (q (q (q (w 0xdfc056800f0fce 0x4407180550042 0x1e0c00f87928043 0x840928023000e) (w 0x13b415a807e803f 0x16fc417402388b6 0x49400387430e92 0x9442e684090042)) (q (w 0x38c00f85d7015a 0x1e6c01287ac803f 0x840c487488043 0x1d140928007003e) (w 0x7e00f87508043 0x9e02e84fb0db1 0xc3c21b84cf00ed 0x1bd41bc80c9004e))) (q (q (w 0x16cc3a487250242 0x3c42e8289003e 0x175c05689010232 0x4407180070042) (w 0x24043a44011803a 0x16cc3a184030bae 0x1c0088021003e 0x1f4c44f401181c6)) (q (w 0x18a200ec1d903ee 0x1d1c0cf802b154a 0x7e3a880150022 0xa54010c0110e19) (w 0x1d1c00f800f1746 0x267200fc751002a 0x7c003802107d6 0x11540ea40278e8a)))) (q (q (q (w 0x3ac003402b800e 0x1d140cf8011004e 0x540158746805b 0x1c544c987208057) (w 0x1e22017c0070022 0x543a380050182 0x47c513801c8063 0x3743138549108a)) (q (w 0x18a42b882b91126 0x9c0ea883b04ea 0x54008874703b2 0x1c2dc802d028a) (w 0x274013802b0062 0x39200ec0270022 0x74017802b8452 0x1eca00ec011004e))) (q (w 0x1c28580050066 0xbc09d81d4805f 0x3aa018c563000e 0xc401580070022) (w 0xb40088027003a 0x9c3ff8007133a 0xec7450022 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,170159794741738596394924221854753814290453),(1,16174981321),(2,231),(3,1966133),(5,16979255381),(6,38388006922683905430855700),(7,102),(8,434201),(9,11419230524953377180539884167160095612262376972329),(10,1761333),(11,83566575132713),(12,77077913340000116395278488),(13,6896328775943940990410314647511046),(14,6510247989),(15,139644486885429),(16,1245237),(17,4686022490507453284431),(18,16175079637),(20,2576121063724821755387402550419497),(23,9372080952629334024233),(27,7969952820925855989812),(28,15101141118),(30,442392),(31,623991299749646361289153749033),(36,6936839128509930937064058096074756),(40,224858516987950),(41,4868332968815122207110636991185031),(55,111232981829720296198225965),(57,123709354025161),(58,8744716073670656098356),(60,1253428),(61,123158724673561),(64,117108525670452),(68,563000536660877332),(70,4685909891720541708343),(72,15938549880221713530900),(73,102767402377213166832230452),(74,99135754568062822179741766),(75,139103322169416),(76,1139528367697264668),(83,36907332309399765847870073426743565012320506658820),(85,139100905775156),(88,139646432886808),(90,257519336601526065335468851208),(92,26297272838396777641328665),(93,9335025395928627650612),(95,7969952822025367101492),(98,1080933736067555401),(101,524947026748403106550892535833),(102,1139543211976663092),(103,1153060607123234868),(107,10330424401798520537095),(120,13245334262552964833289),(122,972894630654926900),(123,4686035995256873721897),(135,124826276857169123924754470),(153,14227914836),(154,945824578020921707974638534718),(159,4685968447862754172966),(164,1396172513025081391),(165,3800421137435417001991),(167,38387896273771601955577897),(169,69293392386903332406522266356896145449),(170,38387564200829983886983176),(182,1531277205459083332),(189,1278104),(190,15033663640),(195,1878068120661958733),(197,14020966716627682312237),(207,1253416),(209,426024),(210,12581242458804897357860),(212,27203967239142594794635270),(219,1139534415213011093),(220,498224729159432235607303138732326305308713),(223,307043285918973998019769868332),(225,14906365357681660993574),(247,7707625171273826089460332090474540),(249,26297162171439285639913479),(257,327704),(263,8486403077402335715352),(269,17114603673),(282,132506252460233),(330,1253430),(387,224306412503116),(403,1013428127953821748),(406,1835033),(408,13577312602189103489072),(410,222652312633348),(413,4685981958111276490793),(438,119860794826897),(449,102762089251001896586608646),(513,17181712585),(519,2535531480880623379406947543465988),(532,1139531116745236676),(585,27381252195),(598,89464347903039054343880729),(638,3800421132487614603289),(696,1396185707164614694),(713,140204712829129),(719,89464311009554755215458329),(720,31133049917338539434254358),(722,16980386005),(743,25692699261630871540932613),(747,8322211925),(759,3547417),(771,3481897),(791,3547447),(794,222657145061452),(799,3547457),(815,217709342736460),(816,14362312789),(868,1860053722890649650),(873,31435871731111196889522201),(990,12618036870511105556559),(1004,3416445),(1006,1787976884513071108),(1013,4686035996358532849689),(1017,1130524467246309524),(1027,1787975784867209222),(1030,17114833112),(1032,257522661221276443965124845590),(1034,3416405),(1039,3449173),(1040,17114603735),(1055,9335025395928627650708),(1077,972894631594893460),(1078,38388006873147058443141158),(1079,1783478785128718412),(1083,1135039062661013700),(1099,27204041057644087159070738),(1110,314470925933356879279032705049),(1112,3121495),(1121,1711437685778513980),(1124,1540282755446382662),(1126,990909030104375492),(1139,1499188),(1149,1711498158918287452),(1164,12544222866021097775177),(1189,1153045214430691423),(1194,93701196901639459355156502),(1212,1135030266232430748),(1218,1535794549719973938),(1230,17114734808),(1267,9335178530960543547549),(1273,1720444885033271351),(1279,16175079639),(1297,13577312605488242360361),(1315,1842018980395655174),(1341,1139534415213011092),(1345,15385147574503101579341),(1362,83568722632727),(1399,13208422760010325221414),(1418,108202919607636518030991401),(1438,11474266673745844420628),(1467,17181515929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2608010 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x21b401484091295 0x51412881d904ea 0x1d240128006804f 0x1c8a00ec745003a) (w 0xb5c1cb80070032 0x443a3808d08ea 0x9600e819f002a 0x1ecc15784bf0025)) (q (w 0x104c003850b000a 0x543a3808d0bae 0x84c0b281a48027 0xee444b8919016a) (w 0x201c228886f08f2 0x22405182510c4e 0x76401281f30826 0x1d1c00e85d706fe))) (q (q (w 0x15344c24029802a 0xd5416c865f02da 0x201c155802908f6 0x7cc2eb84130112) (w 0x741bf81d9004a 0xa634b80150e8e 0xa4464809510dd 0x175c2098089100e)) (q (w 0xdfc0ec802503e6 0x194400a8747003a 0x255436440298cf2 0x5b422783b90cd6) (w 0xdfc16f82db08f6 0x692015c5d70826 0x6a448c82e302ce 0x1144229886f08f2)))) (q (q (q (w 0x1a5c014802b1192 0x124c31386510cf2 0x1c2d9850b02a6 0x28c52382510026) (w 0x104c04488070d5e 0x76401281f30bae 0x543a3801d06fe 0x1ef42798b148027)) (q (w 0x1a8c15784bf0292 0x54c00986270cf2 0x22440386af0d6a 0x23401281f304a2) (w 0xdfc003850b03b2 0x543a385d70826 0x5400c4013803a 0xa5200cc397000e))) (q (q (w 0x11d400f80190026 0x80a009c01d05ae 0x267401740198022 0x6e4053401f800e) (w 0xfbc01384bf055e 0x1c2df85d7002e 0x1ad40f980dd066a 0x7642e785a10fba)) (q (w 0x4c3a4801906fe 0x7c00a8747003a 0x5c1f787470016 0x4c3a4801d0032) (w 0x4e008803d002a 0x143d98229007d 0x2c00380178a16 0x8400a8747003a))))) (q (q (q (q (w 0x230c4588048803f 0x9441bf80b108aa 0x104c04480b30146 0x5400887470bae) (w 0x400c801f003a 0x4c003850b003e 0x175c20980190112 0x7e00e80150e8e)) (q (w 0x960028b770f11 0x8a43b983f11339 0x7c2d980250002 0x4c28580190112) (w 0x8400387490826 0x7400a87470bae 0x7400580168003 0x840cf80150e8e))) (q (q (w 0x106c207400b800e 0x3dc0a580a30166 0x840cf81d9001a 0x175c2a5837f0046) (w 0x540088747003a 0x84114800b0e82 0x41f7899d0ea2 0x279a000c0070042)) (q (w 0x1e2003c0010156 0x36386800b8002 0x29ea008c0010345 0xf5405d817d036e) (w 0x43a783890016 0x1c03a83b48027 0x10fc04080ab107e 0x10fc04087f30002)))) (q (q (q (w 0x33c0be40078002 0x5600085a50b72 0x1caa00bc8ad0e99 0x1dcc1f380070236) (w 0x5e000801711ce 0x10a41b681230e05 0x1e241f38299006e 0x5e0008005002e)) (q (w 0x1ccc1b681170e01 0xa6401b80070852 0x169400b878707ce 0x3143a440178002) (w 0x2c0088015002e 0x16940098747001a 0x46c39d40158e9e 0x1d0c1f38007101a))) (q (q (w 0x1eb42c98786800f 0x68a003c0070b4a 0x1d0200bc00109fa 0x54003801711ce) (w 0x4c3a3874f001a 0x1e002874b0002 0x5ea009c4e3029d 0x4076832d064e)) (q (w 0xda00ac00d0e8e 0x5e000829900e6 0x6655282af1021 0xc00ec4fd0e85) (w 0x1d2c00a8011001a 0x4940064003800a 0x25e41548052803f 0x233436980810012)))))) (q (q (q (q (q (w 0x14f425e886b017e 0x5c07a88770f52 0x1c2b18299006e 0xc00f87430002) (w 0x4400a800d09fa 0xf941f3807a8007 0x3400884fd0006 0x1d04002874b002a)) (q (w 0x1e00088e68007 0xe00088e70005 0x24a004c4bd0025 0x440a87d911f6) (w 0x207c06b83828027 0x15a404886dd0bde 0x9d40a2810e802b 0x600080cc802f))) (q (q (w 0xa1a010c01f0e91 0x1bc431f862f0386 0x18d41838051026a 0x9d40a284ef09da) (w 0x4a012c41b081a 0x15a42cf82450252 0x189c31587d90c0e 0x18f40c581ee8027)) (q (w 0x180c30387d91506 0x9c14284ac804f 0x3bc29981df002a 0x152c13a82150ae2) (w 0x9e4ff8020802b 0x1d3c00081190131 0x61c00d40018006 0xae43138b3d102a)))) (q (q (q (w 0x6e06d80b9042a 0x27cc014c44f0469 0x36c10a862f0de2 0x9d40998791028a) (w 0x8c0a2801a8057 0x9d43a3837f0037 0x1faa011c2d70a96 0x14011879f0052)) (q (w 0x9c00080030056 0x8e008800d0042 0x52014c0cb0f21 0x13bc27680250026) (w 0x7c3c284bf029e 0x3401481450a96 0x13f400d40138006 0xc014801306fe))) (q (q (w 0x1d2c2a58275001a 0x40088023000a 0x60068021004e 0x4e3a3801d0e95) (w 0x40088039000a 0x1d34010800d004e 0xcc40df40018e82 0x288c288855100de)) (q (w 0xcec00486390d76 0x73413a801709c6 0x2c38e400d8982 0x400680968017) (w 0x2c3a780110042 0x5540788aee8017 0x51427184bd0012 0x44000874b04ea))))) (q (q (w 0x1d2a005c0050016 0x4005854b0012 0x4fa005c0050022 0x4cc0a284e3097a) (w 0x2400740038006 0x4400186610a96 0xe3a8800b0002 0x62004c0211042)) (q (w 0x100c38e8743041e 0x1d1c00185b50436 0x44000801f0e92 0x4a000c009000a) (w 0x16d420180010012 0x1400880210006 0x70e82 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h32 h44 h58 h59 h64 h79 h92 h114 h116 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u124 := (R (R (R Z3978 u15 15) u60 60) u79 79)
  have u122 := (R u124 (R u121 (R u114 Z2974 114) 121) 124)
  have good : Claims4 f s2608010 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u92 Z1317 92),(R u101 Z2316 101),Z3508⟩,⟨(R Z401 u80 80),(R (R Z1600 u79 79) u96 96),Z2472,Z3724⟩,⟨Z671,(R Z1869 u116 116),Z2850,Z3909⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2070 57),(R Z3207 u122 122),Z4064⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1375 92),Z2353,Z3569⟩,⟨Z465,Z1756,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3784⟩,⟨(R u32 (R u16 Z794 16) 32),(R u101 Z1934 101),(R Z2906 u116 116),Z3938⟩,⟨(R u85 Z1112 85),(R Z2142 u58 58),Z3257,Z4129⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1493 85),Z2375,Z3620⟩,⟨Z496,Z1798,Z2666,Z3829⟩,⟨Z943,(R u101 Z1987 101),(R u121 Z2944 121),(R (R Z3965 u15 15) u79 79)⟩,⟨(R u32 Z1187 32),(R (R Z2195 u44 44) u59 59),(R Z3314 u96 96),(R u32 Z1187 32)⟩⟩,⟨⟨Z177,Z1545,Z2409,Z3666⟩,⟨(R Z533 u15 15),(R Z1839 u44 44),Z2806,Z3878⟩,⟨Z989,Z2043,(R Z3155 u117 117),Z4032⟩,⟨(R u57 Z1251 57),(R u124 Z2259 124),Z3359,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1341,Z2329,Z3514⟩,⟨(R Z405 u80 80),Z1712,(R Z2484 u80 80),Z3742⟩,⟨Z678,(R u101 Z1889 101),(R Z2858 u117 117),Z3917⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2093 121),Z3231,Z4107⟩⟩,⟨⟨(R u1 Z91 1),(R u124 (R u92 Z1430 92) 124),Z2361,Z3575⟩,⟨Z473,Z1765,(R Z2618 u59 59),Z3791⟩,⟨Z883,(R u101 Z1939 101),(R u57 Z2923 57),Z3944⟩,⟨(R u21 Z1140 21),Z2152,(R Z3262 u123 123),Z4137⟩⟩,⟨⟨Z151,(R u32 Z1504 32),Z2379,Z3641⟩,⟨Z504,Z1808,(R (R Z2776 u50 50) u53 53),Z3833⟩,⟨Z954,(R u101 Z1998 101),Z3105,(R (R Z3972 u15 15) u79 79)⟩,⟨(R u32 Z1197 32),(R Z2217 u123 123),Z3320,(R u32 Z1197 32)⟩⟩,⟨⟨Z183,(R Z1549 u96 96),Z2416,Z3689⟩,⟨Z558,(R Z1844 u44 44),Z2814,Z3882⟩,⟨(R Z1010 u28 28),Z2048,(R (R Z3181 u58 58) u64 64),Z4040⟩,⟨(R u121 Z1277 121),Z2264,Z3432,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1364 u28 28) u59 59),Z2340,Z3521⟩,⟨(R u65 Z440 65),(R (R Z1735 u33 33) u50 50),Z2488,Z3753⟩,⟨(R Z720 u80 80),Z1905,(R Z2881 u64 64),Z3923⟩,⟨(R u85 Z1103 85),(R u121 Z2106 121),(R (R Z3236 u59 59) u64 64),Z4114⟩⟩,⟨⟨(R u1 Z104 1),(R (R u92 Z1441 92) u96 96),Z2367,Z3589⟩,⟨Z478,Z1774,(R (R Z2641 u116 116) u123 123),Z3816⟩,⟨(R (R Z906 u17 17) u50 50),(R u37 Z1960 37),(R u57 Z2927 57),Z3951⟩,⟨(R u85 Z1158 85),(R Z2167 u122 122),Z3293,Z4152⟩⟩,⟨⟨Z158,(R u32 Z1513 32),Z2383,Z3653⟩,⟨Z512,(R Z1813 u97 97),(R u114 Z2792 114),Z3861⟩,⟨Z969,Z2017,(R u57 Z3117 57),(R (R Z3980 u15 15) u79 79)⟩,⟨Z1205,Z2250,Z3327,Z1205⟩⟩,⟨⟨Z191,(R u32 Z1557 32),(R Z2432 u79 79),Z3712⟩,⟨(R u16 Z570 16),Z1849,(R Z2829 u53 53),Z3886⟩,⟨(R Z1015 u28 28),Z2052,Z3187,Z4049⟩,⟨Z1294,(R u124 Z2269 124),Z3443,Z1294⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u92 Z1369 92),Z2345,Z3563⟩,⟨(R u65 Z450 65),(R u114 Z1752 114),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3762⟩,⟨(R u32 (R u16 Z789 16) 32),(R u37 Z1911 37),Z2887,Z3930⟩,⟨(R u85 Z1107 85),Z2135,Z3245,Z4122⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1475 85),Z2371,Z3614⟩,⟨Z486,Z1785,(R Z2646 u123 123),Z3825⟩,⟨(R u114 Z929 114),(R u37 Z1974 37),(R u121 Z2940 121),Z3959⟩,⟨(R u85 Z1168 85),Z2188,(R u124 Z3301 124),Z4167⟩⟩,⟨⟨Z163,Z1519,Z2394,Z3660⟩,⟨Z521,Z1819,(R u114 Z2797 114),Z3874⟩,⟨Z981,Z2028,(R u121 Z3138 121),Z4023⟩,⟨(R u57 Z1239 57),Z2254,Z3337,(R u57 Z1239 57)⟩⟩,⟨⟨Z291,Z1566,(R u16 Z2444 16),Z3718⟩,⟨(R Z613 u80 80),(R Z1865 u116 116),Z2839,Z3902⟩,⟨(R u92 Z1026 92),Z2057,Z3199,Z4056⟩,⟨(R (R Z1312 u28 28) u58 58),Z2299,Z3491,(R (R Z1312 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u92 Z1325 92),(R u101 Z2317 101),Z3509⟩,⟨Z402,(R u32 (R u16 Z1609 16) 32),Z2475,Z3735⟩,⟨(R u16 Z672 16),(R Z1870 u116 116),Z2851,Z3911⟩,⟨(R u85 Z1060 85),(R u57 Z2074 57),(R Z3209 u122 122),Z4103⟩⟩,⟨⟨Z87,(R Z1393 u123 123),Z2356,Z3570⟩,⟨Z469,(R u114 Z1757 114),Z2594,Z3786⟩,⟨(R u16 Z795 16),(R u101 Z1936 101),(R Z2908 u116 116),Z3939⟩,⟨Z1129,(R (R Z2143 u44 44) u58 58),(R Z3258 u123 123),Z4131⟩⟩,⟨⟨Z141,Z1496,Z2376,Z3632⟩,⟨Z498,Z1799,Z2753,Z3830⟩,⟨Z944,(R u101 Z1995 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z3969 u15 15) u79 79)⟩,⟨Z1189,Z2197,Z3317,Z1189⟩⟩,⟨⟨Z178,Z1546,Z2411,Z3668⟩,⟨Z542,(R Z1840 u44 44),Z2811,Z3879⟩,⟨Z990,Z2044,Z3158,Z4033⟩,⟨(R u121 Z1268 121),Z2260,Z3412,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1352,Z2330,Z3515⟩,⟨(R u1 Z408 1),Z1723,(R Z2485 u80 80),Z3745⟩,⟨(R u16 Z684 16),(R u101 Z1891 101),Z2859,Z3918⟩,⟨(R u21 Z1080 21),(R u121 Z2096 121),(R (R Z3232 u59 59) u64 64),Z4110⟩⟩,⟨⟨(R u1 Z92 1),(R u124 (R u92 Z1435 92) 124),Z2362,Z3577⟩,⟨Z474,Z1770,(R Z2619 u59 59),Z3792⟩,⟨Z894,(R u101 Z1941 101),(R u57 Z2924 57),Z3945⟩,⟨(R u21 Z1142 21),Z2154,(R Z3263 u123 123),Z4139⟩⟩,⟨⟨Z155,Z1507,Z2380,Z3645⟩,⟨Z505,Z1809,(R (R Z2778 u50 50) u53 53),Z3835⟩,⟨Z956,(R u101 Z2000 101),(R u57 Z3106 57),(R (R Z3974 u15 15) u79 79)⟩,⟨(R u32 Z1199 32),(R Z2219 u123 123),Z3321,(R u32 Z1199 32)⟩⟩,⟨⟨Z185,(R Z1552 u96 96),Z2420,Z3707⟩,⟨(R Z559 u79 79),Z1845,Z2815,Z3883⟩,⟨(R Z1011 u28 28),Z2049,(R Z3183 u58 58),Z4041⟩,⟨(R u121 Z1280 121),(R u124 Z2265 124),Z3433,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1365 u28 28) u59 59),Z2341,Z3524⟩,⟨(R u65 Z441 65),(R (R Z1737 u33 33) u50 50),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3756⟩,⟨Z722,(R u37 Z1906 37),Z2882,Z3924⟩,⟨(R u85 Z1104 85),(R u121 Z2109 121),(R Z3237 u59 59),Z4115⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1449 21),Z2368,Z3591⟩,⟨Z479,Z1775,(R (R Z2642 u116 116) u123 123),Z3820⟩,⟨(R u114 Z922 114),(R u37 Z1969 37),(R u57 Z2928 57),Z3952⟩,⟨(R u85 Z1159 85),(R Z2168 u122 122),(R u124 Z3295 124),Z4153⟩⟩,⟨⟨Z160,(R u32 Z1515 32),Z2387,Z3654⟩,⟨Z515,(R Z1814 u97 97),Z2793,Z3866⟩,⟨Z971,Z2019,(R u57 Z3118 57),Z4017⟩,⟨(R Z1229 u96 96),Z2251,Z3328,(R Z1229 u96 96)⟩⟩,⟨⟨Z284,(R u32 Z1558 32),(R Z2433 u79 79),Z3713⟩,⟨(R (R Z589 u28 28) u44 44),Z1851,(R Z2830 u53 53),Z3895⟩,⟨(R u92 Z1017 92),Z2054,Z3192,Z4053⟩,⟨Z1305,Z2271,Z3447,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u92 Z1370 92),Z2346,Z3564⟩,⟨Z459,Z1753,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3763⟩,⟨(R u16 Z790 16),(R u37 Z1913 37),Z2888,Z3931⟩,⟨(R u85 Z1108 85),(R (R Z2138 u44 44) u58 58),Z3246,Z4123⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1481 85),Z2372,Z3615⟩,⟨Z489,(R Z1788 u33 33),Z2653,Z3826⟩,⟨(R Z930 u81 81),Z1983,(R u121 Z2941 121),Z3960⟩,⟨(R u85 Z1170 85),(R (R Z2191 u44 44) u59 59),(R u124 Z3302 124),(R u85 Z1170 85)⟩⟩,⟨⟨Z172,Z1533,Z2399,Z3661⟩,⟨Z522,Z1821,(R u114 Z2798 114),Z3875⟩,⟨Z982,Z2030,(R u121 Z3143 121),Z4024⟩,⟨(R u57 Z1242 57),(R u124 Z2255 124),Z3339,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z298 u69 69),Z1571,(R (R Z2456 u44 44) u64 64),Z3719⟩,⟨(R (R Z639 u5 5) u15 15),Z1866,Z2840,Z3906⟩,⟨(R u92 Z1029 92),Z2058,Z3204,Z4058⟩,⟨(R Z1313 u58 58),(R u101 Z2304 101),Z3500,(R Z1313 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u92 Z1328 92),(R u101 Z2320 101),Z3510⟩,⟨(R Z403 u80 80),(R u32 (R u16 Z1620 16) 32),Z2482,Z3737⟩,⟨(R u16 Z675 16),(R u37 Z1873 37),(R Z2855 u117 117),Z3914⟩,⟨(R u85 Z1062 85),(R u57 Z2076 57),(R Z3210 u122 122),Z4104⟩⟩,⟨⟨Z88,(R u124 (R u92 Z1424 92) 124),Z2358,Z3572⟩,⟨Z471,(R u114 Z1758 114),(R Z2615 u59 59),Z3787⟩,⟨(R u32 (R u16 Z796 16) 32),(R u101 Z1937 101),(R Z2910 u116 116),(R (R Z3940 u15 15) u79 79)⟩,⟨(R u21 Z1131 21),Z2145,(R Z3259 u123 123),Z4132⟩⟩,⟨⟨Z149,Z1500,Z2377,Z3635⟩,⟨Z500,Z1800,Z2767,Z3831⟩,⟨Z945,(R u101 Z1996 101),(R u124 (R u92 Z3097 92) 124),(R (R Z3970 u15 15) u79 79)⟩,⟨(R u32 Z1191 32),Z2201,Z3318,(R u32 Z1191 32)⟩⟩,⟨⟨Z180,(R Z1547 u96 96),Z2413,Z3670⟩,⟨Z547,(R Z1842 u44 44),Z2812,Z3880⟩,⟨Z992,Z2045,(R (R Z3179 u58 58) u64 64),Z4034⟩,⟨(R u121 Z1271 121),(R u124 Z2261 124),Z3415,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1353,Z2335,Z3517⟩,⟨(R u1 Z411 1),Z1725,(R Z2486 u80 80),Z3746⟩,⟨(R Z718 u80 80),(R u101 Z1895 101),Z2863,(R (R Z3919 u15 15) u79 79)⟩,⟨(R u21 Z1083 21),(R u121 Z2100 121),(R (R Z3233 u59 59) u64 64),Z4112⟩⟩,⟨⟨(R u1 Z102 1),(R u124 (R u92 Z1436 92) 124),Z2365,Z3578⟩,⟨Z475,Z1771,Z2636,Z3810⟩,⟨Z897,Z1957,(R u57 Z2925 57),Z3949⟩,⟨(R u21 Z1144 21),(R Z2164 u122 122),(R u124 Z3291 124),Z4140⟩⟩,⟨⟨Z156,(R u32 Z1511 32),Z2381,Z3651⟩,⟨Z506,Z1810,(R u114 Z2790 114),Z3840⟩,⟨(R Z957 u17 17),Z2011,(R u57 Z3111 57),(R (R Z3977 u15 15) u79 79)⟩,⟨(R u32 Z1200 32),(R Z2220 u123 123),Z3322,(R u32 Z1200 32)⟩⟩,⟨⟨Z186,Z1553,Z2425,Z3708⟩,⟨Z565,Z1846,Z2823,Z3884⟩,⟨(R Z1013 u28 28),Z2050,(R (R Z3184 u58 58) u64 64),Z4046⟩,⟨(R Z1282 u81 81),(R u124 Z2266 124),Z3437,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1366 u28 28) u59 59),Z2342,Z3525⟩,⟨(R u65 Z446 65),Z1749,(R u121 (R u114 Z2516 114) 121),Z3758⟩,⟨(R Z723 u80 80),(R u37 Z1908 37),(R Z2884 u64 64),Z3928⟩,⟨(R u85 Z1105 85),(R Z2112 u97 97),Z3239,Z4117⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1456 21),Z2369,Z3596⟩,⟨Z480,Z1782,(R (R Z2644 u116 116) u123 123),Z3821⟩,⟨(R u114 Z925 114),(R u37 Z1971 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3954⟩,⟨(R u85 Z1166 85),(R Z2169 u122 122),(R u124 Z3296 124),Z4163⟩⟩,⟨⟨Z161,Z1517,Z2388,Z3656⟩,⟨Z516,(R Z1817 u97 97),Z2794,Z3868⟩,⟨Z972,Z2022,(R u121 Z3132 121),Z4018⟩,⟨(R Z1230 u96 96),(R u124 Z2252 124),Z3331,(R Z1230 u96 96)⟩⟩,⟨⟨Z287,(R u32 Z1560 32),Z2435,Z3715⟩,⟨(R u92 Z594 92),Z1853,Z2837,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u92 Z1020 92),Z2055,Z3194,Z4054⟩,⟨(R (R Z1310 u28 28) u58 58),(R u37 Z2278 37),Z3488,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u92 Z1372 92),Z2348,Z3566⟩,⟨Z462,(R u114 Z1754 114),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3769⟩,⟨(R u32 (R u16 Z791 16) 32),(R u101 Z1932 101),Z2893,Z3933⟩,⟨(R u85 Z1109 85),(R (R Z2140 u44 44) u58 58),Z3251,Z4124⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1482 85),Z2373,Z3617⟩,⟨Z492,Z1796,Z2654,Z3827⟩,⟨Z936,(R u101 Z1985 101),(R u121 Z2942 121),(R (R Z3963 u15 15) u79 79)⟩,⟨(R u85 Z1171 85),(R (R Z2193 u44 44) u59 59),Z3304,(R u85 Z1171 85)⟩⟩,⟨⟨Z174,Z1536,(R Z2404 u15 15),Z3663⟩,⟨Z528,Z1822,Z2799,Z3876⟩,⟨(R Z983 u81 81),Z2035,(R u121 Z3144 121),Z4025⟩,⟨(R u57 Z1245 57),(R u124 Z2257 124),Z3341,(R u57 Z1245 57)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1592,Z2462,Z3721⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1867 u116 116),Z2841,Z3907⟩,⟨(R Z1038 u116 116),Z2061,(R Z3205 u122 122),Z4061⟩,⟨(R (R Z1314 u28 28) u58 58),(R u101 Z2307 101),Z3501,(R (R Z1314 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1339 u122 122),Z2325,Z3512⟩,⟨(R Z404 u80 80),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2483 u80 80),Z3739⟩,⟨Z677,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2856 u117 117),Z3916⟩,⟨(R u85 Z1066 85),(R u57 Z2080 57),Z3211,Z4105⟩⟩,⟨⟨(R u1 Z90 1),(R u124 (R u92 Z1429 92) 124),Z2359,Z3574⟩,⟨Z472,(R Z1760 u97 97),(R Z2616 u59 59),Z3789⟩,⟨(R u32 (R u16 Z797 16) 32),(R u101 Z1938 101),(R Z2911 u116 116),Z3943⟩,⟨(R u21 Z1133 21),Z2148,(R Z3260 u123 123),Z4134⟩⟩,⟨⟨Z150,(R u32 Z1501 32),Z2378,Z3639⟩,⟨Z503,Z1801,Z2768,Z3832⟩,⟨Z946,(R u101 Z1997 101),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),(R (R Z3971 u15 15) u79 79)⟩,⟨(R u32 Z1193 32),Z2211,Z3319,(R u32 Z1193 32)⟩⟩,⟨⟨Z182,(R Z1548 u96 96),Z2414,Z3680⟩,⟨Z554,(R Z1843 u44 44),Z2813,Z3881⟩,⟨Z1005,Z2046,(R (R Z3180 u58 58) u64 64),Z4038⟩,⟨(R u121 Z1274 121),(R u124 Z2263 124),Z3424,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1363 u28 28) u59 59),Z2339,Z3519⟩,⟨(R u65 Z434 65),Z1727,(R Z2487 u80 80),Z3752⟩,⟨(R Z719 u80 80),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2880 u64 64),Z3922⟩,⟨(R u21 Z1085 21),(R u121 Z2102 121),(R (R Z3234 u59 59) u64 64),Z4113⟩⟩,⟨⟨(R u1 Z103 1),(R u124 (R u92 Z1440 92) 124),Z2366,Z3579⟩,⟨Z476,Z1773,Z2639,Z3813⟩,⟨Z900,Z1958,(R u57 Z2926 57),Z3950⟩,⟨(R u85 Z1156 85),(R Z2166 u122 122),Z3292,Z4150⟩⟩,⟨⟨Z157,(R u32 Z1512 32),Z2382,Z3652⟩,⟨Z509,Z1811,(R u114 Z2791 114),Z3854⟩,⟨(R Z959 u17 17),Z2016,(R u57 Z3112 57),(R (R Z3979 u15 15) u79 79)⟩,⟨Z1201,(R Z2221 u123 123),Z3325,Z1201⟩⟩,⟨⟨Z188,(R u32 Z1554 32),(R Z2431 u79 79),Z3710⟩,⟨(R u16 Z566 16),Z1848,Z2824,Z3885⟩,⟨(R Z1014 u28 28),Z2051,Z3186,Z4048⟩,⟨Z1288,(R u124 Z2268 124),Z3439,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u92 Z1368 92),Z2343,Z3546⟩,⟨(R u65 Z449 65),(R u114 Z1750 114),(R u114 Z2586 114),Z3759⟩,⟨(R u16 Z788 16),(R u37 Z1910 37),(R Z2885 u64 64),Z3929⟩,⟨(R u85 Z1106 85),Z2117,Z3240,Z4120⟩⟩,⟨⟨(R u65 Z118 65),Z1470,Z2370,Z3613⟩,⟨Z481,Z1784,(R (R Z2645 u116 116) u123 123),Z3823⟩,⟨(R u114 Z927 114),(R u37 Z1972 37),(R u121 Z2939 121),Z3957⟩,⟨(R u85 Z1167 85),Z2170,Z3298,Z4164⟩⟩,⟨⟨Z162,Z1518,Z2390,Z3658⟩,⟨Z520,Z1818,(R u114 Z2796 114),Z3873⟩,⟨Z980,Z2023,(R u121 Z3137 121),Z4022⟩,⟨Z1235,Z2253,Z3333,Z1235⟩⟩,⟨⟨Z288,(R u32 Z1562 32),(R u16 Z2439 16),Z3716⟩,⟨(R u92 Z611 92),Z1855,Z2838,Z3901⟩,⟨(R u92 Z1023 92),Z2056,Z3198,Z4055⟩,⟨(R (R Z1311 u28 28) u58 58),(R u37 Z2287 37),Z3489,(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u92 Z1373 92),Z2351,Z3568⟩,⟨Z463,(R u114 Z1755 114),(R (R u114 Z2592 114) u122 122),Z3774⟩,⟨(R u32 (R u16 Z793 16) 32),(R u101 Z1933 101),Z2899,Z3936⟩,⟨(R u85 Z1111 85),(R (R Z2141 u44 44) u58 58),Z3252,Z4126⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1490 85),Z2374,Z3619⟩,⟨Z495,Z1797,Z2657,Z3828⟩,⟨Z941,(R u101 Z1986 101),(R u121 Z2943 121),(R (R Z3964 u15 15) u79 79)⟩,⟨Z1182,(R (R Z2194 u44 44) u59 59),(R u124 Z3307 124),Z1182⟩⟩,⟨⟨Z176,Z1544,(R Z2406 u15 15),Z3665⟩,⟨Z532,Z1824,(R Z2803 u117 117),Z3877⟩,⟨(R Z985 u81 81),Z2042,(R u121 Z3150 121),Z4030⟩,⟨(R u57 Z1248 57),Z2258,Z3352,(R u57 Z1248 57)⟩⟩,⟨⟨(R Z400 u80 80),Z1597,Z2466,Z3722⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1868 u116 116),Z2849,Z3908⟩,⟨(R u21 Z1044 21),(R u57 Z2067 57),(R Z3206 u122 122),Z4063⟩,⟨(R u92 Z1316 92),(R u101 Z2310 101),Z3505,(R u92 Z1316 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
