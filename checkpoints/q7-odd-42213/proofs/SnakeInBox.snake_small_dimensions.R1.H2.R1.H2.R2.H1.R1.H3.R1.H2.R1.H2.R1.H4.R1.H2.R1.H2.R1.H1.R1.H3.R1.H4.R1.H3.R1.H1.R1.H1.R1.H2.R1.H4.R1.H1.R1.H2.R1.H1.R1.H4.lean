import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2745702 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138553766936676) (lf 57349) (lf 57349)) (lf 401453) (lf 1098999269653364884) (lf 3277079)) (node (lf 918828892453707908) (lf 1098979476296319124) (lf 69825364418591) (lf 3391845)) (node (lf 120407060603027) (lf 1144019321196232862) (lf 7047274537) (lf 10469531676)) (node (lf 55528894341157) (lf 6241787981) (lf 2056419) (lf 139649252048936))) (node (node (lf 4630618117) (lf 3154436111) (lf 794711) (lf 3309867)) (node (lf 7674638256168252833928) (lf 12416639145) (lf 122609976598687) (lf 3482023)) (node (lf 990879889489084556) (lf 55531042021381) (lf 1941739) (lf 10603749406)) (node (lf 1368103) (lf 5436465223) (lf 8389615707) (lf 117659958689846))) (node (node (lf 4764803079) (lf 3288719401) (lf 53332555767837) (lf 3408193)) (node (lf 117110136283283) (lf 434221) (lf 106993846205060452603936802) (lf 3416479)) (node (lf 2214846481) (lf 12027736546106338197510) (lf 1067481769849749676) (lf 1597475)) (node (lf 100617059360903) (lf 8781650092566125265038) (lf 1153060609204256988) (lf 15435874371))) (node (node (lf 11342520455) (lf 3959873587) (lf 139103322218653) (lf 3211601)) (node (lf 47832446984199) (lf 8523341879) (lf 13208364209916567371846) (lf 9664225296)) (node (lf 1008894837821505680) (lf 1044949476048404616) (lf 7449976881) (lf 16912449571)) (node (lf 128105521225897) (lf 5704933395) (lf 17249059040) (lf 139652204838996)))) (node (node (node (node (lf 1335429) (lf 138553901154406) (lf 1335429) (lf 1335429)) (lf 892973) (lf 1761367) (lf 3227941)) (node (lf 96217938911367) (lf 1499191) (lf 140202833862875) (lf 3539301)) (node (lf 837756402579759250) (lf 175926021586976) (lf 7047258153) (lf 123155772080156)) (node (lf 88255274414894044026257412) (lf 7315628109) (lf 1859763) (lf 116560312827956))) (node (node (lf 10000343173) (lf 91277957943850287122137102) (lf 104576584825608357357961242) (lf 3391797)) (node (lf 12013756563) (lf 483379) (lf 1843297) (lf 3252619)) (node (lf 52229017165847) (lf 13758931077) (lf 1941613) (lf 123155906297886)) (node (lf 56628540153895) (lf 7449731143) (lf 16980599003) (lf 12214689846))) (node (node (lf 11208302727) (lf 3288703017) (lf 105180088500219139439820828) (lf 3547567)) (node (lf 12147925125) (lf 1024045) (lf 13134568226422340206628) (lf 3383707)) (node (lf 6509830173) (lf 15503909063) (lf 7449927759) (lf 14228414548)) (node (lf 8486285992611741450374) (lf 5436448785) (lf 1720444884831944766) (lf 1925315))) (node (node (lf 9731907717) (lf 12148170899) (lf 139103053652125) (lf 3359063)) (node (lf 12416360585) (lf 34638576148511) (lf 13208364209366475784230) (lf 123154966773776)) (node (lf 417827) (lf 12175328519692063703106) (lf 1657385142991847472) (lf 98967321215016)) (node (lf 8560118009301034107016) (lf 14295916691) (lf 3227907) (lf 14362173526)))) (node (node (node (node (lf 1597575) (lf 17046683755) (lf 1597575) (lf 1597575)) (lf 11611185293) (lf 52232641372183) (lf 3408169)) (node (lf 1187857) (lf 1396149973036613654) (lf 123710025162911) (lf 3457383)) (node (lf 981886983952621714) (lf 680003) (lf 15638257833) (lf 15771861020)) (node (lf 99517145063557) (lf 14832738501) (lf 16980549845) (lf 126455917625396))) (node (node (lf 11074117765) (lf 16040468655) (lf 14967070875) (lf 3408183)) (node (lf 46732801122323) (lf 12550824091) (lf 141302345490593) (lf 3449251)) (node (lf 122608365592719) (lf 125908377247941) (lf 8389501005) (lf 138549069316126)) (node (lf 88859811084653856798556166) (lf 16040730831) (lf 8389615725) (lf 14227767363))) (node (node (lf 13356032135) (lf 3288670225) (lf 139103053766869) (lf 3227975)) (node (lf 117108525670533) (lf 8388976669) (lf 130307497435301) (lf 3539327)) (node (lf 123705863954589) (lf 118211393151111) (lf 69826438291535) (lf 15033720928)) (node (lf 22542605918217) (lf 14027448465) (lf 140204578824383) (lf 17047249022))) (node (node (lf 11342585993) (lf 6863008549520194945170) (lf 69825498701915) (lf 3440987)) (node (lf 12349341844) (lf 69823216672799) (lf 1044962122311188646) (lf 138548129792016)) (node (lf 1466531) (lf 1695939) (lf 1007667) (lf 116559507521576)) (node (lf 1925293) (lf 1744981) (lf 3350935) (lf 125359358771296)))) (node (node (node (lf 1089541) (lf 3288719399) (lf 14430126278) (lf 3162411)) (node (lf 114910844690577) (lf 104465954168998) (lf 140202699612375) (lf 3375473)) (node (lf 6241394717) (lf 1728707) (lf 893035) (lf 10940039198)) (node (lf 125906229436549) (lf 14832738445) (lf 16443416757) (lf 139650057355316))) (node (node (lf 13221798021) (lf 12819226767) (lf 1810525) (lf 3522871)) (node (lf 12147925139) (lf 483357) (lf 1153045214564941984) (lf 3187075)) (node (lf 999903581552459918) (lf 1630279) (lf 139104127590605) (lf 12080021539)) (node (lf 127005338443943) (lf 13893165199) (lf 1153060609606975724) (lf 15033172035))) (node (node (lf 22541129293829) (lf 1466419) (lf 139103322218709) (lf 3195211)) (node (lf 30238650327059) (lf 4228341791) (lf 9003056068993060733092) (lf 10939924496)) (node (lf 10805813393) (lf 13356277897) (lf 140203773452463) (lf 15436374118)) (node (lf 10920940892388331929608) (lf 123709085556881) (lf 1153061709118423230) (lf 126458065109076))) (node (node (lf 112710479126669) (lf 101716973740197) (lf 52232909938719) (lf 3408225)) (node (lf 1269787) (lf 140200551833775) (lf 7047274597) (lf 10940022812)) (node (lf 55528357437477) (lf 1925339) (lf 2056437) (lf 126455112319016)) (node (lf 1532067) (lf 117112149942421) (lf 3383707) (lf 138553498501216))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139653278580836) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315267629) (lf 1098995421161226388) (lf 3522847)) (node (lf 9961593105864873598982) (lf 9002839869819446395028) (lf 69825364353055) (lf 3424613)) (node (lf 120409073885339) (lf 516145) (lf 7047274537) (lf 13087506460)) (node (lf 55528894275589) (lf 7315529805) (lf 2056403) (lf 100067638165556))) (node (node (lf 2483200005) (lf 7449468967) (lf 794709) (lf 3326251)) (node (lf 1204243) (lf 12416622761) (lf 140202699579551) (lf 3539313)) (node (lf 990878240020267148) (lf 11953868503918561476612) (lf 1958123) (lf 13087522846)) (node (lf 30239724216359) (lf 6376005711) (lf 8523833435) (lf 123157516910646))) (node (node (lf 2617434119) (lf 3288719401) (lf 68725718556749) (lf 3440961)) (node (lf 10537312389) (lf 434205) (lf 15504023779) (lf 3441021)) (node (lf 53328528793617) (lf 14430101703) (lf 1135037413930401964) (lf 1335363)) (node (lf 127005875364007) (lf 1712209) (lf 2089087) (lf 15436636262))) (node (node (lf 1122439) (lf 3691405331) (lf 139103053717709) (lf 3342673)) (node (lf 10256777031044682629126) (lf 4228243487) (lf 13208364209916567371814) (lf 13087408144)) (node (lf 1335331) (lf 127556637982856) (lf 7315529777) (lf 16912769148)) (node (lf 8560081976655523119240) (lf 6107619411) (lf 17249042656) (lf 123159664394326)))) (node (node (node (node (lf 1597573) (lf 139653412798566) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 5839151127) (lf 3211559)) (node (lf 927837190414786694) (lf 1396149973036711974) (lf 123710025195679) (lf 3359079)) (node (lf 981871590655615122) (lf 1597507) (lf 860201) (lf 125354795368476)) (node (lf 99517413531813) (lf 14027432133) (lf 1728691) (lf 117659824472116))) (node (node (lf 11074084997) (lf 11879702695) (lf 14967087323) (lf 3473717)) (node (lf 14161240211) (lf 8254906427) (lf 12986944728738600452128) (lf 3375481)) (node (lf 86441664369572614550798358) (lf 15369674949) (lf 8389501029) (lf 125354929586206)) (node (lf 56627600613383) (lf 7449862223) (lf 16980598971) (lf 15772074038))) (node (node (lf 13355786375) (lf 401453) (lf 123709890978005) (lf 3178821)) (node (lf 14295408773) (lf 1024029) (lf 13134550210374361710628) (lf 3408255)) (node (lf 6509830161) (lf 14430036103) (lf 7449927727) (lf 14362001443)) (node (lf 8486322024707295297670) (lf 6510223377) (lf 1720444884026638398) (lf 16912449603))) (node (node (lf 11342520453) (lf 12550856883) (lf 9298167940976811278492) (lf 3424599)) (node (lf 12416458889) (lf 69823216705567) (lf 131407277777063) (lf 125353990062096)) (node (lf 811043) (lf 1695949) (lf 1657384043480219696) (lf 100066832859176)) (node (lf 10994736881380318609442) (lf 14698602707) (lf 3252619) (lf 15772336214)))) (node (node (node (node (lf 1335443) (lf 17047576702) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 12617996332616565440534) (lf 3424553)) (node (lf 44532435656713) (lf 105015777091751) (lf 140202833862863) (lf 3309933)) (node (lf 1286173) (lf 811075) (lf 15638241449) (lf 138548935098396)) (node (lf 125906229469349) (lf 15906480325) (lf 16980549813) (lf 12080472116))) (node (node (lf 13221601413) (lf 12819226791) (lf 14698569883) (lf 3424567)) (node (lf 46732801187861) (lf 16845856923) (lf 123709890896033) (lf 3473785)) (node (lf 999887088878043278) (lf 125907840311429) (lf 8389500973) (lf 139648580960286)) (node (lf 88859811120685952352403462) (lf 14027448463) (lf 1711436586065690716) (lf 14228676692))) (node (node (lf 891803995215036551) (lf 401425) (lf 121510733455517) (lf 3293511)) (node (lf 117110136348821) (lf 11658900732827557789724) (lf 9003074085041039229124) (lf 85771570872336)) (node (lf 10805829777) (lf 127007486173319) (lf 69826438291503) (lf 15301640227)) (node (lf 10920688686960707141640) (lf 123709085573265) (lf 140203773386943) (lf 117661971955796))) (node (node (lf 1187977) (lf 1482805) (lf 53332690034719) (lf 3178845)) (node (lf 12349243528) (lf 105015911309471) (lf 1071984270166769830) (lf 139647641436176)) (node (lf 1859747) (lf 1794255) (lf 811059) (lf 117659019165736)) (node (lf 1433763) (lf 6241820741) (lf 3449251) (lf 126458870415456)))) (node (node (node (lf 1409359877) (lf 4228259887) (lf 14899929286) (lf 3195179)) (node (lf 7674566190327676371080) (lf 104465887019174) (lf 122610245099679) (lf 3408241)) (node (lf 121506572230805) (lf 1859779) (lf 909419) (lf 92369580261406)) (node (lf 6641602578041397330052) (lf 15906480269) (lf 3080296) (lf 12214362166))) (node (node (lf 7231862348606289805445) (lf 16040583343) (lf 68725987057755) (lf 3277117)) (node (lf 14295408787) (lf 1024059) (lf 1153045214564843680) (lf 3219847)) (node (lf 1318945) (lf 56630687948871) (lf 139104127590573) (lf 12080930868)) (node (lf 100616656707719) (lf 16040845519) (lf 1153060609606975708) (lf 15033983072))) (node (node (lf 1188959098322862084) (lf 3691421747) (lf 123709890928797) (lf 3293515)) (node (lf 47832446984211) (lf 8523341883) (lf 9003074083391570215076) (lf 92368640737296)) (node (lf 15100813469) (lf 15637995657) (lf 1144045712696983758) (lf 1925155)) (node (lf 10920940892388331913224) (lf 15101206673) (lf 1148555359906676926) (lf 14227955796))) (node (node (lf 112710479093893) (lf 101716973625493) (lf 69825364451359) (lf 3490145)) (node (lf 87421711769747) (lf 140200551833759) (lf 7047274597) (lf 92369446043676)) (node (lf 29139809902597) (lf 1053962173398220994) (lf 2007267) (lf 11275165736)) (node (lf 1925307) (lf 121510330671253) (lf 3326217) (lf 139653010145376))))) (node (node (node (node (node (lf 1106053) (lf 15435915366) (lf 1106053) (lf 1106053)) (lf 368677) (lf 9003002017000365523092) (lf 3293473)) (node (lf 87420906365063) (lf 1098977826827436180) (lf 105784551419033653416149022) (lf 3457381)) (node (lf 120407194820755) (lf 516129) (lf 860261) (lf 116558702215196)) (node (lf 88253503491431971867082756) (lf 6241755205) (lf 2056371) (lf 12080144436))) (node (node (lf 4630814725) (lf 4228243471) (lf 1794139) (lf 3457327)) (node (lf 10403094675) (lf 101717040857256) (lf 140202699514015) (lf 3359091)) (node (lf 990879889489035404) (lf 14295867589) (lf 1925347) (lf 116558836432926)) (node (lf 56628003282983) (lf 7449747535) (lf 8523833403) (lf 125356540198966))) (node (node (lf 4765048839) (lf 3288719377) (lf 68725718556701) (lf 3473729)) (node (lf 12147990677) (lf 1024053) (lf 1876069) (lf 3473789)) (node (lf 6509830175) (lf 15503843527) (lf 1957999) (lf 1597603)) (node (lf 127005875298439) (lf 5436465169) (lf 1720444884832075870) (lf 1925187))) (node (node (lf 11342520455) (lf 12282405043) (lf 121510330736797) (lf 3391829)) (node (lf 10805747849) (lf 8523341871) (lf 13208337187768711561254) (lf 116557896908816)) (node (lf 303139) (lf 127557309087880) (lf 1657385143260479568) (lf 17046683683)) (node (lf 8560118005452542083208) (lf 14430150867) (lf 3162371) (lf 125358687682646)))) (node (node (node (node (lf 1204359) (lf 16912449643) (lf 1204359) (lf 1204359)) (lf 11879686285) (lf 6376054855) (lf 3227943)) (node (lf 927837191354318991) (lf 1396149973036711958) (lf 123710025162959) (lf 3408231)) (node (lf 981886983952629915) (lf 565315) (lf 15638257893) (lf 126454307012636)) (node (lf 95119098552453) (lf 14832771277) (lf 1126034062429536434) (lf 123157382692916))) (node (node (lf 13221568645) (lf 12819243183) (lf 14832853147) (lf 3522869)) (node (lf 945853788618653843) (lf 12819325083) (lf 123710025212065) (lf 3408249)) (node (lf 122606352326799) (lf 14295801989) (lf 7315693645) (lf 126454441230366)) (node (lf 56628540203047) (lf 14027448519) (lf 17114816731) (lf 138550679928886))) (node (node (lf 11208351879) (lf 3288670225) (lf 139103322218715) (lf 3342661)) (node (lf 14295670933) (lf 3557138461) (lf 13134568226422339960868) (lf 3441023)) (node (lf 10625756950164884652048) (lf 15503777927) (lf 8523735119) (lf 14362632278)) (node (lf 1384489) (lf 12396644407632502292496) (lf 14093884496544365527102) (lf 16913031292))) (node (node (lf 1122437) (lf 12282388627) (lf 9298154428528259072156) (lf 3490135)) (node (lf 101165808386184) (lf 34638307647519) (lf 1071984270166999238) (lf 126453501706256)) (node (lf 1351843) (lf 1679555) (lf 1007715) (lf 11274838056)) (node (lf 1433773) (lf 14430134419) (lf 3260675) (lf 138552827412566)))) (node (node (node (node (lf 1597587) (lf 139654889193596) (lf 1597587) (lf 1597587)) (lf 15906218125) (lf 122060220809414) (lf 3457321)) (node (lf 82208726765350394861289480) (lf 104465954169010) (lf 123710025097375) (lf 3285391)) (node (lf 2214830107) (lf 1614019) (lf 128108541542568) (lf 139648446742556)) (node (lf 125905424130181) (lf 13758931085) (lf 16443547861) (lf 15772057652))) (node (node (lf 11074183301) (lf 11745419407) (lf 16846119067) (lf 3473719)) (node (lf 46732801122309) (lf 1126004372998078618) (lf 1153045214564942032) (lf 3506553)) (node (lf 999903581619609754) (lf 125908377182341) (lf 68726792429645) (lf 11274616867)) (node (lf 100617059377319) (lf 14966972615) (lf 141304224653533) (lf 14362001475))) (node (node (lf 1122313) (lf 97318390276241) (lf 139103053766813) (lf 3342663)) (node (lf 117110136283269) (lf 1564735) (lf 9003074085041039229092) (lf 86871082516496)) (node (lf 15100813471) (lf 127008023044231) (lf 110621361574202983892762670) (lf 15302156388)) (node (lf 10920940892388331929636) (lf 15101206733) (lf 1153061709118554334) (lf 123159530176596))) (node (node (lf 1384585) (lf 3557187621) (lf 69825498701855) (lf 3318163)) (node (lf 12349341832) (lf 140200551866551) (lf 1071983720075411622) (lf 86871887822876)) (node (lf 1351717) (lf 1925327) (lf 679987) (lf 123156577386536)) (node (lf 1532079) (lf 12544200348022960848916) (lf 3514795) (lf 15033262176)))) (node (node (node (lf 2483101701) (lf 7449485359) (lf 122060220809414) (lf 3244331)) (node (lf 7674638256168252850316) (lf 101717107974313) (lf 140202699612319) (lf 3441009)) (node (lf 121506572181645) (lf 1613893) (lf 876643) (lf 98966650126366)) (node (lf 8412490009117514285188) (lf 8707854109071898083468) (lf 2056315) (lf 13087719478))) (node (node (lf 1105927) (lf 16040452239) (lf 68725718605909) (lf 3350935)) (node (lf 99516339626131) (lf 8389091381) (lf 1153045214430625952) (lf 3375485)) (node (lf 2214846493) (lf 56630687883271) (lf 130307497500845) (lf 12214255651)) (node (lf 127005875314855) (lf 14966972559) (lf 1153060609606910172) (lf 15301640259))) (node (node (lf 9731907719) (lf 3959857203) (lf 139103322218701) (lf 3342667)) (node (lf 30238650327047) (lf 4228309039) (lf 9003074085041038983332) (lf 98965710602256)) (node (lf 123705863938193) (lf 127557309087940) (lf 1076488969238724782) (lf 1335403)) (node (lf 128104447402149) (lf 1008921229322190992) (lf 141304359002337) (lf 15772319828))) (node (node (lf 112711552966797) (lf 828761849185206420) (lf 69825364418639) (lf 3514795)) (node (lf 102815008792731) (lf 860289795624386718) (lf 57731273498665) (lf 98966515908636)) (node (lf 55528894308389) (lf 1679437) (lf 2007251) (lf 15771959336)) (node (lf 1053944579064430754) (lf 1098999269653364932) (lf 3293455) (lf 126459138850916))))) (node (node (node (node (node (lf 1204357) (lf 15772467302) (lf 1204357) (lf 1204357)) (lf 7315234853) (lf 1098999269653250196) (lf 3178789)) (node (lf 113810124972175) (lf 1098979476296204436) (lf 123710025195735) (lf 3506533)) (node (lf 120409073868947) (lf 401441) (lf 7047258153) (lf 117658213859356)) (node (lf 88255274378863047984037892) (lf 7315497029) (lf 1859795) (lf 13087703092))) (node (node (lf 9463472261) (lf 7449600047) (lf 6376104027) (lf 3375413)) (node (lf 14161191059) (lf 516155) (lf 9371954918371161129118) (lf 3391859)) (node (lf 1302559) (lf 15369609413) (lf 2056427) (lf 117658348077086)) (node (lf 30239321546759) (lf 6375989319) (lf 17114833147) (lf 126456051843126))) (node (node (lf 9597689991) (lf 401455) (lf 68725718491165) (lf 3522881)) (node (lf 14295474325) (lf 368669) (lf 13134568226422340206660) (lf 3359103)) (node (lf 2214830097) (lf 13893165191) (lf 8523735143) (lf 14227767331)) (node (lf 6715398561535624495238) (lf 6510223437) (lf 1720444884832075838) (lf 1597547))) (node (node (lf 9731907717) (lf 12550840499) (lf 139103053717661) (lf 3490133)) (node (lf 12416458901) (lf 8523341855) (lf 13208364209916567142438) (lf 117657408552976)) (node (lf 319523) (lf 127557309071496) (lf 1657385143260479536) (lf 17046986878)) (node (lf 8560118009301034123400) (lf 14698586323) (lf 3187075) (lf 126458199326806)))) (node (node (node (node (lf 1335431) (lf 16913358972) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 6376054807) (lf 3375401)) (node (lf 927837191354310790) (lf 1396146124410372118) (lf 140202833862871) (lf 3424615)) (node (lf 981886983818403986) (lf 581699) (lf 128108608659625) (lf 10469859356)) (node (lf 125905692598437) (lf 15906513101) (lf 16980549861) (lf 125356405981236))) (node (node (lf 10000375941) (lf 11879702671) (lf 14967070931) (lf 3359031)) (node (lf 1220629) (lf 16845889723) (lf 141302345490641) (lf 3424633)) (node (lf 122608365609119) (lf 15369543813) (lf 7315693613) (lf 15771877406)) (node (lf 88858040197222780681601030) (lf 14966989007) (lf 2072701) (lf 139650191573046))) (node (node (lf 13355835527) (lf 401449) (lf 123709890977949) (lf 3211591)) (node (lf 99516339626117) (lf 8389042205) (lf 130307766132901) (lf 3473791)) (node (lf 10805829789) (lf 127008023109831) (lf 8523735087) (lf 15033172003)) (node (lf 26940786663461) (lf 15101206735) (lf 141304358756543) (lf 17046683715))) (node (node (lf 11342520453) (lf 12550824083) (lf 1826911) (lf 3539287)) (node (lf 10738630792) (lf 69823216672815) (lf 1071984270166999206) (lf 15771762704)) (node (lf 1368227) (lf 1794253) (lf 1007699) (lf 13087604776)) (node (lf 1532077) (lf 8043744303020015894674) (lf 3293443) (lf 139652339056726)))) (node (node (node (lf 873787397950718084) (lf 1433647) (lf 14899929298) (lf 3522857)) (node (lf 114909770817679) (lf 101167352135846) (lf 140202833862815) (lf 3342703)) (node (lf 2214830101) (lf 1630403) (lf 1925227) (lf 10603487262)) (node (lf 125906229502117) (lf 15906611405) (lf 16443547829) (lf 138550545711156))) (node (node (lf 13221666949) (lf 16040452263) (lf 9224371956933029675162) (lf 3506487)) (node (lf 10537312403) (lf 483381) (lf 1013431976714698912) (lf 3539321)) (node (lf 999903581619609742) (lf 8412670172895966150788) (lf 110016824868412175078228012) (lf 11275624488)) (node (lf 96218610196615) (lf 16040714439) (lf 9445872513900345131228) (lf 14362894422))) (node (node (lf 22541129293831) (lf 97318457409680) (lf 123709890928845) (lf 3162443)) (node (lf 7822230220957683957892) (lf 4228341815) (lf 8707908163813707907236) (lf 9663963152)) (node (lf 123705863954577) (lf 8486466157489704943750) (lf 140203773452495) (lf 15435874339)) (node (lf 10920940888539839889416) (lf 14027432081) (lf 1153061709118554302) (lf 125358553464916))) (node (node (lf 86321394720901) (lf 1387137825643986964) (lf 69825364451415) (lf 3342687)) (node (lf 101165808386184) (lf 105015642808479) (lf 1908841) (lf 10469269532)) (node (lf 29140078370853) (lf 1794243) (lf 1666398938913718322) (lf 125355600674856)) (node (lf 1925295) (lf 121510330785941) (lf 3547567) (lf 15772418144)))) (node (node (node (lf 4630585349) (lf 4228243495) (lf 712789) (lf 3260715)) (node (lf 7674638256168252850312) (lf 12416639157) (lf 140202699579599) (lf 3457393)) (node (lf 990879889489084564) (lf 55531042086981) (lf 1007723) (lf 100066161770526)) (node (lf 8412526037914533249156) (lf 1695823) (lf 8523849851) (lf 116560447045686))) (node (node (lf 2617319431) (lf 1450033) (lf 68725718605853) (lf 3375425)) (node (lf 117108525670547) (lf 8389091357) (lf 6913040483) (lf 3391869)) (node (lf 53328528793629) (lf 12027664488512300269574) (lf 139104127393965) (lf 12215148598)) (node (lf 127004935774343) (lf 16040714383) (lf 1139548161054703836) (lf 15302418532))) (node (node (lf 9731907719) (lf 3557187603) (lf 123709890863261) (lf 3178833)) (node (lf 47832447049751) (lf 4228309023) (lf 1892455) (lf 100065222246416)) (node (lf 15100813457) (lf 114362498449544) (lf 1144045712696787118) (lf 1925283)) (node (lf 128105521160359) (lf 1728595) (lf 17249059068) (lf 138552693194836))) (node (node (lf 918828891648401540) (lf 1098979476296319140) (lf 52232641437727) (lf 3342691)) (node (lf 120407194837147) (lf 1144019321196298414) (lf 860263) (lf 100066027552796)) (node (lf 55528088969221) (lf 5436448837) (lf 2007219) (lf 138549740404776)) (node (lf 3288703013) (lf 990909030104334484) (lf 3522833) (lf 15772450916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x205e3e984210fa9 0x108c40cc41f0fc5 0xa6a40bc8171037 0x15fc143481d8b16) (w 0x99414a427d84fa 0x207e0c8827c850f 0xbc4410c59f0b91 0x15be2b785c89047)) (q (w 0x1a6c340c6c10d01 0x17042bc85bc904b 0x170624f84148b7b 0x18ba334c6c90cd1) (w 0x1b0435f48278d92 0x135c2bd84dc8d7f 0xbbc0d1828a89af 0x181c30e818703d6))) (q (q (w 0x17942f485e70bd6 0x162427741878006 0x17962a385c689bb 0xa322f3c5830ba9) (w 0x18dc414c5c90ae2 0x19b42f985f50d9a 0x122c1bd45f38cd6 0x15f41ff45f5892a)) (q (w 0x160c20043ff880e 0x18de12d828c880f 0x1b24363466b81be 0x20ae1a1841a8cdb) (w 0xcb4201482d891a 0x1afc34d482f81aa 0x20ce2b285b31063 0x20d611982930395)))) (q (q (q (w 0x138241bc15501e9 0x1b243554839897e 0x334200483b8d8e 0x20fe2d385ba907b) (w 0x1a962fc86a50aed 0x15a2420c5dd107d 0xd2c029484389fe 0x211e17d8294908b)) (q (w 0x134a332c6c10cc9 0xd2427848498a26 0x19ee33e867a9097 0x105a426c3490831) (w 0xc941fe484f8922 0x214e2d385b890a3 0x128c42ac34b0835 0x21662cc883c90af))) (q (q (w 0x215242dc2e10b91 0x1b2431f485d891e 0x218627d87f090bf 0x1c12431c8270c7d) (w 0xa2a432c6fd019a 0xffa110c2250442 0x96c13b4225864a 0x1dc4066876890cf)) (q (w 0x21ae251841a90d3 0x21b63cc80cd0fc1 0x196a437c5471085 0x7ac1b486210cea) (w 0x304134828090e3 0x21d61a5801690e7 0x17c60f585f10c45 0x1002311c57d0831))))) (q (q (q (q (w 0x6ec14c487787ca 0x21ee136829490f3 0xc2243ec5930b75 0x128c20b487f85aa) (w 0x1dcc151878a9103 0x22160a780ee9107 0x219406280c70f11 0x119c2c8840090cb)) (q (w 0x1da41508782910f 0xa8c14f876a9113 0xe2c1b248899112 0x82c0fe488b86c6) (w 0x18a636086288417 0x22363bd82a10f51 0x1062447c57d0b75 0x9b400b48918696))) (q (q (w 0xbd617a81fc9127 0xc24363c85f0d8d 0x199e33e866690bf 0x16ea33ec31710e9) (w 0x53c39448758962 0x5bc0f2489582b6 0x14a42de489782da 0x226e35886ae9133)) (q (w 0x227e2cd889d8c86 0x121c42a48a18612 0x55422c84b89147 0x229e0ad80ee914b) (w 0x1a2a454c4910835 0x168c2e448ab8d92 0x22be2c58296915b 0x9fa458c5a9086d)))) (q (q (q (w 0x18840f548b38b16 0x164422c88408c43 0x55424b84ba916b 0x22e6230887c916f) (w 0x6f41a68893052d 0x22ee2bf85b69127 0x151c2fc868b09c1 0x1c6439180168bf3)) (q (w 0x5c414b873e8d17 0x164c140472382de 0x1ac436148bd84ca 0x23062328224917f) (w 0x3ba461c2c30e0d 0xb8414548c580e6 0x232616287de918f 0x19ba465c0c301ed))) (q (q (w 0x233631c84130bee 0x752467c32b09b1 0xb9c18448d182ea 0x169c2ea48d3828a) (w 0x1b34358863291ab 0x17a2319c5c90516 0x235e001861d0d52 0x134c26c82130a85)) (q (w 0x184e358861291b3 0x236e07f8455086d 0x134a46ec26703f9 0x16ac2c648df8a72) (w 0x15cc145426f84de 0x238e12d828a91c3 0xbfa472c17d0995 0x239e09b8133055a)))))) (q (q (q (q (q (w 0x1632474c2690159 0x9ac2c648eb8b5a 0x23be0be81d491db 0x9ac0fe48f18a0e) (w 0x23d62cf85b291e7 0x18ca47bc2e111c5 0x16a42c6463385c2 0x23ee29587a491f3)) (q (w 0x76247ec24f0611 0x17a400148ff849e 0xe1c2d945e98bd6 0x2406132827e8bd7) (w 0x18e230bc5f70c2d 0x6e40fe46398bee 0x17de2fb862c8373 0x7aa316c8d703d5))) (q (q (w 0x15b4263461d8c3a 0x1a7e350869e91af 0x16b424e80ff086d 0x95612a81fc8b5b) (w 0x23c2137c3ed04dd 0x2a41384903849e 0x1de03b812484e3 0x1352482c2590509)) (q (w 0x15c42e449078a76 0x1852485c8c71213 0x12742ed46158d42 0x243e07f837a921b) (w 0x175a488c2df0521 0x96c14749138b4e 0x245e19a84d8922b 0x105a48cc2fb0bb5)))) (q (q (q (w 0x3ec08f491b88de 0x247e07d80ac923b 0x24861f4826d017e 0x18be31786c90c1d) (w 0x3c2364c4670801 0x4ec0784923829e 0x249e16f88e2924b 0x16ca494c2e70b91)) (q (w 0xf9420b492b8a56 0xacc158858c925b 0x24c611a808a925f 0x216a499c07501ed) (w 0xb1440a49358b3e 0xc244318290926f 0x4d41dc890e90c7 0x17d618b85f5026e))) (q (q (w 0x24a2487c491096d 0x15cc26449398902 0x8d4047493b84ee 0x13842b685cc846b) (w 0x24f62a385c48b9b 0x24fe0f681ef0601 0x7f24a0c4c309e1 0x123420a45598ab2)) (q (w 0xfac24384149287 0x251e1f68418928b 0x9f24a4c051052d 0xedc2af494b82ea) (w 0x253e1088124929b 0x15462a8855310e1 0x1a724a8c4c309dd 0x8cc0e449538d62))))) (q (q (q (q (w 0x162c457829512ab 0x256602480f492af 0xa5c14a894912a9 0xac14149558832) (w 0x208a4adc0c901ee 0x20942b3495d8902 0x25862b684e092bf 0x11744b1c3d50979)) (q (w 0x1a0e358868292cb 0x12ea348c6a10d21 0x1c8c4aa49678922 0x1a16350868492ab) (w 0x25a607a802901e1 0x1aba4b5c0c504f9 0x3f415a48bf917e 0x25b618e835e81fb))) (q (q (w 0x25be014802b04f9 0x82a4b8c5470fb1 0x12c278420b845a 0x25ce0668402845b) (w 0x20c62d988310ad5 0x15ee2bd858904fd 0x25d62cc83e512e5 0x106a4bbc38f0979)) (q (w 0x71414b4979891e 0x25f612886f292f7 0x12ea17ac2f905e9 0x8cc14b497f8786) (w 0x172a119c265050e 0x12fc27146c78d8e 0x260e1a683649303 0x105a357c9530d5d)))) (q (q (q (w 0xb5414c4953891e 0x151c2b349858342 0xb542a285da930f 0x191e32486469313) (w 0x4924c5c2f5050d 0x12fc272498d8062 0x26461328280931f 0x16324c9c0870781)) (q (w 0x1ac43474995814e 0x1ac614487228d1f 0x12e24cbc4590801 0x1924301499988de) (w 0x266e2cf85c68c07 0x24e24cec2cb0de9 0x2674398499f8b3e 0x1eb416586fe933b))) (q (q (w 0x2024165870c9343 0x26962c582809347 0x20f60668459107a 0x217a4d3c6470611) (w 0x211a42fc99f05ce 0x160426d484784ca 0x1cb406f87a69353 0x26b624088209357)) (q (w 0x24c211ac04d0469 0x148c2ad4931809a 0xd5e18b83568ab7 0xfba2aec5230ab9) (w 0xc5419b43ef8632 0x71e0b781c6866f 0x7220e5c16f0395 0x148c2af41c982de))))))) (q (q (q (q (q (q (w 0x150629085408abf 0x6722a1c5210a85 0x5b40cd419d82da 0x67e0b6819e8337) (w 0x9c241ac16f1069 0xa7c42342718562 0x82e0b6820a908f 0x14da4a6c5231299)) (q (w 0x59c0d745378a32 0x6ce0b381b2835f 0xcfa0d8c1670361 0xc3c1a0433f861e) (w 0x6160b281848683 0x1552191c30d0645 0x147426045558a36 0x6260b281888983))) (q (q (w 0x241a467c595119d 0x165448b49078b1e 0x25ce2cc8972922f 0x17d2488c0df1221) (w 0xc5c44945f582a2 0x154628d85509127 0x61a4aac28912a9 0x17bc001418782ca)) (q (w 0xe2f680028bdf 0x7aa2f6c61903d5 0x187c0f546198c36 0x8a6312822883d7) (w 0xda230dc65706d1 0x196c1b4461f8cb2 0xda632e83688c4b 0x1302214c6710851)))) (q (q (q (w 0x1a9c2bb44c18cfe 0x1a8411445778d82 0x17fe32485fe8453 0x186a2f6c6b90bd9) (w 0x1aec30c461b8d72 0x187e35d861e8c33 0x1832304c6a90c11 0x1aa4328460d8d52)) (q (w 0xe34a80028c93 0x17f20f5c69503d5 0x19d430245fd8cea 0x194633a86528c0b) (w 0x18922f7c6750bdd 0x18f42fd46258cea 0x18f63e480168bf7 0x5a1b8c371002d))) (q (q (w 0xc5400b43198632 0x194e3a08016862b 0x5a32bc7c7002d 0xc5c00b430b8616) (w 0xc6e18d8016862f 0x5a1b6c36d002d 0x1dbc00b437786ee 0x196e3df80168cb3)) (q (w 0x5a32ec7b3002d 0x1f4400b46718f9a 0x19fe3db80168ceb 0x5a34ac79d002d) (w 0x1eec00b46a18f86 0x1aa63c380168d4f 0x5a35cc6e3002d 0x541bd40178e06))))) (q (q (q (q (w 0x1aee3a2837a802b 0xdea005c00b06f5 0x1d7c35d40118022 0x18f63af863c86f7) (w 0x194a138c17104e1 0x1d7432b465382c6 0xc2e3a1830a8caf 0x130218dc1730635)) (q (w 0x1cdc32c44c182d6 0x196e3aa865a8cb3 0x19c232ec7490cb9 0x1d9c33a46718ec6) (w 0x19fe3a6867e8ceb 0x1a8234ac73f0d29 0x1d4435346a18eb2 0x1aa639d86a88d4f))) (q (q (w 0x5a35cc6d90d71 0x15cc13b40178df2 0x1b060be893a8d77 0x228236cc17d0999) (w 0xcb418c46e385ce 0x116420083ff07d2 0xb1438947038b22 0x37c146473f8586)) (q (w 0x6f4278474185be 0x122424980108e8b 0x10042c185ba8edf 0x19aa3c3c4590b22) (w 0xbd414a479d85e2 0x176411d82fc8f67 0x18923dbc5a711aa 0x1e4223cc47f08f2)))) (q (q (q (w 0x96c3a047bb8a8e 0x1f0e12988a08f7f 0x200a3e3c5050f1d 0x14143d247c98a0a) (w 0x1f4628288008f9b 0x1bf249dc5050fad 0xc624d7c2c50596 0xc524d8c8af0376)) (q (w 0x26ce1ff885907d2 0x1012357c6af0ad5 0x169442d49b5863a 0x26e601a827e936f) (w 0x16ca325c64b0645 0x1a0435f84c90ada 0x26f610985409377 0x18b60d281ab0c59))) (q (q (w 0x6724dfc5a70bb1 0x9fc14080350426 0x27062de85bb0b0a 0x12fc2a381a909c5) (w 0x11c623888ac9387 0x26024e2c5830831 0x146c2b349c78352 0x5940ea49c98a32)) (q (w 0xfac46d49cb82ce 0x2b246dc5a90936 0x3ec4e6c26907da 0xd2427a40bd817a) (w 0x18943498536939f 0x1a4e131828c8a6f 0x214a4e8c6150d65 0xe5c2a049d38a52)))))) (q (q (q (q (q (w 0x275e043809c93ab 0x7ae16981eb0c75 0x1392169c46f0b91 0x276625f863b8352) (w 0x10024edc34706bd 0xe5c2dd49dd81a6 0x27861a185c093bf 0x1382428c46310a1)) (q (w 0xa2a4f1c4bf0a8e 0xbac2e449e58ae2 0x5ac264875285d7 0xd2438649e782ca) (w 0x4ae301812a93d3 0x131a301c66d1051 0x1ef43e589eb8a56 0x16ca4f6c30d0626))) (q (q (w 0x128420d49ef8a3e 0x20be2cc882e93e3 0x27ce10d821d0b8d 0x279610d821913ca) (w 0x13224fac3490829 0x15cc27249f78a3a 0x27be28c89ee93f3 0x27ee0b3816503ad)) (q (w 0xdfc46bc8d70b65 0x8644c049fd8a6a 0x1a1435949ff843a 0x280e16a828a9403) (w 0x1332502c4bf098d 0x16ea1c4c3850712 0x1712503c2850b0a 0x1722504c51f0a36)))) (q (q (q (w 0x281a505c2db0b4a 0x16643ef4a078b26 0x283e1a484ec941b 0x27da508c5290b6d) (w 0xe418a49f78a32 0x8e01181d69427 0x2c00a80110cb5 0x28362c98a0c942b)) (q (w 0x284a4e8c9d103b5 0x11bc20d4a1382da 0x28660ba84cc942f 0x25250bc339142d) (w 0xb8c18440838106 0x286e2d285c6812b 0x2876201839108d5 0xc5a50fc6910d65))) (q (q (w 0x9243104a21802a 0x4433f4a238482 0x28963f580150016 0xc22439c59910e5) (w 0x209c30146c78d8e 0x271c1d484e48c07 0x289e0d484bf09fa 0x106a514c3e513e9)) (q (w 0xd241b24a2b8672 0x28be0088a12945b 0x28c63f084a30e49 0x172a485c66d1215) (w 0x5b413f4a338a8a 0x161c2784a3582e2 0xd2c5104a37883a 0x30418b4a218686))))) (q (q (q (q (w 0x20be1f2882e9473 0x28ee1eb832906cd 0x106a51ec5a10b65 0x128420a4a3f8692) (w 0x17c1b24a418686 0x222c19b83629487 0x5c447c837a948b 0x180a47cc31b062e)) (q (w 0x8dc0e3460385c2 0x28ea0e3c4f109da 0x222c1ee4a3b80d2 0xb41ae4a4786ca) (w 0xcdc1ae4a4986ca 0x26e64dc82809497 0x16fa526c1a903a9 0x29461c78a4f871a))) (q (q (w 0x2354529c23b0ab9 0xf5c1af4a55937e 0x159a034c0690652 0x1a7c2648981039e) (w 0x29661f6831894af 0x171252dc3c30955 0x1e40924a5d8b3e 0x29861fd828494bf)) (q (w 0xc2204ac2450129 0x18240c2424593fe 0x298e022833e93ff 0x299616e81ad0515) (w 0x299e1d283a109c1 0x672534c4990829 0x3840d84a6b8656 0x29be1e784ba94db)))) (q (q (q (w 0x8e40454a71892a 0x122c539c1350266 0x15dc3654a7586e6 0xe6408e80808aef) (w 0x26c04f820d005e 0x1b2e1a489468733 0x29de03680c901ed 0xffa256c4ad10e9)) (q (w 0x199c1fa487588b2 0x12411646678d0e 0xa5c02480f2845b 0x29e61f288908d0f) (w 0x1dda53dc529098d 0x19c07b4a7d8a0a 0x2a06457841894ff 0xc62541c3cb0ad5))) (q (q (w 0x54c07a4a8580c6 0x151c2e54a8780ba 0x2a2e17384751513 0x3ca459c57d1165) (w 0x29aa4b7c0c912de 0xf9420c4a6b865a 0x2a3e53583fe951b 0xff24f5c4bf13d5)) (q (w 0x13e42644a918656 0x5a41454a93897e 0x209c3554a9582ce 0x2a6619683fc952f) (w 0x2a6e2188433082d 0x1c82465c06b1195 0x104a54ec70101fe 0xc2a2f9c4810be6)))))))) (q (q (q (q (q (q (q (w 0xb2c3804a9f814a 0x1f2a551c15b1543 0x55425c4aa59542 0x2a7e0658a9e954f) (w 0x344554c32d07fd 0x2aae21187b081a3 0x1002556c7cb0b22 0x10cc5558aaf953e)) (q (w 0x131a556caad085a 0x1414558c59b1402 0xa12559c313061a 0xb0c0ca87850192) (w 0x40c08387010616 0x64c14241038562 0x4243c280a50152 0x12da054c1130586))) (q (q (w 0x4260ae810787b6 0x41a158c42d0862 0xac438080a902ae 0x1b84127876d0206) (w 0x1f3c17087c30612 0x1ee421684311082 0x1ef432387cb155a 0x1ed2054c5291566)) (q (w 0x2a443d8841f13ea 0x1ada081c4ff0f82 0x1ef4081859b0152 0x10c421685291566) (w 0x10b421a85bf0866 0x10cc55740a98f96 0x51c54e4103885a 0x10c408342b18282)))) (q (q (q (w 0xac437089f5885a 0x2ab43dc80a90276 0x107c20b87b48153 0x1ec42188433153b) (w 0x1e6c3e580a90b22 0x2ab627f859a8153 0x2aca54eca9d0f61 0x2ad63de8aaf8a56)) (q (w 0x10cc54eca9d0b2a 0x1f0a55bc0a90862 0x27d437082b109fe 0xd243e08aa102b6) (w 0x1ec420f87b5082a 0xb7c21884330206 0x2adc054879b0e42 0xac620f87b08153))) (q (q (w 0x2a442787b50206 0x1ed2054cab70866 0x1ee454d81038842 0xd1427640a98152) (w 0x142426549f58aae 0xa8c0c9827c9537 0x4ae095866e9543 0x2ad2337c3e51101)) (q (w 0xb143c289730656 0x22ac4f14ab787ca 0x106255cc59b0d56 0x100c1968abb9442) (w 0x2adc3e5859108c6 0x2a7c1f287c50e86 0xcb41928aba956f 0xf9454f8ab707fe))))) (q (q (q (q (w 0x10843da84230f62 0x2a43e287430f72 0x123c41087ce956f 0x1ec0924abb88de) (w 0xc2c085800b157b 0x5540854abf8f8a 0xf540054ac182b6 0x2b0e248882d096e)) (q (w 0x2b1624683cf096d 0x2b0c08580c3157d 0x2afe56287c50616 0x1f04561c4c3141d) (w 0x142428185450f7a 0x50437186c709ee 0x11bc248824d0e42 0x12dc170876d0dc2))) (q (q (w 0xf543e7807500e6 0x2ac00a895301de 0x1f145628abf014a 0x2b1e55987bc957f) (w 0x12b42de858f0a52 0x2a8c3e584170962 0x2b0408680ab0566 0x2a8e55f815b02aa)) (q (w 0x37c188830f0be5 0xc3c09584128be7 0x8943d8412b8622 0x2a743e54abf883e) (w 0x107c3d884010e06 0xb7c06f812b08de 0x2b0439080a50156 0x3e43a1813b02aa)))) (q (q (q (w 0x3ba07ccaa30f6a 0x1d4152412b805a 0x26cc54ec0ef01e2 0x2a7c1ff8743065a) (w 0x1e6c0548ab701f2 0x2a455187b50562 0xc2a07ccab70f36 0x1ed254fc0150016)) (q (w 0x117c5524aa3883e 0x1ed4416801508ba 0x3ba552c7c5083e 0xc2c5608ac980da) (w 0xa9407b4aa5954a 0x136c01581950332 0x7bc20185430b0e 0xc2c560810f066a))) (q (q (w 0x100a565c5950152 0x2b2c0558acd8656 0x1f2c55787bd0b2a 0x1ec422c845708b6) (w 0x2a455b80f9154a 0x2a9616187848153 0x46c18587010192 0x29607c80a9014a)) (q (w 0x2a620f882d0f69 0x2a6a07cca010995 0x46e189830d02fa 0x71e1a484c3038d) (w 0x140c28487c10f7a 0x166a54dc76d09ee 0x84c0cd4ab78d5a 0x2b3e03a80f29597)))))) (q (q (q (q (q (w 0x18ea568c55709e9 0x1012569c313061e 0x119c2df440589a2 0x29245254ad58b22) (w 0x3e607c859a9497 0x2aa256bc591132d 0x2a554c0cb08ce 0xd9c1b183ad14a2)) (q (w 0x30c03380ee94a3 0x49401380ee95b3 0xd2427940278186 0x2b760618ac895b7) (w 0x12ea56fc15514e1 0x17dc3444ae187a6 0x2b961a1841895c7 0x100a573c1531189))) (q (q (w 0x1002574c4010722 0x1ac0794a1d943a 0x2bb603680f295d7 0xc22415c4a11055) (w 0xb143c24aef849a 0x37c466866a95e3 0x123c39087b505be 0x11bc188830f092e)) (q (w 0x167c2bb893495e7 0xc442378af30f9e 0x25fa57ac25b0626 0xcbc26c497f8276) (w 0x18c07a4af78332 0xd461a8841a95f3 0x2bee16f81450611 0x12e22d8c5b1098d)))) (q (q (q (w 0x20942b24afd82b6 0xb0c3804825898e 0x12e2580c0c715ff 0xb841464b0382a2) (w 0x1762583c25b160b 0x25ca584c5d514a6 0x2b32585c0cd134a 0x16444284acd8b2a)) (q (w 0x43a586c3e510a3 0x1b2221ac5ab086a 0xf94587c591018e 0x1f0427d87bc9623) (w 0x29453c8aaa9627 0x10d42dd4b158206 0xd8a21ac59108b2 0x3345524b17869a))) (q (q (w 0x1c840aa806301de 0x17743e782e10be6 0x1e6c052800d086a 0xac458a87b90e02) (w 0x130c0df84f0886b 0x18c0774aa5869a 0x107c3d880c71633 0x1ee421a80a502b6)) (q (w 0x12440854435962a 0x14e4563410b8862 0x166c50f84e0958f 0x25de4bb85bc943f) (w 0x2242563c529158d 0xacc56385bf0afa 0x42c088801108c2 0x1f142188491091a))))) (q (q (q (q (w 0x10d43da8855001a 0xace58a87b9014a 0x107c3d8885915e1 0x1ed421684330f96) (w 0x124442a44359146 0x42c0628784958f 0xd2c077841b15ea 0x26ba085c063001a)) (q (w 0x107c3d880cd018e 0x34560810b0f6a 0x1f2c560806301de 0x1ee41598435001a) (w 0x2963cd80a5162a 0xd7a085c3d5096d 0x10d61ea82b3864e 0x334560c32b07fd))) (q (q (w 0x2bd61f28a9095e3 0x2a6a58ac3e510b1 0xd741b3804b00ea 0x2c76355859a9637) (w 0x1db45698b1f9156 0x2e44e64b218f82 0x20b44518010939b 0x2c961f484009647)) (q (w 0x2a7a593c3e51099 0x3da54fc7c50022 0x2ca603a80cd0546 0xd7a595c48d06a1) (w 0x10d45914b2d87aa 0x2a8c21ac0630696 0xf3c4ed4b2f8f8a 0x112c22b832b153e)))) (q (q (q (w 0x18c59787b115e2 0x2cc610a8542965f 0xc640cc803b09b6 0x11644b9858707d2) (w 0x2bc422b832b019a 0x144c5904b338b2e 0x135c590c4f70a1a 0xd0c5514b359662)) (q (w 0x1e6a59bc3cf06be 0x113421b4b399642 0xec26c8b350b02 0x121c18580c90332) (w 0x165c05289cd07d6 0x2ccc3d88b37153e 0x2ce43cd8743165e 0x2cbc59987b11546))) (q (q (w 0x2c841b34b358e86 0x2c863cd8b3507aa 0x2a8e18589cd1545 0x2ccc3d88b21065e) (w 0x2c8659780a50e86 0xac4599c3e91599 0x2e44e687b5166b 0x2cbc590806d0616)) (q (w 0x130c26c4b21814a 0x2cde24a84b6965f 0xb842f9872102aa 0x442ee83cf0f9e) (w 0x21d43818787064a 0x1ed455787cb08b2 0x1f143a183e507ce 0x2abc3e545f38f7a))))))) (q (q (q (q (q (q (w 0x16643de85f3132e 0x265e24388b08be7 0x2c843cd80cd0be5 0x224405c830a8be7) (w 0x2cb45914b39806e 0x2e418580630696 0x2ce4591c7c50192 0xe4c1c885be965b)) (q (w 0x2c8c59683370b06 0x3242c9841f0f6a 0x2cb659085f30f62 0x1f2c4f684450ccd) (w 0x2bc0628701165a 0x1ef4282830d0622 0x11162f987b11642 0x1c8437082df0f85))) (q (q (w 0x141409d815502be 0x18c0368aa28ccf 0x199c3d880a501de 0x17cc59087bd0f36) (w 0x1540774445888a 0x121c2468a9e8be7 0x2a8e16787008ccf 0x2c8622c87cb08b6)) (q (w 0x2bfa596c34506b9 0x2a8c3e54b3982b6 0x2a7a59dc45d08be 0x1c0422780a98152) (w 0x1ec459d87cb059e 0x118457f4b219642 0x2ce43c24aff9642 0x1e1457f83cf096e)))) (q (q (q (w 0x37c466879c9643 0x1c843e787b5119b 0x11bc24a8493091a 0x1e14188830f1642) (w 0xc4418788cc9643 0x2cee5808abe919b 0x1e1457f848b153e 0x2cf63cd84451642)) (q (w 0x1c844668af30f9d 0x1e6c2228785167a 0x15dc41148cd88de 0x2bce18983110b3e) (w 0x2a7c5798b0d0f95 0x123c24387210f9e 0x11bc46687b50922 0x1114590878504b6))) (q (q (w 0xf9c45848cd8f36 0x31c38048b1953e 0x15e42008af3859e 0xffa59ec3e7086e) (w 0x2abc3de833115e6 0x2c844668b3d153e 0x1e6c222878515fe 0x2bfc59d4aaf814a)) (q (w 0x2bcc58687b495e7 0x233455787cb1162 0x1e1457f80a51642 0x105a458c79b088a) (w 0x107c3da88cd87d6 0x1ec405488b10f62 0x107c3da86671162 0xd7a054c8b10f62))))) (q (q (q (q (w 0x144456d4aaf80da 0x3d415285470f82 0x172c0d085451672 0x1aac31c866d11c6) (w 0x1c84178859b0d6e 0x123c3e7846f0922 0x22c43d8841f0f6a 0x2b6e3cd84450f0a)) (q (w 0xd9419383491625 0x1ed456d84f71636 0x1ec405483d5083e 0x22ac5694adb9162) (w 0x166c42686ab0f82 0x1db41858a9b07da 0x2b6c03a806300da 0x1ec420f87b50f36))) (q (q (w 0x2ce425b479b9162 0x2bfc05483d50f36 0x12da054c4450f0a 0x2ec185444582a2) (w 0xf9c54c84010f37 0x16a42dd48b18896 0x2a6e12785689533 0xd7a3cdc0cb0f35)) (q (w 0x2b4e20d8063075e 0x2b9256dc06306e1 0x2a7c21087b507ca 0x2a43dc845108c6) (w 0x1f2c5668ab495e7 0x10843da83e515e6 0x1e1255ac0a90f72 0x1f2c06680c71546)))) (q (q (q (w 0xd2c1854aa395e6 0x2960528419015a 0x1ee45558aa31569 0x6fc0f24aa38152) (w 0x2bce21187b8956b 0x1004196857f0149 0x2961f28aa307fe 0x32c05d88910615)) (q (w 0x1ec41f280a51547 0x40c05487b90846 0x166a052c0a90f72 0x164443b40a989f6) (w 0x21de066887695ff 0x2a7c4a38adb06c5 0x2b6e3e287431442 0x213403a80e912a9))) (q (q (w 0x2c4c52d83669627 0x4fc1fa86650cf2 0x2ec38087b10882 0x9b405680af016e) (w 0x126c18587b90e42 0x224423784310cce 0xc4456d83eb082e 0x129a09fc0a5061a)) (q (w 0x2554097818f0f66 0x1f143a1829501ea 0x29420b836f06d6 0x72416a829a825f) (w 0x66c0a581ed0f86 0x13fc097829f0542 0xc2c3e0826d07da 0xd2437087b909ae)))))) (q (q (q (q (q (w 0xf5c1ea838f0696 0x4fc052836706c6 0x4fe0a086e2825f 0x213c4a987210f9e) (w 0x140c12684230f72 0x213456687c10f62 0xc2c13683ed1626 0x1cc031876d0dc2)) (q (w 0x4be052812f00ea 0xc4654f86671199 0x151c3e7444187aa 0x1aac45584e10932) (w 0xc4c18785030b36 0x1b840a587c28cf3 0x19e420b4a3b9476 0x29443e5467987d6))) (q (q (w 0xa6c16285850afe 0x19e454f8a3b05aa 0x1aac45584e50342 0x1e143b685030b36) (w 0x1f14187829f0542 0x1ee41a487c10626 0xd9c1b183ad0882 0x2aaa33cc0a500da)) (q (w 0x1ee433c80f30196 0xd9c1b183ad0882 0x134a097c12f00da 0x15f42c384d91596) (w 0x18c59a830a8883 0x4bc3da80e900da 0x28ee58084028cf3 0x1e1420f87b10b2a)))) (q (q (q (w 0x4bc3da80a5053e 0x1ee41e7836694a3 0xe5c54f8a5b8842 0x110426980cb07fe) (w 0x1654528858707ce 0xa8433c841f0f62 0x4bc3da80a5053e 0x1ee409781028cf3)) (q (w 0x32c4d884408207 0x2a441ff8af107d2 0x165433c80a50e86 0x18c599837094a3) (w 0xd9c54f806d01ca 0x2944259844b08ae 0x2ec1b840e58e86 0x296c036806301e2))) (q (q (w 0x1ec407286790e86 0x40c09787b5083e 0x294605d8b328967 0x2a7c0658457157d) (w 0x294457c88b10616 0x1ec42ca80e50966 0x4bc3da8103083e 0x56c07840e58cf2)) (q (w 0x1aac2fc87ce8207 0x10d44ab859b12a6 0xc4c3e28743061e 0x13dc57987c1014a) (w 0xc2a097c50d0a26 0x294420188910196 0x39409787b107ca 0x6844578a3a8967))))) (q (q (q (q (w 0x166c35588ab09ca 0x17e60528313061e 0x25cc079806312ad 0x1d0c2fc8785019a) (w 0x144c27b87c1014a 0x1ed415880e50a1a 0x4bc3da44b38966 0x12cc2ca87b1083e)) (q (w 0x19b455d412f81ca 0x108c2cd87b90d56 0x1f3c17387208967 0x12cc3dc8953109e) (w 0x105c3e587b10846 0x13dc2be858f0b2a 0x177424788d48967 0x15142a387cf0bf3))) (q (q (w 0x22ac28687c109c2 0xc4c187859b0d56 0x1e1416287cb09ee 0x15aa33cc0a5053e) (w 0x2bca458c5bf0a52 0x2a8c20146798cf2 0x12cc33c87b107ca 0x176a259c12f01ca)) (q (w 0x3bc2c1813b10fe 0xd5c06583b50806 0x118c42046798616 0xb140a287cb0f72) (w 0xb5417d83090e42 0x162c1f3829b153e 0xd1c390ca3b014a 0x1adc323835b0cf2)))) (q (q (q (w 0x13842a284e50342 0x1e142cd86ab1156 0xc3c27b80a5053e 0x1c8233cc3130f82) (w 0x18c029835f0766 0x1c862cd86b70c8e 0x162c09d887f0535 0x1b4065840301de)) (q (w 0x1f3c33c87210616 0x139427081a10a8e 0x1adc35586471156 0x29443e0824f0b36) (w 0x13dc189830f0a1a 0x1e14150876d01ca 0x29409784b3053e 0x12cc3da82b10b2a))) (q (q (w 0x4be3408ab681cb 0x1e143b685090236 0xac6052829f0542 0x3cc2bf807512a9) (w 0x2244426879b0806 0x29421187b107ca 0x1ef421087b50562 0x1d441b44b381ca)) (q (w 0x1c8603a83668cf3 0x1f3e07285050f79 0x1a2430b824d03b5 0x1db4370811b02fa) (w 0x1ef402a807500e6 0xd244bc46e181ca 0x12cc59c87b892af 0x28ec37080f49477))))))))) (q (q (q (q (q (q (q (q (w 0x1a0408d876d0542 0x3943de859b0d5a 0xff2370c0a50f9e 0xa5a51dc4590b22) (w 0x16641414a5b837a 0x2c8c5674a9f819a 0x12cc3dc841f0f6a 0x2943708785053e)) (q (w 0x644343830a9547 0x3344b983e9153e 0xa7c1328aa30f62 0x2a8e05286e10f0a) (w 0x724140857d1099 0x2c8c34382970466 0x12cc3dc841f0f6a 0x1b843c2829f04ca))) (q (q (w 0x3e2259caa3014a 0x12cc3d88a9f02ea 0x1e14132829f0f9e 0xc3407287bd0dc2) (w 0x2642072c0a50626 0xc3605280cd0b32 0x3cc5098359128d 0x24fc0ce44b38d0e)) (q (w 0x10d442e8ac70376 0xe425980b91426 0xa5c14380e50f8a 0x9fa259c0a504ca) (w 0x1a1e13288910afa 0x1b86016803701e5 0x2e43e7c35901e5 0x1a1c370830b128e)))) (q (q (q (w 0x1ec420f87b50966 0xc3607280a5061a 0x1b8418587cf128d 0x12c42de44b381ca) (w 0xb3c3e5835901ea 0xe4c25980b70e02 0x251c20b86670722 0xc343c2830b07da)) (q (w 0x2242185c0e50dc2 0x3d40ad80d707f2 0x12ce00680e50dc2 0x199e024804b1501) (w 0xc2c33384b301e5 0x2be2185c30d014a 0x2ce407844b39672 0x107c3d884b30f36))) (q (q (w 0xc343c2830b0f6a 0x1ab4340811a8617 0xc9c08dc59b0f7a 0xc36072882d0622) (w 0x107c3d8832b0235 0x1db4072830d0f6a 0xc2c14f87850542 0xa843b6850b014a)) (q (w 0x3ca08dc0a50616 0x1ef41ac879b0562 0xf9419584191122 0x108421187b50f62) (w 0x396072811b0f72 0x269a08dc36f094d 0x11bc25b42b185aa 0x64c05c82828617))))) (q (q (q (q (w 0x1d407a430d8b2e 0x12ce24785d48623 0x66a343c60d0365 0x1bc0f247018422) (w 0x5432e479b8a22 0x1ef63ee80110016 0x1f3e05c80c90cb9 0x106c20b835514b1)) (q (w 0x2dc061865c927f 0x8c6118855e934f 0x99e0c9826704fd 0xfee01b83fb066d) (w 0x1b524c9c3d11325 0x265a52cc14b028a 0x43a4cbc44d07d6 0xf540084aa3855a))) (q (q (w 0x165457a4aab879e 0x29a61f58a68956f 0x2aee11e83bf0ab9 0x1ce21d0c3a10681) (w 0xb2c37b4abf858a 0x158c2554acb82b6 0x272e12789ca8ac7 0x108c3a34adb8c2e)) (q (w 0x2bd6031865295e7 0x2642580c54709c5 0x2b6c35b4b13853a 0x2c6e27b8adb8b36) (w 0x2c8630a86b30b35 0x1d4c295812f13cd 0x13dc58d87350a26 0x194c0dd8296825f)))) (q (q (q (w 0x99458980b90192 0xa7409787610b26 0x1d1a097cb1b0e6a 0x2c6e0668b13883e) (w 0x2b2591c29d04f9 0x7f415689910afa 0x207c3298b230316 0xa1c119875b02c6)) (q (w 0xa7413282970376 0x2e40648652903f 0xa5c0dd881f1647 0x1ab240fc29d04ca) (w 0x70c4a84b339376 0x2cd61f28acc92a3 0x1d5a59cc29f0465 0x59c19c8349131e))) (q (q (w 0x194c36581c89677 0xa7c0368063052e 0x207e59c881f04ca 0x33406489491489) (w 0x99414f80f31646 0x1d3a097c81f025e 0x10d43a38b3d8846 0xa7c0798b23019a)) (q (w 0x4be40f812f0eb6 0x166440fc0cd0501 0x1d1c5a0c29f167f 0x994097874b083e) (w 0x2d0e0058652825f 0x74c317c62f118d 0x1b5c4bc824d0eca 0x18402e804b0e6a)))))) (q (q (q (q (q (w 0x5940b4816700aa 0xedc0fa855c83a7 0x25e43db88d5127e 0x4bc0b185dd091e) (w 0x94c18447b7800a 0x231c413863f168b 0x1edc3b2816902ce 0x57c38b86d705be)) (q (w 0x74c07a88370276 0x1d4a0e9c12f0e7a 0x1aac2cd8509086a 0x5a40b388c7104e) (w 0x1ede097873d0eb6 0x26fc49f83b714a5 0x1774247897911aa 0xa8c39a87b70eca))) (q (q (w 0x74e0b1800503a6 0x254c1db83ed1685 0x1174226875b12f2 0x123c2d388d50b76) (w 0x142c4e547b78bba 0x1d5c0e387529397 0x166c27b85030a12 0x1d9446388270d56)) (q (w 0x59c15187350f6e 0x164c097873d02d2 0x116443b41c783a6 0x209c58e47b78b26) (w 0xa0410988dc9687 0x26fc11d885304fa 0x58c2ee848f11aa 0x1d4a46ec5930eb6)))) (q (q (q (w 0x166c39a85051542 0x209c30a86ab1396 0x23743b288c70c6a 0x4bc39e816902ce) (w 0x71e0e381d31646 0x74e0b581671601 0x1d2c2c9883d1625 0x18bc4e54615838e)) (q (w 0x5a40b385dd0eca 0x20f624b88a48c5f 0x107c3b287170e8e 0x183c41388c71222) (w 0x194a307c16902ce 0x2c452c011002a 0x18bc30789ca91bb 0x1d2c30a82a30e6a))) (q (q (w 0x71e097873d038e 0x2292307c197120d 0x2c34417845113c2 0x1d2c3a3887707ca) (w 0x164c3ad84210846 0x18563b281c70e9e 0x108c3a58b270e8d 0x71c317c74f0842)) (q (w 0x5a40b388c690ef 0x1d4c27d84ca9603 0xf944ba8acd063a 0x108c3a58747019a) (w 0x2c0431886810842 0x59430a88770eae 0x1d3c097873d02d6 0x2c0439e41c7838e))))) (q (q (q (q (w 0x21de29485be8c2b 0x3ca589c3ed0ca5 0x160c20e4b23819a 0x2b2c499441d8bb6) (w 0x2c6c0e387610546 0x166a565c4210e9e 0x2b2c39a8b1b8a16 0x1adc30b89ca968f)) (q (w 0x2b2e5658735168e 0x123c3b2859f0c65 0x1d840b4816708de 0x1d2c097873d038e) (w 0x13fc3ab41c79596 0x1c5c251841c8c67 0xb5416f85450672 0x2a5427184e50eca))) (q (q (w 0x1aac31c88ab1602 0x1d5c319859b0d6e 0x4bc39e816b02ce 0x18bc097cacb0e96) (w 0x1d2c51f812e883b 0x4be20e81c71596 0x166a0e3c3bb0021 0x3b220ec52b1666)) (q (w 0x4bc55f462f80c2 0x6fc1a684f08c67 0xcac2828752952b 0x2b2e210874e957f) (w 0x2c061cd82150a81 0x2cc37b84610b75 0x1ce40b2816904ee 0x20f43a74b47825e)))) (q (q (q (w 0x1d8447b87650842 0x1ce420f87470c66 0xa3c06f8717025e 0x3ba41ec16902ce) (w 0x17745654b4980ea 0x59c41e88f70eca 0x4bc39c86330ec2 0x1d3c55f8874907b)) (q (w 0x18cc3b0859b0842 0x219c057841f0e8e 0x18c441386290d56 0x4bc39c8165107a) (w 0x20f61d784bc8c63 0x31c55fc2c30ded 0x2d2e09787390f0e 0x2d3606580bb0ca5))) (q (q (w 0x2d3e150893315f2 0x1d1a56dc50b15b5 0x2afa5a7c41f169e 0x2b6c39a8b4f02b6) (w 0x18c439e812f0e72 0x9ac07e46319596 0x2bc36486f681fb 0x24b425187168d93)) (q (w 0x2b2e31987608e2f 0x1cd431c82a10c29 0x18562cd8adb0d6e 0x18543b289531679) (w 0x185628286310e96 0x2bc078815b1679 0x4bc39c80b30dee 0x9c45246158c2a))))))) (q (q (q (q (q (q (w 0x1d6c230815b090e 0x1852452c6310e96 0x9dc2c787530afa 0x16443a3816502d2) (w 0x237230ac12f0e72 0x121c1ea88dd8eb6 0xc7420a835d091a 0x1d3c28284cb1676)) (q (w 0x18ac45586850846 0x5ac0b286150c4e 0x1d4c2be86310e96 0x18ae2c887470b1e) (w 0xcbc342c06d06c5 0x222c1f581c695b7 0x194c116884d0836 0xd242768adb0d96))) (q (q (w 0x18c43a5875b0986 0x1d9445581d2838f 0x442cd8a690d56 0x106c1b2888b075e) (w 0x1d2c3ad834b00c6 0x71c3ab84ff0c62 0x13fc58f81d28ca7 0x2b6c589841883a7)) (q (w 0x59c58f84e50672 0x1d5c32984ff02d6 0x71e318874b038e 0x1adc39a861713f5) (w 0x222c2cd805500ea 0x29a446a849f11ba 0x59c4c08b3b0a8a 0x1d940e387530a0a)))) (q (q (q (w 0x194e318874b03a6 0x1a3434089d313cd 0x18ac0e987650ca6 0x18ae0e387530a0a) (w 0x15403a81d70e69 0x23720ebc16502ce 0x213420d83eb075e 0x185c0eb83651116)) (q (w 0x75e318874b0692 0xc741b1806d15e9 0x1b2c0eb86890996 0x141431587570692) (w 0x5ac0b281c70ea6 0x22920e3c6310e96 0x11840ad848d12ee 0x2cc2c186f7082e))) (q (q (w 0x1d2c5a58747168e 0x1ce40b282770c62 0x2bca0ebc169025e 0xb0c3a786f71622) (w 0x1ce4318874b03ae 0x14440e341d7825e 0x18a430a81d68c57 0x18ac39a89cb0c22)) (q (w 0x126424f88dc83af 0x16ec42985d5072e 0x1aac45584e30a8a 0x71c27b816b02ce) (w 0x166c2d386310e96 0x74c3b281c709ee 0x2cf20b5c1d70eae 0x1d1c4f08a55091e))))) (q (q (q (q (w 0x1d940b5857d0b22 0x1d5c318874b03a6 0x5ae319876103ae 0x2d220e3c5910d91) (w 0x108c3a781d382b6 0x1d8437b8b110e8e 0x18c43a586330586 0x2bc0ebc12f0e72)) (q (w 0x18c4448874a8c2b 0x1d3c25883108c57 0x18ac5a687470846 0x18c43a5816b082e) (w 0x231c39e82a103ae 0x185413b8627104e 0x1ce40b3816902ca 0x30c55f44b1825e))) (q (q (w 0xa8425883ed1362 0x209c463873d03ae 0x59c30a82770c4e 0x1d2c0b2816302d2) (w 0x75e09787390c62 0x18cc3b085dd1679 0x12c60eb876502d6 0x18c43a583e50e8e)) (q (w 0x3cc0658af28c2b 0x9b40dd836d00d6 0x127c14a829911ba 0x105c3a785cf0932) (w 0x58c30a82a112a6 0x1d940b586310e96 0xb0c0e3416383ae 0x1ce40b2816904ee)))) (q (q (q (w 0x12c43a383e5025e 0x1c5a0b5c6310e96 0x5ac3138827124e 0x1d2c0eb876502ce) (w 0x1cf409787390c62 0x2b2c258874702c6 0x58c285873482c7 0x1bdc0ac86d682d7)) (q (w 0x75407782c3049a 0x185c4fd805502ce 0x1adc2fb8277015e 0x5a40b187350b36) (w 0x5ac0b2812f0e72 0x58e18984c0825f 0xfea0b2c39b1661 0x3343e741678722))) (q (q (w 0x5ae27d898e82d3 0x2a420e3c4fb1301 0x165c13341d78b2a 0xc36151830c84cf) (w 0x270a189c2a10c5d 0x13e44f143fb8a02 0x2560a080948963 0x14da260c0cd1365)) (q (w 0x164c4e045378a32 0x18ae2cc8b0a8c2b 0x271a186c2690619 0xe044fe462f89fa) (w 0xd8c01b8a448c63 0x140c28487fc8c67 0x106439189b08ca7 0x12fc4724689928e)))))) (q (q (q (q (q (w 0x281c2c184048d1b 0x28ba202c5bb0b7a 0x101c43e46c9802a 0x1b5e2c8846701a6) (w 0x187237bcb010249 0x1c5e097851b0a5e 0x2352391c18304ed 0x2b8c26547358bba)) (q (w 0x8ac12a473984ee 0x64c13381e503d2 0x99e47084e284ab 0x1dd210dc21d0436) (w 0x8763d187f30c5e 0x792317c7ff1429 0x1e0239ec0610376 0x1406b47478a12))) (q (q (w 0x35451c474b801a 0x4e40a7810e81ab 0x98c1474139826e 0x181c0c4474f81b6) (w 0x1d5e0648a7e8ea7 0x15623adc0b901e1 0x12e22acc4f50a46 0x11842df4761907a)) (q (w 0x86411185688ecb 0x20f6028841a8f9f 0x166a43ec04b0835 0x14bc438483b9076) (w 0x4bc26584c9070e 0x23561a48944914b 0x23762d184770b89 0x4bc23b847d10e1)))) (q (q (q (w 0xf641e9800a91cb 0x1546097855092ef 0xa316c12f0c59 0x4bc2f44003825e) (w 0x17be09785ee8bd3 0x17c2310c12f0c41 0x4bc30e45f1825e 0x17b609785ec8c3b)) (q (w 0x21c230cc12f0c31 0x4bc5114871825e 0x4be09781ea931f 0x1e9a0f5cb110e19) (w 0x129a4d9c7a509f6 0x10641da89c18856 0x270e2868ac2876b 0xd401881110245))) (q (q (w 0x18340d74007800e 0x11f42e541238c3a 0x2c00886a6835f 0x105a4e3c7f7002a) (w 0x5f413b49cb87da 0x22ee2c288ba93a7 0x278e2c4851109dd 0x6e24f3c2150249)) (q (w 0x10cc08741b982de 0x21f407749fb8156 0x20f443e884493fb 0x186c339844890fb) (w 0x17141d185648893 0x1a7c355866d0a9a 0xa7448046738d66 0x6fc1aa84f0942b))))) (q (q (q (q (w 0x1ecc0da88f29447 0xbd42ed41b58532 0xcb406583fe8f67 0x28be06680f091e7) (w 0x179251cc1a911c5 0x16542694a7f8b3e 0x2a4629285210656 0x21c255fca2b09cd)) (q (w 0x6a40ec4ac38a66 0x2b6e22c87dc9597 0x1632571c5131521 0x994292852707ca) (w 0x2b543884af38b32 0x21ec31e4af5901e 0x2e4064863c90f7 0x2c2e1f2884e9603))) (q (q (w 0x3ca589c13d0dc5 0x226c2cd4b318176 0x13e02788e69677 0x3bc06180b7062d) (w 0x9945a04b3d82b2 0x149c2c885b69683 0x18e44854b478a42 0x1c42485c6b70d56)) (q (w 0xf9451d4b4b8eca 0x2d3e4578416969b 0x149c16182c515e9 0x128c2ed4af58a42) (w 0x123c2ed4b519026 0x1cba5a9c5230a4e 0xb5416f82e116a2 0x13225a8c5230a4e)))) (q (q (q (w 0x18f25aac2050412 0x1ffa5abc0610eb6 0x12ca548c4fb1522 0x17c2259c5230a4e) (w 0x47a5acc2b70582 0xd925adc121005e 0x97c3164b5d80e6 0x27e4463462d84ba)) (q (w 0x22ac35b86390352 0xc0414d49f98d56 0x272c136849116bf 0x1f725b0c1fb03ee) (w 0x10843f54b63883e 0x2d9e165871096cb 0x16ca304c6090c39 0x1f725b4c5a1087a))) (q (q (w 0x27e42cd4b6b8846 0x2dbe485859a96db 0x10625b8c0cd16c5 0x2c7c0b54b7380a2) (w 0x1a5e2f8869696eb 0x203a5bbc54b10e1 0xb143ca4b79858a 0x2df610f887096f7)) (q (w 0x1b14455868314ad 0x1b1625f86bd0d86 0x295e297852d10e1 0x2dfe0aa8969127d) (w 0x5aa5c0c2610515 0x286a0d5c1ab067a 0x164c3b24b8385b6 0x1e545c2c5210a4e)))))))) (q (q (q (q (q (q (q (w 0x69c2f44b878e22 0x93c2b54b898c3a 0x168421385b29717 0xb041638b86971b) (w 0x2d1e22c8b46970f 0x21c2259c5dd0965 0x167c49e4b8f8402 0x2e4e41d88209723)) (q (w 0x15aa5cac6190c15 0xe042b24b978702 0x1ab435f85310b66 0x6c21c0c6b30d3e) (w 0x2e662a78b95972a 0x18825cdc5e30ba9 0x17925cec2e505b6 0x28bc3ee4b9f92c2))) (q (q (w 0x107c40f87dc9743 0x2e8e132829f0b26 0x5544ad89590c79 0xa5c14383ed0602) (w 0x149c5d187eb0b1a 0x170c29281fb03ee 0x256e132829f0b26 0x149c2df841f15b5)) (q (w 0x2b6e40785930a42 0x22a5a3cb4716c5 0x43c02780b9118a 0x124447381350836) (w 0x2e141bc837502aa 0x7dc0fd82ff101e 0x1c415180f4809f 0x93c377877d02be)))) (q (q (q (w 0x1cbc09e83090f86 0x166c35b8647009e 0x1eac1708adb0fd6 0x2e1438885c312b6) (w 0x314087404f901e 0x134024813301da 0x7ec0fb81c9001a 0x107c5d0404d86f2)) (q (w 0x19b44cf872f02aa 0xa7c027859b0d56 0x25a45ab804c8117 0x5542488b7f106e) (w 0x1fac14382970602 0x1d7c14f82650116 0x1362e181fb03ee 0x23942988b970b65))) (q (q (w 0x1a7c3e285170576 0x1ab435f82c90d66 0x19b42cf85c70a9e 0x12e2045c59b0d56) (w 0x22c2b085b30872 0x1afc2d785c30bbe 0x19b42cf85c70d5a 0x554237859b0d56)) (q (w 0x19b449a895d0e5e 0x1eac170859b0d56 0x201a045c04f009a 0x106c19c89f90692) (w 0x22c3f5893508de 0x1aac336804d0f56 0x2d5a026c04f0b36 0x1df415180f512d2))))) (q (q (q (q (w 0x56c5b3404d809a 0x136027804d0117 0x1ffc077858f1329 0x6840ec890300aa) (w 0x93c29285270536 0xb0c388404f84da 0x2bd45b1410f8186 0xdd63fb804d0f2a)) (q (w 0x1bbc1bcc2530dc5 0x4ec0aa815f0e5e 0x1cbe05b891c8ac3 0x1df45b08293009d) (w 0x43c564404f8542 0x2dcc5af410f8c7a 0x7dc2be857f109e 0x43c1618b4b03f6))) (q (q (w 0x170c2908527009e 0x1e542cd86b70c2e 0xc02027c561009a 0x18f443d80a7109e) (w 0x3d44b480f10cce 0x7ec0fb8561009e 0x2e642e5404f8b86 0xce423784b1021f)) (q (w 0x163c20c84170ffe 0xadc38887650afa 0x149c0e68b870586 0x19b445585210a2e) (w 0xb8414680430d56 0x1adc31c88f704b6 0x145e02687950b36 0x28e4290c9cf100d)))) (q (q (q (w 0x149429185170efa 0x18e417088f70342 0x13c3d5859b0d6e 0xdd43f5804d0f2a) (w 0x1e5416287f7101e 0x135a026c7f7009a 0x139a027c35b06b2 0x15447f43598342)) (q (w 0x1f0a1bac77d0342 0x17745a344d7828e 0x3cc1ba82968a2f 0x166c35b861716e2) (w 0xa7c5678265053e 0xd6c277452796e2 0x93456588070ab2 0x148c0f880730dde))) (q (q (w 0x15429281fb0ebe 0x166c35b861706ea 0x3bc3be85270f56 0x145c407808b16e2) (w 0xd6e3fb804d1026 0x22c1ad82a31265 0x1fdc28b880f16e2 0x2de2045c04d1026)) (q (w 0x13440987f70a2e 0xa02045c08b0f2a 0x252420b8b010afa 0x123c4bc829f04ca) (w 0xa14015863c86b7 0x1c4406289fd01de 0x15f42c583ed0596 0xd6c17e81551102)))))) (q (q (q (q (q (w 0x2d4c24781fb03ee 0x203c5bd84b3101e 0x204c04587eb0966 0x142c026c7f7009a) (w 0x7de27f804c8117 0x14143ff8ae316c5 0x22e026808b0efa 0x148c0458a0f0fd5)) (q (w 0x13dc0fb88070a4a 0x15b4271404d809a 0x7de2a3893d0117 0x138a0fdc4210099) (w 0x2daa1adc21f044e 0x3ca1bac04d15e6 0x31c46244b38196 0x1340668b6a8a2f))) (q (q (w 0x6840d485208a4f 0x2412290c5250a46 0x25d42cc828b14d6 0x7c421187dd0a42) (w 0x2d44293877d009a 0x1adc31c83750f56 0x166c3ca81fb0fd6 0xa8c2938ace83e3)) (q (w 0x2daa0f8c79503e2 0x7c602681f115ea 0x2bba0fdc26d123d 0x108c02643758296) (w 0x149e2c784d48a43 0x1322acc0b50bd1 0x2a444038a0f16ca 0x7c427b85210fba)))) (q (q (q (w 0x1882026c5230a4a 0x15a20f8c62502f2 0x26fa1d5c3ab0746 0x16742e245218bba) (w 0x2e742e445238b7e 0x158614f82868a4b 0xa040e280b90d4d 0xa7c13282971372)) (q (w 0x18c33845c58fe6 0x18f612781da8c4b 0x1bbe062829f1179 0xa5a388ca3309e5) (w 0x93c4e4475f853e 0xcec0d288708efb 0x1eae343861c8f2b 0x28623e2c1c509e1))) (q (q (w 0x1f762de8a070a52 0x1eb200dc01b0045 0x9943af4023853e 0x5540af86d48ebf) (w 0xbae2d282ea8dab 0x61a2d2c54f0b95 0x136a0bbc25b02ee 0x5f40bb41878a76)) (q (w 0x1fae042805282ef 0xb6616c82e30c39 0x1fde39884610de9 0xaae14582ab0d49) (w 0x1bd23ffc5710b65 0xc4380480782aa 0x6a4273470189b6 0x203e2c084d289cf))))) (q (q (q (q (w 0x66a06dc0db0d25 0x1340fe46938a76 0x204e02688d883fb 0x82a2fac04d0be9) (w 0x13417a420b809a 0x21ee026898a85eb 0x42005c04d0015 0x13400a4011809a)) (q (w 0x1dbe026876e802b 0x10d245ec04d1441 0x1345554435809a 0x956026825491b3) (w 0x1b22473c04d12ed 0x1343d946c9809a 0x6e602681b88f67 0xaaa026c04d0369))) (q (q (w 0x81c0c441b584c2 0xaae00586a8840f 0x23fe132829f0501 0x24163f887a30b2e) (w 0x1c7a48ec2dd0c41 0x1502377c6ef029e 0x4942df839b13ce 0x24ce00a8670923f)) (q (w 0x247e2d38593123d 0x2c00a80110d41 0x25de288835c92b7 0x262e00a80110555) (w 0x265600580150cb1 0x2cba4e4c4bf0991 0x4449949cf8a1e 0xb0431049338016)))) (q (q (q (w 0xb2c37d49e7856e 0x5c40b68282940f 0x28ce25f84ca9443 0x1c22535cabb026d) (w 0x1b4a403c895100e 0x4ec0ad815f0f86 0x2aae29584cc9523 0x1a9a564c5dd0971)) (q (w 0x285256dc0b70186 0x7f250ac5970326 0x132179c2f705e6 0x224029404d85ea) (w 0x4400b41b7836e 0x296a571c00b002a 0x57c3694af384da 0x444ca4af582b6))) (q (q (w 0x296c2c48744932b 0x153c2e34b018a22 0x2d1e2a78566965f 0x3c2449c8931601) (w 0x8ec4a64b4b82aa 0x2c0452d89e30532 0xca41af49e3837a 0x63c4834b0187aa)) (q (w 0x29d60828a74831f 0x2ad24b0c54712c1 0x241c12b4ab58a22 0x7a4115857b04aa) (w 0xe4c2a1425583ca 0x13ba12bc4d909aa 0x9522a1c5c70a8a 0x2d1a12ac193112e))))))) (q (q (q (q (q (q (w 0x15c42e3457b93e6 0x241e31c866d051a 0x138a55ac0651569 0x2b0a5a8c54b035a) (w 0x117c00a4ac38a62 0x15b44524b53889e 0x15ac1d2856696af 0x2d862ab873496bf)) (q (w 0x2d8e226845d1315 0x176a123c247168d 0x252418b4abb9576 0x72e11581ca96cb) (w 0x8ae221843d10e1 0x188221ec05501e9 0xbdc14d44438c0a 0x16262c484f496cf))) (q (q (w 0x15a25b5c94d0e89 0x52c5a24b718796 0x2a962898aa4968b 0x2472541c2531505) (w 0x1184420491d85ae 0x2dee1738a8896f3 0x14e4193880f0b6d 0x5ec0bb480f8b1e)) (q (w 0x2e161a284f082ef 0x6d25c3c2e11471 0xeec4df41b5904e 0x1b025cbc5a70bae) (w 0x15345ab46c19132 0xbac2e585c90a9e 0x134c34984d89133 0x142c53e46938b1e)))) (q (q (q (w 0x1d1e3a3880294fb 0x1fc25abc50b0e6d 0x1d444b4b998a0a 0x1e3c2848768912f) (w 0x2e862858768973b 0x273a5d1c50b0ef1 0x7da4e7c32f032a 0x1ff25d2c8ab0cda)) (q (w 0xc9c46f4ba789fe 0x3f607e81fc91bf 0x16a4e4c4fd1391 0x1574489405b8296) (w 0x257e4af8a929753 0x3f25d5c5ef13cd 0x3f62df853b05e6 0x2ea2179c15b0979))) (q (q (w 0xb0c3864ba9972e 0x26660ad8998975b 0xb66171868705b1 0x2462171c54916ed) (w 0xe72343c2fb14d6 0xc9c23483d700f2 0xfc16c49198a72 0xc2448181db0582)) (q (w 0x5f412786470c2e 0x30c03b42d98a0e 0x2ac21983ee80ef 0x9ac47682b50157) (w 0xfbe06389a6856b 0x1cf2219c2a110f1 0x13f4346473d8542 0x1df6285877c8d1b))))) (q (q (q (q (w 0x19e243cc15f020d 0x165c57b46798542 0x269e27f898691db 0x29d2535c5031595) (w 0xa243444a75801a 0x2b2e2488b7e8d13 0x295a561c5191585 0x146c1714a578a32)) (q (w 0x86e0d6821a85c7 0x1b124afc4f912bd 0xc3c3ca46c58a02 0x3f62c780fc861f) (w 0x7523cac9f71149 0xeb427646138c26 0x2bde16186fe914b 0x1bd25bbc2c30e29))) (q (q (w 0x12045bd4b7f8586 0x2ec61618708975f 0x2ece2d4844d0b75 0xd9427983b30abd) (w 0xd340df8053036e 0xece0318364836f 0x2ed61ea83cf0015 0x264a4efc9df10a5)) (q (w 0x7525dbc4a50aae 0x1a5c2aa4bb98a02 0x1a5e1c983668aab 0xcda5ddc0ff0269) (w 0xe5605083950066 0xc225dec2a3159d 0x22c2f24117822e 0x1dbc00a82aa977f)))) (q (q (q (w 0x171a155c4930912 0x147c28d851d0aee 0x1ddc27d87788aef 0x142c3ba46538ca6) (w 0x494573807e9783 0x1fe0aa80c508c2 0xc5a59bc3cf166d 0x13ec4054bc3869a)) (q (w 0x21843f94bc59006 0x2e9e2828ba690c3 0x1d525e3c5050e15 0x13fc3c84bc98a0a) (w 0x18a434086c09797 0x6ce01f81b28d83 0xb0410f86190c16 0x93c1848bcd856e))) (q (q (w 0x1a4c01a8874979f 0x130c286832b119e 0x2f4e1e984b697a3 0x2f5622884631329) (w 0x221e05f83e9110d 0xffa5ebc05f0fd5 0xd345eb4bd9806a 0xb945974bd7838a)) (q (w 0x2f765e8870a97b7 0x2f7e226845d0f79 0x233e261850d119d 0x6562618195122d) (w 0x2f8622c84610e09 0x132c264838711c9 0x15cc13a8909165e 0x2dac27742758ae2)))))) (q (q (q (q (q (w 0xc6c18b8744870f 0x5cc0f983868637 0x97413a4387837a 0xb1c310425d84ee) (w 0x168c21442758572 0x22c21f1c47707c6 0xf6c1b34307860e 0xf4c3de44298656)) (q (w 0x22c61be88708e8b 0x3842078a0b021d 0x43e1708b0711ee 0x23da5b5c3e907f9) (w 0x150a536cb0714da 0xc522a1c5810b3a 0xcc41bd8011002a 0xf441e04331866a))) (q (q (w 0x262a19ac087068a 0x26a1e0c45108c6 0x29b2016c033005a 0x238a019c61d0c1a) (w 0x2a42536c2ef0346 0x18421980f505aa 0xa844f14a918542 0x5f45e8865a93c7)) (q (w 0x94c36d4be38cb2 0xa845794be5849e 0x2f9e3e186e895e7 0x10cc09d815905aa) (w 0xefc57143138626 0xc940e284f500a6 0x2fa600b8063069a 0x18f65f1863d0cb1)))) (q (q (q (w 0x18f25f1c15b1631 0x1545f1831516ae 0x21d45f4815b01de 0x2b5c1f383e90b0e) (w 0x14a31ec45911e6 0xd4c27a83bf877e 0x2f8e161801696af 0x6da042c0850135)) (q (w 0xb0c40341b78a22 0x2fae0638bb097d3 0x9724dac0af1369 0x3bc0578bcf060a) (w 0x5f447881db00aa 0x97612782c101ca 0x164422883e707f9 0x23c64da86d8860b))) (q (q (w 0x16324daca6109b5 0x5c40b9837b07ce 0x7b40f782fc94c3 0x2fb62c183fc979f) (w 0x2fbe2288463138d 0xc625f8c3cf0969 0x124c5b04bf386f6 0x906120830896c3)) (q (w 0x2a125fac27505ba 0x23cc20080ef07d2 0x27240e781c697ef 0x31c2338bf6838f) (w 0x9061728240839f 0x166c16a8a971471 0xb8414d87a2952f 0x6cc0ea4bf985aa))))) (q (q (q (q (w 0x269c2a381c68367 0x1aac45586ad0d02 0x1b025fdc6b30d3e 0x23c6340859111e2) (w 0x16ea508c59d1421 0x1cea5f6c59117da 0x16442024a35946a 0x24f450889a6880b)) (q (w 0x1acc34f86ab0cda 0x23cc0cd88ce9423 0xe0c166853697fb 0x151c4d388dd0ad2) (w 0x1acc34f86ab0cda 0x284423e82cd8b36 0x2ec21c1c59b0b5e 0x1fec2d385bb08ce))) (q (q (w 0x1ca2508c4210b22 0x51c09e86e913ae 0xb545cb49d78276 0x2e2c1e189d70612) (w 0x1acc323869f049e 0x83c10a859b0d6e 0x14a45e087750a82 0x1c245f78853072e)) (q (w 0x16442d385bb08ce 0xd1c1b14bff8842 0x133c0cc86a700c6 0x3344b9858b050a) (w 0x1e345ff832b14a2 0x16ec5f788531422 0x10842c887fb0b4e 0x16041a284f49423)))) (q (q (q (w 0xd1434286928b03 0x1a16261832b0a1a 0x23c2202c0cd0809 0x16f42dd85290b06) (w 0x1644161870908ce 0x2f042cd86ad0eea 0xdfc3ee48f18842 0x167442d88e5019a)) (q (w 0x1e8a3eec5910b76 0x91c5c587dd053e 0x185429482c70572 0x28443fa87b90b7a) (w 0x19b435686810eea 0x166c359869f0d56 0x1e3436b87091782 0x185621087f111e2))) (q (q (w 0x83c10a83c313ad 0x83e29485411716 0x15140ea81a10b01 0x167414285c702ea) (w 0x33410785b90b0a 0xb841fd83090fe6 0x1fc43ba824f0b22 0x23fa107c6d70e12)) (q (w 0x83c3d18215819a 0x1e3430a846317de 0x22ac336869f11e2 0x1aac35986470c2e) (w 0x16443f8859b0d6e 0x83e2108a111782 0x1fcc5fe868517dd 0x2844294853b134e)))))))))) (q (q (q (q (w 0x9cc1078775049e 0x2f042cd86b30d3e 0xb343f943fb8842 0x16f45f7839f0d0a) (w 0x1ee42d7827307f6 0x1dd41278a111782 0x14ee10784c50842 0x1fcc195850d1659)) (q (w 0x93c5c589a70786 0x160659d869c8a83 0x24122a0c5290a82 0x3345664615819a) (w 0x2fbc2a085b90b06 0x164429d878d080a 0x10843ba8a111782 0xfec3c6420f841e))) (q (q (w 0x1c2423386d70b7a 0x247a107c421041e 0x2b521fdc46701a6 0x20e2202c4670dee) (w 0x1a4a19dc5490676 0x14ee1958af111e6 0x26522a0c0c707fd 0x15022a4c3d707a2)) (q (w 0x1a1638a832b08ce 0x73a349c54711b9 0x31c07941cf8b22 0x1d428983668d3b) (w 0x161c46f47dd8656 0x73e0a781ce91e3 0xd8a12ac51304a9 0x1d4528832b1786)))) (q (q (q (w 0xe2c2694905832a 0x5b4482491f871e 0x3345de4905919e 0x44478885093af) (w 0xc141b183ad06ae 0xcac2c880750fba 0x23c627b8ba710a3 0x1bea508c00b0631)) (q (w 0xa7c40f4ad58586 0x1e1a40fc2650b22 0x2e0c1874b2d819a 0x2cee0658440861f) (w 0x2fdc37d82c310d1 0x2ebc38d8155039e 0x1aac33688b50f02 0x13fc2c8841f0b36))) (q (q (w 0x10843ba84590e6e 0x5f443b89c890d3 0x2ebe34087f10b22 0x281400e85e90e2d) (w 0x6d418e874f03aa 0xf7c0d48a6b16a2 0x21643d1821d07fe 0x2ebc3c6881f019a)) (q (w 0x185c31c84bf0f72 0x6ac35686810d6e 0x13fc2cd86ab1156 0x17842d38869049e) (w 0x6d610784210fe2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(3,66498963696980992978034821),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,10920940888539839766533),(17,1135008823070654518),(19,120957017759877),(22,7674732831760427630725),(25,421971238626584764285434790324817099063336),(38,9408668240540165546146),(39,1062975419496824969),(45,9740317738225044078596),(52,112713230590085),(59,990879889489010821),(63,626465669482842570164756783236),(65,370272078236985594391291418254612587675654),(66,62870046294216368882516103),(69,13208422760010325221414),(74,175925014814737),(82,1491011),(84,25233776741),(85,117661972979867),(94,968373436358566035),(104,120960574529669),(106,7859209291242790887558),(109,1396163717401862163),(114,67),(124,468429893160960036),(126,5132068668962635871980456785469597),(129,123707407442068),(131,1013431976714305681),(132,1013431976714281105),(133,1013431976714674336),(135,63476924660175675225222222718249041960),(139,1441185968840482837),(141,9371954918370355814558),(145,262460819745340580137078677510),(149,108312633966725),(151,37480611379034499618013212),(156,67103426624814251013980302),(159,572014330502176785),(177,224307217989731),(178,16913375373),(179,125359158239381),(180,99515802632276),(181,1612345298226036774),(187,421971238626495623837783361260723659489286),(194,10773132750418941878276),(195,76473561133181838197891236),(196,10773348927599370608644),(199,9335097462319832473769),(202,8560329707623531487365),(205,810742502202318980),(206,1026915284316102788),(207,1026919682362613892),(213,13208332683068834127879),(215,14093884489945752133694),(216,10847144907794660253702),(217,49187399129987718660769329979488239625),(218,5132019151058980742473020294881367),(219,9371986413877778776199),(220,1040433780048076967),(227,886472666585048120431806390313),(228,1035923583082487942),(229,1035927981732978822),(231,1139527814586032285),(233,123706400809108),(235,125908847075538),(245,9335088447423123341340),(248,17614319690372888063741565640026431525),(251,115465624213968196417077286),(253,7748456757111532191891),(254,102266259734690),(259,10773389486384832880644),(261,105015844151461),(263,9445872499604613038167),(266,134154714276021),(269,108210298305266000844955695),(272,1396146124410445839),(274,120960574922900),(276,128452426897000134244352014),(277,2535563671855448907461402672087084),(278,1044962122310688903),(280,139654017433777),(281,101167352160431),(282,113260906135695),(288,1441221702901375008),(290,886461786031288140784453672992),(291,1657394489109315631),(298,9335083926778918805640),(299,76171329691790631067025572),(302,2341919606502985218207802730000327895866796828412321636393),(307,886458763938104537795170590758),(311,9335151503865355395219),(312,100067639189659),(314,222108462727197),(318,101167217803412),(323,104465954169013),(341,9408852910117267865652),(344,238057085599776),(345,1031438677636071560),(346,619043772456578838027178565815),(358,172884047539397050289646397163529155510301),(361,1720497661725851710),(364,8782545832500836679886891393482783),(369,33551491928950896100589612),(373,1720444882952609823),(377,1153045214430625949),(378,1148522920622260386),(386,139102919499972),(387,911200342696601543738168836129),(389,1013430876397371487),(390,125906229469331),(391,4259615214640779989276194047674145091793264679),(392,12349415584),(393,554652452191804375867797078112),(394,887298196832829572),(395,896305396087570564),(396,950348591616016516),(397,574474000446768720772995268740),(401,1459212463857246212),(408,1031444175731146949),(410,8781690632659352674449),(411,1026937276964839556),(413,13208337187768913027151),(415,1468220762757849094),(416,1468229558850871302),(424,122060220784775),(427,1035945575865442438),(428,13208620918393929523270),(429,13208337187768711503919),(436,15053020595190753755202),(438,923326993851793540),(440,932334193106534532),(442,1441205211233591313),(443,986377388634980484),(444,572014329428434961),(445,119860593524899),(448,13909408048608015351885),(449,23386847573714207275929929444043588559167023349789),(451,9371990951563877490851),(452,13134550210374026240036),(458,564564738657305821257787383944),(460,66800826099900788803485832),(464,1468229559052197894),(469,1657381843852976176),(473,127557309087879),(474,76775054691298201841582238),(479,8818476021218823700615),(480,9335047913926496256052),(497,15495837029652341907482),(503,86321663098964),(509,77078356079871732097482909),(511,120960574849172),(514,76473782489599973843509396),(515,1130537661654278292),(526,563007134804705316),(532,8560320698225253294216),(537,104465886945415),(538,125909182636167),(542,12349341705),(544,70126147096801536703266948),(545,1301598570319036460),(546,8302034753246813479069),(548,2150173130585465956269840052797468),(568,1720444883154198590),(572,122407650373614628820762655),(598,9335178535359395651745),(600,1612358492500041798),(601,117110337503365),(608,8117526758669507674244),(619,57178765631505),(622,1071984270166614182),(627,108202919607636518030991401),(651,117108727062673),(656,1148557008301703358),(657,945862663575195233755354480734),(658,122115601665574090742415404),(659,9335115478367811158180),(667,307042076661112988414421516332),(669,76473118411324070779592872),(672,120960574849181),(673,115461677083684206663426110),(676,981899629007347752),(680,314470321470415540720478142508),(682,311994441502579288907440308268),(684,119989023840511190087385094),(685,139654017630414),(686,131407076245678),(687,139654017433774),(688,12752183477),(689,106389493953196283132256288),(695,1720444882952806462),(699,572015982051573810),(701,115465993148859566548385839),(704,3022952),(708,1071983718196207782),(722,1720444882952634415),(726,9408830389920510238877),(728,107599010185720359486767172),(734,140754468831452),(736,1148536116574019782),(738,9003020014904253661280),(742,7748766872050519959116362566647870),(754,1720444884832018494),(755,1153061708313116883),(757,14020088513049064480837),(758,1751958533056086060),(759,1823994134176776196),(760,1842030525603495980),(761,10738630665),(762,8301953676907440758941),(763,3547445),(764,1148557009174143191),(765,3350793),(766,3318031),(767,3547409),(769,1860056471401062422),(770,3318049),(772,1319612968828518444),(774,3252519),(775,9335097462319832539309),(777,15532626910815719833636),(778,8265100711255023026230),(779,3547433),(780,1769972931565568044),(781,14352044320389790793794),(782,1783483730447679532),(783,14499618272979467206722),(784,1819512527466643500),(785,16443433158),(786,1134987379641188476),(788,3416373),(789,117111143202997),(790,2150190453584401461496005454520324),(791,1026940575633997924),(792,114861087508177387602452557),(793,8560316187477793742984),(795,1396149973036736534),(796,3547447),(797,108202698242201285109932073),(798,402936363955551594548382620703297666195484),(803,3547457),(804,3252551),(805,1747442840008957956),(808,3318087),(809,126459139391593),(811,80273342496875),(812,756685010740740136),(813,1026900988382969956),(814,954843394345042004),(818,3416405),(819,968375087236456583),(820,3383639),(821,11437373172956055117855),(822,3383679),(823,140202162692255),(824,1134987379439861884),(825,13909417055807135875151),(826,1143994578694602878),(828,123707340431519),(829,3514721),(830,968383332164452484),(831,963850593599782998),(832,3416421),(833,3449189),(834,9372085526058553557020),(835,77078245408419437031456927),(836,7932991765588678615172),(837,711649014467035166),(838,13134545706772720951337),(839,3449191),(840,3481959),(841,1720444883556851799),(842,819735405523927094),(843,1067480668995952776),(846,117110337675400),(847,3481969),(848,1035908187637710950),(850,1860053722890649650),(851,1008886589873487968),(852,810728206269186100),(855,1697916440126554160),(856,12349530275),(860,657604719426961424),(861,1387163114612752404),(863,3416445),(864,8458398706495535807934369781587988),(866,14056914439506230026281),(867,4685968442362444513312),(868,981897982156251301),(869,15503909011),(874,123705862897680),(875,1153060607123431581),(876,107598382910851808959569961),(880,13221953669),(881,572014330502184991),(887,9334867741350809747486),(891,8744783632610385698964),(896,604186074244249544311061151885),(897,9335065928322052685958),(904,945856316234855744563084771390),(912,127557309071529),(913,11363649242107861958661),(919,990879889623326867),(922,1148557009174143198),(924,257522057164172478927826354196),(926,1044935730206638215),(927,16912711733),(928,1396163716932059167),(930,68010121088617062100770900),(931,1144039660952993897),(933,954862087519248519),(935,1396163716931960851),(937,14315123789751604518916),(939,828761847977091205),(941,101167217770643),(943,12282405030),(944,1153045214430617760),(946,9335178535360133865629),(951,1148541615004549255),(958,24696938537),(963,1153060607929000084),(970,59152755433121046056936128967443071012),(973,8523224517305122979973),(974,11437553330685045284895),(981,262474118076966323544475885574),(985,77078245444448234050519202),(987,1139534415213011125),(989,1035926878865449012),(990,981901280825409620),(991,1396163716932083743),(993,57178765656081),(994,8560329705973257527431),(995,125356406022196),(996,139653278580841),(998,125356540239926),(999,1657381842846081063),(1000,138553766936681),(1006,125908377272489),(1013,7305658338148032249991),(1019,8302030215556687446044),(1023,1711436585126035507),(1027,88517128732700),(1031,9445872504003733717197),(1033,76171329691790631067287748),(1035,15034138836),(1036,123159664394325),(1037,15034138709),(1038,116011228913830),(1039,139102516601013),(1040,1720444885033271358),(1041,14093884498192558907423),(1042,33249445004552116728627268),(1043,3383607),(1044,115463853326531619990200342),(1045,14430101663),(1046,15101255887),(1047,118211795656837),(1048,37783433354957087375491120),(1049,37783433363966486458892368),(1050,1035932930072174726),(1051,123707407458440),(1052,13208364209916567396422),(1053,3137640),(1054,122060220457095),(1055,1153061709319930076),(1056,1148557009576796380),(1057,1657385142924738608),(1058,968365188880334983),(1059,140200014946463),(1060,9003074083391570215081),(1061,1044962122311327910),(1062,15503909074),(1063,123709488251039),(1064,76473118415829319271751849),(1065,1153061709319930092),(1066,14899929223),(1067,140202162249863),(1068,120960574963893),(1069,1720444884831944759),(1070,140202833797255),(1071,4686035992507624718367),(1072,1035953273654026336),(1073,2287643989510319243286),(1074,81919253839900),(1075,1387138925356941332),(1076,9335011860383552692264),(1077,140202162569375),(1078,1143996227424780340),(1079,1657394488773574704),(1080,262470492037476332793191841836),(1081,117110337872019),(1082,1139534415078654100),(1083,1139548161054572653),(1084,123709958094993),(1085,9408668240540769550498),(1086,122060220252295),(1087,175934678630432),(1088,140202162667679),(1089,963872030854643752),(1090,87421711712392),(1091,139102516387987),(1092,101708449873960),(1093,127557107761288),(1094,101712006660136),(1095,1153060609606779091),(1096,14430126215),(1097,8523224525001905684612),(1098,88521222914078),(1099,127555698237603),(1100,4259926916113489062430877611627308053745139743),(1101,3449209),(1102,3088705),(1103,2629736),(1104,57178765787168),(1105,123709756727431),(1106,8781695141208057848015),(1107,123705595429000),(1108,123709488152735),(1109,3383655),(1110,1720444882952871998),(1111,116010826260646),(1112,507587455961990950708201242668),(1113,116010826244260),(1114,140204712927445),(1115,1153061707440586911),(1116,9445872513899069612189),(1117,1153060608667254963),(1118,8043748802220791185540),(1119,3121529),(1120,117111746961556),(1121,117658213859381),(1122,10738630801),(1123,1396185707164614694),(1124,138552692867125),(1125,828755250907422853),(1126,14899962071),(1127,127008962683044),(1128,10921215642752396894246),(1129,1441221706256875551),(1130,127008694296791),(1131,940942028867007175288410570820),(1132,123709689569415),(1133,1139531116677685405),(1134,1720444884026613847),(1135,9335151507164830122189),(1136,1396170314471628838),(1137,1396149973036736550),(1138,2576128491667288936085707345477676),(1139,1013429776952729733),(1140,945855437886095507),(1141,9408938480160462225586),(1142,1044961022799421573),(1143,89464348029142593159110694),(1144,9335088446873368076393),(1145,14765695109),(1146,1711437685778645084),(1147,1396185707164639270),(1148,5132053807939250390002940544860292),(1149,1026920778988101686),(1150,175926021529632),(1151,134152700993684),(1152,1098979476430561444),(1153,1333121018595975206),(1154,1044962122512638121),(1155,130881457555906122228359190),(1156,1720444882952634419),(1157,13909417040410885677094),(1158,9408965508355296051359),(1159,8302025743298779676831),(1160,1396163716931960863),(1161,1153061709319880894),(1162,1396146124611698710),(1163,8560320698775009263749),(1164,1139536613564719249),(1165,14430126175),(1166,1819512527802261548),(1167,9003056068993060839629),(1168,959367336615452819),(1169,101165741351060),(1170,12349243425),(1171,1396146124611698719),(1172,1720444884831944735),(1173,1711436586065633372),(1174,14899929301),(1175,1099002567986733211),(1176,113260906021007),(1177,1135026966690889852),(1178,1720444885033271351),(1179,139654889193525),(1180,1720444884831887391),(1181,125358553505876),(1182,1720444884832018526),(1183,1040453574143000708),(1184,1044962122512515238),(1185,1013428127752904902),(1186,123709756727494),(1187,14430027923),(1188,896317493198864519),(1189,101167217672229),(1190,139654017376430),(1191,8117346605888185802900),(1192,8781695141208258961583),(1193,140202833797330),(1194,69521167673649961752740008),(1195,140203236532439),(1196,101166278246535),(1197,1035947774888738918),(1198,14093884498192089145375),(1199,4058770141607484588068),(1200,13208440781555660283974),(1201,1153045214430601376),(1202,1153060607928934560),(1203,9445746393866908729503),(1204,12349341829),(1205,101167217803421),(1206,114362497957957),(1207,12349513861),(1208,1035944471051493460),(1209,117112082825397),(1210,118211795779765),(1211,1040445876421034153),(1212,140202833797318),(1213,1040432681274720391),(1214,1143993478645424169),(1215,1153045214563803169),(1216,13208364209916567396390),(1217,1044962121102721159),(1218,101167351193639),(1219,13577375654783514107952),(1220,1148555358832025663),(1221,981897982156111924),(1222,8117310574342186369157),(1223,1819512527466668073),(1224,1098979476430561428),(1225,8781650092015765151889),(1226,981897982156013608),(1227,1139534415481462938),(1228,1153045214430208095),(1229,1720444885033402430),(1230,138549069578270),(1231,1720444885033213983),(1232,138550680191030),(1233,138553901416550),(1234,1098994319904645268),(1235,1657394489109307440),(1236,9261364533069014925476),(1237,8486322015906839584791),(1238,14093884498192089202719),(1239,12080873597),(1240,63777626210742465494925444),(1241,1035953270835454006),(1242,4949492320208892379604346455081124),(1243,1720444882952609847),(1244,1098979476296319109),(1245,126035128867289459990429732),(1246,130307430383781),(1247,1153061709319749822),(1248,9371954918371362455710),(1249,130857387729111),(1250,16846086342),(1251,1008926177124515936),(1252,13134568225872583925796),(1253,14899929235),(1254,118209647952019),(1255,1099005318040723589),(1256,13909313432329279275016),(1257,11363649242107862130708),(1258,130307430523052),(1259,14295670953),(1260,108202698242202934377373737),(1261,936862535100989575),(1262,9003002017000365400221),(1263,9445881522749270032589),(1264,140202162667727),(1265,139653480374441),(1266,14094708658021262041135),(1267,222108462784558),(1268,968383331761438748),(1269,13134644787616139747396),(1270,1603420021110669379),(1271,208915598762076),(1272,118211393142943),(1273,1720444884831576111),(1274,1148545463832297679),(1275,1603340298196131876),(1276,113945944440104512735600681),(1277,116010960257179),(1278,999917325514866823),(1279,14646949005897947717636),(1280,3088741),(1281,1396220891536703526),(1282,13134568226422474448964),(1283,92369446740008),(1284,210015244607582),(1285,210015244501051),(1286,134702322122836),(1287,1071984270166999255),(1288,65894242622850079749456006),(1289,108312969494662),(1290,125906363785385),(1291,14429184071),(1292,13134824933800324931652),(1293,1720444884026376251),(1294,623995532539951397781544075412),(1295,495453140528414790),(1296,1098979476296196244),(1297,8560329705974398263431),(1298,981902380337037398),(1299,13208332683068297371689),(1300,127008492937429),(1301,14899929159),(1302,1044962121573073032),(1303,117110337872032),(1304,8228216247351033626654),(1305,13134550211474074664996),(1306,134152767954996),(1307,8560329703775375245478),(1308,11437445230550093045801),(1309,1139534415078768836),(1310,1711436585126035547),(1311,15503966423),(1312,118211594543263),(1313,1044949476047986823),(1314,8560316187477793636484),(1315,8560298169780749336712),(1316,127557309087877),(1317,8560316187478465282246),(1318,89464348038150891925479460),(1319,9335178535360133734605),(1320,15369674899),(1321,131407076245695),(1322,9445881522747927675086),(1323,32946955232168386186657838),(1324,86871083065377),(1325,1040432681274720425),(1326,1720444885033402462),(1327,8117490718327281189009),(1328,9224471032275668664483),(1329,1468220762757849127),(1330,1396172513025081391),(1331,13208337187768711651407),(1332,140202431144134),(1333,10920936392637465042952),(1334,11437553313092724973609),(1335,1153045214564835488),(1336,1153045213557817503),(1337,67102983767833649421090950),(1338,8302021209459294101648),(1339,101167217770629),(1340,14430150791),(1341,13135149190774271000644),(1342,15302197353),(1343,1720444885033345086),(1344,968382783885336742),(1345,1657384043480358929),(1346,950348591616041092),(1347,101165741252743),(1348,1720444883556876350),(1349,1720444883556900895),(1350,14430150854),(1351,8117526753722108256404),(1352,8301859084818900123676),(1353,1603340847884836900),(1354,1044962122310951047),(1355,7047124667146835501097),(1356,1153060609204125915),(1357,1657385142991847465),(1358,100067639034004),(1359,959367887847833764),(1360,125906229469332),(1361,981889732597473426),(1362,127008962322567),(1363,1153045214564941983),(1364,139102516387973),(1365,13134644787616005259300),(1366,3080295),(1367,114362498449541),(1368,486445941139456068),(1369,7248584771),(1370,1040432680335081607),(1371,125908847091925),(1372,572014334193737798),(1373,9408965503957450866831),(1374,8117490718327281188997),(1375,108207052178212438181470246),(1376,125908847075476),(1377,37782953658532082238308398),(1378,1013430876867518624),(1379,123709487833223),(1380,9408979012007554154656),(1381,8523409190179820552351),(1382,125908377288852),(1383,12349415572),(1384,9408879933364501004454),(1385,968387732627292295),(1386,92369446150184),(1387,1139534415078768788),(1388,87971467501701),(1389,1008892638194090080),(1390,10738704517),(1391,140752589545631),(1392,9445746397715132317841),(1393,981897982155915292),(1394,14430126287),(1395,10671521937),(1396,1098995421161300116),(1397,101166412365957),(1398,12349243525),(1399,1441185968370745361),(1400,125908847075509),(1401,127005875314835),(1402,123705862881296),(1403,100066027552821),(1404,12349341831),(1405,1441205210763886623),(1406,1153045214564941981),(1407,1139531666433941652),(1408,1013422629388877957),(1409,9445746397716004724893),(1410,1396185707164614678),(1411,1396185707164639254),(1412,9445881521098660233422),(1413,123709488275615),(1414,139102651064525),(1415,139102516822173),(1416,139102651064477),(1417,572014330502176797),(1418,120960709206197),(1419,1044962120297414791),(1420,10738630791),(1421,3080233),(1422,3375208),(1423,2941032),(1424,2433128),(1425,117110337872008),(1426,1098999269652856979),(1427,15503909077),(1428,117110136447136),(1429,123709488226439),(1430,1153060607929000117),(1431,1720444884831682607),(1432,117110337593480),(1433,113945870671143168243367972),(1434,125908511531156),(1435,1013430876330262687),(1436,12282405039),(1437,574473397090852727759310225557),(1438,7342533810797430243462),(1439,117110337872050),(1440,14295687349),(1441,2547816),(1442,175928370511889),(1443,13577375654783513657391),(1444,11342708884),(1445,123707407458452),(1446,1139534415213011140),(1447,999917327125766310),(1448,13208337187768711438383),(1449,1013431426018943123),(1450,1603338648727339053),(1451,8523413689380193239175),(1452,224857241853998),(1453,990879889489084549),(1454,127557309087889),(1455,1657384043480211504),(1456,1148557008704381135),(1457,9335065932723052249140),(1458,60150848751903525773131908),(1459,824256600089084063),(1460,1711436585126027349),(1461,1098999269653250195),(1462,4685941425713019543593),(1463,4685941420764680347686),(1464,13577299091390355341329),(1465,118211594215559),(1466,468430992873930790),(1467,139648446742581),(1468,1148557009576796317),(1469,1720444883556876319),(1470,2150158270771006118244577152696359),(1471,86871888011294),(1472,1396149973305188390),(1473,210015244632123),(1474,1044962122311262374),(1475,11437553339481138307113),(1476,17613609726801645310645872814238875652),(1477,1657384043480219689),(1478,1711436585126060123),(1479,262470492037476332793191866414),(1480,1720444885033345118),(1481,572025879132880958),(1482,262474118076930293647676858374),(1483,1153061709319626942),(1484,125359358812256),(1485,9408974522152895906014),(1486,1026919682362122292),(1487,945894393560854487196821405758),(1488,98967321649204),(1489,126455112343654),(1490,15237582619218283315238),(1491,15436906601),(1492,9445881522747927412910),(1493,32038969428721473016610820),(1494,126454307012661),(1496,123155772080181),(1497,1153060609204166875),(1498,123709689569413),(1499,9408879922918536241297),(1500,10920936388788704559140),(1501,8191340761509778415773),(1502,12148088980),(1503,945894393560854487196821340198),(1506,1144040764491153513),(1507,125354795409436),(1508,15302156393),(1509,126455917649972),(1510,32040297639335176773623817),(1511,105015575683230),(1512,76473081517835373134643368),(1513,8302034753246746378385),(1514,9335047913926496157736),(1515,1040432129908023431),(1516,990909029164556421),(1517,210015244730415),(1518,5132021626031958939984251690188828),(1519,9335065932723455115348),(1520,1139534415614607388),(1521,702641815212294197),(1522,11275468849),(1523,8264789920549268078624),(1524,88517128921118),(1525,1008923424519356469),(1526,1153060607593455812),(1527,9335061429123894853728),(1528,1153045214564942031),(1529,65894242622850078675615876),(1530,122113314174696520581120029),(1531,9003002016997144002708),(1532,8264943077023539789887),(1533,13909417048110218911785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2745702,get4 s2745702 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2745702 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75400e85ef04e9 0x6a45358b510e9e 0xb0c3c6881f0f46 0x93c0da84670e12) (w 0x18e430b88ab0356 0x12fc2cd86b70d56 0x1fd43dc84ff0fe2 0x24f20d5c42110d2)) (q (w 0x15a423e8a670ada 0x1aac33688ab059a 0x151c2cd86b30d3e 0x15045d8878c836b) (w 0x876195842115e2 0x75213ac2c30f19 0x161c4da81751642 0x18544b981a90b16))) (q (q (w 0x16d4384824f04ea 0x1314195821d08ce 0x21a427f85910356 0x16b20d5c421041e) (w 0x23641d9421d87ce 0x2ecc25886a90672 0x23cc596886d0176 0x1e1c22c8591083e)) (q (w 0x1aac36088ab1082 0x2bc2c8859b0d5a 0x1c2a166c4590f0e 0x31c3c788030706) (w 0x93c1668b2d116a 0x116427f85910f0e 0x21a40d580e50a2a 0xf3c46c8356859b)))) (q (q (q (w 0x154182836706c6 0x5f434681db063a 0x14bc296830e8707 0x269c258898111ba) (w 0x1df412787990f76 0x11f63b38bf6861f 0x160c18e88771409 0x1644066885910ea)) (q (w 0x1a7c1c1830f08b2 0x185c34088ab0cda 0x1adc35686ab0d66 0x177427f84090b36) (w 0xc3e434824f0356 0x1c2c063815b17ed 0x6d63aa824f036a 0xc941d983470c5d))) (q (q (w 0x130443a83e711b2 0x6d43c780cd10b2 0xc3c3aa880311e6 0x16bc07282cd0bba) (w 0x116443484ff0b22 0xd720dac5150356 0x2fb2166c3670096 0x1a12187c4590656)) (q (w 0xc3c0d543838586 0x21dc4d3430f836a 0x166c359869f0706 0xe0e12784ff0b22) (w 0xd1c00885390b7d 0x1aa403188d906be 0xc142c888f315e2 0x75c1f485830656))))) (q (q (q (q (w 0x160c1c1830588b2 0xc3c2ee845903ae 0x6ae43481ab036a 0x23641d9834712b5) (w 0x21d438183e7064a 0x1e420dac75915ae 0x31c38682c3019a 0x6ac3f98515036a)) (q (w 0x15045d641b58842 0x6d422c832b060a 0x6ae21081ab0fe6 0x132a0dac4050e11) (w 0xc3e315831d1296 0x1d0439481cf1761 0x18e4210875104b6 0xc3a1c1c59b0d6e))) (q (q (w 0xe0c3c680cd0546 0x12fc2cd86ad0d02 0x2c8a187c4210fe2 0x1a7438443838542) (w 0xa841c1878d0586 0x218403a830f0f46 0x2dda187c1ab0842 0xe0e3998767039e)) (q (w 0x1e6439981551651 0x1bca1d9c2e105be 0x4ec2d6c15f0f86 0xeca2f4c7991652) (w 0xe0a1d9c2df0706 0x18e41d985e90cd6 0x2a221c1c59b0d6e 0x18e43368b07081e)))) (q (q (q (w 0xb842cd86b70d56 0x120406f86028767 0x12c42068a888bd3 0x166c35588ab0cda) (w 0x2692301c2e1081b 0x185606688590546 0xe0c1d986030f1e 0x11640d58591116a)) (q (w 0x232c33a4603861e 0x1c54548815b110e 0x2642315c2a10586 0xa842c8879910da) (w 0x107c45a87af0c56 0x18ae301830f0356 0x1e5409181ff134d 0x260446e833d14ae))) (q (q (w 0x1ea42a384b10676 0x22ac3568681097e 0x1acc34f86ab0cda 0x19e4598868a867b) (w 0x23cc19e82a10866 0xb6c17282e700ea 0x11642cd81cd05aa 0xb0c3c742db881a)) (q (w 0x3cc0ad80cd0e16 0x1e94150807501ea 0x92c4d342db85b6 0x180c16d862a867b) (w 0x2e9c18780e50356 0x1024289885085b7 0x202a16dc1ab05b6 0xb6c21087f3116a)))))) (q (q (q (q (q (w 0x221c46586a0861f 0xa843868a9102b6 0x1c340e789aa881b 0x1d6414482c3160e) (w 0x1032219c63905b6 0x1adc21987a70586 0x10843f9830f0b36 0x1e42187c2db0356)) (q (w 0x6ac2c8830f0c2a 0x108416d87f308b2 0x6ac20488f085b7 0x201c0da41ab85b6) (w 0x96c5f587410586 0x4f409741b58842 0x201c1fd42db96aa 0x2864142430f8e12))) (q (q (w 0xffc294858b063a 0x3342c885bf10b2 0x68c16d830887f7 0x244416f857304c2) (w 0x51c18442db8e82 0x176c4c982d50dd2 0x2fbc2ab8345094a 0xb6c394830f07f6)) (q (w 0x1fd42d781b50f1a 0x1a0435b86390c8e 0x169c3f8859b0d5a 0x1dd43fd824f0356) (w 0x31c20241b58842 0xb6409d813d0e12 0x101216cc7f10fea 0x274c3848807015e)))) (q (q (q (w 0xbec14d82590586 0x240c0d082d90e52 0x169c2fb86170fe2 0x8543c642d98f46) (w 0x16440da87a305b2 0x6ac2cd86b709be 0x6d621087750ff6 0x83c0da85c30bc1)) (q (w 0x8562108274836b 0x96c3a081cf0e51 0x166c35b86390ea2 0x108410a87090f1a) (w 0xc4c47986a684eb 0x31c13a87a315e6 0x6d410a870908ce 0x6d44eb81ab0842))) (q (q (w 0x11f20dac4211732 0x219c3a080af17d2 0x200c3cc817d04b6 0x1adc2fb86390f02) (w 0x18c5f142158b36 0x3c407a80bb018e 0x2a1c36e427597d2 0x1bf405d81470d52)) (q (w 0x5540e78bf70612 0x1da439d871d049e 0xb842f488f304ea 0xa2415288b5042a) (w 0x1aac22c84210b22 0x6d42cd86b70c8e 0x9d6161863c842b 0x1ebc13a80c716ed))))) (q (q (q (q (w 0x166c35b86170f32 0x21dc36c4275916a 0x2b5c43a8583063a 0xb6634084590b22) (w 0xb6e0e2806316ad 0xbee4ca86590ed6 0x18bc32d82db0f49 0xf9c19282fb05b2)) (q (w 0x2b5c43a858707d2 0x2b5216cc45911e6 0x2fa412e42db818e 0x191c4e985711272) (w 0x1a0435b85f70c2e 0x1df4355866d0d5a 0x9762cd86b30d3e 0xb6c12e82c317b9))) (q (q (w 0x108416c80af018e 0x1ab410a827509be 0x9760d581b50b36 0x7140318b571315) (w 0x1c0c2c383e7064a 0xb6639d8ad710ea 0x55459b855f0b11 0x51c18482d50536)) (q (w 0x1c745eb80890dba 0x18c1a680531626 0x2ec43286a9038a 0x1da43c1824f05b2) (w 0x22d413a88f304ba 0x166c35b8647042a 0x6d40d58459083e 0x85645a81b48113)))) (q (q (q (w 0x172c11182c10065 0x102c20785771416 0x18e412d8b0711ee 0x1aac170866d0d6e) (w 0x6dc35440338b36 0x1c740aa8bf70176 0xe0c2f480330e76 0x1aac03a88f3042a)) (q (w 0x116426f85910b36 0x2240e681b50356 0x161c2888a948067 0x1c0c1c38694836f) (w 0x144456b83e9036e 0x278c57b878284bb 0x23cc10a825d018e 0x11640d580890066))) (q (q (w 0x26f41424033836a 0x160c2c583250b7e 0x1644066885910ea 0xce0da803308b2) (w 0x2882044c3e310e1 0x2b5c0db87030546 0x298210ac0cd0b22 0xc94381816f170a)) (q (w 0x21d42c18587036e 0x6de288859115ae 0x31c3e382c3178d 0xcc0d58a7d036e) (w 0x85453e41b7836a 0x6ac0da8033036e 0x14ec2da820e8067 0xcac2698bd1036b))))))) (q (q (q (q (q (q (w 0x143448284c30b22 0x6d20dbc0330356 0x164419584d3060a 0x6ac28689050986) (w 0xce0db82730066 0x6ae0a4814b0da5 0x1daa0dac8ad1131 0x18620dbc78105c2)) (q (w 0x6c60d8860b056e 0x238c14680e10582 0x13c2070c25b0c72 0x1fd2107c3490a22) (w 0xf943ed842312ae 0x20443f48805109a 0x97603684b2842b 0x223413ac503143d))) (q (q (w 0xb6e28e851b05b3 0xce428e851b04e9 0x32c32b42fb8832 0x1dec03a8acf1662) (w 0x106419c82db05f6 0x108c3ed83e51122 0x1c3a16dc2150fd2 0x1e4c17dc15b0586)) (q (w 0x252432b89b912d2 0x15f424789791396 0xce416c89530b16 0x1ea428e851b12f2) (w 0xc1645f859a85b3 0x1fa416d82d90fe9 0x195a10ac2151022 0xdc1b142d98cce)))) (q (q (q (w 0x1dec56780750d12 0x138c19c84f70a06 0xb6e28e851b09d2 0x2d3c16a846f0b95) (w 0xb6407a430f8532 0x213440242d992d2 0x1b3444d859b0a06 0xc4e20b846f1412)) (q (w 0x2824367869f0ef9 0x9d4402438388de 0xe0c20d83390692 0xe0e28e851b111a) (w 0x1f6c21182fb0fe9 0xc4c1f683e505b2 0x27344b7865685b3 0x2c9c3ed42ad855a))) (q (q (w 0x2b2c18043138846 0x71415683130fea 0x1b3434782db100a 0xa5c16a81a10b8e) (w 0x1d741328b39050e 0xab62e1851b0a3e 0x195a16dc2fb0621 0xf9405d80cb1122)) (q (w 0x1fd421187db159e 0x1e4c16c877b05b6 0x8543d48383055a 0xb2c3cb42158fd2) (w 0xb660d18b88855b 0xb6e1ff8b3b07f9 0xa5a17dc49517a5 0xb0c382431384ca))))) (q (q (q (q (w 0x14ac28385668707 0xf8e2ee8a54870f 0x2a9a1fdc5911765 0xb0c3c54405889a) (w 0x113454c841f0b26 0x233420f815b0e0e 0x1762205c44d0972 0x15ac3f086a30562)) (q (w 0x16f429482530dc6 0x1c945d9858f1276 0x102c1ed83fb0dca 0x12d409d83c3080a) (w 0xac622685a90972 0xfee0b881730b19 0x1e2a202c0510535 0x1972205c789083e))) (q (q (w 0x1052206c033083e 0x12345f844338686 0x10ce246843288fb 0x1ef2259c48d14dd) (w 0x13d2274ca25083e 0x1a7c421451d8b0e 0x1234570453b8d66 0x162624382b08aef)) (q (w 0x17664e286230b6d 0x106c20c842f094d 0x876229821c885f 0x251c496842b1179) (w 0xb2415d88e48c07 0xb2415d861c8c17 0x2361de808c8c2b 0x123c29041318262)))) (q (q (q (w 0x16fc2d385e0877b 0x1cc36e45218b7a 0xcc422b83fc8c47 0x167416984168663) (w 0x8140ea42d38b06 0xfb413680ac8c57 0xc5c18c8414815b 0x190c44d8b1a8c5f)) (q (w 0x1e8420f879e8c7b 0x1cf4035831a8caf 0x2bcc15081bd03ca 0x107c01987d48637) (w 0x5bc0b984f08cd7 0x1a263a683490d0b 0x1a8624f84991315 0x1a8e3c580330815))) (q (q (w 0x5e44e4820303a9 0x1ab434086b70c2e 0x5cc0b784f482f3 0x1b3e14f86b08407) (w 0x171a358c2a10d61 0xa1236cc59f1076 0xb2c39d88650b32 0x19740b68171058a)) (q (w 0x1c0e00780130012 0xb54170829b0d29 0x3c00481710026 0x16041c3471782de) (w 0x144432d8659049e 0x3c00480130a1a 0x1d5620f87028e7b 0x2f2239ec73d0d12)))))) (q (q (q (q (q (w 0x24009865d119e 0x107c39e816d001e 0x1d6439e84f70d12 0x1dae43587188e7b) (w 0xa6c33a869505be 0x5bc0b882d50e2e 0x3c00980090cfe 0x243b5867e8e2f)) (q (w 0x1d423b5c00f0026 0xc240a282fd077a 0xa242cd86b70c8e 0x103433f81f903e6) (w 0x49c00780130012 0xa6c2e9841a8f0f 0x5c43b587870d2a 0x103438b867f02de))) (q (q (w 0x1c5e00780090026 0x157c1ddc3bb0835 0x13dc32c824f0e2e 0x19fc3448349041e) (w 0x151439e8763081a 0x4c0f9817302de 0x1a263ac800f0012 0x1d8a101c3490405)) (q (w 0x1d34206c40d0eaa 0x4c3ac86890406 0x1032101c00f0012 0x103600780090026) (w 0x24009834311f1 0x164420c8689801e 0xf943818763161a 0x4c004867f0cba)))) (q (q (q (w 0x140c5b64703801e 0x1cf621187508e2f 0x1cec0b681710509 0x139416a88e08eab) (w 0x1dac2518339026a 0x4c004867f0e32 0xef439e4135801e 0x22ac09a812705fa)) (q (w 0x19fc0fc81f30d56 0x1c0c34a82cb0ec6 0x3c00480130406 0x169c1fd89fb0b36) (w 0x5c165876303f2 0x4d600780090026 0x1c5c2cd8a171215 0x13960d482e107f7))) (q (q (w 0x139433a8b430269 0x80c0d48a3501ce 0x3c00486950cfe 0x39e39d80c50026) (w 0x39c39b82a31469 0xa8c44b40e78e76 0x4d627b85030e6e 0x5c2c982cb0ec5)) (q (w 0x1cec09a80c501ce 0x4c00780090406 0x13960b6827c81cf 0x6a40b583390831) (w 0x22ac27282a30cb2 0x165c32d859b0d56 0x1a5407387550afa 0x3c00480130cfe))))) (q (q (q (q (w 0x80c39d8135081a 0x136a073c73b0d9e 0x5b419381358a72 0xdea0b6c58f02e6) (w 0x163c1a1868907d6 0x1284180417382da 0xfac1bd84e5893e 0x5b40b984190836)) (q (w 0x106a0b6c1f903e6 0x7e40f9834309ca 0x11c4160855082e7 0x1aac3368a0b0b96) (w 0xc04248859b0ea2 0x1d0c0fc81f30ece 0x1cf2272c46f05aa 0x140c20d84e512f2))) (q (q (w 0x5bc14d82030e06 0x19fc358865902e2 0x1396009800f0012 0x1d441f1c48f07c5) (w 0x1a263b184df0846 0x1a243b3854704e9 0x19641be84e50672 0x5b432d84bf0d62)) (q (w 0x80c38182c50ec6 0x5c40b7829b02e6 0x3c00980090cfe 0x126424d830082db) (w 0x5cc0b6837b119a 0x5bc14d81f903e6 0x4c004867f02e2 0x2a5c34a416d801e)))) (q (q (q (w 0x3c00480130a06 0x128c55d813882df 0x249c33a87190b4e 0x7e435b863911ee) (w 0x4c004867f09be 0x5bc2cd81a9001e 0x5b434a82c50ec6 0xdbc009800f0012)) (q (w 0x2432c82030a06 0x42a09cc013001e 0x35c39e810b88be 0xfc400480131692) (w 0x128c09c870304e6 0x5b40fc82fd05fe 0x103433f81f301ce 0x4e600780090026))) (q (q (w 0xbf409c81550e79 0x5b438181f903e6 0x1cfa09cc40d01ce 0x1d441de816f82b6) (w 0xe9c43841718846 0x2a242b685a309c2 0x1d0c17085e50a8e 0x1e435c41738eba)) (q (w 0x44416f8121168a 0x176c3a884a30d16 0x19d40b885a7077a 0x1be4234855d02e6) (w 0xb0c15b82c10ec6 0x137c0fc81f3058a 0x191c1b7837d06d6 0x2994355866d1156)))))))) (q (q (q (q (q (q (q (w 0x13fc2cd86b70c72 0x3c004869504b6 0x5b409c87030026 0x80c206867f01ce) (w 0x44600780090026 0xcdc07b85130549 0x2b145ae835f023a 0x28404f808f0772)) (q (w 0x3c00483db00e6 0x8fc12986b903e6 0x166c359869f1086 0xf0c3b3854709fe) (w 0x121c2c484b70bba 0x24101837b11b6 0x56c2308013001e 0xfc4230815b158a))) (q (q (w 0x2c42ac411d84e6 0x1be408e873c8163 0x44416282c30ec6 0x19fc38180e702da) (w 0x3c0048013081a 0x29cc1dc81328013 0x115c4b1400f8836 0x4462f085ba81cf)) (q (w 0x4762718a6309c1 0xffa090c43b1479 0x112c25c413388b6 0x5b61ed890e8273) (w 0x10620b8c83b16f5 0x5ce0048319062e 0x7ce27f85470db1 0x2a220fcc4a30c5d)))) (q (q (q (w 0x8dc2af42039076 0x47213ac4f109da 0x28ec27442fd8c92 0xc6418a82c50ce2) (w 0xddc1b6837102e6 0x9442b542ff8012 0x10844e343018796 0xddc0b98a2505fe)) (q (w 0xbfe004836d06e2 0xc5420f89730cb9 0xddc0b98a250632 0x1aa4004836d06e2) (w 0x15ec43842ff85fe 0x111c21f82bf05a2 0xdbe0a0885e857f 0xd82158c5dd0561))) (q (q (w 0x84c1c7819b0056 0x29721b0c81309a6 0xc221bdc3ab0a9a 0x32c20143ab923a) (w 0x23d433982be8797 0x1ab435f852b0b3e 0x1acc34f86ab0cda 0x2e4064867e857f)) (q (w 0x184035867e881b 0x12fc1ad8244887f 0xd6e00582fe848b 0x111e1ea88d9002a) (w 0x245202fc05f0109 0xe45ec40858352 0x15661278bb889cb 0x19d22f2c49b1199))))) (q (q (q (q (w 0xd41f28a511122 0x2052317c7e1166a 0x180c38a8463059e 0x1d9c4488675017e) (w 0xedc1dd460387ca 0x1194229800a8777 0xd3e1a789428c93 0x213440584bf01f1)) (q (w 0x5d40cf8975063a 0x18bc3a3880307ca 0x164449b40f98fc2 0xd401c83e50806) (w 0x3e401c89750f32 0x2f142cd40398fc2 0x132c34086ad109a 0x21344058bc5097e))) (q (q (w 0xc7440183e502ea 0x67e11e855e81f3 0x3e631780f90fc1 0x10e42c8841d1029) (w 0xd4272823d8806 0x19d201ac3e502ea 0x14441b18065128e 0x8f41ff40658692)) (q (w 0x166c5008a92847b 0x21b2201c8150a56 0x100c2c883fd0c06 0xd4032880b047a) (w 0x1f2440183e502ea 0x1f84317803901f2 0xe622d8a8e806b 0x1fbc01982cb1029)))) (q (q (q (w 0x166a032c7e1006a 0x74c3fd40f993a2 0xd43f780c70842 0x8f603287150fc2) (w 0x116c01c815b129d 0x8f406384210ff6 0xd43f780650e2a 0x121c46640358fc2)) (q (w 0x19619683ca8073 0x205211ec4530801 0xb141618715161e 0xf2e2b685b0865b) (w 0x12da099c0c70265 0x304200440388b6 0x2bba060c59907d2 0xdcc235441d8282))) (q (q (w 0xebc1ee44e586d6 0x22f41a1800a8b63 0x1aa413781b88c07 0x273c511818f041e) (w 0x2e845e5858f0986 0x262a0c7c4f70f8e 0x6e621583af071a 0x2af2107c45b135d)) (q (w 0x1534115426f88be 0xdbe126836e8c5f 0x1b7217ec2fd0c39 0x180c20c406980d2) (w 0xf94586892d0936 0x18e434782668cb7 0x1a3e52486a88d13 0x14bc4d381ff1525)))))) (q (q (q (q (q (w 0xd24258879083ff 0x124c4c546958672 0x1b4434486cc8d63 0x5d407c46898b8e) (w 0x1e3419581328d73 0x1b3e20f84210f12 0xcc62ca83311315 0x28a41a481b906b9)) (q (w 0x13dc1958ab71796 0x1a8420b46d18f8e 0xc1618288f48d43 0x1e6237cc8230e39) (w 0x108c3c64703933e 0x262a38cc7890e2f 0x262a39ec3cf11aa 0xe342258743879e))) (q (q (w 0x165426188128e8f 0x1d5627b87c70656 0x1e2c3c481b91259 0x1e323aec4210846) (w 0x262a3a3c75d0e8e 0x107c3c583cf119a 0x1d743c687470f12 0x17020dcc38d0372)) (q (w 0x17061d883ad0bce 0x15aa2f3c2e10b8d 0x1b7412987478b02 0xaec171475d87b6) (w 0x1dae210878a8ecf 0x2e7a3c3c253027d 0x1f262a388ab0cda 0x213418e8a050f21)))) (q (q (q (w 0x1e6240fc3e50a82 0x119447a898b13c2 0x14ac40f843908a6 0x1bf44328b350f1e) (w 0x1a041f283f10596 0x1b442cd86ad0d7e 0x207e11f8b128da3 0x1a8a411c4230f11)) (q (w 0x270c3dd418f831e 0x29a44c548518a8a 0x130c286855711be 0x1a8c2c783491386) (w 0x2adc4f083c08aaf 0x208c1e0c6a307ca 0x21443cc85f90f1a 0x138242fc6a30a8a))) (q (q (w 0x1f0c36e48698672 0x294c259813b02be 0x17e41de85dd05aa 0xf043c484230f1a) (w 0xf060c786a30aae 0x130c286823709e1 0x155e2ad855f0692 0x1c7243ac82d0d45)) (q (w 0x21e4237849102e2 0x2d8c3cc818f0dba 0xf042ab89c30f22 0x55448741718d46) (w 0x21dc09f871c90ef 0x1a8c1e08799031e 0xf060b8825316c6 0xf041e185810ad1))))) (q (q (q (q (w 0x63c43a817104a6 0x18c1af417190be 0x32c30183c185fe 0xcac2288a510372) (w 0x1e2455b8b35161a 0x1cec0b8878d0846 0x106c35141718d46 0x2c7c34a458188de)) (q (w 0x63c35185810d2b 0x1a8a2c0c1710f1e 0x5c43c7818f0d2a 0x22a432d87188d2b) (w 0x172c173871d0e76 0x1a542cd86ab0cda 0x1a563518581031e 0x131c3b4831f03e1))) (q (q (w 0x1e5452b85110f12 0x15b42d184f3164e 0x242c505885b0342 0x15143c787930f0a) (w 0x1eec1a4854d0a9e 0x1e0c17086a30d2a 0x1aac33686ad0d02 0x16040b8818f0b36)) (q (w 0x262c09f806882e3 0x63c454882d0e3a 0x71417f87170d46 0xfac3b484f5049e) (w 0x1b2c42689e30b0e 0x5c42a28b270f12 0x1a8c34a87bb0692 0x2c3435040698b86)))) (q (q (q (w 0x2a120b8c6a307ca 0x5c4411418f80da 0x223a0b8c0690f32 0x1774416895316c6) (w 0x169c35181710f1a 0x46a034c0690f32 0x6e425c411b86d6 0xd5420c41718976)) (q (w 0x1a5613682968b03 0x229a350c0690f2d 0x21944424719818e 0x1b4435047958dfa) (w 0x208e10284cc8da3 0x7da42fc2e70e39 0x12da0fbca89130a 0xb841ba487582ba))) (q (q (w 0x157e11d855e90ef 0x9be0ad80c304dd 0xe72446c3d700bd 0xd6414d439d8e02) (w 0x105c20d858b0672 0x7e00f832286b3 0x1c0616f8b410f59 0x1dfc127889f0612)) (q (w 0xcc3d8488f8066 0xd343e248978f96 0xbd42af84ee9133 0x99415a82810526) (w 0x254411d829a914f 0xedc453423b8386 0x4c2cb84c309e2 0xfb41f4858303de))))))) (q (q (q (q (q (q (w 0xa4c14048a7814e 0x130c15a48ad84ca 0xfb41f485830b2e 0x22b445384ee856b) (w 0x165c26180a7056a 0xa1c13d8256856b 0x24bc2d582af11d2 0x130c0f782b50b1a)) (q (w 0x1c1212bc59704ca 0x2e4142427b8596 0x9940e181fd032e 0x70e12b80130b2e) (w 0xa6c2c685d10abd 0xedc2cb8265014e 0x130c0e184ef09e2 0x165c0cb8284814f))) (q (q (w 0x70c11d81fc8387 0x9940098257014e 0x29e26188988027 0x29c32e841f0cfd) (w 0x29e26188ed0026 0x95e26c89170629 0x13b40e283170332 0x4c2cb84c309de)) (q (w 0xbfa157c0a70012 0x95e2cb82570332 0x65c0e183f909b1 0x25342e882f50b1a) (w 0x714278823b0536 0x165c13284c304ae 0xabc05380090026 0x70e1aa87c4814f)))) (q (q (q (w 0xc5401b8a130509 0x6640b9423b8b2e 0x994342823b09b2 0x29c0e180130b2e) (w 0x4e05383490986 0x66400583330269 0x143400940a78b2e 0x4d623185be8027)) (q (w 0x1dc40e1c41f0ee5 0x165c0cb81868477 0x13d42e9829a830f 0x1ba40a0872884af) (w 0x7141a98ad0855f 0x2ec0658370856b 0x112c22b8994862b 0xd4e21087748667))) (q (q (w 0xa640f3826b0415 0xc6c150807514b6 0x1e5438e420b8a22 0x18c14cc2cb058a) (w 0x248403686a88637 0xa6616289af0532 0xbfa1fcc17d01f1 0xa62276c0bb0196)) (q (w 0xfc40938b410636 0x134c1cb88128533 0x82a16dc32b05b6 0x2d0c463420b837a) (w 0x9a417f431b8ae2 0x9f42cb81990502 0x157e1f686a889eb 0x4c22d5c03911cd))))) (q (q (q (q (w 0x13fc5d141318472 0x174622c8bde8473 0x6522e9c45917dd 0x122415841958a1e) (w 0x1de0ac80768563 0x5b232ec58f11bd 0x127c2e0416d82ae 0x4d62c881348b83)) (q (w 0x5e2342c3d50e79 0xdc095417989fa 0x4ae28282be806f 0x6d215fc9ef0c29) (w 0x8bc04741b593ee 0xd9a047c0a10136 0x13ec400422f864e 0x142c3bf44fd9012))) (q (q (w 0x1cf627f88088c2b 0x1e562548807096d 0x24aa3e2c4610249 0xa9c14648a78b3e) (w 0x143442542a98552 0x1e4446484b8986 0x22b62278afc911b 0x2b2245ec2e10d11)) (q (w 0x177c3b048bf891e 0x2fe05f8b249197 0x256a46fc14715dd 0xcc3ec48e187b2) (w 0xc944ad48e7883e 0x239c3f387d9169a 0x23d6243810691e3 0x57447387e711e2)))) (q (q (q (w 0x118447a48f188c2 0x23d60ae841f0fce 0x1d1a470c3d311c1 0x295c330824b079a) (w 0x153c2a6861f10e2 0x282c2e485cb0b46 0x24425488050f82 0x20ec405872d05ce)) (q (w 0xdf448c87fd174e 0x11bc246849112b6 0x22fc47a88e1096e 0x107c3f3815d08c2) (w 0xf4c24684b68c3f 0x57423088f10cc3 0xcc3f347478c3e 0x187e30f87d90e8e))) (q (q (w 0x1f9a3a3c3cf12b5 0x11f44ad47c191ce 0x11f40ad896488fb 0x11f63e084610b12) (w 0x10d41bb80c303a5 0x1d643718ba70472 0x5042ee880b04a6 0x265c080861f0dda)) (q (w 0x12dc1e7895b0f82 0x40623e846102b6 0x54446d8747096d 0x1f0423081010e5a) (w 0x1234243895a8203 0x1c82080c7c10202 0x13dc5d38239064e 0x124439681410dc6)))))) (q (q (q (q (q (w 0x177440587c1095e 0x187c376847d04a6 0x56c08541d38202 0x1dc2080c1d30202) (w 0x4e20e9c77f0066 0xb0c38941398916 0x11f6063873e86ef 0x2c0a257c5c10975)) (q (w 0x2dc08f458988b6 0xd741c88a4a8b83 0x187e28089868723 0x10da390c10b0c05) (w 0x75a07fc0ff089e 0xdd221bc3e70896 0x19c23a3c59b113a 0x18923acc0c90172))) (q (q (w 0x108c3ef462580da 0x20ee21187f8900b 0x130c467832b06c1 0x10843fc43618b2a) (w 0x22fe30a888e913b 0x237c378815f1189 0x18543bf82df113e 0x1ae414248e18046)) (q (w 0x93c2cc862504d2 0x3340aa80ef00aa 0x1ae6151877f0c2a 0x1cc416f86151141) (w 0x1dfc12780230d72 0x1dbc2ef48e78546 0x23cc25b84bd0982 0x239c09e871308b6)))) (q (q (q (w 0x1ae4398876306d6 0xf9c22588588983 0x115c06682248edf 0x21642c58b3e91cf) (w 0xa8c06688e090b3 0x238642c86b90e62 0x107437883d30981 0x2384389815b113e)) (q (w 0x1dfc3b788e71266 0x1cc416f82a30c2a 0x1fe442c80230d72 0x4f415188be8983) (w 0x116c38986b90e62 0x2db235cc7f90982 0x20244f088151456 0x1fb41f2834f091a))) (q (q (w 0xa8c3bf86150d72 0x1dbc47389330046 0x93c450434f8ff2 0x24b444787ec891b) (w 0x124c30a8713027a 0x116c3b788e71266 0x2d2a260c7f90982 0x1ae61a787f9019a)) (q (w 0x130635c84c10e61 0x10721a7c34f145d 0x1bc41738859913e 0x130440a834f02be) (w 0x1cc43fc877f0c2a 0xd3e0668bbd0d72 0x23a408280fb1439 0x3bc312859907d2))))) (q (q (q (q (w 0x4161a784a9019a 0xb7c3a388c50de1 0x8c30a81050e62 0x334594877f145e) (w 0x5fc2f74105869e 0x28cc5fa80d901ba 0x18e434087130522 0x1adc35681590c8e)) (q (w 0x6a43a3859b0de2 0x20243bf87010f5a 0x2ef418e88011682 0x20344ba8b35164e) (w 0x4ec1a780cd0f96 0x3cc43986248983 0x185426046b9819a 0xa8c1a784210fda))) (q (q (w 0x130639881050d72 0x287235cc421069d 0x1ae43f683e50bca 0x33408284c1029e) (w 0x4161a784a90b32 0x99406480b916c9 0x13060828804869f 0x57c40a83790de1)) (q (w 0x4b43fc873110ba 0x18cc0ee88450846 0xc4409d80750326 0x2e4338834b0836) (w 0x1f7c20f87ed0546 0x1062096c0c9020a 0x19c41a5812d1166 0x107c3f680c90172)))) (q (q (q (w 0x2ef415181050fbe 0x1c0626087f88d73 0xa8c55a873d0d71 0x1ae606480b90ce2) (w 0x64c09684f70c65 0x2e4338834b0d72 0x107c3f680750192 0x4b65de81050fbe)) (q (w 0x2132319c9f91011 0x6a42a288090a3a 0x11bc48585cb0342 0x1aac336834b0836) (w 0x2be401182e10b36 0x1f7c3bf841f0fda 0x20540968615020a 0x21341a4851c8ce3))) (q (q (w 0x6840d485451012 0x1aac336890b0b96 0xce41a486328a3b 0x1fb428e846f0836) (w 0x1dfc30a859b083e 0xb8408287df025a 0xbc4414451d902a 0x147401180f08c67)) (q (w 0x254a28ec6710eb2 0x1d64077467187da 0x1c04338862510ba 0x1f7c20f87ed0a3a) (w 0x57c41d451d820a 0x2054371824d0de2 0x2342312c7310276 0x1f0c37846b98c2e))))))))) (q (q (q (q (q (q (q (q (w 0x147430a813b02be 0x1c0639882df025a 0x1c0239ec2df10b1 0x147426087f902aa) (w 0x8c1a789908e03 0x25e42be87010f5a 0x1fe40aa862512a6 0x107c3f687630982)) (q (w 0x14743bf81050fbe 0xbf2011c12d0c2a 0x12fc55841059706 0x1b443b5412d89f6) (w 0x1e3417ec4230f12 0x147630d864a8983 0x24ac0bf85a10796 0x1a0429585071376))) (q (q (w 0x1ac425b417f8d7e 0x1094432815b1182 0xf0c0bf84390892 0xbf43c68631074a) (w 0x1acc34f83871716 0x1ab434086bf049e 0x1e242cd89af0596 0x1e4c3c285070a56)) (q (w 0x255c205417f8d42 0x1e440bf84c107e2 0x1c740a884bc82ff 0x2e343c68b9305ce) (w 0xf0c31888710876 0x229c5c58b470872 0x1a0435f869f0dfa 0x1ab4359812b0ce6)))) (q (q (q (w 0x167c16482bb1636 0x1e4c0bf87990bbe 0x14ac2d785070f0a 0x290a095c24f0d42) (w 0x71c1c3417f869a 0x4cc3c641c78a56 0xb8c5b481210f12 0xb245c581c70c62)) (q (w 0x22ac34f89af0576 0x1acc18e86810d7e 0x2c6c09686ad0d56 0x4ac29585070f0a) (w 0x4ae3c781218d42 0x1be197806f06cd 0x2cf20e3c24f11a5 0x106c171c34b00e6))) (q (q (w 0x2ac138858c8797 0x6360c6879a84e3 0x10ee34289470d1d 0x11bc248885f1041) (w 0x1bf40ad81708893 0x19b416584490bbe 0x1e5c3cc8b1b0d56 0x10a22c6c78d00d2)) (q (w 0x2e4c36e84f70c46 0x1e2424082e706de 0xa6438e436f883e 0x1e5c3cc836f0533) (w 0x1e2c20f878900d2 0x1e2a1b7c78d0b1a 0x19b414c86d10e06 0xdbc5ce859b0d56))))) (q (q (q (q (w 0xa660348797039a 0xa642058449147d 0x2e742cd86ab0cda 0x1e34034879706de) (w 0xa6617e81cd0f32 0x1cec14c820b0ed1 0x6f40c688928533 0x222414c873b009a)) (q (w 0x1da2026c1cd0512 0xb6a0c6c04d0242 0x1434351840b0b2a 0x6343c784c3009a) (w 0x143421d84c0831b 0x1da41a481210f1e 0x1360c68005009a 0x634026873b127d))) (q (q (w 0x13424784c0809b 0x1542026c18d0532 0xe4390418d8b46 0x1e34247897902b6) (w 0x1cec16586fd0846 0xa6635083f10816 0x19b43e48a171511 0xb9c026879105b7)) (q (w 0x102c14c8799163a 0xa661f8804d1796 0xd6217ecaad0f21 0x1e643dd87c905aa) (w 0x22a42c183390d0e 0x13fc427849102aa 0x1c5c455804d0f22 0x13420582fd0d56)))) (q (q (q (w 0x13614c871d07e2 0x5c214cc57f0b7d 0xb2c432417182a2 0x4843b48889159e) (w 0x1e5c14481d70f1e 0x1343c486d10d46 0x1a8c3cb84c1041e 0x83e02687890da2)) (q (w 0x22244d880cb15d5 0xfa4144873b0ed2 0x32e0268789041e 0x4843c786cf135d) (w 0xf9435187970f16 0x32c0268789041e 0x32e16e85ec809b 0x1482090c50d06c1))) (q (q (w 0x28ac4fc420f8a7e 0xaac26042fd8a06 0x1f1c295875c8557 0xf9c20085950f1e) (w 0x6e41e186a30f2e 0x13043c5841f0f12 0x1e241ff838b0e86 0x6e4260878b083e)) (q (w 0x219435182ac8373 0x6e63c5841f0372 0x26ba1b0c45b10e9 0x1e2c20f87890266) (w 0xc9435187970982 0x1e2c20f87890556 0xaac1b089ae8557 0x13043c5841f0f12)))))) (q (q (q (q (q (w 0xaae0dc86a30f2e 0xd8624b81510805 0xdbe16f81410f85 0xdbc38e84970889) (w 0x1e0c16586fd08b6 0x1e2c20f8789009a 0x6e435187970982 0x1aa2155c2ab0dba)) (q (w 0x1654037845716d6 0x1f1c3aa832b154a 0x1a8c27b8ba11796 0x13043c5841f0f12) (w 0x6e63cc82ab0372 0x25e2155c15b0981 0x1cec15588cd0e42 0x1e640dc84c1091e))) (q (q (w 0x1bf403482ac8373 0x21443e340698372 0x19b437c41b980d2 0x106c355846f0922) (w 0x1343c181b90b36 0x6e635080690982 0x25dc3b481210255 0x16bc26083d5064a)) (q (w 0x1a842d787550d42 0x1bc2af84328257 0x1e2c511868504ea 0x130c0958789083e) (w 0x130427b8ba10f8e 0x1b62037c0690b86 0xb8435087bb1796 0x4ae034804d0f06)))) (q (q (q (w 0x25744d781710e39 0x6e4237866d0f16 0x166c36c8b930d56 0xb842ef812b00de) (w 0x1343c186a10b5e 0x1be03485c30982 0x13042ef8589135d 0x102c03485af0b86)) (q (w 0x19b43c589ad0e3a 0x2e4c237859b0d56 0xb84037834900d2 0x136034804d0f06) (w 0x10dc19883e90d51 0x1e2c20f8789032a 0x1f1c1a48345069a 0x13403784c11742))) (q (q (w 0x94c421404d8d42 0x4aa034c6b30d3e 0xe9c270404d809a 0x113422e8a2480df) (w 0x5c61c285ea8257 0x65624484931449 0xb840d4831b0d11 0x228c21980108373)) (q (w 0xcc20f87d68557 0xc6e2be88fe855b 0x82e5d3820b14f9 0x2a7a192c9611279) (w 0x1f7a198c265053e 0x3fa1c5c7ed083e 0x290432440ff8916 0x8a2205c2ff01a2))))) (q (q (q (q (w 0x8842a981ad0436 0x2794114421b85de 0xbbc1108553035a 0x1b2c1a483c08443) (w 0x3bc03182fe8453 0x126446642ef95ba 0x10a605b82fe8783 0xbfa112c4570449)) (q (w 0x10ee53b875b15f2 0x9b436583ed12a9 0x2be4188896905fe 0x82e004820a8623) (w 0x1116028804906bd 0x1fbc224c41f0fc1 0x1c1c20f87048983 0x1f9c20f87d88abf))) (q (q (w 0xaf615e88708b13 0x1f922c6c66b0fc5 0x12745dd42ad855a 0x34405f82fe893b) (w 0x16861ec84bc81a3 0x40a2dec4610b79 0xb242f84103818e 0x17c6165870a8bd7)) (q (w 0x16ae24885ab096d 0xc244818bcd03b5 0x141c0be86410c22 0x11a43de4611849e) (w 0x93c1c3461588aa 0x2b6402e8318870f 0x1afc46b462381de 0x28da312c52b0d02)))) (q (q (q (w 0x1f52324c8f70342 0xb742aa464b9032 0x5cc274468585c2 0x11640058011002a) (w 0xf9c11e468f88ba 0x1a861a28bb6847b 0x1b92116c22d1305 0xf1c0f846a390ee)) (q (w 0x295c2b6856b0992 0x1a7c238885b136e 0x153c2a6866d0d02 0x18fc32086450a36) (w 0xa2405283090d8e 0x1c1a0f8c2e1049e 0x56446243c788ce 0x18fe5da8a488993))) (q (q (w 0xf541e788d91421 0x19160058bf28c83 0x1c1a354ca070efd 0x83404046b18596) (w 0xd6a040c09f0136 0x2d4c227809b8022 0x5404d409f88be 0x8360ae85a08137)) (q (w 0x2b0a1adc0110c89 0x2e5446345a18a9a 0x1154234809a8c8b 0x1144231809a88ab) (w 0x1d84244809a8d8f 0x11b2106c20d0972 0xdac25a84bb02b6 0x116c05f446d86e6))))))) (q (q (q (q (q (q (w 0x14bc0c0895e817f 0x6a42ac41818496 0x32e16b80ca8913 0x27aa2acc33912d9) (w 0x60c39c46cf89f2 0x31c46041838642 0x1b764dc804c8da3 0xf541e784371329)) (q (w 0x3040cd43d594fa 0xac29e84570cb2 0x130c1b384d31026 0xf542ca832b119e) (w 0x30627b8a7d0472 0x74a29ec34315a5 0x241c35541d3883e 0x166a37cc2e10d6e))) (q (q (w 0x4ec57c46fd8ca6 0x34e069804c8e03 0x1c0e2d786a9058a 0x13238bcae51329) (w 0x31402642818502 0x1c7624f841a818b 0x26a2134c2690099 0xcc3ed47398af2)) (q (w 0xf643a2473b901a 0x17c1f78ae68e87 0x2f8417d809b00f2 0x122c3a181570226) (w 0x44c0ab8be1020e 0x41e0c5804c80bf 0x1320abc27f0099 0xa1c026418b8506)))) (q (q (q (w 0x336066804c84ff 0x132141c2850099 0x33c026427d84fa 0x35e13980d6819f) (w 0x13205cc0b90099 0x164c02640c98192 0xa1e2cc804c850b 0x13217dc5970099)) (q (w 0x64402642a38546 0xa7614e804c8323 0x13214fc29f0099 0x9e4026426584ca) (w 0x64e0c9804c84f3 0x1320cbc1970099 0x9cc15241998332 0x66e139819a854b))) (q (q (w 0x1322c9c9010099 0x25cc0264597908e 0x1d0e4ba804c8b33 0x1323a2c9910099) (w 0x8cc026474790f6 0x2f605e804c8467 0x1323aaca0d0099 0x2bc402647599172)) (q (w 0x1d76550804c8eb7 0x1323b0c9cd0099 0x5a402647638f6e 0x1da6474804c82d3) (w 0x132220c2730881 0x2c54026476b905e 0xc36186804c8f07 0x1323abc7570099))))) (q (q (q (q (w 0x35402646d78dae 0x1d2e139874a81ab 0x1323c2cb390099 0x1d7c02645c58b8a) (w 0x1e2650a804c8ebf 0x132377c6ef0099 0x183c026478b92d6 0x1e36476804c8c1f)) (q (w 0x13203fc07f0099 0x1584026425584aa 0x1e3e1398a9c8ac3 0x1323c8cb410099) (w 0x9cc1ce40a7814e 0x13d627a804c873b 0x1320c3c1870099 0x1dbc02640138026))) (q (q (w 0xc4e189804c8edf 0x482011c0230099 0x9cc138412184e6 0x9ce1a7804c84e3) (w 0x132198c3310099 0x1034026434f8876 0xc6e18d804c881b 0x13221dc8e70099)) (q (w 0x5d4141404d93ba 0x3d4031840c8f27 0x94407c479781e2 0x19b41bd47998a16) (w 0xdee359869f0d56 0x38c17482ed0c41 0xe00185ef0c02 0x38e22984650135)))) (q (q (q (w 0x2e3415389f3171d 0x1ab435f86730ace 0x297436c86b30d3e 0x166c1c086ab0cda) (w 0x107c39242a78b3e 0x107c39342e98066 0xf3c22342ed8e4a 0xe943188870888f)) (q (w 0x14ac1c38b8b044e 0x21c418f8624844f 0x14ac35f8b690456 0x436216810c8457) (w 0x8a218fc2bb0bd5 0x81a114c349155e 0x81e29585330c12 0xdb21d2c3e513c1))) (q (q (w 0x29e447980bb0012 0x2514008442d844a 0xbfa229c34b105a 0x23cc21683e50556) (w 0xaac01c80148557 0x561f2842d0866 0x112c1f284330135 0x180a00ac01508ae)) (q (w 0x2df2155c44d08ba 0xcec5058a8911ba 0x1aac455866d174a 0x60627c859b0302) (w 0x12dc487846f0fa6 0x1f6c04d844706fa 0x25c40aa8b370f62 0x1a42cd442d89be)))))) (q (q (q (q (q (w 0x12dc43c83c30dca 0x13e426f897102aa 0x1a7c1bf856480d3 0x166c29686b3025a) (w 0x1f6c41587d30302 0x13e426f89710f62 0x10b424580688303 0xb143ef81810ba2)) (q (w 0x145433c86568303 0xce42088391160e 0x1aac31c88ab1072 0x20ac3e9859b0d6e) (w 0x25c403485d1079e 0x60423784f909be 0x1d42ac40698fae 0x1a0c3b888390d9e))) (q (q (w 0x1b0c36283c31156 0x25c445388330d7a 0x14ac2cf84f909be 0x941d3851c86ff) (w 0x1a044558a931072 0x209434d8699070a 0x109c25b83c30aca 0x1f7c295837f0872)) (q (w 0x13e40c0846f00d2 0x1ec43ed87d7097e 0x9626f897102aa 0x22ac14585730c75) (w 0x60651987d680d3 0x105a1bfc5571385 0x57c3ab43858636 0x109e24784ae8723)))) (q (q (q (w 0xa3a216c3cf08d9 0xdb2147c1a701ba 0x1fb21b6c0c3016e 0xf1e16282c3078e) (w 0xb1438385bd0fd9 0x11b629484338586 0x18d434486910115 0x12be17088f70a8e)) (q (w 0x1c9a28ec1a91179 0x524383455985be 0x2b340c780f28b7b 0x17ae066874d14a2) (w 0x1fbc09e824f0dc5 0x31428187470e0e 0x164c14087e7032e 0xbec3a682650026))) (q (q (w 0x18061348280832f 0x3da304c63d0611 0x1c1c0398635818a 0x4ec0a0813d0dce) (w 0x182416f87a08283 0x1fb20a0c141032e 0x10fc12a80c50d62 0x5020cbc75d061a)) (q (w 0x5060cb8773049e 0x1c9c2f58837102d 0x50620680630282 0x9a433f806301e5) (w 0x50413e82810332 0xf4c040414185f6 0x31c566408186d6 0x1cfc22d87f8832f))))) (q (q (q (q (w 0xf1c0198421058a 0xd7c1a383151582 0xf94528818f0656 0x66414142558012) (w 0xd1c18a831704aa 0x63c1af858b0b2a 0x9561958a510012 0x1dca186c4891341)) (q (w 0xc344d1431586a6 0x166c35b8617062a 0x118c1cb84db02ea 0x1d7c3ad843b08ca) (w 0x13dc3ee85870b2a 0xd5c22283e706b6 0xd9c28683e504aa 0x240c7832b06be))) (q (q (w 0x118c39f430d94a2 0x9541ad830d08ca 0x1cfa18aca5107ce 0xc541ce85410a72) (w 0x1f7412a835b061a 0xf9c2c3832b0b2a 0xe34235425594a2 0x2e1d6800a861b)) (q (w 0xaf218ac89d0fd9 0x14cc298854b08e6 0x50c2b585690956 0x1dcc3f3872704a2) (w 0x1ad433d80e50842 0x1afc4f786b30d3e 0x1b9a0a1c59b0d5a 0xd20a1c1430842)))) (q (q (q (w 0x14a42a384db1736 0x1acc34f856b0ad2 0x1fcc37482511636 0x221418a81430eea) (w 0xebc409812109ee 0xe7c1d883d1075a 0xfdc1c6830d06b6 0xcac2ca83f10872)) (q (w 0x63c1f285870b06 0x2412a86410786 0x1c22090ca5107ce 0x10843834143859e) (w 0x50e18a8143059e 0xf9419581210a82 0xf9c00482550c82 0xeb41ad412194a2))) (q (q (w 0x144c4248363071e 0xf9c2c3832b0b2a 0x9545288009031e 0x110432e800a857b) (w 0x4d2005c58706c6 0xf9c2c1835b071e 0xd5e2ca85be862b 0x119c1f280331185)) (q (w 0x1aba1abc58306ae 0x1dcc373859b04a2 0xf441ab85290066 0x48400584f7062a) (w 0xf0c0c783e50656 0x29441f3800904aa 0x151c29d400b857a 0x1fcc3fd824f0b36)))))))) (q (q (q (q (q (q (w 0x4861e184210eea 0xa7c2a381b90f41 0x17ac3b987e70fde 0x6a430941218242) (w 0x1e84127864302ea 0x1dcc373837509b6 0x1f042c685b50f66 0x16542f181870066)) (q (w 0x4842ea85db05aa 0xebc1b184f70a1a 0xd6c1d883d1075a 0xaf4005875b071a) (w 0xf940c782550c82 0x242c1858707ce 0xf1a005ca510656 0xe341ee84e50066))) (q (q (w 0x50e36381428243 0x486090835f068e 0x115c46c89db0135 0x18c0eb832b086e) (w 0x2c0328a5105fe 0xf444ed41878b2a 0x48603181210286 0xc320a1c50d162d)) (q (w 0x106c1af86c70856 0x484031834b0a7a 0x294417f81870b32 0x65c0eb859500ca) (w 0xc5a005c32b0016 0x1961b3835d00c6 0x4861f483e706b5 0x65e0e8862d04ed)))) (q (q (q (w 0x543b980330d51 0x1c6c0a888ca83a3 0x75e2e1859f1272 0x124c0ad8447096d) (w 0x74422d81d70f02 0xcc2cd86ab0cda 0xdcc00a877303a6 0xf5419582cc83a3)) (q (w 0x1dcc01980c114fa 0x3060e884f7002a 0x48420082c5050d 0x3043818333044a) (w 0x30600a877303a6 0x11d417541d186a6 0x2ba411e871683a7 0x7443b983e5019a))) (q (q (w 0x105a0ebc2c5050e 0x16bc0eb8a1d0856 0xb1414380cd0f06 0x7443b983e50182) (w 0x1dfc4158bd483af 0x8f60e8877303ae 0x1ad4371867b0ac5 0x1bf4329831d025a)) (q (w 0x11d459387430ef2 0x1ddc11e871b0586 0xe940a487810016 0x10e42338bd50df6) (w 0x7443b980c10eea 0x1e0a060c1d70efe 0x7443b980c10586 0x30458886fa8183))))) (q (q (q (q (w 0x7443b981d70efe 0x4b60aa84ba8183 0x3c20e8c4470969 0xb0413241d7818a) (w 0xb84022829b0246 0x68410f82d5036e 0x2e9450585cb064a 0x2ab435588ab0cda)) (q (w 0x151c2e1877b09fe 0x1160228122843f 0x48e12582090acd 0x8f606084230ee1) (w 0x21e2128c58f1081 0x10943b34255891e 0x14cc298876d088e 0x2f941e188430ad6))) (q (q (w 0x1aa40ad8255096e 0x8e42cd86b30d3e 0x123c128877f09be 0x8f43ba821f0f02) (w 0x94606087710386 0x1c6a12ac2e50b49 0x30411d42779152 0x235431f8658857b)) (q (w 0x108c3ba84350d96 0xd2428680c10ee2 0x9443bc82bd059b 0x6de1ac81b684a3) (w 0x170c45587c905aa 0x11bc0db42bd8a8e 0xb542cd86ab1156 0x11ec2418368836f)))) (q (q (q (w 0x151c0db8a7e85d7 0x166c355866d0b86 0x6de166877904a2 0x160c20a83390579) (w 0x298c04542bd8b7e 0x18642e387c90c9e 0x91c19e83030746 0xaf429489a70aca)) (q (w 0x1024237877b1706 0x1a7c355866d1156 0x22e2a3859b0d66 0x18642b6864f0239) (w 0x94208eca1b0b8e 0x163c16687790116 0xb3411c81b70efe 0xd9c48f86028117))) (q (q (w 0x15f426c802b06c6 0x6de19783eb0b0e 0x52c42189890611 0x111c36d8be50eea) (w 0x29a0a5c3c30a92 0x1aa2053c539073a 0x2c2405385e304de 0xcbc2c383430c06)) (q (w 0x191c359869f0296 0x6dc27b859b0d6e 0x160c1f5857d0e6e 0xb343bc808b0f02) (w 0x52c557825108de 0x1adc35986470d3e 0xcbc0db84f70b36 0x1e04128846f0e6e)))))) (q (q (q (q (q (w 0x1de404583eb0b06 0x215418c408b859a 0x11bc39b83ed0116 0x944237841704a2) (w 0x18da045c0c10476 0x1dc2021c8e30086 0x2652053c0c1083e 0x1dd4045845f089e)) (q (w 0x20b44ca414b847a 0x22c22e844d036f 0x29c3b9823d0eea 0x20b40a5408b8d52) (w 0x1dd405387730116 0x113c0db408b847a 0x194c55c414b88be 0x1de404587770672))) (q (q (w 0x1b2c33887810832 0x56c56e865907da 0x1dfc2be85be836f 0xe4c28a82c5109a) (w 0x114c06288d906be 0x2c644a28a45138a 0x6dc002834b00c6 0x22c060815b0296)) (q (w 0x52c11e87748297 0x28fc28a8a4a8297 0xd0c1b5808b0182 0x8e60458a7c836f) (w 0x16742b68a7b0b7d 0x82610488228477 0x3043b8814b0385 0x4120e1c6a90297)))) (q (q (q (w 0x9142588547074e 0x1dec25f821f03fe 0x8e4053808b0eee 0x1ab434086b70c8e) (w 0x1a7c355866d1156 0x255c3b941058d66 0xec40db421f814e 0x7420dbc0a70ee6)) (q (w 0x74624785dd0562 0x2f940af80730729 0x8a438d8b13047e 0x23541a484471152) (w 0x8e40a586fb0116 0x29c3b9823d0eea 0x4f413b40c18182 0x1de425881050672))) (q (q (w 0x166c35588ab0182 0x52c37d808b0eee 0x1dd411c80a70ee6 0x6dc1f1408b847a) (w 0x123c10f81c30bf2 0x29c3b9808b0f02 0x1a3a045c23d0eea 0xec445240a7889a)) (q (w 0x5542ac83088183 0x27542dd41058276 0xb94472414b8b72 0x29fc5c883811706) (w 0xb24355866d0a8e 0x7045b341b78b3e 0x22ac3368bbe8387 0x1e24045421f8a8e))))) (q (q (q (q (w 0x1b9420f86e68473 0x169c2ee85b6847b 0x176c2528a24848f 0x2a43e04251921a) (w 0x14ac5998b1a8153 0x7a60f4808a84df 0x10bc13bc3370a79 0x172c3f985451386)) (q (w 0x46c23780051512 0xaf62e1834b0836 0xb361c9838f06bd 0x22a186c58716ad) (w 0x162c14041938326 0x9a40c543158afa 0x2e4300418b8172 0xcae33e8418862f))) (q (q (w 0x46e217811b04ed 0x106213bc0c915d9 0x12e079804b062a 0x25ea030c0610115) (w 0x794045431584ca 0xcce2fb886683cb 0x1fca19bc6cb05fd 0xcf627f8b991096)) (q (w 0x1d1a1a1c88b138d 0x126c4e34347853e 0x6cc07c43538942 0x10ac1cb8a248367) (w 0x26fc5cb85b90b76 0x1ac43f685a7050a 0x1a9c0a4801686af 0x5240a286f486b3)))) (q (q (w 0x5c09e868a86b7 0xa5a00bc0c90172 0x994492801712b2 0x1c0200bc29f0276) (w 0x2e417f435d853e 0x5c1ae8b4b0192 0x12414b4017853e 0xa7c492435d84ca)) (q (w 0x5e00b80c506d3 0x1c22157ca59055d 0x1e2c0d586e9028e 0x32407680670056) (w 0xae00b829f0276 0xc6c1ae81fb0d4d 0x19e14f80c501da 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17614015394803177156301048845757890564),(3,66498963696980992978034821),(4,163),(5,1876181),(7,67103315809226976193020038),(8,119860593524871),(9,127008962437172),(10,15101255893),(11,123707339472929),(13,10920940888539839766533),(15,1459212463857246217),(17,16912449588),(18,564568667813622357664580927541),(19,120957017759877),(21,100614239846433),(22,7674732831760427630725),(25,16980287575),(26,139649050722388),(27,13221757061),(28,15101288663),(33,1396149973036736519),(34,262464748901864310168371920935),(37,968375084887629876),(38,9003002017000365203508),(39,1062975419496824969),(45,9740317738225044078596),(47,76472860080309007312625748),(48,9195020328),(50,8560226106686737367172),(51,554652451859771994687880822836),(52,8377402720568368475406257415856166),(55,108202919607636519910367311),(59,120956816334981),(63,626465669482802030621150445620),(64,557135585493246925617446846596),(65,370272078236985594391291418254612587675654),(66,11437445226701668032534),(68,4683329372747963837720755194552199719877443610),(69,1376296),(70,1004398385019617423),(71,515045321926098099812703469702),(74,175925014814737),(77,14631420108),(79,123709890871453),(82,1491011),(83,139103322218702),(84,1693492563549012069),(85,117661972979867),(86,968374535534575763),(88,14647097636781151133702),(92,10000425012),(94,968361341596360756),(95,1099002018432000147),(96,1044962122311278799),(98,10537312308),(100,10000310324),(101,1751958533391704108),(102,14295408692),(103,86321663090740),(104,1098999269652930694),(105,117108525670452),(106,7859209280796557885492),(107,7822122130718134927413),(109,1396163717401862163),(112,8782545832500320207082724862050344),(113,121510330744989),(114,67),(115,1153045213960839328),(124,468400752277356552),(126,5132068668962635871980456785469597),(127,9224385467181551575197),(128,1139537164662710374),(129,123709353820317),(130,96722367567862339989856304),(131,95119098552372),(132,1013431976714281105),(133,1013431975707672733),(134,995397782834741403),(135,63476924660175675225222222718249041960),(136,9372085537605506826460),(139,1441185968840482837),(141,42207613810225254692901236546856870020),(142,4259929638372505564529667108835480893705797676),(144,117112150016204),(145,202317522337837),(149,9335065932723589333078),(150,1153045214564843679),(151,37480611379034499618013212),(152,122608365469839),(153,123709353918621),(154,1139548160517644493),(156,9445746396066267529375),(159,572014330502176785),(160,1031441974760751156),(161,1040457421158416519),(165,9445872513900345065644),(171,1098979476094877748),(177,224307217989731),(178,16913375373),(179,125359158239381),(180,81922609545268),(181,1612345298226036774),(182,1013430876867125393),(183,138553565913141),(184,1711436586065436741),(185,118207298977924),(187,421971238626495623837783361260723659489286),(188,13909308957866978517030),(191,1044962121102794887),(192,881482224564796707835717648420),(193,257522057164249040121491521541),(194,10773132750418941878276),(195,15369773269),(196,10773348927599370608644),(197,1098979475155214388),(198,314473948543080836582510903340),(199,116009349562505),(200,92919806599220),(201,125905154768936),(202,9408852910117939150934),(203,419245490406791950403391823703690264518660),(204,125905155432500),(205,774711505958502453),(206,1026915284316102788),(207,139654017433743),(213,85771571437601),(215,14093884489945752133694),(216,262474117892462852910581342214),(217,6004321182859828938082193601011748),(218,63477857651016838702289960075111202847),(219,933445177628112948919643332674),(220,4685968447862754172969),(225,824256600089026695),(227,1441221706256818207),(228,1035923583082487942),(229,1035927981732978822),(231,1139527814586032285),(232,1148557008301686999),(233,1720444883153936415),(235,101165808459828),(242,8560118003803140194344),(244,8560118009300698333224),(245,9335088447423123341340),(248,314468205776475773916842106912),(249,69827377815614),(251,945894395664112087016959434846),(252,77076953830054865602134148),(253,7748456757111532191891),(254,102266259734690),(255,13578406989543475290157),(257,572014334193680446),(259,309517956960900548364993863684),(260,1603338648727093293),(261,15302320233),(262,77380661308244732228640913),(263,9335151502766179459245),(266,7181353014),(269,8620910540316525224013882622099503),(270,1148538315798208669),(271,15237582619218283053094),(272,1052364497245899770231578312751),(274,123709353992340),(275,34714767708308335775039008675479532493956261969961),(276,127008023118020),(277,567611759361752436411184634296069907660844),(278,1044962122311270535),(279,1044961021591658632),(280,139654017433777),(281,101167352111156),(282,113260906135695),(284,125906362728488),(285,881489781532283348538704568388),(286,117661972430864),(288,1441221702901375008),(290,108210667240147478122979360),(291,9408979022453854183644),(296,631424986680883916090914365526),(298,210015244501039),(299,631419243840559417930947117222),(302,14295695493),(306,12282388532),(307,886458763938104537795170590758),(308,12013690932),(311,4612154448320145989668),(312,619043772456578838026641432629),(313,7342632904284024512564),(314,9371990951566763475142),(315,12349120564),(316,101716839407668),(317,116558702551124),(318,101166076821556),(319,104465954168884),(320,1098979476094746676),(321,1098976176620339252),(322,16980549684),(323,16443416628),(327,11437229051169969790983),(332,1139548160517701811),(334,101717107875892),(335,12416639028),(337,12416524340),(338,101717040758837),(339,38388006954238243437871170),(340,170428262178838),(341,9335065932723656384674),(342,139103523487844),(343,123155906691105),(344,140204712927451),(345,1031438677636071560),(346,9408879933364500881543),(350,7748435130720122887727542472278078),(351,1783634368037355566),(358,130305886830728),(361,1720513060794261566),(364,2150098843603716459575852614696964),(365,15237978948629942820926),(369,968383332164542609),(372,139098824826910),(373,123315119551120690450546719),(374,117661972545566),(375,87971467526290),(377,1153045214430625949),(378,1148522920622260386),(381,16443547700),(382,113949449821391272542658601),(383,9798992004),(384,13577290084191100542993),(386,572025879401398364),(387,911200342696601543738168836129),(389,1013430876397371487),(390,8523346135385782681735),(391,115460348701911729182859374),(392,118209849516192),(393,101167352037428),(394,1040432681274368052),(395,134152767823924),(396,950348591616016516),(399,224858517356590),(401,1459212463857246212),(402,115465624213968196417077318),(405,968389379478405252),(406,1144031417434357813),(408,117110270623796),(409,1950088878778253332),(410,8781690632659352674449),(411,127008022511748),(413,13208337187768913027151),(414,1008924525171908704),(415,1468220762757849094),(416,1468229558850871302),(417,70125962660891495765180512),(419,1148518521837469748),(423,12349341748),(424,122060220784775),(425,8265145765949974241376),(427,77380661258688643384131636),(428,8264843986837091418145),(429,86871888371745),(432,9408852904619977990301),(436,100615246479393),(438,923326994590113926),(439,57178295885841),(440,932334193106534532),(443,138548935098421),(444,572014329428434961),(445,13909417057456134676528),(447,1144041314314805454),(448,13909408048608015351885),(449,116558702215221),(450,999917327058370612),(451,1657393389731881001),(452,13134550210374026240036),(453,138552828133500),(456,1013411080959991860),(460,66800826099900788803485832),(464,1468229559052197894),(466,140202162692303),(469,122113314174696521050980384),(473,4685941425714160394293),(474,76775054691298201841582238),(477,16040779983),(478,1148557008301646014),(479,8818476021218823700615),(480,17114554583),(483,995413179687944245),(485,999917325649158289),(497,9408979014756534509774),(503,86321663098964),(508,3837377660034230853640),(509,532352604124872954864678019110),(511,120960574849172),(513,8302034749398522790045),(514,896320791733747847),(515,1130537661654278292),(517,64987622063105061868945542),(518,963852242866847796),(526,1441185968370737169),(531,9445881507353758130336),(532,86321663099012),(534,9445867996555345821903),(535,9371954913972309246110),(537,9445795938960769990709),(538,125909182636167),(541,123709353992244),(542,12349341705),(545,1301598570319036460),(547,15101280465),(548,139652204838999),(553,123709488201863),(554,139103053660317),(566,9445746393310508531765),(568,1720444883154198590),(572,122407650373614628820762655),(574,138552760508469),(580,1333122118241820708),(582,57178765729824),(590,9408825870374608822429),(598,9335178535359395651745),(599,4685941425712012894246),(600,1612358492500041798),(601,1153045214095073440),(608,139652339761278),(612,10537304209),(619,57178765631505),(622,1071984270166614182),(627,108202919607636518030991401),(628,981902380739707084),(630,14295408774),(634,1031425479670808628),(638,1135033565236396137),(651,117108727062673),(654,38387896273771601955577897),(656,1139544861982851292),(657,945862663575195233755354480734),(658,122115601665574090742415404),(659,9335115478367811158180),(667,307042076661112988414421516332),(672,120960574849181),(673,115461677083684206663426110),(680,314470321470415540720478142508),(682,311994441502579288907440308268),(683,1144045712361316558),(685,139654017630414),(686,131407076245678),(687,117661972529180),(688,12752183348),(695,1720444882952806462),(699,9445746393866841620625),(701,115465993148859566548385839),(704,127008023134343),(708,126458200227942),(710,139103255052384),(713,1098979476430422068),(715,140200014766132),(716,117112082825268),(720,314474553006017673191443873838),(725,68010194889077214766309509),(726,76775091305510938111098912),(728,1008928926104912016),(734,963856088674517025),(736,990879889489084563),(738,9003020014898952011828),(742,7748766872050519959116362566647870),(744,1139534415615606868),(745,1139532216055480416),(748,9445872506202152952006),(754,14698602655),(755,1720444884832075831),(756,1860056470931300383),(758,1751958533056086060),(759,1823994134176776196),(760,125354795573348),(761,10738630665),(762,8301953676907440758941),(763,3547445),(764,1148557009174143191),(765,3350793),(766,3318031),(767,3547409),(769,981902929958592674),(770,3318049),(773,314474552821487180410968883246),(774,3252519),(775,9335097462319832473652),(776,1029998152983246860678685073440),(778,9335047913376740253780),(779,3547433),(781,14352044320389790793794),(782,1783483730447679532),(783,13577375654783446548521),(784,1819512527466643500),(785,63776814450413832835842193),(786,15385147564608570753092),(788,3416373),(789,10920940892388600389670),(791,21104030009140724628202379155176013868),(792,114861087508177387602452557),(793,115463853326531619520241686),(794,828750302903599156),(795,1396149973036736534),(796,3547447),(797,108202698242201285109932073),(798,2629673),(802,421971238626584755520611895132466763333638),(803,3547457),(804,6288121451133903653367543031586869),(805,123159665344608),(808,3318087),(811,117661972742198),(813,1139528917520236703),(814,1139538264443338957),(816,8302025743298712567953),(818,3416405),(819,968375087236456583),(820,3383639),(821,139103254085719),(822,3383679),(823,140202162692255),(824,140202833797267),(825,13909417055807135875151),(826,1143994578694602878),(830,968383332164452484),(832,3416421),(834,274854729019061315146927759404),(835,77078245408419437031456927),(838,13134545706772720951337),(841,1720444883556851799),(842,101167352037523),(843,1067480668995952776),(846,117110337675400),(847,3481969),(848,1148544912465322129),(849,792345703524317254994677391401),(850,1860053722890649650),(851,1008886589873487968),(856,117658214178902),(860,15975623518948814037030),(861,1387163114612752404),(863,3416445),(864,8458398706495535807934369781587988),(867,139103053717710),(868,981897982156251301),(869,15503909011),(871,1603350193733673028),(872,14295867549),(874,123705862897680),(875,1153060607123234868),(876,572025879535616062),(878,1098979476094623796),(880,13221953669),(881,572014330502184991),(887,9334777667152326852638),(891,8744783632610385698964),(892,1697926885889466390),(904,945856316234855744563084771390),(908,123709353599112),(910,140202162643142),(912,557140121105158535093331165341),(913,11363649242107861958661),(919,990879889623326867),(922,1148557009174143198),(924,1130533264211607716),(925,68176902283348),(926,468404600568012817),(927,16912711733),(928,1396163716932059167),(930,1098979476430290996),(933,954848892909838389),(935,1396163716931960851),(937,14315123789751604518916),(938,134698496589876),(940,9445872513899069415476),(943,12282282036),(944,118207835955252),(945,1139534415213010996),(946,9335178535360133865629),(948,945840594076459060),(949,118211795263540),(951,123709756710964),(958,24696938537),(961,120960709206068),(962,12282355764),(963,69825967939601),(965,101166076895284),(966,1044961022799028276),(967,100066296758325),(968,14295687220),(969,1098976175545810981),(970,8302034753246812422172),(971,963871486065164340),(972,22542404427784),(974,11437553330685045284895),(981,262474118076966323544475885574),(990,981901280825409620),(991,1396163716932083743),(992,139103657705574),(993,57178765656081),(994,9335065899184659005580),(996,15237582619218283118654),(998,125356540239926),(999,1657381842846081063),(1000,138553766936681),(1013,7305658338148032249991),(1019,8302030215556687446044),(1023,1711436585126035507),(1026,138552693194849),(1027,88517128732700),(1031,9445872504003733717197),(1035,15034138836),(1037,15034138709),(1038,116011228913830),(1039,797206960012517405),(1040,1720444885033271358),(1043,3383607),(1045,14430101663),(1046,15101255887),(1048,37783433354957087375491120),(1050,1035932930072174726),(1051,123707407458440),(1054,122060220457095),(1055,1153061709319930076),(1058,968365188880334983),(1061,127008962699430),(1062,15503909074),(1065,1153061709319930092),(1066,14899929223),(1067,140202162249863),(1069,1720444884831944759),(1072,1035953273654026336),(1073,2287643989510319243286),(1074,81919253839900),(1075,1387138925356941332),(1076,13208765033582005379170),(1077,140202162569375),(1078,1143996227424780340),(1079,1657394488773574704),(1080,262470492037476332793191841836),(1084,123709958094993),(1086,122060220252295),(1087,175934678630432),(1088,140202162667679),(1089,963872030854643752),(1091,139102516387987),(1093,127557107761288),(1094,7563885733583007129735),(1096,14430126215),(1098,88521222914078),(1099,68175560081475),(1100,1044962122311065735),(1101,3449209),(1103,2629736),(1104,57178765787168),(1107,1711437685778587740),(1108,123709488152735),(1109,3383655),(1110,1153045214564933789),(1111,116010826260646),(1112,507587455961990950708201242668),(1114,140204712927445),(1115,1153061707440586911),(1117,1153060608667254963),(1120,117111746961556),(1121,117658213859381),(1122,10738630801),(1123,1396185707164614694),(1124,138552692867125),(1129,1441221706256875551),(1130,127008694296791),(1133,1139531116677685405),(1135,1441185968370720785),(1138,2576128491667288936085707345477676),(1141,9408938480160462225586),(1143,89464348029142593159110694),(1145,14765695109),(1147,1396185707164639270),(1149,1026920778988101686),(1150,175926021529632),(1153,1333121018595975206),(1156,1720444882952634419),(1157,13909417040410885677094),(1159,8302025743298779676831),(1160,1396163716931960863),(1161,1153061709319880894),(1164,1139536613564719249),(1165,14430126175),(1166,1819512527802261548),(1168,959367336615452819),(1169,101165741351060),(1170,12349243425),(1171,1396146124611698719),(1172,1720444884831944735),(1174,14899929301),(1176,113260906021007),(1178,1720444885033271351),(1181,125358553505876),(1183,1040453574143000708),(1184,1044962122512515238),(1187,14430027923),(1188,896317493198864519),(1195,140203236532439),(1196,101166278246535),(1202,1153060607928934560),(1203,9445746393866908729503),(1208,1035944471051493460),(1212,140202833797318),(1214,1143993478645424169),(1215,1153045214563803169),(1222,8117310574342186369157),(1223,1819512527466668073),(1228,1153045214430208095),(1229,1720444885033402430),(1230,138549069578270),(1231,1720444885033213983),(1232,138550680191030),(1233,138553901416550),(1241,1035953270835454006),(1245,126035128867289459990429732),(1248,9371954918371362455710),(1249,130857387729111),(1250,16846086342),(1251,1008926177124515936),(1253,14899929235),(1257,11363649242107862130708),(1260,108202698242202934377373737),(1263,9445881522749270032589),(1264,140202162667727),(1266,14094708658021262041135),(1267,222108462784558),(1268,968383331761438748),(1270,1603420021110669379),(1272,118211393142943),(1274,1148545463832297679),(1275,1603340298196131876),(1278,999917325514866823),(1279,14646949005897947717636),(1281,1396220891536703526),(1285,210015244501051),(1287,1071984270166999255),(1294,623995532539951397781544075412),(1299,13208332683068297371689),(1302,1044962121573073032),(1304,8228216247351033626654),(1308,11437445230550093045801),(1311,15503966423),(1314,8560316187477793636484),(1315,8560298169780749336712),(1316,127557309087877),(1318,89464348038150891925479460),(1319,9335178535360133734605),(1323,32946955232168386186657838),(1327,8117490718327281189009),(1330,1396172513025081391),(1332,140202431144134),(1333,10920936392637465042952),(1334,11437553313092724973609),(1336,1153045213557817503),(1338,8302021209459294101648),(1344,968382783885336742),(1345,1657384043480358929),(1347,101165741252743),(1349,1720444883556900895),(1350,14430150854),(1353,1603340847884836900),(1357,1657385142991847465),(1361,981889732597473426),(1364,139102516387973),(1365,13134644787616005259300),(1369,7248584771),(1375,108207052178212438181470246),(1377,37782953658532082238308398),(1379,123709487833223),(1381,8523409190179820552351),(1388,87971467501701),(1389,1008892638194090080),(1390,10738704517),(1391,140752589545631),(1393,981897982155915292),(1394,14430126287),(1395,10671521937),(1396,1098995421161300116),(1402,123705862881296),(1403,100066027552821),(1404,12349341831),(1405,1441205210763886623),(1407,1139531666433941652),(1408,1013422629388877957),(1410,1396185707164614678),(1411,1396185707164639254),(1413,123709488275615),(1414,139102651064525),(1415,139102516822173),(1416,139102651064477),(1417,572014330502176797),(1420,10738630791),(1421,3080233),(1422,3375208),(1424,2433128),(1427,15503909077),(1429,123709488226439),(1431,1720444884831682607),(1432,117110337593480),(1435,1013430876330262687),(1442,175928370511889),(1443,13577375654783513657391),(1445,123707407458452),(1452,224857241853998),(1453,990879889489084549),(1454,127557309087889),(1455,1657384043480211504),(1456,1148557008704381135),(1460,1711436585126027349),(1463,4685941420764680347686),(1464,13577299091390355341329),(1465,118211594215559),(1466,468430992873930790),(1468,1148557009576796317),(1469,1720444883556876319),(1471,86871888011294),(1472,1396149973305188390),(1473,210015244632123),(1475,11437553339481138307113),(1477,1657384043480219689),(1480,1720444885033345118),(1481,572025879132880958),(1482,262474118076930293647676858374),(1484,125359358812256),(1491,15436906601),(1492,9445881522747927412910),(1493,32038969428721473016610820),(1496,123155772080181),(1503,945894393560854487196821340198),(1511,105015575683230),(1517,210015244730415),(1520,1139534415614607388),(1523,8264789920549268078624),(1524,88517128921118),(1531,9003002016997144002708),(1532,8264943077023539789887),(1533,13909417048110218911785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2745702 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e4076ca8706b1 0x1c240a386e906d2 0xa7c09d872900ce 0x6aa033c02b002e) (w 0x31405c835b01da 0x24940158017053e 0x1c22015c29f00ce 0xac09e814503ae)) (q (w 0x5e09d829f002e 0xae38380330abd 0x277a033c2130b25 0xcc32b40ed8b4e) (w 0x127c04d41478f42 0x1ce42df41ab8932 0xc6e0ac888c83af 0x18521acc15915b1))) (q (q (w 0x107c44b435b88ce 0xda620f873a86bb 0xd420cac48f0329 0xa7c18a43518942) (w 0xd4e2488352862b 0x13219dc4f90675 0x127c51f404d850e 0x9ce14f827286e7)) (q (w 0x15521bac009127d 0x146c342438f8a36 0x5760ae820c872b 0x16820c1c0b50305) (w 0x1464103420d8a9e 0xe5e28181b8840f 0x9ba1cec1590c45 0x394001426f8a0a)))) (q (q (q (w 0x41e083808a8007 0x22a1d1c50f0115 0x144404543a78a26 0x7860f0808a875b) (w 0x22a038c0710115 0x1ac045407580ea 0x6460c8808a80d7 0x22a150c2a10115)) (q (w 0x77c045429d853a 0x6fe0df808a83bf 0x22a0dec1bd0115 0x6ec04541dd83ba) (w 0xa8e151808a8377 0x22a0f3c1e70115 0x7340e4408b83c6 0x6760e6819c8393))) (q (q (w 0x14520cdc1cd0335 0x73415241e3839a 0xa9603a8362839b 0xa5a1b1c07503cd) (w 0x6ec54043d58542 0x284023809c87bb 0xe6c01884da808f 0x27602a87188063)) (q (w 0x1eb2030c06105fd 0x106a050c147133e 0x171c237856d10d2 0x19b445582f10406) (w 0xf9e2a3859b0d56 0x10a21f4c07101e9 0xfde07a80f10cce 0x292220ac46f1251))))) (q (q (q (q (w 0xcdc1a485570762 0xcf43f989c3037e 0x13dc28584ff1732 0x8b452482fe867b) (w 0x143426185570762 0x1a9a1d8c3491386 0xec41a483750236 0x105420d411b8d96)) (q (w 0x19b4265856d0692 0x166c35686ab0d02 0x8a41d6831d02fa 0xeec2c383af141e) (w 0x1fc4426841b085e 0x49c2e183b1067a 0x271a20ac6cb0692 0x1fe21d2c3c1074a))) (q (q (w 0xe942c6842b858a 0x166221bc0c71182 0x5d418e82830b16 0x14ac14389bb0c4a) (w 0x162c3c984cc887f 0x10e42a0804d063a 0x166c3568681087e 0x10dc1438b990a56)) (q (w 0x23041d2858d0ff2 0xe9600580c70fe2 0xc24374813b14bd 0x1ca44e382df06de) (w 0xd241b9886b14d2 0x191c30b84890fe6 0x142c127859b0d6e 0xa7c15181750f46)))) (q (q (q (w 0x2f9a21bc2810506 0x13d409d81591732 0x10fe13c804b01e2 0x1cf4220c4c90dd1) (w 0x10fc13e82a30a16 0x22043d1872905be 0x10dc21fc58b04ca 0x115413787f8886f)) (q (w 0x68442583730fe2 0x185c24481d50fe6 0x142c127859b0d6e 0xa7c15181750f46) (w 0x10e421f82810506 0xdbc220426f886e 0x9f40e481068503 0xa7c1a382330626))) (q (q (w 0xa043d18891109a 0xbec4408b990e52 0x8ce3a8826f0afa 0x1a5414a82f90391) (w 0x18c17f86cb04da 0x9be079806d00ea 0x11544e3853903ad 0x176c353849f065e)) (q (w 0x17bc2c785a70146 0xb144f380570ff2 0x15407781590dd2 0x8dc3f8817502f6) (w 0x240c0ea81d9042e 0x1ee40d088350392 0x185c12783c10fea 0xa84285859b0d6e)))))) (q (q (q (q (q (w 0x11543fc40a384de 0x1ec01d82c5000e 0x1a9c4e380eb0652 0x9b44f0888105de) (w 0x7d417c829b0b16 0x1e051826f0782 0x7f44e38455041d 0x15fc2c5826b13c2)) (q (w 0xb1416a87f90536 0x191c1e087510612 0xaba03dc59b0d6e 0xbbc46283ed03f6) (w 0x95c20d40eb8276 0x21341a4858b0b0e 0x75c003807a83af 0x9bc150824f0a16))) (q (q (w 0xe34290400781d6 0xb342eb82290bc6 0x291c4e384eb0652 0x160c2be818f073a) (w 0x21341a483730d4e 0x1c14980a30d96 0x1e13783c10ea2 0x175c2f184550a41)) (q (w 0x7040e282930aba 0xa6c098884480f7 0x127c4e382cd00f6 0x160c2be858b073a) (w 0x22441a5806310aa 0xf041378007001a 0xdbc37440078ea2 0x1e3c03dc89502b2)))) (q (q (q (w 0xd0a003c0070f46 0x1fcc1a4837314d2 0x13dc28584ff00ea 0x28c00382328147) (w 0x1e8a003c3a5102e 0x77c0dd895900f6 0x1ec0e68af881d7 0x1ae435b41c18512)) (q (w 0x93c193859b09b6 0x7043d181c503c6 0x15f405181a101d6 0x222c16684190b0e) (w 0xf0420d849f0022 0xaca075c34b00c6 0x75c09881e307ae 0x232098c88b103a))) (q (q (w 0x136c1eb819b03da 0x236166832706be 0x274c31486ad1635 0x1e8c12d808d0fe2) (w 0x161c2be88570262 0x106c24f80110832 0x18c422834b0782 0xf5c03c8046811b)) (q (w 0x2be40f0836f0dd2 0x2341ea87a300f6 0x127c008888b01d6 0x106420d87290b16) (w 0xd2c03188570782 0x2bc56d80c3018a 0xe9440b80a3000e 0x20ac1f589c6800f))))) (q (q (q (q (w 0x4ec47e40479102 0x180c38e89c680f3 0x18203dc3c10ea2 0x1c5d8406180d6) (w 0xf941e08a1c811b 0x28c57285d28147 0xa1c06683e50f06 0x163416587f88147)) (q (w 0x1c2404680a301d7 0x15f42e2408d800e 0x28e16184df109a 0x4c616f813d0919) (w 0x1ca428580a30f46 0x1c2440b834910d6 0xea051c08d000e 0x1fc2018c0310332))) (q (q (w 0xb0c064803116ea 0x63c0fc83390652 0x11c2be858707da 0x1d44440885710d6) (w 0x1ca2018c1a90a06 0x1fcc28180310262 0x15f407687f88063 0x21f45b982cb0b9e)) (q (w 0x1e1413f82350392 0xdac14f875f0b2e 0x1a1a01dc7a300f6 0x2ec401d40478946) (w 0x1c2440b80310e12 0xc6051808d000e 0x15142b98a030bb5 0x209c45584e70c76)))) (q (q (q (w 0xb0c13b403b8352 0x28c16182a28147 0x220443583ed0cfa 0x1c243a883f10c96) (w 0x1c22051c031000e 0x1f54337800701d6 0x13ca051c7290146 0x582075c34d037e)) (q (w 0x1c607980f100e2 0x55c064858b0655 0x59a078c31704fa 0xf5c2df835f0326) (w 0x19f4038807b059a 0xd3c0b080f10322 0x169c142831700ea 0xb2c16187f90546))) (q (q (w 0xc400387090ea2 0x23440b80a3024e 0x11bc0d08abe800f 0x22ac33681f7061e) (w 0x19ac21540318a8e 0x21340de88ae80e3 0x1424430807b8542 0xc43f9408d8fe2)) (q (w 0x166c35582a100f6 0x1fec03887e3011a 0x107437440a3800e 0x1c24403815905ce) (w 0x1fec07a82c30263 0x17bc2924167800e 0xf442a832108de 0x132c0638adb0faa))))))) (q (q (q (q (q (q (w 0x1aec2b8825f0e12 0x2bc16089d30586 0x1adc2fb87f50f72 0x1aac33686ad0d02) (w 0x5f400387fb0b36 0x1c09887fa807b 0xf407782c30263 0x166c35b86470146)) (q (w 0x1fc403887e3011a 0x1a9c0dd83d4807b 0x3cc13280c90172 0x78c5224071853e) (w 0x2e435383151292 0x1c407980cd0192 0xf601e829f04ca 0x4c3f985030061))) (q (q (w 0xf400387fb053e 0x3bc15e8ada811b 0x1c2435b86470262 0x1fcc28182c30b36) (w 0x1fec39482e7082a 0xf4046800b000e 0x28e33e83dc811b 0x1c2405b8adb0186)) (q (w 0xa8403880f30586 0x3d2046c751011a 0x49c150807117d2 0x3f45c887f88333) (w 0x11bc3f981c3071a 0x50c2c1858b06be 0xc9c448834b10aa 0x1c2456d8351138e)))) (q (q (q (w 0x1c3fd87510586 0x70604685e5007a 0xa7c0e08be901dd 0x155c4e187f30062) (w 0x49c00387fb1056 0xf404681990a16 0x166c27f87f2811b 0x1ca404686ab082a)) (q (w 0x166a093c0070ff6 0x1c400987f30a06 0x142c0cc4013807a 0x1aac009859b024e) (w 0xcf42cd4013811a 0x1c00986cd1136 0x1c600588168027 0xcf2009c03d0026))) (q (q (w 0xec201ec071000e 0xb6c3f9808d8d96 0xb8401e859b0d56 0x1c3fd80130f46) (w 0x49e5cc803d80e2 0x106c1f583af138d 0xd244458365109a 0x3d40e680c88333)) (q (w 0xc2409d81c181de 0xb840cc83ad049e 0x49c2cd86b70c8e 0x1c3fd80130f46) (w 0x644151827c8333 0x2b6c5d841c38192 0x78606c8baa83bf 0x86c0ef80ef17d2))))) (q (q (q (q (w 0x1ee412d8b070086 0x18e435982e10fea 0x166c35588ab0d6e 0x1c3fd80130f46) (w 0xbf4237890a83db 0x1fcc0f681c30352 0xb8400280190332 0x4c3d181270b36)) (q (w 0x16fa002c0070ff6 0x6740f78213021a 0x1fe40a982850506 0x44c46f82cb0dd2) (w 0x2e413480ef0262 0xb4c35b86470ec2 0x1aac33682e1000a 0x4c3d181270b36))) (q (q (w 0x43600387fb007a 0x1adc32382e100f1 0x4c3d181270b36 0x1fca03cc0070ff6) (w 0x6840d487eb0236 0x19f420d846f1216 0x33438488df0dd2 0x1a9c03c80ef018a)) (q (w 0x191c1708751021a 0x1e8c093859b0d6e 0x1400387fb0026 0x1e40e6816680f3) (w 0x49c2cd86b70c8e 0xc3421740798026 0x1fca086c58106aa 0x684086811b85b6)))) (q (q (q (w 0x1aac35b863911ee 0x1e8c17081270b36 0x43600387fb0026 0x19f416685e10bb1) (w 0x1c2446d89c708d2 0xd4416282c30ff2 0x1c3a8800d021a 0x2d4391400d800a)) (q (w 0x2c440f687d5016b 0x27943fc8709172a 0xc2416282c3056e 0x340ef80ef0276) (w 0x96c47b80430582 0x18e432382e10fea 0x1aac33686b70bee 0x4c3d181270b36))) (q (q (w 0x1c3fd803d0fe2 0xeb408d400d80f2 0x33405c867d148a 0x1e400682a301e6) (w 0x49c2cd86ab000a 0x4c3d182e10ea2 0x1601e80070ff6 0x239429a8171098d)) (q (w 0xb242b982610446 0x1a0435f8b050522 0x1adc356840f0c72 0xb842cd8b930db2) (w 0x1fe45cc800d8b3e 0x1fc400287e30b1a 0x1ee400987a3007a 0x1600387fb0fea)))))) (q (q (q (q (q (w 0x9f2009c5470a39 0x19f201ec0c90322 0x18c002407987da 0x140c5908a6a821b) (w 0x1cc374824d00aa 0x1a9c36587f300ea 0x46e086800500da 0x172414f82c10319)) (q (w 0x6845fc86950b9a 0xd4c0ec8a0b06fa 0x1ca430b88ab0cda 0x166c09f86b70d56) (w 0x93402a87b90a06 0x1fcc03a80730dd2 0x9b400387fb0d96 0xce41f6841708de))) (q (q (w 0x1a9c08d87a3128e 0x436086800500da 0x1632038c7f100e2 0xb143c8411b821a) (w 0x46c3fc810d102e 0x1e8c284800c824f 0x1c408d87f9024e 0x1c3fd87f50f72)) (q (w 0x1403a810d0fc6 0x7a40e581e4800b 0x1c61c78380801b 0x9244c7891d1701) (w 0x6f41d18940821b 0xaec221814c8237 0x2c27e41278596 0x18e40d482668263)))) (q (q (q (w 0x59e35588ab0d6e 0xe120c6c24d14d5 0xaac4bc419184e6 0x28e20ccc00903a2) (w 0x20243d6873105e2 0x125404d41cb902a 0x112c22341398272 0x124c04d41d18972)) (q (w 0x7460e884ba83bf 0x164a0f6c06b05fd 0x2e43a241ef820e 0xa740dd831283eb) (w 0xa1414e81ee83ef 0x7bc11c814a83df 0x7ea0f7c5a7050a 0xa8407a41f987da))) (q (q (w 0x7f6080870c83f7 0x5762ee846102b9 0x3da107c2a30281 0x3140ad89fd03da) (w 0xf4c04d40f78546 0x29c41f41ed87b2 0x30c05182fe8427 0x28e150826f016e)) (q (w 0x26c22a82cd0a41 0x106c20c849f0afa 0x2dc06183c10cfa 0xdb404d42178012) (w 0x20ac42b878f0782 0x94c5b8421b8012 0x1e21180068447 0x1cc41b783cb0de1))))) (q (q (q (q (w 0xb1439f815b0436 0x664144848f0012 0x5be0b781fa8437 0x1d40b7821b0f59) (w 0x111a0b7c2c50332 0xcbc1b3821b8072 0x13dc5d3843505fe 0x1c03a867102de)) (q (w 0x24051838282df 0x85e10b878e8147 0x53c372836f0e49 0x23243cf821702b2) (w 0x1d405182c30e0a 0x28e0b787d909fe 0x5bc05181991191 0x7ea0b7c8170147))) (q (q (w 0x157a10bc15b00ea 0x8d610b82338586 0xdbc2af815d0479 0x1c9c11a86570586) (w 0x107c1588447116e 0xb141c5415d8bba 0x162427f815d0493 0x1e7a0aec0a302de)) (q (w 0x22dc39287bf046a 0x1f4c2ee82b1088e 0x9362cd86b70c72 0x232212bc1550f1d) (w 0x574051816f049a 0x28e0ae87d909fe 0xa8c142819301e1 0x220413b807882bb)))) (q (q (q (w 0x6444bc407990d6 0x64c21a800c82df 0xa8c03a83a70472 0x24247816e8323) (w 0xafc16489fe82df 0x91454983f30642 0x17c44d1852b0d9e 0xd3c0c880f70276)) (q (w 0x191c24786710546 0x1ab435f86810d6e 0x8c2cd86ab1156 0x3de05180070332) (w 0x22dc0a58bcf06ad 0x7bc1588759088e 0x83c2ee85a7050a 0x97e0ad863483df))) (q (q (w 0x7bc130c6b10715 0x1d4151825f083e 0x99e2d3875883df 0x28c00380f703dd) (w 0x28c0c88ba681ef 0x1e2a0c8c00701ee 0x13fc3e0426b8546 0x13ec10787e484db)) (q (w 0x3dc0c8841f0b12 0x64c13540f78146 0x12c17f41918146 0xa8c062803d062e) (w 0xd3a01ec0a3050a 0x2a0c37282a302b2 0x1a7c01e87df0a56 0x6443eb859b0d66)))))))) (q (q (q (q (q (q (q (w 0x1f543ec84ff0146 0x1d240ae403d81ee 0x211404b835e8097 0x29140c081dd063a) (w 0x3c417f867d02ea 0x1e40b081c3062e 0xa1403a82a3069e 0x12c2cd86ad0d02)) (q (w 0x13fc0518749007a 0x1f7a025c0f70fb2 0xf4025809784f6 0xdbc372403d81ee) (w 0x5bc0af87250f3e 0x28c151834f00f2 0x3dc3ec84ff0e92 0x12e40b803d807a))) (q (q (w 0x1e603a82a304bd 0x8f2078c0a30096 0x20dc0af872506de 0x64c0f2800d12b2) (w 0x1f6427f803d074e 0x1e7c05182a300ea 0x41c0a5415d81ee 0x1d540ab85dd0b4e)) (q (w 0x1d0416582590fbe 0x5742cd86b70c72 0x13fc01e87d30f3e 0x1c9407887050fb2) (w 0x1d4151804b106e 0x5a201ec0f70146 0xa8c3af80f30376 0x3dc0518075007a)))) (q (q (q (w 0x794028800c807b 0x10c10081b08097 0x249c16f8afb0432 0xa94197833680a3) (w 0x212c0df8349075a 0xdcc445809a8147 0xd241d6807514d2 0x56c22384bc81e3)) (q (w 0x17745b080a70562 0xb14161838b0abe 0x3de003803d12ae 0x84a083c5dd0425) (w 0x55e2ee828516c2 0x7bc00389570079 0xf207bc00701ee 0x57640b80f181e2))) (q (q (w 0x93404d880f1275 0x17745b080a70562 0x3c41d680f702ba 0x58607b88c9007a) (w 0x16dc223869709d1 0xa145b080a70562 0x5740b085dd0b4e 0x3c403a803d075a)) (q (w 0x5740b08079012e 0xce401d409781ee 0xee20b841b0b06 0x176c14d82370391) (w 0xb0c0fe40f1880a 0x159a07bc2c51012 0x93c39a854508da 0x22ec14d415d8bba))))) (q (q (q (q (w 0x8dc2a285670a52 0x17741278ba91226 0x140c0ae8493014e 0x10ca0b0c0970b12) (w 0x6540b082f50a7e 0x140c00485dd02ba 0x1eb20b0c0970b12 0x109c1f141818332)) (q (w 0x1c8439f41918bba 0x93c184813b0322 0xfac07882d5091e 0x105c4bc85830b16) (w 0x123c04b80090302 0x3c62c580f08333 0x191c00382c50331 0x25c285859b0d6e))) (q (q (w 0x1aac01d80f68333 0x25c28581990b36 0x92207bc007091e 0x1a7c20f865702c2) (w 0x1624281859b0d66 0x58604b80f7000e 0x29ac08281cd0879 0x191c30b81610512)) (q (w 0x140c127859b0d6e 0x107c00380f70b12 0x56452f40f7812e 0x68c0f0863682c3) (w 0x18e4147892705be 0x255c07b419984b6 0x143432e41b1800e 0x14e412341bb8986)))) (q (q (q (w 0x2cc36041c38b1e 0x56c3f2855f0c22 0x13a425e81c30276 0x1fa428582b1088e) (w 0x25c20f80a70bba 0x66405a87e48167 0x125c0ca87270386 0x1acc2fb869f02ba)) (q (w 0x2cc12d859b0d6e 0x142c26f8b61014e 0x25c20f87e90f6a 0x6c400380f70492) (w 0x5c43f82948167 0xc6205ac265053e 0x9bc4e588550192 0xa0a07bc29f082e))) (q (q (w 0x602067c0cf131a 0x19c4177415d82de 0x16bc4d08181818a 0x2cc003816f02ba) (w 0x5742d789a102b6 0x576059800702de 0x1cf20c8c1570321 0x60400341b18a16)) (q (w 0x2c0404d41c38166 0xd2446a837300da 0xec38641c986ea 0x142c2cd86ab0596) (w 0x8c0e181c903bb 0x2cc24780970322 0x1bb20c8c15d000e 0x6c42a282d502ce)))))) (q (q (q (q (q (w 0x2cc0ab85f9077a 0x25c285815d0b36 0x6c6003819102be 0x6c40118a3f03b9) (w 0x123c04b819102b6 0x5760ae80070166 0x237c4ce82d50779 0x55436a815b100e)) (q (w 0x1adc323815d0322 0x1c254850b0b36 0x1774133415d812e 0xa7c0ad87968323) (w 0x214c033814a8363 0x19e2ee85a7050a 0xa7c0a081b104c2 0x107c00380b30f42))) (q (q (w 0xf84352414b82ba 0x127427441b184c6 0x1c9c261850d13ea 0xc9c47586c88387) (w 0x2ac26a84d304f2 0x27c092811f02ca 0x504261850d13ea 0x2ae062819105f6)) (q (w 0x197c0ec80930799 0x65425d40938346 0x17741588965088e 0x93c2f98a6a823f) (w 0x142c2cd86b70c2e 0x14ac5b482268283 0x5043f381c30fca 0x31439384970216)))) (q (q (q (w 0xb2415d82d505be 0x1fa43da83090d62 0x1a7c35686bf0d02 0x41408f838b0d66) (w 0x142c2cd86b70c8e 0x59604b841f049e 0x18c430d80930455 0x14ac5b48b8b16be)) (q (w 0x5043f380ab0fca 0x1ed406282c90576 0x1a0430b84a90fd2 0x1acc34f86ad0d7e) (w 0x191c082811f0716 0x93c285859b0d6e 0x52c04b841f02ca 0x1ac4059815d000e))) (q (q (w 0x93c082811f0716 0x1adc323815d083e 0x1c285814b0b36 0xea454d4007812e) (w 0x2d7448c81e28127 0x15142ed82e30356 0x2e2c2b386e50786 0x93c28580091506)) (q (w 0x2ae2d38097000e 0x4ec0a280470e49 0x105c078841a808f 0x68447787d68167) (w 0x16fc2bf858f0536 0x14a4059849f06b6 0xb0c16a87050156 0x185c34f80470612))))) (q (q (q (q (w 0x166c35b86b30c8e 0x25c003824f0a16 0x293c11440478b4e 0x6ac19b82cd0652) (w 0x28fc0e2857d031e 0x1b2c0eb884d0692 0x11e2d38009008e 0x9fc0d585cf01d9)) (q (w 0x11c3aa829f01ee 0x1f543cf80090fbe 0x18f405a4047800e 0x25c1278047058a) (w 0x41a023c0070f3e 0x15f446485f90776 0x1e7c247816f082e 0x2c72023c047000e))) (q (q (w 0x142c51f87d90076 0x2ae04b8047000e 0x2ac518889f15f5 0x1f54023850b0b86) (w 0x2ae0038097049e 0x314059c0bd05dd 0x6c43340b5829e 0x6a406c800302f6)) (q (w 0x17dc30b8a39010a 0xe31c825b051e 0x6456581990e49 0xec3ec8375039a) (w 0xa243d887db0012 0x1adc35580ab091e 0x25c003850b0b36 0x59c2cd4019808e)))) (q (q (q (w 0x55c2a282d50fb2 0x142c3ef85f9077a 0x2ac04b8047000e 0x60413d401b8032) (w 0xd6417f403b82aa 0x57c382886513fa 0x1c9439e86e50596 0x123c28586710076)) (q (w 0x11c00d80190156 0x205c00cc097000e 0x1c145f082f28037 0x133c26880648077) (w 0x7d42c986dd0b72 0x1774132829f00ce 0x11e15884470b4e 0x11c3cf82df1141))) (q (q (w 0xec161813d0eaa 0xac422388b70e4a 0x243ef85dd049e 0x25c00d80070a16) (w 0x143444c82fe8077 0x13c2023c4c315ba 0x1f5c261850d0bea 0x2d7c1ca40658e4a)) (q (w 0x1f64032852b070e 0xb5c12781a10352 0x1e7c162856080cb 0x19e003803b05aa) (w 0x19c16280170611 0x1adc323879f049e 0x1c04b803b1636 0x9ec085806480cf))))))) (q (q (q (q (q (q (w 0x1c940aa849705aa 0x24c1a0406585be 0x18c41e640858742 0x62402b8b5f0ad6) (w 0x76400e85ef040e 0x197c032874f03aa 0x1f6c065891d0c0e 0xb7416b84a90f62)) (q (w 0x18e428582c50592 0x1afc34086b70c2e 0x2c6c359869f0d5a 0x1f4c04b801b0076) (w 0x15e03380070032 0x104c23f807108f1 0xc7c3108655010a 0x15d40d181a9034e))) (q (q (w 0x37c3a089110ae2 0x1aac33486b70c72 0x19615d86b30d3e 0x3ec141857d0ed1) (w 0x1e64177817504d2 0x68c16c812700b2 0xaec09d87b10fb6 0x1c6392827b018a)) (q (w 0x19403885f303b1 0xc2409d827b018a 0x1ec43ed82c9058a 0x36c30b86470a16) (w 0x15c58d86b70c72 0x6c01d84a90b86 0x1c00c87d3012e 0x1e04b824f00ce)))) (q (q (q (w 0xa2a00cc0cb0ea5 0x4341d5401b8ffe 0xff41c981348077 0x1a02bc59108c6) (w 0x2cc433e4067925a 0xa8403a825d0832 0x334574407187ca 0x1b44586873e810b)) (q (w 0x127c24c809b000e 0xa1c042409380ce 0x26c00383e50126 0x19e033849f0932) (w 0x21605b80c30ce9 0x147c28d85e70429 0x25e25f81828127 0x1c2a055c5850531))) (q (q (w 0x2c40040cb818e 0x3b608087f281b7 0x12da078c2e105b5 0xfa207bc4910436) (w 0x153c31740fb82be 0x2484448840a8203 0x179404d410587ca 0x20b401c809a820f)) (q (w 0x47e0048318821b 0x180a093c00906e1 0x2406a41418012 0x52e0048aca81ab) (w 0x73a07ec00901f9 0x245fb41578012 0x596004818e82bb 0x196a0b3c00904e5))))) (q (q (q (q (w 0x241ce416f8012 0x60e00482aa8303 0x19f20c4c00906d9 0x24038418f8012) (w 0x18605d80608013 0x259a038c25b13a5 0x2e0c02241918bbe 0x49e1a88126832b)) (q (w 0x7c20d5c2c50e61 0x101a0a2c475028a 0x111c1b041c38af2 0x6f41d184ee838b) (w 0x53c3c741c98986 0x2d2c03080f4839f 0x2d1a030c2a102aa 0x20da0eac5370486))) (q (q (w 0xf4404d41d780ea 0x776237887883b3 0x1c1a0f0c7c11011 0x1b920f7c7130066) (w 0x17e382872500be 0x138a0eac1d510e1 0x2052100c4e1008a 0x81e20484c10066)) (q (w 0x84e3d080670f5d 0x86640580670fcd 0x1fb210dc4870135 0x1cca113c81500ce) (w 0x1fea11bc72700ce 0x2042121c7e300ce 0x1eb2123c7e900ce 0xcc02f4147828e)))) (q (q (q (w 0x1adc102833280bf 0x270c37542058b36 0x1c32124c6e70dda 0x28b2076c80901da) (w 0x96646a824d888e 0x97640180670fc9 0x97e1d184c30a4d 0x9863eb811b0f3d)) (q (w 0x19240d0846f0e21 0x1adc31c82e111ee 0x712131c6ab0cda 0xf5c0ec41c5843a) (w 0x99e00384c083b3 0x154c0d282e5177d 0x15b403741a58a06 0x24c2f3811d0b96))) (q (q (w 0x543f0406f85c2 0x4e208ec0670ff6 0xbfa073c1d101ce 0x19c38341398636) (w 0x1c3f041d18e2a 0x48407f809a84d3 0x116c1128b370386 0x1e8400a879e81ff)) (q (w 0x3fe0a880fe844b 0x27c20a8c72b0e16 0x2bfc22886c70282 0x9ae160806e8283) (w 0x1f92137c82d06fd 0x9ce2828ba700f6 0x1d4003823103cd 0x46c1db8005030e)))))) (q (q (q (q (q (w 0x46e15081bd0392 0xe40868447045d 0x46c3f987e700ea 0x96208dc4f704e6) (w 0x13dc5cc87e500ea 0x9c42e041878a0a 0x26c1a685a905fe 0xd92117c00704ea)) (q (w 0x8ba12cc345079e 0x2c261827116b6 0x16a4230815b0b1e 0x14a117c1bb0136) (w 0xbfc1a680eb033e 0x68456e878f016e 0x22a029c07511ee 0x3ac0a1823109a2))) (q (q (w 0x964117408b837e 0xb143f682c30e0e 0x46c27b800500ea 0x46e0c380a3030e) (w 0x50e16182c501d9 0xeb4126411b8236 0x85c383418780ea 0x14a0cfc0050586)) (q (w 0x1d41d6815b04b2 0x67c3d082c30e0e 0x170c2cd86b70c72 0x22d43f64053800a) (w 0x14c3f78007058a 0x14e08d87e7000a 0x50c08dc8d5030d 0x1cc2029c00500a6)))) (q (q (q (w 0x3ec03086f10f0e 0xb143e887ad0542 0x18602980050066 0x1cc41e1846f0259) (w 0x1a7c47b87cf04aa 0x18e4070866d0bd2 0x166c35b86ab0d66 0xb8416287d106d2)) (q (w 0xcc2e185df00c2 0x157a030c053000a 0x85c0f38725103e 0x1d415081bd106e) (w 0x103c12a412d875a 0x51c1708b0701c2 0x18e433682c5025a 0x10242cd86b70d56))) (q (q (w 0x14c002841f0fb6 0x14c20f80611276 0x1024162814680c3 0xcc10b873e81c3) (w 0x1f42096c41f04d2 0x107c1348033058a 0x177c0e2873e8287 0x9a4019815501ce)) (q (w 0x14c002841f00c2 0x1adc31c87410356 0x38412d81430b36 0x1841348033025a) (w 0x1860298005083e 0x8c41b140e18016 0xa840de81c9076e 0xe8c262865704c2))))) (q (q (q (q (w 0x56c11940e7800e 0x107c464412d8812 0x43a0a1c05301c2 0x22a087c8270cda) (w 0x6fc075834d077e 0x157c0ba83ef04be 0x43c31382c310ce 0xe8c3c780af0582)) (q (w 0x4b414487db0fc2 0x107c204806101ce 0x1c0a1800500ea 0x782030c05301c2) (w 0x1840298409058a 0x8b2028c05100c3 0x161c090811f0182 0x1b4458788871552))) (q (q (w 0xb0c16287ed03de 0x18421083ad164e 0x12a440b408b89be 0x30604584df00c2) (w 0x1c070c4230fc1 0x166c211893a81cf 0x22c07340eb84c6 0xd2407584df00c2)) (q (w 0x18406080a3075a 0x41a073c08b09be 0x108c3cf40eb9056 0x39c060807b020f) (w 0x18626f80610116 0x22e21082570009 0x1adc31c87bf0e62 0xb14098859b08fa)))) (q (q (q (w 0x306019828900c2 0xf7c18e823b0d49 0x7bc2338b0f0a82 0xb143f685910586) (w 0x1aac25f86ad0d02 0x2c12e84fb0b36 0x184060821904b6 0x1410b83768183)) (q (w 0xb140a380e78842 0x230a087c0330182 0x47e15080750d3a 0x306060810f0f42) (w 0x1e74398847d0115 0x51c2cd86b70c72 0x18416281310066 0xb1407380330182))) (q (q (w 0x151c037408b8066 0x88445584fb0582 0x1aac33686b70c72 0x1acc3f380c104b6) (w 0x1fb400587e50152 0x1be030808b058a 0xb14037811f028d 0xf4224406f8116)) (q (w 0x1f22045c06100de 0xeca060c2030822 0xb140f0814709fe 0x12045c08b00c2) (w 0x8d42c640e78846 0x1bc162838b0842 0x19b4135408b8116 0x166c0d686ab1156))))))))) (q (q (q (q (q (q (q (q (w 0x1fbc1368547095e 0x18404587e7007a 0xf603782c50716 0xf40a38235102d) (w 0xcb201ec06f058a 0x1be01e83e500ce 0x11f439881cf0e25 0x126c42a408b8586)) (q (w 0x20ac0a08ae309da 0x22c58880570dea 0xb4c16182c507ca 0x1aac336806f05c2) (w 0x14202bc03d0b36 0x191c02b805187ce 0x19b404986b70c72 0x1024037859b0d56))) (q (q (w 0x2c4457b4057807a 0xf416280570f5a 0x1024049805080af 0x19b435b86390c8e) (w 0x14601e859b0d56 0x20ac3de837d0aa1 0x1c1439288db056e 0x884135842301ca)) (q (w 0xb0c12d88ab0d66 0x1adc31c82c10812 0x1aac33682e108e2 0x1f62037c03d0b36) (w 0x144402806f0846 0x15c083806100ae 0x15c01e806701c2 0x3c43554051858a)))) (q (q (q (w 0x14c045c59b00df 0x3c601e840900a2 0x11408480950dbd 0x87c1608b8308de) (w 0x11842a38b7b0f92 0x191c16182e70dfe 0x1aac33680930d6e 0x11601e84090b36)) (q (w 0x1b7c1e1825310dd 0x12440c18879096e 0x11438f88a902aa 0x14c2cd86b30d3e) (w 0x1eb401e87a30812 0x17ba022c05101e2 0x10d44f3825d012e 0x2044072878f010a))) (q (q (w 0x1024109825b00ce 0xa3402180d902b6 0x14c12d8a6505be 0x1f8416181d10c72) (w 0x19c2cd86b700ae 0x11402882430426 0x8da021c03d0812 0x11840ad804301ee)) (q (w 0x89c12182c303a2 0xf42048051008a 0x7ac3ec4043858a 0x18421184ff1012) (w 0x11602182c3007a 0x14656e84290f1d 0x102402184ff00a5 0x10e1628045007a))))) (q (q (q (q (w 0x11616184230e09 0x1aaa029c4230e49 0x1843ec859b0062 0xf402180090542) (w 0x63c1ee40318846 0x3cc05b80c302e6 0x2bd202bc2a100ea 0x7ec09d870906f2)) (q (w 0x10c02b803100ea 0xc45f482c3007a 0xc6021807503f6 0x15e02180570079) (w 0x15c042c2c303a1 0xc601e84090062 0xf400480570089 0x2e9a004c0050086))) (q (q (w 0x4342238367064e 0xe427b806100ea 0x260188009007a 0x2437f8b870e19) (w 0x18e406380318586 0x1e7a01ec59b0d6e 0x564021c4230d46 0x15e00481cd01ea)) (q (w 0x18e4323803d0062 0x734079859b0d6e 0x53c0e8403d8012 0x81400182c3046e) (w 0xf440588110426 0x19c2cd86b70812 0x73407980af01ea 0x2c9c02b40038012)))) (q (q (q (w 0xd7c0ec8042807b 0x3cc01e80d70dc2 0x1b2c5938009039a 0xf642683eb0692) (w 0x84c038808d04b9 0x3cc0578003007a 0x17dc32381cd0812 0x24033859b0d6e)) (q (w 0x221c16281ca8007 0x18e40338009029e 0x2ec3c786cb0d6e 0x1b2c35b86390062) (w 0x166c35b86470086 0x18c17f80730012 0x1bca01ec00300da 0xf44058213031a))) (q (q (w 0x1b403182ff0d96 0x1024001805500e6 0x19c2cd86b70c2e 0x63a001c0050012) (w 0x270421888f3015a 0x1cfa01ec92d094e 0x13b401e816f020a 0x2b9454680671122)) (q (w 0x22021c00307ca 0x1adc3238053038e 0x5ca029c0430b36 0x53c56e8b1903f2) (w 0x16fa030c04500af 0x15f421187df06b6 0x22444e282cd058a 0x30c0c4818f00c6)))))) (q (q (q (q (q (w 0x114075882b016e 0x10c001805300c2 0x2b9401e4043800a 0x38403383e5151a) (w 0x38201ec0670ff6 0x19c3fd8045818e 0xf62048085007a 0x14e001804300ae)) (q (w 0x2ba42c882cf044d 0x10241f28ae50136 0x1fec02981d101c2 0x102401e85e500ce) (w 0x112001c0030086 0x1fec001808500ce 0xe03384090086 0x56c33081610135))) (q (q (w 0x177c19281fc807b 0x11bc4a386cb0672 0x42c22f8173097a 0x4340318add088e) (w 0x3bc01c811300ce 0x1aac33688ab02b6 0x972021c0030b36 0x251c0cd804f07f2)) (q (w 0x434177807d0736 0x3bc02a84090012 0x49401e897d02b6 0xb141138461004e) (w 0x56c01c80670012 0x9e00180430812 0x2004173890913a5 0x11bc2be87650e62)))) (q (q (q (w 0x106c4e282cd1122 0x18c0c7843508a6 0x19b416282ff0012 0x166c35b86ab0bee) (w 0x2dc0618003015e 0x174379403d804e 0x73410980f50e7a 0xc0ad80670012)) (q (w 0x9c05b80c305fe 0x10e204803d046e 0x102401e82c5044d 0xb342be8764807b) (w 0xbfc0c78891138a 0xbfc59580390022 0x10c1fb80e9007a 0x2dc061800302b6))) (q (q (w 0x30c17f8ac7004e 0x460018027016e 0xb6c38640278e7e 0x1d2c047802f066e) (w 0x166c3558015105a 0x1b4c462803903da 0x191c173841d15ea 0x242cd82c30d6e)) (q (w 0xb9c20e86d300e6 0x166c35b86470586 0x2dfc00180110012 0x4420480850022) (w 0x7340a58030802b 0x18e400180150022 0xbe004859b0d6e 0x272c0aa816501dd))))) (q (q (q (q (w 0x24c2018c491082e 0x2a8c09b829b0772 0x29a007c9cb001e 0x16ac0f68399010e) (w 0x1d2c06b8029001e 0x105c01c858b0062 0x9c0178b0b1396 0x12440aa88a90022)) (q (w 0x440428003002a 0xe004850b0812 0xc39380330e61 0x564063815c801f) (w 0xf1c3f681ef0b22 0x1cf43a082c30dce 0x242cd86b70c72 0x230a008c25b0006))) (q (q (w 0x5600187ed02ae 0xcc23e89230e7d 0x734008800f002a 0xb1400181470012) (w 0x2c06581508023 0xc0088816802b 0xf241e281d4804f 0x5342ce85a3060e)) (q (w 0x58c0cc858f0362 0x1c40bd8177055a 0x187430280b110ce 0xadc5ac89e708c2) (w 0xe2c0d383090abe 0x23dc170824f0586 0x1f4c16282c1170e 0x191c35580e50fd2)))) (q (q (q (w 0x12a4359869f0bee 0x1c01384c114da 0x1adc31c80110cae 0xa600480030b36) (w 0x2be416180510abd 0x1c940aa8009039a 0x1c26086390f3a 0x9c014841f0006)) (q (w 0x166c35b80110cae 0x70c08840118006 0x230c2c880c708ce 0x9e2e180030fda) (w 0x78435686810d19 0xc7415682b50152 0xffc00585870242 0x2458786d101a2))) (q (q (w 0x119c06385910006 0x9c3f7801103de 0xb0c00187ed0fa6 0xbdc07e82ac804f) (w 0x4fc07c800f02fa 0x3e00880030012 0xa6c0078b790fdd 0x1c6437380550092)) (q (w 0xdc2c582ff0302 0x4cc05f8b0f0386 0x1644008815b018e 0x93c3e987ed08b2) (w 0x230c01380090006 0xc40d800f8006 0x2dec02387c0804f 0x1cc077846f016e))))))) (q (q (q (q (q (q (w 0x56c001826710f2 0x4fc11e802988c2 0x1aac33682670022 0x157c004824f0b36) (w 0x1fb4013800f07e2 0xc2c291402f8006 0x187c54d85290786 0x1a7c355866d0a8e)) (q (w 0x24127859b0d66 0x13a2018c46102b6 0xc02381bb14ea 0xde230815b166e) (w 0x4401b80310b11 0x2442c7800304ce 0x2cdc24584e88063 0x56c00188791232))) (q (q (w 0xc411e83f108c2 0xfc42af802f05da 0x9c00187ed001e 0x6d40ee823c805f) (w 0x99c07282e7027e 0x157c23086ab0cda 0x93c0be86ad0d02 0x2400183f10b36)) (q (w 0x15c45ed87aa806f 0x2bc16089d3032e 0xa24072805901de 0x56c355866d0bee) (w 0x15413382b70abe 0x93c0be81db007e 0x166c35b86171206 0x9c01782ad0012)))) (q (q (q (w 0x1fb400783f10fd2 0x13a201cc0110006 0x2b7424580b70272 0xc43c8ae7166e) (w 0xe411e846102b6 0xbc156803705da 0xfc400187ed0abe 0xb141618027001e)) (q (w 0x9e0ac8516801f 0xbe00784210009 0x36c0be809d0f31 0x7bc00780330012) (w 0x9c37840378006 0xc0f7802f006e 0xb0c162800f0066 0xc409f8724804f))) (q (q (w 0x9c3ef80070fc2 0x24127800f083e 0xa402f4031805e 0x440158031047a) (w 0xc2cd86ab0cda 0x3c20f80270fbe 0x274a014c2c3005e 0x1eac0578bdb0ae2)) (q (w 0x44144802501de 0x1aac33686b70bee 0x1c3f080090b36 0x3c20f87d70fb6) (w 0xb9c0da4011804e 0x1ab434080e50902 0x1f842cd86ab0cda 0xa43eb817d000e))))) (q (q (q (q (w 0x24013800f083e 0xadc1608010804b 0x5f407c803f00aa 0xa43eb8903049e) (w 0x242cd86b70c2e 0xc01282ed02aa 0xbc007841f004e 0xe004850b058a)) (q (w 0x178418486d70b79 0xc25485c305c2 0x83a004c033049e 0x57c2bb400f8006) (w 0x4603385df0de6 0xa2405282c900c9 0x9e4138068804b 0x1e42014c2e103e5))) (q (q (w 0x2b0c5c5402b8006 0x2f409380e2805f 0xc600183e5009a 0x3201bc0030545) (w 0x16c2006c2ff00d6 0x20f41b2888b0132 0x340f481e50096 0x28c1d38075069e)) (q (w 0xc0c982fb0316 0xe600780370952 0xfea01ec5031499 0xfe17085030352) (w 0x10e21187e10fb2 0xc06286ef0165 0x11e00180b4808b 0x2c003808d0085)))) (q (q (q (w 0x12a400588170072 0x4a01cc00b020e 0x108401c40138a02 0xb840d4821e8073) (w 0x12600182828087 0x34a025c00304f9 0xc05c404d8006 0x14600180c8809f)) (q (w 0xa12029c0030309 0xc14340578006 0x17600182fa80b3 0x219202fc00304c9) (w 0xc44140618006 0x19600180bc80c7 0x1daa034c003025d 0xc06a406b8006))) (q (q (w 0x1c6001874480db 0x1e3203ec0030c1d 0xc03f40858006 0x236001886c80ff) (w 0x332047c0030ac1 0xc18940918006 0x8e00180228127 0xcc204ac00302cd)) (q (w 0xc1a740978006 0x276001840c8133 0x1d8a051c0030875 0xc3b740a78006) (w 0x2b600181688153 0x312057c003053d 0xc1c840b18006 0x2d600181928167)))))) (q (q (q (q (q (w 0x5a05bc003062d 0xc0c540178006 0x2ee00182388173 0x7d203cc00300f1) (w 0xc0fb40bd8006 0x30e00180ce817f 0x32001c0030031 0xdc05c83a7086a)) (q (w 0xc22006c0b500ba 0x1200cc2e10232 0x1cf437940b98072 0x102403284c9046e) (w 0x6a40134065809e 0x3160aa8098804f 0x1dc0b0821b06e9 0xaa2063c6610162))) (q (q (w 0x15ba064ca0b0252 0x2e2065c3df1236 0x170c006c26f001a 0x25c41cb40cd8172) (w 0x2c4c07640cf8fb2 0xe4285824f007e 0x5b412440d1819a 0x191c0c1855b11be)) (q (w 0x1cb435b88a91056 0xb8401f859b01da 0x10242e18039098a 0x2e401180cd0a16) (w 0x4a42e5403f81a2 0x1aac33682e10df2 0x2cbc2b888c681a3 0x19b441382e10346)))) (q (q (q (w 0x170c137803e81a7 0x42c04d403f8172 0x177c13789a30966 0x2e2c106842508de) (w 0xc2415d813b12fe 0x1acc23786470d3e 0x1b642ef8b930d6e 0x170c052850b1636)) (q (w 0x93c17085af0172 0xfc2cf80cd0026 0xf0c21c88308027 0x11ec25d84b9041a) (w 0x167c4cd893508de 0x4f4431403f85c2 0x1c9411f81a101be 0x157c41b81e903ca))) (q (q (w 0xdc03c807505c2 0x2c1d387d3016a 0x2d420f800e816b 0x75a05ac0130172) (w 0x5fc05640cd806e 0x8f2056c3db15ce 0x1fc2af80ad09ae 0x21458e85e90e4a)) (q (w 0x130c0dd850d00fa 0x2e41c582e1019e 0x4c3e980b50a16 0x22b427440ad8016) (w 0x9ec237842d06fa 0x34c49a85df0c16 0x16bc58d86ab0cda 0x2c3ed87d3015a))))) (q (q (q (q (w 0x4c05c85c3014a 0x134402440ad816a 0x2c43b284dd06ce 0x157c2a283db00e6) (w 0x1cf458980d1047a 0x191c184800b00ba 0xb8428685430d6e 0x33e2cd86ab0cda)) (q (w 0xf6c0bf809d15cd 0x1fc2af88df047a 0x684315407f8e4e 0x2c4c06480cf00d2) (w 0x185c31c87e900fe 0x191c18486ab0cda 0x214170859b0d6e 0x2c1c5807d0376))) (q (q (w 0x93c06984c30a1a 0x166c35580430fce 0x2b420f80b50a16 0x1c9a03ec0130172) (w 0x109419386c914e2 0x2b0c26984d505d6 0x4042d985290a62 0xb2415d831f0bbe)) (q (w 0x167c36c8b9306f6 0x130c286807d0b5e 0x34c18487e70276 0x1aac32386bf0086) (w 0xb8412786b70d5a 0x2b420f87e90b36 0x170c052805d0a16 0x4e05a80130172)))) (q (q (q (w 0xcd2021c15b0131 0x1c006405d892a 0x90c007800b001b 0x1fba007c0130072) (w 0x107c134407d800e 0x3c005801300ff 0x56c03282ee801f 0x4f418440858162)) (q (w 0x13c17f409d85be 0x1ccc0aa81c101de 0x15404281d1013a 0x864323861714d6) (w 0x166c13784350d6e 0x2c00980070a16 0x31a007c00f049e 0x1184008408582be))) (q (q (w 0x3c0024011813e 0x2c009807d0072 0x3e005801300fe 0x3c01c800d0f45) (w 0x694034400d8016 0xb9c58981f30246 0x4e2a3850b049e 0x55448781830321)) (q (w 0xf0c009871f1152 0x19b434f8b831536 0x1aac35985471156 0x142c137859b0f4e) (w 0x1ea400580070426 0x3c3d1800d0812 0x2e0c009400d8072 0x177c2bb40138a8e)))))))) (q (q (q (q (q (w 0x1e9c042809f08c2 0x22ac336869f0026 0x1acc09d86ff0dbe 0x1b8c589813f0d56) (w 0x93c3d187a90b36 0x65410f40138f5e 0xe633685470f92 0x3c005800d0cad)) (q (w 0x23a006c0bb0017 0x191c007c30905aa 0x5c285859b0d6e 0x2e006824f0016) (w 0x1ac42680310e19 0x1ac018400d87ca 0x10041da89ca8063 0x1ac448809105fe))) (q (q (w 0x1ae1f285c300b2 0x414448806d1439 0x1642f28a8d02de 0xa4006406d87ca) (w 0x360b780230596 0x34018816f1341 0x3745ca400d80d6 0x2a2c5b782550496)) (q (w 0x514469863303a6 0x18e432382e108ea 0x166c355866d0d6e 0x52423781f08063) (w 0x18401b87d906ea 0x2b9c04c806f00a2 0x2d1437281530fae 0x2c17086b70c8e)))) (q (q (q (w 0x24ec01887250b36 0x2c3eb87db0f3e 0x229c3f6400d801a 0x57403184390012) (w 0x24402c87e50132 0xc439381530016 0x1b9c35686bf0fd2 0x166c35b8647168a)) (q (w 0x2c17087e50a0a 0x1400687a10fa6 0x24036806a8013 0x1f64127807a801b) (w 0x1aac323821f0612 0x5c49d859b0d6e 0xa5c0d0808f05aa 0xc6005805f015e))) (q (q (w 0x1f4a006c009001a 0x39c004800d0056 0x13c02882fe8013 0x2fc150807501e6) (w 0x1c404a841a801b 0x6e2027c057015e 0x1d407940638a8e 0xdc036c09100d7)) (q (w 0x26210800880f7 0x1fe00582ad1001 0x17c2004c0090009 0x2c00480370206) (w 0x12b44ac82fe810b 0x13c04989c500a2 0x13e03880bd012a 0x1c7a028c0c50e4d))))) (q (q (q (q (w 0x672038c4090142 0x2ac06180490422 0x2c40ad87c50dee 0x242308057006e) (w 0x1e82024c00b0046 0x2425485c30026 0x12402180088027 0x82406480688093)) (q (w 0x93c069831d0dc6 0x1cc1ed811b06be 0x1a0433680ed13d2 0x1aac03786d30c72) (w 0x166c1b786b70d5a 0x1c1c37f870f0a0a 0x2425480490e16 0x227c04e40498016))) (q (q (w 0x4e285824f0026 0x22a034c049006e 0x22e00587e509fe 0x1f0c03780fb0dcd) (w 0xb9c27c80090b36 0x1ff2045c08b027a 0x24e00587e50236 0x46c0af87c30dd9)) (q (w 0xbfa04ac0090132 0x2cc1ed80b702fe 0x1f9c3e183ad0dce 0x141400482e7012a) (w 0x1b7a049c0090126 0x26cc04c87c302be 0x2404984df0116 0x4c005813d05ce)))) (q (q (q (w 0x8c02b804900d2 0x1bdc16987648027 0x1fdc37a88070162 0x2439380570952) (w 0xfd2024c00b05c2 0x45c114831d0196 0x235412784470032 0x191c17080090236)) (q (w 0x19b435686650d6e 0x124282859b0d56 0x1bc355872d0cda 0x29c282859b0e4a) (w 0x2439587270e3e 0x12600580130046 0xbba034c3491151 0x1be23080b10e5e))) (w 0x18c07680690e0e 0x55404c80370a16 0x12401180090952 0x117))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,32040223852359431087235076),(2,1835104),(3,2089172),(4,1835135),(5,229),(6,1499176),(7,175934141759520),(8,8302030246894984216592),(9,819724959491997727),(10,1013427020857851932),(11,1499169),(12,11806488215457771159581),(13,940928126220081600453214134310),(15,1459212463857246217),(17,2064508),(18,7646780419249422706780370142306335),(19,124825428261887042562482217),(20,69827377815607),(21,1745079),(22,7674732831760427630725),(23,61147023364825318566508913366994894889),(24,968390480399163476),(25,16980287575),(26,139649050722388),(27,1515560),(28,68623971410890669900922011476008730664),(29,8194885855196079472250183936688160),(30,10920936392637465042980),(31,4259790819450858942481804625930836091490140191),(33,15101001885),(34,9335020862638628716574),(35,14429708445),(36,819742002123866198),(37,12349374612),(38,14295474325),(39,9335151503315599556791),(40,1013427576251269150),(41,1315075283132653572),(43,2072821),(44,2007253),(45,9740317738225044078596),(46,8781690634308620116113),(47,1499315),(48,9999908892),(49,572014334193360937),(50,628938525512717203533130555433),(51,2089175),(52,127008694263967),(53,12349243432),(54,14295695400),(55,1139534411521581213),(56,14094132214316220997686),(58,1122344),(59,120956816334981),(60,15100780584),(61,1744936),(62,117661972283478),(63,14362312804),(64,557135585493246925617446846596),(65,370272078236985594391291418254612587675654),(66,959336548007706664),(68,4683329372747963837720755194552199719877443610),(69,6715186868158445576220),(70,139647976980564),(71,1556663),(72,1745045),(73,604170354444900256258711617567),(75,14295687332),(76,1507488),(77,14631420108),(78,1441182120549802013),(81,15101239501),(82,1491011),(84,15101288661),(87,1515703),(88,1286293),(96,124826276816636176448864279),(102,15100796968),(105,1860056468783751209),(114,67),(115,1835093),(127,1013427024818315412),(128,2576175538225186111841110736715820),(129,123709353820317),(141,127008694263848),(142,118205956489300),(149,9335065932723589333078),(154,1139548160517644493),(163,117659959001142),(171,139102516404381),(174,1098999269652955284),(181,1612345298226036774),(182,1013430876867125393),(183,139102651064479),(184,1711436586065436741),(188,13909308957866978517030),(193,1139534415615680711),(215,14093884489945752133694),(217,6004321182859828938082193601011748),(219,933445177628112948919643332674),(222,127005875298344),(232,85770363387932),(239,1148541615004664012),(240,126458199507046),(241,128108541542441),(247,963887428715642908),(255,13578406989543475290157),(256,487302628465918862921508967378575197306920),(259,139646433460311),(261,15302320233),(265,100064014549046),(266,7181353014),(268,126452293746774),(270,1148538315798208669),(273,1657385142991986705),(274,1013409977488539702),(277,567611759361752436411184634296069907660844),(283,86869875015710),(286,117661972430864),(288,1441221702901375008),(290,108210667240147478122979360),(291,8456593494),(296,631424986680883916090914365526),(302,125352782102614),(308,14228111444),(336,12416639016),(339,38388006954238243437871170),(372,139098824826910),(383,9798992004),(384,13577290084191100542993),(386,572025879401398364),(392,118209849516192),(399,224858517356590),(401,1459212463857246212),(413,1612345298226176079),(415,1468220762757849094),(430,8322211907),(436,8322375767),(439,57178295885841),(445,13909417057456134676528),(451,1657393389731881001),(452,13134550210374026240036),(455,38085258954455229361668140),(458,33551454981412405790564396),(513,8302034749398522790045),(547,15101280465),(580,1333122118241820708),(600,1612358492500041798),(619,57178765631505),(687,117661972529180),(701,115465993148859566548385839),(726,76775091305510938111098912),(744,1139534415615606868),(756,1860056470931300383),(758,1751958533056086060),(760,125354795573348),(765,3350793),(766,3318031),(767,3547409),(773,314474552821487180410968883246),(774,3252519),(779,3547433),(782,1783483730447679532),(784,1819512527466643500),(796,3547447),(802,421971238626584755520611895132466763333638),(803,3547457),(808,3318087),(811,117661972742198),(822,3383679),(825,13909417055807135875151),(832,3416421),(841,1720444883556851799),(847,3481969),(848,1148544912465322129),(856,117658214178902),(863,3416445),(867,139103053717710),(872,14295867549),(876,572025879535616062),(881,572014330502184991),(892,1697926885889466390),(958,24696938537),(970,8302034753246812422172),(998,125356540239926),(1040,1720444885033271358),(1051,123707407458440),(1069,1720444884831944759),(1101,3449209),(1108,123709488152735),(1109,3383655),(1112,507587455961990950708201242668),(1114,140204712927445),(1135,1441185968370720785),(1138,2576128491667288936085707345477676),(1149,1026920778988101686),(1215,1153045214563803169),(1228,1153045214430208095),(1231,1720444885033213983),(1232,138550680191030),(1260,108202698242202934377373737),(1270,1603420021110669379),(1275,1603340298196131876),(1299,13208332683068297371689),(1323,32946955232168386186657838),(1333,10920936392637465042952),(1365,13134644787616005259300),(1369,7248584771),(1391,140752589545631),(1402,123705862881296),(1405,1441205210763886623),(1420,10738630791),(1421,3080233),(1427,15503909077),(1435,1013430876330262687),(1473,210015244632123),(1477,1657384043480219689),(1481,572025879132880958),(1533,13909417048110218911785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2745702 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x22c3d080450dfd 0x4e02480130046 0x60c0b684d70dd9 0x11600488a900d2) (w 0x26c2d1854d1161 0x11bc245885b0b96 0xb8400484b7166e 0xd7c01680808117)) (q (w 0x22c0958345010e 0xae4373807307b6 0x19b406988df058e 0x166c35b86ab0c8e) (w 0x18c02287e90fce 0x55404c80370a16 0x44c024802301ca 0x4e00482e10026))) (q (q (w 0x22ac25880690f4d 0x22a42cd83390d56 0x4c3d287a10a0a 0x4e00580090092) (w 0xb603c811b0e19 0xfc22384250909 0x93c184813b0976 0xaec18f8677005a)) (q (w 0x1aac23786470cda 0x146c2a7854d0d6e 0xa436c859b1726 0xfe00482e10952) (w 0xa401f850b0059 0x170c2d785df0012 0x10e44cc402d8596 0x14141828b930d62)))) (q (q (q (w 0xb8401687e50a56 0x4c2d785df01ca 0xb600580090b86 0x1ab415d82c90455) (w 0xa9c2cd854f0a9a 0x1e9447d82250a0a 0xb40058009042a 0x22009c01301ca)) (q (w 0xb60578057009e 0x24c0ff82450071 0x1d441b872705ce 0x2bc1448215002e) (w 0x1adc32380090026 0x1aac45586ad0d02 0x14142cd86b30d3e 0x14201cc00b0fca))) (q (q (w 0x141401c824f0dc6 0x5c004802d0fca 0x2c00980af00ae 0x1ab4115870a805b) (w 0xaec164854f0a9a 0x82c36c859b0596 0x23c02182d50062 0x2c05780090056)) (q (w 0xaec16481008063 0x14143e98305054e 0x3943f2802b0a56 0x8c0098289042a) (w 0x8c018800b005a 0x4c1448215005a 0x2c2f8401381ca 0x7fc5c18200805b))))) (q (q (q (q (w 0x1a042a384bf048a 0x1aac33688ab0d5a 0xc62cd86b30d3e 0xe62f6860700a5) (w 0x1be417080c10d55 0x151c28280130b36 0xfe009840900fe 0x1a4c5c18a5717f5)) (q (w 0x19b412280310676 0x1adc35586471156 0xda41ae80170b36 0x51c2a3807f0a0a) (w 0xc60098409007e 0xfe004815500dd 0x8f4045805d0ba1 0x157c46f82c70572))) (q (q (w 0x159c1e18545007e 0x7841b4835d1716 0x1acc34f866d0062 0xdc069824f0066) (w 0xba40aa841f0132 0x2435585e90046 0x14142cd86b70c8e 0xb84009840900fe)) (q (w 0x4c2a681ae8087 0x8c06682e8808b 0x1aac2f480130012 0x102403f85050b36) (w 0x45404440498026 0xfc2af80190572 0xcc174852f0a5a 0x34c18480230086)))) (q (q (q (w 0x17a40228049049e 0x1aac44d86470cda 0xd74170859b0d6e 0x102403f850506d2) (w 0x6f414b40198026 0x640a3805f0542 0x4c204803103c2 0x5c127800e8063)) (q (w 0x1adc3238019028e 0x102403f85050b36 0x1f5a007c0310026 0x3c009841f010a) (w 0x432240198016 0xe2426380390ae6 0x18e434086bf02e2 0x1ab428d854f11ca))) (q (q (w 0x2e4c15d82c90d6e 0x1414182859b0db2 0xa42cf80130a56 0xa600c82e1001e) (w 0xc2415d897f005d 0x11bc23b86470d3e 0x1adc359837b0a9e 0x2c6c12786d91726)) (q (w 0x2417080290a16 0x3c2d785df0026 0x3fc03840298b86 0x1aac4d0866d009a) (w 0xa43e686570b36 0x4c2048009014a 0xa6005800f0b5e 0x20a017c0610095)))))) (q (q (q (q (q (w 0xc8c00f80010042 0x2084181856b079a 0x182c32686630bfa 0x27dc1c4831f0c42) (w 0x2420f84a91556 0x15ec4cf82c90576 0x4c007852b0b3e 0x5d401740018a0a)) (q (w 0x1a04336869f0002 0x1acc33982cb0bfe 0x166c35b86ad0d56 0x14ac28283051566) (w 0x4c20f82a10032 0xa400b800f0b3e 0x5d4057802e8003 0x6dc30e860d0366))) (q (q (w 0xaec12089ed0efa 0x185c340869f0596 0x1ab435982c90c8e 0x142c58d824f0d6e) (w 0xa414480170002 0x3c2d78013083e 0x40c38540018016 0x1c21082cb0fe2)) (q (w 0x4005825d1006 0x200c033807f006e 0x1aa004c0010016 0x57c073400f806e) (w 0xdc1b786f30132 0x9a420f8213000e 0x403d800909f6 0x1ccc06680e68013)))) (q (q (q (w 0x1ec13480070012 0x39a004c00d0002 0x2c9c00082690236 0x43f780091016) (w 0x4046800e8013 0x1a004c009083e 0x26004803700da 0x28c22381df0805)) (q (w 0x9a2006c15b0152 0xd404b400f8002 0x8a009c0010fc2 0x11c0b787150596) (w 0x10843f740198002 0x2bec00087330032 0x93c2cd86b70c8e 0x2400088030a0e))) (q (q (w 0x43fd87af0016 0x17ec02d803a8033 0x10419f86550ca2 0x29ac4ec8a27003a) (w 0x91c0d4803d02f2 0x1adc30b86390c8e 0x9742cd86ab1156 0x7e00580010012)) (q (w 0x14a42a2813504a1 0x242d383010446 0x54c363815c8043 0xb5401086e70d42) (w 0x55c0f781490612 0x142c02c824f0046 0x8600480670122 0x1b4437386a10135))))) (q (q (q (q (w 0x14ac3588301043a 0x8dc00f82190042 0x1acc323869f15f6 0x84c12e859b0d6e) (w 0x24033850b049e 0x14210800b0002 0x142c00440058032 0x9a401580048033)) (q (w 0x2b7c39940058002 0xcc012809b0bbe 0x166c05480a3040e 0x204400987af0fde) (w 0x14254811d0032 0x1ac2009c0090002 0xb44001401f801a 0xce40b58027002a))) (q (q (w 0x9402a801d06ca 0x640d48a6b0912 0x185c26f81e3049e 0x1df435588ab0d6e) (w 0x111c58d86b30d3e 0x2c00080090152 0x7c45a800d1342 0x4c01588b50046)) (q (w 0x400284a9023a 0x68c21c801a8007 0x941ca838f0f2a 0x268416482bb0596) (w 0x124c016852b070e 0x34223809b073e 0x18e400c80a90146 0x1a7c35686bf0d6e)))) (q (q (q (w 0x1df400080090d66 0x2c6c359801f0d3e 0xac00488b50046 0xc00284a9023a) (w 0xe00780010026 0x39c001400587e2 0xce44ec880a801b 0x2440188a900d2)) (q (w 0xbfa007c00b0002 0x1940088b1900ee 0x1bcc57a81d10162 0x3c399836f013a) (w 0x107c109807d049e 0x1aac45586b70c8e 0x440185090b36 0x14001800b0012))) (q (q (w 0x5c2d68310801f 0x1424057808f05aa 0x2c00480011006 0x3420f807d001e) (w 0x1c00180050002 0xa 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h32 h44 h56 h58 h59 h60 h64 h75 h76 h100 h120 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2745702 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4146,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u30 (R u21 Z1078 21) 30),(R Z2166 u108 108),Z3427⟩,⟨(R Z298 u69 69),(R Z1337 u94 94),Z2401,Z3776⟩,⟨Z651,(R Z1603 u96 96),(R u56 Z2654 56),Z3947⟩,⟨Z901,(R u37 Z1907 37),(R u121 Z2939 121),Z4033⟩⟩,⟨⟨(R u1 Z42 1),(R u21 Z1141 21),(R u60 (R u44 Z2229 44) 60),Z3524⟩,⟨Z405,(R u76 Z1428 76),Z2426,Z3830⟩,⟨(R Z721 u94 94),Z1732,(R u101 (R u85 Z2736 85) 101),Z3967⟩,⟨Z936,(R u37 Z1959 37),(R u57 Z3111 57),Z4055⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1187 32),Z2342,Z3615⟩,⟨Z495,(R u32 (R u30 Z1511 30) 32),Z2511,Z3875⟩,⟨(R u32 Z785 32),(R Z1788 u36 36),(R Z2802 u120 120),Z3990⟩,⟨Z979,Z2009,(R Z3210 u94 94),Z4089⟩⟩,⟨⟨(R u76 Z175 76),(R u57 Z1248 57),Z2371,Z3690⟩,⟨Z532,(R u32 Z1560 32),(R Z2615 u59 59),Z3904⟩,⟨(R Z827 u96 96),(R u100 Z1867 100),(R u56 Z2863 56),Z4013⟩,⟨Z1033,(R u57 Z2074 57),(R (R (R Z3315 u96 96) u120 120) u124 124),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4152,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u30 (R u21 Z1085 21) 30),Z2170,Z3491⟩,⟨Z343,Z1341,Z2411,Z3783⟩,⟨(R Z665 u69 69),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u60 Z2662 60),Z3952⟩,⟨Z908,(R u37 Z1913 37),(R u121 Z2943 121),Z4039⟩⟩,⟨⟨(R u65 Z63 65),Z1154,Z2299,Z3564⟩,⟨(R u65 Z449 65),(R u30 (R u21 Z1452 21) 30),Z2435,Z3854⟩,⟨Z731,(R u100 Z1751 100),Z2753,Z3972⟩,⟨Z945,(R u37 Z1970 37),(R u121 Z3137 121),Z4059⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1193 32),Z2351,Z3620⟩,⟨(R u76 Z499 76),(R u32 (R u30 Z1515 30) 32),(R Z2563 u58 58),Z3881⟩,⟨(R u32 Z793 32),(R u100 Z1799 100),(R u56 Z2812 56),Z3996⟩,⟨Z985,(R u56 Z2027 56),(R (R Z3234 u59 59) u64 64),Z4094⟩⟩,⟨⟨(R u100 Z180 100),(R u121 Z1271 121),Z2375,Z3716⟩,⟨(R u76 Z605 76),Z1565,(R Z2620 u59 59),Z3909⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R Z1888 u5 5) 37),(R (R u56 Z2884 56) u64 64),Z4017⟩,⟨Z1041,(R u121 Z2100 121),Z3321,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4160,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1108 85),Z2188,Z3509⟩,⟨Z353,(R (R Z1366 u28 28) u59 59),Z2415,Z3789⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1677 1) 37),(R u100 Z2683 100),Z3956⟩,⟨Z923,(R u101 Z1936 101),(R u121 Z2978 121),Z4043⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1159 85),(R u101 Z2317 101),Z3574⟩,⟨Z469,(R u85 Z1490 85),Z2471,Z3861⟩,⟨Z770,Z1755,(R u56 Z2767 56),Z3979⟩,⟨Z959,(R u101 Z1987 101),(R u30 Z3167 30),Z4081⟩⟩,⟨⟨(R u65 Z130 65),(R u56 Z1201 56),Z2361,Z3645⟩,⟨Z503,(R u30 Z1520 30),Z2586,Z3886⟩,⟨Z807,Z1809,Z2823,Z4000⟩,⟨Z992,(R u100 Z2044 100),Z3252,Z4102⟩⟩,⟨⟨(R u76 Z184 76),Z1282,Z2385,Z3737⟩,⟨(R (R u76 (R Z614 u75 75) 76) u108 108),Z1572,(R Z2644 u123 123),Z3916⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1894 101),(R u57 Z2925 57),Z4023⟩,⟨(R u85 Z1064 85),Z2117,Z3328,Z4133⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1130 21),(R (R (R Z2220 u75 75) u108 108) u123 123),Z3517⟩,⟨Z399,(R (R Z1392 u75 75) u123 123),Z2420,Z3826⟩,⟨(R u30 Z687 30),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2710 21) 37),Z3962⟩,⟨Z929,(R u101 Z1940 101),(R u121 Z2982 121),Z4049⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1169 85),Z2329,Z3579⟩,⟨(R u76 Z488 76),(R u32 (R u30 Z1503 30) 32),(R Z2484 u108 108),Z3866⟩,⟨(R Z776 u75 75),Z1765,Z2796,Z3983⟩,⟨Z969,(R u101 Z1997 101),(R Z3206 u94 94),Z4085⟩⟩,⟨⟨Z153,Z1235,Z2367,Z3663⟩,⟨Z524,(R u32 Z1556 32),Z2591,Z3899⟩,⟨(R u76 Z814 76),(R u100 Z1848 100),Z2850,Z4004⟩,⟨(R Z1014 u28 28),Z2052,(R Z3260 u123 123),Z4117⟩⟩,⟨⟨Z288,Z1316,Z2395,Z3759⟩,⟨Z618,Z1597,(R u56 Z2648 56),Z3942⟩,⟨Z896,(R u101 Z1901 101),(R u121 Z2931 121),Z4027⟩,⟨(R u85 Z1069 85),Z2152,Z3341,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4147,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1080 21),(R Z2167 u108 108),Z3467⟩,⟨(R Z326 u5 5),Z1338,Z2402,Z3778⟩,⟨Z654,(R u32 (R u30 Z1608 30) 32),(R u60 Z2656 60),Z3948⟩,⟨Z903,(R u37 Z1908 37),(R u121 Z2940 121),Z4034⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1142 21),(R u60 (R u44 Z2235 44) 60),Z3525⟩,⟨Z406,(R u76 Z1434 76),Z2427,Z3832⟩,⟨(R Z722 u94 94),(R Z1734 u36 36),(R u101 (R u85 Z2742 85) 101),Z3968⟩,⟨Z941,(R u37 Z1960 37),(R u57 Z3117 57),Z4056⟩⟩,⟨⟨(R u1 Z102 1),(R u56 Z1189 56),Z2346,Z3616⟩,⟨(R u76 Z496 76),(R u32 (R u30 Z1512 30) 32),(R u121 Z2516 121),Z3876⟩,⟨Z786,(R u100 Z1796 100),(R Z2803 u120 120),Z3991⟩,⟨Z980,Z2011,Z3211,Z4090⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u57 Z1251 57),Z2372,Z3696⟩,⟨(R Z534 u12 12),(R u32 Z1561 32),(R Z2616 u59 59),Z3905⟩,⟨Z830,(R (R u100 Z1868 100) u108 108),(R u56 Z2875 56),Z4014⟩,⟨Z1038,(R u57 Z2076 57),(R (R (R Z3316 u96 96) u120 120) u124 124),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4153,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1103 85),(R u44 Z2174 44),Z3500⟩,⟨(R Z349 u69 69),(R (R Z1363 u28 28) u59 59),Z2412,Z3784⟩,⟨(R Z666 u69 69),Z1659,(R u60 (R u56 Z2665 56) 60),Z3953⟩,⟨Z920,(R u101 Z1932 101),(R u121 Z2944 121),Z4040⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1156 85),(R u101 Z2304 101),Z3568⟩,⟨(R u65 Z450 65),(R u21 Z1462 21),(R Z2459 u64 64),Z3858⟩,⟨Z747,(R u100 Z1752 100),(R u56 Z2764 56),Z3973⟩,⟨Z946,(R u37 Z1972 37),(R u121 Z3138 121),Z4060⟩⟩,⟨⟨(R u65 Z118 65),(R u56 (R u32 Z1197 32) 56),Z2356,Z3632⟩,⟨(R u76 Z500 76),(R u32 (R u30 Z1516 30) 32),(R Z2565 u58 58),Z3882⟩,⟨(R u32 Z797 32),(R u100 Z1800 100),(R u56 Z2813 56),Z3997⟩,⟨Z988,(R u56 Z2031 56),(R (R Z3236 u59 59) u64 64),Z4099⟩⟩,⟨⟨(R u76 Z181 76),(R u121 Z1274 121),Z2379,Z3719⟩,⟨(R u76 Z608 76),Z1569,Z2627,Z3910⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1889 101),(R (R u56 Z2885 56) u64 64),Z4018⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2102 121),Z3322,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4161,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1109 85),(R Z2196 u59 59),Z3510⟩,⟨Z371,Z1372,Z2416,Z3816⟩,⟨Z671,(R u37 (R u1 Z1678 1) 37),(R u100 Z2689 100),Z3959⟩,⟨Z924,(R u101 Z1937 101),(R u121 Z2979 121),Z4044⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1166 85),(R u101 Z2320 101),Z3575⟩,⟨Z478,(R u85 Z1493 85),Z2476,Z3862⟩,⟨(R Z772 u75 75),Z1757,(R u56 Z2768 56),Z3980⟩,⟨Z962,(R u101 Z1988 101),(R (R Z3179 u58 58) u64 64),Z4082⟩⟩,⟨⟨(R Z139 u75 75),(R u56 (R u32 Z1202 32) 56),Z2362,Z3649⟩,⟨Z504,(R u30 Z1525 30),Z2588,Z3896⟩,⟨(R u76 Z808 76),Z1810,Z2824,Z4001⟩,⟨(R Z1010 u28 28),Z2046,Z3257,Z4114⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1288,Z2386,Z3742⟩,⟨(R (R u76 (R Z615 u75 75) 76) u108 108),Z1591,(R Z2645 u123 123),Z3917⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1895 101),(R u57 Z2927 57),Z4024⟩,⟨(R u85 Z1065 85),(R u44 Z2128 44),Z3333,Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1131 21),(R (R (R Z2221 u75 75) u108 108) u123 123),Z3519⟩,⟨Z401,(R (R Z1393 u75 75) u123 123),Z2421,Z3827⟩,⟨Z704,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2716 21) 37),Z3963⟩,⟨Z930,(R u101 Z1941 101),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64),Z4051⟩⟩,⟨⟨Z87,(R u85 Z1170 85),Z2332,Z3602⟩,⟨(R u76 Z489 76),(R u32 (R u30 Z1504 30) 32),(R Z2486 u108 108),Z3868⟩,⟨Z777,Z1782,Z2797,Z3984⟩,⟨Z970,(R u101 Z1998 101),(R Z3207 u94 94),Z4086⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u57 Z1239 57),Z2368,Z3668⟩,⟨Z528,(R u32 Z1557 32),Z2592,Z3900⟩,⟨(R u76 Z816 76),(R u100 Z1854 100),(R Z2853 u120 120),Z4006⟩,⟨(R Z1015 u28 28),(R u100 Z2055 100),(R Z3263 u123 123),Z4118⟩⟩,⟨⟨Z291,Z1328,Z2398,Z3762⟩,⟨Z645,Z1598,(R u60 Z2649 60),Z3943⟩,⟨Z897,(R u101 (R Z1904 u69 69) 101),(R u121 Z2932 121),Z4028⟩,⟨(R u85 Z1073 85),Z2161,Z3359,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4148,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u30 (R u21 Z1081 21) 30),Z2168,Z3473⟩,⟨Z331,(R Z1339 u94 94),Z2404,Z3780⟩,⟨Z657,(R u32 (R u30 Z1609 30) 32),(R u60 (R u56 Z2658 56) 60),Z3950⟩,⟨Z904,(R u37 Z1910 37),(R u121 Z2941 121),Z4036⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1143 21),Z2276,Z3540⟩,⟨(R u65 Z437 65),(R (R Z1442 u96 96) u124 124),Z2428,Z3833⟩,⟨(R Z723 u94 94),(R u100 Z1749 100),(R u101 (R u85 Z2745 85) 101),Z3970⟩,⟨Z943,(R u37 Z1961 37),(R u57 Z3118 57),Z4057⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1190 32),Z2348,Z3617⟩,⟨(R u76 Z497 76),(R u32 (R u30 Z1513 30) 32),Z2541,Z3877⟩,⟨(R u32 Z787 32),(R u100 Z1797 100),Z2806,Z3992⟩,⟨Z982,(R u56 Z2021 56),(R (R Z3232 u59 59) u64 64),Z4092⟩⟩,⟨⟨(R u100 Z177 100),(R u121 Z1265 121),Z2373,Z3708⟩,⟨(R u76 Z602 76),(R u32 Z1562 32),(R Z2618 u59 59),Z3907⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u100 Z1869 100) u108 108),(R (R u56 Z2880 56) u64 64),Z4015⟩,⟨Z1039,(R u121 Z2093 121),Z3317,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4158,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1105 85),(R u44 Z2175 44),Z3501⟩,⟨(R Z350 u69 69),(R (R Z1364 u28 28) u59 59),Z2413,Z3786⟩,⟨(R Z668 u69 69),(R u37 (R u1 Z1666 1) 37),(R u100 Z2676 100),Z3954⟩,⟨Z921,(R u101 Z1933 101),(R (R u121 Z2945 121) u123 123),Z4041⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1157 85),(R u101 Z2311 101),Z3570⟩,⟨(R Z455 u75 75),(R u85 Z1487 85),Z2465,Z3859⟩,⟨Z759,(R u100 Z1753 100),(R u56 Z2765 56),Z3974⟩,⟨Z954,(R u101 Z1985 101),(R u121 Z3143 121),Z4063⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1199 32),Z2358,Z3641⟩,⟨(R u76 Z501 76),(R u30 Z1517 30),(R Z2567 u58 58),Z3883⟩,⟨(R Z799 u12 12),(R u100 Z1801 100),(R u56 Z2814 56),Z3998⟩,⟨Z989,(R Z2033 u36 36),(R Z3237 u59 59),Z4100⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u121 Z1277 121),Z2380,Z3722⟩,⟨(R u76 (R Z612 u75 75) 76),Z1570,(R Z2641 u123 123),Z3911⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1890 101),(R u57 Z2923 57),Z4020⟩,⟨(R u85 Z1060 85),(R u121 Z2106 121),Z3323,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4167,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1112 85),(R (R Z2217 u108 108) u123 123),Z3512⟩,⟨Z374,(R (R Z1390 u75 75) u123 123),Z2417,Z3823⟩,⟨(R u30 Z674 30),(R u101 (R u65 Z1692 65) 101),(R (R Z2695 u120 120) u124 124),Z3960⟩,⟨Z925,(R u101 Z1938 101),(R u121 Z2980 121),Z4045⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1167 85),(R u101 Z2322 101),Z3577⟩,⟨Z479,(R Z1496 u94 94),(R Z2482 u108 108),Z3863⟩,⟨(R Z773 u75 75),Z1758,Z2770,Z3981⟩,⟨Z967,(R u101 Z1995 101),Z3198,Z4083⟩⟩,⟨⟨Z141,Z1220,Z2365,Z3651⟩,⟨Z505,Z1553,Z2589,Z3897⟩,⟨(R u76 Z810 76),Z1811,Z2832,Z4002⟩,⟨(R Z1011 u28 28),(R u100 Z2048 100),(R Z3258 u123 123),Z4115⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u30 Z1293 30),Z2392,Z3756⟩,⟨(R (R u76 (R Z616 u75 75) 76) u108 108),Z1592,(R Z2646 u123 123),Z3940⟩,⟨Z883,(R u101 Z1896 101),(R u57 Z2928 57),Z4025⟩,⟨(R u85 Z1066 85),(R Z2142 u58 58),Z3337,Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1133 21),(R (R Z2222 u75 75) u123 123),Z3521⟩,⟨Z403,Z1422,Z2424,Z3828⟩,⟨Z715,Z1712,(R u37 (R u21 Z2719 21) 37),Z3964⟩,⟨Z932,Z1957,Z3105,Z4052⟩⟩,⟨⟨Z88,(R u85 Z1171 85),Z2335,Z3613⟩,⟨Z491,(R u30 Z1507 30),(R Z2487 u108 108),Z3873⟩,⟨(R u32 Z780 32),Z1785,Z2798,Z3985⟩,⟨Z971,(R u101 Z1999 101),(R Z3208 u94 94),Z4087⟩⟩,⟨⟨(R u76 Z172 76),(R u57 Z1242 57),Z2369,Z3670⟩,⟨Z529,(R u32 Z1558 32),Z2593,Z3901⟩,⟨Z818,(R (R u100 Z1865 100) u108 108),(R Z2855 u120 120),Z4007⟩,⟨Z1019,(R Z2061 u120 120),Z3293,Z4119⟩⟩,⟨⟨Z293,(R Z1335 u94 94),Z2399,Z3763⟩,⟨Z647,(R Z1600 u96 96),Z2651,Z3944⟩,⟨Z898,Z1905,(R u121 Z2933 121),Z4029⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2164 u108 108),Z3388,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4149,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1083 21),(R Z2169 u108 108),Z3488⟩,⟨Z335,(R Z1340 u94 94),Z2409,Z3782⟩,⟨Z663,(R u32 (R u30 Z1620 30) 32),(R u56 Z2660 56),Z3951⟩,⟨Z906,(R u37 Z1911 37),(R u121 Z2942 121),Z4037⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1144 21),(R u37 Z2278 37),Z3563⟩,⟨(R u65 Z441 65),(R u30 (R u21 Z1449 21) 30),Z2432,Z3835⟩,⟨Z724,(R u100 Z1750 100),(R u101 (R u85 Z2746 85) 101),Z3971⟩,⟨Z944,(R u37 Z1969 37),(R u121 Z3132 121),Z4058⟩⟩,⟨⟨(R u65 Z115 65),(R u56 (R u32 Z1191 32) 56),Z2349,Z3619⟩,⟨(R u76 Z498 76),(R u32 (R u30 Z1514 30) 32),(R Z2562 u58 58),Z3880⟩,⟨(R u32 Z791 32),(R u100 Z1798 100),(R u56 Z2811 56),Z3995⟩,⟨Z983,(R u56 Z2025 56),(R (R Z3233 u59 59) u64 64),Z4093⟩⟩,⟨⟨(R u76 Z178 76),(R u121 Z1268 121),Z2374,Z3713⟩,⟨(R u76 Z603 76),(R u32 Z1563 32),(R Z2619 u59 59),Z3908⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u100 Z1870 100) u108 108),(R (R u56 Z2881 56) u64 64),Z4016⟩,⟨Z1040,(R u121 Z2096 121),Z3318,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4159,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1106 85),(R u44 Z2177 44),Z3508⟩,⟨(R Z352 u69 69),(R (R Z1365 u28 28) u59 59),Z2414,Z3787⟩,⟨(R Z669 u69 69),(R u37 (R u1 Z1672 1) 37),Z2677,Z3955⟩,⟨Z922,(R u101 Z1934 101),(R u121 Z2977 121),Z4042⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1158 85),(R u101 Z2313 101),Z3572⟩,⟨Z459,(R u85 Z1488 85),Z2469,Z3860⟩,⟨Z760,(R u100 Z1754 100),(R u56 Z2766 56),Z3976⟩,⟨Z957,(R u101 Z1986 101),Z3158,Z4064⟩⟩,⟨⟨(R u65 Z127 65),(R u56 (R u32 Z1200 32) 56),Z2359,Z3644⟩,⟨Z502,(R u30 Z1519 30),Z2580,Z3884⟩,⟨(R u76 Z804 76),Z1808,(R u56 Z2815 56),Z3999⟩,⟨Z990,(R u100 Z2042 100),Z3247,Z4101⟩⟩,⟨⟨(R u100 Z183 100),(R u121 Z1280 121),Z2382,Z3724⟩,⟨(R (R u76 (R Z613 u75 75) 76) u108 108),Z1571,(R Z2642 u123 123),Z3913⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1891 101),(R u57 Z2924 57),Z4021⟩,⟨(R u85 Z1062 85),Z2112,Z3325,Z4132⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1129,(R (R (R Z2219 u75 75) u108 108) u123 123),Z3515⟩,⟨Z388,(R (R Z1391 u75 75) u123 123),Z2418,Z3825⟩,⟨(R u30 Z683 30),(R u101 (R u65 Z1698 65) 101),Z2700,Z3961⟩,⟨Z927,(R u101 Z1939 101),(R u121 Z2981 121),Z4048⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1168 85),Z2325,Z3578⟩,⟨(R u76 Z486 76),(R u32 (R u30 Z1501 30) 32),(R Z2483 u108 108),Z3864⟩,⟨(R Z775 u75 75),Z1763,Z2778,Z3982⟩,⟨Z968,(R u101 Z1996 101),Z3205,Z4084⟩⟩,⟨⟨Z147,(R (R Z1232 u96 96) u120 120),Z2366,Z3661⟩,⟨Z510,(R u32 Z1554 32),Z2590,Z3898⟩,⟨Z812,Z1817,Z2849,Z4003⟩,⟨(R Z1013 u28 28),(R u100 Z2050 100),(R Z3259 u123 123),Z4116⟩⟩,⟨⟨Z284,(R (R Z1312 u28 28) u58 58),Z2394,Z3757⟩,⟨(R (R u76 Z617 76) u108 108),Z1596,Z2647,Z3941⟩,⟨Z894,(R u101 Z1898 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4026⟩,⟨(R u85 Z1068 85),Z2150,Z3339,Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1140 21),(R u60 (R u44 Z2226 44) 60),Z3522⟩,⟨Z404,(R u76 Z1423 76),Z2425,Z3829⟩,⟨(R Z720 u94 94),Z1729,(R u37 (R u21 Z2720 21) 37),Z3965⟩,⟨Z933,Z1958,(R u57 Z3106 57),Z4054⟩⟩,⟨⟨(R u1 Z91 1),Z1182,Z2339,Z3614⟩,⟨Z492,(R u30 Z1510 30),(R u57 Z2490 57),Z3874⟩,⟨Z781,(R Z1787 u36 36),Z2799,Z3986⟩,⟨Z972,(R u101 Z2000 101),(R Z3209 u94 94),Z4088⟩⟩,⟨⟨(R u100 Z174 100),(R u57 Z1245 57),Z2370,Z3689⟩,⟨Z531,(R u32 Z1559 32),Z2594,Z3902⟩,⟨(R u76 Z821 76),(R (R u100 Z1866 100) u108 108),(R Z2856 u120 120),Z4008⟩,⟨Z1024,Z2064,(R (R (R Z3312 u96 96) u120 120) u124 124),Z4122⟩⟩,⟨⟨(R Z296 u69 69),(R Z1336 u94 94),Z2400,Z3774⟩,⟨Z648,(R Z1601 u96 96),(R u60 (R u56 Z2652 56) 60),Z3945⟩,⟨Z899,(R u37 Z1906 37),(R u121 Z2934 121),Z4032⟩,⟨(R u21 Z1077 21),(R Z2165 u108 108),Z3399,Z4143⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
