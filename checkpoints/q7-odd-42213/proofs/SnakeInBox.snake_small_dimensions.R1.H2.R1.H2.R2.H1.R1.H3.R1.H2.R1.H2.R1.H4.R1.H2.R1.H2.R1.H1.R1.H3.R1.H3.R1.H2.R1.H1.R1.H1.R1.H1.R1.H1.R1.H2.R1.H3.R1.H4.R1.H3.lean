import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2609619 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1376296) (lf 57349) (lf 57349)) (lf 11879686285) (lf 1080987069898670224) (lf 1007699)) (node (lf 13758472325) (lf 837769598330101906) (lf 6376087635) (lf 139105067180253)) (node (lf 47832446984211) (lf 139100906021045) (lf 17114587343) (lf 3211535)) (node (lf 12148088997) (lf 1695949) (lf 1941613) (lf 3195211))) (node (node (node (lf 2508919334607006007301) (lf 138550545711156) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 4228243471) (lf 51132995624981) (lf 2056403)) (node (lf 2951695242168969035784) (lf 34088551858214) (lf 68725987057749) (lf 69826371108926)) (node (lf 14429905047) (lf 1432213954964668462) (lf 1153045214564909264) (lf 3277089)) (node (lf 10847144912193109426215) (lf 14027432077) (lf 1957999) (lf 3293533))) (node (node (node (lf 4764917767) (lf 2064508) (lf 4764917767) (lf 4764917767)) (lf 62125695688721) (lf 52232641470487) (lf 16712130775)) (node (lf 12013723795) (lf 1482905) (lf 16980386013) (lf 141304358969569)) (node (lf 155037179789339) (lf 1564849) (lf 61029808365639) (lf 3195179)) (node (lf 57727112241189) (lf 6375989263) (lf 140203907735727) (lf 3342701))) (node (node (node (lf 22541666230281) (lf 131956428636256) (lf 22541666230281) (lf 22541666230281)) (lf 16174686381) (lf 123709622509781) (lf 17114833147)) (node (lf 12147925139) (lf 12819341499) (lf 12913288357382577635406) (lf 3162371)) (node (lf 104463940632718) (lf 47834057990151) (lf 9076870068535266164902) (lf 3309887)) (node (lf 483375) (lf 53331750412305) (lf 508967238281003056) (lf 131951059927056)))) (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (lf 15906218149) (lf 6107603027) (lf 679987)) (node (lf 9731956871) (lf 29140480991253) (lf 16846135515) (lf 9445872513900345000124)) (node (lf 10256777044238822162438) (lf 1548461) (lf 53332690051105) (lf 3277077)) (node (lf 11611185285) (lf 1679437) (lf 1639371844329504812) (lf 3342667))) (node (node (node (lf 10000375941) (lf 117659958689846) (lf 10000375941) (lf 10000375941)) (lf 11879702671) (lf 46734747664404) (lf 9224480056518695862450)) (node (lf 936845489248256136) (lf 12819292327) (lf 12839492374438441861196) (lf 140204578824383)) (node (lf 18143619768341) (lf 1564855) (lf 1892579) (lf 3195173)) (node (lf 127005875314855) (lf 15906611405) (lf 69826572574799) (lf 3293535))) (node (node (node (lf 13355786375) (lf 126458065109076) (lf 13355786375) (lf 13355786375)) (lf 11215841098488869093392) (lf 47834259308566) (lf 16577781975)) (node (lf 29138736029715) (lf 1384601) (lf 16980353229) (lf 17249067233)) (node (lf 14698111123) (lf 2105521) (lf 495453140528414790) (lf 3326251)) (node (lf 468400752277372964) (lf 14966989007) (lf 131407143362735) (lf 3309935))) (node (node (node (lf 84122371432583) (lf 131956831289446) (lf 84122371432583) (lf 84122371432583)) (lf 16174686353) (lf 123709622509721) (lf 17114816699)) (node (lf 14295441557) (lf 12550824091) (lf 123710025162959) (lf 3227907)) (node (lf 122058542596238) (lf 1468220762757849094) (lf 62129454243881) (lf 3195205)) (node (lf 1532079) (lf 62128917192721) (lf 508966138500743216) (lf 100065759117336)))) (node (node (node (node (lf 1089541) (lf 100067638165556) (lf 1089541) (lf 1089541)) (lf 8707709976289488437388) (lf 12470404365078758055954) (lf 2007267)) (node (lf 13892722831) (lf 29140413874196) (lf 14967070875) (lf 2089087)) (node (lf 12282175639) (lf 16980091061) (lf 436900847076114464) (lf 3277079)) (node (lf 30239724216359) (lf 6241755205) (lf 16175177901) (lf 3162451))) (node (node (node (lf 13221666949) (lf 138550679928886) (lf 13221666949) (lf 13221666949)) (lf 16040452263) (lf 9003002018649834406084) (lf 2072821)) (node (lf 3422724115) (lf 16711606453) (lf 139103053766869) (lf 9445881521099733975230)) (node (lf 17593863946260) (lf 2089151) (lf 1099008067021586628) (lf 3326245)) (node (lf 127005338427527) (lf 1695823) (lf 69826438094895) (lf 3195235))) (node (node (node (lf 13355901063) (lf 139652204838996) (lf 13355901063) (lf 13355901063)) (lf 132503030849705) (lf 135804250415255) (lf 9445854497302812360920)) (node (lf 46730922074117) (lf 1116992775226982552) (lf 69825498701915) (lf 141304224686305)) (node (lf 14832328845) (lf 178125984538628) (lf 131407277777095) (lf 3178813)) (node (lf 11342766245) (lf 16040714439) (lf 1144046262788145326) (lf 3219847))) (node (node (node (lf 756688309946753158) (lf 138554572243056) (lf 756688309946753158) (lf 756688309946753158)) (lf 3557187603) (lf 1117015867454570708) (lf 68727732019293)) (node (lf 14295670933) (lf 68723570860085) (lf 15101321423) (lf 3326211)) (node (lf 158336117121048) (lf 127007486173319) (lf 16712016103) (lf 3342661)) (node (lf 4094042157) (lf 123709085573265) (lf 132507191877809) (lf 123155503644696)))) (node (node (node (node (lf 2483134469) (lf 123157382692916) (lf 2483134469) (lf 2483134469)) (lf 7449485359) (lf 14698602707) (lf 2023651)) (node (lf 927837190414786694) (lf 1499191) (lf 53332555817045) (lf 69826438225983)) (node (lf 14429642899) (lf 69823216672815) (lf 141302345441489) (lf 3293467)) (node (lf 56627600613383) (lf 6241755149) (lf 16980484301) (lf 3178845))) (node (node (node (lf 1543577607) (lf 1835104) (lf 1543577607) (lf 1543577607)) (lf 8781505959783715618958) (lf 9003002017000365523092) (lf 2007221)) (node (lf 3025491222364862709779) (lf 12282306713) (lf 139103322218709) (lf 141304359002361)) (node (lf 972861642219094152) (lf 12819292335) (lf 1099008066618687652) (lf 3260711)) (node (lf 1035927981531652230) (lf 6375989319) (lf 140203907735783) (lf 3178861))) (node (node (node (lf 13745036271623) (lf 136353804124246) (lf 13745036271623) (lf 13745036271623)) (lf 11879686313) (lf 9076798002144061571222) (lf 8389615675)) (node (lf 10182981044251920580612) (lf 8254890043) (lf 69825364451415) (lf 17249018097)) (node (lf 120958896783500) (lf 14295801989) (lf 9076870068535266394310) (lf 3162431)) (node (lf 15637815465) (lf 16040714383) (lf 62129856946225) (lf 1179664))) (node (node (lf 9731940485) (lf 12148170899) (lf 1117015867454554264) (lf 68727664902204)) (node (lf 47830433718291) (lf 1423205656064065580) (lf 17114587355) (lf 3326217)) (node (lf 29139809902597) (lf 647245) (lf 136904835915945) (lf 3260743)) (node (lf 7315234853) (lf 132505178579089) (lf 9445818464107209818288) (lf 138548666662936))))) (node (node (node (node (node (lf 155653) (lf 116559507521576) (lf 155653) (lf 155653)) (lf 15906250925) (lf 1080987069898653840) (lf 1007667)) (node (lf 918828891648401540) (lf 1482805) (lf 8255168603) (lf 139105067180221)) (node (lf 47832446984199) (lf 16980091067) (lf 9371954918371161194702) (lf 3244303)) (node (lf 11342749829) (lf 1794253) (lf 68727060930637) (lf 3244363))) (node (node (node (lf 9463472261) (lf 139650057355316) (lf 9463472261) (lf 9463472261)) (lf 7449600047) (lf 51132995510293) (lf 2056371)) (node (lf 97316511015053) (lf 34088551858198) (lf 68725987057741) (lf 572024230268092478)) (node (lf 118209782145159) (lf 11732696719070832541742) (lf 1153045214430691536) (lf 3293473)) (node (lf 10847144907794660253702) (lf 14832738501) (lf 69826572574823) (lf 3342685))) (node (node (node (lf 4765048839) (lf 2080894) (lf 4765048839) (lf 4765048839)) (lf 26941055115281) (lf 52232641372183) (lf 17114783975)) (node (lf 12013756563) (lf 2039989) (lf 139103053717709) (lf 17249067257)) (node (lf 1269907) (lf 2105535) (lf 61029808365607) (lf 3244331)) (node (lf 57727649128487) (lf 7449731087) (lf 132507191861423) (lf 3211631))) (node (node (node (lf 9739988966106397196292) (lf 136354475212896) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11879653521) (lf 136903762043093) (lf 16980599003)) (node (lf 14295408787) (lf 12685107379) (lf 123710025195735) (lf 3187075)) (node (lf 122056126677134) (lf 56630151012359) (lf 9076870067985174806694) (lf 3326271)) (node (lf 163831125229612) (lf 62127843434513) (lf 4169459615997977296944) (lf 139647641436176)))) (node (node (node (node (lf 1204357) (lf 131952670539816) (lf 1204357) (lf 1204357)) (lf 12684992653) (lf 5704933395) (lf 67076786634802)) (node (lf 96216999387271) (lf 33538661720085) (lf 14832853147) (lf 9445872513899808129212)) (node (lf 10268893331) (lf 16980091053) (lf 53332689952801) (lf 3326229)) (node (lf 12148056197) (lf 5436448837) (lf 1639378441399271468) (lf 3178833))) (node (node (node (lf 11074117765) (lf 123157516910646) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 50583239688212) (lf 16980582645)) (node (lf 936845489248239752) (lf 16577388711) (lf 12839492372788973043788) (lf 140203773386943)) (node (lf 13745439023113) (lf 17114325175) (lf 15906709701) (lf 3227941)) (node (lf 127004935774343) (lf 14832738445) (lf 69826572574767) (lf 3318163))) (node (node (node (lf 11208351879) (lf 131955623329876) (lf 11208351879) (lf 11208351879)) (lf 11216124826914795126824) (lf 51682885550102) (lf 16577781943)) (node (lf 46730922074131) (lf 2039977) (lf 9298167940976811344076) (lf 141304224751857)) (node (lf 14698373275) (lf 140750240579760) (lf 495453140528414758) (lf 3178801)) (node (lf 468396903785332744) (lf 16040730831) (lf 140203773255855) (lf 3342703))) (node (node (node (lf 92918464454791) (lf 136354877866086) (lf 92918464454791) (lf 92918464454791)) (lf 1466419) (lf 136904298930389) (lf 16846119099)) (node (lf 117108257235077) (lf 16845856923) (lf 140202833862871) (lf 3252619)) (node (lf 999903581216882830) (lf 1468229558850871302) (lf 66527500754985) (lf 3227973)) (node (lf 12483674284) (lf 12396716473473078771788) (lf 132507192107185) (lf 1245208)))) (node (node (node (node (lf 1409359877) (lf 1474612) (lf 1409359877) (lf 1409359877)) (lf 1433647) (lf 14430150867) (lf 2007251)) (node (lf 11745222791) (lf 32988905898004) (lf 16846119067) (lf 69827243663455)) (node (lf 14429659287) (lf 16980091053) (lf 53332622934048) (lf 3326231)) (node (lf 56628003282983) (lf 7315497029) (lf 139104396091597) (lf 3227987))) (node (node (node (lf 13221798021) (lf 139650191573046) (lf 13221798021) (lf 13221798021)) (lf 12819226767) (lf 8117540287063797563540) (lf 16980549845)) (node (lf 1812127763) (lf 1499305) (lf 14832853205) (lf 9445881521099197104318)) (node (lf 13745371906056) (lf 12819325111) (lf 1099008067021586596) (lf 3162407)) (node (lf 127005875298439) (lf 5436465223) (lf 13503521126143398363182) (lf 3228003))) (node (node (node (lf 13356032135) (lf 123159664394326) (lf 13356032135) (lf 13356032135)) (lf 11879702673) (lf 118211661586583) (lf 2056315)) (node (lf 46732801155093) (lf 1531963) (lf 53332690001999) (lf 17249050865)) (node (lf 103364428988556) (lf 14295867589) (lf 128108608413863) (lf 3244349)) (node (lf 11879653543) (lf 13893165199) (lf 1144045712428351662) (lf 3342715))) (node (node (node (lf 756688309946753156) (lf 139654083887216) (lf 756688309946753156) (lf 756688309946753156)) (lf 3959873587) (lf 1008925627905638552) (lf 68727731888189)) (node (lf 7822230218758660702340) (lf 68723570810925) (lf 17114603743) (lf 3350935)) (node (lf 158336117121040) (lf 127008023044231) (lf 15638257833) (lf 3162439)) (node (lf 7315267629) (lf 132505178595473) (lf 9445818464107210014928) (lf 126454038577176)))) (node (node (node (node (lf 2483200005) (lf 126455917625396) (lf 2483200005) (lf 2483200005)) (lf 4228243495) (lf 14430134419) (lf 2023635)) (node (lf 2951623176328392572936) (lf 34638307680295) (lf 68725987057755) (lf 69827176546398)) (node (lf 118209782145171) (lf 1432179320012849198) (lf 1013431976714764496) (lf 3326235)) (node (lf 30239724199943) (lf 14027432133) (lf 16980484269) (lf 3195229))) (node (node (node (lf 2617319431) (lf 1884262) (lf 2617319431) (lf 2617319431)) (lf 1450033) (lf 9003002018649834291348) (lf 16443416757)) (node (lf 10134659219) (lf 16711606441) (lf 15101305045) (lf 141304359002353)) (node (lf 1269787) (lf 140200551833775) (lf 1099008067021340836) (lf 3309863)) (node (lf 1384489) (lf 7449731143) (lf 132507192058063) (lf 3244397))) (node (node (node (lf 22541129293831) (lf 138552827412566) (lf 22541129293831) (lf 22541129293831)) (lf 97318390276241) (lf 9076770979996205891734) (lf 8523833435)) (node (lf 10182981059645083369476) (lf 4228341787) (lf 69825364418639) (lf 17249018081)) (node (lf 120958896734348) (lf 116561924366468) (lf 9076870068535266394278) (lf 3211583)) (node (lf 8560081976655523119240) (lf 8781650092566125265038) (lf 62129856716849) (lf 116557896908816))) (node (node (lf 11611021453) (lf 12550856883) (lf 6376104027) (lf 68727664771132)) (node (lf 30238247673863) (lf 12685107381) (lf 140202699579599) (lf 3178765)) (node (lf 1315075283132653572) (lf 745549) (lf 16712081641) (lf 3293511)) (node (lf 4094009357) (lf 132506252353681) (lf 9445818464106941382832) (lf 139648178307096))))) (node (node (node (node (node (lf 155655) (lf 117659019165736) (lf 155655) (lf 155655)) (lf 12684992677) (lf 1728595) (lf 811091)) (node (lf 1216014783430656015) (lf 33538661834789) (lf 4501428942933745877018) (lf 9445872513900345131228)) (node (lf 10256632912558071889926) (lf 1548469) (lf 1843297) (lf 3293455)) (node (lf 99517413499013) (lf 1794255) (lf 68727060930605) (lf 3260747))) (node (node (node (lf 10000343173) (lf 1490998) (lf 10000343173) (lf 10000343173)) (lf 4058562945784431820814) (lf 50583239802948) (lf 1859763)) (node (lf 792713258540826760) (lf 30239925518358) (lf 68725718556749) (lf 141304358887647)) (node (lf 7896026202252887867526) (lf 1564859) (lf 1859683) (lf 3326241)) (node (lf 10847144912193109417990) (lf 15906480325) (lf 62129856897103) (lf 3211615))) (node (node (node (lf 2582715319200744800263) (lf 117661971955796) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 62125695672361) (lf 51682885648454) (lf 17114783959)) (node (lf 7748434236364146507923) (lf 12148088985) (lf 14832804045) (lf 141304358904033)) (node (lf 1532059) (lf 1548465) (lf 56631493189671) (lf 3260715)) (node (lf 26940786647049) (lf 4058707078566841466894) (lf 140203773452495) (lf 3244399))) (node (node (node (lf 9740061023700435124228) (lf 138553498501216) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16174686377) (lf 119311441764505) (lf 16980598971)) (node (lf 117110136283283) (lf 12685107355) (lf 140202833862875) (lf 3195139)) (node (lf 122058542629014) (lf 56630687883271) (lf 1908841) (lf 3350935)) (node (lf 1433773) (lf 62128917192781) (lf 508967238280806448) (lf 92369177608216)))) (node (node (node (node (lf 1204359) (lf 138549740404776) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 6107619411) (lf 2023669)) (node (lf 113809185431687) (lf 32988906012708) (lf 14967070931) (lf 9335178535360133824700)) (node (lf 118207768879251) (lf 2072765) (lf 53332555735073) (lf 3211543)) (node (lf 810742502202318980) (lf 6241787981) (lf 16980517101) (lf 3211601))) (node (node (node (lf 13221601413) (lf 126456051843126) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 119311307530437) (lf 2040053)) (node (lf 1204243) (lf 9076653868811560468630) (lf 139103322218715) (lf 9445881521099734106334)) (node (lf 18143619768329) (lf 1564847) (lf 15637979301) (lf 3260709)) (node (lf 100617059360903) (lf 15906480269) (lf 69826438291535) (lf 3342687))) (node (node (node (lf 13355835527) (lf 136353669906516) (lf 13355835527) (lf 13355835527)) (lf 11216124826914795126800) (lf 122610110881991) (lf 16577650871)) (node (lf 46732801122323) (lf 2039961) (lf 1826911) (lf 141304224751841)) (node (lf 10403094669) (lf 1613893) (lf 468430992672604198) (lf 3211569)) (node (lf 468400752277372936) (lf 14027448463) (lf 1144046262788341934) (lf 3252619))) (node (node (node (lf 92918464454789) (lf 138553901154406) (lf 92918464454789) (lf 92918464454789)) (lf 3691421747) (lf 123709622493337) (lf 1144052860663316666)) (node (lf 12147925125) (lf 9224227824150620029082) (lf 15101321431) (lf 3260675)) (node (lf 53328528744465) (lf 127008023109831) (lf 66528037642281) (lf 3260741)) (node (lf 1417261) (lf 12396644407632502292496) (lf 132507192074449) (lf 116558433779736)))) (node (node (node (node (lf 2483101701) (lf 116560312827956) (lf 2483101701) (lf 2483101701)) (lf 3288719399) (lf 14698586323) (lf 2007219)) (node (lf 13892706439) (lf 12685058213) (lf 9224371956933029675162) (lf 69827243663423)) (node (lf 118207768879239) (lf 1564735) (lf 53332622835744) (lf 3244315)) (node (lf 30239321546759) (lf 5167947789) (lf 139104396091565) (lf 3277139))) (node (node (node (lf 7231862348606289805445) (lf 1736788) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040583343) (lf 9003002018649834406036) (lf 16980549813)) (node (lf 3422740499) (lf 1499289) (lf 16980353243) (lf 9445881518900173848766)) (node (lf 17593863946248) (lf 140200551866551) (lf 1062977070576468132) (lf 3211559)) (node (lf 819750800968704134) (lf 6376005711) (lf 13503584177088541343790) (lf 3309923))) (node (node (node (lf 7305658333200028598407) (lf 126458199326806) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16174686383) (lf 9076798002144061571270) (lf 8523849851)) (node (lf 46732801122309) (lf 4228358203) (lf 69825498701911) (lf 17249050849)) (node (lf 120956615032972) (lf 117111747289221) (lf 127008828350631) (lf 3277117)) (node (lf 11342766217) (lf 16040845519) (lf 1974385) (lf 98965710602256))) (node (node (node (lf 1155085) (lf 139654620758136) (lf 1155085) (lf 1155085)) (lf 3691405331) (lf 1117012018962530456) (lf 68726792364093)) (node (lf 1237015) (lf 1423171021246464044) (lf 140202699612375) (lf 3178761)) (node (lf 1351717) (lf 117661570228358) (lf 136905372803303) (lf 3211591)) (node (lf 4094009381) (lf 132506252353741) (lf 9445818464107210014896) (lf 131951596797976)))) (node (node (node (node (lf 4630683653) (lf 131953475846196) (lf 4630683653) (lf 4630683653)) (lf 3154436111) (lf 981902380739747986) (lf 2023603)) (node (lf 2951695233922430500872) (lf 30239992635415) (lf 68725718605909) (lf 69827176546366)) (node (lf 12282159239) (lf 1432213954964701238) (lf 1153045214564942040) (lf 3178785)) (node (lf 56628540203047) (lf 14832771277) (lf 15906480301) (lf 3244381))) (node (node (node (lf 4764803079) (lf 1966192) (lf 4764803079) (lf 4764803079)) (lf 26941189333009) (lf 1761367) (lf 17114800375)) (node (lf 12013707411) (lf 16711606425) (lf 139103322218701) (lf 141304359002337)) (node (lf 155035032051730) (lf 17114325175) (lf 1892455) (lf 3326247)) (node (lf 26940786663461) (lf 5302181903) (lf 132507192058031) (lf 3260781))) (node (node (node (lf 22541666164743) (lf 139652339056726) (lf 22541666164743) (lf 22541666164743)) (lf 132503030833321) (lf 9076798002144061472918) (lf 8523833403)) (node (lf 10268876947) (lf 8254906427) (lf 12913153249393756520526) (lf 17248952545)) (node (lf 10403111055) (lf 1630279) (lf 8781695141208057757862) (lf 3244351)) (node (lf 385069) (lf 1712209) (lf 62129722499121) (lf 117657408552976))) (node (node (lf 13758505101) (lf 12282388627) (lf 6241869907) (lf 563017030879117372)) (node (lf 47830433718279) (lf 1548475) (lf 14967038159) (lf 3244301)) (node (lf 1315079681447600132) (lf 745551) (lf 16175145129) (lf 3342663)) (node (lf 7315365933) (lf 1080987069898670284) (lf 9445818463007429755056) (lf 98967321215016))))) (node (node (node (node (node (lf 141838207991812) (lf 123156577386536) (lf 141838207991812) (lf 141838207991812)) (lf 11611185293) (lf 5839167571) (lf 811059)) (node (lf 1216014783430647814) (lf 33538661834773) (lf 14967087323) (lf 9445872513900345131196)) (node (lf 10256777027746147745798) (lf 16980091061) (lf 53332690051153) (lf 3178773)) (node (lf 12148121765) (lf 14631420108) (lf 62129722466349) (lf 3293515))) (node (node (node (lf 13221568645) (lf 116560447045686) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 50583239802900) (lf 1728691)) (node (lf 936845489248256140) (lf 34088551759894) (lf 12839366271999406669900) (lf 141304358887615)) (node (lf 1253401) (lf 17114325179) (lf 23757373539) (lf 3178789)) (node (lf 127005338443943) (lf 13758931085) (lf 62129856897071) (lf 3277151))) (node (node (node (lf 11208302727) (lf 123159530176596) (lf 11208302727) (lf 11208302727)) (lf 62125695639569) (lf 51682885648406) (lf 17114783927)) (node (lf 1220629) (lf 16711590057) (lf 16980353237) (lf 17249067249)) (node (lf 1794203) (lf 2105533) (lf 61029808136231) (lf 3309867)) (node (lf 216195324652584968) (lf 14027448519) (lf 140203773452463) (lf 3285391))) (node (node (node (lf 9740061028098481635332) (lf 139653010145376) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 132503030800529) (lf 136904298930391) (lf 17114816731)) (node (lf 10268876933) (lf 12819325107) (lf 15101321435) (lf 3219847)) (node (lf 122058542629006) (lf 1468229559387799623) (lf 66528037642343) (lf 3178821)) (node (lf 1532077) (lf 53331750395921) (lf 508967238012370992) (lf 98966247473176)))) (node (node (node (node (lf 9798992004) (lf 139649252048936) (lf 9798992004) (lf 9798992004)) (lf 15906218125) (lf 5839151123) (lf 2056437)) (node (lf 11745239183) (lf 32988906012692) (lf 16846151899) (lf 9445872510601273245884)) (node (lf 10268893319) (lf 12685058221) (lf 53332622934096) (lf 3227927)) (node (lf 1368103) (lf 7315529805) (lf 16175177933) (lf 3342673))) (node (node (node (lf 11074183301) (lf 131953610063926) (lf 11074183301) (lf 11074183301)) (lf 11745419407) (lf 121510599237829) (lf 16712114389)) (node (lf 1543675923) (lf 1499317) (lf 15101305051) (lf 9445881521099734106302)) (node (lf 18143619751945) (lf 17114325167) (lf 15906414757) (lf 3309861)) (node (lf 127005875364007) (lf 8707854109071898083468) (lf 69826438291503) (lf 3162467))) (node (node (node (lf 11208417415) (lf 138552693194836) (lf 11208417415) (lf 11208417415)) (lf 11879702697) (lf 119311441649815) (lf 2039929)) (node (lf 29138736029701) (lf 16711491737) (lf 53332690034775) (lf 17249050873)) (node (lf 12684845197) (lf 46734412128261) (lf 495453140528185382) (lf 3244337)) (node (lf 468400752277356552) (lf 14966972615) (lf 1080995317645164718) (lf 3187075))) (node (node (node (lf 756688309476966532) (lf 139653412798566) (lf 756688309476966532) (lf 756688309476966532)) (lf 3959857203) (lf 136904298930329) (lf 2072701)) (node (lf 14295408773) (lf 1548349) (lf 140202833862863) (lf 3293443)) (node (lf 158331889188880) (lf 118211393151111) (lf 16175145191) (lf 3293509)) (node (lf 3288703013) (lf 132506252353743) (lf 132507192074417) (lf 117657945423896)))) (node (node (node (node (lf 4630585349) (lf 117659824472116) (lf 4630585349) (lf 4630585349)) (lf 4228259887) (lf 14295916691) (lf 2056439)) (node (lf 13892968591) (lf 9002857884217955877012) (lf 1810525) (lf 69827243532351)) (node (lf 12282159251) (lf 69823216705591) (lf 53332488618016) (lf 3277083)) (node (lf 56628540153895) (lf 7315628109) (lf 132507057627309) (lf 3293523))) (node (node (node (lf 1105927) (lf 1753174) (lf 1105927) (lf 1105927)) (lf 16040452239) (lf 9002984002601856041108) (lf 2007253)) (node (lf 5570224147) (lf 2039991) (lf 123709890928845) (lf 9408965512754617893054)) (node (lf 17593863929864) (lf 17114325179) (lf 1099005867595432100) (lf 3227943)) (node (lf 1035923583082487942) (lf 7449747535) (lf 13503584176538181550126) (lf 3342691))) (node (node (node (lf 1122313) (lf 131955757547606) (lf 1122313) (lf 1122313)) (lf 132503030849681) (lf 8191327264458147414166) (lf 8389615707)) (node (lf 10182836929063844724740) (lf 4094124083) (lf 69825498701903) (lf 141303956250849)) (node (lf 120958896783508) (lf 13758931077) (lf 131407143297191) (lf 3326269)) (node (lf 11879653541) (lf 14966972559) (lf 62129856946257) (lf 100065222246416))) (node (node (node (lf 1207006484530044932) (lf 139654889193596) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 12550840499) (lf 1117015867454570648) (lf 68727664902236)) (node (lf 30238247673875) (lf 1423205656064114732) (lf 14967070935) (lf 3211529)) (node (lf 29140078370853) (lf 126457663250566) (lf 132506789404841) (lf 3227975)) (node (lf 3020201997) (lf 123709085556881) (lf 8892402629997261095088) (lf 136349643374616)))) (node (node (node (node (lf 4630814725) (lf 136351522422836) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 1744981) (lf 2056419)) (node (lf 2951695242168969052172) (lf 34638307581975) (lf 53332555767885) (lf 69827176415294)) (node (lf 14429642887) (lf 1432213954964701230) (lf 1153045214564942032) (lf 3244321)) (node (lf 56628540137479) (lf 15906513101) (lf 1135039063399170220) (lf 3277149))) (node (node (node (lf 2617434119) (lf 2031736) (lf 2617434119) (lf 2617434119)) (lf 62125695688745) (lf 52232641470535) (lf 16712130791)) (node (lf 10403111059) (lf 1482921) (lf 15101305037) (lf 17249067261)) (node (lf 155037179535378) (lf 17114325167) (lf 61029942616135) (lf 3162411)) (node (lf 22542605918217) (lf 7449862223) (lf 140203907735759) (lf 3309933))) (node (node (node (lf 22541666164741) (lf 126458870415456) (lf 22541666164741) (lf 22541666164741)) (lf 11879686289) (lf 9076798001593970114710) (lf 13946306041455445753914)) (node (lf 117108257235091) (lf 4501284810151336230938) (lf 12913288357932669026382) (lf 9482770506747171700960)) (node (lf 14966546575) (lf 56630687948871) (lf 9076843046387410583718) (lf 3277119)) (node (lf 483373) (lf 62128917192783) (lf 508967238281003088) (lf 126453501706256))) (node (node (lf 11610988677) (lf 12550824083) (lf 8255152219) (lf 68726725247036)) (node (lf 47832447000599) (lf 16980091067) (lf 17114587351) (lf 3162383)) (node (lf 11611218085) (lf 181425459019852) (lf 1117024664621465768) (lf 3162443)) (node (lf 11879686309) (lf 1080978823360118928) (lf 1007715) (lf 100066832859176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21e61af84d30889 0x21ee4168567105d 0x1a7a43ec0d30261 0x101c223487f8caa) (w 0x81410381529103 0x19dc30084249107 0xcbe19781ea910b 0x180434f4327864e)) (q (w 0x22261d38082910f 0x1a2e347860f0d15 0x9b4347c0d3051d 0x191427d84549117) (w 0x14d4308853a911b 0xc640c882a08a6b 0x1c9c3a1817b03c6 0x1b8437486e30dd6))) (q (q (w 0x18942ad453b800e 0x3fc098488f8c3a 0x186c31086ac9123 0x198c2c686849127) (w 0x180c15148958c66 0x13c42738386912f 0x226e30484469133 0xc444ec0e3001d)) (q (w 0x10ca44fc431086a 0x10d2219c43b0c26 0x9b4151443b8c42 0x228e33086849143) (w 0x1162452c407084d 0x43c00748a78c8a 0x186c22e410f8216 0xaa40dc445788ae)))) (q (q (q (w 0x1f1c39c445d845a 0x18ac35c88a28e73 0x20742c688209147 0x212c2c6884e9153) (w 0x1b3c36d88649157 0xc9419681ea915b 0x198435f8688915f 0x22ce3e887809163)) (q (w 0x22c23dec7c70f79 0x111245ac3070c6a 0x18bc32848b7880e 0x22ee364851c9173) (w 0x20da45ec5670bcd 0x1ffa45fc83908d2 0x1f92460c2b50592 0x230e46087e90566))) (q (q (w 0x1114462c6010d35 0xb0415f87e4918f 0x232e33086869193 0x41a466c70d0209) (w 0x9640f548cf8e1a 0x88410e82a091a3 0x234e1368290843b 0x213246ac58d0d15)) (q (w 0x1ff246bc62b0c66 0x1e1a46cc2c10592 0x78c1bf87470f56 0xef41e188c691b7) (w 0x23761838688918f 0x1bcc3a448df8c6a 0xcc40b4474983c6 0x238e33281ea91c3))))) (q (q (q (q (w 0x10d2387c7cd0e1d 0xe1a472c4c70c66 0x23a625988e7898a 0x1a2a389c6f30e25) (w 0x10a22c9c4c90b26 0xcd40f548eb880e 0x23b625087f8866b 0x115a477c62708b5)) (q (w 0x196c34f48f189da 0x23d6331849491e7 0x10a247bc58d0be9 0x1d1c0f148f98c12) (w 0x23ee2d186a08e8f 0x237a47ec48b0a39 0x51c0b148ff8982 0x165412e85fc9203))) (q (q (w 0x238627988e09207 0xb0c0da81e90501 0x23a444f49058596 0x241e2c08532913f) (w 0x19ea484c4970cf5 0xe7c298490b8caa 0x140a486c3fd0736 0x5a40b083cf0922)) (q (w 0x19ae33586288a07 0x1f0a487c609051d 0x1f0e2d9837f1166 0x227a488c4d50889) (w 0x244e02983750826 0xa8248ac3150541 0x1984356491784da 0x246e07a81689233)))) (q (q (q (w 0x1d0c48ec7cd0dd1 0x8242cf491f800e 0x1e0a490c5310a6e 0x24761bf8007123a) (w 0x2332491c01f0395 0x1b9e00386e50dce 0xa92466c14302d5 0x9b41464925831e)) (q (w 0x24a61a68424924f 0x1252495c1470929 0x7aa496c147096a 0x1bc2497c3030626) (w 0x241c33b46f18de6 0x18a432986768de7 0x24c62c08676920f 0x124c33649338caa))) (q (q (w 0x114c48284938c52 0x14c0b38169017e 0x1b8c3b38350817f 0x24161bf877f08a7) (w 0x18a249ac6550ced 0x11cc32849378cc6 0x24ee30182a09273 0x6d4117822d02d1)) (q (w 0x24fe3168650927b 0x17d41e38597070d 0x80c2f949418bf6 0x183c32845f38bf6) (w 0x250e35a86af089a 0x251631784630ca1 0x8b415482cb0369 0x1ad2154c0531286)))))) (q (q (q (q (q (w 0xaa41ba83cf0662 0x18fc2a9855700a6 0x251e1e783748553 0x74e11381d30369) (w 0x7aa4a3c9470d69 0x3fc22549498cd2 0xd7426a88251297 0x253e13682a4929b)) (q (w 0x204c4a6883301fe 0x252e26a894a929b 0x63c15b82c31299 0x8b405f4951906e) (w 0xadc0da81e9045e 0x19444a8844d0596 0x15542a980530c7e 0xaa43f5862d0cde))) (q (q (w 0x25461f48514817f 0x1ba637586e9000d 0x14c2375c62d0de5 0x182421346f38c5a) (w 0x89c1a549538522 0xd342154955845a 0x5924abc62d0a6e 0x18409a4959828a)) (q (w 0x19ae20c866a92b7 0x16224aec3930ced 0xdfc3bf86e30f72 0x25860d381ea92bf) (w 0x5624b1c3150d39 0x34c4694965828a 0x247e48f81e292cf 0x1bac4b4c17512a5)))) (q (q (q (w 0x204c375c65501a6 0x12843f585550aa6 0x7a415881b492d7 0x9e41c186290cda) (w 0xcc007835b0836 0x18b402986f30a66 0x1954250893092db 0x14cc0c0896c92df)) (q (w 0x18fc348896b12de 0x19bc20f85550aa6 0x1b0c4b6496b8c5a 0x25b631685330302) (w 0x3c20d8279120d 0x160431680530316 0x79436c859e920f 0x14dc1d282b1036a))) (q (q (w 0x14c4b682c7120e 0x254a163c62d0cde 0x9b4147490781a6 0x34c4b4895692db) (w 0x25ac16386c31046 0x1fac2aa85530c7e 0xb1e05f84a1083e 0xa823a1c74303c5)) (q (w 0x180433b49578c0e 0x1e0c1bf4969884e 0xc3c17d81ea8f07 0x25ae300867a85f7) (w 0x188c14b496f884a 0x13e4495497191be 0x167429949738cce 0x25de47c829092eb))))) (q (q (q (q (w 0xa024bcc0d30521 0x1ec10840c38186 0x25f61f487d892f7 0x24f24bfc26b052d) (w 0x1944226844f056e 0x154c029863f0d9e 0x14ca49ec2cb0c56 0xd3421449818b36)) (q (w 0x2616301869e9307 0x1b8e37186e1000d 0x21024c3c14302c9 0x1122163c2c7127a) (w 0xac4418893d81fe 0x216c20387eb06ba 0x114c3704989858e 0xadc4184453800e))) (q (q (w 0x260c29b46e192ce 0x34c20385550aa6 0x262441086e102ea 0x18b43f582c710b6) (w 0x260e07a844a8dc3 0x262625080d31149 0x144a4c5c4071279 0xac4411498d8942)) (q (w 0x24f441942b18d86 0xd7420382b10d86 0x2624203835d1222 0x1b0c375885c8563) (w 0xac425085550aa6 0x1bae3f582c7017e 0xac437582c3102d 0x1fac16386e1017e)))) (q (q (q (w 0x1b8607d81348563 0xc6a375c6cf0561 0x51c1c3498f8eb6 0x264e13d82ec9323) (w 0x25524cac6610d5d 0x1bac49c4997861a 0x107c16382b10c56 0xac62a985050c7e)) (q (w 0x20da163c0cf026d 0x18ac3288463129a 0x6d41168835132a 0x18fc16582c3056e) (w 0x155c2a98053031e 0x244a375c2b10fd6 0x1b3c375491388c6 0x112430482a48dd7))) (q (q (w 0xd6429b493981fe 0x266615b8826929b 0x20d24cdc33d0d6d 0x14c44f42b18562) (w 0xdb420984630c5e 0x252c418489f8562 0x14c1ba499d90b6 0xc5407a8502933f)) (q (w 0x55a4d0c2a1054a 0xf4c4d049a38286 0x1a44282826d133e 0x18a24d0c18f113e) (w 0x5ac0a2866d0186 0x267c1c283d3079e 0x21fc20280f5062a 0x20a426a89110896))))))) (q (q (q (q (q (q (w 0x1a4444f899d1342 0x1fac2aa863f06ba 0xac431782c30dd6 0xa3c301867a8aab) (w 0x227e489899e8cdb 0x244e2aa86c31065 0x217244fc62f113d 0xd7444f836d1272)) (q (w 0x1b0c15887eb031e 0x155615b85551226 0x203a489c3590865 0x3124cec80509aa) (w 0x204a4cfc0e30286 0x1ada2aac2c30aaa 0x24e441849a1866e 0x2fc15b885b031e))) (q (q (w 0x1fac1ae836d0aaa 0x2fe158889f0dd6 0x294054807d07f9 0x2fe16680be8563) (w 0x246a2aac4c70869 0x51c0ab46eb899a 0x246e2098458913f 0xbae17582e90c51)) (q (w 0x26962c282f30cf1 0x22ce1bf88b30f49 0x19a44d049a789c2 0x26611780989343) (w 0x145a4d4c3e90a2d 0x16ac34d49ab8942 0x250e4a18946935b 0x11be433846f127d)))) (q (q (q (w 0x8b415e82cf0369 0x8b6029846f1286 0x214215ec63f127d 0x119c235885d1316) (w 0x219c419835d057a 0x2fc11682a90ff6 0x8b631f85530aae 0x8b2154c1750525)) (q (w 0xf4c4c8422d856e 0xaf644c816902ca 0x219a167c3a50a65 0x1b0c11680bf0db6) (w 0x104c21b422d845a 0x17ec1cf85f488df 0x250e1b68472927f 0x11244a3c6050a91))) (q (q (w 0x26c604780a8935f 0x157a4d9c5a30d35 0x26d631f85710a52 0x1ac24dbc11b001d) (w 0x26e6326832b09d6 0x7aa4ddc0610fb1 0x1ac217ec2fd0612 0x1f443b449bd89e6)) (q (w 0x26fe1e885d08ed3 0x27062d685af11b5 0x156a4e1c6050a99 0x65c2a749c58a52) (w 0x272632a869a938f 0x14824e5c4ed0a41 0x14724e6c3ef09d2 0x10da4e7c4e3095e))))) (q (q (q (q (w 0x270c224452d8a5a 0x274626086889387 0x246a4e9c14505d9 0x1b244dc491b88c2) (w 0x27560a281569373 0x14e24ebc56b1075 0x163434349d98b02 0x212c2d1884893b7)) (q (w 0x23fe36a88fe93bb 0x5a24efc0490abd 0x168c4e449e1899a 0x1bc6378800693c7) (w 0x1f8a4f2c2030a71 0x5a24f3c873048e 0xcec19a49e9811e 0xcee2c785f8866b))) (q (q (w 0x1a324f5c5a30bc1 0x1aba4f6c5810ca6 0x91c3ec49ef9292 0x12e421a49f1907a) (w 0x27d6294855893e7 0x25224fbc6550d39 0x27e635a86b10b82 0x20f24fdc5831209)) (q (w 0xcbc4fc49fd8ada 0xcbe32185b91342 0x1a144d0c61f0a71 0x7ac19b86b093ff) (w 0x185c35a4a019292 0xb444446b38d66 0x26602580988d6b 0x30a444c6411289)))) (q (q (q (w 0x18c44c040c385d2 0x251631b894c85d3 0x231a4a6c63113fd 0x1bbc00348c789b6) (w 0x1b9637280068ddf 0x78a003c6ed000d 0x1d040f146ed8e7e 0x78e3a281e28e7f)) (q (w 0xdfa3a0c77f06fd 0x1e141bf47458f02 0x1e063c3837e8eff 0x10421bfc78906fd) (w 0x1e4c20847858f2e 0x1e263ca84108f0f 0x149a208c7910821 0x1edc29347918f66))) (q (q (w 0x1e563d885268f27 0x149a3cbc7b50a4d 0x1f4c32f45278f5e 0x1d663e787588cbf) (w 0x1cca37fc7cf0dfd 0x1f3c3b947338f9e 0x1bb63e786ec8ee7 0x10423a0c7cf0e81)) (q (w 0x1f3c29344118f9e 0x1ca63e887288a4f 0x1b923cdc7d10f35 0x1f4439f46e58fa2) (w 0x1d163e887448e7f 0x1caa3cac7d10f29 0x1f3439b472b8f9a 0x1dae3e6876a8e6f)))))) (q (q (q (q (q (w 0x1e1a3bbc7cd0eed 0x1f343c847878f9a 0x1cb63e3872c8f23 0x1de23b6c7c70ed9) (w 0x1f1c00347798f8e 0x78e3e381e2800f 0x1c123bfc7c70efd 0x1eac38c47058f56)) (q (w 0x1c8e3d587228e33 0x1dea3b7c7ab0edd 0x1eac3d0477b8f56 0x1ea63d587a88f43) (w 0x1e02377c7ab0ddd 0x1eac3c247818f56 0x1d8e3b287628f0b 0x1c6a398c7650e61))) (q (q (w 0x1d9439e471b8eca 0x1be63b286f88e7b 0x1d5a385c7650e15 0x1d9439247578eca) (w 0x9c4137891e8e4b 0x1d96149828f02f2 0x6a43d5c64b0abd 0x91c03081ce8f5f)) (q (w 0x1ece13582a28f63 0x1ed620584091239 0x238a3dbc8f9051d 0x1f1e34586890406) (w 0x1f360c98199123d 0x7aa3e7c6610d61 0x1ba23e8c25f04a6 0x134447947d381ee)))) (q (q (q (w 0xf7c1f2837e91c7 0x2ce059813e91e7 0x274a47cc62108b5 0x1064496498184ee) (w 0x312496c66309ee 0x50c13c841b0232 0x1c38849ff81c2 0xa8a502c1091407)) (q (w 0x1ecc14b4a078252 0x162a3d9c0c70252 0x10aa504c7810f7e 0x9d41514a0b8726) (w 0x1092507c0f7141b 0x13442894a118932 0x13fc3e74a138932 0x19143e74a158c8a))) (q (q (w 0xc740f08320942f 0xc8600f842a863b 0x286619483311065 0x5a250dc4f5070d) (w 0x1a642874a1d8112 0x13fc1988a16943f 0x1c3844a178d7e 0x131c07884348e13)) (q (w 0xea43444a218c6a 0x13f427b83869447 0x177c4f6869a944b 0x289e0ca82a493db) (w 0x109a514c6bf0f9d 0xcc41a54a2b892e 0x1d8c32e831a945b 0x287608f8a1c945f))))) (q (q (q (q (w 0x28c6044807b0149 0x1f4a519c3e50a2d 0x168c2ef47d381f6 0x1bb43a882f4946b) (w 0x1d7a51cc2d9146f 0x28f618f8a3b83c6 0x28e433b4a3f85aa 0xc541a54a398cfe)) (q (w 0x290e139860a9483 0x19ea522c4fd08ad 0x191435b4a478cb2 0x46408f800e9493) (w 0x26de09189b69497 0x293610b82190d39 0x293e10b82190d41 0xd2a528c6bf1195))) (q (q (w 0x24ec5264a53915e 0x28b249dc217042a 0x1bb43a54a558d8e 0x1e2a52cc24d14af) (w 0x1aec48c478b8e82 0x297619e87ce94b7 0x15324bfc17512fd 0x8541534a5f8c0e)) (q (w 0x85c1504a61842e 0x29960f8867e94c7 0x153206dc70901b5 0x34409b47098082) (w 0xefc2a44a6780be 0xfc3844a698772 0x29ae27f88768e13 0x17ea536c2dd063d)))) (q (q (q (w 0x1b4c4174a6f8b72 0x32c2554a719062 0x1e0c3bf86e90f3e 0x29d618d869c94e7) (w 0x1a7a53bc6230d11 0x1b4c4394a798cba 0x1b1c43b4a7b8d7e 0x25c253dca7b10e2)) (q (w 0x16e435949718c6a 0x29fe209843894fb 0x1a6a540c5810d09 0x2a0e26b8515076e) (w 0x72a370c05d0dc1 0x7cc5324a858036 0x2a1e0df82a494cb 0x104c544c0f10871))) (q (q (w 0x2a3618a869e9517 0x115a547c1210559 0x2a4607a835d099a 0x2a4e41782690fad) (w 0x1a7254ac4d70d3d 0xfcc0534a978cba 0xdb41ed4a998122 0x13f404883f30b76)) (q (w 0xe2c1c788849537 0x27e4130834a953b 0x16ca54fc6c70662 0x16541084aa18f96) (w 0x195c33d4aa380f6 0x16f40d7855a954b 0xc8e3af8322954f 0x2aa632689b708b1)))))))) (q (q (q (q (q (q (q (w 0x1092555c41308bd 0x12d41c34aad8812 0xc9c4fc4aaf8992 0xc9c4f74ab18d8e) (w 0x27be363826104aa 0x1a6a559c2690695 0x1e40534ab58b42 0x2ae63328686956f)) (q (w 0x2aee26b84d10f01 0x2af626b84d10f05 0x2142508c4091421 0x118c21a4abf89fe) (w 0x13fc4214ac18826 0x2b1635c88ca9587 0x7aa1f3c3e70a2d 0x117a563c26104aa))) (q (q (w 0x20c2564c0f506ba 0x51c0a94acb8942 0x156411881b4959b 0x8d42e74acf8abe) (w 0x288e5118ac495a3 0x56a562c41b001d 0x23c0534ad380fa 0x224052425784ae)) (q (w 0x2b5e1d8838695ab 0x145256cc3cb0ba1 0x10c1b44a6994d2 0xd443b787be95b7) (w 0x7456fc58915bb 0xa92570c42703fa 0x1bbc3e98ae3833e 0x1522572c7470e86)))) (q (q (q (w 0x29a653483b70766 0x152a573c4f508a9 0x194c2ff86b70b42 0x8b42ad4ae98cf6) (w 0x8b631e86910ab2 0x1544575c3d106ed 0x2bbe368868495db 0x10ca578c41d0c51)) (q (w 0x16e44f74af38972 0x160429a4af58c86 0x277e02389de95ef 0x58257cc6bf1329) (w 0xfa42f44afb811e 0x27661a689d895fb 0x2bfe22c83cf06ed 0x18d4183858d14a1))) (q (q (w 0x16440c385329603 0x14be29784389607 0x2fe2ac80bf0ab5 0x1bca582c5290a65) (w 0x116a583c5710a52 0x131c4584b098826 0x8ec2f04b0b861a 0x15c429480be961b)) (q (w 0x34c2134b0f8c7e 0x2c4e2d4869a9623 0x10c21e2c8c70789 0x18f43e74b158826) (w 0x2c6636186b0962f 0x109a58dc4b90d15 0x18a258ec47b0902 0x2c863168b1f8a52))))) (q (q (q (q (w 0x10d2591c6db0a39 0x18bc592c4310062 0x2ca61868688964f 0x1aca595c26d0c15) (w 0x8dc0b44b2d8b82 0x18dc21a4b2f8d66 0x2cce31886889663 0x1ab259ac3fb0a3d)) (q (w 0x290a59bc6430b72 0x18c43424b3985b2 0x13bc3594b3b8b1a 0x5a259fc5bf167b) (w 0x192422d4b41879a 0x2d16104818c9687 0x147a5a3c30d0d15 0x17142b14b498dba))) (q (q (w 0x2d363188b289697 0x13cc3594b4f8d7e 0x2d4e28086b296a3 0xc2c3434b558b7e) (w 0x2d5e2cd86310cc2 0x27ca5acc72b02f5 0x16643464b5b8c66 0x56c011813896bb)) (q (w 0xfc4290402381ce 0x11641e7845a81cf 0x1904231845896bf 0x274636689d096c3) (w 0x10da58bc6b9162d 0x19425b1c4350746 0x19425b2c63f0aea 0x14422c4b678ae2)))) (q (q (q (w 0x104c2318b6988aa 0xf542e84b6b8c82 0x2db62af85590362 0x19425b7c11f08bd) (w 0x1b5e32084670dae 0x2d9e31f862d16cd 0x14ca5b8c59d0319 0x2b443584295852a)) (q (w 0x5b44a84ad18d5a 0xdbe1b7845e96e7 0x119431980e90aa9 0xf7428745558826) (w 0x25604a816896eb 0x2dde30b862116d1 0x27da47ec49111f9 0xc140ab4b798b46))) (q (q (w 0x2df613285fc96f7 0x10d25bfc02d02a9 0x163455c4b81882e 0x2e0e107859e9573) (w 0x23725c2c5290a6d 0x18c44ed48dd8daa 0x2c2e3198b0a93b7 0x2e1e27286670929)) (q (w 0x2e261e483cb0d65 0xe7c21886210d09 0x2da25c5c6330736 0x18fc5904b8d8832) (w 0x2e3e33089da9643 0x2e461fc807d0155 0x17d25c9c31111a9 0x2e5e2fe8b958796)))))) (q (q (q (q (q (w 0x17d25ccc0c712d9 0x12842124b9b8b86 0x106427b8458973b 0x2e8619e82ac973f) (w 0xab25d1c6d111a9 0x1aec3424ba58c9a 0x2e9e31886610b1a 0x10c24cdc6471335)) (q (w 0x6325d4c4b90c66 0x5240624207840e 0x5263238ba0818b 0x26025d5c89b0549) (w 0xdcc5624bad866e 0x2b16324845708b2 0x23425d7c22b0ba1 0x101c22448d1849e))) (q (q (w 0x2ece32185589763 0x156c2ae864906e9 0xe5c23d837e976b 0xc5c18c88da976f) (w 0x22e623588b89773 0x6325ddc0ff1101 0x1bcc1028bbd8066 0x2354342861f0a66)) (q (w 0x1eba5dfc6cb0b1a 0x1b4c3454bc18a52 0x3543784bc3861a 0x12844b74bc5819a) (w 0x3fc44d82a292df 0xb8617081ea978f 0x2f263448685041a 0x19e400d86f1176d)))) (q (q (q (w 0x2f2e146867b051e 0x2b9e322841915cd 0x1b9a5e6c2f30cf5 0xa4c1368271003e) (w 0x14e25e7c423051e 0x15cc5e04bd18b3a 0x187c18686869783 0x274c4684bd38c22)) (q (w 0x2f56312861f0696 0x1cac0818a2702f5 0x2f5e3a387430dde 0x173a5ecc1f90cfd) (w 0xa325edc23707b2 0x11225ecc2f317b2 0x2f7608182a50086 0x27125efc3b306d5))) (q (q (w 0x231422349c5835e 0x2f860308136918b 0xd2a5f1c18705d1 0x190c4ca4be58476) (w 0x133435949958b72 0xe941ad4be78b42 0x1adc310845e97d3 0x195426a869a97d7)) (q (w 0x2fbe25088a497db 0x1ac25f8c5890cf1 0xf1c5da4bf38c86 0xf441ba4bf58aba) (w 0x177a5fcc55b17ef 0x2fe43d74bfb8b42 0x2ff61778a548f5f 0x24a25ffc76306fd))))) (q (q (q (q (w 0x1b4459d4929892e 0x4e623881389803 0x28ca238c16f0a29 0x1aec4ed4c03893e) (w 0xd443b68754980b 0x1be44794c0785ee 0x131c34446f980ca 0x302e31084389813)) (q (w 0x24ba604c6611811 0x131c46a4c0d8b82 0x30461e48522981f 0x2a0c1d986011221) (w 0x271632589c49827 0x19b260ac27b13a5 0xf2c2e94c178942 0x1a1260cc5f50bfa))) (q (q (w 0xcc1ad4c1b8992 0x14cc29884c9183b 0x276c30f86310d16 0x307e18689da8993) (w 0x104c319846113e5 0x164e186859293e7 0x2b025c1c3ad1705 0x104c5b04ac18c5e)) (q (w 0x2d5e35f8b5696c3 0x164a4cac6bb1329 0x18ec54545938da6 0x30861348a549517) (w 0x2e2a05fc63f017d 0x18f458c4b8b873a 0x2ae63188ab89633 0x225246ec63511b9)))) (q (q (q (w 0x198451148958962 0x2efe3168bbe9447 0x1c6038800900e5 0x1ce20183810801) (w 0x10062ae86190ac1 0x2efa201c6b91445 0x129454e455d8af6 0x126424f837e8ac3)) (q (w 0x25c4310852e9447 0xc4426386890d16 0x275c400452f81e2 0x2a764dd87ea92e3) (w 0x72a5dfc7930c15 0x2cd2611c19900ba 0x16342644b358d8a 0xe9434544c98d96))) (q (q (w 0x309e1d18c1c984b 0x30a620780f90891 0x2972615c4750a39 0xb5c1504a5d8c8e) (w 0x255c2a54c2d85aa 0x4ca4abc219042e 0x1afc5f94c2f81fe 0x1afc5a34bf38cc2)) (q (w 0x30ce07c84469863 0x30d63a287a509bd 0x30de322841908bd 0x30e61bf849d0849) (w 0xa9261dc6f108a6 0x109261ec10104ea 0x16da61fc4a512ba 0x1c1c06b4c41843e))))))) (q (q (q (q (q (q (w 0x7bc0be4c438dc6 0x311e2e386b6988b 0x1472624c3e91079 0x40c6214c119822) (w 0x117a625c0ff0202 0x147a626c64509d6 0x143a627c3f5097e 0x179a628c47d0902)) (q (w 0x2c4a629c215043e 0xcc44de4b138c02 0x179c0f98a08937b 0x12043c44c558bbe) (w 0x8cc10582e08903 0x5940b1815502ae 0xa8401f81068417 0x46456241078546))) (q (q (w 0x1a6a119c00b09da 0x1a72170c65b09b2 0x1df41b54789912e 0x136426d88da912f) (w 0x1a3e137868e98af 0xfdc62cc3f1070d 0x316e35e8a5c87ef 0x317628a838d0a25)) (q (w 0x317e377873b0345 0x156a630c77f0f3d 0x318e29481a90ae6 0x194632c6e30de9) (w 0x5ec377872e80cb 0x31a626d86a098cf 0xe1a635c4d50d41 0xe1a636c48707aa)))) (q (q (q (w 0x1f3c2e28c6f890e 0xea435f864315f2 0xc1c31a8a51116a 0x2be463687ce98e3) (w 0x294445a83a90d7e 0x152a636c3070c6a 0x31d61528c738c0e 0x16045864c77832e)) (q (w 0x16841a587f518f3 0xc1c31a8a510d7e 0x1fdc58087f50ace 0x31c43f98c6d0c7a) (w 0x121c280838698db 0xea435f8c6d0d66 0xc1c31a8a51116a 0x2d5e5ab832698db))) (q (q (w 0xc6448b4c6d98da 0xe8c6124c71833a 0x30366068af8984b 0x56a63dc4690a45) (w 0x129a63ec20f041a 0x319a63fc7410f32 0x3206146828f0036 0xf1c1bb85b907fd)) (q (w 0x27dc10f891687ff 0x129424e8bb911b6 0x177a641c2f305e2 0x32162d4869b076a) (w 0x157a191c1e30645 0x321e32481ab06e6 0x1e0a644c0af1885 0x16ca645c4d3099e))))) (q (q (q (q (w 0x18941764c8d8432 0x3fc15142ed8c3e 0x30742994c8f84da 0x32463258c62983b) (w 0x156a649c4d510fd 0x14c2ac4c958ade 0x1ddc1b54c978ab6 0x1e443c14c998f06)) (q (w 0x2dbe1b98b6e9937 0x327613681970541 0xfb264fc0d30265 0x161446d478b8f16) (w 0x328e0cb894e9943 0x18f43574ca581fe 0x65c0e64ca78d86 0x32ae34c82a69953))) (q (q (w 0x1aba656c2f112d9 0x3fc5d54caf8c86 0x732659c4d51963 0x1bc444b4cb580c2) (w 0xab41ae8982996f 0x32e632585631307 0x24f265dc03106b5 0x14c265ec2a50c12)) (q (w 0x182a65fc533177a 0x1e443054cc1881e 0x331634b860a9987 0x2e4266813b02c9) (w 0x4042234cc7888e 0x332e3218af89993 0xdd2666c4bb0a3d 0x104c5924ccf88ce)))) (q (q (q (w 0x55a668c4b90c66 0x233a014c1590052 0x5e40e748cf8dca 0x3196632806299a7) (w 0x270e1b281031385 0x335632b849d0ced 0x297e0cb8a5f0541 0x1b9a66bc197054d)) (q (w 0x169c46d4cd9819a 0x337632a867899b7 0x116466fc405084d 0x338e177866c99c3) (w 0x2b92672c04d06ed 0x1d0a673c0cf0192 0xbc0c64ce98fa6 0x33ae1a3815a805f))) (q (q (w 0xa32676c0c91239 0x16b434d4cef84de 0x1bb43dc4cf189ae 0x33d62a381ca99e7) (w 0x105c13e8117133d 0xecc5898444822f 0x33de03083ec933f 0x1ba267cc21b0399)) (q (w 0x19da67dc743032a 0x23ca67ec65708f6 0x33fe28985150936 0x340607c80fd0de1) (w 0x340e32c82f10cf1 0x12a2682c1f111b5 0xb7a683c77f0f3e 0xec65e4d09827e)))))) (q (q (q (q (q (w 0x2392685c0ff007a 0x125c6154d0d88ee 0x50616d81409a1f 0x177a16dc73f0e69) (w 0x34462c18677071a 0x68a48dc1211235 0x193448d42db85b6 0x23cc2c185de9237)) (q (w 0x34562d1854e9a27 0x2e6268bc407187d 0x13045a34b9985de 0x3bc4894d198daa) (w 0x346e0c7854e9227 0x17e268ec02d02b5 0x17fc2a54d1f87f6 0x348e2d189b31a43))) (q (q (w 0x3496376875105ed 0xd2a1f3c4a307cd 0x40c3744d27861a 0x34ae5ac87429a53) (w 0x152a696c19f1385 0xa32697c21b0446 0x41a698c917037a 0x128433d4a039406)) (q (w 0x34d60fe85e89a67 0x4ca69bc0d50dd1 0x73269cc05d01fa 0xdac01e8d3b8086) (w 0xefc1da85e69a7b 0x32260208c889a7f 0x35062038881088a 0x73a62dc4f318b5)))) (q (q (q (w 0xee42244d43803e 0x351e08186f09a8b 0x10926a4c6bd0f9d 0xd942244d4b88a6) (w 0x17a26a6cd010de2 0x2ab26a7c5610b06 0x1dc41bf835108f6 0x1dc41a88c389aa3)) (q (w 0x354e23f860a9873 0x11146aac3bb1391 0xdf42544d5789b6 0x356e5ef84449ab3) (w 0x1bc4224805d1a75 0xcf44ca4d3b9a02 0x2a9624e8aa4932b 0x20c26aec7a709bd))) (q (q (w 0xabc4194d5f855e 0xc4431a88b11ac3 0x4b45278cf89ac7 0x1a8428a865d0636) (w 0x125c2548d630d36 0x8540d24d638cde 0x23fa6b2c1cb039e 0x20cc4158d678cc2)) (q (w 0x34045114d69855e 0x109c28484d30262 0x10c0e54d6b880e 0x3f402e84491adb) (w 0x20cc35f86b09adf 0x23fc41584d51432 0xc4414b861d0c46 0x35c62668635055e))))) (q (q (q (q (w 0x12a25f9c33117e5 0x28bc3504d738f32 0x114a517ca230d36 0x35de07e8d7581f2) (w 0x194c34d4d798722 0x2c044194d7b8d1a 0x19645f84b01905e 0x12743a088db0f72)) (q (w 0x7340ee81a49afb 0x35fe6b28c4502fa 0x23fc41786531365 0x3606157882b0b1a) (w 0x18d424b8d7b145e 0x125c45a8d61060e 0x72c0c98547145f 0xd7c2298017003e))) (q (q (w 0x220407e80f901fe 0x109c2148391088a 0xeec6b14d7b880e 0x1d741b58bdf06fa) (w 0x1cec39b879b0ef6 0x5c00f8d650e6a 0x3f407f8d7b1af2 0x10a41c884451102)) (q (w 0x20aa3cdc407084e 0xd2c6b086c9055e 0x35ee50c83051ac7 0x360e6af84a11392) (w 0x36161bf873d1ac9 0x12746c185470776 0x72c0e7823b1abe 0x1e6c6bc8017003e)))) (q (q (q (w 0x3fc21384290722 0x101c222888101fa 0x20ac51185128f37 0x5d414b862311fe) (w 0x23fe15783070c6a 0x35a46c08d191055 0x1094229838b0a22 0x73c10a8547145e)) (q (w 0xd7c15788ff0396 0x1cd4377872f1afe 0x101c22282830dca 0x178c610882e91ff) (w 0xabc2a387d71066 0xa0c62281cd0142 0x73c11d8d628faf 0x24d450c83050fae))) (q (q (w 0xe2c1c983950a22 0x357c61d84a5084a 0x1cbc6bf835f11fe 0x340437286ef0e6a) (w 0x31c06881290256 0x3fc07c80fd0f36 0xa0c2038881088a 0x150e2a1860a8f37)) (q (w 0x1f5e3a08d7d1ae5 0x1d0247fc0b305bd 0x12a46b0879909b6 0x28be24b866f116a) (w 0xb5416b854313ed 0x90c32a88db0fae 0x35940b984df048e 0x1dfc39e87250f4e))))))))) (q (q (q (q (q (q (q (q (w 0x854284840706fe 0x35ec26d81cf0396 0x8ec2848a2f1abe 0x5c00f8a67039e) (w 0x1e6c58e80ff1aea 0x109c21483911a72 0x17c4824725880e 0x1c9422481330772)) (q (w 0x109c2148b1d0722 0x2a4a392c79b080e 0x5f40fc85e3055e 0x8ec03a81cf0142) (w 0x136c1828d7b02b6 0x11ec1bf83b5077e 0x1092050c283092e 0x101c64580a11aea))) (q (q (w 0x2f92050c0fd01fe 0x61c36a81cf115e 0xabc6b8882b02ea 0x10923bfc3051abe) (w 0x1dfc25289350726 0xdec1bc840709be 0x10941c585168eff 0x2841bc877f1446)) (q (w 0x1bc437487a50e5e 0x1e6c20386e50dde 0x3fc06580d1018e 0x1c94095812901fa) (w 0x1bc46228d6e8143 0x73a3bfc7311a76 0x196417a81f503e2 0x35bc6228d3c8faf)))) (q (q (q (w 0x1d54371872d06ca 0x1cb63bf877d0ea2 0x2092517c38b06a1 0x25fc6b74a93855e) (w 0x1a64639497f97ba 0x32dc0cb82a7054a 0x2a4c182863912fe 0xee423d8be589be)) (q (w 0xa0c3bf87ad0892 0x34406580c7080e 0xd441bd8be49a77 0x1eb43b884490772) (w 0x101c21282830efe 0x34406580c71a76 0x72c62281cc97cb 0x8fc5328a389a77))) (q (q (w 0x2fec3594d618bd2 0x20cc41886bf1602 0xc7a580ca19055e 0x181c139854b0446) (w 0x1d6c0cb82a7054a 0x18e44bf86e5196e 0x25fe22483051602 0x19dc33f812f0fad)) (q (w 0xe2c1c9897f0a2e 0x112406383510e5a 0x1094141877f0ee2 0x1dfc5f284d51446) (w 0x32c05084490772 0x1e6c266872501a2 0x114a050c283080e 0x5c4824725802e))))) (q (q (q (q (w 0x1cb622481330772 0x35ac2848017026d 0x1e6e2038429084e 0x1cb23ebc14502c1) (w 0x10a41c88881163a 0x20024bfc407084e 0x19d414940a18142 0x206462d88229603)) (q (w 0x34925f2c8111042 0x35e44404bfb83e2 0x316e20384270852 0x16046bf89eb1151) (w 0x3464186834b0476 0x20644108be50daa 0xc6a454c8110652 0x21fc16a8be58446))) (q (q (w 0x188c0a44d639392 0x1b243238d69937a 0x63c2a389c91046 0x20644548d3b1afe) (w 0x316c069812b1022 0x1b9437787350e5e 0x3f407c80ff01ea 0x22a620384451102)) (q (w 0x208419486d51a4d 0x2fea693c8111032 0x349c4bc829304de 0x151c6b24d278476) (w 0x27241dd88da9ad7 0x21bc1af88da9adf 0xb44156864b0c8e 0x9bc1798d6f1432)))) (q (q (q (w 0x204c4bc829304d6 0x63c10a8d27093a 0xe4400f81cb039e 0x34402f84270852) (w 0x111407a80ff1152 0x49c05084071102 0x35d439648a98c9e 0x10a41c88b1d1a72)) (q (w 0x1cb64548407084e 0x2a7e54f830913f1 0x136c32a8d1706fd 0x13046154d2789b2) (w 0x34c4094d718daa 0x1cb6050872d1ae7 0x35926bac0a11025 0x1cfc1df87350a92))) (q (q (w 0x72c0e7821511b6 0x181c13781f11af3 0x73c6ba89790526 0x4cc1c8801f0886) (w 0x109c2148b1d185e 0x1cb400080d100be 0x35aa396c4071152 0x72c1bf8c550e7a)) (q (w 0x1cf41dd89ec8e7b 0xd2c41186d3103a 0x8ec194830d1162 0x7c28681cf0c62) (w 0x208462d805f14ce 0x125c24c849f0942 0x101c22284270852 0x220407f881101fa)))))) (q (q (q (q (q (w 0x14441c584528e7b 0x35fc1af8a23084a 0x1b9437787350e5e 0x344094812b1a02) (w 0x3f407c80ff0e7a 0x144620384451102 0x9bc0f882151a49 0x25e414981cb039e)) (q (w 0x12843928d77003e 0x34c2138429093e 0x220407c80fd0a22 0x29741684511880e) (w 0x30843ea473d8d7e 0x145c40e82ef02da 0x1cf44108d610cfe 0x288c212838b0726))) (q (q (w 0x344065877f06fe 0x133420388230f36 0x144426784d509a6 0x1cb4050864f024e) (w 0x1dfc069879a8eff 0x286050872d0a22 0x185c3e389550559 0x18c436a86890696)) (q (w 0x21fc1118d6e8a23 0x284400472d9392 0x1f563648c2a8eff 0x1fc43fd8d670ff1) (w 0x150430548a98fce 0x11fc170836b1843 0x25542b14c5b86fa 0x26cc34d87f30b42)))) (q (q (q (w 0x23542cd87f503d6 0x187c32986650d16 0xc1c46e86d50c2e 0x2376203844506ba) (w 0x5c00f8cf51931 0x12744e483bb120a 0xe4424b88dd0ff2 0x220420384450082)) (q (w 0x13cc6154cf58fce 0x1fc467a87fb0d92 0x10a421e841f0c9e 0x33d62038427092e) (w 0x1c940cb892308a5 0xfb612383ec9247 0x20426b0c2c11025 0x35ae1608d67856a))) (q (q (w 0x33d63bf8d6119e9 0x35be1af819311b5 0xeec0e5829f18d1 0x1c942298c99003e) (w 0x248e02081011246 0x3262634c0171a85 0x31b43fd4d438776 0x1fa2636c7e70ff2)) (q (w 0xb046bac7e7055e 0x35d46b384451246 0x1c82491c4451246 0x177c0b7858b0f7a) (w 0x1ef63308b4e8e43 0x31b416088211046 0x101c440877f1246 0x128424c8391092e))))) (q (q (q (q (w 0x101c213842919ea 0x2a160098a849247 0x2d3e009801b039d 0x1a6044806900a9) (w 0x1fc267ac2c10ff5 0x361246ec2c111ba 0x21fc1dd8547053e 0x1fe4252849d1392)) (q (w 0x237416081cb0082 0x1dfc6a080130036 0xa0c4408923092e 0x1b9a46ec407088a) (w 0x220420384450082 0x8f611e87429aeb 0x1094222801d1911 0x248c3bf84071102))) (q (q (w 0x237646e82831913 0xa4a6bbc0d519b1 0xdfa6bdc17703e2 0x1a7c1dd8d7d8cb6) (w 0xb844824d7f8d42 0x114a6c0c35f0b46 0x11140208d838202 0x109c21483911102)) (q (w 0x10466c4d85880e 0x3544408407088a 0x359e6b387e699b3 0x29da6c3c8dd1025) (w 0x361253bc5110c62 0x14426c2c8d302f2 0x1a243118653151a 0xc343f486d50c62)))) (q (q (q (w 0xa6416845118982 0x3d43bf864f0a22 0xad441745119102 0x1d0a6c4cba3151b) (w 0x26b434f879105aa 0x18c434486530c16 0x5dc1778d891b02 0x35d41388291051e)) (q (w 0xe4424b86d5088a 0x26b620384270852 0x362439a89b30349 0xbbc0f882150e7e) (w 0x73c0e5860304de 0x5e400b82910526 0x22042228041135a 0x101c21384970852))) (q (q (w 0xc346c441a59b0a 0x360666c81a4935b 0x73c6c4c09f18c9 0x1a8a6c5c1f103f6) (w 0x362c17b83170cba 0x2f7c65b83bb077a 0xa32351c6e90ea6 0x1d0c04381771b16)) (q (w 0x32dc64e8319062e 0x1dc41a883790716 0x3543748703178a 0x29e26c6c26d019a) (w 0x5dc29d4d8f862e 0x194c5994d9184da 0x7240cb87930c16 0xa3417782f703e2))))))) (q (q (q (q (q (q (w 0x109424b8d8f1b22 0x360413681711b1a 0x2f14374871f0ea6 0x14440d280d5019a) (w 0x10446e877f0daa 0x19bc4408407088a 0xad441541a59b0e 0x3364288cd850fe2)) (q (w 0x73c02b813891bb 0x364414682f703e2 0x1d4c46e826d1b1e 0x31c06a80cd0dd2) (w 0x361c0d287f10a22 0x10f420f864f0cde 0x111402080f50efe 0x1cb209cc881080e))) (q (q (w 0x20c20d2c49d05e2 0x694288c7f9056a 0xe442228271051e 0x69620384270852) (w 0x35942a389c905ed 0x1d0c37687370ea2 0x73c13782151af6 0x5c14882930396)) (q (w 0x2204222804102f2 0x692396c4070852 0x35d4138829102ee 0x11140208d770e5a) (w 0x1d0a0d2c881080e 0x237643f82f30632 0x1a8a6c0c08900a9 0xbdc0f881c9032e)))) (q (q (q (w 0x364414688dd02e2 0x1df438f87531b1e 0x361406a8bc50dd2 0x361c0d2826d0202) (w 0x220422280410272 0x359209cc77f080e 0x1c443a2873910f2 0x1cdc6b241a58e1a)) (q (w 0x1a8e0e587431ade 0x284424f81a50209 0x4c00e801b084a 0x101c22280411a82) (w 0x32320d2c881015e 0x1d243c082450f92 0x1a7c6bf83bb0cba 0xa7c0cb849f0d42))) (q (q (w 0x72c2128a11149e 0x4c00e801b169e 0x1dfc49181a51a82 0x4e420384451102) (w 0x293e43c8904834b 0x35be32e82d50d3d 0x35d4138828f180e 0x127c214817902ee)) (q (w 0x301e20384270942 0xa44138872d1ae9 0x11140208d77180e 0x722396c881080e) (w 0x301e14f82f703e2 0x327435083bb196d 0x364414688dd180e 0x35437487531b1e))))) (q (q (q (q (w 0x1cb413681011b0a 0x1114020877f034a 0x4e609c8881080e 0x178a0d2cd5f1041) (w 0x1cb611f81cd043e 0x15bc2dc85291765 0x357e1fa8386980f 0x5e42294d7587de)) (q (w 0xe442294d778722 0x1046c2c4270852 0x361e4408407088a 0x1a8c3a8849d05ed) (w 0x73c6bd82150dda 0x9bc6c380170396 0xe446bb82910526 0x111402084270852))) (q (q (w 0xd426bbc881080e 0xe44254879f0eda 0x1d9c1af85268edb 0x19cc3058351120a) (w 0x27a3cfc3910eda 0x7342f0806307d6 0x1fec15a883280c7 0x144431888b1013f)) (q (w 0x125c203879f093a 0x1e5c3054d8785de 0x9c46c3828e9b27 0x109c2148d770006) (w 0x1dfc4918407088a 0x191c1564d778272 0x91411f87429b0f 0x365e1cb858a9b2b)))) (q (q (q (w 0x3666252849d0f05 0x20e211ec2430479 0x31940e542438982 0x1ba43a1823d042a) (w 0x33be1788cee9b37 0x35626b5cd6b0fd5 0x26c1264d5986f2 0xfb42ef43eb87d6)) (q (w 0x36240e643eb87d6 0x1f346cd81c887db 0x182c2a281c89b13 0xbcc17b865f03e2) (w 0x367637487531b12 0x33666bb877f19b1 0x9326bbc0af0dcd 0x35aa6cfc09b0bbe))) (q (q (w 0x336666c8da18efe 0x352a6d1c1910e85 0x197a6a5c3791ab2 0x7226d2c47f05b2) (w 0x5e44694da78322 0x101c6c24da981aa 0x1e8c6a54dab9b52 0x1dc0314d4b8de2)) (q (w 0xe641c683ec80c7 0x87411180631b5b 0x1ba437e86f10f1e 0x18a6d7c6e50dee) (w 0xb746d6860b0a82 0x1e3c6d78bd7010e 0x1ba438186fd0de2 0x32dc0cb86e50dee)))))) (q (q (q (q (q (w 0xfae03b83ea80c7 0xfac1cc838d1b3d 0x21c16e860b0a82 0x18c4ab81c517ae) (w 0x1bc43e0878f1b2e 0x65c3a787030dfa 0x1ba438f8171196e 0xe66110808680c7)) (q (w 0x93430585410bbd 0x7145eb809b05ba 0xe4c1ca83ed12ae 0x18c21284530716) (w 0x1c7c136817702e2 0x32741cc81970e9e 0x1c0c2038d4b196e 0x30b46cd40638dd2))) (q (q (w 0x18c0e4828d03e2 0x9b46a58cb7032e 0x368c1f64063880e 0xef430580770cb2) (w 0x32dc5ef879706f2 0x1bf4378877d0dde 0xe4c33f409b8dd2 0x366461d8425049b)) (q (w 0x85c3a143eb8dd2 0x182c0de8659122e 0xfac1af87970136 0x101c13681770516) (w 0x26a2a0c6ef0dd2 0xbc41798d9b1b12 0x9b40b88541051a 0x18c374871f080e)))) (q (q (q (w 0x4043bf8da91b56 0xb0440c40638206 0x180c33b409b8fe2 0x1dfc6b087ea8a83) (w 0x220422280630def 0x334a031c40719b2 0x1e5a381c4530e4a 0xbdc16c860b149e)) (q (w 0x1dc43b781770eae 0x9c41a8828f0522 0x854351474f8006 0x35ec14881cb04de) (w 0x1c9438181791b52 0x104211874f08a6 0x12644408407088a 0x2742384703893e))) (q (q (w 0xa3448b8077037e 0x197c6d282dd03be 0x1e5c6bb826d0c16 0x1bbc43c83b3077a) (w 0x2bc374871f0dfa 0x34c21dec4450082 0x182c32f8da505ba 0xef43cb8d7704da)) (q (w 0x2f143778a2310f2 0x1c0c21480af01aa 0x11140208499093e 0x143a1dec881080e) (w 0x354238c4530716 0xef42138425015e 0x220420384450082 0xef63bf813900c6))))) (q (q (q (q (w 0x2f141d9838b1871 0x109c212850f01aa 0x111402083bd0942 0xef603184071102) (w 0x208c4108ba71039 0x1c0e45a8cf48dfb 0x31b20d2c1a51ace 0x1452392c6fd0582)) (q (w 0x32641d983bb0e42 0x65c3928245048e 0x73c0e58445034a 0x350400080130036) (w 0x127c24c877f080e 0x128424b83bd1246 0x1bf2031c13900c6 0x322209cca7b11be))) (q (q (w 0x2072031c063077a 0xbe416f41a5983e 0x361c02581b685f3 0x1acc31185c10b72) (w 0x25321dec6470d62 0x163446a82ef0552 0x1aec52e88248553 0xef40b446fd899a)) (q (w 0x20aa1dec111067a 0xf46b6472194ba 0x1d3e52e882e8e4b 0x112401f80390395) (w 0xfbc1c347258e4a 0x90c59d851f0cc6 0x90e1c488390da2 0x1d3a3c7ca8d0fe9)))) (q (q (q (w 0x21c237ec4cd0dfa 0x1bf43fc8831077a 0xef62668a7b013e 0x14443c786d30551) (w 0x109c2148497069a 0x1bf62c68bc28553 0x1c940ba8bd30a71 0x18c42c6837f178a)) (q (w 0x1094121834d080e 0x101c36986fd092e 0x218426089ac8487 0xaa428882430fea) (w 0xef426a84d909b6 0x18c3bf84cd080e 0xaa61c985e88487 0x81a1dec72110cd))) (q (q (w 0x81e29c802b8056 0xaa647982a906fd 0x1c86323832b1451 0x219a3a7c7cd0a95) (w 0xd2a491c6bf0daa 0x16841868a5118f2 0x18c435f8a190d66 0x1dfc28884cd013e)) (q (w 0x1fc204fc24300c6 0xad441242439ae2 0x107c3278243129b 0x1354266877f087a) (w 0x1dfc288809f00c6 0x144608080b8813f 0xe443b684d31209 0x36a42138429163a)))))))) (q (q (q (q (q (q (q (w 0x65c65b476d880e 0xdec6a849ad854a 0x352c26f4a4f86fa 0x2f145278a518f5a) (w 0xb7a546c407019a 0xa2c29d83170cba 0x153a29dc26d02ee 0x2f4e0cb8c9d0d32)) (q (w 0xbdc0ee80871b15 0x2f4c3c9860b05b2 0xe2c29d828d010f 0x136426d813f06fe) (w 0x9b40b88a8d1b1a 0x1d4438e8bc5080e 0x1c0400387170dc6 0x2942546c0cd0dca))) (q (q (w 0x29460668bc5080e 0xa8c0cb8697177d 0x110c0434bd3854a 0x4fc29d828d17a6) (w 0x35641c68a5102e2 0x2a34212847b0952 0x1d4438e8bc50f46 0x1c0400387170dc6)) (q (w 0x18c3b680cd0dca 0x101c1368bdd1b52 0x26b2043c77f013e 0x2fcc43444a98886) (w 0x32ba29dcc1f10e6 0x21c443683310b72 0x178c53d853b10ee 0x16dc1468917037a)))) (q (q (q (w 0x197c0f082d905ba 0x9b43c9860b0ca6 0x91c0b742d98f96 0x88c2da8c030bd2) (w 0xb640cb8c9d0a9e 0x10941c583930952 0x13542678c8b1446 0x1f2c38e808709a6)) (q (w 0x3345e286e30dd2 0x18c266877f0eda 0x101c1368bdd1b52 0x130442f4087813e) (w 0x1ac430686430d12 0x9c4229409f8cc2 0x137c4e0854e85b3 0x236c3c887a50326))) (q (q (w 0xd42254c7830e8a 0x64c2a7453b8ee2 0x1d241a887670a4e 0x182c25483bf0a76) (w 0x5dc17886730f3e 0x128416c8291051e 0x10a458e8427094a 0x36545f842d9880e)) (q (w 0xd443b7876b0f7e 0x112401c803f039a 0x9bc14289050772 0xa1639281770c06) (w 0x153c1a8876f0f2d 0x182c22483bf007e 0xa3c339879f120a 0x129425082d9050a))))) (q (q (q (q (w 0x101c2148b1d084e 0x8543518d78850b 0x73c303826f05e6 0x5c14882930396) (w 0x1294142800102f2 0x101c2138429163a 0x19f41c98452842b 0x1c9414386030846)) (q (w 0x33406a84070512 0x36643738d44850b 0x35420387250dd2 0xa1421282d9819a) (w 0xa1610a84070512 0x190c29485b91929 0x191c19586b08513 0xbc46ce8cb68953))) (q (q (w 0x1b9c1f584490516 0x349c1a8837906f6 0x33406a8bc50ee2 0xfae10a8407050a) (w 0x12a435886431059 0x162433f453b9432 0x1efc30586591b2a 0x1d9c3b7876b0a4e)) (q (w 0xfc0e6854f06a2 0xee41df84490072 0x5dc21180d5186a 0x93420387250516) (w 0x1c94145890b154a 0x101c142842307d6 0x1dfc0318087042a 0x19fc1c98904849b)))) (q (q (q (w 0xa2c12684d3099e 0x35421183eb0e4a 0x1dfc0318087042a 0x414224424d880e) (w 0x1c1bf87110772 0x33406a8407178a 0x16243c887ba820b 0x6641b28d1487d7)) (q (w 0x182c33c87910b12 0x1efc3d284df0caa 0x101c6cc87810e8a 0x16d6252847b0942) (w 0xfae30583eb0cf1 0x16de41586c70951 0x194c2db86c50a75 0x34221f5c78f07d6))) (q (q (w 0x1d7438a8743063a 0x8fc338860b0f22 0x7342a783eb0bbe 0x112401c803f1086) (w 0xee41da83bf09b6 0x5dc14581050b6a 0x128423d84a505b2 0x334142824d084a)) (q (w 0x18c266877f042a 0x1122082c407010e 0x1284252879f1b06 0x109c2148b1d051e) (w 0x101c1368bdd1b52 0x245c10b83ec842b 0x5dc03b8bd70322 0x1de37186fb04da)))))) (q (q (q (q (q (w 0x196403b86730519 0x5c44e387930c16 0xee41da83c1077e 0x2f1425084a51b32) (w 0x334371871d0dd2 0x101c1368bdd042a 0x36a452740779b52 0x9b45ee8215178a)) (q (w 0x369c3a34171880e 0x5bc14582f1047a 0xe4c28b8bd90cfe 0x9b41bf84df0716) (w 0xde41a8424d8f5a 0x1dc2128171049a 0x1ba43b88d270e3a 0x3345e286e30dde))) (q (q (w 0x21c031877f042a 0x101c1368bdd1b52 0x30ac3f84077820a 0x219449183bc810f) (w 0x41626684d309b6 0x5c634985a31b25 0xd4410ac76f0e5d 0x112401c803f1a76)) (q (w 0x2414126c0010772 0x187c29842858002 0xef603b8da085b3 0x147a1f5c56f0a61) (w 0x40450643ed87ea 0x16d613a8cc50a77 0x72c1b5829d0891 0x182c378801f002e)))) (q (q (q (w 0x136c20387970b6a 0x7c00b81ca8b6f 0x1fd22f1cc3d0de2 0x237c369865f8582) (w 0x5c0e782450ce7 0x19743788c57003e 0x1e5c2db85b50ca6 0x1dd42f18191032e)) (q (w 0xa143c0874506fe 0x204c38184db080e 0x10a41c88497163a 0x1fe233ec407084e) (w 0x19f4351c8210582 0x206c144881c8cfb 0x7465b46e79046 0x1c0601e8d3a8df7))) (q (q (w 0x1c042244703832a 0x1ca43728103032a 0x1c462cd818c8e03 0x1dcc3b6c19706d5) (w 0x1cc43b387030bc6 0x1d9e1bd8d5106a2 0x168430389150d65 0x1dbe0cb89c70a9a)) (q (w 0xa223c7cc4b0891 0x1d9c26f479f831e 0x1eee20387010f4a 0x27c32183111035) (w 0x33d4411409f8f9e 0x14ec18a809e8f7f 0x248c00e84cd0f76 0x1d9c6ae47bb8f7e))))) (q (q (q (q (w 0x65c1b28c3d000e 0x101c3c7801d0f76 0x2bc22947bb803a 0xde41dc824d0892) (w 0x93600e84070f76 0x29621f5c52907d5 0x1cac530823d03de 0x1c943818d3d04e6)) (q (w 0x1c043ba86fb17ba 0xdaa11ec01d080e 0x142da87970ef6 0x136c203823d0f77) (w 0x1cac6ca49158886 0x2f743818d3d04e6 0x1c0437d89ad8eea 0x178237dc01d080e))) (q (q (w 0x1d0c6ca87810b0e 0x1a6418b87970f22 0x30f429d85b50322 0x136420389150df6) (w 0x161e33e824d09b6 0x248c2668331013d 0x1dc05080630f7e 0x1cb418f409f8376)) (q (w 0x1eb413980130ec6 0xa946218397071a 0x110c61a84df054e 0x1dbc61e89c30772) (w 0x11ec09c809f032e 0x9343308425092e 0x133420389230f7e 0x1dc33783bd0cfa)))) (q (q (q (w 0x27e0dd80a100c6 0x2cc3ab82f90e91 0x5c430587190f26 0x2ce2ef82450d26) (w 0x26c0598ba30cbd 0x72c0c8829f053a 0xe34009801b169e 0x341c6258311072e)) (q (w 0x1dc33e84491026 0x27c26d84d90142 0xef4212849700c6 0x26e20381bb0cde) (w 0x1d1c3ca865d1485 0x298412287750ef6 0x2ce0008b4f06d6 0x2cc38089ad196d))) (q (q (w 0x182c14d87888167 0x1e543e486530b66 0x29843ba877b0ce6 0x6c5a7836b0396) (w 0x1d0a09cc0010026 0x9cc3958a6103de 0x2f7439287031a7a 0x4e43808cb70eea)) (q (w 0x125c04f84db0166 0x26c2218407084a 0x1dc33783bd0cfa 0x1eec0dd80a100c6) (w 0x101c1de809f09b6 0x204c0dd80630136 0x1e3a04dc1bb00ee 0x101c04d801d0b0e))))))) (q (q (q (q (q (q (w 0x28403b83bd0cfa 0x26e0dd80630cde 0x30f44e18a851885 0x19f404d809f832e) (w 0xef4050807700c6 0x310a04dc1bb0cde 0x6ec0508077003a 0x112437d823c8167)) (q (w 0x1dc20380b30206 0x18c04d84d3077a 0x2fcc40d40b38376 0x29b430541399046) (w 0x1df43ca8763047b 0x11240c8836b0eea 0x4040588c3d0a76 0xef420380b3000a))) (q (q (w 0x18c04d84d509a6 0x270c62140b38376 0x65c03b80a1187a 0x2cc0dd83bd003a) (w 0x29ec5c988728167 0x9363378c55116a 0xbe661e8a8501ad 0x65c620824d0271)) (q (w 0x1f2438382f9049b 0x141c24f87810e82 0x101c0598425092e 0xef426680a100ee) (w 0x26c26784d509a6 0x178a059c1bb00c6 0xa1451187c9049a 0x125c283849f0f02)))) (q (q (q (w 0x101c05984270852 0x134c1de84cd00ee 0x18c04d84cf09aa 0xa6c305409b8376) (w 0x2c411e853a8167 0x742f186f10322 0x1e44142823d8ec6 0x1354269837f1916)) (q (w 0x225c224424d899e 0x17fc5ee8c4b047a 0x101c4208d170c06 0x1354269809b00ee) (w 0x93400e81bb00c6 0x6ec03b8063080e 0x1a8a126c1bb077a 0x1dc203824d173a))) (q (q (w 0x93604d81bb0142 0x34ea188c1bb0779 0x34f4224803f0072 0x11221c6c725188a) (w 0x101c08182850ece 0x161e0dd807700c6 0x1d8c18f82d50cf5 0x30d4241860b0f26)) (q (w 0x24d40fe8bb88907 0x64424184d91216 0x310c0588c3d0a76 0x312c22483b90b0e) (w 0x28403b8063080e 0x108c188824d0376 0x28403b86a3003a 0x8f2058c09b0376))))) (q (q (q (q (w 0x1ca43ca8779071a 0x137c3d287a70f5a 0x24d4420423d803a 0xde41bd8393047a) (w 0x1dc03184070162 0xc44126809b0376 0xb0441040b18846 0x11ec61a84a51152)) (q (w 0x1a741228c8c847b 0x9cc14d8b4f18ae 0x1f242da860b1886 0x1e043c881950322) (w 0x12946cc870b05f2 0x1dc2038d270caa 0x6ec031847b0142 0x18c050823d0d46))) (q (q (w 0x93404d81bb00ee 0x101c18880b1084a 0x1fd414487f2847b 0x1d22126c2c10ff6) (w 0x182c3c9871b11fe 0x9142ef86710cea 0xbe412686e685f3 0x63c0c8829d053e)) (q (w 0x1dc6258b4f150a 0xefc212847b0142 0x11241da80b109b6 0x6ec031823d0772) (w 0x1dc35184070622 0x2c60dd809b0142 0xef211ec6591485 0x6ec0508077013e)))) (q (q (q (w 0x65c2db409f8162 0x21a058c5e30eee 0x1fc43fd80878d92 0x193c21e841f0582) (w 0x6ec03184cd0142 0x101c213849717de 0x6ec03b8813013e 0x6ec05080770d46)) (q (w 0xa14058409b8136 0x101c6938d990f02 0x18c26d84d900ee 0x35ac25286550376) (w 0x28420388a50852 0x6ec04d809f00ee 0x26c33e83bc8137 0x1dc03180a1013e))) (q (q (w 0xe40e640638376 0x87c10d89f680ef 0x27e5dc8c348137 0x286031877f0fc9) (w 0x34c058c2b31021 0x18c46188a5049b 0x2c443fd42858142 0x9b45ee429d9046)) (q (w 0x2412188cbc505f3 0x86451c438d9806 0x27ec6a785df14ca 0x28210cc01d120a) (w 0x170417e43bd857e 0x1b1c13286b314aa 0xe4c65044838662 0x19ec33f82130cb2)))))) (q (q (q (q (q (w 0x1d1a2c3c2ef05fa 0x1c7c178816f0482 0x1ba43778c810552 0x9b417c8bd9178a) (w 0x1fd42dac38d1186 0x2e7406a80cd0906 0x18c20387f90fce 0x142c10c45b78142)) (q (w 0x2e74241881d071a 0x16dc06880d31042 0x133420384d3099e 0x183450042198142) (w 0x7640eb82590a6e 0xbbc1a58bd5049e 0xbe41988bd91902 0x1f9c031828504da))) (q (q (w 0x10941a687f10d92 0x101c3fc80a1053a 0x86426687e7019a 0xa161de8407053a) (w 0x17821c6c4cd0905 0x8ec0ec81d715ee 0xbbc552858683b3 0xd2c2d081d88b0f)) (q (w 0x20742c383310d66 0x24f41a683b9071a 0x208440c86c9084a 0x864142824d01a6) (w 0xef414e80a1099a 0x14c20ecc8a5080e 0xbf452a85eb0bde 0x1acc30686190b82)))) (q (q (q (w 0x13343638331153e 0x133c2da4219869a 0x334212801d09a6 0x9360318407084e) (w 0xd2c11d8d4f08a5 0x2f64640833105de 0xad43ff826d05f2 0x202c12688070d92)) (q (w 0xb043fe80cd0432 0x20342138425003a 0x49c0318407101e 0x9040b7424d83b2) (w 0x5fc2c885348483 0xb2412642858afa 0x9043a141d983b2 0xcac4fc42418e3e))) (q (q (w 0x8ec45e424d8c8e 0xd2c3fa83e50fe6 0x120c64586430b42 0x1ba451486b3061a) (w 0x35406682f90662 0x19bc2038c6d0fd2 0x1afc33084a90142 0x1684586438d899a)) (q (w 0x1a1c359834b0b02 0x18c40d2830d0662 0x13341c680d3057e 0x229435f86610142) (w 0x107c12141a583b2 0x107c6b888188487 0x90c15f838d81a6 0x101c21e81a5084e))))) (w 0x2840ec84cd0c9e 0x34b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(17,8117540273316076634245),(20,120958896783493),(21,98967322140813),(23,810742502202318997),(49,544992735355641897),(50,1475820599486753849348),(52,7305658334849832984711),(56,92369178460297),(57,131956429430928),(59,3837138962656239214599),(67,42374172960366020242015003899450884120),(74,999912929481638023),(76,113260906021007),(77,69827377356839),(79,237713202851774116047855476780),(80,6198790622437203173461),(88,98967388340276),(89,4501446951832817950759),(95,9187550532977523703905),(97,100067639189659),(98,8080619758073133826195),(109,3099287203109908037636),(115,9445746397715736682641),(130,8264699843608314503222),(131,84023517582450822507331602),(135,10268893316),(139,14295687315),(156,9335052399378812420148),(160,155037179830299),(164,1148518522240155798),(184,122106193763040056035655730),(210,5172390820788746612063369350013013),(233,100067437764742),(236,623959865427730011800096923733),(241,220455974060076),(259,73753182877616450571665549),(261,999920073891299476),(266,2662693),(268,140203906555973),(270,30239925592079),(278,9408961004756541432034),(281,1040455223477985427),(286,563003834994483255),(288,119687825367244666030006296),(294,9445881516150320717996),(299,1085481871150817420),(322,132504305901737),(324,140203907670182),(330,9003074085040837599413),(334,76773431058011906800001106),(340,1010193228048634083570570797104),(344,72543814246061062355009672),(350,1013422079700615318),(355,238708374114467845),(359,9003056067342384013476),(364,1130537662728175812),(365,30829748429675369062522886),(368,69826371084375),(372,1139538264241578148),(373,9076897086833086128283),(374,1022421581635739802),(380,391858251249393671),(381,12685058222),(382,1548462),(392,123615875171915710570340373),(398,174830805049398),(400,414377897445457925),(401,4648863265240792809516),(403,17114325164),(407,9445881516150925017260),(410,140200551833772),(413,9445818464105330745520),(439,74357129229057803783684231),(447,224306412503116),(454,42041865953989731710418728376804253717),(460,1216014784571498502),(478,6678405968353651515477),(482,38387453479846891496267846),(499,563003284902903825),(501,1099010816069132484),(502,9445818456959444811981),(507,123709689569425),(511,77077839485464328715501702),(512,1071984270166769830),(513,9408979025203169960124),(520,14351972260597132320786),(537,990910679573102740),(541,9261364524272049627284),(553,342311506039324676),(555,999917878962077846),(558,126456656355462),(567,9002984003701568995476),(568,29319919527909714959581188),(576,14757823148216879308818),(577,140203907596457),(585,5152356035465265054677792481231003),(596,1153061709118423223),(612,9335174030110970511548),(641,76775054650753708889129102),(648,26297162090371741957390355),(659,26106183779),(662,73753072152125359902728340),(663,1153060609204068533),(666,129757942939812),(669,47832917008403),(672,68726725247027),(673,4501505510174120886311),(682,139102651064473),(686,9335174030110164943016),(688,68725181653069),(713,16980517069),(761,9445818464106941382829),(821,74357940935341591244529842),(822,563000534983155732),(837,1153060608667254972),(839,382838957635182617),(857,1153061708313116862),(858,108313439240333),(875,9187577559523157352663),(880,247720521641435143),(881,213856219611140),(882,216055242866692),(884,218254266122244),(885,104463134875671),(886,213858904293420),(887,222652312633348),(888,224851335888900),(889,1121526065158439108),(891,6198651001501764984884),(892,2292152472784079615701248995540996),(894,16980517084),(895,3186959),(898,3318031),(900,468430992672219143),(901,3350805),(903,3252503),(904,9335119953376042066052),(905,3350807),(908,3318043),(909,3350811),(912,140204712902839),(913,3318049),(916,3219749),(917,3252517),(918,34156139369251540314693640),(920,3350821),(921,3186983),(923,3252519),(924,3285287),(926,77078356169948672380174488),(927,216057927548972),(928,213861052039244),(929,217707194990636),(930,216060075294796),(931,222105241501740),(932,224854020571180),(935,2231322579063310783879495375011844),(939,3350845),(940,3187007),(945,3350847),(946,18135842856281025699545094),(948,3219781),(949,3252549),(950,98530332310453589293457414),(953,3187015),(955,3252551),(956,3285319),(957,3318087),(960,222657145061452),(961,217709342736460),(962,14942268070955837972498),(963,14647120165776485146642),(964,572017629976780822),(965,3542180230654153293840),(968,26643054691),(969,27381252195),(970,26374619235),(971,27112816739),(973,3579096240098713477140),(975,140203907670055),(976,3318109),(980,3318111),(981,8560329705973257527462),(983,4990047236500344315675665480597638),(984,4169432557562009690129),(985,4949373463455723035298053954412565),(986,3136320334185749331972),(987,382843355748802580),(990,17114833116),(993,33854018585810625662386222),(995,77380587606836832189685934),(998,31131979875570177766735876),(999,9445881522749001416894),(1000,12483698833),(1001,1787959290313760772),(1002,631424381738394800454601703576),(1003,104466155225230),(1084,463924093772251215),(1085,8855473083358559150134),(1086,382835107532316694),(1087,69827377741886),(1088,51682885672982),(1089,95118830026900),(1090,563009333223923780),(1091,69825297276990),(1092,1153058409375523029),(1093,382838957366747161),(1094,9408812373322977894598),(1095,1071984270166614182),(1096,391843406298685460),(1097,1153061708313116883),(1098,1153060609002791125),(1100,15101321420),(1101,51682885394454),(1102,117107988676740),(1103,120960977436820),(1104,34088551882774),(1105,1148557009912430812),(1107,9408839395470833500310),(1109,1067469668241768532),(1110,141303955292256),(1111,1564844),(1112,1148557009576755388),(1113,192970331111500),(1115,51682885673030),(1116,9445854497302006997205),(1117,1148541614937571544),(1118,4464621033075656753200),(1119,119307280056406),(1120,10268098600),(1121,3624206360),(1122,572017632124526614),(1123,69824827482127),(1124,12147032088),(1125,9445881522748867313852),(1126,999903580948422798),(1127,3172948079714691497988),(1128,12483698857),(1129,30240126828564),(1130,1153060609002799292),(1131,139104663568468),(1132,10268082216),(1133,3320765255823988736044),(1134,980486899120903332527761449013),(1135,1153060609606779061),(1136,140202833264782),(1137,69825498669118),(1138,1139529467276443796),(1139,121510666346702),(1140,14832804046),(1141,47834460618772),(1142,9297843613625530097688),(1143,9076770979995400429718),(1144,1013428677844189334),(1145,1837530776884428881),(1146,9335052421375286984858),(1147,9445872508952140120240),(1148,9261373529272213880982),(1149,572019281996005438),(1150,1153045214363582619),(1152,122060488753294),(1153,77380587593332631719485609),(1154,405366852517666820),(1155,414377898519330841),(1156,121504424476732),(1157,69827377725500),(1158,73753330478607133639844046),(1159,45633759518740),(1160,572010484829143110),(1161,120960776315013),(1163,34088551882790),(1164,9445881522749001547998),(1165,1013431976379195575),(1166,3320765255821304053764),(1167,2140029502323630850052),(1168,76171329727821077353693380),(1170,91812912316438),(1171,32989040255012),(1172,121509256011858),(1173,1126021967399051474),(1174,16980336855),(1175,16980091054),(1176,130300517498972),(1177,130300651741276),(1178,69827377856604),(1179,76473634987712128990462130),(1180,391851654179504153),(1181,69822679752751),(1182,391858252256043033),(1183,9445818464106941358256),(1184,633898146676441616215547707565),(1185,69823731201487537983512728),(1186,1044959372659425413),(1187,495453140528291910),(1188,140204578291884),(1189,4685909891719534927897),(1190,1253430),(1191,30240126844950),(1192,508960090515308561),(1193,414377898519330836),(1194,140750106255527),(1195,3837386668333064380454),(1196,122058542899350),(1197,184665178586136593),(1198,563017029805252677),(1199,4132561614353581309996),(1200,1040433780048076967),(1201,105011884277870),(1202,120958897053836),(1203,382836208453320729),(1204,563009333223923732),(1205,68725651431484),(1206,32989040254996),(1207,563003285440069692),(1208,126455112474729),(1209,140202498285778),(1210,9003056067342383816868),(1211,382843355278901268),(1212,382835108740366361),(1213,8707709976289488437393),(1214,79172421296209),(1215,391859898503315476),(1216,1126004373065261237),(1217,609126650398519927660924878935),(1218,69825297104947),(1219,122058542596243),(1220,4612122915425703338009),(1221,391859901523484697),(1222,563003286044188704),(1223,1765445692438265902),(1224,13826097307),(1225,9224227824150620070042),(1226,1148557009375518903),(1227,140754468331687),(1228,136903425425462),(1229,1148555359906676919),(1230,9371909852130196578344),(1231,4685981953163004616783),(1232,1130537662727880868),(1233,120958896734355),(1234,563017031214342189),(1235,4649007398023202455628),(1236,508960090381090833),(1237,563003285440167968),(1239,4058752127208035762198),(1240,936845491261546632),(1241,572024230469492830),(1242,136904701427878),(1243,118209782145156),(1244,1148555359034204343),(1245,79167588868105),(1246,1153061709118619873),(1247,1144046262788087982),(1250,1071984270166646959),(1251,4058752127206894788649),(1252,69827377872990),(1253,1153045214162247888),(1254,9445818456959042117839),(1255,1153045214363582679),(1256,9335178538109449806012),(1257,1126004373065261234),(1258,120958897053844),(1259,126451958226985),(1260,1099002564899086405),(1261,1153060609606951100),(1262,8855473099851636269140),(1263,9076843046387410083975),(1264,104463672131679),(1265,572025879736934494),(1266,9003029029250066129060),(1267,9372026932528314458153),(1268,999903582626168977),(1269,4685981960860727042096),(1270,42041784819391696973237511897744130128),(1271,1148553161084879025),(1272,131951059410985),(1273,1139534415213011092),(1274,1108016365787996358),(1275,69827377872958),(1276,77380661402831873436532908),(1277,37783101318059662709923844),(1278,131949516365865),(1279,14429888659),(1281,212944427136656475319624056836),(1282,3173083187703512612868),(1283,2287643990609495269397),(1284,4575283472122610548780),(1285,490942942623146004),(1287,34088551653395),(1288,53332421550148),(1289,572010485097603104),(1290,1153061709319692478),(1291,17114833111),(1292,12818825270),(1293,1148540514956067020),(1294,999917327528108167),(1295,4685972947613352853567),(1296,1139529467276443829),(1297,1837521980522930254),(1298,14967038156),(1299,247725470047715335),(1300,1148557009710989502),(1301,121501739794452),(1302,140754602655920),(1303,178126320082948),(1304,792728651904909447),(1305,508960090381459488),(1306,4685981960860727042128),(1307,274751466596843564),(1308,4612172457768168833068),(1309,175375997321260),(1310,567488191557648428),(1311,567488191758975020),(1312,140750106263615),(1314,972895730905170070),(1315,68725651243067),(1316,9408965508355497582782),(1317,14429642884),(1318,69827176046639),(1321,140750106263724),(1322,140203907317936),(1323,167679415926828),(1324,4132331908230449299472),(1325,9408979023553701462238),(1326,1153061709319749815),(1327,3837386676580274069545),(1329,247725470584791078),(1330,68725651152941),(1331,382828510462550021),(1332,3837386691975785865248),(1333,1135029716073300092),(1335,77380661380308928101482672),(1336,1157525168114761782),(1337,2515249074903823188992562502352900),(1338,96114288681857373186736174),(1339,633901772974231055597194109078),(1340,69825297104955),(1341,141295700902000),(1342,9445881516150925017278),(1343,9003002018100078477460),(1344,9445872513900345000045),(1345,572024229395554336),(1346,468396903785209861),(1347,2029367050631890780169),(1348,9003002017000365523125),(1349,990910129817288885),(1351,9076766462650871070886),(1352,972895723387936791),(1353,1482806),(1354,572024229395554366),(1355,69826370846779),(1356,1085481321462112396),(1357,1085494518219399313),(1358,83572547723273),(1359,9445881518900375175358),(1360,15053047628335000698926),(1361,76473450268042321884119185),(1362,68725584339004),(1363,74357830281905344559374511),(1364,8191327264458147291268),(1365,9076798001594171441302),(1366,50583642480708),(1367,16980353230),(1368,1148553161084747948),(1369,1153054008510218385),(1370,131400163344478),(1371,936845489248256133),(1372,1153060609002537147),(1373,1824027674583752780),(1374,1783495277937418316),(1375,1004420928631717972),(1376,1121517267924459668),(1377,14967038078),(1378,8523395679932774531204),(1379,16174760113),(1380,9076798001593969074199),(1381,9297978721614351212598),(1382,120409140920460),(1383,609136625549358428175966994566),(1384,633902378359595187678180262094),(1385,990904630581035153),(1386,792713258406576263),(1387,14631403599),(1388,1144046262788169902),(1389,1468220762757849127),(1390,200665972908036),(1391,4132561606656395673604),(1392,277331515423093440838376136765),(1393,463901001544548359),(1394,2089231806845254059076751080964100),(1395,1148538315999994054),(1396,42374132388109497791028127430919815206),(1397,131407076188294),(1398,131407277514886),(1399,76473782561672966145056988),(1400,5071211541165059919798140304507026),(1401,9335065929974743072916),(1402,140203907670193),(1404,1148557009711120574),(1405,855780146803818641),(1406,4169450606599229276177),(1407,609136020532996765652402487430),(1408,4612176961917619044372),(1409,9003096603038974386349),(1410,1099008067021627556),(1411,136905037242564),(1412,9076770979996407218326),(1413,17114833109),(1415,136905171460193),(1416,414377900465627161),(1417,572019281391935567),(1418,9003002018649968648388),(1419,1148557009912316094),(1420,1148555360644874430),(1421,9445872506202488479932),(1422,52232909922324),(1423,9224480056519031406770),(1424,1126036811544150194),(1425,1121520017173348568),(1426,9003002018649834406021),(1427,9187469459386929922181),(1428,1153060609606975708),(1429,549493036112338997),(1430,9445881516150320775343),(1431,9445881505702812704918),(1432,990910679573217428),(1433,1153060609606779068),(1434,9408924968812025708689),(1435,9445881521099398504670),(1436,441397847553171511),(1437,1153060609606951132),(1438,9445881514501254799550),(1439,9445881516150522241214),(1440,999914030134444182),(1441,8523368657784919343254),(1442,1067452079008948356),(1443,140754468831452),(1444,1085491220154384592),(1445,77078097838972647616594086),(1446,140754468946140),(1447,468400752277233669),(1448,1153061708313141438),(1449,1153061708312993982),(1450,1153061708514320574),(1451,17114833087),(1452,1787953244006555652),(1453,9335065929974743187604),(1454,9335178535359059959996),(1455,9076770979996205965462),(1456,1121518367436087446),(1457,9002984002601856114836),(1458,9445854496203099398360),(1459,140754200355032),(1460,9076798002144061571207),(1461,1121518367436087431),(1462,5152341178370962201361577613508743),(1463,9076838537839242788999),(1464,8744680027829260558468),(1465,508960090515251217),(1466,114905475432540),(1467,1130525566757953671),(1468,572025879736934462),(1469,120958427021460),(1470,9445818463007429755049),(1471,990900230252822661),(1472,9003002018649833898131),(1473,138554573168781),(1474,1099005867930976420),(1475,9408852908469007302810),(1476,1153061706366836926),(1477,9445872495206566863053),(1478,9076798003793396162695),(1479,1153061709319905468),(1480,1085480221950484616),(1482,77380144848956864620781744),(1483,9445818463007429746864),(1484,103913848496181),(1485,77380144848956864486310063),(1487,1108005919353659542),(1488,9408947463717465145494),(1490,7932955736241568268438),(1491,140204713058524),(1492,9335065929974743187652),(1493,423386197419933718),(1494,1148555356550946997),(1495,1144046262788145329),(1496,47834460635158),(1497,9408911461862038323398),(1498,71939646596776409689276550),(1499,1837528577726980174),(1500,38386715538020300621275180),(1501,423386199433338905),(1502,887308094182588581),(1503,1837535725022232626),(1504,127006882062505),(1505,139104396083420),(1506,1842018980395655174),(1507,423386197889835033),(1508,77380587633871626241040558),(1509,2535603286540910613948541442342918),(1510,563017029805056045),(1511,230282539526668469289428901894),(1512,9003029034199143522468),(1513,1010197458956893768208167018518),(1515,1764713253186827332293595865694212),(1516,563000534513369133),(1517,131957436235919),(1518,391858251249369095),(1519,1468229559052197894),(1520,184665178586120209),(1521,1139538264241643693),(1522,1432205708627492918),(1523,1153061705090981983),(1524,130306356584580),(1525,631423777755100336306609701014),(1526,572025879535558743),(1527,563003285574426644),(1530,71939646596776409890603142),(1531,131406002446470),(1532,609136625549358436973200851078),(1533,558479892791304238),(1534,140203907219517),(1535,175378145067084),(1536,1139548160853287132),(1537,508960089911697440),(1538,1148557009979580604),(1539,140203907670214),(1540,9445881522748867125436),(1541,9261364524271848161428),(1542,9408979023553701068989),(1543,1153060609002741948),(1544,1153045214430691535),(1545,4685909891720273322016),(1546,1126004373065261239),(1547,4612122914324513988628),(1548,633902075796053850299794063534),(1549,9445872513900345131213),(1550,73753182904654543158083781),(1552,4501505510174121058354),(1553,3837386660635610390535),(1554,1153060606586691772),(1555,121510263562405),(1556,47833453633555),(1557,633900261816965561004399952024),(1558,33539064520742),(1559,391843405828882440),(1560,140204713017564),(1561,423386199231766547),(1562,4649011904371877331020),(1563,9408839397120100843670),(1565,309510702520629230236694790148),(1566,47832447107091),(1567,563017029335531597),(1571,77078245480481981489201327),(1572,131947905556497),(1574,9408852905719624155286),(1575,1153054010859307213),(1576,53332421533776),(1577,508963937866604583),(1578,307043285955930541509908742220),(1580,1013429776953213073),(1581,6612379995671306050116424070217734),(1582,53332622811168),(1583,30829305680793252013326340),(1584,191870819483724),(1585,1108016365720494249),(1586,885524789128048197636),(1587,1623493642813708484612),(1588,468412297619251205),(1589,572017632325853246),(1591,122610379243724),(1592,572013781216305199),(1593,495453140528029734),(1594,4058752127205888016406),(1595,4058752127205888040982),(1597,9445746396616157954201),(1598,130306893258900),(1599,3542193746401240399948),(1600,18135842874295424141901830),(1601,314474552341826793549437788213),(1602,4686022496006420889679),(1603,8560329705974398263431),(1605,1783478785128718412),(1607,391847256133115929),(1608,130857387352233),(1609,572025878663061566),(1611,9076870068535266394247),(1612,3763541157889266212870),(1613,459421593857802316),(1614,463904850171043881),(1615,382835107062530056),(1616,309519165997544756920166334510),(1617,463901001746030614),(1618,3800421122591875735577),(1619,1148555360645005502),(1620,3837386668332997222408),(1621,4685972946511357853718),(1622,562982392705753108),(1623,9445881521099197178046),(1624,423386197419933721),(1625,4685909891718528155673),(1626,3837138962656239230993),(1627,3763487110841554223108),(1628,4827785482278566801817606686490711),(1629,116561924366485),(1630,3210048751038498021398),(1631,73753182904654541010337960),(1632,549493036447842323),(1633,1787996129121157170),(1635,470462552856782844539892301843),(1636,423386199232012307),(1637,1148557009174192318),(1638,1153045214564884688),(1639,9187491977934352736390),(1640,9335065929974877429893),(1642,68726725238869),(1643,463904850170945558),(1645,279808000370424894123485380652),(1646,69827377856572),(1647,116004651442196),(1648,609133602681357503401523060756),(1649,851249055224209428),(1650,126457663250575),(1651,2089231806845364757556692634509333),(1652,17531453733450004876681220),(1653,141302009331852),(1654,222852783928994738480156295172),(1655,68723436593188),(1656,572024229798355023),(1657,200664764760108),(1659,831924723608170158328480210953),(1660,3837206520499544596488),(1661,143617668984422448746939432964),(1662,68726725271643),(1663,15053106176229332729888),(1664,1842020078028251140),(1665,68726724976693),(1666,27203708975711765798461486),(1667,4575224926977527496780),(1669,391843405828792327),(1670,626472621544323758562007515284),(1671,633900261816965557705730359389),(1672,4612235519711716900941),(1673,1010196855158192875277879296077),(1675,563017029469773901),(1676,16980476129),(1677,752161617890566214),(1678,990900232534524037),(1679,77380144857966263972266129),(1680,554003234286264358),(1681,4685981958661636603942),(1682,558479892791279660),(1683,15053115190025522962517),(1684,14647106637931078631428),(1685,2140029502325107499012),(1686,468430991934283783),(1687,468430992672546863),(1689,563017030140862524),(1690,4169432579004164341805),(1691,14647097629632178044934),(1692,391835709247488007),(1693,88255421988844984502124548),(1695,508963938873499696),(1697,4095636601008636354566),(1699,15089828495700107870212),(1700,9408979023552627589310),(1702,123616465476733266517180420),(1705,441403896880578610),(1706,572025878461669447),(1707,572025877991931983),(1708,1567320846489067599),(1709,98531217857769513719308294),(1711,1085491219885859022),(1712,1253428),(1713,11732701256757736349750),(1714,727940178934492589958258294790),(1716,77380661402823074726068374),(1717,3624304664),(1719,69825297096763),(1720,76473708689117831549845656),(1721,98961750958101),(1722,132506252427473),(1723,1992356458997481521156),(1726,1837538475210555468),(1727,15053115172981817532478),(1728,7305658333200229924999),(1730,3136315798696392441860),(1731,9408695262138332397718),(1735,69825297080375),(1736,2576009637333004807194080471728132),(1738,1783487578738401321),(1739,1639378441399410732),(1740,1783494178157273166),(1748,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2609619,get4 s2609619 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2609619 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2840d282bf0539 0xe4c2ef41a5880e 0x1bc44058c8b11e6 0x33417c82190dd2) (w 0x109400e82c10ffa 0xcc435985a1084e 0x12a403184070ffe 0x133c26686bf0cc2)) (q (w 0x8660ec81a50592 0x18c418684c11161 0x8641648063100e 0x203a0ecc1a503b2) (w 0x18c0d281d90592 0x76619f8b2c834b 0x204410cc0d30fd1 0xa7620383108487))) (q (q (w 0xa3201ac0790069 0x15cc5c243118c06 0x16d62a281a28b0f 0x16de3f880d31031) (w 0xe1a188c3110cf5 0x16641c345e3897a 0x1acc5ed81688bdf 0x197e19f8b2e8c33)) (q (w 0x19c63fa80d31039 0x19ce321833f188d 0x34409a8d0b14e5 0x1a4e03188d88cfb) (w 0x6042c343bd877a 0x129461a46a38c72 0xee40d2847b0942 0x19f43cd46e79316)))) (q (q (q (w 0x3fc23d8509093e 0x30aa33ec98b0772 0x208433e88190d7a 0x10f420f87e70dce) (w 0x69424b84cd0c9e 0x29233ec693077a 0x16409a4693811e 0x18c15987fc80b3)) (q (w 0xef61de867d1022 0x1fc437382b31055 0x6942508063100e 0x18c16488068cfb) (w 0x19f60d284a10cfa 0x7aa35ecbc110bd 0x1fa2128c25104ba 0x90e14182430f36))) (q (q (w 0x1ba429d81410a21 0xa741488429003e 0x1c6c20382f904da 0x1fd42d08c548283) (w 0xcf433086bb0d6e 0x34c288c7f914ba 0x90c3238507099a 0x322c2698a230282)) (q (w 0xef40d2847b093e 0x13343cd85108d77 0x90c35d864709a6 0x127c6458a230282) (w 0x69423d84d30a0e 0x3fc4bf4243877a 0x11ec0828d068a23 0x144420384290722))))) (q (q (q (q (w 0x69412187f10b6e 0x41633e83bd0506 0x1ec121c14503d5 0x1aee497815b02ae) (w 0x50437dc0631181 0x134c511849f0f06 0xef408281a508f6 0x41415c882a8e03)) (q (w 0x4163808063100e 0xe443d68bc50851 0x137e23d8c3509be 0x35643d181410f39) (w 0x101c17c847b09be 0x19f438081050283 0x1f52082c3bd034a 0x1334327843d083e))) (q (q (w 0x1bec08281a5092e 0x137e0668c8088f7 0x193c21e841f010d 0x2002043c505092e) (w 0xb24043467d80c6 0x13340d2847b0dce 0x272043c67d020a 0x182a0fbc1f703de)) (q (w 0x21c0a045b58b6a 0x11ec0828505034a 0xccc0f54087877a 0xacc41941058672) (w 0x21e04388428283 0x35c20d2c3910851 0xafc0584333883e 0x2c4446140b18142)))) (q (q (q (w 0x20c21dec063080e 0x125c25082b30f7a 0xef605880a1077a 0x21c1de8bbb0fd5) (w 0x11ee517850e877b 0x109c212801d08e1 0x17844054471880e 0x183457c85a10bd6)) (q (w 0xd2c45885810476 0x203435f830d1862 0xcc423884970942 0x18c44081010206) (w 0x11c604383bd0df6 0x11c2306c01f1b09 0x1a2a1dec3bd0592 0x23243f34471840a))) (q (q (w 0x18c0588bbb0dcf 0x50c10540b1810e 0x18c46c80b08e03 0xef61de88388163) (w 0x1836214860d0521 0xd2a381c2b31049 0x1c6e17e814511a2 0xcc427981650cbe)) (q (w 0x21c44086c901ea 0x17ba392c0a1077a 0xe1a3b3c4ef09ca 0x8040ad876f897e) (w 0x5140a3834b03d6 0x59435983d905fa 0x13cc19888e10cbe 0x21c44080f50d92)))))) (q (q (q (q (q (w 0x319a100c3bd018e 0xa3c214801f03ea 0xbe4440810111a6 0x101c10086fb04da) (w 0x1c94058808700c6 0x1fec5dd81408163 0x2c4031880f010e 0x2c4031880f0592)) (q (w 0x2c62d385e6810f 0x50649789d503d5 0x204a100c21b0345 0x1bde37b83bd857e) (w 0xa9434b83190b69 0x42c38045b58546 0x1bee17d82968217 0x318a380c5ab0d39))) (q (q (w 0x1c963258bc1137e 0x1dfe36883ef0a3d 0x7aa050c8c10141 0x30aa3c7c10512b2) (w 0x1ba46cc479b8dba 0x10a421280cd01aa 0x163431882d88f3b 0x263a16ccb3b0afa)) (q (w 0x5ec14847a58e7e 0x18c38180a08f4f 0x1eee0fa817a8143 0x1dec305854506d5) (w 0xa94151873b0d2e 0x16d626d84430b6a 0x9b432a8c831795 0x1d0c18c8d7e8f7b)))) (q (q (q (w 0x7c0fa86f10dd2 0x2f3c14887bf9ade 0x1fe2211c4230722 0x4043de87c98666) (w 0x136c2da898b0892 0x18c327843d099a 0x101c17c826d010e 0x1e722dac6f70142)) (q (w 0x22623cec9c90776 0x1fe468383330712 0x1e8c62d879d1ab2 0x10f4214829d0efa) (w 0x101c17c826d0c9e 0x40421188b70a0a 0x16d45dd88b71102 0x101c17c826d0592))) (q (q (w 0x108e05086f7010e 0x21c2dac4d51071 0xe443df479d8846 0x9b42148291051e) (w 0x7ec0f8809c8f7b 0x7ec0fb828c83f7 0xc5c28a874302de 0x35fc1d988c70632)) (q (w 0x22dc136849f1446 0xb242db41f78e3e 0x1b8c37a806703ee 0x1ef406a829d0dd2) (w 0x2eec45b88810202 0xa0c03184230f3a 0x1bdc043840705f2 0x1f243f840638142))))) (q (q (q (q (w 0x133426a8d270592 0x2c44043864f087a 0x101c0318427053a 0x23720fbc6f70142) (w 0x7ee43f890b062e 0x139c0ad83ad070d 0x130468c830d09e2 0xb243f887f90666)) (q (w 0x7dc0fd847b018e 0x35414e86e90ee2 0x2c442128427019a 0xbe4327843d00c6) (w 0x28437b8087080e 0x2b1c1a540638cfa 0x15e45fc855e810f 0x7de4df855a8143))) (q (q (w 0x59a0fdc1fd146d 0x1284213433397b6 0x11ee0bf82e88847 0xe1a2bcc5bd0ab5) (w 0x147462783ef095e 0x25245d6467d8a42 0x13c43bf46f783d6 0x1ef62e185f88f3b)) (q (w 0x28c23dfc4f9070d 0x15f429947c980d6 0x166c0f547d58b1a 0x14cc1d2859e901b) (w 0x20865f485329033 0x14dc299803117d1 0x96e12d87c88063 0x2823e4c5831941)))) (q (q (q (w 0x12bc3b7489793be 0x128420384248edf 0x22961988b189133 0x19422e5c5cb0d6d) (w 0x2482360c63d0d82 0x14043df48a986b6 0x7ac4b085788f7f 0x178a45ac61f0cca)) (q (w 0x168420045e3895a 0x5a45ed86b6916f 0x230e01d854c9183 0x231e252849d11b5) (w 0x28fa46cc063107d 0x238615288dd8436 0x33cc2c448ff991e 0x248e0b689a8922b))) (q (q (w 0x143a19bc33712b1 0xce415649599ab6 0x1c960d487250673 0x148a199c6430665) (w 0xe1c3b7897f87ea 0x19f633e84e709e2 0x26f24c5c2ef1115 0xe1c33388fd0666)) (q (w 0x1474290839d1712 0xcce19884f30d66 0x55238dc71b02cd 0x18fc05048fd828e) (w 0x9b40ba89788143 0xd941af891c9353 0x22de1ae88b6923b 0x26b626c865b1365))))))) (q (q (q (q (q (q (w 0x56a392c64b0e49 0x93c3e349c185de 0x24bc1288b9a9387 0x9445cb43038606) (w 0x15f42c683031572 0xc0e0fa8d2484a3 0x93c38d49df85aa 0xc34241834b17b6)) (q (w 0xcc451486430d66 0x30c0a18af08907 0x280655a80be8e37 0x1faa506c1791b21) (w 0xf1c28f4a23859a 0x1341ba4a2f879e 0x290e2b8882c9463 0x1f1a527cb570d61))) (q (q (w 0xf543e74a2b9456 0x2b3a3e7c6610d5e 0x1ba46ca4a5197ee 0x256e0b6895a94bb) (w 0x204a530c16d17c1 0x1cdc6ca42c38586 0x4ca536cd65039e 0x9b41528967037e)) (q (w 0x200441280d301fe 0x8d41a54a8d856e 0x7ac4aa855b0456 0x274468c86650b36) (w 0x18ac2b88529061a 0x2a3416149d18d9e 0x31ba546ca230596 0x100e31586890806)))) (q (q (q (w 0x63255ac2b71055 0x24c0f54205840a 0x236654688d895e3 0x2ef41ad830b1849) (w 0x15bc29885330066 0x2bde29486310b1a 0x14da57cca8d107d 0x1c4631885310e22)) (q (w 0xd6a027c04f0abd 0x2c460c58b0d984a 0x1f1a58cc92f0695 0x75c12785871252) (w 0x2bda0ebc6310696 0x23da494c41f0506 0x2b1a47bc92f0b7a 0x27f44004b2d9572))) (q (q (w 0x236457c8929165f 0x24a641d87eb0592 0x2e16407856d10e5 0x332a47bcac711ed) (w 0x2e4e5ab892f0b8e 0x204a5cbc5c70ab5 0x163429985311622 0x159420f86310a52)) (q (w 0x1fd2588c92911b2 0x1ff23f2c7e50ada 0xb045cdc81d0ada 0x2be446c8b110fca) (w 0x23dc5cd47e59252 0x15943f282ff060e 0x1f964948af911b2 0x6ec46482c90fcd))))) (q (q (q (q (w 0x1f9641d87e51252 0x16340c18b0d0a61 0x1f5631885290faa 0x21a23f3c6d3165d) (w 0x2362464c8090ada 0x1f963f28af90fce 0x1f9446cc2c90fd5 0x23de16488008fcb)) (q (w 0x1b4c41e49298fd6 0x18c2b58928961b 0x264a3f2c7e515f2 0x27124c9c1450cca) (w 0x7dc2af4b118456 0x2606192898083ef 0x1a6a5cec5991195 0x24441a784991a86))) (q (q (w 0x18346c284270c06 0x27f25d1c40711d6 0x15ac0dd883b15ee 0x2bde031841f0506) (w 0x2ae45d6c8af010d 0x20ec4fe852917c6 0x2bdc409856b0aca 0x200257bc30d00c6)) (q (w 0x220407f8bbd8e06 0x270e4e1834a9797 0x20025e5caf71795 0x442294bcf857e) (w 0x1c441c880fd01f2 0x23ac1a684271102 0x1ff446480d30a52 0x2f560318565080e)))) (q (q (q (w 0x14a423d88af03ad 0x1eec44541d790f6 0x49c1c647bb92ce 0x17d43ea85d2871b) (w 0xcb4481859507de 0x20e4132834b115e 0x18c2b2841f1002 0x2f2c26a869115ee)) (q (w 0xd3c39387ba8ba7 0xc5c04f86ed11d6 0x259c64781f50632 0xafc338881d1116) (w 0x174c40582b3105e 0x136c26a8af7024e 0x28aa04fcbcb09b2 0x18c4194834b1622))) (q (q (w 0xd3e2b288c90ffe 0xd3c159856503ad 0x101c21e838d0a22 0x2f2c26a84cd15ee) (w 0x27c03185670baa 0x203a04fcaf7179e 0x133457b81270e7a 0x1f9457c809f1796)) (q (w 0x120c42141d7951a 0x2a3404f8bcb099a 0x2f3c3f28af903ae 0x27e1868af915ee) (w 0x220469c80f91745 0x2e6c430867109aa 0x49c0dd856d0ad6 0x13545ea41d780c6)))))) (q (q (q (q (q (w 0x18c40588070ace 0x13542db41d783ae 0xd3e09385111776 0x14fc5d186bd1055) (w 0xd7430686030d36 0x220422280fd01f2 0x204c2da8063080e 0x1f941a781d71ae6)) (q (w 0x27c36a86d315f2 0x2eec1578a7083af 0x18c2b6886109aa 0x1f9433781d7179e) (w 0x27c36a86d315f2 0x27c35f884283af 0x16f4497409f83ae 0x3d40b541d78bea))) (q (q (w 0x7ac4b08b96869f 0x12d4344438d8c86 0x2fc2de81ea8907 0x2fe2ca861f0cca) (w 0x20fa25ac59503d5 0x240c645118aea 0x32fc0ff85328b6b 0x18360c788b68ba7)) (q (w 0x2c12264c57b0991 0x83c0a946718ade 0x187c3298a00841f 0x1cf61f085148d7b) (w 0x306a3eac6651019 0x187c65f47e58b32 0x15a44f548078d0a 0x2326506828c901b)))) (q (q (q (w 0x1a2a481c05d0269 0x1f5649786890faa 0x1c4219cc1af0671 0x2806004871186b6) (w 0x11c62cd847105d1 0x2712515c4c10fa9 0x169466d49c58b8e 0x2bde0bb828c951b)) (q (w 0x30da19cc64b0671 0x11846684af989ea 0x14be31c852e960b 0x2a9a4dec6c91379) (w 0x18c43f24aa78c96 0x27ae2b389ea8fcb 0x1bda588c56b1951 0x15d405f46f785f6))) (q (q (w 0x15d631887d4817f 0xcca3eac6311455 0x6744ab43338d92 0x28ae1988a9e92af) (w 0x267a54fc317152d 0x1ed461d499f876a 0x37606e810a972f 0x12d2085c6c71455)) (q (w 0x24bc344868b0cca 0x1c6e0a3871a896b 0x28ae30b86230559 0x2e6e2d485a3196d) (w 0x1e3a5d1c1fd0bc1 0x32624f4c10513d2 0x51c0b24bbb832a 0x2f3e0bc82909797))))) (q (q (q (q (w 0x172e280833f0b95 0x14a42b885c50459 0x159c2b5880a845b 0x2f6e1cd835a97ab) (w 0x168415683150d41 0x3d42af84010c4a 0x192c488844706ba 0x14fc2224be189aa)) (q (w 0x187c30886888a7f 0x20f42b3883a8c23 0x2fa6138829097c7 0x11125f8c0f90261) (w 0x1dec3c08bdf08fa 0x2fce07e844697bf 0x23145fbc40f1735 0x306e36688b897f3))) (q (q (w 0xe1a60fc6630d09 0x2392615c4b10986 0x4e220bc0e3082e 0x2ad209cc4cd09aa) (w 0x22b431f89991172 0x1c844ce4c318cde 0x198c2f7499d899a 0x15d4344868b0b92)) (q (w 0x2c3c367830d098e 0x235c2b889991862 0x131c5a348d7813e 0x30c65c988b0968f) (w 0x1f1a46bc8d7107d 0xe1a61ac34b04a6 0x26544284c37878e 0x1c8442149959096)))) (q (q (q (w 0x1c8628984cd09aa 0x30e63198c311085 0x26c44974995932a 0x18cc1948269186a) (w 0xf7441a883d0fb2 0x15c4ca84d50a2a 0x265604f8a61026e 0x244420686f111e5)) (q (w 0x135428a83df196e 0x244461c88349223 0x4dc098805f01f2 0x14f404f89951a72) (w 0xb444008721092e 0x1f42390c8d70c9e 0x1f6c186834b1326 0x27c26389938652))) (q (q (w 0x188c26a8cb8932b 0x1a243f1822b035e 0x184461a834b0f8e 0x264c319830d1862) (w 0x5b44ca809f0652 0x235c327872105a2 0x20f448888428e43 0x304c28a49958a7a)) (q (w 0x17c07c89949363 0x1b4c69c81370262 0x2f9434d49958d7e 0xa446b78603130a) (w 0x2f7c00a87610526 0x145401c83df1222 0x4dc098851318ba 0x2674405880f17e2)))))))) (q (q (q (q (q (q (q (w 0x1b4c35f89950ffa 0x2094390853d087a 0xa4c6b78a6c8ffb 0x265604f8834930b) (w 0x143c4ac840d11e5 0x36546b7876492b3 0x14346cb85e90e5a 0x1ba43ba87b912b2)) (q (w 0x135437286e30de2 0x1cb64c2817702f2 0x14f4337884309aa 0x256641e88130ada) (w 0x25624c2c26b0559 0x1afc36980f9025a 0x235c39087fd1a72 0x111c5fc844a92b3))) (q (q (w 0x2676425885109aa 0x13542258b9b1189 0x331a5cdc84314db 0x2f7e5cd840f04e2) (w 0x208c223840f14d9 0x1e400741398272 0x4ec26a81590fc6 0x9c405c811d088e)) (q (w 0x2e6c5ef80ad081e 0x2674263883d0272 0xc344ac813300be 0x34e435f86d302da) (w 0x1ff4194809f0a7a 0x4b439640ad8e42 0x2e626a866f01f2 0x112c462805f17ed)))) (q (q (q (w 0x2e605c8133088e 0x2e2056c0ad1001 0x15b441984d51a72 0x1ffc4088a710d7e) (w 0x19bc39087fd015a 0x2612056c8d70a7a 0x24bc1478105035e 0x2e632582ef0616)) (q (w 0x3592056c0ad0fd5 0x3bc0ad413982f2 0xee465b413b80f2 0x1824138889b0892) (w 0x1c86048816882b3 0x1a243e381af1455 0x2b441c472d8696 0xca405c872c8f8f))) (q (q (w 0x1b5425c863301ea 0x12e43198c348173 0x166c082472d8daa 0xbbc58d8a9d0e5a) (w 0x4cc02f8159051e 0x34e436a853d0172 0x26543e388011026 0x2e646b864f05a2)) (q (w 0x6bc2e48a2f0ac5 0x166c2cc81eb070e 0x184434486650cc6 0x18cc36a864b1636) (w 0x27c3f687f10972 0x2b405c87e9061a 0x2e605f8688815b 0x2fe56c83c70ac5))))) (q (q (q (q (w 0x5660d4864b0f5d 0x1cb629481831289 0x1684200888f1305 0x1804443869b062a) (w 0x1ebe32584d517c2 0x1364206865b0909 0x209415980ac8f8f 0xcd413d82ac815b)) (q (w 0x6a42b987ae8ffb 0x1ffe137828e8f5f 0xb6a408c40f18bd 0x86c68581f505aa) (w 0x323c1528c2f12da 0x20ce07f826d11a6 0x252c5d5860d1189 0x223e19887ce8c1b))) (q (q (w 0x9b44698a871065 0x14f4617881301fe 0x38c4d140ad815a 0x111c18c881091af) (w 0x204607f8bc71756 0x183626a80ff0c19 0xf2411c824302cd 0xf261fe82438796)) (q (w 0x18321fec46b16cd 0x2b43f5460d8ae2 0x2566021844a815b 0xff24c1c103054a) (w 0x11c440349858d9a 0x156c1e883869347 0x10e44b083530abe 0x185c31086650cc6)))) (q (q (q (w 0x12e42b985290c66 0x56c62c808294db 0x12e458d859b0a3e 0x2a1e1a9838694e3) (w 0x23141dd803d196d 0x324067812b0896 0x166c5364ad989aa 0xc342638d190d12)) (q (w 0x29b631982b31056 0x29c41e783d50ab1 0x11dc54383590a56 0x198c21c88e5184a) (w 0x2d1c34486110c42 0x18cc21e830d098e 0x31c53682d10c96 0xc346074611815a))) (q (q (w 0x1a243108d0c94db 0x4a44884a71898e 0x244606480cf01fa 0x31c21e830d14e1) (w 0x2b430885050c66 0xe1c23a8c108c23 0x55c0ad8491075a 0xc342608d191ae2)) (q (w 0x24444ad89928923 0x19bc4554a71813e 0x5b44c948ab813e 0x22ac5e184970a26) (w 0xacc4018a711096 0x209c248884709aa 0x14f404f843d0c22 0x20e2248c0ad018e)))))) (q (q (q (q (q (w 0x111a308c4910daa 0x11dc47284051222 0x14f426a80c7087a 0x22ae36986d5107a) (w 0x1e4472c143001d 0x143c24b815702b6 0x10c3ed81cd0bb6 0x256c22588c5006e)) (q (w 0x15b44888ad9133a 0x212c18687af1006 0x184426a88ab104e 0x1a44063853d013e) (w 0x124436980ad019e 0x3f44814491907e 0x124624888128bb7 0x1b54319830d1385))) (q (q (w 0x211a308c4c11ae2 0x112c26686111a1a 0xbe402184051296 0x27c21e81bb18be) (w 0xc5413680ff054a 0x2f5a308cc8f0632 0x184416847af82ee 0x3240678299018e)) (q (w 0x124605684910a7a 0x3fc5d589591021 0x124624888129023 0x1af2455c9851569) (w 0xc3426386891486 0x1b3c315853d056e 0x2f0a35ec8ab09aa 0x2e618684c70172)))) (q (q (q (w 0x27c4cc86bd0921 0x30d435a46bd8922 0xc340ad8c7d115e 0x2d1c34486210872) (w 0x31c33788ad061a 0x2b424884c70c56 0x2b635e84910c1a 0x2e6365862b0171)) (q (w 0x124431f89d1108d 0x2d9a306c0ad013e 0x1b3c282843d08e6 0x2b605684910c1a) (w 0x1eba248c32d1869 0x2b4421460d84da 0x29ca056c9951616 0x103422346bd8766))) (q (q (w 0x362455c4d90f5f 0xa3206cc6e30e0e 0x3322383c0d90036 0x2b43f548ad881e) (w 0x35dc20784469207 0x2bc06c491181b2 0xc640c8891692b3 0x264e0748902930b)) (q (w 0x12e436a8c11150d 0x11b45ad841515e6 0x10e24c9c9031326 0x86c3a449958a56) (w 0x30f429d88ad17a6 0x9b4506840f0202 0x2666469896d03ea 0x26644cec103144d))))) (q (q (q (q (w 0x1bbc0b8499984da 0xa8c29d81950882 0xc5c6168a971ade 0x9b446981791332) (w 0x11064c9883882e3 0x25b24c9c7491541 0x2eb2383c26d0e0e 0x1a2434586650b2a)) (q (w 0x274631886709387 0x5ea513c30b100d 0x170c11c4a438032 0x2a8607f895a94e3) (w 0x2ad618583271819 0x1f6256cc4150c51 0x2ad45c74af392b6 0xb643318a86968f))) (q (q (w 0x94612882d99676 0xfbc3bf83d50bf1 0x14e401784388eff 0x24bc56387bc805f) (w 0x139459b47bd85fe 0x2d561988b5496b7 0x1f1216ccc2b05b1 0x12e41284b8f8e6e)) (q (w 0x2d4e2d08b5284a3 0x304249cc1971271 0xdc42b14b9b88da 0x10e25d6c5c90362) (w 0x187c14a4bc38c36 0x163459d88d50aba 0x18845d442958af6 0x2f4e30b8c1a8abb)))) (q (q (q (w 0x2c6c344852b0ab9 0xe1a295c4b90c66 0x2a1c5d486210fca 0x1a242958bd28abb) (w 0x14ae23584b90c66 0x2ea641e85691075 0xc5c3a34bd39002 0x2f7e18a8be697af)) (q (w 0x22b406c8bfb169d 0x267426a89851ade 0xc5c4644be184da 0x2326136899d115a) (w 0xa344ce8a791419 0x232613688ad1192 0x187c1858307197d 0x29e62c68b3b11aa))) (q (q (w 0x178206cc8ad01b1 0x2f54516823b16a6 0x30ac3e786431012 0x2d5c46588b10b02) (w 0x1f3e319880b101e 0x202618686331811 0x21cc4f38afd0fc5 0x16042cd88af186a)) (q (w 0x203e31984c70d16 0x203a458c52f1045 0xc343e78809170a 0xb7418d47cf94da) (w 0x2a0216ec8fb1366 0x31243f048098ca6 0x1a7c18a8c35101f 0x145424b86890ca6))))))) (q (q (q (q (q (q (w 0xc3426a86330a26 0x5c2465ca6d0f9e 0x13542b688c917c2 0x18cc61a87d882e3) (w 0x1a24329869f062a 0x232c2898951092e 0xc343e784d50c66 0x35bc5f089989197)) (q (w 0x19bc59784d51192 0x2072405c80b013e 0xad4417880b0582 0x12442ba480b824e) (w 0x1fd40b687e1098e 0x2902248c6331016 0x5c44a647e18476 0x27c337880102e3))) (q (q (w 0x1f7a405cd61024e 0x1fcc18a816d186a 0x1a2432989b30d3e 0x13543198903098e) (w 0x20760cb8d228fbf 0x1244405852f0fbd 0x232c18687cf14da 0x26cc40489ea8923)) (q (w 0x16042bf88068f9f 0x193c319853d13d6 0x18cc60488668fbf 0x1a72403c491061a) (w 0x217c2d187df0fc2 0x1a242cd86530882 0x124443086330d16 0x1246403830d14da)))) (q (q (q (w 0x12423efc5a318ed 0x12aa248c4c70a5e 0x17c68044ab98c2 0x201e4568d468fc3) (w 0xb72404c4d51361 0xb7669188fb0436 0x1242405c29f1189 0x88c2d948c98da6)) (q (w 0x180444385b38d36 0x111c0208c98910f 0x5c440948cb888a 0x49c04f866f0582) (w 0x240c07f8a9282e3 0x12424ccc83b0fd6 0xb724f3c505161a 0x207443c82e117fe))) (q (q (w 0x5c44f348798b46 0x124435f88431002 0x180443c41718a0a 0x27b243cc4d51366) (w 0x13542d1887907ca 0x240c2028a2090f3 0x21e44cc883b088e 0x11dc263830d09aa)) (q (w 0x10f44008843107a 0x1b4c35f864f0c66 0x5c60b885050922 0x5c428287e70921) (w 0x124601b800e82e3 0x2df23f3c2c902e1 0x40469448798da6 0x279e30f85629333))))) (q (q (q (q (w 0x1bc24f6c01b02f5 0x25b4510c0cf0192 0x29063b1831f05aa 0x11fc1708c210889) (w 0x240c3f984ab081a 0x27c337828304da 0x135462e85131362 0x1b9c3f38b0b0ff6)) (q (w 0x11fe3f381710376 0x144c62e840d0d79 0x12ae22584470a2a 0xc7c0ef82d51901) (w 0xa94372821b0eb6 0x208c1368c8f0192 0x4c25584d5057e 0x3fc09881351a16))) (q (q (w 0x5c40dd866f08fe 0x1b4c536447f9616 0x168c40588fa8957 0x1fcc25587f51a46) (w 0x1fec26a82831206 0x6ec37387e71616 0x29b235ec7e702e2 0x33c41946e794f6)) (q (w 0x10c1dd8547196e 0x231437388729017 0x5c40dd866f1016 0x1b9e07f844b115a) (w 0x22c63378a7b1161 0x151c4438b8f0345 0x1b9c45888c50776 0x10c22381710376)))) (q (q (q (w 0xdfa373c0ff0896 0xd7c28785df072e 0x2314520886f11e6 0x10c141880b1206) (w 0x86c2258447081a 0x22b407f8bab178e 0x208e15f88229017 0x68c1b5877b0e75)) (q (w 0x202c4118b131366 0x86c02186010dce 0x2f1c5d5844b088e 0x2c2c3f381710376) (w 0xf22021c6bd01fe 0x2a405286d30742 0x96c044818f186a 0x3c152831500d6))) (q (q (w 0x98c09d826d191e 0x208c18684c711ae 0x5b402184d50fc6 0x18cc23f86bd01fe) (w 0x10e58581710a0a 0x296302843f0a91 0x10e021870302e1 0x31c06780c90c21)) (q (w 0x12ac5f1804284b7 0xafc16489028087 0x2a1a021c1710086 0x2c6c185802f0f3a) (w 0x2bbc31086630c3e 0x1b4425c86330b1a 0x1b4458d83071192 0x20e20b8c8c90b1a)))))) (q (q (q (q (q (w 0x160460f43c98086 0xf745c585df070e 0x168c5cd846d0a46 0x18cc421883d0fd6) (w 0x10fe58584b9165e 0x64c32e82451475 0x348c4d987cf05ba 0x16045138b1a85bb)) (q (w 0x133428f83dd0bbe 0x168c4098ca505ba 0x2c2c21f8843107a 0x20ec25c8b2f0c66) (w 0xf2432781710afe 0x14bc1e486d51002 0x73a0b8c3c90daa 0x1d140fc878d19ee))) (q (q (w 0x179c1c7899f1412 0xb762d182e113d6 0xab221fc41512e5 0x1a5c059447f823a) (w 0x7bc4f540b38f12 0x3f41b2844a8a47 0x1a5e2078c328c23 0x1af607e8365135d)) (q (w 0x1b464d7829f0a9d 0x5c2128c6d304a1 0xb62164c7eb0592 0x2c2c42142d9972a) (w 0x1d16128883c8dcf 0x23142a280a50165 0xa943a285a30da2 0x1b9c07f826d191e)))) (q (q (q (w 0xb241de87030792 0xf241288be302e2 0x96c41940a582e2 0x2ce09381bb0c9e) (w 0x21bc05982b31059 0xb2415f8b0b1036 0x3332052c171014a 0x6cc23f40b389e2)) (q (w 0x294021844082e3 0xd6429c40438a5e 0xf2436a8042814b 0x2960c580a48087) (w 0x173a128c22b03b5 0x117c118855707a2 0x1ac435986211456 0x122c265425b8c8e))) (q (q (w 0x15644a081ea857f 0x187c3338669154e 0x1b1c2dc8af5195e 0x163468c42c98656) (w 0x11062dd89f48793 0x117a23fc5710ab1 0x2a1c218448b86ee 0x1b4648784268b77)) (q (w 0x146a373c19119f5 0xa9228dc4f11682 0x32406786e70fa6 0x14c0da470384da) (w 0x274a3a2c55b0ab2 0x2cca3c4c6170c3a 0x19144de478d8cc6 0x1f3e02982ac8f3b))))) (q (q (q (q (w 0x2d32254c4e50951 0x1f9e36a8663095a 0x1b5431884c11651 0x2a1c3bf857e9017) (w 0xbc4d182b7068a 0xacc3f3830b0d06 0x1b54157861f0c1e 0x20fa017c6210972)) (q (w 0x240c021802f0a56 0xb72017c6d5055e 0x2cb4426884b0ad6 0x19bc1a582b70476) (w 0xc5418682b31006 0xf2442489dd0d3a 0x240c01787ed10a2 0x194c36a8505055e))) (q (q (w 0x3462017c80b0cc2 0x13a42ae42dd8b32 0x104c2308b051552 0x20d436a87e7106e) (w 0xf442fc402f805e 0x34c15788168617 0x18409943c9813e 0x30d453b87dd01ea)) (q (w 0x166c08284c1061a 0xf2468c88050c62 0xbc159809f0fde 0x48453b402f8daa) (w 0x34642cd802f020a 0x2002017c6d5061a 0x13040174105953a 0x13b428e402f856a)))) (q (q (q (w 0xf2636a84690982 0x23e2073c4e901cd 0x16a4350452b8c2e 0x12cc21f455d89ae) (w 0x17141b68bb2887f 0x272445b84448d07 0x4d400981308eff 0x19142758d488fcf)) (q (w 0x14dc01381da9007 0x14a423f48058306 0x14c144447f8c7e 0x12dc218480b980e) (w 0x206e31b8387150e 0x22d2411c2f315ed 0x36448848b18aee 0x22d624d837e81b3))) (q (q (w 0x109c01c80170f69 0x22de09881370856 0x232630e862708a9 0x23e6414809f104d) (w 0x23ee3a487c10b15 0x177a487c5710a6d 0x13ec50d4911951a 0x14dc5a286f29283)) (q (w 0x27424b9c57b0c5a 0x11a4290499f8b1a 0xe5e1cb8c7e9347 0x3012459c8b309b9) (w 0x35450149b18cc2 0x2faa4dec26d019a 0x5a432283d307b2 0x27760668d3693a3))))))))) (q (q (q (q (q (q (q (q (w 0x3344fac40b084d 0x286e11d81cc9407 0x268e36484eb1345 0x1522513ca570491) (w 0x10ca51dc54b15b6 0x12ec28e4a418976 0x29b63d084a694af 0x1bbc20684d917e5)) (q (w 0x33c06980c9094e 0x28bc1ba47a18f42 0x2e0c4e08678945f 0xca415649c18b02) (w 0x27a253bc64d0242 0x119c22a4a7b8242 0x44c4784a818c82 0x160c33b48f188d2))) (q (q (w 0x156411885d09527 0x1ddc51d42318abe 0x15a440e4a3b8f06 0x229627f88a4903b) (w 0x17a2554c4eb1501 0x2a2256dc3e9048e 0x2792544c63b092e 0x11b452041ff83fe)) (q (w 0x17e431b899493cb 0x199c56c49958bf6 0x34fc2d489c89483 0x2bbe06486e495b3) (w 0x14ee29d8c8f01b5 0x145a57bc4a110ed 0xdb42204afd8946 0x2c1637382a48883)))) (q (q (q (w 0x2a1a586c4c50861 0x2b1422d8487079e 0x11521e7c6490826 0x116e324855907aa) (w 0x2b3a243c4e10a1d 0x12dc4bf404f809e 0x1eae29487aa89c3 0x1b9a4bfcbf50bf5)) (q (w 0x23841514b1b85e2 0x18b4294890e91c3 0x2ca627b8a86921f 0xd2599c4b30869) (w 0x3a44f2403586b2 0x7c40f7829293cb 0x29be3628a6e83df 0x231a5a0c39d070d))) (q (q (w 0xf2c29048c78b52 0xd7447782ac969b 0x23be2a58549031e 0x28ee6018a691475) (w 0x3a534c3f3070d 0x292c5624b538232 0x2df62338b6696af 0x148459183c71681)) (q (w 0x1ab444986671502 0x2aa2290c6db09d6 0x119c3108b7715da 0x2d345684aa989d6) (w 0x1b6c31686c11552 0x2aa627584670c82 0x2d9c554857b0d81 0x190436d85210c5a))))) (q (q (q (q (w 0x1b061e98ce48a43 0x1b9a554c2fd0695 0x13fc0854aed84e6 0x2d361238cb49683) (w 0x2e1618b8319146d 0xe1a594c4fd1651 0x14c51743f987f2 0x15c4294847f0ab6)) (q (w 0x1b6c5be40538c7e 0x124e175849288ff 0x2d02517c56f127d 0x24bc5964b418c8a) (w 0x123c3144b2d84aa 0x2f605d80bd08b2 0x12241e780c10c51 0x104c05e8435086e))) (q (q (w 0x2f629486490c6e 0x2f2060c6490881 0x2e341bb43cf8016 0x193422f444195ce) (w 0x202c1ba44898242 0x191c558448f980e 0x18242058b049017 0x2c163638b3695cf)) (q (w 0xf2c1e388931119 0x118c2098454911b 0x1c2457148938c82 0x2b8e27e83868e13) (w 0x2412596c6d31659 0x19144474b7d803a 0x1afc3228a4e911f 0x223e35f888e949f)))) (q (q (q (w 0x296a51dca131475 0x296e2df84fb0c8a 0x1a7a060c56f0181 0x15cc64345b38b66) (w 0x1ed4212469f8a52 0x19145584b8b81a2 0x2d0e1b98b429563 0x2e3613486dd1a3d)) (q (w 0x3a44ec0ef1139 0x2ee5b58b610176 0x2d863c087611ac5 0x24aa270c6dd09c1) (w 0x12cc47e492b8966 0x2e3e31b8a7e91fb 0x25925cac089014d 0x94e12987d105fa))) (q (q (w 0x29fa4b2c66715a1 0x29f2568c63706b2 0x8d448c4a7d8d8e 0x2eae33086b11792) (w 0x118c59380bb1581 0x47c1b740bb8826 0x8d611a85d086df 0x11ee294857308f5)) (q (w 0x2c9e01683a706b5 0x234a577c0cf15dd 0xb1e16380cf002a 0xc963e883250fad) (w 0x514156809902c1 0x81c1d747d784f6 0x4160828132840f 0x189c1ae8d1b151d)))))) (q (q (q (q (q (w 0x2a3e090845908ae 0x24da581c6391605 0xd5c29c49378832 0x5c25e3c6390316) (w 0x61c5e841718c96 0x29041c34bc98c72 0x3b40074a418b8a 0x14646b44bd181c2)) (q (w 0xd2a28cc4b7075e 0x104c22f86ab0d4a 0x158c4da851908ee 0x14e401581b30c96) (w 0x2f0415786370a52 0x18a435482ac8a33 0xebc03480728d4b 0x7fc28c846d11ce))) (q (q (w 0x14e4102802b031a 0xe1c1578637150e 0x4740d985291782 0x313423c402b801e) (w 0xab431382b508ea 0x26d408e802b0656 0xae00781b30c96 0x7ac19a827b02e1)) (q (w 0x158c2e3802b0b3a 0xe1c0d985290c96 0x2a1c298402b801e 0x7ac23a859d00d3) (w 0x9ec15b85510b8e 0x28ac15686af0c2a 0x14a4325832b0d92 0x5fc3fe81ea83ff)))) (q (q (q (w 0x192c2b98587138a 0xdcc02881fe866b 0x3c01581b3070e 0x243c5a28b0683ff) (w 0x11dc23982bb150e 0xac1b982af03fe 0x147a015c2b5001e 0x2cbc41f41ff8746)) (q (w 0x207c03188168577 0x18dc0344519902a 0x52630a814880d3 0x161e426809f10b1) (w 0xeb41d383a1040d 0xd2411c42078756 0x32ba1d0c5c70d5e 0x14a41a485d30aa2))) (q (q (w 0x14cc102834a874f 0xe9c2948caf0aa2 0xab430a82af1456 0x14432581b30656) (w 0x81c0798ceb001e 0x167429482af0c2a 0x13451583a103d6 0x6cc19582ad04f6)) (q (w 0x3ce00780510c96 0xa443f580d31069 0x14e40ba82bb0a32 0x167407985290746) (w 0x9ec15b83a103d6 0x28ac156826b0c2a 0x6cc157864b0656 0x1340288373070e))))) (q (q (q (q (w 0x2c32079c2b5001e 0x18dc5438ba10c4e 0xe1c0d9864b01e6 0xae00780510056) (w 0x3ce31b8a870669 0x9ec299817f0719 0x192c19a86a5074a 0x52464885730a52)) (q (w 0x14401580f3083a 0x3c1c381b306e6 0x192c1b88b4a8057 0x2dc448740f38366) (w 0x15c42948a8700d2 0x19ec16a81fa8293 0xfac613899e83f7 0x18dc58f42058b1a))) (q (q (w 0xa8c10082a4840f 0x9ee5c5842a8403 0xab643f82231391 0x2d5219ac14502cd) (w 0x15cc39643a18d8e 0xe9e276891a874b 0x12a2052c6390149 0x13ec44643ab8cce)) (q (w 0x12a620a892a875b 0xa5225ac6d30969 0x191c16442958c5a 0x146628089d08593) (w 0xd22a8c6171161 0xdb422d403581de 0x1a9636987bc88b7 0x271a354c6d314f1)))) (q (q (q (w 0x3245f446ab8ad6 0x41609381048d5f 0x1f7a121c3cd0485 0x1934477472d8ad2) (w 0x234c0e088328f7b 0x18c069826d054a 0x2df421341c181fe 0x2b8455647fd884a)) (q (w 0xdec24e8aa519aa 0x89c3a24815880e 0x2d6a2fbc5f70ab6 0x2d2240bc6c50cce) (w 0x160466e481f895e 0x14fc4e4485985de 0x2524113855a8a7f 0x17ca113c6430c3e))) (q (q (w 0x15942dc88171aea 0xaac358488d8d8a 0x13940ed81b908ba 0x241c380270cce) (w 0x17f41f783f506b6 0x9742c8828502fe 0x15940f2888d12e2 0xc9c35940278d8a)) (q (w 0x107c01384f30d8a 0x9c19341b980c6 0x2e1a142c063083e 0x17040f5814b095e) (w 0x186c0dc85bf070e 0x107c013828513f2 0x9e362806309e6 0x13cc01386c507d9))))))) (q (q (q (q (q (q (w 0xaa013c027097e 0x2f040ac800d0012 0xae1c183810a52 0x23620a5c6c90a3d) (w 0x14f435188130382 0xaec5f1802b104a 0x9c21e85650c9e 0xbe426f41b980c6)) (q (w 0x7b4187881304da 0x56c17782e5071a 0x101c47580c702aa 0x27f432782bb0aca) (w 0x9c4128be30a52 0xd3459383a300c6 0x2f8c015841f0372 0x1594013864f0576))) (q (q (w 0xc2015c43d00c6 0x12bc5c3820b0c26 0xe340bf8387028e 0x3d45d983370b8a) (w 0x107c222888106ba 0x2f8c279802b0a52 0x193c20385650576 0x14720dcc063004e)) (q (w 0x248430a8d870d4e 0xe1c1ad8475095e 0x1441e880090572 0x2f040d48c9102b2) (w 0x13448041c18a52 0x1bea105c375070e 0x204c13580ed0c72 0x50c48b82a1001e)))) (q (q (q (w 0xdc42ad8163031e 0x5fc10585c507a6 0xaf418a8327067e 0x14a41ae8bb101ea) (w 0x13340e088250c86 0xaec5f1802b0372 0x10f420f809f0aca 0x58e03180270c9e)) (q (w 0x18e4105cbd10df5 0x245c150881304d6 0x5fc4c88165062a 0xaec2b28337071a) (w 0xa165f185290c9e 0x204c31c81810415 0x193c15d826b04da 0xa9407a82848417))) (q (q (w 0x6ac0d385c50416 0x58c2af8bb3031e 0x6e426681c1104a 0x2f8c29486430056) (w 0x107c21e80270576 0x18c2b2864f013e 0x366409e87c6804f 0x1e5c3c887190f02)) (q (w 0x82c150860b062e 0x101c0c781a7187a 0x56441286550a7a 0x159432782bb087a) (w 0x27c4208be30a52 0x326c305402b80c6 0x1a8c0c0881882c7 0x82c40981e50c72))))) (q (q (q (q (w 0x1dfc26c816304da 0x10f40ac88250056 0x14f429482bb0aca 0x195468b864f17c6) (w 0x18c04f88411aae 0x604410402b880e 0x56629486390d46 0x9b4412811d0e49)) (q (w 0x564409816304d6 0x240d5877f09b2 0x195468b8d570056 0x2f8c42088430a7a) (w 0x193c04f841f0576 0xae0318565080e 0x1faa0acc09f1081 0x204c64c893d0582))) (q (q (w 0x9b40dcc037080e 0x1dfc26c81c182c6 0x195468b853d0aca 0x27c42084071aae) (w 0x3540dc420b80c6 0xac2ea8815172e 0x195468b8037004e 0x27c42084071aae)) (q (w 0x14f4105818f187a 0x109c24e81c08373 0x195468b853d0372 0x101c04f88411aae) (w 0x70615788128373 0xca40b8420b904a 0x12740b1826b104a 0x195468b853d084e)))) (q (q (q (w 0x101c04f88411aae 0x16cc26c837e850b 0xa145e282ab8f96 0x345c6ab81b90416) (w 0xac2ea84070caa 0x210401b853d004e 0x6e60138843013e 0x326437480b51761)) (q (w 0x7b43c740b58f06 0x20942c48111154e 0x35c1438b2b19ba 0x133447586070f72) (w 0x24140b187410e16 0x355c68b82ab1196 0x210c40a87eb0caa 0x17540318565080e))) (q (q (w 0x14a429e80270056 0x343a002c001000a 0x133468b87fd0dba 0x210c40a88810caa) (w 0x49c07e8bb106c2 0x193c20f843d000a 0x9c01585d5080e 0x133436e851c800b)) (q (w 0x345c3fe88cb092e 0x210c40a86551aae 0x9c01585d5080e 0x107c09384750a7a) (w 0x3a06bc64f087a 0x133405a801101ba 0x1ff44658163092e 0x1fac32a8d571a2e)))))) (q (q (q (q (q (w 0x1406b8843102a 0x9c01585d5080e 0xaaa002c1b90a7a 0x1442040b59afa) (w 0x49c3cd4005813e 0x133424b841f087a 0x345c3fe883b0a7e 0x175440a8d570caa)) (q (w 0x101c01388430056 0x1404f88410c9e 0xacc4b840d780c6 0xa3a06ec063000a) (w 0x355c136829d1906 0xb1440941b9880e 0x1fac06e88250372 0x20543fe837f01ae))) (q (q (w 0x210432a8d171aae 0x175400289711086 0x27c20380270056 0x7e4493400580c6) (w 0x24d2013c2f319ba 0x1d043cc87c9094e 0x3408d848a8057 0x298c0e440d78c9a)) (q (w 0xb5c16a82a281bb 0x16344d089da8237 0x2e020dcc6310da6 0x2f6c2fb428581c6) (w 0x14a4324818b0302 0x18e42b783eb0ce2 0xa1e2bd86d68303 0x65c1ae89b51075)))) (q (q (q (w 0x101c152893d031e 0xb0c14ec0ff04da 0xb2c40042ab907e 0x17c06881328573) (w 0x200400282aa8583 0x27c02188488557 0xb5e58e88b2858b 0x2722172c3b91aa9)) (q (w 0xb621b0c3b7076a 0x15942c688790da6 0xb665f1897104ca 0x153a1dbc75706fd) (w 0x2f2a1f6c21b0446 0x171c4a4445d89f2 0xe9e1d388308917 0x2b3a26fc5471189))) (q (q (w 0x1ec0f5437586ea 0x199c27c86b08a7f 0x17de0bc86f08a8f 0x6c4200804d0471) (w 0x131c54541b18ade 0x2ee438981068803 0x1824204840b06fe 0x4c43f08136820f)) (q (w 0xdfc4798afc8c27 0x19c667f84d3099e 0x24d2351c4d50559 0x64c2a546a7892e) (w 0xd5421946d78b4e 0xa1e31682868df7 0x132e1c083850995 0x1f041bf858919a9))))) (q (q (q (q (w 0x19540fd89348e17 0xeae36483aa83f7 0x1a3212dc12104b5 0xe3c33b47198c2a) (w 0x21a392c4a30a1e 0x2b242a640878da6 0x18242028605054a 0x123e1d0848e8a9b)) (q (w 0x147a3a0c6670f39 0x13be36e83ef09de 0x289a3abc38512c9 0x7ce2ef85e703e6) (w 0x1dfe07f8cab1961 0x1a1a06ec19101b9 0xbec40946a58d4a 0xc1e183881285f7))) (q (q (w 0x36a3c7c39112b9 0x15bc5814791950a 0x199c35847998a52 0x260c06c479b8c86) (w 0xbf4129869281b3 0x1f06259889e8d27 0x53e0a78afb05f9 0x29a3e3c32d05f9)) (q (w 0x22bc19a40a796ea 0x2d0a12fc7d104be 0x9d45764335822a 0x13546ab88ca8fc3) (w 0x1d5e27a87568ffb 0x306240cc0d3182d 0xd04457832d0b22 0x20d40698a609043)))) (q (q (q (w 0x1f6465988371112 0x209440086d91566 0x20da43cc57b056e 0x206441a88891966) (w 0x208443c4881832e 0x65c2bd888105de 0xadc41286d91076 0x1a4440082c3107a)) (q (w 0x21e62f585d29043 0xbf443c89630695 0x2c3c29485a10b7a 0x193c32a88210a22) (w 0x20f431686d90506 0x199c1c345118586 0xc9c6538b891043 0x17d42fd893f0b22))) (q (q (w 0x15ec31e86d913de 0x252431289d28bf7 0xd2c1308ac710f2 0xbf419885c10506) (w 0x1b642bd85fb0b82 0x20f428888430c5a 0xe1a288c2cb0586 0x130c2fa85fd0796)) (q (w 0x1aa4596858d0962 0x1b6414e88350af6 0xc3426445f59002 0x17d441b86d91112) (w 0x144442082cb0af6 0xb0c31682b7104a 0x132616687eb107a 0x20d441b82cb0555)))))))) (q (q (q (q (q (q (q (w 0x206a288c46b08ce 0x12ec5918c1109ce 0xaac41a88b90c36 0x1444165857b0db2) (w 0xb3426487eb1072 0xa1c41b42ab907a 0x132441c883d0556 0x132615b88248557)) (q (w 0x4ac0e542ab8556 0x3dc07d8a0d11a6 0x65c48b8ca3062e 0x21fc3928bb88a23) (w 0x8922bdc655004e 0x8742d7819d12ae 0xb1c3e945f58632 0x89649d82248bf7))) (q (q (w 0xc6410e85af033a 0x33c656831e8c37 0x1c943c0891d0ec2 0x112c300840d06be) (w 0x67464784470d2e 0x189613680ff054a 0xc0a354c2f1148d 0xa94151811b0436)) (q (w 0x206e1c98ade8f03 0x3542128bd90cfe 0x1284699866d0c02 0x279c35b487984da) (w 0x10ac00f8ade9103 0x2b7a444c8d312d2 0x254c21581790f1e 0x18243008bd90cee)))) (q (q (q (w 0x582446c4230942 0x33021ebc16507ae 0x13ac126489f84e2 0x21740028850849b) (w 0x22e61958b3e9163 0x232e42a80051091 0x2e323c4c7890fad 0x1f5e36e8ab310b2)) (q (w 0xcec56383450f11 0x1f5c08b800f023a 0x13cc42189c90b42 0x1b74194851f099a) (w 0xfd41c0802f1082 0x21641d7433b896e 0x210c077808102b6 0x147c1aa84b709e6))) (q (q (w 0xfd401788410dba 0xcee41e833b096e 0x3c0638b7f0871 0x59407a811d020a) (w 0x45c25481470c1e 0xacc273851f07f6 0xebe20a87eb0dba 0xebc1c383ef0165)) (q (w 0xcec19486dd0976 0x257a059c2b5107a 0x109c215878f0812 0x19544b4867b03fa) (w 0xcec45c88428677 0xfbc274851f092e 0x20dc01788410762 0x1b740598835000a))))) (q (q (q (q (w 0xaf422f433b907a 0x207c1fd810501ea 0x1b7462783870832 0xcec19484ed0fd6) (w 0xacc157881301a6 0x1441b864d107a 0xad405988350fd6 0x4161868ab28167)) (q (w 0xaf6369816d0fb2 0x20d423c80d319c1 0x48415788130956 0x133426a88370c9a) (w 0x1fac19482bd0a26 0x191c5a342af9072 0xabe36982af1086 0xabe15784970df9))) (q (q (w 0x1ad42198b8f08ed 0xd2c0ad826904c2 0x128441a8497018e 0x20e419482af1082) (w 0x2acc53087d8857b 0xca41598801057a 0x4da15ec8390fd6 0xacc400433b953a)) (q (w 0x1f640b6833b075f 0x124219dc7eb1072 0x4d414c8a05022e 0x10f45c7816d06b2) (w 0x1f642508835092e 0x1fac06480cf018e 0x2b5a1fdc801153a 0x5541bf8353028e)))) (q (q (q (w 0x10cc09a86b51a02 0x2a741fd883708ee 0x31c06782b31002 0x1fac3ec816d0676) (w 0x20d424d84a3092e 0x210415e83090942 0x29c219dc839055e 0x2a1c046c1ad011a)) (q (w 0x10d41428415001e 0x26521fdc3590c6e 0x8e221cc3f30b86 0x312045c1ad0116) (w 0x33c44af40c584fa 0x210c411865519ba 0x16f42e0826b1076 0x3c0d6808b174a))) (q (q (w 0x26dc21c8a87018a 0xd641fd8477085a 0x126c25184970652 0x95417784a1106a) (w 0xacc40082bd05fa 0xad415788410676 0x2cc41c82ab107a 0x10cc53f8476818b)) (q (w 0x20d431b8497018a 0xabc42088390942 0xaac41e80b3056a 0x5dc01b891e818b) (w 0x3c138826f02f2 0x38c077828f0526 0xacc40080c5018e 0xaf417782fd0426)))))) (q (q (q (q (q (w 0xabc42084a1106a 0x20e4155883d056a 0x9bc67940c58166 0xaf666e828f0b12) (w 0x236c39f898f1529 0xaf632a82bd05e2 0xcee26b85b11391 0x1f645b0808913c1)) (q (w 0xfec53083ae87f7 0x48c19d895f0cf2 0xa6415e86a3106e 0x195424d84a30652) (w 0x210406286c71086 0x20e4155883d055e 0xfee15a87eb0166 0x337421cc1f90525))) (q (q (w 0x210c1fd849185e6 0xabc42080c50d8e 0xaac41e80b3056a 0x1f64530880087f7) (w 0x3a254c26904ca 0x29843ec813b022e 0x125c17782b31002 0x21041fd84a1106a)) (q (w 0xad43f582ab055e 0xfee41e80b31072 0x124415e833b12bd 0x128c14c83fb19ba) (w 0x31436388430936 0xaac41e82af1082 0xaf615a80b31072 0x20dc08b8ad1001d)))) (q (q (q (w 0xdfc37880370bb6 0xfe219dc8011506 0xbf412b88fd1532 0x95e134813b00f2) (w 0xbf40a2853f02b5 0x474044808b02c2 0x9a42d08257001e 0x14243ec89c9022e)) (q (w 0x324159833b02da 0x195415e80c7019e 0x20d406286c71086 0x125c25184a10936) (w 0x20f415788410652 0x1fac05988390556 0x1ec579408b856a 0x84c35181eb140a))) (q (q (w 0x19ec17882f30e8e 0x29540a288430caa 0x316377815b02ae 0x8e42e0890b1085) (w 0xbbc17e81ad0126 0x20041948299018a 0xbf44ea40c5806e 0x5a212ac255158e)) (q (w 0x11dc27e80970242 0x5140f58433070e 0x1f0403f802d0102 0x202a016c15b02ae) (w 0x242c2898843099a 0x5b401682ef0612 0x31400782570fb2 0x34c0648835022e))))) (q (q (q (q (w 0x210441c87eb0652 0xe1a03fc255055e 0x1ec03e81eb011a 0x298401687d9001e) (w 0x51c0a1888d106a 0x338c0ad8157028a 0x2104194825500fe 0x20e4155883d055e)) (q (w 0x22c15a87eb0166 0x2b8c23b402d9002 0x10cc03d807d13d2 0x20d4530834d0fb2) (w 0x3c08e888d0042 0x55c03a81470286 0x17c0bc8ce302b6 0x21040168011019e))) (q (q (w 0x20e4155883d055e 0x22c15a87eb0166 0x133405340219002 0x4740b08169029a) (w 0x3bc3ec800f0112 0x20d42548a61022e 0x210419480c7111a 0x20e4155883d055e)) (q (w 0x22c15a87eb0166 0x4741eb402d9002 0x2a455b815100de 0x1d61f980911532) (w 0x1f643e084c5070e 0x22342548a61106a 0x1fe40087eb107a 0xf9c28984d112bd)))) (q (q (q (w 0x2363f587d902da 0xec4046826900e9 0x20d43e084c5070e 0xbcc49a807f01a6) (w 0xca432a867b05de 0xaac41e82af1082 0xad43f580b31072 0x1d601680210116)) (q (w 0x20d403fc0d31119 0x191c08587bf098a 0xabc42080751086 0x2cc41c82ab107a) (w 0x8440082b50fd6 0x860e082b3005a 0x333a016c2c510a9 0x1b0c2e84075801a))) (q (q (w 0xd4c2cf408b8db2 0x14a4316890f0a66 0x83a046c18d0ae2 0x25e4418533041a) (w 0x13e1b9804f1685 0x24da053c6cf16cd 0x81459d40c58502 0xa52085c47b0aa2)) (q (w 0x1440b44147840a 0x8360678cec82a3 0xe6c04585fd0ba1 0xcc0f2835b0702) (w 0x18b437985d3197e 0x22e31681468067 0x51e14780c91901 0x3a107c4e50f35))))))) (q (q (q (q (w 0x19c212bc13b11ae 0x131c56042698de2 0xdb427e845e852b 0x21044818836855f) (w 0xaf64748b248567 0xb1604f89891081 0xcee04f8bef1081 0x22a215fc2bf02a5)) (q (w 0x3121cdc35b12e6 0x31638883870016 0x174456783811401 0xa5a1c0c529137e) (w 0x1fea072c27901ca 0x133c3d7427981d2 0xfce36d83fc87cf 0x10c21fcc6d916c9))) (q (q (w 0xfee317841308c6 0xff61c388e90df5 0x26f2254c4ff16ad 0x9b415182a1007e) (w 0x24dc1738b16896f 0x2c82273c62b09ea 0x156a13fc66504fe 0x9464b081eb04a2)) (q (w 0xa9a29fc115001d 0x1d122a8c2a30fc2 0x171459e459f8ba2 0x14fe29f8ac48b63) (w 0xa342e1c2f31635 0x14fc0868ac48d6b 0x14fe0898a44821b 0x52652083830291)))) (q (q (q (w 0x224a36cc6c316cd 0xe02379c36d09fa 0xa6431f822d0b92 0x232116c5710992) (w 0x3542e1438183ca 0x105459946fb819a 0x80e10185d28e23 0x2eaa167c2cf121d)) (q (w 0xcfc0b345d38d72 0x1ec37b4167811e 0xb3a19fc16702a6 0x2462167c5710a52) (w 0x15023c4c5c509f6 0x154615185510b0a 0x9ea3d7c5a90f91 0x1ae420147d788a6))) (q (q (w 0xc541a744038cc2 0xd3e1368917054a 0x18ac45187671755 0x1d414047678d9a) (w 0x1a24590823105c6 0xe1c331848d1802 0x132414c805307aa 0x1b342b885290c56)) (w 0xb0c14184730ece 0x1d631f8a23024e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,123703179010133),(3,220453289377796),(16,12281913456),(17,8117540273316076634245),(19,572025875844210733),(20,120958896783493),(21,21104030014089462360109902238228889646),(22,1139537163924217958),(23,16980385975),(24,9003056067342853505173),(25,42208039777969062192707651829891399845),(26,959356890315292805),(33,139102516093015),(39,40878466961410820707946165641032302727),(41,77380440005868694546383062),(44,144128933447737351),(49,66527433515093),(50,1475820599486753849348),(52,8707908162163903733966),(56,92369178460297),(57,131956429430928),(58,5132066193687131058148493034684620),(59,3837138962656239214599),(63,37783064370525569305354265),(67,1139543209628106938),(69,77380587629366378084597928),(70,5111783786803857598217099603673220),(74,999912929481638023),(75,9003056067340236177556),(76,113260906021007),(77,69827377356839),(79,16979255381),(80,75264155684703894810968198),(82,1062973771169046661),(83,139104932913368),(86,9335092931777203462169),(88,4169432591649823129647),(89,123707340038256),(90,123315119578146137243762764),(92,9335174030110903410785),(93,1121518367771648213),(94,69823546729544850930294916),(95,5152341178370925285346085134778534),(96,132506655056079),(97,100067639189659),(98,23112737964108463971812826934081234555519362302120),(107,69521425950599287018021011),(108,232759024621528839717696741380),(109,3099287203109908037636),(110,3837170492802037260324),(114,9002970478057132163219),(115,9445746394417134690449),(121,9408879933364500881543),(130,1153060609002553489),(131,2576078971043255406898245378867224),(133,77380587606848379947745449),(134,8523395679932774555780),(135,10268893316),(139,14295687315),(141,33539064520726),(156,5963285945831363350983996258435077),(157,990909028627521669),(160,1139531663682142356),(163,18135842874295424141959174),(164,23295459122616877673595128083492011227808714260612),(165,1148541614937571536),(167,855787843116736653),(168,999908531435061383),(172,8322211925),(177,36876001039406278252265522),(179,1148539962515472529),(184,1040435979809603719),(192,596759038729724015453832396981),(210,418881500093194260),(216,72846562322396472862433415),(220,1139543210030760100),(224,1499188),(233,100067437764742),(235,633901773564598946642567602352),(236,1153061708514443439),(241,220455974060076),(247,29140346839060),(249,279807698175818431620207411216),(251,628947897750361596845895303334),(253,4686035995257410584622),(255,9445746397715199795397),(256,88859811125191751070040070),(257,73753035303655064600944808),(258,9335151512112766623956),(259,9224480049370997866674),(261,442420),(262,27203708975707365537128454),(263,9445881510652964200638),(266,2662693),(268,6715299436706505596949),(270,30239925592079),(274,38387453335714109019439118),(275,77078282337941882249027756),(278,5132066196407804497628614035407016),(280,628947897750361596845895565510),(281,1040455223477985427),(282,1144046262788145343),(286,563003834994483255),(288,119687825367244666030006296),(289,7711671372398875476134),(294,77380661380305078736838828),(296,4990047236500344189568828600254600),(297,120958158512268),(298,132505916547220),(299,990909028627521670),(301,77380661375799829842084023),(303,122057670140046),(308,309519165554809363059594805252),(316,1144031413340717080),(317,27808430148951558582378502),(319,9335174024611935772819),(322,1098999269854716051),(323,136905372737751),(324,140203907670182),(330,1139547609352544404),(334,75258842387315700040802329),(340,1010193228048634083570570797104),(341,2039920),(342,69827377741871),(343,9076838533990616522902),(344,72543814246061062355009672),(345,1040449173747597436),(348,2039848),(349,136355549347945),(350,9002984002601856123013),(351,623989487800145833646370226316),(352,382828509992763397),(353,2039860),(354,436896998315434009),(355,247727118711201797),(356,1148550411701772471),(359,1121530463137669284),(363,29017724939481407440912404),(364,1139537163857109097),(365,30829748429675369062522886),(366,16980385997),(368,69826371084375),(370,69827377619015),(372,1139538264241578148),(373,9076897086833086128283),(374,1022421581635739802),(380,391858251249393671),(381,12685000756),(382,1548462),(385,558479892791279653),(387,16980090932),(389,77380144848943670346965168),(392,563000534983155748),(398,174830805049398),(400,414377897445457925),(401,4648863265240792809516),(402,97316846575758),(403,17114325164),(407,9445881516150925017260),(409,140203840512216),(410,8523368657784918974599),(411,140202632241302),(412,1040432131183337622),(413,53332153114644),(415,77077212201577583012380817),(423,8191048001138672967718),(432,69827377635407),(439,9076798001593970188423),(442,4990047236500344315688310736748678),(447,224306412503116),(448,5111783786803857598217099804999812),(454,77077581330138582339649705),(459,4021822604766240997454),(460,1216014784571498502),(461,41875732791401024470091904507293532292),(464,17114734799),(466,127007888580741),(467,9298172441277567565878),(469,140202833830071),(470,9445881502405955821775),(471,1499176),(475,174278633439308),(478,1384500),(482,38387453479846891496267846),(484,139103322169497),(487,8523382169133892935827),(491,113812205420694),(499,53332421566486),(501,1099010816069132484),(502,468430990793498671),(505,136904701649109),(507,123709689569425),(508,1121530463808970968),(509,1121517267924459716),(510,8043753310768690528389),(511,77077839485464328715501702),(512,1139528917520515253),(513,9408979025201760682172),(520,14351972260597132320786),(523,139102718173331),(529,563003285440184340),(537,990910679573102740),(540,490925348289355796),(541,9261364524272049627284),(543,17114554581),(544,631423777459952433327488295118),(553,342311506039324676),(555,999917878962077846),(557,70126220951342823417462991),(558,140202430939286),(567,9002984003701568995476),(568,9445872504003532390573),(573,139103724478633),(575,136904701649111),(576,14757823148216879308818),(577,9445872513900344991932),(579,866596112242166784197556568142),(580,999917328870719671),(581,1148555909729673388),(583,140203907670230),(584,572025875709927444),(585,628949711360505988119847649435),(596,1148544913069760644),(597,16980517077),(602,1139544862318362798),(603,25995041347460474903658517),(612,2039862),(613,1135030266232471759),(623,38387195225429858958237718),(624,1085491219751674061),(627,631425893781221123969055908027),(631,1148550411231920335),(641,76775054650753708889129102),(648,38387232159432809629687833),(652,1148536116372553878),(653,8302025743848468627606),(656,1148554809278398679),(657,38387859393796452441759781),(659,26106183779),(661,1130522268155822230),(662,73753072152125359902728340),(663,140754468642997),(666,129757942939812),(669,215426956565512051909910904836),(671,972895730905170073),(672,68726725247027),(673,4501505510174120886311),(675,1153061708849963198),(678,609133602643964089856338354214),(680,309519165370229344977742381060),(682,139102651064473),(686,572019281593229374),(688,68725181653069),(698,140754468700334),(700,74357830281905344559308966),(701,314474552489441285133971152949),(707,1139547059529613432),(713,16980517069),(719,42207978933214922353554034462941364392),(728,9445881510652964102334),(729,110621398517234025747955790),(730,810742502202318983),(731,8264952076524132671509),(733,73752592545788292178264270),(737,309503447969474753250602401796),(741,1148555360443424943),(745,77078356174465470442488028),(749,391835709717291015),(753,139103322218702),(759,139104127500494),(761,9445818464106941382829),(762,4685941425712012869679),(763,15089675365617135403014),(765,14646962521644095184919),(774,1764713253186938012756388855562244),(776,463922444504342535),(777,15089828488004130512916),(780,77380661375804228358357142),(781,572013781216280623),(786,2555893126203350765299276764848153),(815,1153061707238989974),(821,74357940935341591244529842),(822,563000534983155732),(824,15053106176229332672544),(825,1148555359436914863),(830,140753663434968),(833,9408884439714182652111),(837,1153060608667254972),(839,382838957635182617),(841,990895831602266248),(843,51682885181459),(847,127008022798471),(849,572025878663061551),(850,633901773896676373714496520399),(851,121504558719084),(852,68725651234869),(853,4464607518426269147177),(855,29139474259987),(857,1153061708313116862),(858,2535437389880892163793880449433604),(861,1139531663681945745),(862,4058752127208035393543),(864,15436669071),(872,414377898989232148),(875,4169432591651031081001),(876,140204444541144),(880,247720521641435143),(881,213856219611140),(882,216055242866692),(883,17531453724441157293981700),(884,218254266122244),(885,104463134875671),(886,213858904293420),(887,222652312633348),(888,224851335888900),(889,1121523315238412495),(891,140199880671404),(892,2292152472784079615701248995540996),(893,309510701745762383706624155669),(894,16980517084),(895,3186959),(896,572024230469156911),(897,982941922646356913473246666773),(898,3318031),(899,25389656068923175989297158),(900,3837386691972967055367),(901,123315045791160495952724012),(903,3252503),(904,1098998720098902164),(905,3350807),(908,9335178530961013309619),(909,5071211541165059901782640270147739),(912,999912929481638033),(913,3318049),(914,563017030140936269),(916,3219749),(917,3252517),(918,4685981958108659130390),(920,3350821),(921,3186983),(923,3252519),(924,3285287),(926,436900846203306001),(927,216057927548972),(928,140202833830103),(929,217707194990636),(930,609138438975003871658447847592),(931,222105241501740),(932,224854020571180),(935,2231322579063310783879495375011844),(939,77380661402831324217827543),(940,3187007),(945,3350847),(946,18135842856281025699545094),(947,9408979025203304341724),(948,3219781),(949,3252549),(950,98530332310453589293457414),(951,15101305038),(953,3187015),(955,3252551),(956,3285319),(957,3318087),(959,4685972942113311342617),(960,4575067280097163911190),(961,217709342736460),(962,14942268070955837972498),(963,14647120165776485146642),(964,77380661434359820211380431),(965,3542180230654153293840),(966,1153060607593504956),(967,68727664648261),(968,257516917532217056534332588038),(969,27381252195),(970,26374619235),(971,27112816739),(972,132506654777517),(973,9445881510652762874046),(974,140204511600855),(975,140203907670055),(976,8214690355266556165292223898001429),(978,283758665985802284),(979,88253540411943916274876420),(980,3318111),(981,1044962120432017574),(983,314474553079813667132507897902),(984,4169432557562009690129),(985,4949373463455723035298053954412565),(986,3136320334185749331972),(987,382843355748802580),(989,88254721026087579625398276),(990,4381532846036382140717100620898402),(991,17114587340),(992,120410818969748),(993,33854018585810625662386222),(995,1564861),(996,37783101318059662709833774),(998,31131979875570177766735876),(999,74356280566225577106915463),(1000,12483698833),(1001,1787959290313760772),(1002,140754468741294),(1003,227806659780211144266874929156),(1007,38387564205356124442271766),(1010,140754468946125),(1011,17593863946245),(1022,314474552673922236670552981580),(1023,32989308690452),(1025,1148557008301646014),(1026,73753035303652865040760965),(1027,15089860038491833032708),(1028,572010484829118496),(1030,4685981960860659482665),(1031,1080943082923106385),(1032,314467601055266492132563820548),(1034,563011532180086869),(1035,1148550411634614491),(1036,4612122914324513988633),(1037,504463086280081412),(1038,4685981958111276490793),(1039,1085491220154376400),(1040,140204578554060),(1041,562979093835259945),(1049,30830818381368988665061396),(1068,130304812507261),(1084,37783064370525569775231029),(1085,8855473083358559150134),(1086,382835107532316694),(1087,69827377741886),(1088,631423777755140872551546732710),(1090,563009333223923780),(1091,110621398472192531379150926),(1092,2535578526833688868107797263646740),(1093,382838957366747161),(1095,140204712845519),(1096,391843406298685460),(1098,1153060609002791125),(1099,5050929127934815293999836757803145),(1100,563003285574426692),(1101,51682885394454),(1102,14295408774),(1103,549493036447866899),(1104,34088551882774),(1105,1148557009912430812),(1106,140204511797463),(1107,9408839395470833500310),(1109,69825095983126),(1110,51682885427219),(1111,1564844),(1112,9371959417022582866041),(1113,3542202753600629358668),(1114,15053106167432971141196),(1115,27808430148951556166459412),(1117,1148541614937571544),(1118,4464621033075656753200),(1119,119307280056406),(1120,631424986976148929156377723030),(1121,3837386691973973352455),(1122,572017632124526614),(1123,2576175538829833489089161882615852),(1124,999917878962077875),(1125,8486515701484524347494),(1126,999903580948422798),(1127,3172948079714691497988),(1128,12483698857),(1129,30240126828564),(1130,1153060609002799292),(1131,120960574783635),(1133,3320765255823988736044),(1134,567488191758958631),(1135,1153060609606779061),(1136,4648854256392002174998),(1137,69825498669118),(1138,10402971780),(1139,121510666346702),(1140,14832804046),(1142,9297843613625530097688),(1144,123709488152729),(1145,1837530776884428881),(1146,9335052421375286984858),(1147,1253416),(1148,1139528367697477686),(1149,4575283464424686731308),(1150,120410818642060),(1151,2555799030065094259274660068925462),(1154,405366852517666820),(1155,414377898519330841),(1156,121504424476732),(1157,69827377725500),(1158,73753330478607133639844046),(1159,136904701411492),(1160,2292179711696996144672912345350188),(1161,120960776315013),(1162,4132561606655657492524),(1163,34088551882790),(1166,31133160660864922755940356),(1168,76171329727821077353693380),(1169,508960090381033489),(1170,91812912316438),(1171,32989040255012),(1172,327704),(1174,16980336855),(1175,16980091054),(1176,130300517498972),(1177,130300651741276),(1178,69827377856604),(1180,3800421130838347161625),(1181,69822679752751),(1182,391858252256043033),(1184,140202699579596),(1185,69823731201487537983512728),(1186,1044959372659425413),(1187,495453140528291910),(1188,140204578291884),(1189,4685909891719534927897),(1190,1253430),(1191,30240126844950),(1192,508960090515308561),(1194,140750106255527),(1196,3099161103420054618116),(1197,436871705521209361),(1199,4132561614353581309996),(1200,1040433780048076967),(1203,382836208453320729),(1204,563009333223923732),(1205,68725651431484),(1206,32989040254996),(1207,563003285440069692),(1210,9003056067342383816868),(1211,382843355278901268),(1212,382835108740366361),(1213,8707709976289488437393),(1214,79172421296209),(1215,5192893617573409778599405383106694),(1216,137451571470517),(1217,423386197420032007),(1218,571987392802971689),(1219,122058542596243),(1220,4612122915425703338009),(1221,851227062508625945),(1222,563003286044188704),(1224,13826097307),(1225,33854018585804027250196524),(1227,140754468331687),(1228,1787976884513071108),(1229,1148555359906676919),(1230,391843407506776071),(1231,139104396042404),(1232,1130537662727880868),(1233,1148541614467711129),(1234,563017031214342189),(1235,4649007398023202455628),(1236,743140671451734041),(1237,563003285440167968),(1238,572019281995980887),(1239,4058752127208035762198),(1240,140204713058492),(1241,572024230469492830),(1242,136904701427878),(1243,118209782145156),(1244,1148555359034204343),(1245,79167588868105),(1247,1144046262788087982),(1248,76171182140351086490263674),(1249,9445872510601608790204),(1251,4058752127206894788649),(1252,69827377872990),(1253,1153045214162247888),(1254,9445818456959042117839),(1255,1153045214363582679),(1259,126451958226985),(1260,1099002564899086405),(1261,1153060609606951100),(1262,1787975784867209222),(1263,558480992504234021),(1265,572025879736934494),(1266,123709353918617),(1269,4686017992406793510960),(1270,1315075283132653589),(1272,131951059410985),(1273,1139534415213011092),(1274,50583239294995),(1275,69827377872958),(1276,77380661402831873436532908),(1277,37783101318059662709923844),(1278,131949516365865),(1279,14429888659),(1281,50583239565331),(1283,2287643990609495269397),(1284,4575283472122610548780),(1285,490942942623146004),(1286,314454301432251563378183651334),(1287,34088551653395),(1288,53332421550148),(1289,572010485097603104),(1290,1153061709319692478),(1291,17114833111),(1292,12818825270),(1293,797194311400996872),(1294,999917327528108167),(1295,4685972947613352853567),(1296,1842001386330562566),(1297,2039832),(1298,14967038156),(1300,1148557009710989502),(1301,1130507972356915350),(1302,140754602655920),(1303,9445818464106874249392),(1304,117661570228367),(1305,508960090381459488),(1306,4685981960860727042128),(1307,274751466596843564),(1308,4612172457768168833068),(1309,21103786617748996635670169237431427104),(1310,567488191557648428),(1311,567488191758975020),(1312,5172623589183797945817185302184114),(1313,1315075283132653581),(1316,9408965508355497582782),(1317,14429642884),(1318,69827176046639),(1319,1148557009979424983),(1320,4990064567963310287404147288637574),(1321,140750106263724),(1322,140203907317936),(1323,1153045214564909269),(1324,4132331908230449299472),(1325,1148557009375387855),(1326,34154294447124747430969348),(1327,3837386676580274069545),(1328,436871705521192977),(1330,68725651152941),(1331,382828510462550021),(1332,1085487370991141009),(1333,1135029716073300092),(1334,14942295096402295554124),(1335,77077913376038260135559344),(1337,2515249074903823188992562502352900),(1338,96114288681857373186736174),(1339,118209782366374),(1341,999917327058567313),(1342,1148550411634589886),(1343,9003002018100078477460),(1344,9187491980683735875782),(1345,572024229395554336),(1346,468396903785209861),(1347,119861063303365),(1348,959382182505652317),(1349,990910129817288885),(1350,34156250045217882449068076),(1351,4990022473165680848059291466006631),(1352,972895723387936791),(1353,563017031214661709),(1354,572024229395554366),(1355,69826370846779),(1357,1085494518219399313),(1358,83572547723273),(1359,69826370822199),(1360,3579060193706555678737),(1361,76473450268042321884119185),(1362,68725584339004),(1364,140750240481454),(1365,9076798001594171441302),(1367,16980353230),(1368,1148550411030552748),(1369,1153054008510218385),(1370,1148557009711145149),(1371,936845489248256133),(1372,1153060609002537147),(1373,1824027674583752780),(1374,1783495277937418316),(1375,1004420928631717972),(1377,14967038078),(1379,16174760113),(1381,9297978721614351212598),(1382,120409140920460),(1383,609136625549358428175966994566),(1384,990910129816895621),(1385,990904630581035153),(1386,792713258406576263),(1388,4686036006805034360880),(1389,4169450606599229218833),(1390,200665972908036),(1394,2089231806845254059076751080964100),(1395,210474894029341685010047090692),(1396,42374132388109497791028127430919815206),(1397,131407076188294),(1399,1769943792292634630),(1400,102266125279367),(1402,140203907670193),(1403,9372080965826292457557),(1404,1148538315932745878),(1407,609136020532996765652402487430),(1408,4612176961917619044372),(1410,1148555360108077278),(1411,136905037242564),(1412,9076770979996407218326),(1413,17114833109),(1415,136905171460193),(1416,4464575966839121977352),(1417,572019281391935567),(1418,9003002018649968648388),(1420,1153060605579886766),(1422,52232909922324),(1424,1126036811544150194),(1425,1121520017173348568),(1427,14228693133),(1428,122609976647877),(1430,16980517041),(1432,990910679573217428),(1434,9408924968812025708689),(1435,9445881521099398504670),(1436,441397847553171511),(1439,9445881516150522241214),(1440,17114734807),(1441,8523368657784918950023),(1446,4169432557562143907857),(1447,468400752277233669),(1448,1153061708313141438),(1449,118207634522244),(1451,1040453574210543748),(1452,1787953244006555652),(1454,9335178535359059959996),(1455,9076770979996205965462),(1457,9002984002601856114836),(1460,9076798002144061571207),(1461,1121518367436087431),(1462,5152341178370962201361577613508743),(1463,9076838537839242788999),(1465,508960090515251217),(1467,1130525566757953671),(1468,572025879736934462),(1469,120958427021460),(1473,138554573168781),(1474,4685756755037546512428),(1479,990910129817288852),(1480,1085480221950484616),(1481,140204712976573),(1482,936845489248239751),(1483,37782068160772245918105604),(1484,103913848496181),(1485,9445746396616023728281),(1486,9445881522748867059900),(1487,1108005919353659542),(1489,4169459613796068098093),(1490,7932955736241568268438),(1491,140204713058524),(1492,131956831232041),(1493,77380661434359821083853020),(1494,9076838540037728886919),(1495,1144046262788145329),(1498,71939646596776409689276550),(1499,1837528577726980174),(1500,38386715538020300621275180),(1501,252566971723193293342576549927),(1502,442408),(1503,1837535725022232626),(1505,9113790571682171748500),(1506,1842018980395655174),(1507,1062973770632175749),(1508,1017926228882399405),(1509,122060489080982),(1510,563017029805056045),(1511,238718270792957957),(1512,12147925126),(1513,131956831748201),(1515,14905541203348301398060),(1516,563000534513369133),(1518,391858251249369095),(1519,1153061699789250623),(1521,131956831363177),(1526,572025879535558743),(1534,140203907219517),(1536,1139548160853287132),(1537,508960089911697440),(1541,9261364524271848161428),(1544,1153045214430691535),(1546,1126004373065261239),(1550,73753182904654543158083781),(1553,3837386660635610390535),(1556,47833453633555),(1557,139103053717710),(1558,33539064520742),(1559,391843405828882440),(1560,1148557009576845532),(1562,77380587606836832323993745),(1563,119860794851527),(1566,47832447107091),(1567,563017029335531597),(1574,9408852905719624155286),(1575,1153054010859307213),(1576,53332421533776),(1577,508963937866604583),(1578,307043285955930541509908742220),(1582,53332622811168),(1583,30829305680793252013326340),(1586,885524789128048197636),(1588,468412297619251205),(1589,572017632325853246),(1592,572013781216305199),(1593,495453140528029734),(1594,4058752127205888016406),(1595,4058752127205888040982),(1597,9445746396616157954201),(1601,314474552341826793549437788213),(1602,4686022496006420889679),(1607,391847256133115929),(1608,130857387352233),(1609,572025878663061566),(1611,9076870068535266394247),(1614,463904850171043881),(1615,382835107062530056),(1617,463901001746030614),(1618,3800421122591875735577),(1624,423386197419933721),(1629,116561924366485),(1630,3210048751038498021398),(1631,73753182904654541010337960),(1633,1787996129121157170),(1639,9187491977934352736390),(1642,68726725238869),(1643,463904850170945558),(1646,69827377856572),(1647,116004651442196),(1651,2089231806845364757556692634509333),(1652,17531453733450004876681220),(1655,68723436593188),(1656,572024229798355023),(1660,3837206520499544596488),(1662,68726725271643),(1664,1842020078028251140),(1665,68726724976693),(1666,27203708975711765798461486),(1669,391843405828792327),(1672,4612235519711716900941),(1673,1010196855158192875277879296077),(1675,563017029469773901),(1676,16980476129),(1678,990900232534524037),(1680,554003234286264358),(1681,4685981958661636603942),(1682,558479892791279660),(1685,2140029502325107499012),(1686,468430991934283783),(1687,468430992672546863),(1689,563017030140862524),(1690,4169432579004164341805),(1692,391835709247488007),(1693,88255421988844984502124548),(1695,508963938873499696),(1702,123616465476733266517180420),(1705,441403896880578610),(1711,1085491219885859022),(1712,1253428),(1717,3624304664),(1728,7305658333200229924999),(1730,3136315798696392441860),(1731,9408695262138332397718),(1735,69825297080375),(1738,1783487578738401321),(1748,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2609619 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x325c026823502d5 0x1c6c1188ccf00a2 0xa641c386631802 0x15c4294862b0992) (w 0xb0c14184730ece 0x1d431f8a23024e 0x13244c58688809b 0xa0c05688450c56)) (q (w 0x1d651181270586 0x19940f585c900a5 0x1b34238804d00ea 0x49c23985710a52) (w 0xbbc3db404d9446 0x1664583868b069a 0x2b442280d3009a 0x11cc36682c30506))) (q (q (w 0x2c1a026ca23024e 0x14e2b88529183a 0x2b442289a90991 0x288c09382c30506) (w 0xa0417383d680eb 0x2420e81251642 0x1d4487835b0016 0x178c02986810e36)) (q (w 0x11cc02684ad097a 0x18ac26482990c7e 0x288c09382c30506 0x16d40da400b8a52) (w 0xf442e489b503a2 0x243c1c3859b009b 0x10bc25884c3160e 0x214c58784c90532)))) (q (q (q (w 0xa0c056800b08d6 0x14e51181270586 0xa0c26482990099 0xe941ba404d8586) (w 0x290203ac5290012 0x2eac201859905c6 0x18fc0f585d11146 0x15c429484710c56)) (q (w 0x10543318206824b 0x5ac2f7806882d7 0x3409281e90502 0x1d40c681d10142) (w 0xa6431f8471009a 0x14a416182830992 0x2e458786cf0ae2 0x2b4005846b10a6))) (q (q (w 0x288c09382c30506 0xbac1a7404d80a6 0x17244da81eb031e 0x18fc1ea83d107b2) (w 0x214c587862b0992 0xb0c14180ad08d6 0x15c41748a23024e 0x134487842d0a52)) (q (w 0xbfc34440a18016 0xdd400682810d9e 0x18ac26482990c7e 0x15c429482c30506) (w 0xb8c20185d0824b 0x225c12841d183d2 0x23d409281d112c2 0xe1c331816b0186))))) (q (q (q (q (w 0x243c174842d0142 0x2e4029804d059e 0x2c2358853161e 0xa6431f85290ae2) (w 0xa0c056862b0992 0x2e51181270586 0x113c22688cd001d 0x1b2c085808a809b)) (q (w 0x14e00584630c56 0x8c411b88050099 0x7ac5da8baf046a 0x11ec34f838d12c2) (w 0x15c4294862b0c7e 0x167a026c00b00a6 0x32fc1d181e51146 0x1340628599160e))) (q (q (w 0xa0c26482990c7e 0x2c231862b0586 0x13602985710a52 0x16642e884e7070d) (w 0xa6431f8cbf0e8a 0x18ac16182830992 0x7a40f385710a52 0x113455784948117)) (q (w 0x106427382eb0462 0x15c4294862b0c7e 0x2c029804d0cca 0x3c20d827e8143) (w 0x2841c382cf0306 0x18ac026808b0d3e 0x8b2026c0530016 0x119c4a185590596)))) (q (q (q (w 0x14a431f8a23024e 0xa0c23180530ae2 0x29c005804d0586 0x9b435a82a48017) (w 0x14e23186d8809b 0x22e317846307f1 0x118c31786f30579 0xb2c1c040a18826)) (q (w 0x22c22d80530ba2 0x2842948571161e 0xb0c14184630826 0x2c42040538016) (w 0x29e101834a8117 0xa12056c7d31141 0x252205cc0bd11ce 0x229419882fd014e))) (q (q (w 0xb0c14186c30b8e 0x29e2b885290c5a 0xb0c14180330a65 0x24cc2b885290c5a) (w 0xce2508b0f1086 0xca053c2cb014d 0x2c3c05388350596 0xe1a019c08b00a6)) (q (w 0x24567836d159a 0x243c1678b270736 0x222c0ba82ef0062 0x132414c863f12ce) (w 0x288c20f800b0506 0x15c4294862d0586 0x2e400740318596 0x284165804f08b6)))))) (q (q (q (q (q (w 0x11fc42384630826 0x18fc31685290ae2 0xcc01884c90532 0xf440a44031906e) (w 0x79431689b503ee 0x2404681e70502 0x3416182830016 0xc421e857114a2)) (q (w 0x132414c863f0a52 0xfcc41c8b0f124a 0x9b40dd829d106a 0x288c01880ff0586) (w 0x2615c85d50992 0x1d0a005c5dd0399 0x9b4411896d0e06 0x2600482aa801b))) (q (q (w 0xa12018c09f106d 0xc1440940338976 0x14e2ea82aa809f 0x28b445286690fa1) (w 0xc144c0408b8d86 0x28626689e2811b 0x11ba053cb290175 0x194c49840b986b2)) (q (w 0x261a05ec6ad0bf2 0x31619884ff0232 0x204a085c0ef15a1 0x50c1eb41259512) (w 0x5ae5638a548293 0x10da0e8c5010e41 0x302a0f3c60f0c42 0x135c28741f78c1e)))) (q (q (q (w 0xc24041420386c2 0x81e1c187c111fa 0x344426d83190055 0xb844e489f7153e) (w 0x3c4409402b8caa 0x13141a9843281e3 0xe1427a8440845b 0x1560af80548463)) (q (w 0xdfa0afc60f1341 0x29342f342359a22 0x9bc0a342378b56 0x94632a89a505e2) (w 0xeb213fc1f913d5 0x204a140c9a30d92 0x6144094285861e 0xa5e14b8812830b))) (q (q (w 0x204a14ec6391025 0x38440940ed81da 0xaae31a881281c3 0x204a15ec63b1025) (w 0xc04409427784ee 0x61e0c38812859f 0xb420c5c18b1025 0xa0c0c642d18506)) (q (w 0xb8646f8812831b 0x204a061c2830185 0x1ecc40942e393fe 0xba6545881285cf) (w 0x204a175cb7b1025 0xa0c2db42ff8a5e 0xc1637b88128603 0x204a052c0a51025))))) (q (q (q (q (w 0x2f244094309978e 0xd3e5e88812861f 0x204a0c0c1811025 0x394409435b8802) (w 0xa0e14182b281cb 0x204a159c7991025 0x234409433f867e 0x10a43048978811b)) (q (w 0xe0600b801506eb 0xe0e42680091091 0x73a118c4690461 0x22ca0e7c56d048e) (w 0x195434e887f077e 0xe163d88172848f 0x27ea1c6c7d30265 0x10244fd439b98d2))) (q (q (w 0xa944c28ce8874b 0xc5c50643ad84da 0xf660678bce87ab 0x5dc48b83170759) (w 0x2a7c57243ad82f2 0xb545268d0487e7 0x337464285e119fa 0x195468889c913ee)) (q (w 0x19a413b862887f3 0x2a340bc874e8803 0x104c31b85ba8807 0x1914555441588c2) (w 0x107626a8d228833 0x59e19f816705f5 0xbee27284af1669 0xaa19fc77f18e9)))) (q (q (q (w 0x13d4356402b97da 0xa5a216c6450cce 0x6e41d186231976 0xc1c36988d513b6) (w 0x31743c141b9853a 0x10be06781290dd2 0x213c43283a710b5 0x10de0178824874f)) (q (w 0x110618c88411072 0x1284215878f1111 0x282c444444d8caa 0x1c24467445b92d2) (w 0x102e304840b054a 0x13ac4d1839d1175 0x11c6089845e873b 0x1a1c55785cb125d))) (q (q (w 0x102a239c6610d0a 0x88c48b440b8c0a 0x8fc2f3821f843e 0x28bc1c342238ada) (w 0x29f457a85b909f2 0x11fe1d083310d8e 0x2c2246c6030cf1 0x1443e740b1847e)) (q (w 0x252c26f8810892b 0x33c26a80ff1962 0x15ac0cb833e895f 0x176c510433f81fe) (w 0x111225ec6710c26 0x134c2d2835f128e 0x9a63f382688993 0x231226fc4d51189))))))) (q (q (q (q (q (q (w 0x2cfa272c4d50b46 0x3fc18d44e78d8a 0x2d42068763088e 0x61414b40b58f86) (w 0x61c14b4185850a 0x13e631b8b6289eb 0x2b4a297c21f0d39 0x18f42e94571898a)) (q (w 0x1e4076815a8b3f 0x14741a380228b6b 0x11a42768113021a 0x16de2d481628047) (w 0x172e0698b01120d 0x14cc1a6817506e9 0x10aa1bac0d30a62 0x34c25b45d393b2))) (q (q (w 0x8dc6298d20896f 0x193454745ef8b46 0xa9c0cd8a368bf3 0x245a08dc0fb0236) (w 0x22820cdc3190336 0xafa01fc917007e 0x22da15fcb270746 0x28ea1c5c42b0716)) (q (w 0x12e460843a38b46 0x10c41b44b98daa 0x20fc25c84610c27 0x20d2235c4b908d6) (w 0x11ac1e484b98062 0x11ac25c46298fd6 0x125c66f8a808973 0x13a44e58b23078e)))) (q (q (q (w 0x732316c0d308ce 0x200454e819713e2 0xa1c16580e717a6 0x18a409386d508ce) (w 0xcb411c40e78a7a 0xc342ba8955049e 0x130428f83cd0796 0x18a409382d10daa)) (q (w 0x12e427480e70532 0x24316885481cf 0xb2e04f86290daa 0x18a4093829905a1) (w 0x17240e98b18879b 0x11ec2ac855f115e 0xdb41e6869f0ae6 0x161c43585290c92))) (q (q (w 0xa6407383830596 0x90a073c46b0daa 0xcb44cb82d111a2 0x1f5428f859b03d2) (w 0xa6427884c11a32 0x18a432781270daa 0x12b43c640e781ce 0x1b5418682dd070e)) (q (w 0xef440040e781ce 0x39c36a82fe83a7 0x39c1de41e9906a 0xfc44f885e88487) (w 0x20f4274851f07ba 0x16342cc83870576 0xb8434586630b02 0xb0c12188010982))))) (q (q (q (q (w 0x39e07383070daa 0x39e073803103d1 0xf120f4c3190a5d 0x90e1b085ad09b6) (w 0x2f215dcc911001 0x12844b440bd892e 0x59427686de8597 0xb760a180c50696)) (q (w 0xb8607b80fb0dc5 0x253c64f803b0401 0x1eec393873305c2 0xc640138bd68403) (w 0xef6565882685ff 0xf16428809f10b9 0x20a215fc2bf02b5 0xf364158827000a))) (q (q (w 0x20a2100c26d0401 0x2092235c0e7005e 0x80c083447b8042 0x80e4be880e820f) (w 0x562256c01b038d 0x15b403144b99132 0x14be2b380628983 0x157e36d86c310cd)) (q (w 0x12fe25f83f518f5 0x13ec341861f1609 0xd740c78cbc89f7 0x161e07f85590ab6) (w 0x192314c2d5152d 0x4c409b80f701f6 0x986130821080cb 0x1c02140c4690501)))) (q (q (q (w 0x160c51a462d8882 0x18d600d89588c5f 0x3840ab4639807e 0x10c47c40e18286) (w 0x2c9c15f463b9052 0x25bc21582ef018e 0x39615e80e4857f 0xff231ec6450ead)) (q (w 0x190c3c443fd81de 0x167e315859e8c7f 0x5621cec4690739 0x18c410246659a2e) (w 0x1a063308a4e840b 0x2a8a06bc41b01ad 0x15a436b43138626 0x6c62de81b08837))) (q (q (w 0x8c2126c6c50499 0x15a405842318c8a 0x1a1640a81588163 0x1eba0a7c7c7029d) (w 0x1b4c352469d8b56 0x90e1af82428d3f 0xe021afc1790c19 0x19bc4e040d181a2)) (q (w 0x96612c88008703 0x200212ec25d1001 0x98c400424f849e 0x996132880084c7) (w 0x20022bec57d1001 0x15dc40045738ae6 0x99e13388008aef 0x2002036c06d1001)))))) (q (q (q (q (q (w 0x69c400406b80d6 0x6ae0d58800834f 0x20020d4c1a91001 0x60c400417f82fe) (w 0x7560ea88008307 0x6d20edc1db1001 0x6ec0db41b58376 0x6360dd818c836f)) (q (w 0x15fa038c1bb00e1 0x6ec037457f8376 0x6ee0dd82d080df 0xaa168c11905b9) (w 0x16042a0402b80c6 0x14c4104818c85bb 0xa640dd418d8a6e 0x168428489c88413))) (q (q (w 0x1b742768a568a63 0x18dc29c453788c2 0x1a960ba85810c1b 0xb2a356c4910f49) (w 0xeec05a46b58b02 0x2fb44a587251b1e 0x195426a8c930d46 0x4cc00a82908777)) (q (w 0x5fc0ed46cb819e 0xaf414b425d84ba 0x1b5623c84568d9b 0x188c30780ed0309) (w 0x198c1868482830b 0x141c11b88da8907 0x198e32a84a309ae 0x5a431086c108e1)))) (q (q (q (w 0x44c32284ff1182 0x1b5e059882488e3 0x99436e857d0bf9 0x6da2fec3f50b1e) (w 0x94c5ca46d98112 0x1acc24586b08de7 0x24f42a2894e8917 0x1ba2a2c60501fe)) (q (w 0x1441a4025804a 0x1bde021883480df 0xf601e80410265 0x251238dcaff1611) (w 0x60e2b985290306 0x1c82050c0a116d5 0x1b040b4472189fa 0x3a3a7c4570e8b))) (q (q (w 0xa5614a841701de 0x3a20bc4130e35 0x93c0f5471b95e2 0x7c00e88d2849f) (w 0x25b4178835e8eaf 0x23a412b435f91a6 0x1d9e17887fe8ec7 0x111e22483b9088d)) (q (w 0x160c67785f706fd 0x15cc3d545f78f92 0x1ac56a47898352 0x184626a86108f1b) (w 0x2962185c3c70615 0x2ad202dc1cb00b6 0x1b520e5c9b10c8a 0x23521e3c3770832))))) (q (q (q (q (w 0x15bc2c681d7040a 0x69c2bc41d7965a 0xc1c34342058aee 0x178c5d342ab8556) (w 0x39c21b441994b6 0x39c0178826886f 0x29bc2f982268af3 0xe741c342278b72)) (q (w 0x5fc4ba45e38c7a 0x19a41c385c703d6 0x1ac43cd86b30c1e 0xcc410745c78a52) (w 0x17ce140839d070e 0x16740c4835702bd 0xd5e14085e28313 0x83e2d8820f070d))) (q (q (w 0x8c61408231070d 0xffc2f6804904b9 0xbec40f842d15f2 0xbbc130404989d6) (w 0x14d41a68b270f6e 0x8642be817f0b22 0xe741184219904e 0x139c41086b08463)) (q (w 0x313212ec64509d6 0x6240078123092a 0x35c3108623049a 0xe1c32384eb1372) (w 0x35e1d5832b09ce 0xe1a091c08f0db1 0x6264e689cf097e 0x16f40d381b112fd)))) (q (q (q (w 0x99455485290aee 0x166c0bf8532834f 0xcf4460417f8c62 0xf1a0d8c64709fe) (w 0x115c31383d1092a 0x13fc19e84591336 0x18c414424d8c8e 0xcf412d42fb904e)) (q (w 0x7c469a425b89fe 0x2ddc5758454873b 0x191435886b30c42 0x146422e83868757) (w 0x12841a682be878f 0xf4623e8d52857f 0x31321b1c3630a91 0x23040b486210d82))) (q (q (w 0xffe08f864509d6 0xe1a22ac6231491 0x125636284e70a8e 0x13ba25fc091070d) (w 0xe1c1f785bf017a 0x1b146278741017b 0x11c21f7c64509d6 0x285c3fc44ef8662)) (q (w 0x151e19887448a67 0x285c3488a6b08ae 0x21922a4c78101ea 0x15244b34591942e) (w 0x21022a4c26d1116 0x15240e9459d942e 0x13bc23c8bbd0a66 0x1c2422945338c9e)))))))) (q (q (q (q (q (q (q (w 0x109c2c187570c0a 0x34c4b489f50856 0x20e441e87eb0942 0x10aa2a4c1d304da) (w 0x16fe06982010eae 0x217c3f984a103a6 0x13bc2998bbd0a92 0x13fc1d5453397c6)) (q (w 0x23dc23c85498662 0x14ce29986c70c9e 0x93a2f6c3af1059 0x1ac41a5866904b2) (w 0x209444582ef0662 0x1fac0e986c9075e 0x13ac364864506ae 0x17f412e424f8a66))) (q (q (w 0x2ac436482190656 0x14cc118824f09d6 0x63c02480bc8433 0xc54450891701ea) (w 0x19143fc8c4f1552 0x2ac40f282650d92 0x126118841909d6 0x8640248bfd1115)) (q (w 0x74c299824f04ca 0x128c33a89108093 0x12441a40bd8936 0x796364825a8093) (w 0x1fac069833b1071 0x866024883711ee 0x20d2118c3af104d 0x1bc41b42198432)))) (q (q (q (w 0x74c024821900df 0x9b45ec845a8093 0x93e2fd81308433 0x8561a8821502f5) (w 0x96622e81d1070d 0x108a12ec8c9052d 0x8e21abc4a112d6 0x12842df40938126)) (q (w 0x18f45ce83868833 0x116e35f888f0c62 0x214a17dc87b05f5 0xd8a22ec85f0a5e) (w 0x27ec2ff84530b4a 0x2a9433f867b0b06 0x20da1b1c4a112de 0xc1c22d4533800a))) (q (q (w 0x1d9c1798d2a88b7 0x12a22d2c96d11a6 0x2722dfc2010022 0x19c10e816f0482) (w 0x1d1c60183e5072a 0x89c3418d5e80cf 0x1b142758b370c3e 0x15cc024416f902e)) (q (w 0x18c45578c30844f 0x802120c6bf0c7e 0x1fac06989790642 0x1284136853d11ee) (w 0x8065de80490b3a 0x23dc23c85bf0fe1 0x14f43278bbd0402 0x98c3ee42018092))))) (q (q (q (q (w 0x28a42668a2d16e6 0x2e4c47b87ef0662 0x210442988570d7e 0x804024864302b2) (w 0xe5620c87ee8643 0x114c11e86f500cd 0x1e4c38f86e30dde 0x2f144ee8757019a)) (q (w 0x2f7425c833b0fea 0x2f641ca84071312 0x214a033c26d0942 0x19c3f883011066) (w 0x8041908bbd11ee 0xe1a033c0490a7a 0x16e4363842d09f6 0x80606982ca819b))) (q (q (w 0x19e024847f00cd 0x14a434183310b8d 0x14cc32186c909d6 0x74c113804900ce) (w 0x1ac08f8d808093 0x20d2033c3730356 0x2f3446e40498092 0x4d430085090cf6)) (q (w 0x317c68582f91306 0x33c064894f0436 0x27c50b88368357 0x1a4450c8470844f) (w 0x93431088a6847b 0x8f441284790242 0x8f6348864f1586 0x160c30284090805)))) (q (q (q (w 0x28ac0918098849b 0x4840d8851902d2 0x27d4179824c8133 0x80448387670846) (w 0xad43f780d31032 0x8f417d88410942 0x124260856d044e 0xcac27f80988247)) (q (w 0x48c41688550363 0x6ea091c0490982 0xa64024864f09de 0x5e4205423d8246) (w 0x9360cb88d30846 0xd8c02083ed147d 0x130412680d5119e 0x328c64e826d1046))) (q (q (w 0x9362b684a11406 0x3ec215858308a5 0x934069820107b2 0x21542508ca31406) (w 0x48c136823d1082 0x89c02486910982 0x6c40244123907a 0x6c6091886108ba)) (q (w 0xfb43be83b306d1 0x3ec51f86f10162 0x1fc444583d901ee 0x328c2c8882309de) (w 0x6c4415826d193a 0x21842b5852f08ba 0x124348812310be 0x26619e809881ef)))))) (q (q (q (q (q (w 0x48e14086c90bc5 0x48c0dd81e501ed 0x48e07b80490c9e 0x14ca0d8c22f036d) (w 0x90407bc0f70246 0x6de0df88d28247 0x34ca091c1231081 0x1da100c2f10cb2)) (q (w 0x253c51e88cf047e 0x280c10086e7122e 0x1a4409188230942 0x9b4093856d087a) (w 0x1de024894d1b52 0x280c37486a90e85 0x1de03b88388247 0x189c35b855714ed))) (q (q (w 0x48422b84590c42 0x190c3278479104a 0x3dc3488a1909fe 0x193c03b820900ee) (w 0x17ca03bc83d0092 0x3de03b80f70d92 0x1dc32781e50375 0x130441b80f70092)) (q (w 0x130441b40778092 0x1dc41e40f78092 0x79620081ea80ef 0x2842113c0771ac1) (w 0x7f4504858b15ba 0x8be45e85e107be 0x361211ec07708b5 0x4b409782a504ea)))) (q (q (q (w 0x65c588805f00ba 0x90411e8840849b 0x174005423d9082 0x269c5cb8cd50332) (w 0x35ac45b8a670196 0xf941ef843d0d22 0x12842b685130a2e 0x2c0e0882c8017)) (q (w 0x1040958c648017 0x31dc4e38b11015e 0x241466a85d70bba 0x15342118425150a) (w 0xf94250856d032e 0x32c3eb419987d2 0x1fcc45b8a670dc2 0x145c1da83e50332))) (q (q (w 0x1284322800b0a26 0x31dc2ec8a388017 0x934094823f048a 0x9060cb854d0846) (w 0x662105c0770415 0xe7451b419987be 0x2c41988ae9185a 0x19143f981970332)) (q (w 0x9020ccc4a10ada 0x191441d84a10ada 0x89c005820b0332 0x13fc0248077047a) (w 0x6660658b968017 0xb2c21585dd0735 0x1faa105c56d0942 0x1b844124241844e))))) (q (q (q (q (w 0x299c45b80cb172e 0x70428b83df07ca 0x128402480770482 0x102410540cb847a) (w 0xb2a105c3df0846 0x2642126c4a10ba6 0x14e426581670752 0x13c0c585b501da)) (q (w 0x11e43ec82bf0952 0xa74294866f0c9e 0x2c113823d00ee 0x13fc12080cb02da) (w 0xa1427a400b9072 0xcc424540cb853a 0x3c0c28304844f 0x28b41ff86b30456))) (q (q (w 0x13c171879d0662 0x2c27580770d92 0x90613b866a847b 0x3c1b9811f1899) (w 0xb8c3ce8621030a 0x13ac32286c9044e 0x2e03b800b047a 0xc1c0c3859b12f5)) (q (w 0x2e005883c830b 0x82a113c0f504b1 0x299c4d583df0332 0x9320cccc030dc2) (w 0x7340e4812f02ea 0x3de00580f68417 0x134c22388070ee1 0x741c4890506a2)))) (q (q (q (w 0x10941a6833b1242 0x14a40e0882f0d0a 0x15ac2508869053a 0x101c04f88610aca) (w 0x215c002806302b2 0x12403b800b01ee 0x1de2518a328017 0xb8409587271a75)) (q (w 0x193c10440f7950a 0x2e00588348413 0x2a4a11ec17918c9 0x9a448e86030a12) (w 0x32c461e82a500be 0x65c6968b111272 0x9362b680ff07ce 0xa9c15282731479))) (q (q (w 0x12e02581b084b3 0x6c602f8b4f185d 0x25da134c3510851 0x3560bc80d518d2) (w 0x56441b81cb1081 0x2d0400541cb8016 0x9de2ea847a84e7 0x34c10c42818016)) (q (w 0x280c6d48039119e 0x21e41458218850b 0x1b9c4a78285038e 0x9b41008a031046) (w 0xbd2142c4a11b52 0x5f60be872b0ea6 0x2be13a80af0549 0xc7c3ad876906a1))))))) (q (q (q (q (q (q (w 0x9d64b7867f0726 0xd441bc8561090d 0x1d6c3b087690f52 0x7f466a8885063e) (w 0x19fc00e881a857f 0xbd6250835712de 0x1284165881b0855 0xe409588ce85f3)) (q (w 0x109440d85408257 0x2bc0958ae7054a 0x23740be81c705f2 0xbd416a82850942) (w 0x7c00b81c68257 0x10ac00984ac802f 0x4ac51b8191002e 0xa1425082f505aa))) (q (q (w 0x128434882748027 0x10f42508691057e 0x25ba00bc1dd03be 0x221200fc357003a) (w 0x7c0fe82cb003a 0x1a4421e8013002e 0xa04024800b0baa 0x5aa009c1cb0942)) (q (w 0x158428784cd066e 0x2674152845301ea 0x206c1778c3d0a82 0x175434882f511ba) (w 0x12e400e84a10016 0x267200bc0490676 0x1124332836b0c06 0x1de44cc8351088e)))) (q (q (q (w 0x1d6c3af875d0ed2 0x5c0ef81dd063e 0xcec25c856b003a 0x4c41b8063080e) (w 0xa0402486910396 0x313c24a40139072 0x2c362831509e6 0x20c200fc6470026)) (q (w 0xc7206bc00b01ae 0x19e42c487b90eb2 0x982095c3890baa 0x165c0af817d964e) (w 0xc8c10d81c902ea 0x1a4409582ef05aa 0x1ac433383870ca6 0x1acc2dc80d709ce))) (q (q (w 0x1b1432284eb13f2 0x2c41b83151006 0x35e0248013000a 0xfd433d84970a3d) (w 0x16e423483aa8257 0x57e36284eb0d66 0x165c187818702f9 0x4ac177815f0376)) (q (w 0x187c02482990c9e 0x1ac433383870ca6 0x13ac32289f909ce 0x2c3628005106e) (w 0x35c41b88031082 0x35e18a8013000a 0x2c024816f13ad 0x27e2095c8370aca))))) (q (q (q (q (w 0x57e362864509d6 0x65c0e481770609 0x13cc0ec832f1196 0x7b40af801f079a) (w 0x14362812b01ae 0x12418a80130a0a 0x9cc41b40138016 0x9b4411401f80c6)) (q (w 0x19ec0fe867681af 0x15ac010882c82bf 0x5be00585d50092 0x2c2b282c91049) (w 0x7a0b7c01f02de 0x245a0bec04913ae 0x5f40b780130f3e 0x163c06641c78016))) (q (q (w 0x159400585b90302 0xfac16e82a0819b 0xd34144829d031e 0x20dc0ac84b90942) (w 0x20e40be81c7019a 0x4c005816f0532 0x140954013803e 0xa82009c013003e)) (q (w 0x5c00e881b0a82 0x5e41b833b0972 0x28fa00ec38d0e85 0x5a095c917042e) (w 0x299417a812b019a 0x72c250816f0532 0x5f400585d50d22 0x124009801f0386)))) (q (q (q (w 0x8ec1f740179072 0x1441b81cb0026 0x4e41a800b002e 0x1ac03688e502a9) (w 0x99c5c884c500fa 0x7e1ac81e6802f 0x126360815106ed 0x151a066c4810a85)) (q (w 0x3a028c37700a2 0x46408f812b8216 0x104c028845f11d2 0x1d0a028c6450026) (w 0x125c37486a917b2 0x67c2d28ad10192 0x3bc450894f0436 0x146400780f50022))) (q (q (w 0x9b4062833106de 0x223c41d88251082 0x4c209864500a2 0x1460e983af1252) (w 0x253c18a818f1101 0xdb422f80f51142 0x4c20986450b8a 0x3bc1aa81f682a3)) (q (w 0xbf20b7c0c5001e 0x2040b7815b0ce6 0x3141c3800f01de 0x5445b788e9087e) (w 0x1442098645104a 0x2040ad40c58026 0xdcc13e800e8103 0x19144db845f1b0e)))))) (q (q (q (q (q (w 0x104c19581830352 0x74c00980c500a2 0x3163e9894e80a3 0x3d418a874508bd) (w 0x104c3228ca3193a 0x209441d80510026 0x2e631b80b882a3 0x1194086816f81d6)) (q (w 0x6ea086c1510026 0x436028810d0c9e 0x3c1a384c50101 0x2dbc08b83c7113a) (w 0xcac04c825b0242 0x4c08684130c8a 0x2102028cb4100a2 0xf2c22a40818d02))) (q (q (w 0x2660c58ab7052e 0xba44d383b1150d 0x145c28a84970936 0x4360098691087a) (w 0x47c0ae8ab7001d 0x15c40a283c70fa2 0x4341ee820302ce 0x13c07882e3087e)) (q (w 0x1de19880770026 0xe1c294830f03c9 0x1464360808f150e 0x104c322845f02d2) (w 0x1dc41e410d857a 0x1f4404c800e80ef 0x5140ae8387023e 0x59c1988571021a)))) (q (q (q (w 0x13c07882e3087e 0x1fac03b816d0fb2 0x4c02882bd1ac2 0x14641c8b410102) (w 0x14423086c914ad 0x3a028c4ff0026 0x2a1c5c7407781d6 0x2af43e98bbc8103)) (q (w 0x145204cc0511086 0xe404c89510df2 0x300c509813701a2 0x210c41e80d310fa) (w 0x2664948051106a 0x3ae469830312d9 0x2a65c884bf0151 0x9a2082c6d30209))) (q (q (w 0x127c55e87b50ed6 0x210c26b80d30a2e 0x434283838a821b 0x436069884309ae) (w 0x93c03283e10f05 0x317428a8021104a 0x4dc0688039021a 0x284c49480d310fa)) (q (w 0x175402888351086 0x29a405440398132 0x1a82032c2671722 0x3ac04cc319043e) (w 0x2a628484a11b1e 0x30b454f85a318bd 0x9b43c080eb01f6 0xc4c4578104821b))))) (q (q (q (q (w 0x41641e844d1082 0x7a408285a50219 0x109c21586010eae 0x7d40ba80a91406) (w 0xebc412888b12ce 0x34c42187d904c6 0xe4028892902da 0x13f453d4039906a)) (q (w 0x4360288842820b 0x166c4968105070d 0x80c2f341058b32 0xdd20a8c83d13e2) (w 0xca43de81050a4a 0xad43f584790242 0x20f441d85a302a2 0x15fc2828631104a))) (q (q (w 0x2104086864f0072 0x133423c85f882bb 0x278c2d18329056a 0x574412883d1076) (w 0x576282864f021a 0x2aa0b3c6291a49 0x243435d807d004a 0x2d7c19c8553070e)) (q (w 0x188c2958a2b1686 0x30d434683490c42 0x18c42948649020a 0x96194892d061a) (w 0x2abc213840516bd 0x1f640908025092e 0x1fac23c80d314c2 0xe4282864f056a)))) (q (q (q (w 0xe9421540258c92 0x34c56c80d50846 0xad41a587eb0476 0x242c49a82ef0652) (w 0x9436f88410942 0x1443278825107a 0x4340ae80390a0a 0xa440bb82f6804b)) (q (w 0x9dc01240ab851e 0xfc3da8162804b 0x197418b8a83193a 0x36a413680eb0152) (w 0x261424f84990942 0xe1c27e81688153 0x1aec047811315a6 0x1c8455740d5925a))) (q (q (w 0x2f2a06ac11301aa 0x16da0aec387099a 0x3540a886950b46 0x31c06984210fd6) (w 0x9b418a831701d6 0x1284420830d0932 0x210c4c2849f107a 0x10f405484b700a2)) (q (w 0x210437e80511086 0x41a054c4970942 0xb2c2e18393075a 0x10ac21380eb0922) (w 0x280c4c2896d11a6 0x287c0a840eb9b52 0xc3406a417d8406 0x2aec6918cc281ab))))))))) (q (q (q (q (q (q (q (q (w 0x1d0c2c18655020e 0x9c49a82ff0df6 0x5f406a88411216 0x3ac06380d30fd6) (w 0x9b421e8315062e 0x210c4c280a9107a 0x6f415440d580a2 0x157437888d30856)) (q (w 0xfc48b84b711c6 0x280c21e883d01aa 0x36a402888430152 0xe1c0a283d681ab) (w 0xc344968593010e 0xa2c02d8122810f 0x242c01382850df6 0x1fac08980871082))) (q (q (w 0xc5418b80eb01a6 0x3542ea8985087a 0x36a402888430152 0x5d44cf884080b7) (w 0x12dc41d88d30432 0x3542ea805b193a 0xe4012843d0152 0xa3c4ef8290804b)) (q (w 0x19843f2894080b7 0x1c62054c59f0d72 0x29c1fd40d58c46 0x5d44cf40a7892e) (w 0x9b41d6829081d7 0xeb44bc4107832e 0x20ac091c26d032e 0x26cc11486ea82fb)))) (q (q (q (w 0x194c1a587db12b6 0x15d4344832d186a 0x125c1c1884b061a 0x20ba0d4c6cf0c56) (w 0x26ca083c869020e 0x2b6c3ec41bd8a12 0x1a2c1968581186a 0x159424b830d0aea)) (q (w 0x1904367862b0ca2 0x34c15b8009020e 0x5a422783da820f 0x8a4115807309fa) (w 0x16641a58c35070e 0x120c2ba868b065a 0x18ac24b8073861a 0x29c0d481070d9e))) (q (q (w 0x2032083c2b900a6 0x6a664e8bb9048a 0xe1c3f483b10572 0x243f98599056e) (w 0x1a2c2c0862b0906 0x126424f86cf061a 0x125c08387ed0fea 0x5f2083c053014e)) (q (w 0x2442f8847056e 0x29c08382b90fe2 0x21c4250884a820f 0x21b4250884882fb) (w 0x128c3e481a88387 0x6a664e8319062e 0x6a442780d300b5 0xc6440e84d109ae))))) (q (q (q (q (w 0xadc1de826d193a 0x1fb20d4c0090386 0x6a415c41c791da 0x29c41c817d038e) (w 0x210a083c053020e 0x2142054c4970152 0x6a65a0817d95ee 0x3d40e3c3310c31)) (q (w 0x9b40be8abf054a 0x71a0e5c1c3032e 0x128415280f514d6 0x65c136817d0396) (w 0x1b0c15b83bd0386 0x24053817d0352 0x29e08380a90572 0x1464310804908bd))) (q (q (w 0x3d445284ff0662 0x20ac1368197054a 0x2442f8641056e 0x41c05388670572) (w 0xdbc0074049907e 0x2a6196834a814f 0x22740078d1d14fd 0x235c3e38164820f)) (q (w 0x5960958a4b0286 0x2dbc0d4c183001d 0x1a4a0e1c4130c92 0x1e609d807900da) (w 0x50c46b814f02a9 0x19245b7413b81c6 0x138c27484148287 0x5562d588c6829f)))) (q (q (q (w 0x125c36d84670a39 0x1242768049107e 0x11a436e81888093 0x124166883e8313) (w 0x87462982248093 0x4ec00741c78632 0xe1c25980791496 0x1d1c55d851280f3)) (q (w 0xbc417987428277 0x7661cf80d48397 0x28c04888e904a5 0x12c5d240a3864a) (w 0x12e36084890c4e 0x2d7c5cf8c2b0b75 0x12c0b441dd8826 0x8c1b6876e8097))) (q (q (w 0xae441f402391e2 0xbc4179813a83bf 0x97a09dc96d18e2 0x2c446d41e58122) (w 0xd2c27e81e48163 0x32740398315155e 0x1b3c18682b7104a 0x18ac004883b08ce)) (q (w 0x1fac0698a610fb2 0x2c2039c463106a 0x278c31784d709a2 0x796090804a8163) (w 0x4ec26688250652 0x4ee41d80d3131a 0xf9409d850b13c5 0x206417882f30162)))))) (q (q (q (q (q (w 0x20ec03988410163 0x20d40048ba90fd6 0x119c41c883d08c6 0x20fc02481df1086) (w 0x11cc2cd832680e7 0x1ae43158641142a 0x1acc28c85ce8277 0x3d427f83310cbe)) (q (w 0x79e1368197054a 0x2984177808b0fb1 0x34c09d88411032 0x22e23187eb106a) (w 0x157c15b81e71055 0x79e004885f0d22 0x119c03981df0116 0x47c0ee4073907e))) (q (q (w 0x22e3158641052a 0x77600486c30a91 0x22e41f80730115 0x48e15b81231049) (w 0x20ec3f5808b106a 0x22e41f800903be 0x20fc045813b1085 0x46405c800e8117)) (q (w 0x19040508417113a 0x210441e80091076 0x2c441a40a19086 0x2ea441d88430142) (w 0x210441e87eb0012 0x1240ef808b03ba 0x2ea024c073107e 0x1d3a045c4ed0976)))) (q (q (q (w 0x20e2050c4ed062a 0x48c3f5408b8116 0x22c41a80091076 0x20fc0ef80491086) (w 0x1240f3883e8117 0x22c290808b03be 0x20fc166883f00e6 0x1ce07d83688093)) (q (w 0x134455d88f30c5d 0x17841f28a8c8117 0x5dc29a85810bd2 0x122058c56902ea) (w 0x124a024c83f00a6 0x1e843cb40538186 0x16a426d89c88173 0x30e69c87648177))) (q (q (w 0x136443f82ad0f49 0x3fc13688fe8247 0x5de198820e8277 0x2b920eec60f0875) (w 0x5b402c41e7913e 0x140c1e98a3080b3 0xd645e1807483db 0x81c54340758c6e)) (q (w 0x14a431b8075031a 0x7de3348c1480eb 0x29541d088e904a9 0x1de06f807683fb) (w 0x2e6c1c386370e21 0x12ec23686dd09c2 0x15e442040df81d2 0x12602488368407))))) (q (q (q (q (w 0x2472107c49b0d51 0x3fc4a586cb07ce 0x85e26a869704da 0x87641f80091075) (w 0x89615b8ca51049 0x872114c1290895 0x77c024883f044a 0x12641f82cd0fd6)) (q (w 0x77e42882c510cd 0x128c28486971239 0x896511883e843b 0x4aa115c4af1065) (w 0x50446b8081175a 0x14a42b9817f098e 0xd2a0a0c6490f82 0x22bc262808304c6))) (q (q (w 0x14c04b815702a6 0x104c32481410dbe 0x60c2b980490c9e 0x312029c6370a52) (w 0x71a041c74305b6 0x1c5204bc26d043e 0x1344450813f0fa6 0x19746c7831705be)) (q (w 0xa3c06489270036 0x7e429140c584da 0xa3c00d80c915ca 0x4fe024826d124e) (w 0x278a0a9c1f11745 0x3144208408b8116 0x5ec39385270c16 0x16a426b869a82ff)))) (q (q (q (w 0x36062800c8307 0x212a0e3c62702e1 0x8e20f8c049004a 0x242c04781af0a62) (w 0xca41a582ef05fa 0x1bcc0ec8a76811f 0xe1c158807d008e 0x12c08384fd0112)) (q (w 0x18cc18683290146 0x45c090892d098e 0xca406a8170808f 0x131c1868257020a) (w 0x11e29e80468097 0x1c0203ec2090091 0x21b206ac23f19f2 0x144309402d805a))) (q (q (w 0x71c44e41058092 0x5c20d7c4330862 0x10cc0d7889d0c2a 0x144585885a835f) (w 0x1d0c51e80ac838f 0x2b613686a917b2 0x6ba0e3c1c70015 0x70a0d7c8e9150e)) (q (w 0x216a0ecc23309da 0x1d9c00e41f988d6 0x244c0a78b56803b 0xa4a104c4610976) (w 0x54c02481ef04fe 0x27cc10141ef8b46 0x4e437441f983f2 0xfb43d241398e6e))))))) (q (q (q (q (q (q (w 0x80e3b38b790922 0x22ac09180fd04a1 0x2d4210fc655134a 0xa3a119c6c90662) (w 0x50c0074239891a 0x96e07588d284a7 0x986437805110a9 0x2144433802510b9)) (q (w 0x762133c0490026 0x14442d41d988c2 0x94424426990ee 0x9442742738092) (w 0x14340bf42758092 0x249c48580cf0192 0x9c136865512da 0x12041be888684ef))) (q (q (w 0x2af42d9427d8f0e 0x50c0b2427f8f8a 0x23a4085818d1652 0x304294856f0c6e) (w 0x26c0e641658826 0x1aa204dc655149a 0x522140cd03072e 0x1f0400783870232)) (q (w 0x76c1a3806b00da 0x1b617880c480d7 0x20c208cc26d19cd 0x10e411c41498c76) (w 0x7d446941db85e6 0x12c425a41f592da 0x14a42c6820500d2 0x18cc32485770182)))) (q (q (q (w 0x69a102c6d303ae 0x18e415141a78dba 0xa16136831719de 0x249a144c5ad0e15) (w 0x27b44b640eb81d6 0xa5e6928295924e 0x17a447988e30f4a 0x23ec55d8b730492)) (q (w 0x1cfc3a687490e8e 0x248a151c7430e56 0x7cc35085df176e 0xaa615d882483e7) (w 0x17b40f982b18b42 0xf9469282950f4a 0x1d0c39582a306f2 0x1e1459c41f38e92))) (q (q (w 0x1cec28487950856 0xb1c3ab80cf0e6a 0x245c01f8c5f0346 0xc5c06284d1141e) (w 0x4a402240c59b1e 0xd9c1e88513025e 0x23cc0428abb0342 0x1bfc39987730a4e)) (q (w 0x1cbc39883e907ca 0x3240bd817f0e4e 0xa3414781470036 0x19740c1826f0d1e) (w 0x59c15885ec808b 0x1160f980c5008a 0x2163a1872b052d 0xf8c46d865b14e9))))) (q (q (q (q (w 0x23ec2ef85e10492 0x31639f875b0e9a 0x51e18d84dd0d41 0xaec436802f10bd) (w 0xdec0a3417f904a 0x5fc2d080c506f2 0x1cfc3d6875b010a 0x1202042c0450e92)) (q (w 0x1ea430584dd0812 0x1cd439d87390f2a 0x283c48b803f0346 0x363c18b8a9f077e) (w 0x20e2062c65d04de 0xa3c1d380c703f2 0x5fc2d086290d1e 0x114042826f018a))) (q (q (w 0x17841f28a08808b 0x24ec04b865b09ae 0x2162d581e90132 0x2664df87891049) (w 0x175404285ed0552 0x21602282130d22 0x178469f838f1165 0x25e2d5893b012e)) (q (w 0x1732062c1090d95 0x1a8404b817f0132 0x21431684410cb6 0x175402282130b56) (w 0xfc62f40458d22 0x176404e4085922e 0x71c42140978bae 0x1162ea8049008a)))) (q (q (q (w 0x3aa04cc0030189 0x33c04283171a4a 0x20f441d825b0192 0xbdc0754085808a) (w 0x7840cd80070eaa 0x96c06780c9010a 0x2ef4022883b107a 0x81413440079082)) (q (w 0x20f40038261106e 0x2db2003c0450092 0x235c08381c306e6 0x18cc294830d098e) (w 0x192402885650072 0x11642080490baa 0x16a042c2051081 0x21441e405b8c06))) (q (q (w 0x1e41d8007008a 0x2104022c4371071 0xb2003c837000e 0x1c21e802d8506) (w 0xc340a040078092 0x7d406380d3106a 0x2104003883b177a 0x1f4003c049005a)) (q (w 0x298402587d880fb 0x216412802f1072 0xdcc0d980550285 0x12c083815700e2) (w 0x18cc2098121022e 0x21406384c7061a 0x1f4412883b000e 0x9601288348097)))))) (q (q (q (q (q (w 0x8441c856d0096 0x20940248007005e 0x60c1db400780fa 0x2102017c49905ee) (w 0xe440174007800e 0x25dc149860304de 0xbe0698291120e 0x3fc4a781b7185d)) (q (w 0x124003802c8097 0x4fc0a98166800f 0x9b42fa85a3153e 0xb4255883c805b) (w 0x2ef4024853d05b2 0x20dc01c80511086 0x1bda016c0070092 0xb6024802d02b2))) (q (q (w 0x1242b585111085 0x1754282804680ab 0x168c2ea882502a2 0xb408280550ad6) (w 0x15423d8049000e 0x124003802d020a 0x10c41b81051086 0xb5405540438092)) (q (w 0xb84069888b0ea2 0x328c28883d910a2 0x4c2b5826d193a 0x9402440478092) (w 0x714117828e804b 0xe8c60181370c0e 0x34c2d180490ad6 0xf94117405582f2)))) (q (q (q (w 0x15ac0b3823f0bde 0x180c0de40718b46 0x154038828f0da2 0x34c0f7802f02f2) (w 0xbe024856b108a 0x10bc4d9819300b5 0x13244d68c6b0d2e 0x1354308841d09ca)) (q (w 0x168c024856b005e 0x10c2b58024805f 0x1560248007005a 0x5241e2802f0041) (w 0x10c009804700aa 0x1e0038049005a 0x2a1c5688b29014d 0x56441a40218826))) (q (q (w 0x1bdc41b402d906e 0x1e0038044805f 0x16bc0c98d210d35 0x1e00388408087) (w 0x14142ea889d00a5 0xebc02480390d22 0x2a6c3b1404585de 0x1f640338045107a)) (q (w 0xbbc01c824f02da 0x20940f4896d0396 0x20ec0248655075e 0xec4a74045906e) (w 0x1d9c041801d0fa6 0x24d2023c96d0396 0x21fc471869d0cc6 0x114003405393ee))))) (q (q (q (q (w 0xd2c1778276808b 0x19bc32785d50dbe 0x15602486910a0a 0x20f400b8a9b00f1) (w 0xec131813500aa 0x16418a894f0fb2 0x20c01b803f01f6 0x9c41b883b0072)) (q (w 0x12432a81e900da 0x33c06980c7000e 0x1ab201dcbbd008a 0x2d6467740458ece) (w 0x60c10f87a50f06 0x33c32a8725134a 0x1a8c26a887f008a 0xb94114880880ab))) (q (q (w 0x83c05a405989aa 0x11402a80590f86 0x1a8c5f6887f0e4a 0x195401d822b09aa) (w 0x43441b403b800e 0xec02dc04900ab 0x323c07f81aa80cf 0x19c5de826d1066)) (q (w 0x214201dc0070076 0x15f441e40678026 0x1d1c3a485650116 0x9c036826d0c36) (w 0x1242b3808a80e3 0x2240a6816080f3 0x3bc007811f0f1a 0x754035407d81c6)))) (q (q (q (w 0x1f43e0801700ca 0x245a00bc2650696 0x27dc43f8a0f019a 0x5b43ec8017062a) (w 0x1c403c883d049e 0x25b446982ef02ea 0x78c3a48747083e 0x20dc01c81190e86)) (q (w 0x9c136861b0caa 0x12402a804900da 0x5e003803b177a 0xdfc0e5849b1215) (w 0x1140678a210dd2 0x1a5c43f8725042e 0x184467886a309aa 0x83444840398caa))) (q (q (w 0x2b426985090946 0x9b436583e70c4a 0x3fc4a7819d033e 0xec00b8bbd0072) (w 0x128c45a4017800e 0x121434b813c8077 0x196267840d0cae 0x2f46298c73051d)) (q (w 0x1243b385670a1a 0x1814461406b8b4e 0x28846a6813506ca 0x1242b386711a02) (w 0x112a038c0c9019e 0x1e61f38509043a 0x26bc5108d131239 0x32406785670d7a)))))))) (q (q (q (q (q (q (w 0x124038812907ce 0x19540f4804680e3 0x1f65de804783b6 0x1c03e82c71779) (w 0x24d203ec04900aa 0x11f44e48399012e 0x245c3c3848106fa 0x1cdc0d1860b02e6)) (q (w 0x643c987050e46 0x78c0018001002a 0x11c3a487470e86 0x195413688d303d2) (w 0x2ef4042c76703b6 0x1f40248055083e 0x3a045c007002e 0x20dc41d814305a2))) (q (q (w 0x133418a823b0c9e 0xd8458989170bca 0x68c0aa8675080a 0x10ac2148c830e6e) (w 0xbbc3a180110002 0x7a40238757010a 0x76c32a866f12da 0x175402480550ece)) (q (w 0x27452185ca8023 0x2c7426e83610bca 0x1c040b989c90442 0x1eb438f8a4d0b56) (w 0x1c4c38787290e7e 0x34409981090e1a 0x76c32a80030002 0x174415440858ece)))) (q (q (q (w 0x22cc02283b10426 0x55425289f71392 0x1d9c0ed8691093a 0x17542f6804900aa) (w 0x10ac2c18214812f 0x21404b8935120e 0x76c04580110462 0x12400b8055000e)) (q (w 0xf0c4e4401180fa 0x320c1b0809d0782 0x5cc125827d0432 0x1e4c391874b0c16) (w 0xc00a80190f96 0x1d1c3a186ed03c6 0x234c0f480470e92 0x76c32a826d12da))) (q (q (w 0x2ef402480550ece 0x5c003807d0022 0x20dc0ec88348007 0x34c00b883b1072) (w 0xb941b440038006 0x1b2c3bd829f0a9e 0x186c2d282ff0002 0x2640bd400184da)) (q (w 0x1df414887290e26 0x34bc1b486070eea 0x80c02282e5007a 0x168c5bc81db0002) (w 0x12402a80490ace 0x20e429b88348003 0x99436e834a8023 0x129412383151072))))) (q (q (q (q (w 0x222c10c82ef093a 0x441e88370022 0x60248055177a 0x2ef41368c7107e5) (w 0x33c32a85a3134a 0x1c00b80010192 0x4441b40158006 0x34c02a8015107a)) (q (w 0x1c02480030002 0x20cc5de4001802e 0x4636b88388007 0xbbc41d88d70351) (w 0x1f2449a8cdd092e 0x22ac04184db006e 0x7a418b88351022 0x19544d28c8f01fe))) (q (q (w 0xc06780d3177a 0x1cba00ac0070002 0x19e40bd858314da 0x18044d2813b124e) (w 0x317c0568bdd08fa 0x323c07f894f0436 0x34c00a8bbd04da 0x400180c9019e)) (q (w 0x20ea001c007002e 0x323c18a8839034e 0x5c001883d0022 0x79a001c0490002) (w 0x31c401383170d96 0x9b464780ff0a8a 0x1b2c3d340158caa 0x80c69784430c0e)))) (q (q (q (w 0x9443958a210e92 0x344435e878306fe 0x26b42d189e3134a 0x90c32a856716f2) (w 0x12200cc0150092 0x5600c80150022 0x660ed813b12d9 0xc7c25383790501)) (q (w 0x2bbc510875b0f46 0x2b41e8801901a6 0x1b2c4a7819f033a 0x9b464780ff0a8a) (w 0x40018015177a 0x8d2000c017000e 0x3f41b540039442 0x136420688ab088a))) (q (q (w 0x19340dd401586fa 0x53c019800f16d2 0x104c25d86371226 0x4327883708c2) (w 0x1c0c0e540178092 0x740df83ac8033 0x2c742d484dc803b 0x1d1c43f89f70f52)) (q (w 0x344416b40338f4a 0x8fc2d58ad91392 0x1954008856d0066 0x46024876703b6) (w 0x36a44c2801d12cd 0x34c00880d303b6 0x42828017106a 0x80c0b14011800e)))))) (q (q (q (q (q (w 0x4c41b48271016e 0x2af428587770dd2 0x1744e48d1109a2 0x26c2d5823700be) (w 0x1d9c0ed80530f4a 0x12432a81830ada 0xce3d28052802f 0x36006806d0031)) (q (w 0x9c4c2801d11a5 0x11200cc26d07b2 0x10c4748081018e 0x133427e84f710fe) (w 0x59441d89d703ca 0x20941948049107a 0x17dc01b812a803b 0x1aa468184970936))) (q (q (w 0x60c4d2856d0066 0xd2a01bc0490caa 0x35417e89bb0146 0x1b7c06480370426) (w 0x742ea856d002e 0x20940908329022e 0x1954348866f0c9e 0x5e0248839106e)) (q (w 0x2614013800d0031 0x20d42b6807e801b 0x20e40068017004a 0x1c0248011106e) (w 0x17c09c40118002 0x2de43c9889f0dde 0x1143a387490e86 0x269469c87670ada)))) (q (q (q (w 0x1e2a00bc0490caa 0x8dc26d80611a22 0x5c15680d50b56 0x26942b687670246) (w 0xf4200bc6550092 0xa042c189ad0172 0x141413786a91a06 0x6602480bb000a)) (q (w 0x12432780b30375 0x12c00b401d8002 0xa2c1c240178a0a 0x1c743748cdd0bb6) (w 0x15b437687430f92 0x12405d8655134a 0xa01bc0c9019e 0xdc06a85ab00ba))) (q (q (w 0x26942b680190246 0x141402480bb0caa 0x3fc1ea804c8007 0xc1368c8f133a) (w 0x7400b80cf0192 0xe00380010022 0x9fc3e187770029 0x135401c80590e4a)) (q (w 0x5632a86a317da 0xb4c3ec87d1011d 0x12f40198b730dbe 0x542ea856d134a) (w 0x21fc41d8825008a 0x1a8c26a8039001a 0x195400880031072 0x19bc024864f0d22))))) (q (q (q (w 0x2692001c001000e 0x16a006c8230c06 0x1a9411c40118006 0x27c42f340158526) (w 0x8cc1ee83f70b42 0x13cc25d843f0296 0x1754008800500ce 0x4024801d0ada)) (q (w 0x5aa00bc0031086 0x4c0ef401983ee 0x6b4049401d8092 0xbf41a2800f0b82) (w 0xff40dd8019022e 0x20f421f83a10662 0x124327884308ee 0x5c00e843d0002))) (q (w 0x226a00cc0030022 0xa3418881290a12 0x176433f40338526 0x30c094807100f2) (w 0xcc0bc800d047e 0x37897a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,83566440808473),(1,83571406970905),(2,123703179010133),(3,83571205644313),(4,2040039),(5,140203840405625),(6,563012079385419817),(8,83568655507481),(9,17114497145),(10,68312168003976199108206612),(11,123705259106329),(12,83570400337945),(14,8265096177417953124377),(15,1130522268021194885),(16,609132998292234707023437136018),(17,127008694263961),(18,968390475097317429),(19,572025875844210733),(20,120958896783493),(21,314474553374970580061811040311),(22,14363033724),(23,139102583201876),(24,16980295765),(25,309514329482474437424846217241),(26,959356890315292805),(27,20771479601469490906797596686432935961),(29,1837537373954220110),(31,34088551882759),(36,983093),(37,3209981195944777162772),(39,1548340),(40,17114521721),(42,8456708182),(49,66527433515093),(50,698235964667900163703804739609),(52,8707908162163903733966),(53,20771479601469491128126997074685468692),(55,123709421158521),(57,98530627489892763070308375),(58,315820422423669199062924141925476197638185),(59,117108257235078),(60,2535556245424434203213814294560772),(64,8117549295362765340820),(67,1139543211305844886),(70,16778747956),(74,999912929481638023),(79,16979255381),(80,8486515702584237539391),(82,1062973771168653364),(84,140750106263727),(87,30239120072723),(88,315814604880694954713401126038270256685093),(93,572025879736803407),(95,5152341178370925285346085134778534),(96,132506655056079),(97,215419702678512448858147201044),(101,97868145918004),(107,562980193548214313),(108,232759024621528839717696741380),(109,3099287203109908037636),(110,3837170492802037260324),(111,132506252386457),(112,120958896726068),(114,959370085729984564),(115,16980385847),(118,10000310324),(120,14295408692),(121,9408879933364500881543),(123,257508152820024850473084444693),(133,120960709206149),(135,10268893316),(139,14295687315),(141,18740600954530314533937159),(146,959382182504931380),(149,990910129816879238),(157,38084373326079461861720089),(161,1040453574143393927),(174,927853686176268383),(175,68727664771117),(177,36876001039406278252265522),(183,972895731307454597),(184,1040435979809603719),(187,1153061707843379404),(190,9372081013107238641757),(192,596759038729724015453832396852),(194,1139507474359001140),(195,11611185204),(196,132506252402841),(197,11074052148),(198,73753035303663857673084969),(204,2535600816101699320319713485258777),(210,418881500093194260),(215,69823509836055603530154167),(216,31435281291173554540453893),(218,819750800901324841),(220,1139543211104305204),(224,1499188),(229,1783494176009527342),(231,4464620995138008784904),(232,1148531717184864401),(233,426024),(235,1153060609002889428),(238,1130524467246309524),(241,220455974060076),(244,572024226576769071),(246,9371954913422083604630),(248,72543482231654146223382581),(253,4686035995257410584622),(254,1148550410426351764),(255,9445746397715199795397),(256,563003285439995957),(259,986405426315788420),(260,127008694264021),(261,332153143341275585517880599836056885665817),(268,37783064348007571302817812),(273,36574175367821401210085417),(274,983064),(275,1148530067917381655),(278,118761551667348),(286,131234037019068516830590083078),(288,74357940935341591244529716),(294,20771641885506934663654495469762322457),(297,8523395679382683140228),(298,132505916547220),(299,990909028627521670),(300,4648827229846032924694),(302,4949457653958377543242946385707060),(303,122057670140046),(307,8265096177419094245429),(313,69521167682613175105888309),(314,76170259690504630817267765),(316,1144031413340717080),(317,27808430148951558582378502),(322,314474552009668293987433381909),(323,136905372737751),(324,8275537592842924453146164743209004),(334,2007092),(341,1153060609606910004),(343,9076838533990616522902),(345,132506654711860),(348,2039848),(352,382828509992763397),(353,2039860),(359,139100906020916),(363,29017724939481407440912404),(369,14429610036),(370,69827377619015),(371,4949373458314025134617996554346517),(372,990910129817288756),(373,120956615032884),(374,1022421581635739802),(382,1548462),(387,16980090932),(388,1062973770631782452),(389,9445818463005751959728),(402,97316846575758),(409,140203840512216),(410,8523368657784918974599),(415,38387859348748908074704921),(423,10000318516),(429,1139528917520515124),(431,309511305987302251089151295506),(439,9076798001593970188423),(448,8855504629448483774586),(477,314474553042879639991171342361),(484,139103322169497),(487,8523382169133892935827),(492,238718270792998917),(499,53332421566486),(501,1099010816069132484),(508,4686036006805437251688),(525,508963389318750249),(543,17114554581),(547,47834259382294),(567,9002984003701568995476),(583,140203907670230),(606,309519165554809374606010613785),(612,4169432591650964299855),(623,572017632325853206),(636,972894631594926228),(653,8302025743848468627606),(661,1130522268155822230),(662,73753072152125359902728340),(667,132506252402901),(669,215426956565512051909910904836),(671,972895730905170073),(680,309519165370229344977742381060),(682,139102651064473),(696,959379433189441681),(701,314474552489441285133971152949),(703,1117024664621465641),(707,609138438975003871652071530521),(728,9445881510652964102334),(730,990895281846394932),(774,1062973771169169572),(777,139102583955577),(794,3099219650765100589062),(822,563000534983155732),(830,140753663434968),(834,61578758774869),(843,51682885181459),(847,76473782561672966144917711),(849,572025878663061551),(851,121504558719084),(852,68725651234869),(853,4464607518426269147177),(855,29139474259987),(858,1067421837673799700),(870,7859159749997756579892),(880,247720521641435143),(882,216055242866692),(884,218254266122244),(893,309510701745762383706624155669),(894,16980517084),(899,25389656068923175989297158),(904,1098998720098902164),(909,837764098489966724),(912,968387732090044561),(914,563017030140936269),(918,4685981958108659130390),(926,436900846203306001),(927,216057927548972),(929,217707194990636),(932,224854020571180),(935,8486502191785355755670),(947,68723436593172),(950,98530332310453589293457414),(951,15101305038),(955,3252551),(959,4685972942113311342617),(961,217709342736460),(968,257516917532217056534332588038),(984,4169432557562009690129),(991,17114587340),(992,120410818969748),(996,37783101318059662709833774),(998,31131979875570177766735876),(1000,12483698833),(1001,1787959290313760772),(1007,38387564205356124442271766),(1011,17593863946245),(1022,314474552673922236670552981580),(1038,4685981958111276490793),(1068,130304812507261),(1084,37783064370525569775231029),(1087,69827377741886),(1096,391843406298685460),(1098,1153060609002791125),(1102,14295408774),(1104,34088551882774),(1109,69825095983126),(1110,51682885427219),(1111,1564844),(1112,9371959417022582866041),(1113,3542202753600629358668),(1119,119307280056406),(1130,1153060609002799292),(1136,4648854256392002174998),(1137,69825498669118),(1140,14832804046),(1147,1253416),(1156,121504424476732),(1157,69827377725500),(1162,4132561606655657492524),(1163,34088551882790),(1169,508960090381033489),(1174,16980336855),(1178,69827377856604),(1189,4685909891719534927897),(1190,1253430),(1194,140750106255527),(1197,436871705521209361),(1199,4132561614353581309996),(1218,571987392802971689),(1224,13826097307),(1225,33854018585804027250196524),(1228,1787976884513071108),(1230,391843407506776071),(1245,79167588868105),(1249,9445872510601608790204),(1251,4058752127206894788649),(1252,69827377872990),(1259,126451958226985),(1266,123709353918617),(1272,131951059410985),(1275,69827377872958),(1278,131949516365865),(1283,2287643990609495269397),(1287,34088551653395),(1293,797194311400996872),(1294,999917327528108167),(1298,14967038156),(1307,274751466596843564),(1310,567488191557648428),(1321,140750106263724),(1326,34154294447124747430969348),(1327,3837386676580274069545),(1328,436871705521192977),(1331,382828510462550021),(1337,2515249074903823188992562502352900),(1345,572024229395554336),(1346,468396903785209861),(1347,119861063303365),(1352,972895723387936791),(1354,572024229395554366),(1358,83572547723273),(1360,3579060193706555678737),(1367,16980353230),(1369,1153054008510218385),(1371,936845489248256133),(1372,1153060609002537147),(1374,1783495277937418316),(1395,210474894029341685010047090692),(1418,9003002018649968648388),(1422,52232909922324),(1428,122609976647877),(1430,16980517041),(1432,990910679573217428),(1441,8523368657784918950023),(1446,4169432557562143907857),(1447,468400752277233669),(1449,118207634522244),(1451,1040453574210543748),(1454,9335178535359059959996),(1455,9076770979996205965462),(1468,572025879736934462),(1473,138554573168781),(1474,4685756755037546512428),(1484,103913848496181),(1487,1108005919353659542),(1492,131956831232041),(1501,252566971723193293342576549927),(1503,1837535725022232626),(1519,1153061699789250623),(1526,572025879535558743),(1544,1153045214430691535),(1553,3837386660635610390535),(1556,47833453633555),(1557,139103053717710),(1559,391843405828882440),(1563,119860794851527),(1566,47832447107091),(1567,563017029335531597),(1578,307043285955930541509908742220),(1588,468412297619251205),(1595,4058752127205888040982),(1609,572025878663061566),(1611,9076870068535266394247),(1614,463904850171043881),(1617,463901001746030614),(1624,423386197419933721),(1643,463904850170945558),(1656,572024229798355023),(1686,468430991934283783),(1689,563017030140862524),(1692,391835709247488007),(1712,1253428),(1738,1783487578738401321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2609619 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x34336806b0185 0x1f340e64039897a 0x5e4006856d006e 0xde02484bd0066) (w 0x1c5c33b80650f91 0x106c3a481e30076 0x132400686030c0e 0x73201ec0490ada)) (q (w 0x3e437487cd1b2a 0x12469c856d0266 0x1abc52e81c88087 0x3a022c0490ada) (w 0x9ac1ac811702e2 0x12c1478015104a 0x24240ee40158a52 0xe1c2e286b70ca6))) (q (q (w 0x54063822d0f7e 0xda00ac43f0c86 0x4a409780790d52 0x5441d80390192) (w 0xcc425e803302f2 0x227400f800e802b 0x171428080f30d6e 0x191c21f8529035e)) (q (w 0x4740e8401f822e 0xf9c058800f150e 0x4b40e28175006a 0x10fc021829100ae) (w 0x112019c3d9022e 0x32414587cd1846 0x15fc01e83d90066 0x4ec412801f1076)))) (q (q (q (w 0x1f64198801505e2 0x20e423b84bd02da 0x17542b6800d1086 0x10f400b801d0032) (w 0x1c00080030022 0x63f580490c9e 0x20746518a91138d 0x1e47b80008007)) (q (w 0x49c1468635051d 0x9b4081800d8002 0x409380d88023 0x9b4147828d0036) (w 0x104c5a189d6802b 0x408a80070092 0x168c0018006802f 0x10d45cc89c28007))) (q (q (w 0x1a7a00cc6330da6 0x1d3c30b88af0b2a 0x14fc27e8b5f186e 0x225400c84c31856) (w 0x104c42086d30c66 0x327200cc0010226 0x9d443688650142 0x6e0008113000e)) (q (w 0x7664e8315010d 0x6400d80010226 0x9cc42f401f800e 0x6400d83c9003e) (w 0x9d443240198002 0x6e000846508d2 0x44c003801d04e5 0x7442f401f8002))))) (q (q (q (q (w 0x11a4232801b003e 0x1c00081130032 0x24d41c489148033 0x13f427b803b070e) (w 0xc5418b874f0e92 0x261406b8c9d19e2 0x40898655000e 0x1a9a00ec83b0037)) (q (w 0xe2431b8431122a 0x13f427b8a25150e 0x327418a83170e9e 0x44c003898501ae) (w 0x217a00fc4130002 0x175400e801f0a6e 0xce00d8272803b 0x272442383890511))) (q (q (w 0x1d2426684ed144a 0x327418a83170e9e 0x44c003898501ae 0x62442f40358002) (w 0x400e8033006a 0x9445f401d8baa 0x400e84650067 0x11ba00cc019087a)) (q (w 0x99c543863704f2 0x1d3c27684fd09ee 0x124028843d024e 0x1194133401d8002) (w 0x3d418a801d08d2 0x764378ca3193a 0x14421e80010032 0x2c5200cc049000e)))) (q (q (q (w 0xe1c0f884c306a6 0xf2427e84f710c2 0xc54438874f0c62 0x44c0038c9d0006) (w 0x155413940378002 0xdc43683c910be 0xd200cc0190002 0x20ec001801b003e)) (q (w 0x10f401940038032 0x74001800108ca 0x1c028843d0002 0xe1a001c8250092) (w 0x44c5cf8b5f09f2 0x1194209833500ee 0x9400186490002 0x400180231072))) (q (q (w 0x1a2001c001056a 0x1b4c2c681d7112a 0x2a1a00cc0c10a52 0x18dc007818d079e) (w 0x4232801702de 0x27f406085290aca 0x1c024800313ae 0xe240ae8724802f)) (q (w 0x7a448b8915062a 0x24d410c81130df6 0x21e42508201004e 0x3042b681891072) (w 0x275c00c88410caa 0x154000856513fa 0xc00b8835087a 0x44a68049000e)))))) (q (q (q (q (q (w 0xc30988408007 0xa143b340178092 0x20da00cc001024e 0x15c4113401b8006) (w 0x7613682ef11c2 0x9b4450803f0019 0x112c172857a801b 0x1ba4542829f07ce)) (q (w 0x64456874306be 0x35c4c28c9309aa 0x7e003826d133a 0x7f465182ef0021) (w 0x1c247883b01d2 0x210c000841f0006 0x20f420f801b003e 0x27c4198801c8047))) (q (q (w 0xd7c0638b4f1086 0x72c47089990202 0x8c2ea80d704da 0x107c00d801f000e) (w 0x1aa42518162803b 0x28f420784d30cb2 0x1c1c00a8ca307ce 0x49c00e8011001a)) (q (w 0x9b44ce80d70002 0x107c00d801f000e 0xfa461e823c801b 0x88c0c880dd039a) (w 0x26740008127047e 0x34024800704da 0x146a006c01b0046 0x43c1c38c110686)))) (q (q (q (w 0x18dc11683590e22 0x11b407489e50976 0x5c00680011072 0x18c41a400d904a) (w 0xad4024800d0036 0x15c41c3400d8002 0xc01740118f82 0x1d200bc41f0092)) (q (w 0x24d41d884970022 0x5448a899305de 0xc41280d70032 0x107c2b5856d0aca) (w 0x1c943518bed13ae 0x6c074865509aa 0x1c00680171082 0x156200ac0010092))) (q (q (w 0x54325811103da 0x2fb443f85a1062a 0x1594001869109aa 0x5c420801b0a0a) (w 0x12400089d70a52 0x210a00ac00d000e 0x27f44eb8015091e 0x1c024800d0006)) (q (w 0x3406f89fc802b 0x5441c80070092 0x1ff441c40018002 0x143428655187e) (w 0x20dc41a8843080e 0x342b5856d005a 0x1240008013000e 0xe6b080018006))))) (q (q (q (q (w 0x74a002c0010481 0x6d405f40078002 0x97c00780a9156e 0x13f404882e30286) (w 0x9541a5400d809e 0x5600084bb009e 0x1faa00bc57102ed 0x2d4c22f40198006)) (q (w 0x29418584fd06de 0x235430b861f1856 0x1b4c59683070556 0x6e00084130b1a) (w 0xd6c366861d0041 0x39449684c701e2 0x2ca4129401d8002 0x7200fc41306b2))) (q (q (w 0x1c8200ec001060e 0xb8c0958011023e 0x1f6400084c701e2 0x5d40c387b1115e) (w 0x27f441e8307003a 0x210400c80010036 0x20fc4208613000e 0x76171801e8037)) (q (w 0x6a011c649055d 0x2ae200dc0010586 0xb0a012c001059e 0x1c6c0b440278002) (w 0x185c457818b011a 0x9ac22f80cb0d9a 0xa84266835d01ea 0x104c43f8a5f054e)))) (q (q (q (w 0xb8c02780f10036 0x252016c001032e 0x204594800f08a2 0xba408580211662) (w 0xc5418c81fb092e 0x1f0417184130036 0x52010c00101e2 0x5600086dd01e2)) (q (w 0x46000804f0021 0x1b24078804f002d 0x111c3b640178002 0x1ba42078c3d1852) (w 0xb2017c0ff0eee 0xb6000804f0042 0x20ea019c38f12bd 0xd64eb802d805a))) (q (q (w 0x20dc474801d05d1 0xd4060801d8002 0xd641e883700aa 0xb200ac8af0029) (w 0x1ca016c0350ada 0x181c39f82a50eea 0x153c2a5858505ca 0x168c18b831907f2)) (q (w 0x15b442a819716f2 0x15400d8035005a 0x4943f38550805b 0x8400f802301ea) (w 0x104c02782e3003a 0x400d802d006a 0x1f64006801c803f 0xa64282816d0dbe))))))) (q (q (q (q (q (q (w 0x1a4420985290032 0x4324801b0cde 0x341048838801b 0xd42ea8837003e) (w 0x15400c8007005a 0xf6c2e481ea801b 0x2440a2837100f6 0x95c0ad84f107e2)) (q (w 0x13c25d801105d6 0x20e200ec00101e2 0x20ec1dd82b3002a 0x419f801b107a) (w 0x1dfc3928bba802b 0x3fc26f894b09aa 0x1a6434b401f8caa 0x6c461780db0a76))) (q (q (w 0x1dfc4f889bb032a 0x20ec41c802b003a 0x7c2b685d5083e 0x3fc45580150176) (w 0x1c000801b067e 0x32c200ac019001a 0x65c66b8c7717be 0x123c36389d71076)) (q (w 0x3fc21e883d1086 0x188c29686cc803b 0x7e2c386b70c42 0x3400380150039) (w 0x91412c401d8032 0x65c63b85a7049a 0x7a010c56d01fe 0x4419887bf0b8a)))) (q (q (q (w 0x11dc3ec8643045a 0xa74078804f1086 0x20ec294843d024e 0x340038aa10042) (w 0x74282801b0032 0x1e42008c001002a 0xbc38f401f8002 0x2244099805f02e6)) (q (w 0x34b461e8b4d003e 0x7e2b680ff032e 0xcc430685b1150d 0x73c0528175040e) (w 0x56c3ec89bb1706 0x3c425d8017009e 0x14a441c88430d92 0x19bc20f801f1076))) (q (q (w 0x4400085d50036 0x7400a8019001a 0x702006c83f000e 0x3441240118002) (w 0x3601380010382 0x207426b850718a9 0x2bc37240158b46 0xda42138775150a)) (q (w 0x152c26b80410c0a 0x65c40e872d138e 0x20d200bc56d0b46 0x1344019401b801a) (w 0x7654185130a2e 0x940c380a903d5 0xc1c0dc8b2d0da6 0x29cc55e873c803f))))) (q (q (q (q (w 0x1b844ad8a610fa6 0x8e25088408043 0x9600d84970dfa 0x30fc2158609140d) (w 0x238c54a895f0726 0x57c49a8b85003a 0x175442086551a66 0x401280190036)) (q (w 0x76000800d003e 0x7400680131085 0x2d741c3401d904a 0x22bc23c87210a56) (w 0x47c1b98325030a 0x224006829d125a 0xc1c07085b5001e 0x299c010401f8002))) (q (q (w 0x9ec63486e88043 0x15b42c185d90f06 0x27dc54a811b107a 0x57c5c28a0f11c6) (w 0x210432a890b126a 0x6400e801b0046 0x842011c001000e 0x61c03d82e70d6a)) (q (w 0xa741a58a53062a 0x13c00680130fc6 0x64451b40258002 0x194c105867b02be) (w 0xb4c0a2808d05da 0x9411d87d10682 0x15b40cc87e3009e 0x21cc43b817d1246)))) (q (q (q (w 0xa7436f80070046 0x4c00d801d0a0a 0x8e000800d0032 0x127c24c816d0041) (w 0x20ec00f87d88043 0x14140108837003f 0x15b400a809f024e 0x125c24c866f093e)) (q (w 0x3b412e4015907a 0x20ec5ab836d0316 0x7c55784fd08f2 0x49c282829d002e) (w 0x20f44918307013e 0x6c00e8007002a 0x40118019001a 0x15400d80230062))) (q (q (w 0x209400d8023013e 0x5600082c3107e 0xb8a00bc001009d 0x414e401d8002) (w 0x860008308803f 0x7ea011c0010301 0x415940258002 0xb6000834e8057)) (q (w 0x3da017c0010b69 0x2a7450d40018002 0x1b7400b8ab30696 0x25540da4031862a) (w 0x109a019c55b192e 0x5441c4035834a 0xe661f82d6806f 0xee01b80e71081)))))) (q (q (q (q (q (w 0x16b400086090071 0x27dc43f82a70542 0xc40cb856b0caa 0x540cb856b0036) (w 0x1c093843d006e 0xca00dc03b0032 0x14a4006802310b2 0xfaa011c6490ade)) (q (w 0x17ac2f8838703fe 0xbf40f5834b000a 0x13b445780230b7a 0x14a401580c10c92) (w 0x7c00d86dd1076 0x154003803b006e 0xa1c41f4005887a 0x1ba002c037000a))) (q (q (w 0x11d433e401b801a 0x9c00686dd024e 0x20f400c8037000a 0xd44594005904a) (w 0x152c58e83b90c0a 0x15b42d1881d0d56 0x15b40cb872d0002 0x21fc2d482d68033)) (q (w 0x6441d401f93ee 0x5400688350fd6 0x140038003087a 0xe0401089908033) (w 0x1dbc016800f0052 0x74294837306da 0x461f801e8043 0x195415082a70c12)))) (q (q (q (w 0x5c01040018ada 0x40c78563003f 0x10f400a89f70b42 0x1fac32485290caa) (w 0xec00688350006 0x175401b8019000e 0x2b9c5df4001800a 0x16841fc85850e92)) (q (w 0xa7c14d85630582 0x14f42b68655031e 0x3a010c319062e 0x2d343ec802f143a) (w 0x5c00e801f0042 0x14a432a8025092e 0xc3f584ed0c92 0xec2b6800d106a))) (q (q (w 0x175401b8019000e 0x418c8315000a 0xda000c027107e 0x20fc003c0010036) (w 0x2ea43ef400f8572 0x89400480ff1076 0x3c0038837107e 0x600080050baa)) (q (w 0x4c3fd400780aa 0x4c45840098fee 0x40018008801f 0x2c4314003801a) (w 0x10f4003400990ce 0x11d41994007907e 0x24003800f10ea 0x540068003024e))))) (w 0x9c00080050baa 0x11104a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h64 h78 h79 h92 h96 h100 h114 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2609619 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4022 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1105 85),(R Z2062 u100 100),(R u57 Z2924 57)⟩,⟨(R u78 Z291 78),(R Z1282 u81 81),(R u37 Z2287 37),Z3192⟩,⟨Z528,Z1533,(R u79 Z2428 79),Z3384⟩,⟨(R u114 Z924 114),(R u101 Z1889 101),Z2753,Z3663⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4048,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1143 21),Z2124,(R u121 Z2940 121)⟩,⟨(R Z379 u136 136),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2341,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z557 79),(R (R Z1578 u15 15) u32 32),(R Z2486 u80 80),Z3472⟩,⟨(R Z958 u17 17),(R u101 Z1935 101),Z2806,Z3747⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4112 u36 36) u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1192,Z2183,(R u121 Z3028 121)⟩,⟨(R u65 Z446 65),(R u96 (R u92 Z1432 92) 96),(R u78 Z2371 78),Z3296⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u96 (R u92 Z1637 92) 96),Z2606,Z3519⟩,⟨Z993,(R u37 Z1973 37),Z2841,Z3817⟩⟩,⟨⟨⟨Z158,Z4137,Z158,Z158⟩,(R u96 Z1223 96),Z2250,(R u121 Z3132 121)⟩,⟨(R u78 Z491 78),(R u85 Z1475 85),(R Z2408 u15 15),Z3317⟩,⟨(R (R u79 Z771 79) u80 80),Z1783,Z2645,Z3611⟩,⟨(R u21 Z1050 21),Z2020,(R (R Z2881 u64 64) u184 184),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4027,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1109 85),(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨(R u79 Z331 79),Z1296,(R u101 Z2310 101),Z3207⟩,⟨(R Z538 u15 15),(R u96 (R u78 Z1540 78) 96),Z2439,Z3417⟩,⟨(R u114 Z928 114),Z1905,(R (R Z2776 u50 50) u53 53),Z3670⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4055,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1158 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2945 121)⟩,⟨(R Z404 u80 80),(R u92 Z1372 92),(R Z2353 u14 14),Z3252⟩,⟨Z566,(R u96 (R u79 Z1585 79) 96),(R u121 (R u114 Z2516 114) 121),Z3489⟩,⟨Z971,(R u101 Z1939 101),Z2814,Z3755⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4117,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1203 u32 32),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨Z462,(R u96 (R u92 Z1437 92) 96),(R u78 Z2375 78),(R u96 Z3300 96)⟩,⟨(R u78 Z651 78),(R u96 (R u92 Z1650 92) 96),(R (R Z2615 u59 59) u179 179),Z3525⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1986 101),Z2851,Z3824⟩⟩,⟨⟨⟨Z172,Z4150,Z172,Z172⟩,(R u96 Z1228 96),Z2256,(R u121 Z3144 121)⟩,⟨(R u78 Z498 78),(R u85 Z1490 85),Z2413,Z3321⟩,⟨(R (R u79 Z775 79) u80 80),(R (R Z1787 u33 33) u36 36),Z2654,Z3633⟩,⟨(R u85 Z1066 85),Z2031,(R (R Z2885 u64 64) u184 184),Z3924⟩⟩⟩,⟨⟨⟨⟨Z35,Z4034,Z35,Z35⟩,Z1128,(R Z2086 u33 33),(R u121 Z2932 121)⟩,⟨(R u79 Z335 79),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3211⟩,⟨(R u79 Z544 79),(R u78 Z1545 78),(R (R Z2457 u44 44) u176 176),Z3427⟩,⟨Z941,(R u37 Z1910 37),(R u114 Z2792 114),Z3697⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4063,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1168 85),Z2164,(R u121 (R u114 Z2977 114) 121)⟩,⟨(R u1 Z414 1),(R u92 Z1424 92),Z2361,Z3260⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u96 (R u79 Z1589 79) 96),(R u114 Z2588 114),Z3496⟩,⟨Z981,Z1958,Z2826,Z3767⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4123,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1215,Z2206,Z3099⟩,⟨Z474,(R u92 Z1444 92),Z2385,Z3304⟩,⟨(R u78 Z706 78),(R (R (R Z1735 u33 33) u36 36) u50 50),Z2626,Z3598⟩,⟨(R u92 Z1017 92),(R u101 Z1996 101),(R Z2856 u117 117),Z3868⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4163,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u57 Z1245 57),(R Z2270 u100 100),Z3166⟩,⟨(R u78 Z504 78),Z1507,(R u79 Z2417 79),Z3327⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),Z1810,(R u114 Z2675 114),Z3641⟩,⟨(R u21 Z1078 21),Z2046,Z2895,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4041,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1133 21),(R u121 Z2102 121),(R u121 Z2936 121)⟩,⟨(R Z349 u69 69),Z1341,Z2330,Z3231⟩,⟨(R u79 Z551 79),Z1571,Z2478,Z3447⟩,⟨Z946,(R u37 Z1914 37),(R u114 Z2796 114),Z3742⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4105 u36 36) u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1180,Z2168,(R u121 (R u114 Z2981 114) 121)⟩,⟨(R Z429 u137 137),(R u92 Z1428 92),Z2367,Z3291⟩,⟨(R Z613 u80 80),(R u79 Z1596 79),(R u114 Z2592 114),Z3503⟩,⟨(R Z988 u81 81),(R u37 Z1969 37),Z2837,Z3810⟩⟩,⟨⟨⟨Z146,Z4130,Z146,Z146⟩,(R u96 Z1219 96),Z2219,(R u57 Z3112 57)⟩,⟨(R Z481 u14 14),(R u21 Z1456 21),Z2394,(R u96 Z3308 96)⟩,⟨(R (R u78 Z721 78) u80 80),(R u114 Z1758 114),Z2641,Z3606⟩,⟨(R u92 Z1033 92),(R u101 Z2000 101),Z2863,(R (R Z3906 u36 36) u100 100)⟩⟩,⟨⟨(R u78 Z284 78),(R u121 Z1271 121),(R Z2275 u100 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z516,(R (R Z1526 u14 14) u32 32),(R u79 Z2424 79),Z3359⟩,⟨Z897,(R u37 Z1873 37),Z2682,Z3647⟩,⟨(R u21 Z1083 21),Z2053,Z2909,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4023,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1106 85),(R Z2063 u100 100),(R u57 Z2925 57)⟩,⟨(R Z296 u69 69),Z1288,(R u37 Z2290 37),Z3193⟩,⟨Z532,(R u78 Z1536 78),Z2429,Z3385⟩,⟨(R u114 Z925 114),(R u101 Z1891 101),Z2767,Z3665⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4049,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1144 21),Z2135,(R u121 Z2941 121)⟩,⟨Z382,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2343,(R (R Z3237 u59 59) u191 191)⟩,⟨Z558,(R Z1579 u15 15),(R Z2487 u80 80),Z3473⟩,⟨(R Z959 u17 17),(R u101 Z1936 101),Z2811,Z3749⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4113 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1194,Z2188,(R u121 Z3036 121)⟩,⟨(R u65 Z449 65),(R u96 (R u92 Z1433 92) 96),Z2372,(R u96 Z3297 96)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u96 (R u92 Z1639 92) 96),Z2607,Z3521⟩,⟨Z996,(R u37 Z1974 37),Z2842,Z3820⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4138,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u96 Z1225 96),Z2252,(R u121 Z3137 121)⟩,⟨(R u78 Z492 78),(R u85 Z1478 85),Z2409,Z3318⟩,⟨(R (R u79 Z772 79) u80 80),Z1784,Z2646,Z3612⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2021,(R Z2882 u184 184),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4030,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1110 85),(R u57 Z2074 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z332,Z1305,(R u101 Z2311 101),Z3208⟩,⟨(R u79 Z539 79),(R u96 Z1541 96),Z2444,Z3420⟩,⟨(R u114 Z929 114),(R u37 Z1906 37),(R (R Z2778 u50 50) u53 53),Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4056,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1159 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2973 121)⟩,⟨(R Z405 u80 80),(R u92 Z1376 92),(R Z2354 u14 14),Z3257⟩,⟨Z567,(R u96 Z1586 96),(R u114 Z2579 114),Z3491⟩,⟨Z972,(R u101 Z1940 101),Z2815,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4120,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1204 u32 32),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3040 121)⟩,⟨Z463,(R u96 (R u92 Z1438 92) 96),Z2376,Z3301⟩,⟨(R u79 Z660 79),(R u96 (R Z1656 u80 80) 96),(R (R Z2616 u59 59) u179 179),Z3545⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1987 101),Z2852,Z3825⟩⟩,⟨⟨⟨Z173,Z4151,Z173,Z173⟩,Z1235,Z2261,(R u121 Z3150 121)⟩,⟨Z500,(R u85 Z1493 85),Z2414,Z3322⟩,⟨(R u79 Z776 79),(R (R Z1788 u33 33) u36 36),Z2656,Z3635⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2032 u36 36),Z2889,(R (R Z3928 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4038 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1129,(R u121 Z2093 121),(R u121 Z2933 121)⟩,⟨(R u79 Z343 79),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3225⟩,⟨(R u79 Z545 79),(R u78 Z1546 78),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3430⟩,⟨Z943,(R u37 Z1911 37),Z2793,Z3701⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4064,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1169 85),Z2165,(R u121 Z2978 121)⟩,⟨(R u1 Z417 1),(R u96 (R u92 Z1425 92) 96),(R u78 Z2362 78),Z3261⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u79 Z1591 79),(R u114 Z2589 114),Z3498⟩,⟨Z982,(R u37 Z1959 37),(R Z2829 u53 53),Z3769⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4124,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1216 96),Z2211,Z3105⟩,⟨Z475,Z1447,Z2387,(R u96 Z3305 96)⟩,⟨(R (R u78 Z718 78) u80 80),(R u114 Z1755 114),Z2630,Z3601⟩,⟨(R u92 Z1020 92),(R u101 Z1997 101),(R Z2858 u117 117),Z3872⟩⟩,⟨⟨⟨(R Z193 u100 100),Z4164,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u57 Z1248 57),(R Z2271 u100 100),Z3168⟩,⟨Z509,Z1518,(R u79 Z2418 79),Z3328⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z1811,(R u114 Z2677 114),Z3642⟩,⟨(R u21 Z1080 21),Z2047,Z2906,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4043,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1140 21),(R u121 Z2106 121),(R u121 Z2937 121)⟩,⟨(R Z375 u136 136),Z1352,Z2332,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z554,(R (R Z1574 u15 15) u32 32),(R Z2483 u80 80),Z3449⟩,⟨Z953,(R u101 Z1932 101),(R u114 Z2797 114),Z3743⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4107 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1182,Z2169,(R u121 Z2982 121)⟩,⟨(R u65 Z434 65),(R u92 Z1429 92),(R u78 Z2368 78),Z3292⟩,⟨Z618,Z1597,(R u114 Z2593 114),Z3505⟩,⟨Z989,(R u37 Z1970 37),Z2838,Z3813⟩⟩,⟨⟨⟨Z147,Z4131,Z147,Z147⟩,Z1220,Z2220,(R u57 Z3117 57)⟩,⟨(R Z484 u14 14),(R u21 Z1461 21),Z2399,(R u96 Z3309 96)⟩,⟨(R (R u78 Z723 78) u80 80),(R (R Z1760 u97 97) u100 100),Z2642,Z3608⟩,⟨Z1038,Z2009,Z2869,Z3907⟩⟩,⟨⟨(R u78 Z287 78),(R u121 Z1274 121),(R u37 Z2278 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z520,(R u96 Z1527 96),Z2425,Z3372⟩,⟨(R (R Z906 u17 17) u50 50),(R u37 Z1875 37),(R u114 Z2684 114),Z3649⟩,⟨(R u21 Z1084 21),Z2057,Z2910,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4024,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1107 85),Z2064,(R u57 Z2926 57)⟩,⟨(R (R Z324 u5 5) u15 15),Z1293,(R Z2299 u173 173),Z3205⟩,⟨(R Z533 u15 15),(R u96 (R u78 Z1538 78) 96),Z2435,Z3388⟩,⟨Z926,(R u101 Z1895 101),Z2768,Z3666⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4053 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1154 u151 151),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2943 121)⟩,⟨(R Z400 u80 80),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2346,Z3245⟩,⟨Z562,(R u96 (R u79 Z1582 79) 96),Z2488,Z3475⟩,⟨(R Z962 u17 17),(R u101 Z1937 101),Z2812,Z3752⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4114,(R Z113 u131 131),(R Z113 u131 131)⟩,Z1195,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3037 121)⟩,⟨Z455,(R u92 Z1434 92),(R u78 Z2373 78),Z3298⟩,⟨(R u79 (R u78 Z647 78) 79),(R u96 (R u92 Z1643 92) 96),Z2610,Z3522⟩,⟨Z1001,(R Z1983 u167 167),Z2849,Z3821⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4139,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u96 Z1226 96),Z2253,(R u121 Z3138 121)⟩,⟨Z495,(R u85 Z1481 85),Z2411,Z3319⟩,⟨(R (R u79 Z773 79) u80 80),Z1785,Z2647,Z3613⟩,⟨(R u85 Z1060 85),Z2025,(R (R Z2883 u64 64) u184 184),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),(R u57 Z2076 57),(R u121 Z2930 121)⟩,⟨Z333,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2313 101),Z3209⟩,⟨Z542,(R u96 (R u78 Z1542 78) 96),Z2450,Z3424⟩,⟨(R Z930 u81 81),(R u37 Z1907 37),(R u114 Z2790 114),Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4058,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1166 85),Z2145,(R u121 (R u114 Z2974 114) 121)⟩,⟨Z406,Z1393,Z2358,Z3258⟩,⟨Z570,(R u96 (R u79 Z1587 79) 96),(R u114 Z2583 114),Z3493⟩,⟨Z979,(R u101 Z1941 101),Z2823,Z3757⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4121,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1206 u32 32),Z2201,(R u121 Z3041 121)⟩,⟨Z469,(R u96 (R u92 Z1439 92) 96),Z2382,Z3302⟩,⟨(R u78 Z702 78),Z1712,(R (R Z2618 u59 59) u179 179),Z3546⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1988 101),(R Z2854 u117 117),Z3854⟩⟩,⟨⟨⟨Z179,Z4152,Z179,Z179⟩,(R u57 Z1239 57),Z2262,(R Z3155 u117 117)⟩,⟨(R u78 Z502 78),Z1496,(R u79 Z2415 79),Z3323⟩,⟨Z795,Z1808,Z2665,Z3637⟩,⟨Z1076,(R Z2033 u36 36),Z2891,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4039,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1130 21),(R u121 Z2096 121),(R u121 Z2934 121)⟩,⟨(R u79 Z344 79),(R u92 Z1325 92),Z2325,Z3226⟩,⟨Z547,Z1553,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3445⟩,⟨Z944,(R u37 Z1912 37),Z2794,Z3703⟩⟩,⟨⟨⟨Z87,(R (R Z4103 u36 36) u100 100),Z87,Z87⟩,(R u85 Z1170 85),Z2166,(R u121 Z2979 121)⟩,⟨(R u1 Z420 1),(R u96 (R u92 Z1426 92) 96),(R u78 Z2365 78),Z3262⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1592,(R u114 Z2590 114),Z3500⟩,⟨(R Z983 u81 81),(R u37 Z1960 37),(R Z2830 u53 53),Z3773⟩⟩,⟨⟨⟨Z139,Z4126,Z139,Z139⟩,(R u96 Z1217 96),Z2217,(R u57 Z3106 57)⟩,⟨Z479,(R u21 Z1449 21),Z2388,(R u96 Z3306 96)⟩,⟨(R (R u78 Z719 78) u80 80),Z1756,Z2636,Z3602⟩,⟨(R u92 Z1023 92),(R u101 Z1998 101),Z2859,Z3901⟩⟩,⟨⟨⟨Z247,Z4166,Z247,Z247⟩,(R u57 Z1251 57),(R Z2273 u100 100),Z3178⟩,⟨Z512,(R (R Z1521 u14 14) u32 32),Z2420,Z3351⟩,⟨Z883,(R (R Z1813 u97 97) u100 100),Z2678,Z3644⟩,⟨(R u21 Z1081 21),Z2051,Z2907,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4046,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1141 21),(R Z2112 u97 97),(R u121 Z2938 121)⟩,⟨(R Z376 u136 136),Z1355,Z2335,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z555 79),(R (R Z1576 u15 15) u32 32),(R Z2484 u80 80),Z3469⟩,⟨Z954,(R u101 Z1933 101),(R u114 Z2798 114),Z3745⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4110 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1188,Z2170,(R u121 Z3026 121)⟩,⟨(R u65 Z440 65),(R u92 Z1430 92),Z2369,Z3293⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u79 Z1598 79),Z2594,Z3506⟩,⟨Z990,(R u37 Z1971 37),Z2839,Z3814⟩⟩,⟨⟨⟨Z149,Z4132,Z149,Z149⟩,Z1221,Z2221,(R u57 Z3118 57)⟩,⟨(R u78 Z486 78),(R u21 Z1462 21),(R Z2404 u15 15),(R u96 Z3310 96)⟩,⟨(R u79 Z761 79),Z1765,Z2643,Z3609⟩,⟨(R u21 Z1044 21),Z2011,Z2875,Z3908⟩⟩,⟨⟨(R u78 Z288 78),(R u121 Z1277 121),(R u37 Z2281 37),(R (R Z3183 u58 58) u190 190)⟩,⟨Z521,(R u96 (R u78 Z1529 78) 96),(R u79 Z2426 79),Z3375⟩,⟨(R (R Z908 u17 17) u50 50),(R u37 Z1879 37),(R u114 Z2686 114),Z3651⟩,⟨(R u21 Z1085 21),(R Z2058 u100 100),Z2911,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4025,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1108 85),(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨(R (R Z326 u5 5) u15 15),Z1294,(R u101 Z2304 101),Z3206⟩,⟨(R Z534 u15 15),(R u96 Z1539 96),Z2437,Z3412⟩,⟨(R u114 Z927 114),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2769,Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4054,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1156 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨(R Z403 u80 80),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2351 u14 14),Z3246⟩,⟨Z565,(R u96 Z1583 96),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3488⟩,⟨Z969,(R u101 Z1938 101),Z2813,Z3754⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4115,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1201,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3038 121)⟩,⟨Z459,(R u92 Z1435 92),(R u78 Z2374 78),(R u96 Z3299 96)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u96 (R u92 Z1645 92) 96),Z2613,Z3524⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1985 101),Z2850,Z3823⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4140,(R Z165 u36 36),(R Z165 u36 36)⟩,Z1227,Z2255,(R u121 Z3143 121)⟩,⟨(R u78 Z496 78),(R u85 Z1484 85),(R u79 Z2412 79),Z3320⟩,⟨(R (R u79 Z774 79) u80 80),(R (R Z1786 u33 33) u36 36),Z2652,Z3632⟩,⟨(R u85 Z1062 85),Z2026,(R (R Z2884 u64 64) u184 184),Z3923⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4033,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1112 85),(R u57 Z2080 57),(R u121 Z2931 121)⟩,⟨(R u79 Z334 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2316 101),Z3210⟩,⟨(R u79 Z543 79),(R u78 Z1543 78),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3425⟩,⟨Z936,(R u37 Z1908 37),(R u114 Z2791 114),Z3696⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4061,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1167 85),Z2154,(R u121 Z2975 121)⟩,⟨(R u1 Z408 1),(R u96 (R u92 Z1421 92) 96),(R u78 Z2359 78),Z3259⟩,⟨Z576,(R u96 Z1588 96),(R u114 Z2586 114),Z3495⟩,⟨Z980,Z1957,Z2824,Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4122,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1213 96),Z2205,Z3052⟩,⟨Z473,(R u92 Z1440 92),Z2383,(R u96 Z3303 96)⟩,⟨(R u78 Z705 78),Z1730,(R (R Z2619 u59 59) u179 179),Z3547⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1995 101),(R Z2855 u117 117),Z3866⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4153,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u57 Z1242 57),Z2268,Z3158⟩,⟨(R u78 Z503 78),Z1500,Z2416,Z3325⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z1809,(R u114 Z2674 114),Z3639⟩,⟨(R u21 Z1077 21),Z2045,Z2892,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4040,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1131 21),(R u121 Z2100 121),(R u121 Z2935 121)⟩,⟨(R u79 Z346 79),Z1339,Z2329,Z3227⟩,⟨(R u79 Z550 79),Z1566,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3446⟩,⟨Z945,(R u37 Z1913 37),Z2795,Z3704⟩⟩,⟨⟨⟨Z88,(R (R Z4104 u36 36) u100 100),Z88,Z88⟩,(R u85 Z1171 85),Z2167,(R u121 (R u114 Z2980 114) 121)⟩,⟨(R u1 Z421 1),(R u96 (R u92 Z1427 92) 96),Z2366,Z3263⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u79 Z1595 79),(R u114 Z2591 114),Z3501⟩,⟨(R Z985 u81 81),(R u37 Z1961 37),(R Z2832 u53 53),Z3774⟩⟩,⟨⟨⟨Z141,Z4129,Z141,Z141⟩,Z1218,Z2218,(R u57 Z3111 57)⟩,⟨(R Z480 u14 14),(R u21 Z1452 21),Z2390,Z3307⟩,⟨(R (R u78 Z720 78) u80 80),(R u114 Z1757 114),Z2639,Z3604⟩,⟨(R u92 Z1026 92),(R u101 Z1999 101),Z2862,Z3902⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4167,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u121 Z1268 121),(R Z2274 u100 100),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z515,(R (R Z1524 u14 14) u32 32),(R u79 Z2421 79),Z3352⟩,⟨Z894,(R (R Z1814 u97 97) u100 100),Z2680,Z3645⟩,⟨(R u21 Z1082 21),Z2052,Z2908,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4047,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1142 21),Z2117,(R u121 Z2939 121)⟩,⟨(R Z377 u136 136),Z1358,Z2340,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z556 79),(R (R Z1577 u15 15) u32 32),(R Z2485 u80 80),Z3471⟩,⟨Z956,(R u101 Z1934 101),(R Z2803 u117 117),Z3746⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4111 u36 36) u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1189,Z2181,(R u121 Z3027 121)⟩,⟨(R u65 Z443 65),(R u96 (R u92 Z1431 92) 96),(R u78 Z2370 78),(R u96 Z3294 96)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u79 Z1599 79),Z2600,Z3517⟩,⟨Z992,(R u37 Z1972 37),Z2840,Z3816⟩⟩,⟨⟨⟨Z155,Z4134,Z155,Z155⟩,(R u96 Z1222 96),Z2222,(R Z3129 u53 53)⟩,⟨Z489,(R Z1470 u157 157),(R Z2406 u15 15),Z3311⟩,⟨(R u79 Z765 79),Z1782,Z2644,Z3610⟩,⟨(R u21 Z1046 21),Z2019,(R (R Z2880 u64 64) u184 184),Z3911⟩⟩,⟨⟨(R u78 Z290 78),(R u121 Z1280 121),(R u37 Z2284 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z522,(R u96 Z1530 96),(R u79 Z2427 79),Z3382⟩,⟨(R u114 Z922 114),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2698 u100 100),Z3661⟩,⟨(R u85 Z1103 85),(R Z2060 u100 100),(R u57 Z2923 57),Z4018⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
