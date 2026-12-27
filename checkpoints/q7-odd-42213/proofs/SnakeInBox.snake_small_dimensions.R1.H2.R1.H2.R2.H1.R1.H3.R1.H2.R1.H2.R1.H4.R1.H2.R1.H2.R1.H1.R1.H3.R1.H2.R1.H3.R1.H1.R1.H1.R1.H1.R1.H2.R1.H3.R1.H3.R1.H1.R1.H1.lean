import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s1562894 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10939924496) (lf 57349) (lf 57349)) (lf 123705863954585) (lf 118210990497927) (lf 68726792233005)) (node (node (lf 110511187370117) (lf 13422362659) (lf 110511187370117) (lf 110511187370117)) (lf 385069) (lf 16040845519) (lf 2056315)) (node (node (lf 46732801122309) (lf 15772319828) (lf 46732801122309) (lf 46732801122309)) (lf 1466419) (lf 12618104422856248672278) (lf 3244301)) (node (lf 119309428072601) (lf 139100906021045) (lf 52232909938719) (lf 3375433))) (node (node (node (lf 2483101701) (lf 92369177608216) (lf 2483101701) (lf 2483101701)) (lf 55528357437477) (lf 12101532526851584983048) (lf 9298226494919463764140)) (node (node (lf 9961593105863934074886) (lf 98967321215016) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4094042157) (lf 132505178579145) (lf 139105067180253)) (node (node (lf 99516339626117) (lf 16107995236) (lf 99516339626117) (lf 99516339626117)) (lf 101716973740197) (lf 15101272279) (lf 3490077)) (node (lf 981886983952629915) (lf 4228243487) (lf 8265145767599913156766) (lf 3375445))) (node (node (node (lf 2617434119) (lf 92369446043676) (lf 2617434119) (lf 2617434119)) (lf 6641602578041397330052) (lf 745549) (lf 141303419347153)) (node (node (lf 7674566190327676371080) (lf 123157382692916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8707709976289488437388) (lf 5704933395) (lf 140754267521214)) (node (lf 2080563207) (lf 1396180759831953430) (lf 16846135515) (lf 3522857)) (node (lf 6936696433977169445004) (lf 1859779) (lf 59930430971941) (lf 3408225))) (node (node (node (lf 40133852209159) (lf 10603749406) (lf 40133852209159) (lf 40133852209159)) (lf 57727112241161) (lf 14832771277) (lf 679987)) (node (node (lf 7748434236364146507923) (lf 1966147) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450033) (lf 121510599237843) (lf 3195139)) (node (lf 1253401) (lf 12550824091) (lf 139103322218653) (lf 3473719)) (node (lf 122606218076311) (lf 125907571875973) (lf 15973761222) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 13087408144) (lf 1204357) (lf 1204357)) (lf 1008894837687255184) (lf 14430036103) (lf 132507057823949)) (node (node (lf 110512261243017) (lf 14362001443) (lf 110512261243017) (lf 110512261243017)) (lf 876603) (lf 53331750412361) (lf 16980599003)) (node (node (lf 86321931657363) (lf 125358687682646) (lf 86321931657363) (lf 86321931657363)) (lf 417811) (lf 122610110881991) (lf 3277077)) (node (lf 7969822190145161576584) (lf 139100905971869) (lf 123710025195679) (lf 3490121))) (node (node (node (lf 78582687194285503361908741) (lf 109961363914776) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528894341157) (lf 119310502125765) (lf 16175194319)) (node (node (lf 113811198828687) (lf 116559507521576) (lf 113811198828687) (lf 113811198828687)) (lf 7315365933) (lf 132505178579089) (lf 1153060609606910140)) (node (node (lf 1237015) (lf 16912449643) (lf 1237015) (lf 1237015)) (lf 103916265447573) (lf 14564368585) (lf 3522847)) (node (lf 1279055281468424212) (lf 175926021685296) (lf 23623114846) (lf 3490133))) (node (node (node (lf 10134560903) (lf 109961632350236) (lf 10134560903) (lf 10134560903)) (lf 3154452519) (lf 1679555) (lf 1085498367919390896)) (node (node (lf 7674638256168252833928) (lf 138550545711156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719375) (lf 14698586323) (lf 2105597)) (node (lf 87421443301523) (lf 12416524441) (lf 14967070875) (lf 3309867)) (node (lf 8117414155484147122316) (lf 55531042054213) (lf 13134550210374361710628) (lf 3539297))) (node (node (node (lf 40133852274697) (lf 117658348077086) (lf 40133852274697) (lf 40133852274697)) (lf 10920940892388331929608) (lf 13758931085) (lf 2056371)) (node (node (lf 46730922074131) (lf 116561655005256) (lf 46730922074131) (lf 46730922074131)) (lf 3288702993) (lf 121510599237829) (lf 3260675)) (node (lf 1261021641035644936) (lf 4094124061) (lf 139103053652125) (lf 3350935)) (node (lf 105014031999119) (lf 125908377182341) (lf 130857051930790) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 123154966773776) (lf 1335431) (lf 1335431)) (lf 417827) (lf 40136939708425) (lf 132507057627309)) (node (node (lf 9887797121271134814221) (lf 15301640227) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1532077) (lf 53331750363153) (lf 16846119099)) (node (node (lf 117108525670547) (lf 138552827412566) (lf 117108525670547) (lf 117108525670547)) (lf 837768498751226002) (lf 999917878962176198) (lf 3473689)) (node (lf 10404369013426366930962) (lf 1135011022429913244) (lf 15101321375) (lf 3244363))) (node (node (node (lf 13221601413) (lf 125354526933016) (lf 13221601413) (lf 13221601413)) (lf 99517413531813) (lf 119311039013061) (lf 1958063)) (node (node (lf 44531361898505) (lf 11275165736) (lf 44531361898505) (lf 44531361898505)) (lf 11879686285) (lf 8855446076609906966728) (lf 17249034479)) (node (lf 17044108140551) (lf 828761849185206420) (lf 15101272217) (lf 3326245)) (node (lf 86322065875085) (lf 1597507) (lf 123710025179345) (lf 3473751))) (node (node (node (lf 13355835527) (lf 125354795368476) (lf 13355835527) (lf 13355835527)) (lf 11745435815) (lf 1925327) (lf 974947)) (node (node (lf 10134659219) (lf 14228676692) (lf 10134659219) (lf 10134659219)) (lf 11879702671) (lf 14698569875) (lf 2105569)) (node (lf 118207768879239) (lf 94905178124558541550665754) (lf 139103322218715) (lf 3375413)) (node (lf 10551960982613777399830) (lf 55531042021381) (lf 129757741859012) (lf 3457381))) (node (node (node (lf 84122371432583) (lf 16107421726) (lf 84122371432583) (lf 84122371432583)) (lf 101716168335497) (lf 6376005711) (lf 137454121795762)) (node (node (lf 29139004497941) (lf 13422649416) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849705) (lf 990910679573217476) (lf 3416479)) (node (lf 101715631349911) (lf 4094074909) (lf 9298167940976811278492) (lf 3506497)) (node (lf 8191210140627843104918) (lf 1630279) (lf 1007723) (lf 3441021)))) (node (node (node (node (lf 873787397950718084) (lf 85772107743256) (lf 873787397950718084) (lf 873787397950718084)) (lf 1466531) (lf 44535120437257) (lf 139104127393965)) (node (node (lf 112710479093893) (lf 1966115) (lf 112710479093893) (lf 112710479093893)) (lf 1532067) (lf 114912858284177) (lf 208915598884924)) (node (node (lf 117108525703317) (lf 16107962464) (lf 117108525703317) (lf 117108525703317)) (lf 1387141674136125460) (lf 999917328870719638) (lf 3277083)) (node (lf 120407194837147) (lf 516155) (lf 14967038159) (lf 3178833))) (node (node (node (lf 7231862348606289805445) (lf 138548666662936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905424130181) (lf 936859236700815496) (lf 132507192107217)) (node (node (lf 114909770817677) (lf 13087703092) (lf 114909770817677) (lf 114909770817677)) (lf 15906218149) (lf 8855446076609772716176) (lf 17248805055)) (node (lf 47830433718279) (lf 1396149972701069334) (lf 6376087579) (lf 3408169)) (node (lf 121506840682637) (lf 811075) (lf 9445746396616225063072) (lf 3293535))) (node (node (node (lf 7305658333200028598407) (lf 10603487262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1384489) (lf 7315529805) (lf 1007699)) (node (node (lf 10403111059) (lf 15033983072) (lf 10403111059) (lf 10403111059)) (lf 16040452263) (lf 186922681647124) (lf 141304224686305)) (node (lf 963857191877664914) (lf 16845873339) (lf 139103053766813) (lf 3506485)) (node (lf 88521357582479) (lf 125907840344261) (lf 16040878279) (lf 3342701))) (node (node (node (lf 110512261111943) (lf 12080021539) (lf 110512261111943) (lf 110512261111943)) (lf 792726454291169416) (lf 16040730831) (lf 2097336)) (node (node (lf 46732801155093) (lf 117661971955796) (lf 46732801155093) (lf 46732801155093)) (lf 132503030833297) (lf 990910679573102740) (lf 3514795)) (node (lf 101715631349909) (lf 8389107741) (lf 53332690034719) (lf 3293509)) (node (lf 88521357631641) (lf 12027664488512300269574) (lf 2056427) (lf 83572547584016))))) (node (node (node (node (node (lf 155655) (lf 92368640737296) (lf 155655) (lf 155655)) (lf 88521223381137) (lf 13490512007) (lf 13429720636300764741676)) (node (node (lf 110512261111941) (lf 13423108168) (lf 110512261111941) (lf 110512261111941)) (lf 483373) (lf 16040714383) (lf 8389615707)) (node (node (lf 83417800140907063963435012) (lf 16107864148) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 434227) (lf 12618104419007622332438) (lf 3326221)) (node (lf 6789122479188201341064) (lf 139100906021021) (lf 52232641437727) (lf 3408201))) (node (node (node (lf 4630585349) (lf 98966247473176) (lf 4630585349) (lf 4630585349)) (lf 29139809902597) (lf 12101532530700077023240) (lf 1974511)) (node (node (lf 87420906365063) (lf 11274838056) (lf 87420906365063) (lf 87420906365063)) (lf 3288702989) (lf 114912724066449) (lf 141304224653533)) (node (node (lf 117108525670533) (lf 138553766936676) (lf 117108525670533) (lf 117108525670533)) (lf 101716973740181) (lf 14564384969) (lf 3522845)) (node (lf 981886983818403986) (lf 12819325087) (lf 1843297) (lf 3391829))) (node (node (node (lf 4764917767) (lf 98966515908636) (lf 4764917767) (lf 4764917767)) (lf 8412490009117514285188) (lf 745551) (lf 141303419347121)) (node (node (lf 7674638247921714299016) (lf 125356405981236) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1433647) (lf 6107619411) (lf 140754267390142)) (node (lf 47830836371463) (lf 101716973658265) (lf 14832853147) (lf 3162411)) (node (lf 8117288054694580748428) (lf 1613893) (lf 59930162274341) (lf 3440993))) (node (node (node (lf 22541666164741) (lf 13087522846) (lf 22541666164741) (lf 22541666164741)) (lf 10920688686960707141640) (lf 15906513101) (lf 13651140118577370775602)) (node (node (lf 1220629) (lf 1966275) (lf 1220629) (lf 1220629)) (lf 3288719401) (lf 121510330785989) (lf 3219847)) (node (lf 13745439023113) (lf 9224227824150620029082) (lf 139103053717709) (lf 3506487)) (node (lf 105014032031887) (lf 125908377247941) (lf 15973761190) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 109960827043856) (lf 1335429) (lf 1335429)) (lf 1335331) (lf 7896134315035445444742) (lf 132507057823917)) (node (node (lf 7379454317793297612932) (lf 14362632278) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 10994736881380318609442) (lf 53331750412305) (lf 16980598971)) (node (node (lf 99516071190675) (lf 14362173526) (lf 99516071190675) (lf 99516071190675)) (lf 12550840499) (lf 122609976631495) (lf 3375385)) (node (lf 7969822190145161560200) (lf 139100905906333) (lf 15101321431) (lf 3539273))) (node (node (node (lf 11074084997) (lf 116558433779736) (lf 11074084997) (lf 11074084997)) (lf 55528894275589) (lf 110514274869385) (lf 16175194287)) (node (node (lf 927837190414786694) (lf 117659019165736) (lf 927837190414786694) (lf 927837190414786694)) (lf 7315234829) (lf 132506252353737) (lf 1153060609606779068)) (node (node (lf 17044108140563) (lf 16913358972) (lf 17044108140563) (lf 17044108140563)) (lf 101716973625493) (lf 119311307448473) (lf 3178789)) (node (lf 1279055281468424204) (lf 21475344444) (lf 193520556818512) (lf 3539285))) (node (node (node (lf 11208302727) (lf 116558702215196) (lf 11208302727) (lf 11208302727)) (lf 2751782919) (lf 1794253) (lf 1153054011731607728)) (node (node (lf 1204243) (lf 13422362691) (lf 1204243) (lf 1204243)) (lf 4228243495) (lf 14295916691) (lf 17249050865)) (node (lf 118207768879251) (lf 101716906541208) (lf 14698569883) (lf 3326251)) (node (lf 8117414157133615890572) (lf 46734143692805) (lf 13134568224772871192612) (lf 3375461))) (node (node (node (lf 40134926016521) (lf 123155906297886) (lf 40134926016521) (lf 40134926016521)) (lf 10920940892388331913224) (lf 15906611405) (lf 1859795)) (node (node (lf 29139004465171) (lf 117661166649416) (lf 29139004465171) (lf 29139004465171)) (lf 3288670225) (lf 121510599237781) (lf 3293443)) (node (lf 153933305790472) (lf 8389107771) (lf 9298167940976811344076) (lf 3375425)) (node (lf 122606218043535) (lf 7822338331541218279556) (lf 57731139051561) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 125353990062096) (lf 1597575) (lf 1597575)) (lf 811043) (lf 57729796874311) (lf 139104127590605)) (node (node (lf 86321394720901) (lf 15302156388) (lf 86321394720901) (lf 86321394720901)) (lf 1925293) (lf 12396576851988690042896) (lf 2072701)) (node (node (lf 117110136283283) (lf 125359358771296) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 999917878962176150) (lf 3490073)) (node (lf 10404369013426501148690) (lf 1135011022429847708) (lf 14967070935) (lf 3260747))) (node (node (node (lf 11074183301) (lf 10201423896) (lf 11074183301) (lf 11074183301)) (lf 125905692598437) (lf 119310502109321) (lf 16040714415)) (node (node (lf 44533509398537) (lf 16107503656) (lf 44533509398537) (lf 44533509398537)) (lf 15906250925) (lf 8265082710607389065360) (lf 17249034463)) (node (lf 2080579607) (lf 846776247694688404) (lf 14564270233) (lf 3211559)) (node (lf 103914386186381) (lf 565315) (lf 9445746397716005191840) (lf 3490135))) (node (node (node (lf 11208417415) (lf 10469859356) (lf 11208417415) (lf 11208417415)) (lf 11342766215) (lf 1053962173398220994) (lf 974931)) (node (node (lf 10403094675) (lf 14362001475) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 8043744303020015894674) (lf 17248952545)) (node (lf 118208171532435) (lf 12819341499) (lf 123709890977949) (lf 3391797)) (node (lf 10551960982613777367054) (lf 97926090784102505085681668) (lf 129757741858980) (lf 3506533))) (node (node (node (lf 110510650499207) (lf 138549069316126) (lf 110510650499207) (lf 110510650499207)) (lf 101716705222821) (lf 6375989319) (lf 974935)) (node (node (lf 46731190542357) (lf 15772221512) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849681) (lf 990910679573217428) (lf 3449251)) (node (lf 101715094462601) (lf 8389107765) (lf 9298167940976408625308) (lf 3522881)) (node (lf 8191210140627843104910) (lf 47834058006599) (lf 1941739) (lf 3506557)))) (node (node (node (node (lf 1089541) (lf 86871619387416) (lf 1089541) (lf 1089541)) (lf 1859747) (lf 57729796874249) (lf 9298240007368016167116)) (node (node (lf 112711552966797) (lf 1966243) (lf 112711552966797) (lf 112711552966797)) (lf 1053944579064430754) (lf 132506252353743) (lf 1711436586065690684)) (node (node (lf 99516071190661) (lf 138553498501216) (lf 99516071190661) (lf 99516071190661)) (lf 1387137825643986964) (lf 119311441764553) (lf 3293467)) (node (lf 120407060603027) (lf 4228341791) (lf 122609976598687) (lf 3211601))) (node (node (node (lf 1105927) (lf 86871887822876) (lf 1105927) (lf 1105927)) (lf 99517413499013) (lf 972888033719779464) (lf 132507192107185)) (node (node (lf 114910844559501) (lf 109963242962996) (lf 114910844559501) (lf 114910844559501)) (lf 12684992653) (lf 1728595) (lf 16846282975)) (node (lf 5838675991) (lf 1396180759832051750) (lf 8255135771) (lf 3424553)) (node (lf 121508719763613) (lf 1614019) (lf 1859683) (lf 3318163))) (node (node (node (lf 1122313) (lf 10940039198) (lf 1122313) (lf 1122313)) (lf 22542605918217) (lf 5436448781) (lf 1007667)) (node (node (lf 12013723795) (lf 15301640259) (lf 12013723795) (lf 12013723795)) (lf 16040583343) (lf 1531270608053633044) (lf 17248952545)) (node (lf 963853893275631750) (lf 12819325107) (lf 139103322218709) (lf 3522869)) (node (lf 105014166282391) (lf 112713432342661) (lf 16040878247) (lf 3285391))) (node (node (node (lf 84122371432581) (lf 12080930868) (lf 84122371432581) (lf 84122371432581)) (lf 828755251310133384) (lf 14966972615) (lf 17181638840)) (node (node (lf 29139004465157) (lf 123159530176596) (lf 29139004465157) (lf 29139004465157)) (lf 132503030800529) (lf 1761367) (lf 3547567)) (node (lf 119307817394325) (lf 68723570810925) (lf 53332690001999) (lf 3211591)) (node (lf 88521357631633) (lf 118211393167559) (lf 1941613) (lf 85771570872336))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 98965710602256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863938193) (lf 14430101703) (lf 13429788191944845393964)) (node (node (lf 92919001391241) (lf 14227767331) (lf 92919001391241) (lf 92919001391241)) (lf 876589) (lf 8781650092566125265038) (lf 8389615675)) (node (node (lf 83418980732527781374738436) (lf 138552693194836) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3557187603) (lf 12618104422856248573974) (lf 3211535)) (node (lf 7969714099905612644488) (lf 103915996946589) (lf 12913148743045081579550) (lf 3424585))) (node (node (node (lf 2483200005) (lf 10201096216) (lf 2483200005) (lf 2483200005)) (lf 55528894308389) (lf 12101532530700077006856) (lf 16175194319)) (node (node (lf 96217938927759) (lf 13087604776) (lf 96217938927759) (lf 96217938927759)) (lf 7315267629) (lf 132506252353741) (lf 139104127525053)) (node (node (lf 117110136348821) (lf 1966187) (lf 117110136348821) (lf 117110136348821)) (lf 103915996995749) (lf 14564384921) (lf 3359007)) (node (lf 981886983952621714) (lf 12819226783) (lf 193520556818512) (lf 3424597))) (node (node (node (lf 4765048839) (lf 10469531676) (lf 4765048839) (lf 4765048839)) (lf 8412526040113556504708) (lf 12175328519692063703106) (lf 1153054011731837136)) (node (node (lf 7674638256168252850316) (lf 12080472116) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288719399) (lf 5839151123) (lf 140753462083774)) (node (lf 5838725143) (lf 12416622761) (lf 14967070931) (lf 3195179)) (node (lf 8117414157133615939732) (lf 46734412161093) (lf 13134568226422340206660) (lf 3490145))) (node (node (node (lf 40133852209157) (lf 109961766567966) (lf 40133852209157) (lf 40133852209157)) (lf 10920940892388331929636) (lf 14832738501) (lf 2056419)) (node (node (lf 15944596496403) (lf 16912449603) (lf 15944596496403) (lf 15944596496403)) (lf 3288719377) (lf 121510330785941) (lf 3227907)) (node (lf 1261021641035644936) (lf 1548349) (lf 121510330736797) (lf 3522871)) (node (lf 122606218076303) (lf 117111747289221) (lf 15168225446) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 116557896908816) (lf 1597573) (lf 1597573)) (lf 303139) (lf 1646665) (lf 139104396091597)) (node (node (lf 1155085) (lf 15033172003) (lf 1155085) (lf 1155085)) (lf 1433773) (lf 53331750395977) (lf 2056411)) (node (node (lf 117108257235091) (lf 15772336214) (lf 117108257235091) (lf 117108257235091)) (lf 12148170899) (lf 118211661586583) (lf 3408153)) (node (lf 1269787) (lf 851282596235411612) (lf 15101321423) (lf 3162443))) (node (node (node (lf 13221568645) (lf 117657945423896) (lf 13221568645) (lf 13221568645)) (lf 88253503491431971867082756) (lf 119311039013063) (lf 132507191861423)) (node (node (lf 927837191354310790) (lf 123156577386536) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879686309) (lf 132505178546321) (lf 1139548160517701820)) (node (node (lf 1677910035) (lf 16913399932) (lf 1677910035) (lf 1677910035)) (lf 846777897163571364) (lf 14564368537) (lf 3227941)) (node (lf 1279055281468375052) (lf 21475344432) (lf 23623114832) (lf 3359063))) (node (node (node (lf 13355786375) (lf 117658213859356) (lf 13355786375) (lf 13355786375)) (lf 10846892702916925472774) (lf 1925325) (lf 1153054011597390000)) (node (node (lf 1543675923) (lf 13423370312) (lf 1543675923) (lf 1543675923)) (lf 11879702695) (lf 14698602707) (lf 17249050849)) (node (lf 87421443301511) (lf 4228341787) (lf 16846119067) (lf 3178801)) (node (lf 1302559) (lf 55530236715013) (lf 13134568226422339960868) (lf 3391845))) (node (node (node (lf 40134926082057) (lf 125354929586206) (lf 40134926082057) (lf 40134926082057)) (lf 101716168335525) (lf 15906480269) (lf 1859763)) (node (node (lf 46732801122323) (lf 123158724870216) (lf 46732801122323) (lf 46732801122323)) (lf 11215841098488869093392) (lf 119311307415701) (lf 3326211)) (node (lf 153933305774088) (lf 68723570860085) (lf 8265136760400524181660) (lf 3408193)) (node (lf 7010483411371519295630) (lf 8412634141899923931268) (lf 893035) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 16107307024) (lf 1335443) (lf 1335443)) (lf 1351843) (lf 44535120453641) (lf 139104127590573)) (node (node (lf 95118293082253) (lf 1925155) (lf 95118293082253) (lf 95118293082253)) (lf 1532079) (lf 12396644407632502292496) (lf 208915598884972)) (node (node (lf 86321931657349) (lf 15033262176) (lf 86321931657349) (lf 86321931657349)) (lf 11363464594523139899412) (lf 972895731106496662) (lf 3522841)) (node (lf 87421711769747) (lf 1135011022027194524) (lf 122610245099679) (lf 3293515))) (node (node (node (lf 13221666949) (lf 15771828248) (lf 13221666949) (lf 13221666949)) (lf 99517145063557) (lf 119311039013001) (lf 16040714415)) (node (node (lf 114908697059469) (lf 138549740404776) (lf 114908697059469) (lf 114908697059469)) (lf 12684992677) (lf 8855446076609906966672) (lf 17248936159)) (node (lf 47830836387863) (lf 846777897163456660) (lf 8265118743802991411352) (lf 3227943)) (node (lf 121506572230797) (lf 581699) (lf 9445746397716005126304) (lf 3539287))) (node (node (node (lf 13355901063) (lf 16107405340) (lf 13355901063) (lf 13355901063)) (lf 11745419399) (lf 1679437) (lf 974899)) (node (node (lf 12013707411) (lf 14362894422) (lf 12013707411) (lf 12013707411)) (lf 12819226791) (lf 1744981) (lf 17249050865)) (node (lf 118208171532423) (lf 12685107379) (lf 139103053766869) (lf 3424565)) (node (lf 105014166282395) (lf 97926681079912863791333380) (lf 125909249589412) (lf 3539301))) (node (node (node (lf 92919001325703) (lf 11274616867) (lf 92919001325703) (lf 92919001325703)) (lf 101716168319113) (lf 14027448519) (lf 17248755897)) (node (node (lf 29138736029701) (lf 16107765832) (lf 29138736029701) (lf 29138736029701)) (lf 97318390276241) (lf 972894631594852500) (lf 3457285)) (node (lf 119307280507017) (lf 4094009373) (lf 1826911) (lf 3547567)) (node (lf 8191210140627843072142) (lf 47833655336967) (lf 1958123) (lf 3539325)))) (node (node (node (node (lf 872488965) (lf 10200834072) (lf 872488965) (lf 872488965)) (lf 1351717) (lf 12101532530700077023300) (lf 8855504637150434525356)) (node (node (lf 918828892453707908) (lf 16912449571) (lf 918828892453707908) (lf 918828892453707908)) (lf 1417261) (lf 123709085573265) (lf 208915598770236)) (node (node (lf 117108257235077) (lf 15301697636) (lf 117108257235077) (lf 117108257235077)) (lf 11363464594523139899412) (lf 14564384981) (lf 3391773)) (node (lf 120407194820755) (lf 516143) (lf 14967038111) (lf 3244369))) (node (node (node (lf 2617319431) (lf 10469269532) (lf 2617319431) (lf 2617319431)) (lf 125906229502117) (lf 972891882211819656) (lf 141303419363537)) (node (node (lf 114910844690577) (lf 116560312827956) (lf 114910844690577) (lf 114910844690577)) (lf 15906349229) (lf 5839167571) (lf 16846282943)) (node (lf 2080563219) (lf 1396180759832051734) (lf 14967087323) (lf 3457321)) (node (lf 103914386137229) (lf 1630403) (lf 1876195) (lf 3342687))) (node (node (node (lf 13745036271623) (lf 92369580261406) (lf 13745036271623) (lf 13745036271623)) (lf 26940786663433) (lf 7315496973) (lf 811091)) (node (node (lf 12013756563) (lf 15302418532) (lf 12013756563) (lf 12013756563)) (lf 16040452239) (lf 1531270608053633044) (lf 3162371)) (node (lf 963857191877664902) (lf 12819325083) (lf 139103322218701) (lf 3359031)) (node (lf 122608365609119) (lf 125908377215173) (lf 15235342503) (lf 3482023))) (node (node (node (lf 110510650499205) (lf 1335363) (lf 110510650499205) (lf 110510650499205)) (lf 828759099802173576) (lf 16040714439) (lf 1769656)) (node (node (lf 46731190509573) (lf 125358553464916) (lf 46731190509573) (lf 46731190509573)) (lf 1080961229026328744) (lf 12618104422856248672326) (lf 3383707)) (node (lf 101715094446217) (lf 68723570810909) (lf 53332690001951) (lf 3293511)) (node (lf 123705863954589) (lf 13893181639) (lf 68726792429645) (lf 86871082516496))))) (node (node (node (node (node (lf 1106053) (lf 9664225296) (lf 1106053) (lf 1106053)) (lf 1008894837821472912) (lf 13893165191) (lf 139104396091621)) (node (node (lf 110511187435657) (lf 14228414548) (lf 110511187435657) (lf 110511187435657)) (lf 483375) (lf 1712209) (lf 2072827)) (node (node (lf 83418980840616371454885892) (lf 123159664394326) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 483379) (lf 103367511432038389123694614) (lf 3178773)) (node (lf 7969822190145161576596) (lf 139100905971885) (lf 15101321435) (lf 3457353))) (node (node (node (lf 4630683653) (lf 13087473688) (lf 4630683653) (lf 4630683653)) (lf 55528088969221) (lf 114912455614661) (lf 16175194287)) (node (node (lf 113810124972175) (lf 109962437656616) (lf 113810124972175) (lf 113810124972175)) (lf 7315234853) (lf 123709085556881) (lf 1153060609606910172)) (node (node (lf 117110136283269) (lf 1966315) (lf 117110136283269) (lf 117110136283269)) (lf 103916265447589) (lf 15101272277) (lf 3490079)) (node (lf 1286173) (lf 105015844126878) (lf 193520556818512) (lf 3473749))) (node (node (node (lf 9597689991) (lf 13087506460) (lf 9597689991) (lf 9597689991)) (lf 1368103) (lf 1695949) (lf 1153054011731837104)) (node (node (lf 7674638256168252850312) (lf 16107601972) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228259887) (lf 14430150867) (lf 137454927200446)) (node (lf 5838659591) (lf 12416622745) (lf 16846151899) (lf 3244331)) (node (lf 8117414157133615939724) (lf 55530505183301) (lf 13134568226422340206628) (lf 3514795))) (node (node (node (lf 22541666230281) (lf 116558836432926) (lf 22541666230281) (lf 22541666230281)) (lf 10920940888539839889416) (lf 15906480325) (lf 2056403)) (node (node (lf 29138736029715) (lf 16913031292) (lf 29138736029715) (lf 29138736029715)) (lf 3288703017) (lf 117112149942421) (lf 3252619)) (node (lf 153933305790484) (lf 4094124085) (lf 139103053717661) (lf 3522875)) (node (lf 122608365592731) (lf 125907840311429) (lf 15973531814) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 117657408552976) (lf 1204359) (lf 1204359)) (lf 319523) (lf 57729259987013) (lf 139104396091565)) (node (node (lf 9887797121270329483268) (lf 15033720928) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1417379) (lf 53331750395921) (lf 2056379)) (node (node (lf 99516339626131) (lf 16107880534) (lf 99516339626131) (lf 99516339626131)) (lf 12550824083) (lf 122609976533143) (lf 3424537)) (node (lf 10404368998033204142098) (lf 1135011022429913260) (lf 123710025097375) (lf 3195211))) (node (node (node (lf 11074117765) (lf 123155503644696) (lf 11074117765) (lf 11074117765)) (lf 88255274378863047984037892) (lf 119310502125705) (lf 1958095)) (node (node (lf 1187857) (lf 125355600674856) (lf 1187857) (lf 1187857)) (lf 12685025453) (lf 132506252353681) (lf 1153060608667254972)) (node (lf 47830433718291) (lf 846777897163571348) (lf 15101272265) (lf 3309861)) (node (lf 121506840682651) (lf 21475328048) (lf 123710025212121) (lf 3408215))) (node (node (node (lf 11208351879) (lf 123155772080156) (lf 11208351879) (lf 11208351879)) (lf 96218610196615) (lf 1794255) (lf 1007735)) (node (node (lf 1812127763) (lf 14227767363) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 14430134419) (lf 2105585)) (node (lf 118208171548823) (lf 8254873627) (lf 9224371956933029675162) (lf 3211569)) (node (lf 52231030431771) (lf 55531042086981) (lf 130307497435301) (lf 3424613))) (node (node (node (lf 79791760605864921497911300) (lf 10604077086) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 101716705222823) (lf 5436465223) (lf 1728691)) (node (node (lf 15944596496389) (lf 125357748158536) (lf 15944596496389) (lf 15944596496389)) (lf 97318524493969) (lf 121510330671253) (lf 3350935)) (node (lf 101715094462613) (lf 4094074925) (lf 9298167940976811344028) (lf 3440961)) (node (lf 8191075032088930599054) (lf 8412670172895966150788) (lf 876643) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 138548129792016) (lf 1597587) (lf 1597587)) (lf 1368227) (lf 57729259986953) (lf 130307497500845)) (node (node (lf 112710479126669) (lf 1925283) (lf 112710479126669) (lf 112710479126669)) (lf 1925295) (lf 132505178595529) (lf 1711436586065690684)) (node (node (lf 99516339658901) (lf 15772418144) (lf 99516339658901) (lf 99516339658901)) (lf 1387141674136125476) (lf 999917878962077846) (lf 3244315)) (node (lf 102815008792731) (lf 1564735) (lf 14967070879) (lf 3342667))) (node (node (node (lf 13221798021) (lf 16107372568) (lf 13221798021) (lf 13221798021)) (lf 125906229469349) (lf 972891882211819716) (lf 141303419363565)) (node (node (lf 114908697043081) (lf 12080144436) (lf 114908697043081) (lf 114908697043081)) (lf 11611185293) (lf 8855446076609906933904) (lf 17248936127)) (node (lf 1677910023) (lf 4228177943) (lf 1794139) (lf 3309863)) (node (lf 121508719730843) (lf 680003) (lf 9445746397715736690848) (lf 3211615))) (node (node (node (lf 13356032135) (lf 138548935098396) (lf 13356032135) (lf 13356032135)) (lf 783718705347707014) (lf 5436448837) (lf 1007715)) (node (node (lf 14161191059) (lf 15033172035) (lf 14161191059) (lf 14161191059)) (lf 11745419407) (lf 186922681647172) (lf 17249050849)) (node (lf 711652314142883974) (lf 12685107355) (lf 121510733455517) (lf 3473717)) (node (lf 122606352326811) (lf 117111747322053) (lf 129757741613220) (lf 3244397))) (node (node (node (lf 110511187370119) (lf 11275624488) (lf 110511187370119) (lf 110511187370119)) (lf 6789194545579406164104) (lf 14966989007) (lf 2097368)) (node (node (lf 46730922074117) (lf 138551887888456) (lf 46730922074117) (lf 46730922074117)) (lf 132503030833321) (lf 990909030104334484) (lf 3482023)) (node (lf 119309428007063) (lf 8389107757) (lf 53332690034775) (lf 3178821)) (node (lf 8191210140077751713934) (lf 12027628456416746422278) (lf 1925347) (lf 3383707)))) (node (node (node (node (lf 1409359877) (lf 10939990040) (lf 1409359877) (lf 1409359877)) (lf 29140078370853) (lf 12101424440460528091144) (lf 9298240007368015970476)) (node (node (lf 1171471) (lf 16912769148) (lf 1171471) (lf 1171471)) (lf 3288703013) (lf 132505178595473) (lf 141304224768221)) (node (node (lf 117110136316053) (lf 15772450916) (lf 117110136316053) (lf 117110136316053)) (lf 103916265447603) (lf 119311441764505) (lf 3440925)) (node (lf 981871590655615122) (lf 516127) (lf 14966972575) (lf 3342673))) (node (node (node (lf 4764803079) (lf 10940022812) (lf 4764803079) (lf 4764803079)) (lf 125906229436549) (lf 972891882211803272) (lf 141303419363505)) (node (node (lf 6493974569610265067656) (lf 117659824472116) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906218125) (lf 6107603027) (lf 140754267521246)) (node (lf 5838659603) (lf 1396180759026647062) (lf 14832853203) (lf 3506473)) (node (lf 121508719730829) (lf 1728707) (lf 1876069) (lf 3375457))) (node (node (node (lf 22541666164743) (lf 98966650126366) (lf 22541666164743) (lf 22541666164743)) (lf 57727649128487) (lf 14027432133) (lf 811059)) (node (node (lf 14161240211) (lf 1925187) (lf 14161240211) (lf 14161240211)) (lf 8781505959783715618958) (lf 186922681532436) (lf 3187075)) (node (lf 963857191810515078) (lf 16845889723) (lf 123709890863261) (lf 3408183)) (node (lf 105014032031895) (lf 117111478853765) (lf 16040648871) (lf 3359091))) (node (node (node (lf 92919001325701) (lf 1597603) (lf 92919001325701) (lf 92919001325701)) (lf 828759099802157192) (lf 13893165199) (lf 17181638840)) (node (node (lf 46732801187861) (lf 14227955796) (lf 46732801187861) (lf 46732801187861)) (lf 1080961229026328720) (lf 12617996332616565440534) (lf 3178761)) (node (lf 119307280490633) (lf 103916399665309) (lf 53332689936415) (lf 3342663)) (node (lf 88521357598865) (lf 14430052551) (lf 68726792429613) (lf 9663963152))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0a497c39f0755 0x24ce38789318fca 0x8d419a49358b52 0x12f428049378242) (w 0xad415b81c09273 0x1a5432c84d69277 0x1dc0408018927b 0x25063f787cc927f)) (q (w 0x13fe282865309fd 0x141638586fd0f5a 0x25162be894382d6 0xc624a3c57d09fd) (w 0x14424a4c30301f2 0x1fdc3d6494b8b32 0x1d723c0c781129b 0x2546385894f8fee))) (q (q (w 0x3e41818167067a 0x25563f787ec92a7 0x18c00249578f82 0xb74055495980be) (w 0x256e09d81668157 0x14044aec94d0e15 0x14024afc06902d6 0x624b0c6550cc2)) (q (w 0x13c427980350222 0x2596181833c92c7 0x1a1c3534967828a 0x25ae25e84d892d3) (w 0x624b6c14f0a25 0x624b7c10b0236 0x140a4b8c149029a 0xf7c27a4973828a)))) (q (q (q (w 0xc624bbc12712eb 0x19841b8897981e2 0x251e09a894692f7 0x19f24bec6c912d1) (w 0x14a445e497f868a 0x14c447649819176 0x14bc41749838a66 0x1c724c2c9831052)) (q (w 0x1fdc3d0471d8fde 0x1f9438f49878f5a 0x1fbc3b649898eaa 0x26363f4878e9317) (w 0x1aaa382c4450e0a 0x1fdc3df498f8d0e 0x264e4c384da9323 0x1f7e37e87df0cc5))) (q (q (w 0x19da4cac3a50535 0x266648d89978d92 0x1d424cdc7e50ea9 0x19742e4499d929e) (w 0x26863f787a2933f 0x26443d649a38f82 0x6b44c4831c934b 0x269e4d284fc863b)) (q (w 0x1f124d4c3ff0bc9 0x26b63b889ab8f8e 0x64a4d7c98b0ea5 0x14521a7c53b069e) (w 0x1f943d2453b87fe 0x6b426e871f1363 0x26ce3f787c08e3f 0x26d61a383491141))))) (q (q (q (q (w 0x145a4dbc6870d51 0x1daa200c59d0802 0x1b344c749b98fee 0x26f64a7876a9377) (w 0x169a4dfc1f903d9 0x8c414d45398a72 0x270e1eb84f89383 0x1aba18ac3030629)) (q (w 0x1be439049c58c0e 0x231c08f89028e43 0x1d243dd8794823f 0x624e3c28b088a) (w 0x1bbc3a549c98226 0xe24355474b8516 0x25b62ce896c9397 0x27362ab856508a5))) (q (q (w 0x273e21d845f0879 0x1aba4e8c7ef0ea5 0x1d624e9c5690c1a 0x275e3d489d58f8e) (w 0x276e26d89d98636 0x1f743d349dd8606 0x172426d89df8fa2 0x278e4d185ac93c3)) (q (w 0x1f1c3d449e589be 0x27a6364867893cf 0x9ea4f5c3450cf1 0x114a4f6c215042e) (w 0x198426d49ef8ab2 0x1d263a4828a93e3 0x114a4f9c5611395 0x153a4fac53d08ca)))) (q (q (q (w 0x620cdc4d10336 0x624fbc1510296 0xeaa42dc85b10c6 0xb543634863937a) (w 0xc644cd87f093f3 0x3c41be86991337 0x258e4e6896293f7 0x27224e6c7e50fe1)) (q (w 0xac19949c9824e 0x158c2308393087e 0x114c00c83d709f2 0x27f633784c90996) (w 0xc344ffc5410ce1 0xf7c1eb801908a6 0x27244fe84f509e6 0xf5c09184f893fb))) (q (q (w 0x132c22980190aca 0x270a500c9630992 0x132422989c38aca 0x10fc23084f89407) (w 0x132c229893f07ae 0x1504363493f8992 0x13cc1eb84530a7a 0x24fe1de893f09ea)) (q (w 0x281608e810d0031 0xc6249fc3bd127e 0x612503c92f135e 0x1b3c4874a09810e) (w 0xf942a085709417 0x283627a84f312c6 0x27d627a89f509e5 0x28343634a05940a)))))) (q (q (q (q (q (w 0x143c0a98019024e 0xce2287c4c7077a 0x283e1cf892f137a 0x28462638a050a25) (w 0x25b4509c6670d8d 0xd1c45e4a158b3a 0x28344fb4a179056 0x20da506c4c702de)) (q (w 0x42400c4a198d9e 0x218c19d4a1b822a 0x262e4c587ec943b 0x4540c54a1f8756) (w 0x1cec3f2876e9443 0x2896233861e9447 0x15c10b83fd127d 0xf742ea493f8bbe))) (q (q (w 0x28a63488670944f 0xf5c21f84a1106d 0x258c0928a029457 0x95c146829513fa) (w 0x9641a549fd868a 0x20841388a2a9407 0x27f2501c5291406 0x27f6294867d042e)) (q (w 0x280e2948a030cf9 0xdf436383971439 0x27d427985551072 0xc044118529106a) (w 0x1b1a50ec4c90ce2 0xf7c1ad84f10a7a 0x287406a80190622 0x132434686710ce6)))) (q (q (q (w 0x20644fe8a0308a6 0xff4294882d1402 0x91c10b83bd07fe 0x20d42ee85df00ae) (w 0x28761cb86c69407 0xc62515ca190ced 0x131c4b14a2d8606 0x15c10b83bd0816)) (q (w 0x28c61bc83ae945f 0x1f0c519c7e50f09 0x28de3258836946b 0x1b1416a825704de) (w 0x1a1c35f4a39842e 0x28e633a8a389477 0x1b923fcc06b0ff1 0x143a38a3d8fc6))) (q (q (w 0x175415c861e947f 0xae413f4a418ba2 0xa6a521c61f0566 0x1e42522c381070e) (w 0x28f62228005147a 0x1d72523c9570d31 0x1efc2d649919322 0x27064e083309493)) (q (w 0x292e37e875d067d 0xfa45204a499492 0x293e1818316949b 0x28e4528ca190cf1) (w 0x1474205847508f6 0x15c1de8a031456 0x1fbc3c14a038bbe 0xc2c14d4a2b8f46))))) (q (q (q (q (w 0x294e30985d29473 0xcea52ac65f0675 0xe2c14d4a578606 0x15a44f74a598706) (w 0x296e11285c893df 0x382376c6ef0dd9 0x190c51246ef861a 0x174c13f85d50566)) (q (w 0x1712321c345046e 0x1e8c3e684d70cba 0x28963c187cd8de2 0x15c52ec21704ad) (w 0x29863e085a894bf 0x1d8c531c7c70f65 0x299e3df85a894cb 0x1eb4534c67309f9))) (q (q (w 0x299e25e8a670dfa 0x19c2535c5d51061 0x3fc26c4a6d8d12 0x114c30c829a94df) (w 0x1abc35586890d16 0x29aa30cc9ef14b2 0x27be26b83c30792 0x16b24d9c9b30ea5)) (q (w 0x17ac2e44a6b92ae 0x1fac34c4a71844a 0x208c37e837314e7 0x95c19d83450eba) (w 0x1424362839705aa 0x12f441686770cf2 0x85c32986590cc2 0x27ba53ac057048e)))) (q (q (q (w 0x1a643f886f30f4a 0x142441486bf0d02 0x10b451b49ef87fe 0xdcc4f78535146f) (w 0xd14136826f1046 0x20ac53a85dd0b46 0x19e433b85df1406 0x28dc20549ef9432)) (q (w 0xb34362847b0a12 0x85c1de825705aa 0x19dc2ef89ef00ae 0x1d8c52b49ef9432) (w 0x19cc27e87b30df2 0x26b41d54a37872e 0xd144114a758b52 0x20b412b84bd146e))) (q (q (w 0x1b04284857505aa 0x1a1c33b86790d7e 0x15c123821707e2 0x28dc4f78838946f) (w 0x177c501882b1432 0x280e4d385a893df 0x14241a28a67117d 0x15d41f886770cf2)) (q (w 0x299e4d185a8946f 0xc6253bc5090ced 0x1d6453cc30306e6 0x3e426c87a90df2) (w 0x16a44d9831894f7 0x29ec33080f906e6 0x29a625e8a689367 0x1efc37e87ad121e))))))) (q (q (q (q (q (q (w 0x95c166864b0b52 0x14d421689b3146e 0xfc42ba86770a12 0x177c02b82170b46) (w 0x1a624d9c4d513de 0x231c1b98a37943e 0x29f64d783aa94f7 0x18442294a7f8632)) (q (w 0xef4325864708ea 0xd141378a7b1503 0xb5433c82570536 0x1a04346868f072e) (w 0x26cc35f86c50bf2 0x26ce2ef8057042e 0x1912523ca470b51 0x16a253dc64b0566))) (q (q (w 0x2a164a38a83934a 0x1afa543ca770d89 0x147433b4a8994ee 0x1d743398a569517) (w 0xdcc1d5876b0dfa 0x2a3e04a80c2951b 0x2a0e2ba8a8309fd 0x16824b3c67312cd)) (q (w 0x1afc338847b0a8a 0xb541d3835f06b6 0x191453d862086bf 0x2a0454688c69523) (w 0xa6c33c834504de 0x95c12385f90d1a 0x240a546c057042e 0x2a4e294842d0c96)))) (q (q (q (w 0x19da54aca810535 0x9bc33c4a979526 0x1afc23d840b152e 0x95c1af83a3151a) (w 0x168c1de839705aa 0xd7e27d8057042e 0x2a36166826f04ad 0x102c33b86791526)) (q (w 0xef41af86c508f6 0x177c27d8057042e 0x2a521afc9b30bba 0x95c346868f04de) (w 0xb5448089030d7e 0x85c5438a8b0a12 0x1a3c14d4a9380ae 0x29ec35f82cd152b))) (q (q (w 0x102c23a847b0c96 0x23e4486890f0a52 0xd7c33c86771526 0x15c10b83bd1366) (w 0x299419f435f8bbe 0x4ec18184ff1367 0x251609a894494cb 0x2a4e40381fb1089)) (q (w 0x1c3254bc2e1075d 0x1f1c3c44a9992aa 0x1c5254ec73f1537 0xf2426b47158df6) (w 0x2a860798842953f 0x137c551c9b10fe1 0x17542fd83c30d2a 0x196426c4aa58ba6))))) (q (q (q (q (w 0x1fc43d48699154f 0x1d543ac86f30df2 0x3e41b989490eab 0x1b9c37280049553) (w 0x1bcc3d284d89557 0x1a6418c87f10cc2 0x14d433b4aad8eaa 0x2ac649a816c955f)) (q (w 0x191c32584630c41 0x2ad6036816c9567 0x192a55bc5eb0841 0x65c0f84ab9890e) (w 0x2af6033816a9577 0x2ada55fc4cd1451 0xf244614ab780da 0x1b44244ac19176))) (q (q (w 0x24c439d4ac39082 0x1bec3a0473b8b5a 0x1d9637d87648e83 0x24c62d68a35083d) (w 0x24dc562c30d0031 0x94414d4ac7865e 0x3e4181831a9593 0x1bee37d875a9597)) (q (w 0x5b23adca3f0515 0x119c1f54a3f81e6 0x190c2e985d5005a 0xa5412b4acd846e) (w 0x2b4651a85ac959f 0xbac248873b04c5 0x98e47a806d102a 0xb34061873b9166)))) (q (q (q (w 0x1b3c14d8ad385ae 0x117c23486710d1e 0x22c267830d089a 0x8dc11e801907d6) (w 0x17442e98037043a 0x15c1238217077a 0x11b42318ad2889b 0x1b3c347861f0536)) (q (w 0x19c42f98247042e 0x6404584cf061a 0xef410e823d047e 0x2b4e3498057042e) (w 0x187a498c4911261 0x119c12b828d0d9e 0x17cc5668ad30baa 0x15c10b83bd089a))) (q (q (w 0x1d5418c444d8d26 0x231a569c65b159b 0x11345548ad58d9e 0xffc26a89ef0bba) (w 0x2aa44f7444d86be 0x2b663a3828a95af 0x17241ce865114a9 0xaa41b5822d0516)) (q (w 0x161434186950d32 0x1b9c39587b70e8e 0x1b8437286df0dc6 0x4cc09680050dba) (w 0x19403680610836 0x1f442d4816d02ce 0x1d7438687c10fe2 0x1bf437886f30dee)))))) (q (q (q (q (q (w 0x1e8c3d287a70912 0xf2426f89e50f42 0x248447089251132 0xffc27d88f5048e) (w 0x17ac49046518d9e 0x1d1e03684210dc7 0x27ba3d2c7910889 0x2b5c226835f0ca2)) (q (w 0xe141bf829a8ca3 0xe161a28ac706ff 0xcd419782351589 0x2b16367892694ab) (w 0xdfc563c6cf10a9 0xd644e04adb958a 0x29524e0c5f90cd2 0xef4128834515b6))) (q (q (w 0x1cea56dc057042e 0x16b424380c30d9e 0x1a643f686f10f82 0x19c4015802f0d02) (w 0x85c10e83250486 0xb5c1468365048e 0x1a62192ca5f059a 0x1e8c3f684d70cb2)) (q (w 0xc7c338473b8de2 0x1b1c284850b0cfa 0x142e03688b2863f 0x1c34094816b11ea) (w 0x1fb433a86f10a26 0x1acc19286990662 0xc7c33386690d02 0xd9452f82d50d9e)))) (q (q (q (w 0x19d419a431f81c6 0x15d4094821d0a26 0x16a40b582670976 0x1f0c388873f09ae) (w 0x1bcc37b86f90f46 0x1e143c387890de2 0xf242f587470f06 0x1b436782471242)) (q (w 0xc7c36788f51166 0x17742ef83f115b6 0x2b5407980e307fe 0xd7c2268ad70ca2) (w 0x3e44f2431f93de 0xc9649188c90792 0x24b2226c6c91245 0x2a22328c6c90d9e))) (q (q (w 0x1bce47b86b38d0e 0x1acc1928ab91259 0xb5412b89eb04de 0x15c10b8679150e) (w 0xcca192c6510de6 0xe244e586f38cd2 0x1d1e0cc854e8def 0xc923c2c68d0b2e)) (q (w 0x174a192c3ff0bbe 0x114c14d87898c2e 0x95c346868f04da 0x2a1c28482d50d7e) (w 0x85c1de86770cf2 0x177c495865100ae 0x1b24495c4050bba 0x1fbc3864a89864a))))) (q (q (q (q (w 0x2b5e0b68ab98ea6 0xc944958a890d65 0x25043c143258bbe 0x2a2607988489257) (w 0x22a39cc9410e71 0xad4197408b8056 0x2b7607c831a95b7 0x1c443c3c7dd0f0d)) (q (w 0x2a8607c8aa095bf 0xeb2570c0dd0621 0x12c40644ae38ede 0x1b4034880295cb) (w 0x24ce49985ac95cf 0x1b9e37386e512b1 0xc924acc6150ba5 0x1c3218fc9ef063e))) (q (q (w 0x1b7400243259342 0x1c2c0b546dd8dbe 0x4ec28187ad0dfa 0x194433c46df8ce6) (w 0x31c256892c95d3 0x205c079885703f6 0xb340b3887311ee 0xe7c036806705ae)) (q (w 0x2ba41a288b504ae 0x1be438587630682 0x140c3d687b30dfa 0x85c1f886730276) (w 0x16c25e8057048e 0x12f44f783f10dbe 0x1d4236fc31f1222 0x1f7439e4ae9929a)))) (q (q (q (w 0x140a575c7110e7b 0x19cc09d895b12ba 0x3e41f88aed897a 0xc7c48886df1192) (w 0x26cc28146df93de 0x19cc09d830315df 0x17b415489c695e3 0xc1c1ce86950d32)) (q (w 0x15dc22b82110cb6 0xcfc1a083b30af6 0x1d8c26b85a90b5a 0x1be43d087bf0fd6) (w 0x140c3d687b30dfa 0xaa625e86730276 0x2a5237cc57d1509 0xfc415447b38bf2))) (q (q (w 0xc940b342a9848e 0x84456e4a8589b2 0xaa45054a95841a 0x27bc18f86df06be) (w 0x1bc42ba8a608553 0x85c1c282568dbf 0x282e09b816a870b 0x1dbc387c7e50e1d)) (q (w 0xeb4530c1670fcb 0x19cc1cf834095bb 0x2bd60798aec95e7 0xaa257bc661067d) (w 0x1a1c3604af98d92 0x95c57ec2d515f7 0x2bfe02b821713d6 0x1b044a4839714f9)))))))) (q (q (q (q (q (q (q (w 0x1864426868706e2 0x2bfc1a588bf04a2 0x85c1de813b121a 0x14d41fe86790bbe) (w 0xc7c1548af90cee 0xc7e4f785a309aa 0xce230cc2171519 0xe5c19cc3410caa)) (q (w 0xc7c1238afb0683 0xaa457c85df0eba 0x19562ba85a8863f 0x1bf42ef87bf1476) (w 0xaa61548af9063e 0x23e418fc5290815 0x177c57e4a8d877a 0x2bf6032816c95f3))) (q (q (w 0x15c10b8af904ad 0x26e64dc87ac95f3 0x102c57fc47b1475 0x28ea580c4fb077a) (w 0x19cc5328b038aea 0xd14580840d1302 0x15c12383f115f2 0x19dc15489ef0bbe)) (q (w 0x14a447c4af98cf2 0x1acc29a4b0187fe 0x2be458085df0b46 0x2a32359c2a90cee) (w 0x15c359851d15fe 0xaa433b8af90bbe 0x131c28946b38d92 0x2be6243843e951b)))) (q (q (q (w 0x27f2532c67314c9 0x177402b83bd07fa 0x2c06294867c93fb 0xc3427b802d0031) (w 0xabc198827f0cde 0x2c164e48a550462 0x19c411a84cb0031 0x2c1451c89c90662)) (q (w 0x113c22883850ae2 0x1474294840b088e 0xd1452a867d1382 0x15c4e485dd04a2) (w 0x1b1a1c2c3bd042e 0x2c161978a398cd2 0x22ca57bcaf70a05 0xe1445a835f0d9e))) (q (q (w 0x21c2583c5a30d66 0x6ec0db86f903e6 0x19d4367890f09e6 0x177c1f886670d8a) (w 0xef4205847b13de 0xfa42ea41bb80ae 0xe4c0dd86c68df3 0x1acc10b89c90bbe)) (q (w 0xb5416b8295051a 0x27f41de840b08f6 0x140a0ddc057052e 0x1eb457b4b098cc2) (w 0x23d257bc6730eba 0x1c2c0b58b0b80da 0x243c09d8af70dfa 0xfc40dd86790d9e))))) (q (q (q (q (w 0x27f458389ef048e 0x258c1c941bb852e 0x6ec202851d098e 0x1acc02b8217077a) (w 0x6ee14b8295051a 0x19c4186850f02ad 0x144c23284530a82 0x131c4fa84f309ea)) (q (w 0x177c2d184050a3a 0x15c4e486b30bba 0xa5c16a83bd042e 0x177c33a86c48a1f) (w 0x15c1de840b08f6 0x27d601b801892c7 0x13e433784cb0666 0x13da586c9c909e6))) (q (q (w 0xcd4337830d13ea 0x27245868963065e 0xb541de821700ae 0x143c0dd829713fa) (w 0xdc50984f493eb 0x31c0dc80c29427 0x13d42e7864904c6 0x284c00c82430996)) (q (w 0x28e4199821d0116 0x27d42b88b0512c6 0x27244f785df048e 0x168c3598385042e) (w 0xb5416b828d160e 0x113c22381bb059a 0x143c205847b08ea 0x15c14b89fd077a)))) (q (q (q (w 0xebc3f2816a8117 0x6ee036816a8373 0x168c1c2808b04ad 0x22e3598057042e) (w 0x240a131c13b15ed 0x24141af83858d9e 0x1acc154808b0a1f 0x1acc154850e8117)) (q (w 0x143e07a816c8553 0x258e11285eb04cd 0x28024e4c1950389 0x85c1de840b0a52) (w 0x196c34c49f580ae 0xeaa500c31913fb 0x1b1c37883970eda 0x27ec18c86810ea6))) (q (q (w 0x1d4a378c0f106e6 0xdcc18c86f10dbe 0x147451746df81e2 0x1bc656289f507fe) (w 0x1d7452b8673121d 0xdcc1d5876b0dfa 0x98c202890e8ea7 0xfc434c87eb0dfa)) (q (w 0x1d4c1cb86c70d02 0x27bc2ef82470d9e 0x1bc423d840506e6 0x1bf453942638552) (w 0x98c56346f195ee 0x27bc18185df0dbe 0x1c4c4ea831884c7 0x98c32846df82ce)))))) (q (q (q (q (q (w 0x13fc4d285aa84c7 0x2194036885c8dfb 0x1fae1d186c68ebb 0x98e045826315a9) (w 0x215c0348a8f102d 0x1d44138897b02d6 0x1fdc14d82570e16 0x1b1457b868f05aa)) (q (w 0x186409d8af10d7e 0x23dc4888217048e 0x98c1af86791192 0x11d423f840507fa) (w 0x15c1f8845108f6 0x22c35989ef0bbe 0x19dc545831e8117 0x22c131831f877a))) (q (q (w 0x2802045c0570552 0x16b2131c7f30eb2 0x2bfc46442a9935a 0x149429983470816) (w 0xef432886770cf2 0xd7e04585df00ae 0x1732359c5250cf9 0x3024eac7c70fa6)) (q (w 0x14b433e49ef80f6 0x2806299867c93eb 0x22c509c525132d 0x29ce36a864a945f) (w 0x11ec547c6c91475 0x15c1de8a2f0816 0x6640e24a2f8bbe 0x28bc2998996958b)))) (q (q (q (w 0x19cc5774a2f8116 0x12f44f18a6e958f 0x7d40a2887293c7 0xb5425e847b158e) (w 0x2444482840b05ae 0x14cc0c0817704ae 0x19dc1a485250a5a 0x28bc18186510cf2)) (q (w 0xef41f88217048e 0xd7e1af808b00ae 0x28be1be80ff1599 0x291a577c39f14ad) (w 0x29f418b4af786e6 0x2bfe1be8a4694fb 0x27d2583c5330815 0x10145084b0d8692))) (q (q (w 0xd245004a11877a 0x12443e285ac961f 0x1f1c1314b118f8e 0x29bc07f82638f52) (w 0x16a432789a69627 0xfc425e857d15ee 0x269e367890f06be 0x1614222898d0f6d)) (q (w 0x263616b80be8f6f 0xe3a4f7c09313dd 0x85c5674af786ae 0x1fae34787ea959f) (w 0x62a58ac07f0031 0x22629983490112 0x152441d8a1b0389 0x1a3436385970a7a))))) (q (q (q (q (w 0xe3c06384a308a6 0xa5c16682d705aa 0x21c10b828d052a 0x2c660448256962f) (w 0x15c1de82171436 0x2c6610b8b189637 0x2c64071826309b1 0x15c1de83fd162e)) (q (w 0xc4c349808b0bbe 0x6540f7426386be 0x11fc4f7801912e2 0x11fe1de847b08ea) (w 0x12f41af8b1304c5 0x80c589883a84c7 0xd7c045826303fe 0x7fc4384263897a))) (q (q (w 0xdcc25e8b1292e3 0x215423f887093df 0x98c205897113de 0x243c02b83bd042e) (w 0xdcc04586cf134e 0x1dc41d7426386be 0x11fe2d687c50f8e 0xf0c1e485d11241)) (q (w 0x1e8c34e84d70bf6 0x1f043e387ef0fe6 0x23d424885ad0f8a 0xd7c1b985dd102a) (w 0x27be17583ae92e3 0x7e43b880891166 0x1f1442a87c71436 0x27e24f1c5ad13c6)))) (q (q (q (w 0x13f40fc8b1b0aea 0x29bc340864f10aa 0x1fcc3d187ad0d32 0x1efc3e387ef0fee) (w 0x12f41f887c50f82 0x1b1c1cb8a5689fb 0x1fcc34c86810c9e 0x2b1a3d1c3730ec6)) (q (w 0x3b40028303028e 0x1ea426b84d9004e 0x1f8c37287a30f8e 0x15d42bb84450f22) (w 0x123c24584fd0b52 0x2264470881513c6 0x85c123892510e2 0x12f402b83bd07e2))) (q (q (w 0x177c131897106e6 0x1b3c4d3890f097a 0x13ca131c08b06be 0x1b3c438448b8ae2) (w 0x1b964fa890289fb 0x5e60fc81790915 0x7d2245c1290de1 0xe7c3a9417982f2)) (q (w 0x102c22381788de3 0x13f4481893f0916 0x199c340868d0de2 0xa5c16b82d50d8e) (w 0x91c1a4867504ae 0x15c1de83f1042e 0x1a4c04585a30bbe 0xd7c1b982630d9e))))))) (q (q (q (q (q (q (w 0x98c367808b0dca 0x240a0bcc6cf121e 0xd2412b8297127e 0x1ae413186cf042e) (w 0x5e423d840b0a66 0x19f40458057077a 0x5e423d840b0a66 0x5e60458057077a)) (q (w 0xe7c41d80990381 0x6943f7875f0672 0x5c40a589f70fda 0x144c34c84530252) (w 0x1b1c33386810d1a 0xa5c16a838f142a 0xd245678257051a 0x14943498217048e))) (q (q (w 0x2b3451780e30cfa 0xdcc29283130606 0x193c57788708133 0x16a44c88373148e) (w 0x16742ba86cf048e 0x26602b83bd0132 0x28445028a0d0d8d 0xd2412b829705aa)) (q (w 0xef410b89f5098e 0x1a4c2d185df00ae 0x1014045852506be 0x98c04c838484c7) (w 0x22c2ef8179080a 0xd1c33e409986be 0x22c2928ad502f3 0xd1c56a42638132)))) (q (q (q (w 0xb5e04c808b052f 0x2c5204cc09915a9 0xe3e198827f061a 0x22c16b89f50709) (w 0x95c16a8b04870b 0x21c2245c21714aa 0x15f4094818303f2 0x12f43398a690a06)) (q (w 0x1fb43f787af121e 0xac34086cf0d32 0x27d400c84d30ce2 0x290235cc96f0662) (w 0x241f582430d9e 0xe4c51c83310d72 0xa3414a82d504a2 0x113c4fa85dd07e2))) (q (q (w 0x11ec245838506ca 0x14cc2058451088e 0x85c4b7826302f2 0x1a4c16b80990116) (w 0xd7c1de80570bbe 0xad4157838e86bf 0x270436383530536 0x11ec245835f04ae)) (q (w 0x5e4299840b08a2 0x98c16b809912de 0x177c02b83bd042e 0xa441ca40998116) (w 0xd2433c42638722 0x85c1afc25705af 0xe1604c808b00ae 0x19da1c7c52d0ced))))) (q (q (q (q (w 0x2c1c33b43918a4a 0xef454386c508f6 0x2641c282d5072b 0x22e2ef80570116) (w 0xd7a04cc5310ced 0x15c10b839505aa 0x10b4325891886bf 0x11ec33b840b0a5e)) (q (w 0x95c16a8a870d8a 0x15c30c83bd042e 0x2bc425e890284af 0x2464463890f0a4e) (w 0x1ecc33b8a81106e 0x85c12385f90d1a 0x267418c438587e2 0xeb44de8338872b))) (q (q (w 0x177629786768917 0xe1435f847b0816 0x186412b89eb04a2 0x15c1de85df0116) (w 0x241c53288c08d73 0x1afc2ba86b9105e 0x18641f88247070a 0x95c12889eb00ae)) (q (w 0x59a1c2c5df0116 0x3e419c86b992a2 0x21ac46088fb0266 0x1a5a2c5c59d0b16) (w 0x148448c46e59336 0x1a343d986771502 0x91c2c586bf0bf2 0x2a1c1cb8a8b042e)))) (q (q (q (w 0x1bc629086768b17 0x9441c2858b105e 0x15c30c825713d6 0xd7c33c808b0bbe) (w 0x119c2e942578bbe 0x14c40bc435f8baa 0x9a454e8420870b 0x135a2c5c06d0792)) (q (w 0x1d4e1e4869d1546 0xeba3c8c081087d 0x1b3c48c47a394c2 0x95c3f6c6d10f8b) (w 0x14d433e42578116 0x2260fc8088927f 0x25be32584630c8d 0x14d24b8c51d0cf9))) (q (q (w 0x9a24cdc40507fa 0x2a40f949a780da 0x26f636d86788153 0x10924e0c5bd0bc9) (w 0x27343e749e39456 0x1b4033880a8f9f 0x273631188c69017 0x19f24fbc5910d85)) (q (w 0x90c19649f98a5e 0x1082502c2910616 0x277c2e247818f02 0x28362fd86a893bf) (w 0x1a6a3d4c9d50f51 0x13723e7c5cd0f9e 0x14c433d44dd93ae 0x1f463ee87d093ab)))))) (q (q (q (q (q (w 0x19fa508c11d09e5 0x45c19a4a158db6 0x19a450685cc9437 0x173619a832f043a) (w 0x1aa2506c19706c5 0x1342f24a2b8c0e 0x295633286c09473 0xcc2530c66d0659)) (q (w 0x1bb40024a658cda 0x2a1e03584248ddb 0x1b0254ec14510e1 0x1e8426b4acd8c46) (w 0xf2428087ad0fee 0x100c21e47ad897a 0x2b6e56d8330959f 0x1dca577c2eb1029))) (q (q (w 0x29c24247738eea 0x12c02780be960b 0x5740078158960f 0x5764de883682b3) (w 0x13d2589c5bd0bc1 0xacc2e94b15805a 0x1ca63ba8728962f 0x135a50ac5311429)) (q (w 0x18ac3d947a98f52 0x17a258cc6c50d86 0x1b0a2f4c6bf0cca 0x196c340833d072e) (w 0x1fac4ca8b189637 0xe8c36149958c46 0x248a58ec7b30536 0x90a58fc8f70792)))) (q (q (q (w 0x2aa590c02f056e 0x85459040ab8906 0xc4610c83109643 0x134a205c3bd0815) (w 0xeec1f744d3877e 0xfae1dd83ea87df 0x186a1f6c3bb07d9 0x17cc30e461b8be6)) (q (w 0x187e2f9861e8c3b 0x90a310c5f30c41 0x8541204243842a 0x91610a82448483) (w 0x1812570c36115c1 0x17b430146058bda 0x936107824c8c07 0xfe21eac3b307a9))) (q (q (w 0xed41fb43f9876a 0x8b6106822c87ef 0x8ba1e9c3b307a5 0x554200422f841a) (w 0x2c8e291867c8803 0x2a02579c14515e5 0x17cc52142938526 0x281614c8a048be7)) (q (w 0x2c6a2c5c5eb0b15 0x1bac0024a438c9e 0x1b8637080048dd7 0xa2002c6e90009) (w 0x1d0c14540298dea 0xa2e3a2828a8dd3 0x11121a8c76706a1 0x1e3c22246f58f1a))))) (q (q (q (q (w 0x1d163c984448e87 0x11123b3c7950889 0x1f8433144458f2e 0x1c963fb87248cc7) (w 0xa2331c7ef0cc5 0x1f1c38940298fba 0x1c9e3e387268e27 0xd42391c7750e45)) (q (w 0x1f9c37443518eea 0x1bd63f386f48dd3 0xa2a370c7e90dc1 0x1fa43a1428b8fd2) (w 0x1cb63f1872c8e87 0x1239ac7e30e69 0x1f6c3a240058fb6 0x1c6e3dd871a8e8b))) (q (q (w 0x1df23bac7bb0ef1 0x1eec3dc47798f76 0x1bae3dd86ea8efb 0x1cc23b3c7bb0ecd) (w 0x1da438147318ed2 0xefe1df80188e07 0x621ddc3bb0031 0xef400c43b18762)) (q (w 0xf061e08018877b 0x62224c4490031 0x237400c4769914a 0x1e3e46680188f1b) (w 0x623c9c8d10031 0x238c00c479591ce 0x1ee646a80188f2f 0x623ddc8270031)))) (q (q (q (w 0x22e400c47c791b2 0x1f7640480188fb7 0x114a00cc8470031 0x21fc2294017802e) (w 0x3600684528fc3 0x1f82009c01308a5 0x8645704453912e 0xec643e83b08fc3)) (q (w 0x1da21e0c21b0781 0x224c3c6476990ee 0x1e3e441878e8f1b 0x1e523c9c8870f25) (w 0x226c3cb4795913e 0x1ee644587b88f2f 0x1f1a3ddc81f0f75 0x21ec3ed47c7911e))) (q (q (w 0x1f7640087dc8fb7 0x215a00cc83f0031 0x90a3f1c37106e6 0xae1988adb0056) (w 0x1f9e1cf81450679 0x1aaa3f4c7650679 0x1fde30e87ef857a 0x200611b830d0661)) (q (w 0xe9a404c6230c8d 0x1a1c51d86c305b6 0x13141fa8aaa904f 0x210a423c50109fe) (w 0x1a9a421c37306f2 0xe7c43247f78fee 0xc0c1ca896690ff 0xcc1964897873e))))))))) (q (q (q (q (q (q (q (q (w 0x22e6502830b114b 0x233626084bf1479 0x137a468c0f309bd 0x23660b688d5864a) (w 0x2b4421248dd81e6 0xcd410e85c891c7 0x137c26b80e30cba 0xc62473c9a11282)) (q (w 0x27c64e889a113e2 0x1b0a502cad31559 0x22e41974a818d0e 0x4b455548b98616) (w 0x33e067818e955b 0x28320c7c5790b51 0xcdc1344ad18616 0x8341324ad382d6))) (q (q (w 0x54c0704ae1841e 0x43c0ca830d099e 0x1d0438a8ad29637 0x3a409b86ec95a7) (w 0x2c960b6816b01ee 0x2c9e09680e902cd 0x2c94031805f0dd9 0xc2419e4b29964e)) (q (w 0x59a596c12d1657 0xcf2095c0e90256 0x253c26c86610ca6 0x59c386870b1342) (w 0x198419e4b2f8266 0x2cce34586aa9663 0x272384c0050e11 0x1674288409d88d2)))) (q (q (q (w 0x4b40728166966b 0x2b4c3738ad8966f 0xdd41d68399073a 0x1d045708773075e) (w 0xec2373c715166e 0x1aaa569c113024e 0xfec4a54b3988d6 0x2cee09384f287f7)) (q (w 0x109259ec0e50dd5 0xcfa59fc06d0792 0xf440144b418496 0xa6113806301ee) (w 0x2d0e02f813102d5 0x1442556c1371559 0x2d16263851b07fe 0x24a25a3c72903a1))) (q (q (w 0x2d262f685f10d2e 0x13dc234803107d9 0x1a525a5c1250396 0x1a1434c4b4d8be2) (w 0xedc1d984d6969f 0x124c37a879896a3 0x181615286048deb 0x146e263851b0a25)) (q (w 0x2ada3ccc6cb1475 0xce25a9c3b50766 0x99a162c2c7058a 0xb1c19d4b55844e) (w 0x2d362f68b4c96af 0x2d66107820d04cd 0x1f325adc2a10d39 0x2d3a5aec5fd079e))))) (q (q (q (q (w 0x1c240834b4f86d6 0x18c07b816c820f 0x137c1e788cc8e13 0x1b0a5afcb5109b2) (w 0x16744394b618b3a 0x2d96311864a96c7 0x2d9e19986690d55 0xb2616382c903a5)) (q (w 0x41a5b4c3ff0bc1 0xdc1dd40cd819a 0xdac1cd83aa96d7 0x282e02f8a0a96db) (w 0x3400b80130f19 0xa961528b5a96df 0x5ac0b680410199 0x179a066cae104d2))) (q (q (w 0x12241fc4ae18c46 0x2dae10a8b6a96b7 0x124c0748aab0f39 0x2d4402f806716be) (w 0x2d7e1d083ac8f3b 0x2dc62f685ef0b89 0x2dce27a84650ae1 0x26da5bac6291475)) (q (w 0x263a5bbc3870c1e 0x116449e4b798d96 0x4ac51e4b7b88ae 0x28f6384818f1686) (w 0x1d6a5bec4870879 0x2db43848b430256 0xb9c17187730e2a 0x2dec23889c696ff)))) (q (q (q (w 0x16b42d4818f169e 0x2dfc3d587c90fea 0x1d6a5bdc2e705c6 0x4ac1d0875b86ee) (w 0xebc5b687091686 0x1f243b98715075a 0xb9c3a44b7f8b52 0x1b2c5bb4b8185c6)) (q (w 0x3400987b896ef 0x10925c1c90d002e 0x2db251ac5ab146a 0x271c3db8b4f1316) (w 0x16143be8b809317 0xeac0d581cf069a 0x1a743fa87730e46 0x11c422085fd08b6))) (q (q (w 0xe844c541cf86f2 0x1dbc1d783ad06ee 0x116e3db8a3d0e1e 0x1e6c3f88b4f0515) (w 0x19c3ce84931362 0x288c134449380c6 0x3bc0d4477d875a 0x1a0c38d86eb0326)) (q (w 0x2cdc5a786991702 0x1c8c4aa892f1416 0x1f243e087730e2a 0x2d54555471b86f2) (w 0xe64096833715b2 0x1d041d58a0b02d6 0x1a643fa87730e2a 0xe7c3de85848f3b)))))) (q (q (q (q (q (w 0x1db438683ad1652 0x16b4238845b16ba 0x1d0437380cc88b7 0x1f241e683c90e2a) (w 0x33603685ad11c6 0x1616124839d0ef9 0xeaa373c4bf09ad 0x5aa3dbc70f0ede)) (q (w 0x188c4b747bd8e2a 0x3240ec80c28fe3 0x178416c829a83b3 0x183c332868b0bca) (w 0x2dfa497c6af0d56 0x11941f6498b96f6 0x44c51ec4f309ea 0x1b3c5454b298012))) (q (q (w 0x290c2fe8694966f 0x2aac4a789550f4a 0x3a43b5876d0d9e 0x2cbc1d685790afe) (w 0x23c44408b7b1316 0x28ea2bfc1331196 0x5c3c74b558c46 0x23dc36a8b5496bb)) (q (w 0x9643ae887f0afe 0x15fe036805f00c6 0x199434682930bc1 0x265431182f90d7e) (w 0x23cc441880b0d9e 0x2cdc474857f00da 0x2d722bfc06d11de 0x272c2b4800d0026)))) (q (q (q (w 0x166459780f31586 0x1b5447986870b26 0x2cdc474898b11ee 0x220412c875d10fe) (w 0x15d403688cb11e2 0x179a2bfc57f0b3a 0x183c354475d8c4e 0x55a478c29b148a)) (q (w 0x2ca4289851100aa 0x2aaa479c4c70a3a 0x26565a1812b0e12 0x1e1c27a83c30841) (w 0x5ac1de8711024e 0x1444094815507e2 0x131c28e8b290a26 0xddc2ff87ce9587))) (q (q (w 0x78c06247cf8442 0x2ca60098b6a818b 0x1afc5a1c6650bc5 0x17825aac6cf0c46) (w 0x188c04586bf0cca 0x28da5aac6cf16aa 0xb8c2c24a3786f2 0x5ac4a883388b0b)) (q (w 0x23ce56188f292a3 0x1d2422286830f9d 0x3a407b86eb0dda 0x238c46c8489091a) (w 0x5aa3e7c3c90bd6 0x1b9c3b34ac3955a 0x2cfc5c08489091a 0x268439e878704d2))))) (q (q (q (q (w 0xf242f5870d0e22 0xdac342879c96bb 0x1e762f585850f9e 0x1e0c5bfc9a116a1) (w 0x1dfc1fc4b8596a6 0x2d6439c85c8970f 0x9aa39cc20d0426 0x1de41458b810442)) (q (w 0x108424483f90ef6 0x1c4439e8787167e 0x1ce41cc833702d6 0x92c12485eb0792) (w 0x1f3c141879c866f 0x1f3e2f583c90e72 0x2d6631284050bcd 0x219a5c4c13312a1))) (q (q (w 0x2e3659b8b8b8b3a 0x14742794b8f873e 0x4cc5c64b91898e 0x21925c6cb8f12a2) (w 0x29dc5704b8f8b3a 0x15fc5c682470d9e 0x25045b84a7796aa 0x2adc5c08783171b)) (q (w 0x1bac3bf83f90b16 0x282c5938709164a 0x162e1e485eb0e72 0x162c3868b8d16b9) (w 0x162e1e485eb0e72 0xfe43028a25156d 0x17ac1e4877f0fb2 0x24401487108c0b)))) (q (q (q (w 0x18143818b250dda 0x1df409681370f3a 0xa0c144839912a2 0x17ac39c88dd0b16) (w 0x167443740298792 0x2d745618ad88123 0xa0e1e485eb0e72 0x1244244848d0051)) (q (w 0xf245c285eb146a 0x2e22014c575171e 0xa60148289873e 0x162e1d689ad0b51) (w 0x12243e78b250c0a 0x17ac1e48a35091a 0x1c0e2ce88608c0b 0x92c124820f0c09))) (q (q (w 0x2443818935066e 0x5aa048c575171e 0x244302c133126a 0x21b2014c5750052) (w 0x15d4014859d0c0a 0x1b541c489d28053 0x2d540148a768123 0x1b244db40298afe)) (q (w 0x1ce6575816a8aff 0x1b24540479d84d2 0x21be4d585a88fb3 0x1f3a479c16111e5) (w 0x1f645ae892d1416 0x23841cb8399066e 0x31219bc899124a 0xafc47181c1090e))))))) (q (q (q (q (q (q (w 0xe241d286a9163a 0x24b40fd8a810d0e 0x1f3c07188710ca2 0x5ac505816d0266) (w 0x226c493892511c2 0x16141e488dd10aa 0xa0a062caef05c2 0x1f3c5a780010496)) (q (w 0x15fc2fd87cc8507 0xeac1b28283125a 0x1c3438789550ede 0x249447082e7018a) (w 0x2d6a062c5850792 0x2c9459f84210efe 0x1dbc125870f1466 0xcdc06283ad0efa))) (q (q (w 0x16141e4889911c2 0x248444d88f31206 0xa447a8b0b0dc6 0x16743028870818b) (w 0x3140148b0b0aea 0x31624785ac8053 0xa0e10c82150659 0x1cea196c4090a29)) (q (w 0x70219bc8e706ca 0x116a247c3331642 0x26ac19c816b04c2 0x1dbc3b8894f0e1e) (w 0x2dec2bc83ad0ed6 0x4c3cb445b9316 0x155c2bcc927002e 0x49427a8b9107ae)))) (q (q (q (w 0x2154263852312ee 0x1616263852307f6 0x249444c845b1205 0x1944099839f11c2) (w 0x13f436785851242 0x253c19e445b8052 0x196c32785858ed6 0x19441bc8a370756)) (q (w 0x1f3e35a85e68c0b 0x1812471c3ff168a 0xef2302c133073e 0x181422d48e78226) (w 0x131c4bb445b89fa 0x128c1ed843e89fb 0x13f40a9879687b7 0x126400644fd8a36))) (q (q (w 0x144421e89cf099a 0x2c6c3cb807d07fe 0x1b3c4938855102a 0xa429184010b3a) (w 0x18163188a5c8a37 0xe5c36383ff0bca 0xf0c57c48f384b2 0x116a49ac4d70b5a)) (q (w 0xc9426c451b8a36 0x1bd424984bf02da 0x16a42d68471039e 0x3cc17182e70e36) (w 0x268425d84d8839f 0xebc094876d0a26 0x3cc1bc81cf0f46 0x249444c89030ca2))))) (q (q (q (q (w 0x146c367892111c2 0x1b3c2ce840109fa 0x116c0148523081a 0x11c6039843c839f) (w 0x124e2f286050bc1 0x1c3c57144fd8cd6 0x1f603e83da8a37 0xf6e03984ad0879)) (q (w 0x181621e89cf0969 0x1bd621e802d086d 0x1c3c3b788f30759 0xbac335866702d6) (w 0x148c28b81290a22 0x167420083ff00ce 0xa40e7845b0a46 0x100608984f4839f))) (q (q (w 0x116e2d489a309b1 0x15fa38dc8a5065d 0x73c33b48a59672 0xefa014c0290a46) (w 0x1c1405041cf899e 0x1244244848d0a6e 0xfc423d84230b42 0x188c2ba85e703a6)) (q (w 0x92c392878716aa 0x1c2c38882470492 0x4cc1cf816b12a2 0x242c46985a310d2) (w 0xe8c36040a180da 0xbe417987b30536 0x12442f580cc85f3 0x25bc17082f9101e)))) (q (q (q (w 0x188c2cf85971706 0x222c486831316aa 0x1b3c050890b11a6 0x18a454840a18bd6) (w 0x18342b18968819b 0x242405088ea8847 0x286014890f0052 0x1b02382c7230351)) (q (w 0x2d52392c62b074a 0x22244c588f38aea 0x192a486c90b11a6 0xe743ad42f985f2) (w 0x1c245938a0b169e 0x255417083ad075e 0x1f043f887730e2a 0x165c2d48b830f92))) (q (q (w 0x21a45aa85750b3e 0x19dc29488f9121a 0x242c46988890d9e 0x244448780290142) (w 0x1b3c33b475b8052 0x243629486768fe3 0x29ca4c5c53f0ce1 0xbac40784ad0c46)) (q (w 0x15d42c5480f85c2 0x188c57d8a3b072e 0x28401486d5101e 0x286014890f0eb6) (w 0x17122c5c13310d1 0x233a1e3c3c70bfa 0xe7c19e480f96a2 0x119c1f649a38266)))))) (q (q (q (q (q (w 0x1f4c4f384d6935b 0x17f41e7893c93a7 0x74a49ec9551342 0xeba0e9c133073e) (w 0x17ec34e42e985d2 0x28ce2c98510944b 0xce251ac2a70459 0x178a51bc133073e)) (q (w 0x2b0e2f08a7784ae 0x15ba571c5250cf5 0x90a2b7c5730896 0x1b5c33d457387ba) (w 0x27e04f80c695d7 0x19f257cc6070d4d 0x17f434d4b0b8a62 0x28e60258a389637))) (q (q (w 0x26962d489a50a01 0xefa592c07b0315 0x5340c44b2780ee 0x62a0c4c07103fe) (w 0x15ca59cc1870092 0x121c21c457387be 0x1b743bb83d496b7 0x29ae535869c87ab)) (q (w 0x2d76305823d0ba5 0x178a3d4c3c90f51 0x16aa5bdc5e10116 0xe943614b858afa) (w 0x2e3636a86789713 0x19e25c7c5bd0ba5 0x16f42e84b938d9e 0x229a5cbc5fb172b)))) (q (q (q (w 0xf244684b998a46 0x2e762de8b7a9737 0x2e7e29183ff086d 0x24e2546c51d1519) (w 0x25342814ba18aea 0x2e961e484de9747 0x2e9e2bb84c31349 0xddc152c2a5075d)) (q (w 0x12ae25585b69753 0x16de10782110675 0x19c25d5c13b0a05 0x9741d64bad8b7a) (w 0x1d9454d83390842 0x17ac3ea87d30ee6 0x228c5d688db14e2 0xee41d983b50692))) (q (q (w 0x59a12ec8cb073e 0x1b7a54dc7590e26 0x211436fc37101e2 0xc0c41281570332) (w 0x152c2a485130252 0x2184094825c975f 0x2ebc1ff8513029e 0x15242a5854d0a22)) (q (w 0x239212ec3130fc2 0x25241b283730d56 0x3e426d87ab0df6 0x147433a8825119e) (w 0x2ebe1d983b70a4a 0x2ebc28980d904b9 0x150c2a4854b0a9a 0x233c03688dc84bb))))) (q (q (q (q (w 0x144c291851d1196 0xecc0cd80d9108a 0x150c2a4854b0a9a 0x13c401a84f2975f) (w 0xecc03688d89763 0xffc4654bb381e6 0x211459d88cf1766 0x144c28881570332)) (q (w 0xec42a185490a96 0x20941a288a3175e 0x2ebe12e88b7068e 0x4cc0b5832516a1) (w 0x2374422819910c2 0x147446588cf00da 0x20944518baf0a46 0x97445b8347068a))) (q (q (w 0x23540b3425d8766 0x66442280f311ab 0x4a41d9816102ae 0x3641d88bb1119e) (w 0x152c2a185490a26 0x288603f8a20975f 0x209212ec25d0d65 0x238212ec25d175e)) (q (w 0x235c2a48baf96aa 0x1eba12ec25d0a42 0xed41db8bab16fe 0x2ece4698b7f8ce6) (w 0xcd4197830d16d5 0x2440083ec976b 0x21140cc88609003 0x19cc18180f10fce)))) (q (q (q (w 0x1c543b2813b02ce 0xed41db8bab0f6a 0x2ed427b4bb78ce6 0x5ac03688a2976b) (w 0x91c13d4bb9868a 0x2dac1988301158e 0x16c03688a31002 0x1c545dc8ad302d6)) (q (w 0xed41db8bab0f6a 0x13dc09d88cb0ce6 0x233c5db88b715a6 0x150c2a5844b1766) (w 0x14a45d8480191a6 0x2ede06983b09767 0x152c2948bb309e6 0x1ebc4d0880f0a86))) (q (q (w 0xedc1da88011756 0x19da400c8d30ce6 0x1f9c4304bb38a66 0x22dc1c683030332) (w 0x19e41ab8673068e 0x1a9c15e87b50eca 0xe362a685430d56 0x140c0a28b8910c1)) (q (w 0xd5c14d838d1713 0xed435386ab057a 0x15341db88df10fa 0xe3633985430a92) (w 0x19cc1db83b51711 0x2e261c788ce8a9b 0x2eee3d789a116a2 0x28bc467852d1421)))))))) (q (q (q (q (q (q (q (w 0x6640ce88450762 0x2eec281814510c2 0x19e41a388b70606 0x150c2a583b7076a) (w 0x20941c688e50ce6 0x97612e88d31002 0x9741c6c6cf11c1 0x80610085b284bb)) (q (w 0x19cc1db83b51755 0x1b5c29882008b67 0x1b1416e81f48403 0x284608e8bb69003) (w 0x5145dbc57d1349 0x2ef65d588d29777 0x25ca5dfc4af0b69 0x17824b9c3b7076a))) (q (q (w 0x2f0e3178bc187fa 0x2f161a182370669 0x1ed25e3c6230d7d 0x147c4b64b47968e) (w 0x2d1c283451f898e 0xec2283c3b7076a 0xc625a3c017001a 0xae41204bc981fe)) (q (w 0x2f362e784f69797 0xec25e7c3ff0875 0x1ed25e8c0d30246 0x18c457d4bd38fd2) (w 0x6945ebc3a517ab 0x159c355835714b2 0x1a1c36488df10fa 0x22942cf800c97b3)))) (q (q (q (w 0xa4414a8357163a 0x237c43e81a3033e 0x2f645edc6870d92 0x15f42834bd98762) (w 0xecc52d4bdd828a 0x185446d4a5b8772 0xa6c52c8a710afe 0xd240cb854d1146)) (q (w 0x29a433c88610aea 0x1d944a687d10fce 0x1eac3d087a70ce6 0x14cc26b88d31196) (w 0xed418186770a4a 0xecc1db88df10fa 0x153634386c90772 0x22dc1c483470e35))) (q (q (w 0x2c0c501454d8a9a 0x228c05086290ce6 0x8fc11d800d0c3a 0xccc2bf88a5068a) (w 0xed41c4871b0242 0x1a1c36483b711be 0xa6c30788e08477 0x2a041b283a50afe)) (q (w 0x21843818949032e 0x1eac46981330df6 0x3e426b8aed11aa 0x1534412823b116e) (w 0x237c43e83b50d92 0x8ee5ed83b3076e 0x1aaa2a6c60f0afd 0xd94343871b8d92))))) (q (q (q (q (w 0x136c3d586fb1292 0x2bb61d983b701f2 0xec2581c6870e49 0x9745ec88cf0476) (w 0x1a1c1d289f68477 0x118c0064bdf8dae 0x14c410085b90b1e 0x13744a442018dae)) (q (w 0x16e61d983b701f2 0x16e4412820112d1 0x7f42b08389116e 0xd941ab81a50346) (w 0x26ea100c6d711be 0x2f6c10085b98ac2 0x2f64467823b11ae 0x27ca100c3b104ba))) (q (q (w 0x18bc35f423b8dae 0x19e25ecc59f13e7 0x2f864128bdb868e 0x272c2b48bd90019) (w 0x68c33486c911be 0x8043f08361034a 0x1f52100c3b104ba 0x2f6618d83618df6)) (q (w 0x145233fc52d0cfd 0x144a5f1c51308f6 0x14844cd4be58a3a 0x1664289851917ca) (w 0x5c06c80df02c2 0x14945f1499b91be 0x237c00b899b104a 0x15fa4cdc0d901be)))) (q (q (q (w 0x266c5f3c71b08d6 0x28260ff8a089337 0x27ca5f4c347065d 0xed450185750d92) (w 0x6a24f9c673076e 0x3fc4c4c3191312 0x2fa445b830306e2 0x21144678af5104a)) (q (w 0x27cc46b85610ab6 0x34c06e818d076a 0x19cc5ee40dd8e36 0x2f9c06e80168ab7) (w 0x37646f899b11a6 0x2e4238dc6f111a5 0x1a1c06e499b8ac6 0x7fc042818281bb))) (q (q (w 0x137626e831893e7 0x2e241d983b701fe 0xd1c45b83030d92 0xd940ca884513d2) (w 0x1d8c53189729407 0xe2445b83030fce 0x19cc50188610342 0x734381497386ae)) (q (w 0x284c46941a18342 0x1d624b9c0dd12e6 0x4cc4a481d10e4e 0xe2443088b7073e) (w 0x266c46781a1032a 0x14542ba847b002e 0x34c0c688df0a26 0xd5c1b280d901be)))))) (q (q (q (q (q (w 0x6dc57688b68343 0x1c143d543578712 0xd5c42280f311a2 0xecc0d0851d119e) (w 0x21120d0c365031a 0x252445b838915ea 0xed42d987b50df6 0xe5c5ea435786ca)) (q (w 0x22da382c6c90756 0x59c0788705148a 0x237c43e87730e2a 0x2eac3da813b06ca) (w 0x19cc1db83b5108a 0x149c2ad88d68e0b 0x6dc43084f3073e 0xd5c4678705032a))) (q (q (w 0x34c0c681a111a6 0x3744b9882501be 0x2622069c25d0402 0x376181837d01e2) (w 0x2dca0d0c46509e9 0x8062638b910a3a 0x9f20d0c1a109e5 0x2ee403688a3152e)) (q (w 0x13ca1abc16b00b6 0x9842e4470596e6 0x8d411f88a311b6 0xefc1ef8039043a) (w 0x232c294870501be 0xecc43e824706ae 0x1ebc4a087730772 0x4ec38a816b00b6)))) (q (q (q (w 0x1ed439181ab011a 0x19cc1da83b71756 0x22dc569820111a6 0x2114472818d01ba) (w 0xe44fe8ac68073 0x2eac3d789550276 0x234c33983b5076e 0x37445b8ad30402)) (q (w 0xde40c688e5108a 0x201a01cc84511ca 0x20403d88cb1262 0x2061d983b500b6) (w 0x1b0c0f081d70309 0x67c1ae8081071a 0x199c06f83bf0346 0x2094508852d0e0a))) (q (q (w 0xe646b887d0072 0x57c0f081df0d85 0x21841cf855a81bb 0xe3406e415f83f2) (w 0x634040815f030a 0x199c29683b117a2 0xc5a040c4c711a6 0xdcc1128a7106c2)) (q (w 0xd1c45188b70606 0x236c465818b0692 0x6bc1f483df005a 0x14b404084f309ea) (w 0x34c47283b90766 0x2382040c3b117a2 0xb8413c40dd8fe2 0xc5c1d78247043a))))) (q (q (q (q (w 0x57e181837315e2 0x57a0cfc4051295 0x5ac02d86fb0ee6 0xedc5d587b50e2a) (w 0x57e09d8673076a 0x9ec13f82cd06fd 0x21f45dc8235126e 0x57c45b41ab91be)) (q (w 0x16c03688a30356 0x2eac3da871502d6 0x234c46586730276 0x209406e851d0a52) (w 0xedc1da83b10102 0x34c01c88d711ca 0xe7c283408184ba 0x2094339813b0afa))) (q (q (w 0x235c28e852d11a6 0x234c2cc8be482bf 0x3640c6839f0ab6 0x57c0d0801701be) (w 0x20406f819510c2 0x63446f803917a2 0xe646b80d304ba 0x25ba040c5850755)) (q (w 0x2ebc46b40d385ee 0x235c5338b5081b3 0x36646780d90aea 0x273a0afc2eb0759) (w 0xe406c418d87fe 0x3662698bac8073 0x14c40d5c6d10ced 0x19da0ebc039035f)))) (q (q (q (w 0x14845de41e18db6 0xe2100c3b7076a 0x3e44c9425d8356 0x149c46988cf0b66) (w 0xd5e1d983b70a42 0xec652d822517b1 0x209445b835704b9 0x1ef212ec03903ae)) (q (w 0x228c46587b500da 0x19dc4f5852f0402 0x1c6c09d86730da2 0x75c41286d104ba) (w 0x15428940398072 0xa441241d78a22 0x13ec290852511ae 0xc0c07c83b08053))) (q (q (w 0x14940148825116e 0x14740eb402991b6 0x94c57041d7898e 0x94c4e042019146) (w 0xd5e291867684bb 0x145c23b84cd0025 0x148c21e89cf0a2a 0x17821d8c04b00a6)) (q (w 0x156e2de85078c46 0xec446585eb11b6 0x102446f82531146 0x14840f0458591c2) (w 0x23842c28ae08e37 0xa410045858812 0x10243f8851d119e 0x6aa014c8e10b7a))))))) (q (q (q (q (q (w 0x1ad433b42018a42 0xa428388e08f7b 0xa601c84090b0a 0x90201cc0530a29) (w 0x3e426d45078c2e 0x203a2c2c3b3076e 0xedc5d587af1342 0x203e4698673076a)) (q (w 0x1ed438a813b1771 0x19cc1da83b71756 0x234633c852f1196 0x14a44658bb90cf1) (w 0x2eac3da8715101e 0x19cc1db83b50276 0x29c2407cbe111a6 0xee41d983b713a6))) (q (q (w 0x24de31188e09263 0x228c49888db173a 0x232c46b86790692 0x14b42998531119e) (w 0x252e3328ac29263 0xcf41cb89370d82 0x4ec5d587b50eca 0x22dc1818931104a)) (q (w 0x19cc1db83b5101e 0xa406e838d11a6 0xe3619385d28053 0x13ca407c06902d5) (w 0x97249bc54b0a86 0xc0c331425d8806 0x262626584f292e7 0x237e46f8013168d)))) (q (q (q (w 0x17524c9c2bf0c3d 0x2ba418c499b8b7a 0x71e04b81c693fb 0x19da501c2bd0c3d) (w 0x1b4433c4a118dae 0x238436d88d09427 0x1ebc4d08585116e 0x19cc1da83b71756)) (q (w 0x14c4412852111a6 0x23460d58527119e 0xc5a52dc34915c5 0x2dfc4124a6786e6) (w 0xec42f24a97919e 0x16f41d8c3ff0926 0x2bb629180dc95a7 0x2a5a57ac5230fe1))) (q (q (w 0x2bb446985330a52 0x19da54bc8e10fe2 0x1b3c4984aed8daa 0xd1c45b80dd11c2) (w 0x37647086cf0cf2 0x237c25480970191 0x24ec58c859f0b2e 0x201c54982fb04f2)) (q (w 0x218402d8069108a 0x268c0b580e301e2 0xcf4123839702ce 0x27ac45b830315e2) (w 0xa41db887d076a 0x1d9409d88e10d9e 0x19cc2d987b50e2a 0x2a5c46580dd104a))))) (q (q (q (q (w 0x21163118b9c8053 0xa44518b5311b6 0x23842d987b10f0e 0x2a5c46580dd104a) (w 0x5a2014c8d111ae 0x3e42c285b3864a 0x1a1c1c48a2a8b0b 0x238442280a090c3)) (q (w 0x209446888d70052 0x1c0c5aa484581ba 0x22dc2c281330e07 0x238454588cf108a) (w 0xa446988d111ae 0x209454b88cb00da 0x161647086cf01ba 0x23840148b3711a5))) (q (q (w 0x1c5407c816c908b 0x21144678b510f56 0x27aa43ec0dd104a 0x21f445b88df8d9e) (w 0x21f647085851146 0x236c2d6841b0b91 0xd1413f821d046e 0x1e9c3e883b90766)) (q (w 0x16c5a889a10f82 0xee6034880705f6 0x9e41238a370e05 0xee445b8acb043a) (w 0x16c034880705f6 0x1eac3b286fb10fa 0x228c42288cf16a2 0x209401488d30b0a)))) (q (q (q (w 0x238454b88cb01ba 0x192a014c8d111ae 0x1b2c58140dd892e 0x106e1ee84368773) (w 0x16a22c2c3fd0879 0x94c13d47038afa 0x20962668512900f 0x21162ea8bcb0ba1)) (q (w 0x21f62de82390ba9 0x1a1c30386cb0d4d 0x19ee364867a9147 0x232e11b810b0661) (w 0x902467c58d16e9 0x13b42ea48d1856e 0x235e1b983aa89db 0x33246dc0f912b5))) (q (w 0x33636984470936 0x4c00680170f25 0xe8c568449b9202 0x144c20481ce8f27) (w 0x25c0e141cf8a2e 0xbc432349018abe 0x24c63578a590c4e 0x2a4e12882f104f9))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372529668),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(20,67),(21,68915560935102388437680265),(28,7969961829224420794503),(62,972890232943943813),(64,531458844917121046),(68,7416352313389977116820),(69,13356032097),(72,1139543210634682525),(76,17181712537),(78,887303695062114436),(79,7674638256168252801039),(80,8412530502476195242009),(84,67103020796438582157107354),(85,131401304367238),(98,193520556679185),(102,9298244509317973418191),(103,10404368998033204142103),(105,9445818464105129156777),(108,75566313316602463133253778),(110,9445818464105263603888),(131,1703885830509216145507382959587332),(143,1080948033208352820),(149,1261054626988498963),(172,117658348617879),(174,123707407400984),(175,175926021529617),(188,14496997529),(196,7969822189595405721735),(198,972895730770976904),(199,193520556793887),(205,9224371956933029240979),(207,118761685926095),(208,972894631594926228),(213,1843416),(215,1843353),(220,270242367599198216),(221,1261048030589820950),(227,66498484090639526938230929),(231,8191327264454925795460),(233,1288081172555046926),(235,122060220833927),(236,62870636590030026458628232),(240,16175079640),(256,1843415),(278,10773132750418941878276),(279,10773348923201055662084),(285,1139548159779184797),(288,810742502202318980),(289,1026915284316102788),(290,1026919682631049348),(294,1324083581899038726),(299,1630375),(302,125907571646599),(305,138551150149788),(321,103366442524835),(324,20892801507336),(325,14499618255385133416482),(329,77380144857956366622785709),(331,141299660562484),(338,1711543788650332205),(340,21542740048),(354,170427591024662),(356,10551960975468025602070),(363,17181253785),(372,175925887344657),(380,633898146676450617914761142417),(392,102266662445202),(394,1387141674136010772),(398,18135842874291025357209612),(399,1153038616421261446),(402,2793753),(406,972895731106103431),(411,1032497610029993784025568419908),(412,170428463366166),(416,170437120409622),(423,1270082716897075218),(424,130870721258093759498174490),(427,17181630665),(431,125909249663140),(432,2924853),(447,8633927506343123763357),(450,15100977305),(454,8707894651363075236021),(455,17181614233),(456,17181630617),(458,1400652473018236948),(472,1053966572048687272),(476,139104395583647),(477,887298196832829572),(478,896305396087570564),(479,950348591616016516),(480,124804368744580),(483,107599010100150317097787465),(489,11953868503918762827780),(490,2028429149014349121198275170451460),(493,8892303531561723240583),(501,954875284611965060),(502,1026932878649892996),(503,1026937276964839556),(507,1468216364308684806),(508,1468220762757849094),(509,972895731106570441),(512,7969952822025031950483),(517,963883583378350214),(525,8449581680390435315910),(529,1153060609002741965),(546,15053020595190753755202),(548,923326993851793540),(550,141302546006116),(553,119860593524899),(557,436900846606368788),(568,7969930299079226695815),(575,53331683147824),(581,34088081997846),(583,4624854909797813294788254985568404),(585,124258102870150),(589,981901280825409620),(597,77380144799411771631280288),(617,981902380739747986),(622,25692699239116721896177684),(630,8449626718586067517589),(638,116011765661830),(639,1540282755446259734),(642,1265563178176659478),(643,71637304344289428509073540),(645,1080956274444804105),(647,1261037034399662085),(653,18858098736),(655,118211795476633),(668,1585320401255923739),(669,972895731106521238),(678,139104395690157),(685,16175112390),(695,1135030266232471708),(697,7859218307238809895077),(700,1080983771162443908),(703,16980476092),(706,972891882614497416),(709,963857187447447575),(729,1535741218305245192),(731,170432221659171),(732,139103321948317),(742,59155838735741777352989303377482260548),(750,17181712585),(756,1153052361390342310),(761,76171182140342292813521032),(769,1639370194458083372),(770,594278926672802243065335120008),(780,101716705206406),(781,1135039063399366860),(782,1080994217999302828),(783,1135039063399170220),(784,1135037413527748780),(801,636377351153428858003856367752),(808,2105468),(810,23624147041),(817,15385134061506068627506),(829,16980312248),(831,140751784050841),(857,14429913241),(860,170975736021012),(878,14351864145614343290884),(879,238718269987692566),(880,14499438098204019703812),(881,1080989261941514281),(882,37783433354932895502188564),(883,186923084324932),(884,14352044302795457003554),(885,14942159955973048942596),(886,15089733908562725355524),(887,7748447747163028619411),(888,17181712599),(889,1130506872711053460),(890,972891882211819653),(891,77380587498728999045275796),(892,1031448573777313925),(893,3547445),(894,3579091736498750930966),(897,193520556761119),(898,623989487689483388551901184148),(900,1261054627659587589),(903,3449113),(905,3514649),(906,3547417),(909,16175079639),(910,3416349),(911,25692699239116720285319180),(912,3514653),(913,3547421),(914,1153058959734988959),(915,3514655),(916,3547423),(918,3252517),(920,3350821),(922,3252519),(924,163279154626568),(925,1878069769795043388),(926,3481897),(928,3547433),(929,14499618272979467206722),(930,14794766178158820032578),(931,75566055071195379098968221),(932,14905446625006743552034),(933,15089914065743839068194),(937,37782916814587380084842556),(938,1391681010038964244),(941,76170739166224114201731097),(942,132504440135846),(946,3547447),(947,14942340130748496445506),(948,756685010740740136),(953,3547457),(954,3318085),(956,3318087),(958,3837202016899514548232),(960,12654934849062871531528),(962,990912328638914717),(963,3481929),(964,1031448573240516772),(966,1026900988382969956),(967,900800198816596040),(968,7969930299079092543621),(969,9224218816401206665373),(970,1134987379439861884),(971,131951194325124),(972,139104396099806),(974,31433842382079911780335624),(977,270242367599198228),(978,14610298737421724516418),(980,32644834507272616415928356),(982,35667038344320649416744982),(985,138000387637410),(987,18858098748),(988,963850593599782998),(989,684627416702812184),(990,16040845528),(994,17248813152),(995,1008886589873487968),(998,15385071003414905397316),(999,141302211068070),(1000,3481957),(1004,16980361406),(1005,810728206269186100),(1006,657604719426961424),(1007,15237560108916392214578),(1008,12081062043),(1009,138548934582325),(1010,2629913),(1011,1396180761509773343),(1012,1950123513998622742),(1013,130856783405215),(1014,2105440),(1015,9445872513899875238061),(1016,1974488),(1019,77380587633869427754893516),(1020,5608458756888971116553),(1024,77379443665485141428658326),(1027,828755251175686279),(1028,140753663525040),(1029,900799093062967305),(1031,1261048029516054545),(1042,999919528296767638),(1043,1153060607727452318),(1057,98966516506685),(1058,8449626707038980866180),(1059,65969876167093161302309371872576454660),(1069,711649014467035166),(1072,9445872508951535722653),(1073,20871364668),(1079,28790497374),(1086,125907236102277),(1087,109961766567999),(1099,391846156487090196),(1105,139104396026076),(1106,1153060609606656188),(1116,8412562077158187901096),(1125,69217792390006045798506643),(1126,2150145892881844370974053398265860),(1127,1153060609002840271),(1128,810740302977540228),(1130,382843353399738388),(1131,175930249560117),(1132,382843353399721992),(1133,1261055730124234777),(1134,382843353668198408),(1135,16174719145),(1137,1157543316030038182),(1139,64382642513860942950875268),(1144,5192923331761462141452026243301538),(1145,16174030943),(1152,68009641239055374371422353),(1158,17181614281),(1173,2924873),(1175,633901773564589932844028493986),(1176,5192923329041194579897064396963997),(1177,18858385488),(1178,871612554321473695149762191442),(1179,986407079945396372),(1180,12618104422856248696854),(1181,6383316631413488566420),(1182,1878069770868924493),(1183,8265105231903792234648),(1184,3416421),(1185,3468379737509561810952),(1186,3579060201952221798408),(1187,12618009843414641926169),(1188,1387155418501259289),(1189,2056430),(1190,3383639),(1191,3383607),(1192,279244069295800328),(1193,4353814441452198109206),(1194,3416445),(1195,3121505),(1196,1139536614974136484),(1197,153937466564628),(1198,2810137),(1199,292182262238213492790557589521),(1200,1540282755446104086),(1201,89464237222577360865640456),(1202,1396180759832076310),(1203,1396163717401845791),(1204,140754468831452),(1205,186922815889428),(1206,972895731106177177),(1207,1153054011731583152),(1208,14430150840),(1209,15385134061506068627509),(1210,7969952822025367224453),(1211,7969952822025367494789),(1212,11363464594523139842073),(1213,1387154318519672857),(1214,16980476124),(1215,14496997545),(1216,977380080823631924),(1217,119307280056392),(1218,119303454654488),(1219,2810197),(1220,990910679572709523),(1221,1126024166489415858),(1222,53199193175658590463164552),(1223,140754468700348),(1224,2892087),(1225,1135039063399170189),(1226,983009019136208714960434618393),(1227,2072792),(1228,123159798841440),(1229,15369535652),(1230,2548021),(1231,13134550210373355077668),(1232,3416405),(1233,1396180759026589721),(1234,4353868502242194767894),(1235,89464347903039054343880729),(1236,124259243991206),(1237,3514721),(1238,1067478469435760772),(1239,2629941),(1240,3449173),(1241,1544799546729873430),(1242,101715093651496),(1243,140754468831420),(1244,2810177),(1245,139103322210492),(1246,16175079608),(1247,57429843203460139597349006),(1248,15369552038),(1249,7969952819276588228756),(1250,9445872508951536042172),(1251,2150158270771006118241827568320546),(1252,66497856775239681491239059),(1253,9445872513898734067869),(1254,16040493108),(1255,972890232944377992),(1256,3416373),(1257,196268530483268),(1258,140752589357209),(1259,2793781),(1260,1535756613347213332),(1261,25692699239112873404039188),(1262,3136315825087020564500),(1263,12581165904211053658180),(1264,257522057164249056065618214932),(1265,12581147876616525348872),(1266,436895898468384788),(1267,3514709),(1268,2072760),(1269,17181352105),(1270,101166412488840),(1271,175925887311889),(1272,15384967400829514850324),(1273,55616823417926319323906193),(1274,14295695513),(1275,1153058958661370015),(1276,15101141176),(1277,4612235486722340921369),(1278,1544767661094092820),(1279,1017935026519163058),(1280,13490389145),(1281,1135039063399170237),(1282,562996686692458516),(1283,270245118056062996),(1284,65289410566464070132859025),(1285,153934379556871),(1286,75564874335441879278280861),(1287,270243467983314966),(1288,16980386008),(1289,1843384),(1290,132506252148889),(1291,954864831465685016),(1292,17248223256),(1293,6936804533563037032601),(1294,137454927200319),(1295,25568985148),(1296,65288783422205409042309253),(1297,2629929),(1298,208923115102268),(1299,1031448573777617060),(1300,1017933926403367090),(1301,9445872513900143747260),(1302,169328817643540),(1303,562996686222671901),(1304,175930249445405),(1305,986407080080064710),(1306,10773389459995748507652),(1307,170426852696089),(1308,15167725703),(1309,140754468847838),(1310,68916741670855888258367620),(1311,1261054626854281224),(1312,76171182126845240645615812),(1313,1396256636872384534),(1314,9335106447525834768546),(1315,563017030140936252),(1316,4353868494543129985046),(1317,1860051520645808150),(1318,623994323983116211369488777349),(1319,169328817643556),(1320,12349276184),(1321,1139536614974398628),(1322,140753462124734),(1323,1396180759832076326),(1324,9335106447525364908189),(1325,140751918145689),(1326,95668787273862),(1327,109413085282471),(1328,1022420481855627428),(1329,3514711),(1330,1022418282630906004),(1331,1387177408264028196),(1332,1540282755446382662),(1333,563009333559427132),(1334,1139534965237235890),(1335,1531270608053510173),(1336,107598124629397786098835497),(1337,1139543212849496240),(1338,53332622688316),(1339,15973761223),(1340,169333179719700),(1341,1153054011731607725),(1342,279256165802983460),(1343,279256165802983444),(1344,140754468716734),(1345,1004356049056612374),(1346,382851049981132820),(1347,99135754491495030840434705),(1348,7379400237759766667285),(1349,17181630677),(1350,122060220833942),(1351,16980492510),(1352,633901471333153051283839123660),(1353,1085468677011480712),(1354,1387155418031349785),(1356,3121433),(1357,169876224393236),(1358,131951999246359),(1359,1531279404348096585),(1360,810733700538114069),(1361,3121493),(1362,69219341839917903522734100),(1363,186925231808532),(1364,68725181423641),(1365,14647012050793696116740),(1366,14647012050794166018052),(1367,9445741889717794308248),(1368,436900842579329032),(1369,633901471333153051283838861484),(1370,1261048030589820948),(1371,99135643779503741924089881),(1372,2531609),(1373,67102393593621030745907350),(1374,1261030437330010129),(1375,1017933926738911410),(1376,8412616116498780954676),(1377,1949922),(1378,66499000599473590939918484),(1379,3210102802481169088534),(1380,8633913990596103823522),(1381,1387155418031357977),(1382,140754267545790),(1383,972891882211311751),(1385,1053968221316128936),(1386,17248452660),(1387,169876224376840),(1388,14610298719827390726178),(1389,828761849185280148),(1390,279249566853939220),(1391,2695449),(1392,16174858406),(1393,140751918268569),(1394,39881383643391652943156546327947608200),(1395,756683907134595081),(1396,2810165),(1397,139103322177720),(1398,16980517080),(1399,131951059410985),(1401,170430141087775),(1402,16174997705),(1403,1135011022027194523),(1404,9445872513900143747292),(1405,140754468847806),(1406,1261048029516038149),(1407,4612235510914549719069),(1408,14295834808),(1410,71939277558301698171330705),(1411,6494006103054195196039),(1412,12618104419006816870422),(1413,15101001881),(1414,14295572633),(1415,13490266265),(1416,235851754315793),(1417,15973785798),(1418,7969952822021810364549),(1419,1031448571361468580),(1420,9445818455308029493410),(1421,14020088513049668460604),(1422,77379886531457549583270047),(1423,9298185943824139460677),(1424,125355601207437),(1425,14430052536),(1426,65288783381669163501232261),(1427,63778253305456582278062212),(1428,70730204155725630730969234),(1429,1396180759831822355),(1430,1396180759831846931),(1431,382840055267532820),(1432,1396180761241436182),(1433,1153060607593251003),(1434,972895731106496671),(1435,16174997717),(1436,7969822190145161560199),(1437,8117540287063797440645),(1438,1002751380351690879196421210116),(1439,812120101569144593535388164121),(1440,11437512777946494058503),(1441,16846274726),(1442,122060220833993),(1444,208924121587772),(1445,4624934147632914851794182187778205),(1446,25502392427),(1447,25502392379),(1450,16175054945),(1451,11437512777947031134246),(1452,132505581248678),(1453,905332389907071057),(1454,1085493419445756077),(1455,175925082054687),(1456,1153058957990281375),(1457,1135029716073283614),(1458,140753663295664),(1459,77380587498732848476881044),(1460,130857052070089),(1461,108312969494662),(1462,175930249535519),(1463,8634103167071704154212),(1464,1603340298196131908),(1467,139104395632813),(1468,139104395952316),(1469,15973761121),(1470,972888033719287889),(1472,14905446625006944854050),(1473,981902380337037398),(1474,1585320400987488287),(1475,1837515932202229766),(1477,1004420928631373854),(1478,16980517048),(1479,15839568036),(1481,1974456),(1482,15839568068),(1483,15369535597),(1484,977399327914262568),(1485,12544240880419002884121),(1486,15973785697),(1487,118211460276420),(1488,12618577314011262132246),(1489,15237542077474378661910),(1490,1531279404348022804),(1491,531478088451285014),(1492,208928685137965),(1493,12618104419007622332441),(1494,137454323122354),(1496,990910679573217413),(1497,17181515929),(1498,544758000333941088814342766726),(1499,4353868498393568108566),(1501,531478088182808607),(1503,77380144799411771899379857),(1504,130857052004553),(1505,15168299209),(1506,8449455562006065258644),(1507,140754267545822),(1508,11363577188362316300317),(1510,71637304411861567680061588),(1511,972895730502500488),(1513,1544799547535278102),(1515,140754468331679),(1517,17181352089),(1519,139103321841823),(1521,972895731106570390),(1524,846776247694598292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1562894,get4 s1562894 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1562894 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90254bc5270ced 0x174415a8ad1806e 0x271435386650ba6 0x2c12578c6d50c0e) (w 0x4043764b038932 0x1b245b04b0581da 0x1eea5a3c687074a 0x20d40068013002e)) (q (w 0x132c08986ee8f77 0x19cc4b0833c906b 0x2d464a6894f0276 0x1a9c15e83530535) (w 0x342bc4b538d56 0xc8c1884579924e 0x155c2bc492781aa 0x13345194b618aca))) (q (q (w 0x51c5a0822e9467 0x1d2456c86eb0e5a 0xc5c153869c845f 0x1cb64aa89d106f6) (w 0x22625b9c46f07ed 0x2dfe33b8b758d9e 0xacc251857f0ad5 0x6640f180bf0182)) (q (w 0x2c7404a81c10396 0x7ec36183a506fe 0x15f441e87ff10b2 0x3cc02d80670aea) (w 0x59c0b5893901c6 0x198c3898a630d02 0x4ec19f875f0ec6 0x221444484bd0ce6)))) (q (q (q (w 0x14a42918675111a 0x207443a8b7f0a5e 0x8441078347068a 0x78e10988950416) (w 0x13ec0b086d10a69 0x84453344a389aa 0x298c49c47ff841a 0x259c0a28b898ec6)) (q (w 0xf7c21d4b918ce6 0x12f433989a4975f 0x2ef61bc8a469773 0x17223dbc7b702cd) (w 0x181c5c74bcb8792 0x14c41a38aea97a3 0x157411f83ea95d7 0x181c54b85d30ba2))) (q (q (w 0x226444885bd138a 0xd1443a88810bd6 0x1b5c2ee86d70cf2 0x2f6636b85dc97ab) (w 0x17ac44c8bd11121 0x2f541938bd91102 0x1b5c33c834510ea 0x20f451f888497ab)) (q (w 0x1c4c343823b152e 0x83410782670e7e 0x19e41a2887517aa 0x99e36b8aeb103a) (w 0x99c03685dd1101 0x207433c834510ea 0xcfa133c6d715d6 0x8f44ac473f8276))))) (q (q (q (q (w 0x16743188b1d147f 0x2204036828910b2 0x28429185bd173a 0x2254105820f1112) (w 0x21d433c8347103a 0x19dc133888d13d6 0x1b40f188808417 0xcfc3b1871302d6)) (q (w 0x207410586730276 0x8441078679068e 0x2bea0f1c9eb10ea 0x176428c420b8c46) (w 0x16f45b442678ce2 0x78e36481e28513 0x2b8a28cc3470d65 0x188c44c4895868e))) (q (q (w 0x2845b4cb9d15c7 0x225440e834510ea 0x19e4339888916ea 0x1bc4446489596ea) (w 0x19cc4448b75112a 0x22345b4875a912b 0xd1c43a881d0402 0x78e27d81e3068a)) (q (w 0xfaa3adcb931131 0x78c3ad4b6988ce 0x149c251888483c7 0x27e41c2867d103a) (w 0x128e0f188890cf2 0x84c10884bd0cc5 0x1a0457186be8cc7 0x221449c86630aea)))) (q (q (q (w 0x298c3af86d1152e 0x207409d833f0ec6 0x128c0f18889068e 0x128e108820f112a) (w 0x1cfa331c3470cfd 0x2d6a33fc211041e 0x5ac2d683c300b6 0x1c4c4d583f109ae)) (q (w 0x1d7c3b18ac71342 0x844107813b0cfe 0x226429987f08e7f 0x221425e873e95c7) (w 0x2b8c40e87f10a52 0x22340f18889112a 0x1d6a251c8990946 0x237c43a473f868e))) (q (q (w 0x1d8c389816b00da 0x1cfc40e813b0cfe 0x222444c84a31102 0x16b20f1c89503c6) (w 0x9443ae44a38922 0x175423385f28e7f 0x11f4205475b8ba6 0x1ffa44ac5e30ebb)) (q (w 0x2b8e0f1887913a2 0x19fa06ec62901b9 0x2dfa5adcae30ebe 0x2d6c40e88850a5a) (w 0x2dfe231843e96b7 0x2dd43ef86811599 0x16dc1cb87ff0ea2 0x78c43c82130422)))))) (q (q (q (q (q (w 0x84e5ad8899097a 0x1d7a3ffc6231585 0x19fa109c21315c6 0x21e41068acb133a) (w 0x1b442ee499d83c6 0x2b8e37d8316959b 0x2d6e23682bf0c39 0x16dc1cb820b1131)) (q (w 0x224451588988b6f 0x268418b8365153e 0x8442db875f13a2 0x1a1c0f18879041a) (w 0x16de109889d097a 0xf0c1f88487086d 0x16dc5d988809123 0x2274364899d103a))) (q (q (w 0x158435545b78426 0x2dd636b8a96933b 0x1a1c3558365062d 0x59c078883d0ace) (w 0x1d7c3b189d10e26 0x834108867f0276 0x16dc44281e310f2 0xe3c40e8213113a)) (q (w 0x227436485b7110a 0x159c355420d8426 0x836339820c8423 0x2164109c59d16a9) (w 0x2a543a8894f146e 0x22343678a5b103a 0x78c43c820f0e36 0x2ad2107c20d1112)))) (q (q (q (w 0x148c40e888101f2 0x21e410688890a4a 0x1d64389867703c6 0x2072107c20f10ea) (w 0x22241078a950722 0x1b3c0f18879041a 0x78c59b888483c7 0x10ea0f1c20d1112)) (q (w 0x78c44c420d87e2 0x83e01b83ea83c7 0x82a1c8c46d1325 0x148c0c6420b8d96) (w 0x16de3658860831b 0x232a33fc2051201 0xd1c4fa471b8686 0x1f9e33987e6903b))) (q (q (w 0x2eaa41ec6871149 0x114406648598ce6 0x11462f58b3e819b 0x12de25c8447096d) (w 0x20f225cc30d0e35 0x3bc59e471b8d92 0x199c5e6483d83c6 0x159c35586af16ce)) (q (w 0x2ca2430c1250712 0x192c3168875802e 0x18741f682730862 0xa6c01b84670486) (w 0xae427984f7065e 0x19a43458689042a 0x2d9c35785f90cce 0x159c09283891396))))) (q (q (q (q (w 0x202c3fc88288bf3 0x1fe65ad81ca8c5b 0x135a115c22b0635 0x12f41e4887993c6) (w 0xf560f183d49103 0x2efa442c6cd1475 0x7f40d248898da6 0x90c0e481cb0012)) (q (w 0x15644e5488d9642 0x10c432248998d12 0x22964ae8858913b 0x83e2e98465041d) (w 0xd8618d83610b91 0x232e0b3895d1271 0x2dba480c13b02d1 0xe1c357495d923e))) (q (q (w 0x15744ae43878c1e 0x2d4c58c49938aa2 0x161c51d862b057a 0x26ec353860d12ba) (w 0x224c48f88cf1326 0x4bc28048cf8d0e 0x239e09388e6923f 0x7d40fb81f90345)) (q (w 0x4fc184833e8347 0x1b7438381029327 0x46c592410383c6 0x278e1f684f69397) (w 0x19c251bc6310bcd 0x124440a4a5b8d62 0x2c9631886c6952b 0x40a594c49111e9)))) (q (q (q (w 0x40e09d813f028e 0x16d259bc5610d59 0x1a62252c4a50abe 0xe940544b3d86ee) (w 0x2cfe3bf83f68153 0x1276253849d0019 0x5aa5adc66b09ed 0x78c36e4b6f826a)) (q (w 0x160f180048dbb 0x2332370c1e30dc1 0x78c37648cd83c6 0x2aae0f18aaa8ddb) (w 0x1d22375c1e30dd5 0x78c3a5474983c6 0x2b660f18ad88e97 0xa2a374c1e30dd1))) (q (q (w 0x78c423428b83c6 0x271e0f189c6908f 0x26525c0c1e31701 0x78c083499583c6) (w 0x2ab60f18aac820f 0x8ba582c1e31609 0x14f42d041e383c6 0x2eae1a58b92845f)) (q (w 0x181c2de820f1729 0x1474296882c977f 0x23e4292882a979b 0x241436a890297ab) (w 0x20dc296890297bb 0x1bac39b824c97c3 0x2f9e375874897cb 0x1aca5eacbcd17a9))))))) (q (q (q (q (q (q (w 0x6940e446b38692 0x6960048033005e 0x2fae339813b1195 0x4c3e34bed81e6) (w 0x245e48b8017001a 0x2fbe30684a10c89 0x1eea5f8c6ed0889 0x2e025f9c5690ab2)) (q (w 0xeac1d78bf58732 0x12241f9841c97ef 0x2fee112831a97f3 0x2ff615f82bd0395) (w 0x179c564c2171591 0x94c20485e497ff 0x15ec2bb87a49803 0x2f261b88bc89807))) (q (q (w 0xf7c08e852b09f1 0x19cc09d833c980b 0x1342054c078606 0x2cfe3768b3e9813) (w 0x302e19f866110b1 0x2b462e98ad10ba1 0x68a606c13f0a01 0x303e007805500a2)) (q (w 0x3c029804f0345 0x30460298a5c8347 0x271a598cb3110b1 0x26bc1d44c13873a) (w 0x305e1a38a1a982b 0x27ce084814913e5 0x301a01cc0570071 0x17d4561486390c6)))) (q (q (q (w 0x24ac20e45f58bee 0x694121441d8b8a 0x17de5518a9e834b 0x89418b492b8d2a) (w 0xebc511826a9547 0x30661e484da9447 0x171218cc3650631 0x27c251ac5c9146a)) (q (w 0x1b9a4f8c0f90792 0xb9c13546e78792 0xf442e4426b8442 0x12342d643d1844e) (w 0x2b641258aaa9837 0xfc01e8c0a983b 0xa2c3994c0b8276 0x25843f34c1f849a))) (q (q (w 0x2aaa610c57d028a 0xf244cf4c23828e 0x30961228278933f 0x1bde36c85610ded) (w 0x1a5a444c5911111 0xfcc22246978bfe 0x1a5e1bb8696984f 0x30a61e583f317e1)) (q (w 0x2142615c0a300b1 0x2b62616c9130ac2 0x30a21cdc39b0742 0x2c121d0c3c507ea) (w 0xe8422285030286 0x50e07684bd078a 0x178a1d0c02f11a1 0x23462de83c58c46))))) (q (q (q (q (w 0x2212614c6650ba1 0x4fc5954c2f8c62 0x230c46888c69657 0x30ce30a82409863) (w 0x293214dc5f50535 0x17d43214a4d8bea 0x2ace2fa8ab28c87 0xdfa52cc5f514b1)) (q (w 0x17d4520437f8bea 0x2a462fa8a909483 0x2c72522c5f51489 0x17d40064b1d8bea) (w 0x4e2fa8012801b 0x24ba00bc5f5002d 0x17d4478492f8bea 0xbe62fa82f891e3))) (q (q (w 0xec25a9c5f516a5 0x17d449843b18bea 0x2b4e2fa8ad29263 0x21d224ec5f50939) (w 0x17d45ff48758bea 0x17d62fa8ac897ff 0x226a3efc3070fbd 0x2b2610b889311a2)) (q (w 0x1f6a3efc6850fbd 0xe743a44c35801a 0x30e600b8794986f 0x30d600b80131869) (w 0x30ee119860b0ba5 0x30f6119860b0bad 0x30fe00680170ed1 0xa6a620c7251639)))) (q (q (q (w 0x3e442f4c43874a 0xdcc34e4c459036 0x340098c38988f 0xd9c1b787489873) (w 0x312e1bc88409893 0x313641780f91181 0x18bc5a9855d0f75 0x207c4428a810c62)) (q (w 0x140a627c6cd0d0e 0x8541984c5187ea 0xe9440042198432 0x20dc07c88c69003) (w 0x206407f882298a7 0x8342814aa19542 0x2c92106c12902ee 0x51c6284b25874a))) (q (q (w 0x7e40ff87fa98a3 0x20ec10187fc8ff7 0x156448b47fd8ff6 0x315e11b899a98ab) (w 0x263e3668a59131d 0xa6a02ec05d02d5 0x168262cc2f105ee 0x316e5408afb0902)) (q (w 0x6262ec0130fb5 0x317e00680170026 0x245a630ca450d55 0xc5a631c5970b3e) (w 0x263a632c36f0452 0xbdc3234c67985e 0x158463342f78c46 0x30fe0098c3e98cf)))))) (q (q (q (q (q (w 0x2cac634c2cb0499 0x5340c14c6b9326 0x1a2c14d418380ea 0x3a407b86ec98db) (w 0x31c624385aa98df 0x20ba44ac8950bc9 0x231a639c84f01e6 0x3cc40d4c759726)) (q (w 0x1b5c4ce4c779076 0x31e6604827c933b 0x178a4acc23312b1 0x16cc26d4c7b8c4e) (w 0xa6c3d987928b67 0x2c943188b428f27 0xc944ad4b4384a2 0x9f263ec4bd09b6))) (q (q (w 0x25aa63fc2f1049e 0x286a640c75f1342 0x185414d4a1b8712 0x17de2fb86989907) (w 0x2994642c6311585 0x86419a837f190f 0x321414d4c89822e 0x17dc1b2832f0616)) (q (w 0x1f442e486570b76 0x12f41e48a9f0f4e 0x23d2645c1170432 0x8c46458c8d9726) (w 0x2462645cc89043a 0x2143ee4c8f9726 0x2204248827f00ea 0x8b4157801b0042)))) (q (q (q (w 0x111416187310536 0x17fc2fe85c9138e 0x1d4c32b86830d0a 0xd94185830d0bee) (w 0x96410c83350662 0x2a7c3d387d10052 0xcdc3c18bf9097a 0x1d440340218792)) (q (w 0x42c08d8b930f2e 0xde442a40218042 0x195c2fb8b930587 0x1f44010821d0b92) (w 0xf246478a9f0f4e 0xe146458c8d097a 0x1fc03a87948043 0x1fe5c9892c80eb))) (q (q (w 0x52443640218042 0x2e4c49043378f1a 0x32243eec2370e63 0xaf41c94c898042) (w 0x299419885d30616 0x1cc4198c237178a 0x29965b485d28727 0xfac04e845f0181)) (q (w 0x1a7417f85fb0bae 0x93c0278365055e 0x9fc13d8a610782 0x19e40bf817b0c86) (w 0x46c0858b9302f2 0x1cc426c89e70fe6 0x12f426a839301c6 0x843ee80211912))))) (q (q (q (q (w 0x45c1bf8334813b 0x46c40387948217 0x9ec166810b0662 0x8dc25c807504fe) (w 0x8404e889f1246 0x1d65558c028043 0x1732010cb0f0041 0x18742bf409d93a6)) (q (w 0x274c2e4411b8e36 0x9ee3398bba849f 0x24fa010c9e90041 0x8427d84d51426) (w 0x1eac32f87e885ff 0xe4e0228b3e8663 0x2da225cc0f318f9 0xd62ea85d3006a))) (q (q (w 0x201a2e6c9f905fd 0x84528407980f2 0x10e61f784388043 0x1cfa3eec6c913d5) (w 0xa6a217ca93085e 0xcbc19a830b0462 0x10bc33e47e986fe 0x201e2ba8bea885f)) (q (w 0x12f449fc13b1509 0x10bc5a1887093a7 0x1fa45c98854885f 0x38c10c80f3085e) (w 0x12f44d28575176e 0x84647813b0ce6 0x12f454282ff0b9a 0x190a010c0210276)))) (q (q (q (w 0x1ffc46342ff8866 0x860108c74885f 0x17362a9855f002d 0x82321c9df09ad) (w 0x261c62849df868a 0x17224c3c4bd153e 0x1a52198c4d70662 0x190c4f386570fe6)) (q (w 0xf3e2fe83cf09ae 0x1b1a28dc51b02d5 0x1e0442c49f98c6a 0x934140822c8f03) (w 0x1cbc39b83390662 0x1e9c37587650fa2 0xf2454f89870f56 0x231a116c673097a))) (q (q (w 0x22ec29782818fe2 0x3a407b822d0663 0x26d4411813b0052 0x277c460802104b2) (w 0x208c09d84bd150a 0x230c0108259136a 0x21ec633422d93be 0x27343624a939192)) (q (w 0xe7c42f86d10b22 0x277c460822d072e 0x1b161f58a40845b 0x127644484a7093a) (w 0x1f6454782db16a5 0x1a1c4fb44a78d0e 0x91c1f889c09113 0x1d944a6833910b2)))))))) (q (q (q (q (q (q (q (w 0x273609d87ab0f42 0x1a44a882471861 0x231c2578b0f900a 0x2c3a5b4c5bf0276) (w 0x16d2587c13b040a 0x20125e2c6d116d2 0x74c170805b013e 0x1ca41d68b6f12be)) (q (w 0x217c3da876b0e16 0x16442d8893916a2 0x4ec33984bd0aea 0x18a42e68c5c813f) (w 0x175413982390c96 0x2f142a9855f1482 0x1a4c26b83c316d2 0x2c3c04f89cd0da2))) (q (q (w 0x9ce0d584bd0b7e 0x22142b082db131d 0x16f413988c91502 0x21ec5508b0f013e) (w 0x16fc12c89b51046 0x273426c81ab0da2 0x844da8823097a 0x8b44ef88c104b2)) (q (w 0x27e4ef88c10662 0x231c139cc3d1631 0x201403488790786 0x12f42da8487093a) (w 0x19942c884d510f6 0x6ac29788bb0d1a 0x1b444fb8687045a 0x2a840fe8823072e)))) (q (q (q (w 0xe7c42f8259136a 0x277c4608021013e 0x314459e8be68663 0x1e844f3894d0fe6) (w 0x9cc520449d8ce6 0x157c24e84d70786 0x2a8407480f70662 0x208c43d8029097a)) (q (w 0xe741cc8259136a 0x22ec34086650b22 0x232411681ab0a5e 0xe7c42f89f70d0e) (w 0x27c46083970da2 0x2c72139c9df0042 0x9cc5528233190a 0x199434086871192))) (q (q (w 0x217c36889f70b22 0x8b404f8397073e 0x27e4ef887b1182 0x26942ba8b55118d) (w 0x9ce09d8673045b 0x208c09d84bd0459 0x19cc12c8021136a 0x2212010c09f13be)) (q (w 0xc2c14d409f8c5e 0xa6c2fa8c7a845b 0x1276332868b0663 0x38c0e1802f0489) (w 0x232c2a48279040e 0x10d425686a505aa 0x191c57d85750b42 0xee406e8a8f0c96))))) (q (q (q (q (w 0xe0c52c8c590c56 0x13ec3f885350716 0x157461a402f89aa 0x2aa401042458aa2) (w 0x10d60a487968717 0x15261198b1704f1 0x157e3ac89e712d5 0xd2458545cd9292)) (q (w 0x1e0c5fc8444910b 0x261c39d8683160a 0x12f41e783c90bee 0xc5c2e18c469197) (w 0xdcc4e889550e76 0x11cc1c945c38606 0x12f42818939067e 0x29a45b985a48727))) (q (q (w 0x193c523495f9806 0x23d24c3c57d176e 0x215407188cb0112 0x21c41818a2f140a) (w 0x226014802106e6 0x2221c9c3030725 0x19cc49084bd1776 0x22636886cf1232)) (q (w 0x2240108aa91431 0x29bc4eb8bc88113 0x19424e6c303136b 0x3e449f40898112) (w 0x29024fbc4bd13bf 0x5340a48b6b0892 0x1d6c11c88710893 0x19f40ba89ed0b7a)))) (q (q (q (w 0x261c04483490d9e 0x4a43f68373097a 0x845548a190042 0x6640ca80d8930f) (w 0x27b60fc81f10fc2 0x1ac435b887110aa 0x27345dd8b9d0d6a 0x12f427d84d50d9e)) (q (w 0x286433980210626 0x843f68aa9130e 0xe7c5c847ed8112 0x21cc50cc57d130f) (w 0x16f43ad82390892 0x227c367867d02ea 0x1adc4f641758692 0x13545ce86b50d62))) (q (q (w 0x273442b831309f6 0x21cc0448175097a 0x84368891b1432 0x277c41c40898fda) (w 0x8425e87ed0112 0x5d61e18b968113 0x2684531814309ad 0x1d7c3b185830b02)) (q (w 0x225c1cf89671722 0x2aea0a1c373097a 0x1dec4af44498746 0xe4c0a386e11556) (w 0xf3c3af87af0f82 0x40407684bd0b86 0x192a1c9c373140a 0x128432643cf84de)))))) (q (q (q (q (q (w 0x160e02d8b7c8b03 0x70a2e1c3491429 0x310407181c50576 0x154c346819909ba) (w 0x33441887bb0792 0x3362c884a5103e 0xaee28183f10ab5 0xe641ce82a703c5)) (q (w 0xcf452183170d36 0x1ebc3b286fb12aa 0x19cc25e82bb0f6a 0x3b42df83730606) (w 0x182c17b41e38202 0x27f2153c801163a 0xa9c09482bb03c6 0x19cc40f8029019a))) (q (q (w 0x273440c83730606 0x2242e184bd0042 0x261425540cd8b22 0x168c04480cd1052) (w 0x1732066c5910b86 0x14bc25541e381f2 0x1d644f384d8854f 0x3e425e83731292)) (q (w 0x3361c580cc8577 0x20a45318ba1054d 0x1f9c0a281430ec6 0xa440d86730606) (w 0x3342e180890042 0xa9e2dd87fe819b 0x33601082bb0199 0x206c0a189850fe1)))) (q (q (q (w 0x19cc4e6881903fa 0x168c01084bd0052 0x3361c580cd0b86 0x20e20a1c4bd1509) (w 0x1f9a17bc5c313ee 0x33417b438b8606 0xd244ea40cd8042 0x33606688370112)) (q (w 0xbde07c83c918f9 0x332255c39f12a5 0x33601084bd13be 0x13761b988cb1409) (w 0x17364178349191d 0x12f42fb864f09b9 0x137601083730052 0x173426e86730725))) (q (q (w 0x20da1c9c0290042 0x20c426ec5bd0ffe 0x78c044839305ae 0x336066802106e6) (w 0x2241c9c2d71071 0x8425e89df019a 0x15f45c487e68113 0xbbc14d40cd828a)) (q (w 0x2f4c49c42f585ea 0xe641ce8be68c17 0x1d6e1cc8c368d37 0x72a3f6c561131d) (w 0x18544db48cb86ca 0x112452c829b12a7 0x30a435348019002 0x2faa4afc61307b2))))) (q (q (q (q (w 0x2ae446d498f81f2 0x27561818bc911b7 0x24ba4efc6c90111 0x19da497c73f14b2) (w 0x103455749ed930a 0x28562d184fb13fb 0x1fb2517ca590d55 0x290e6268aa1103e)) (q (w 0x30bc40d8575130d 0xc4c6268a4317be 0x30bc2a88b529487 0x207c3438a81189e) (w 0x206c1b28896948f 0x291c2d785910d56 0xb5c33b8a43105e 0xd244f448978d0e))) (q (q (w 0x167c3178a8e9487 0x29643558bf314df 0x2aee40c881b17ae 0x1a1c33c8349103e) (w 0x225c06684bd139a 0xc0c339808913be 0x167c58e4b058042 0x1aa45f9860f161f)) (q (w 0x1a1c3928a590d56 0x18545874b17903e 0x296435586a917e6 0x257a30ac81f0d0e) (w 0x165c2cf87bb17e6 0x185630a83a50fb2 0x301c3af89a109b1 0x263c2ba8a81072e)))) (q (q (q (w 0x8425e8b0501f2 0xfaa010c9df0112 0x266c5298895000e 0x2b2c19f821d048e) (w 0x1aa64d985008113 0x257e11283c913b5 0x2b1a4c7c9d909b1 0x2a1a4d9c24b07ea)) (q (w 0x197c4af49d98922 0x1204540495f93c2 0x2724efc6870d82 0x113c5724a878792) (w 0x15b40bd82b3057e 0x1c6c3558a870236 0x1a1c1a384d5136e 0x15b63ae849282f7))) (q (q (w 0x1d7611283c912bd 0xd024afc551187d 0x14f461a43418eca 0x2b962328b94950f) (w 0x2c72582ca6f074d 0x2a041d28a4512a6 0x1bce59086f292a7 0x10e2587c6250bcd)) (q (w 0x5a221cc0070096 0x157c0444b199572 0x16f427d84d51902 0x226339830301f2) (w 0x157e0a3824b0d51 0x2c862e88c330ba9 0x2da61f0823f0ba9 0x178a5b5c0530bc9))))))) (q (q (q (q (q (q (w 0xf8443e4b738c62 0x34009878e90fb 0x25cc462478f802e 0x78e0f188c292e7) (w 0x2c3a3aec5eb0eb9 0x17d45b94b0f87fa 0xd2c33c4b738536 0x1aaa5c4cbb316fb)) (q (w 0x16bc4dd4b918ab2 0xa6a5cbc687178e 0x5841a54ba18c1e 0x183c1d1829a9777) (w 0x2f162bf820b17ae 0x19cc18180cd10ca 0x19e433b8bbb130a 0x2eee5c488831176))) (q (q (w 0x191a5e9c42d0c95 0x21925f3c60f055e 0x19cc1818983019a 0xd4c14d834b074a) (w 0x220c311820b17ce 0x19e433b8bbb1176 0x2f025c4c6d51712 0xb343234bbb8c4a)) (q (w 0xd2c4f442cd85b2 0x10c4156864c85b3 0x16f45ca8ad10ba6 0x16f45ca8677041e) (w 0x2f060038240841f 0x174a107c20f15e1 0x83a5f9cad1055a 0x8943d4420f8c0e)))) (q (q (q (w 0x1c9452c8bc48f53 0x273450c885110da 0x12f43ae88930d0e 0x17ac3d44c298daa) (w 0x2f1450c886c8f53 0x1ea2618c6d51126 0x30c44db87a98bf6 0x310a618c6d5097a)) (q (w 0xee44364c338746 0x224c4288a1914b2 0x93c32f8316986f 0xf2454f87ab0df6) (w 0x93e25e85eb044a 0x30a407f8365186e 0xa9c3214c299862 0x230c25e857f0bf6))) (q (q (w 0x1072321c40d1582 0x2b8424385fb07e2 0xb3c16a8a730c8e 0x16ec5f383530536) (w 0x1b543ff86230416 0x2b042f58643083b 0x1034614887b1186 0x1ea42bf46439712)) (q (w 0x2df2560c4bd0f53 0x2f9e36a8b7d8132 0x2f9c1e4888f0839 0x2e242f586431582) (w 0x244c36a88ce9583 0xd2a467c6431582 0x14c64de86770a62 0x1b5432188cf1182))))) (q (q (q (q (w 0x83e36a84d5041e 0x21dc321c6d51789 0x2962467ca1910ba 0x210443b88cf0772) (w 0x286442e84bd139a 0x233c29888ac919f 0x83e10788a10daa 0x14c647a8bb3106d)) (q (w 0xbf2467c2bf0381 0xb4606480c105a2 0x27a433b85330695 0x1a2c6414ac191ea) (w 0x1b241078ac09713 0x184c2b486a69583 0x165c2cf878e978b 0x1c6c54386aa97cf))) (q (q (w 0xe5c1b287d913be 0x2a1e34383ad075e 0x15e2614c05f02d5 0x21545e288010b2e) (w 0x18bc50c89cd10e2 0x2e744f4818102ee 0x1a1c44d84bd0cee 0x13544908a1502ef)) (q (w 0x15b20c0c4bd0eba 0xd94127475d800e 0x12f40bb89210f52 0x2a7a0bbc18118a6) (w 0x5dc4594181897a 0x5dc5be891882ef 0x1aac5c486ae82ef 0xfac590424f94b2)))) (q (q (q (w 0x13ec26a8aae8f53 0x231c36481769003 0x230a0bbc20f1582 0x112414d420f953e) (w 0x285610f83168893 0x37e06f854b09a5 0x2a22a5c1471365 0x19cc4c940a98b3e)) (q (w 0x26ce3398b2a9327 0xf521dbc3b71199 0xed459f43b38766 0xf561bf8792876b) (w 0x1fa23c9c67318a1 0x4cc25547e98432 0x23363398c0a8957 0x1aa2001c00318d5))) (q (q (w 0x19cc30546a98ce6 0x28663658b168c17 0x8322afc6730abd 0x31fc30e420d82e6) (w 0x13cc23383ed0866 0x90c141830b0536 0x173c5da80070572 0x19a4356866f09ee)) (q (w 0x49419a8567065e 0x21842fc42838712 0xe33980028b9f 0x291a066c6730199) (w 0x4d45db45f98d9a 0x185636486148c3b 0x37458784390c31 0x190c2d0849707fa)))))) (q (q (q (q (q (w 0x1ffc5e385350436 0x1c6c36486870fe2 0x10e649f853081bb 0xe244ce889901ba) (w 0x1a1c25e84fb09aa 0x372298c3470d92 0x1a1c5e386ab0a7a 0x2f4c57040dd8d92)) (q (w 0x37452282d5059e 0x1ffc10585350436 0xd1c36487f10c46 0x13ec26a843901bb) (w 0x2fb221cc6c9097a 0x21244148bc70aea 0x14c421c85dd11ea 0x1b2434389e9068e))) (q (q (w 0x15fc15c811a8873 0x2d4a298c3891436 0x15e22eeca81185e 0x1c6c355830b1316) (w 0x1a1c5648a450536 0x124a321c7ff0d92 0x18c43214669877a 0x16f451f8ac30c5e)) (q (w 0x10e621c86438b7e 0x2e5a356c06d1201 0xf242f587f1083a 0x274c40f8831106e) (w 0x1076364840d1002 0x291404e817f02f5 0x2764438881517ae 0x1d944a687871842)))) (q (q (q (w 0x136c3d587a10f4e 0x248444d89190792 0x19ec58586e30a62 0x12f420e8347171a) (w 0x10e432186c9081a 0x15d45a88820813b 0x82c5e38347072e 0x5ee36486871726)) (q (w 0x12f460c87a11166 0x26ec38d895e82ff 0x18bc3188535148a 0x19dc4f48ac3068e) (w 0x1b240bf88af0b7a 0x10e4206809d10ee 0x2760bb84fb09aa 0x244a0bfc953104d))) (q (q (w 0x217220ec831070a 0x10e613d857512a6 0x28aa26dc46f0769 0x2e32298c607071a) (w 0x33455d4643868e 0xc0c4e686870d92 0x274c411881f105e 0x200604e8349097a)) (q (w 0x21244328bdf0fd9 0x22ec44189d50956 0x27b433981ab0a5e 0x27a440085a30dae) (w 0x1abc3458ba08fdb 0x1fb2400ca590d56 0x265a3f6c09d0fba 0x13542d188618a6a))))) (q (q (q (q (w 0x244a4afc16109f6 0x8217bc8c105ee 0x1f4442c841716e2 0x16cc3d087a7129a) (w 0x4ec25e83c91832 0xd9461689ba8b67 0xbdc46181e313aa 0x4ec04488c083c7)) (q (w 0x103404442f792be 0x201c3ec40898276 0x3214317824516a6 0x22443d85bd1586) (w 0x78c17b86d70d0e 0x22620685b312be 0x19dc29a85a3112d 0x13ec26a88230d92))) (q (q (w 0x224521840d03c7 0x5b2044c09d0fda 0x1f74044406980d2 0x11943534089813a) (w 0x1de03b843c813b 0x9162cf862f1605 0x270217bca4b0e15 0x2ee22d9c40304aa)) (q (w 0x19c28d47ed8276 0x13ec06e8b8c8a37 0x2c7442d480789aa 0x114c00680170026) (w 0x1b2451d86290c56 0xf542cf845290b7 0x2ddc0e683b910b6 0x225e04886c91132)))) (q (q (q (w 0x87413085c70765 0x169c199833908ae 0x1d94505816b09ae 0x1efc3e583010cbe) (w 0x182c3da870b0f42 0x19cc25e850116a2 0x15d42be885a8767 0x90c00484d28b4f)) (q (w 0x182c18083330ce2 0x225c62d83970b4e 0x13ec1c488990122 0x2ddc364868709aa) (w 0x207c079883e8b4f 0x340098668907f 0x19b41868aaf1786 0x46c14782b90666))) (q (q (w 0xe2444c89b70e36 0x1b2407184d509f6 0x3cc42a428f900e 0xa3c42dc8370cd3) (w 0x18ac44e428f900e 0x20fc47885d70a6a 0x16dc1c083270cee 0x13543038a2b1726)) (q (w 0x21c22dbc6c90d0e 0xecc2ba857d12a6 0x15e444d89df072e 0x17ec3438bc51132) (w 0x4ec3648389136e 0x135407b80e913fa 0x1b2427d85b701c6 0x206c2cf89528767))))))))) (q (q (q (q (q (q (q (q (w 0xecc40f87bb04f6 0x1a1c25e8899178a 0x254c63b43b38d92 0x20fc36485750afa) (w 0x18ac3f688368c57 0x13ec14785b70766 0x2f9a147c1770112 0xee46208a450e36)) (q (w 0x2ddc364868710ca 0xee61c088b88767 0xa6c4db82b90669 0x5fa10cc219148a) (w 0x2f6c147417f8d92 0xcba147c6c902ee 0x169c33680dd81ba 0x22cc1c484d509f6))) (q (q (w 0x169c21c89a48b4f 0x3cc09d86731082 0x22407184bd1042 0xa3c43b86c902ee) (w 0xa3e0bb86c917b6 0x10e62cf83a513f1 0x5144b089b90759 0x169e066857d073e)) (q (w 0x3722dbc07b0309 0x2a3c2ba860b0602 0x245c62d8629072e 0xe2444c8091112e) (w 0x13ec4178c730276 0x190c36480e309aa 0xa4458289de8123 0x1c6c08d8917051a)))) (q (q (q (w 0x1b2463983891132 0x46e0a287ac81bb 0x2f5c547886b0aea 0xee44c182190c62) (w 0x24406e83470cf6 0x22407189130ce6 0x2460bb828f0d92 0x3762de862f1585)) (q (w 0x31cc44c8bc5122e 0x2445ed86c90d0e 0xa3c364808902ee 0x1a2c15c888c8123) (w 0xe2444c86af16ce 0x20a210cc5610476 0x15d4547428f9512 0x2d4c167864a8773))) (q (q (w 0x188c33b85af0b62 0x1a1c36b8bc70416 0x1a1c11d86688c17 0x164408d8c768c57) (w 0x18ac20e85f90aea 0x8ec41f85a30c16 0x2f6414786730d0e 0x1076343823b15d6)) (q (w 0x1544338801709a5 0xa6c4dd871b0616 0x2b0c51f8631148a 0x20fc34385bd01ba) (w 0x1a1c11d84d509f6 0x2240bb8385083a 0x1bcc59b40918122 0xe242b087f90396))))) (q (q (q (q (w 0x30d20bbc2190db2 0x15643078c410b3e 0xbc400857f0e36 0x286407c813b10f6) (w 0x22455080910e4a 0x1daa017c6870ce6 0x5aa10cc3ad16a2 0x253c4a6870f119a)) (q (w 0x314a11dc76b0ede 0x2692017c089005e 0x1b24017441d8276 0x2245768c52805f) (w 0x93c2ac80168bf3 0x97406e8bd70fb6 0x1a1c5e2887b10fa 0x182e4c885ac849f))) (q (q (w 0x3e4048824f1541 0x2a8430a86c90112 0x13ec01788610112 0x2c429c402f89aa) (w 0x1c5c37f819100de 0x74401e8aab0dba 0x1ca45b78af303a6 0x1ed438587bf0eca)) (q (w 0x3342808b51060e 0x96425e8673073e 0x31342be8aa1034e 0x311409a80e901ee) (w 0x3e404888b7005e 0x261c411406f8112 0x31340178c450afa 0x1034037402f8112)))) (q (q (q (w 0x135427d8861005e 0x29cc2d88a92805f 0x314c40082f10c4e 0x2a842b086930bf2) (w 0xbc36b809110f6 0x78a037c08901f2 0x1bc0178091159a 0x2443ee80911486)) (q (w 0x31641498b72805f 0x2914599829a80df 0x85c10d83c48113 0x5c00683c08123) (w 0x2a5c47640b18026 0x2a5c46040cd91d2 0x74654d831a8323 0x59a097c305025e))) (q (q (w 0x2f6447d41d38a0a 0x15542b18c3e83c7 0x78e48681e2849f 0x13e2149c4ad0c95) (w 0xc161f486f90066 0xf1634387ef12d1 0x2062282c3671701 0x158c3dd42118422)) (q (w 0x11cc1da45398aaa 0x183e1e985c88bf3 0xa6a30ac5bd144d 0x158c62f462b859e) (w 0x8e437c46438aaa 0xdd43a446698b7a 0x16442ee436986d2 0x27222eec6870d9a)))))) (q (q (q (q (q (w 0x1b5c44446cd8222 0x1f9c1cb8b7510ce 0x59c385894f180e 0x1bce181802f0276) (w 0x165c48b83190e35 0xc6636487d913be 0x15dc2bd8c1b138d 0xc5414f83ae8df3)) (q (w 0x1be4423431586de 0x2b6439a824d0002 0x93609d80290ce6 0x1f6218cc31910d5) (w 0xe5c37983190caa 0x253c3e48c070fce 0x1c34385871513a2 0x218a379c30312b6))) (q (q (w 0xa8412646f9873e 0xcf419c87b7060e 0x1c543e4894d0ce6 0x59c385894f058a) (w 0x82c463424d8276 0x260412683970543 0x1dc43648997150e 0x2dd446081670e26)) (q (w 0x96437988bd118a 0xc62126c02f0276 0x253c60387e7072e 0xc0c386870b13a2) (w 0x93612682d88633 0x20aa0f1c1e311d9 0x84216cc02f16ea 0x2d4a108c36506e2)))) (q (q (q (w 0x206c1d2862f0a72 0x15d42be87d9151e 0x1a1c017882b103e 0x84451645398d92) (w 0x28ba108c6870d92 0x21bc3ac46f38ace 0xbc41588230422 0x93416c882f0a72)) (q (w 0x936577885c8423 0x114c00980170775 0x250a16cc3e907c6 0xed237fc06107ea) (w 0x4e46144729807e 0x1ede09c86fe8f5b 0x11d41f68007063d 0x18343038a7316b6))) (q (q (w 0x23d2178c2f118f6 0x114c1de431f8dc6 0xf7c1eb84cb0992 0x10fc27983fd0806) (w 0xefa229c529087a 0x132c2f28a39042e 0x13e4016842b0cd6 0x114e294845309e6)) (q (w 0x24c4497825105e1 0x20043138aed0a52 0xbc61a586d50ace 0x1bca371cb910935) (w 0x1ca23edc68717ae 0x1ca628085030af6 0x2a3a178c2f11719 0x3c442a47ef8b3e))))) (q (q (q (q (w 0x85c10d88948ff3 0x1fe43ed88018022 0x1fe6364890d09f6 0x2445a987db0c85) (w 0x2f5c53787f90416 0x190e364868701e2 0x1d8c62487270591 0xe5c4b3821910c6)) (q (w 0x1bfc37588550416 0x213c41d88490afa 0xb2609d802910a6 0x168237fc6f910d5) (w 0x22522d0c4470896 0xd2c37985f50022 0x16f45ce86790c62 0x1aac1c183c5121a))) (q (q (w 0x1c9e34386c90ace 0x1c9c3fb809105e1 0xe0c41386ff0b42 0xb242b386ab06ca) (w 0x1a1c364890d0c86 0x3c407184fb16ea 0xb2610880e701ea 0x29bc52c871b0dc5)) (q (w 0x1b24343888717ae 0x16e41b286f88707 0xbc3f388668b73 0x105426d46438606) (w 0x5ac4a385ab007e 0x1d8c3898a631356 0x16e447d857d0c86 0x212c1c18867026a)))) (q (q (q (w 0x3d4078802f0592 0x1d6a01fc21101ce 0x158c61a4135907a 0x1c945a985970b3e) (w 0x21ec365820b178e 0x1c0a164c8c70d0e 0xe5c5a883838f7e 0x217c2be88c70416)) (q (w 0x22f45ba88c10592 0x1402164c02f007e 0x1c1c08244c38986 0x3032082c0290dba) (w 0x168441344db898a 0x190e16488368b73 0xe5c40c837114e9 0x207c321820b05e2))) (q (q (w 0x38c5ba882f0a72 0x208c017882b0422 0x28c06042118592 0x117c23c80128183) (w 0xbc60a38b408593 0x2a8a29ccc151545 0x90c19946438606 0x1b8e26484f08d97)) (q (w 0x2af2086c10d0f2d 0x253461046ff8276 0x13243384707929e 0xa3414883a68e4b) (w 0x1f9e3148a8e8e4f 0x1ffa3f7c6290fdd 0x5c00680130782 0x201e386816a8ff3))))))) (q (q (q (q (q (q (w 0x2be236fc3030dbd 0x189427482d90d12 0x2bb43038b9d172a 0x13ac00386ca907f) (w 0xb54522808914ba 0x26b41948b5a89d7 0x1554003896916f2 0x2b8423d87bb0816)) (q (w 0x82c41f866d09d6 0x2d545c987ff15da 0x207c5bb842309f6 0x26b2194c663121a) (w 0x102c4b484f7000e 0x2b84071847b049e 0x19ac38584eb02ce 0x2bb4105817b0cda))) (q (q (w 0x2ddc27d8b550ffe 0x2d420bdc13b121a 0x1c2c105839711e6 0x4ec0bd806d02d6) (w 0xc9c27485d682f7 0x228c3038a2b0fe2 0x15544f144e98d0e 0x11ec205878f000e)) (q (w 0x13ac0b385e701c6 0x1c1c336866b0e16 0x1ffc576820b0c46 0x13ec0bd83b316aa) (w 0x4ec4868b770846 0x13a45c9417b8122 0xecc0bd83288767 0xca62c38bc682f7)))) (q (q (q (w 0x17ac11383cd0b91 0x15542b18916844f 0x30240038c248767 0xe5460343cd8816) (w 0x2d443858b6e872b 0x3c418c81668847 0xee45a843198276 0x4ec0b5870b0c5e)) (q (w 0x23021dcc8ad00da 0xe5c1dc831913d6 0xecc2b3884f13be 0x2bc4332838c8633) (w 0x181c57c8b8d138a 0x27e2c6809e871b 0x253c4a683f11661 0x5ac123870b0bce))) (q (q (w 0xece09d867312a2 0x11121dcc3870111 0x2fda274c48d0912 0xb8c1d6436986d2) (w 0xda61b4839d05c7 0x13cc0c284cb164d 0xeea275c52b180a 0x13ac27c814d0292)) (q (w 0x1da275cc050a56 0x1c1c1c140778a56 0xdd417383ae8707 0x43608e810c86eb) (w 0x2aaa295c13f1845 0x12642c24607807a 0x16ac20a84fe8933 0x1cda20acc1b1806))))) (q (q (q (q (w 0x117c2e845858ef2 0x1e12258c4b108c6 0xdc41d546638992 0x1e16262891e8d97) (w 0x1cdc370883d15f9 0x2bf4375481f8e66 0xa541dc4847907a 0xc9c13e42998532)) (q (w 0xdc453e43b984f2 0x1b41cb83b29093 0x22b441786230416 0x5ec36a802f03c6) (w 0x5ee36a838f0422 0x1c6c35585550af1 0x21c45378bd7148a 0x1c2c38386871136))) (q (q (w 0x20dc036813b02d6 0x2f5c044420b8422 0x1fdc35583810b72 0x82c4594381878a) (w 0xe0634383808417 0x82e0bd820b11e9 0x223c41783190701 0x13ec108820b03c6)) (q (w 0x2a8a0bdc17b005e 0x78e1b883af135e 0x8420bdc38f02f5 0x1b240bd420b871e) (w 0x61c03d843482f7 0x7fc0c4810d0316 0x5ee5ba817a80f7 0x42c177898d04ed)))) (q (q (q (w 0x80c0058093046a 0x2782005c343010a 0x17ac1e483610cc2 0x149433d4085844a) (w 0x8d62908a108217 0x20fa13bc6251625 0x92460e43198daa 0x193c3428a570687)) (q (w 0x253c07580fb0d32 0x29f410f86cb0ed6 0xc0c53f8b490606 0x3ae365876d12aa) (w 0x3ee48d86db1259 0x1b3c10fc1ab1231 0x21541cf80ea86c3 0xd2401488b310e2))) (q (q (w 0x1b3c14b86510fc6 0xa5e22e808e81d7 0xe062f18a5f0bc1 0x3fe1be80ff0dc9) (w 0x88e11183cb13b5 0xf2e45e802f117d 0xade2e982b715a1 0x11765c1802f0935)) (q (w 0x59a2dcc5570cc5 0x288a00fc16b003e 0x16aa173c2e706ee 0x1c2c3df816b0166) (w 0x5aa2d5c13b16a2 0x2cb419c801f0c0e 0x3143e487650e2a 0x1d2c2d5857b088a)))))) (q (q (q (q (q (w 0xddc1b582e515b2 0x19cc5d383ab075a 0xf45f842e58276 0x15ec00f816b018a) (w 0x1c3c4d58b2d0672 0x1dbc3b8894f16a2 0x19cc5d382e50ed6 0x15c46840c58276)) (q (w 0xdec50a42e58ab6 0xef41df8510888b 0x181e2be8a748b57 0xe522f9c02d0be5) (w 0x28445543958606 0x21432e8c188cc7 0x85c10d85e48cf7 0x16642c98c34842f))) (q (q (w 0x246048889a8d97 0x86e10d82150ba5 0x265a33dc0f90cf5 0x2ba442c46e58a52) (w 0x19ec4eb8aca8e97 0xddc3ad467b844a 0x42e1a4810a8fc7 0x20241fc6c91515)) (q (w 0x1baa429c30306e6 0x13c2430c0e901ee 0xf0424948658a52 0x1a3c03785e090df) (w 0x2f1c31186650d1a 0x1964281406f8da6 0x1a3439248898c9e 0x2e043ad83ac8e4b)))) (q (q (q (w 0x1b8607386e0911b 0xa44d98c07020d 0x12f43a58948912b 0x39c112812e8e97) (w 0x25044cf84d6912f 0x18dc5ca489d9342 0x15ec1f989429147 0x233620282769173)) (q (w 0x234633e83130695 0x27ba478c37314f9 0x243624882a98552 0x1bf62bd84890df9) (w 0xb6248bc46b1729 0x73c28a853d08f6 0x1204288491f898e 0x1040b544818bc2))) (q (q (w 0x2dac249404180c2 0x1b439c8962925f 0x15942ab800c8e73 0x100626584009263) (w 0xbb24a1c36d0685 0x1bac3a7813900ba 0xeac16387490516 0x2bdc0e5405d875e)) (q (w 0x190421f41398386 0x19062ab84f28387 0x1d3e265811309e5 0x254e2de8a771625) (w 0x257e18180f114fd 0xb8a4b1c6d316c9 0x2ea44ca8ad90736 0x1dcc38a895516da))))) (q (q (q (q (w 0x16a442f87c90f82 0x231445b85750b3a 0x271c5c08b5e85c7 0x63c24684890ece) (w 0x1f245a78ba90b5a 0x1c4c38a89550ee2 0x2cf430148b78e1a 0x1e9437386830d2a)) (q (w 0x26843eb848d0912 0xe6c1d6448d92aa 0x16b43e487731752 0x25545a78b81091a) (w 0x16b40c784e88737 0x1bac376839b0f82 0x4ac38481bb0262 0x1602095c8b7132a))) (q (q (w 0x113c2b841318c22 0xb74056418f888e 0x1ae0358880815b 0x22fa16ec83f1191) (w 0x232436482dd0416 0xb76292834a8417 0x25621cdc6770cf2 0x14fc5d6448d8b7a)) (q (w 0x14fe16d829a89d3 0x232410582010795 0x209c2848bfe8ae3 0xa3414a8b4705b6) (w 0x1b2433b820b0796 0x1f9c61a45819192 0x180e2b485590d96 0x2a84597821310bd)))) (q (q (q (w 0x16045a988c70c06 0xe5c364868710f6 0xf2c0858823117a 0x15c446088c90416) (w 0x1b241cd83ca8217 0xa8408588c90416 0x24cc034410b9192 0x54c2d5420b8922)) (q (w 0x22fa0a9c1cf02aa 0xaf429f42138de2 0xa861a9864d0c96 0x174c2ea84670be5) (w 0x194c54f439b8472 0x14fe52a8b7a8797 0xbda2b8c3070685 0x198450581370496))) (q (q (w 0xc944b542f78ca6 0xc3c07043258d5a 0x144c2a386708b03 0x19c2289c0d101aa) (w 0x13d42a0891f01b6 0x16f4263851309e6 0x151e3048b948a27 0x2aaa056c4830159)) (q (w 0x102a241c06500c2 0x28ca172c55b05ca 0x53c41245f387fe 0x131c28846038a4a) (w 0x287419e46098a3a 0x19363658bc68c23 0x18a631485990f31 0x3002060c0710181)))))))) (q (q (q (q (q (q (q (w 0x12f430e46cb8b7a 0x47608e8b148c3b 0x75c54680d10779 0x155c3a340d18c12) (w 0x1bc61ae862a8ddb 0xfaa384c5090d8d 0x20e23a3c03108d2 0x266a3ccc8b50692)) (q (w 0x9c413a85e50856 0x3d437047d78b7a 0xd4c157862a8dc3 0xd4e01183d2855f) (w 0x28a2315c4d113fd 0xaf419947e789a2 0x226a413c23d0ba6 0x227c10ac21517a2))) (q (q (w 0x22de2668a6c9103 0x1c9631787250025 0x247e08781210f2d 0x2566415802f1059) (w 0x259e454802f1155 0x9a63168aef04d1 0x26d24b4c2d90ba1 0x240c42a890f097a)) (q (w 0x25a4283899a9307 0x2e52283c5bd05b2 0x28c2236c46d08d2 0x1e44120498b85d6) (w 0xef41dd843a931b 0xb1c22c89c69323 0x2d3c1d783ab0d3a 0x161463442c79752)))) (q (q (q (w 0x1a3c5b9445987ee 0x31a419f45858cca 0x65c0f9468f867a 0x26762c88c62932b) (w 0x180a14bc2ab052d 0x19cc26d42ab8b2a 0x106e294841a89b7 0xbc2301c4c90dd9)) (q (w 0x101424042f18ce6 0xa8615782a08903 0x1bf222cc04508b1 0xf2444e43f387e6) (w 0x146e175851a8ddb 0x181a097c0e7025d 0x404111460786f2 0x50e07981428447))) (q (q (w 0x2642163cb4d058d 0x25ca12ec25d10fa 0x72a2f7c5f10bde 0x1bf61d08139056a) (w 0x22761c88bfd0271 0xca22a3c3d90a8d 0xba2194c6d30d1a 0x8dc532497386ee)) (q (w 0x29d24cfc5bd18ae 0xdcc181872d0eb6 0x135c01381030dd6 0x1f040a3813f1342) (w 0x12f42d4845b134a 0x40e5ab8264804f 0x9da0a3c37d12f1 0xefc0098a41080e))))) (q (q (q (q (w 0x13d4200846b0992 0x262213bc5bd09f2 0xd14509445b8222 0x2fdc3f183ac8e5b) (w 0x256c43087e39702 0x25e638a87730f5a 0x262603180f702d1 0x26b63698591178d)) (q (w 0x26b44d7c6650ffd 0x1bc4071867e935b 0x29ec5f5878f0c5a 0x163432586c10766) (w 0x2f1c31185750b62 0x21fc4d783290fe2 0x1b4c4538883135a 0xa3c49f432982c2))) (q (q (w 0xa3e25e81610652 0x3062194ca971209 0x3ec194462d897a 0x164403740fb8b46) (w 0x24b407d84ab10e6 0x232410089110ce6 0x22d45098799068a 0x1b421140fb913e)) (q (w 0x2a7c4914423873e 0x156c496467f897a 0x12f442c83f10cfe 0x1c2c4a6870d1342) (w 0x1b4368816b0652 0xe1407d88390276 0x156e31887b28653 0x58433c83290695)))) (q (q (q (w 0x3ee36880fb04b2 0x1b4407d80991071 0x3ee28c89108133 0x2442194c5270355) (w 0x2b3447b80990402 0x276c32f89e08133 0x1b06311892c8cff 0x1b4e04c891b173a)) (q (w 0x1d9419c826102d5 0x2d4449c870b0f6a 0x20e41cb86730276 0x188c29985750a7e) (w 0x194447b87f116aa 0x1b4c49185eb125a 0x21fe45a80991236 0x2b2a441c0070d89))) (q (q (w 0x1c5437d816904b6 0x3e449c86a90f6a 0xc0c33984bd0276 0x24fe205849284b7) (w 0x1d6a4d6c3eb000e 0x9921b7c92906de 0x293c3ab873d17ea 0x24a408086eb06de)) (q (w 0xfc4570436f91ca 0x264c2818247135f 0xc6c3a8894f129a 0x19cc25e813f01da) (w 0x23cc48d49938606 0x12f44c749b78132 0x26bc534498f8606 0xc5a4dcc9b7129a)))))) (q (q (q (q (q (w 0x24a44dc87511892 0x40437582470606 0x23941258249131e 0x9924dcc8c91326) (w 0x274439e83170a0a 0x1bac19d875f0ec2 0x2394494810106de 0x264c4dc898f0606)) (q (w 0x12f42af867310fe 0x232449689b70606 0x2ecc4d64265916a 0x266c31284670c6e) (w 0x248c5ce85bd171e 0x20e4132821d044a 0x232449689b704b6 0x26448d84d509f6))) (q (q (w 0xd1c5c9425b916a 0x2a4212dc25b04cb 0x16f41b7c2f90b42 0x12b43ff8b550c46) (w 0x205c32886770a6a 0x24e43da87150dfe 0x26dc12d88390276 0x246c26a84fb113e)) (q (w 0x96e33988b50132 0x5ac0dd80e90e51 0x19cc25e898902ce 0x96c49645058276) (w 0x1b3c311853e84b7 0x1a342cb86c28abf 0x1d1c11981388ec3 0x16f444e8b950ba6)))) (q (q (q (w 0x19441c9825a8273 0x8c403c423393ee 0x1e63f483d5123e 0x8cc085834500fd) (w 0x52c3ca407f84b6 0x26448d414b82a2 0x5463b9815e8133 0x2074482807f01f5)) (q (w 0x57e1e883b681f7 0x8ce03683c911b1 0x269a12dc9e709bd 0x21e21c9cb810686) (w 0x110c22084bf092a 0xbac0b58133019e 0x1e7c07987150792 0x3a4555871718de))) (q (q (w 0xea42f5806d01ee 0xe4c342830706a2 0x22fc050890b0eb6 0x9ac3b985bf0cf6) (w 0x3a42f5806d0e82 0x33e469886101ee 0x2184067836b0725 0x1d04135890b11a6)) (q (w 0x3dc07485eb00da 0x1b40b687151416 0x1c5455a40cf8e2a 0x7f42c5816a86a3) (w 0x38c079884d02ee 0x1c54067891106a2 0x284483806d04b2 0x33e2df867b117e))))) (q (q (q (q (w 0xa6444c83870349 0x7f448786d90dee 0xe24483856102ee 0x3cc45f884d0142) (w 0x16fc12c80e301f2 0x137a079c9110466 0x5de1e480cf0f56 0x17ac32e83c702bd)) (q (w 0x2adc2378043153e 0x1e2c3d587d508a2 0x3cc1e4890b019e 0x57e6378b868087) (w 0xf1c0d2c65d153d 0x1254175879c83fb 0x1140fe87430f36 0x2adc373846f02be))) (q (q (w 0x1e2c3d587d508a2 0x5dc02180cf0142 0x1b433d88bf01e6 0x17ac2df890b11a6) (w 0x1b455840438792 0x1d603a85a8819f 0x140a079c40308e1 0x5de3d7815f935e)) (q (w 0x1d943b982c50759 0xc1c34b8c1f0f6a 0x42c462833d0cb6 0x6420fec7b50eca) (w 0x7f41cb86cf0abe 0x19cc09d820f117a 0x1ed438a80411186 0x91c0bb89551342)))) (q (q (q (w 0x91c0af86730276 0x31d2020c6730276 0x2020afc2590696 0x8ea0bbc36b060e) (w 0x2c2419e41918276 0x7f6339894f129a 0x57a107c3e509f1 0x2a5a0afc8a1035e)) (q (w 0x2bca119c8c70db6 0x16f442f88bb0082 0x1fc43ff85910a5e 0x231c12c887b00de) (w 0x208c11988bd097a 0x21643da8765035e 0x208c11988bd097a 0x16c41e74041835e))) (q (q (w 0x2e4c3f8862315c2 0x1b6c43d83f100de 0x84c0af8041118e 0x118c2eb40418da2) (w 0xf644e7843704ea 0x2014588877082bf 0x230417082fb075a 0x34451e42138082)) (q (w 0x5443e440d1898e 0x1bf4235856a82a3 0x19ac26685d50ba2 0x8ee1bc847e8467) (w 0x290415c84631319 0xb9213ac99b172a 0x1494463829981ba 0x121c53d42c58502))))))) (q (q (q (q (q (w 0x1f042ba8c330b4a 0x26845aa86230abe 0xb144618a9f118e 0x9ec42f88bb10f6) (w 0x22fc29688bd097a 0x10446082810a4a 0x1f8433842c595aa 0x1f0460d42e581be)) (q (w 0x1efc638864a86a3 0xe5c10c8b5105c2 0x2d54311855f0aea 0x208c45f836b8d9e) (w 0xe1e46380411182 0xe5c4b782131141 0x188c2af864d05c6 0x230408586cf16aa))) (q (q (w 0xa0428e88bd0082 0x10bc46383870cca 0x42e16288231176 0x208a109c93d06a1) (w 0x104460853304e6 0x22fc2068981097a 0x106140810b0a46 0x10943bf846f07f1)) (q (w 0x42e0b18c6f0842 0x16b20b1c1150b6d 0x40a139c379058e 0x40e12487650e82) (w 0x92631185bd0701 0xa062a8855d1705 0xb162c3858d1705 0x1b0a163c5bd16b9)))) (q (q (q (w 0x13b419a42e38d1a 0x504082435194c2 0x29fc0408025027a 0x961cf830311e2) (w 0x4160e6814d066d 0x66409ec59f12b9 0x4140fd89bf03ea 0x224c6194141812e)) (q (w 0x13241aa80e0839b 0x28c4ae829b0f1a 0x224c0f680a7014a 0x180c1ac829a81c3) (w 0x29c0f580a512ba 0x7ae04b80951126 0x7cc09ec5b90279 0x6f407081eb03db))) (q (q (w 0x6cc0fd80950126 0x163c4ae40e1812e 0x16544ae41b38b12 0x30cc07041bd8b36) (w 0x1212070c0951126 0x2a44ae40b7816e 0x1212054c557036a 0x14c31a82df0176)) (q (w 0x4c0ef805380aa 0x29405486cd0f1a 0x25c04980e103f6 0x13405b40558332) (w 0x16423a80c6816f 0xb5416d82cf016e 0x664009805503ea 0x2a436681c50f1a))))) (q (q (q (q (w 0x384049809703f6 0x155c5624055814a 0x25c09e805480b3 0x30cc2cf81f280ab) (w 0x224c02a829b032e 0x1644ae80a7012a 0x15604b81fb01c2 0x6c404b81fb03d9)) (q (w 0x154088878d0146 0x2544498c330126 0x166339841c80ab 0x6f448485750fd9) (w 0x23f404b81b31226 0x504418405580aa 0x1602054c09300aa 0xa6c3c685450212))) (q (q (w 0x29405181e512ba 0x25c04a8893014e 0x24c02a8831020a 0x1540e680a880ab) (w 0x6fc5064055812a 0x1e34348819b061e 0x294051895d0536 0x25c04a8893014e)) (q (w 0x1e32052c0550126 0x65414d895d00a6 0x7cc4ca81f50332 0x2540fd8893014a) (w 0x30cc02a8093012e 0x27ca029c893012a 0xc242b840558692 0x51432c8bb68127)))) (q (q (w 0x212c2be8aff0ce6 0x1fc482409590ce 0x48c4ba40979222 0x29e31d8bf2814b) (w 0x2092054c62312a5 0xa3431040b78b26 0x174c1f1861e8177 0x38612085bd1336)) (w 0x24ec2e982bd119d 0x20b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1396277518532935699),(2,1805979735667294212),(5,6678482549341814923397),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,153933305790469),(16,761166618121920597),(18,309520676232346949785420529688),(19,2535593386345843464262454820225052),(20,67),(21,68915560935102388437680265),(23,16979255381),(26,8449626715836416032917),(28,972895731106242695),(31,9334863232798682423321),(32,1474612),(33,64681257979041852273532953),(41,8412431456273702166628),(42,6235715655576511996049),(44,436900846740586521),(46,3568500365629886830936668127471297031057850372),(52,1261048029516038161),(53,257522056758420685344832036881),(55,1085491220153966754),(58,7139670653093377691281150787502084),(59,7859249834636969451655),(60,4868276012389459831964729418703005),(61,72543519129685479379902609),(62,972890232943943813),(63,138546787311701),(64,531458844917121046),(66,30528992889953937791459348),(68,77380587498728999716487330),(69,13356032097),(72,163),(73,32038969419713175794016260),(74,524934334982823168692584087605),(75,138552828133500),(76,16912449632),(78,9445872513899808006341),(79,16980385999),(80,8412530502476195242009),(82,7969952822025367298181),(83,72846599206897212504547496),(84,1974501),(85,131401304367238),(86,131402243891334),(88,124809201172684),(91,120411020517526),(93,1135037413527748783),(96,62870046294220767264604295),(98,309517049934625056153189687313),(102,1153031462212763720),(103,3579091728799551922196),(104,564567761267083848147019251844),(105,9445818464105129156777),(108,75566313316602463133253778),(110,1876175),(111,117661972979867),(112,623994323798576687746836136068),(117,9482761462708236943513),(121,972891882211385479),(125,138550613057660),(127,37783433354946639397535773),(129,130870573873286855807803428),(130,69219341880469543971930260),(131,207993875794555023565875363844),(133,446467747108714165756422667960787782508550),(134,1080981018826154118),(141,35667038344320649416744991),(142,7969952822022145908869),(143,1080948033208352820),(149,2535563673064374704558032568967193),(151,391842307055493139),(152,9445818445962918887597),(154,262463237929012187275601289222),(156,343044507341396075581234760853589404655764),(161,391859898771775510),(163,11363757328498918924313),(165,9298127371192272715900),(168,194067963387921),(169,8191327264454925869188),(172,117658348617879),(174,123707407400984),(175,69218973089725800596840617),(177,65287897924442826694860933),(186,15368822853),(187,563014828768583702),(188,14496997529),(189,9335079439123485098071),(191,9335083947669975376034),(192,1531279404482338889),(193,55616823422433217687486599),(196,7969822189595405721735),(198,118211258949768),(199,1135030266232430748),(200,176477454934023),(207,118761685926095),(208,972894631594926228),(209,549711270910478348705445650567),(210,1531279405287645257),(213,1843416),(215,1843353),(220,270242367599198216),(221,1261048030589820950),(225,77682376308355324911845512),(227,66498484090639526938230929),(231,8191327264454925795460),(232,1955580071587468197908),(233,3468379737509561810964),(235,122060220833927),(236,62870636590030026458628232),(240,16175079640),(241,3726481021160592318493),(254,1860034479557951510),(256,1843415),(261,436889297707237393),(262,6937081795588855153418335517597778),(263,8117540287063461625989),(264,139100301754455),(265,4612140935321771155529),(266,16980418723),(267,1622179),(268,423386197889777689),(269,15839568035),(271,16107896928),(273,25692699261630871540932613),(275,13134536697924534214661),(277,11363649242107861958661),(278,815249950523097250),(279,8265145769249180598430),(281,2810205630885703220458817229862172839292149908),(282,16980386007),(285,563003285104361501),(288,810742502202318980),(289,1026915284316102788),(290,932355637073141905),(292,132506520502440),(294,8855193846989065691166),(295,9335047913926496157736),(299,1630375),(301,235850948968468),(302,69218973071693807485075592),(305,138551150149788),(306,16174719129),(307,75566682269498885455364246),(308,732933046185504256289761730598),(309,10920940921525658525704),(313,7708187255893969360900892949757981),(314,41875550212574576668782833323157553305),(315,41875489365342743288519534220527435908),(317,53332153090079),(320,9335065932723589333078),(321,1139527816062607517),(324,130857253396681),(325,1769972931565568044),(327,596755108392360897448134639641),(329,9445818464104860745873),(331,1207024624592855044),(332,132506520830152),(333,102266259734690),(336,9445818447611515347106),(338,1711543788650332205),(339,1974371),(340,436893148346916881),(341,120410952949913),(343,105016045478050),(347,8707894651362471116941),(349,562997787881807897),(353,131951865339965),(354,1013432526067826774),(355,132506520559789),(356,1076480171736342663),(358,1153054011597119655),(360,594274089346039146732810502280),(363,17181253785),(364,1031444175731146949),(366,977399329055998120),(369,140752388317374),(370,9224389968032534266011),(371,4612154417530397818888),(372,175925887344657),(376,1396163716596441095),(378,837766848812695697),(379,45632484220935),(380,77380144857950866581479569),(383,5213203259137621209263462988292265),(386,8449626720235536687237),(392,102266662445202),(394,1441321209106374676),(396,1139543212245557345),(398,18135842874291025357209612),(399,1080989268317118505),(402,3210116314928714555412),(404,1843413),(406,972895731106103431),(408,8892348559309915103394),(412,170428463366166),(416,238057085517846),(417,262463237744544753136515039236),(423,1270082716897075218),(424,69219010019235597269770404),(425,11953868503918762827785),(427,17181630665),(431,125909249663140),(432,17248747616),(436,1819630178432000029),(437,132497661419545),(439,348491019297558254292281344913932467585169),(442,175924880678941),(447,851279847053607069),(448,130857051734184),(449,6510272543),(450,15100977305),(453,170430141210655),(454,9445872508951536042152),(455,17181614233),(456,138554573168781),(457,4505153442040000761239065968019357292852035588),(458,3210012724991264759828),(461,76171182104325590422462597),(464,98967322140813),(472,124259243991208),(473,1071904544230940680),(474,2878016373705731522564),(475,32039670540121858879045636),(476,6973684508163130572936),(477,887298196832829572),(478,896305396087570564),(479,950348591616016516),(480,124804368744580),(482,140754468700333),(485,1531289301026512969),(486,37887338825617033654401516684835102886),(489,11953868503918762827780),(490,6678505075586893078685),(493,8892303531561723240583),(501,954875284611965060),(502,1026932878649892996),(503,1026937276964839556),(505,436896997912944662),(507,1468216364308684806),(509,972895731106570441),(512,972894630655205523),(517,963883583378350214),(522,65803926046316848081207778224298442761),(525,1031441426616492230),(526,4353868502242194767897),(529,3468379739159903068185),(538,8855153311844110745732),(540,137452846440607),(546,11363757328498919055401),(548,549697972062271710891632468118),(550,141302546006116),(553,990909029970157716),(556,2878016373708751700007),(557,990910679572783251),(558,9335034403677772824780),(566,15369609357),(576,1017932277471658191),(577,14647043593583743614985),(581,34088081997846),(582,139103590260905),(583,4624854909797813294788254985568404),(585,124258102870150),(588,972891332455571592),(589,981901280825409620),(590,9335183037306198368418),(593,193520556646417),(594,77380144799411770892746909),(595,1153060607727730850),(597,531471488830922777),(600,72543998803600184572494024),(603,1080987069898621072),(604,391859901389053977),(609,12618104422856517148694),(617,981902380739747986),(621,188022797295635),(622,15369175064),(628,1126025815756857522),(629,544758000001782588701643317396),(638,116011765661830),(639,1540282755446259734),(642,103373488190629070101618713),(643,567042432309113992829350510724),(645,1080956274444804105),(647,1261037034399662085),(649,567042734651289897722386210948),(652,14429888665),(653,279245718563242001),(655,118211795476633),(661,1787976885251268612),(664,633901773896662856317873365173),(668,30527664611779644701933609),(669,972895731106521238),(671,140753461821537),(675,132506520756425),(676,8449626694393858932872),(677,3210102804130436554759),(678,139104395690157),(685,138004749713570),(687,16174792801),(694,8818561598410118725766),(695,1135030266232471708),(697,7859218307238809895077),(700,131956026753228),(703,16980476092),(705,972888033718837257),(706,138000253395106),(709,963857187447447575),(720,1008928926440464542),(723,436896998315393055),(725,67103352950414751847989380),(729,125907571695751),(732,120410818732189),(737,132506252026009),(742,123156644495384),(743,1153060607123431581),(750,1139534415548137631),(756,1153052361390342310),(759,1878100008579719250),(761,120411020517577),(762,102266125492391),(763,37783433323421443952287804),(764,3505205672211856277508),(770,594278926672802243065335120008),(771,4612122915424159653917),(772,122060220833990),(773,20871651408),(775,59157217570662396649681322259616399364),(776,93700975464149380839653398),(778,125908377215140),(780,101716705206406),(781,1135039063399366860),(782,4353868498393769435161),(783,1135039063399170220),(788,139104395911375),(789,1017935026518900883),(790,12544240881519320178708),(800,8080646798916378140820),(801,1387164214594281513),(808,2105468),(810,23624147041),(817,68916667739741308687400985),(820,125908376952965),(829,3726625148993387438105),(831,257522056684620191652699734036),(839,93702598237101348761026566),(843,1711436586065633325),(845,32038969473756369778688004),(852,3468379744108309430294),(854,10330568534579856220180),(857,14429790361),(860,170975736021012),(864,16913391740),(866,623994323798635252136325742724),(869,125908511170695),(873,16913309820),(878,1751936540138848260),(879,29139004497942),(880,14499438108649850052614),(881,990912329042010308),(882,16980287689),(883,1531279404750774345),(884,1751958533056086060),(885,1823994134176776196),(886,15385052987366054633508),(887,7748447747163028619411),(888,860284847150874779),(889,77380587633854580723564701),(890,972891882211819653),(892,391846156487090201),(893,3547445),(895,1261055727171215377),(897,193520556761119),(898,623989487689483388551901184148),(899,227055661408287),(900,9224444012877531635902),(903,3449113),(905,3514649),(906,3547417),(909,16980222140),(910,3416349),(911,25692699239116720285319180),(912,3514653),(913,3547421),(914,8818561597860631429255),(915,12819210398),(916,56826890384325049247278468474989518852),(918,15100977321),(920,15302328420),(922,3252519),(924,30528070408617471045214230),(925,1878069769795043388),(926,3481897),(927,132504440135849),(930,14794766178158820032578),(932,1819512527466643500),(933,3210116313280722411545),(935,990910679572979859),(937,37782916814587380084842556),(938,1391681010038964244),(941,222108462866476),(942,8818561598410118725765),(944,140752186753183),(946,3547447),(947,14942340130748496445506),(948,756685010740740136),(953,3547457),(954,3318085),(956,3318087),(958,3837202016899514548232),(960,257517825333530544712202788872),(962,12618104422856248205331),(963,3481929),(964,1031448573240516772),(967,981897982156275784),(968,7969930299079092543621),(969,1540278906820042759),(970,1134987379439861884),(971,131951194325124),(972,1135008819244761112),(977,270242367599198228),(978,14610298737421724516418),(980,5132016674573996467982646822371460),(982,1261055727171215367),(985,138000387637410),(987,423386198627786759),(988,963850593599782998),(989,981897982155882520),(990,16040845528),(994,17248813152),(995,1008886589873487968),(998,15385071003414905397316),(999,141302211068070),(1000,3481957),(1003,1031434828002959497),(1004,16980361406),(1005,9445872493553876459677),(1006,16980025513),(1007,15237573619715274326075),(1008,12081062043),(1009,14906410432164667015209),(1010,2629913),(1011,1017933924859789459),(1012,6789217066326523355284),(1013,130856783405215),(1015,139104395845791),(1016,1974488),(1019,77380587633869427754893516),(1020,132505782567116),(1021,725166961448943632),(1022,725163654659670032),(1023,1974498),(1024,14362935459),(1027,228700096479240),(1028,140753663525040),(1029,900799093062967305),(1031,1261048029516054545),(1038,14295670937),(1039,730469250679269274514310184966),(1043,8449626698792509481108),(1050,959366236768223379),(1054,14942159953224739758086),(1055,16980304085),(1057,98966516506685),(1058,8449626707038980866180),(1059,1002816059322052934992117514246),(1060,279252317310844957),(1065,563014828768534550),(1068,1540278906820018201),(1069,1080949682677129237),(1072,14942245541958624911366),(1073,391847256468660249),(1074,990909030104375492),(1079,891805094995083396),(1082,981897982156251301),(1086,125907571646597),(1088,15369265276),(1089,623994323798635252136325742727),(1090,15100879001),(1092,1540298698364862486),(1094,14906410421716085211177),(1096,972888025867018309),(1098,6287762404088583221878367870566404),(1099,3726634145196720463891),(1100,1153060607526084765),(1105,1157557611426259140),(1106,1265559329550417945),(1115,1139534965237276850),(1116,29319661214948087363190792),(1125,8117288054694178029629),(1126,132506520838351),(1128,118758531334197),(1130,382843353399738388),(1131,175930249560117),(1132,382843353399721992),(1133,1391660119317979161),(1134,382843353668198408),(1135,16174719145),(1137,1157543316030038182),(1139,7859209291242790887558),(1144,562984041838952484),(1145,16174030943),(1152,1261055726097432584),(1158,436889300056219665),(1163,125908914118852),(1167,1080963426908545158),(1171,102266997989525),(1173,37783433354955437638303817),(1175,124258102870167),(1176,995412629462950021),(1177,18858385488),(1178,871612554321473695149762191442),(1179,986407079945396372),(1180,12618104422856248696854),(1182,1878069770868924493),(1183,8338892204900095426694),(1184,3416421),(1185,20771337532983820851159295846537904132),(1186,3579060201952221798408),(1187,12618009843414641926169),(1188,1387155418501259289),(1189,2056430),(1190,3383639),(1191,3383607),(1192,279244069295800328),(1193,1949925),(1194,3416445),(1195,3121505),(1196,1139528367697231896),(1197,153937466564628),(1198,1026940575633997924),(1199,279256165802811417),(1200,1540282755446104086),(1201,132506252345520),(1202,1396180759832076310),(1203,1139528367697362984),(1204,8707894651365021622478),(1205,186922815889428),(1206,972895731106177177),(1207,1153054011731583152),(1208,14430150840),(1209,175930249420817),(1211,7969952822025367494789),(1212,8782592875430738974736639282454553),(1213,1387154318519672857),(1214,16980476124),(1215,14496997545),(1217,8855401042259544023090),(1218,119303454654488),(1219,423386199433322527),(1221,1441220602986995729),(1224,65289410579971019784634500),(1227,2072792),(1228,123159798841440),(1229,15369535652),(1230,122609238007904),(1231,8449563658843288051844),(1232,3416405),(1233,1396180759026589721),(1234,4353868502242194767894),(1236,124259243991206),(1237,3514721),(1240,3449173),(1241,170430141284371),(1242,382851051860410397),(1246,16175079608),(1248,15369552038),(1249,7969952819276588228756),(1251,262470492037476332793191841836),(1253,65288783476248604302254213),(1254,46734747541533),(1255,972890232944377992),(1256,3416373),(1262,3136315825087020564500),(1266,436895898468384788),(1267,3514709),(1268,2072760),(1269,17181352105),(1271,175925887311889),(1272,126034243319974085320417305),(1274,14295695513),(1275,47834460495897),(1277,4612235486722340921369),(1279,1017935026519163058),(1280,13490389145),(1281,1135039063399170237),(1282,562996686692458516),(1283,270245118056062996),(1284,65289410566464070132859025),(1285,153934379556871),(1287,270243467983314966),(1289,1843384),(1291,954864831465685016),(1294,137454927200319),(1295,25568985148),(1296,65288783422205409042309253),(1298,208923115102268),(1302,169328817643540),(1305,120411020517574),(1306,7221260807318735326679160785797124),(1307,13288988838),(1308,15167725703),(1309,140754468847838),(1310,68916741670855888258367620),(1311,1139536614974202029),(1312,9298240002969432588484),(1313,16979927193),(1314,1139514621721690274),(1316,4353868494543129985046),(1318,76171182104325592368906373),(1320,12349276184),(1321,1139536614974398628),(1322,140753462124734),(1323,1396180759832076326),(1325,1157556511042060466),(1326,95668787273862),(1329,3514711),(1331,1387177408264028196),(1332,1540282755446382662),(1333,563009333559427132),(1336,107598124629397786098835497),(1337,1139543212849496240),(1338,53332622688316),(1340,169333179719700),(1341,1153054011731607725),(1342,279256165802983460),(1343,279256165802983444),(1345,1004356049056612374),(1346,382851049981132820),(1349,17181630677),(1350,122060220833942),(1352,77380550699847784177729740),(1354,1080943081916342345),(1355,17181712597),(1356,3121433),(1357,169876224393236),(1358,131951999246359),(1359,1531279404348096585),(1361,11363649245956354228265),(1362,69219341839917903522734100),(1363,186925231808532),(1364,68725181423641),(1365,1787965337157812228),(1366,1787965337627713540),(1369,77380550699847784177467564),(1371,99135643779503741924089881),(1372,2531609),(1375,1017933926738911410),(1377,1949922),(1379,3210102802481169088534),(1381,1387155418031357977),(1383,972891882211311751),(1384,8707894651362471149736),(1385,125908511432872),(1387,169876224376840),(1389,828761849185280148),(1390,279249566853939220),(1391,2695449),(1392,16174858406),(1393,1950091627557437476),(1394,129757741818061),(1395,756683907134595081),(1398,16980517080),(1399,131951059410985),(1402,16174997705),(1404,9445872513900143747292),(1405,140754468847806),(1408,14295834808),(1411,6494006103054195196039),(1414,14295572633),(1415,132505044328614),(1417,15973785798),(1420,1391626030229389320),(1421,14020088513049668460604),(1423,9298185943824139460677),(1424,76473007717332334281031812),(1425,14430052536),(1426,137453853073567),(1428,1080973868241920017),(1431,382840055267532820),(1434,972895731106496671),(1436,7969822190145161560199),(1437,8117540287063797440645),(1441,122057536118943),(1442,122060220833993),(1444,208924121587772),(1445,4624934147632914851794182187778205),(1447,25502392379),(1448,1860038328989499417),(1449,77380587633858430155210914),(1450,16175054945),(1452,132505581248678),(1456,1080985420899664029),(1457,1135029716073283614),(1460,1031448572972146821),(1465,1017915781911224482),(1468,139104395952316),(1469,15973761121),(1471,8744729581171271827592),(1472,1819512527466668073),(1473,981902380337037398),(1474,1585320400987488287),(1477,1004420928631373854),(1478,16980517048),(1481,1974456),(1482,15839568068),(1484,977399327914262568),(1485,12544240880419002884121),(1486,15973785697),(1487,118211460276420),(1489,15237542077474378661910),(1490,1531279404348022804),(1491,531478088451285014),(1492,208928685137965),(1493,132503232118936),(1494,137454323122354),(1495,7969952817077363474565),(1496,990910679573217413),(1497,17181515929),(1501,132506319446217),(1502,563017030140936221),(1503,9335137994716143583432),(1504,810742502202318983),(1505,15168299209),(1507,140754267545822),(1508,1387155418031472669),(1509,107598235323386772274618404),(1510,119311306506264),(1511,972895730502500488),(1514,119302783664152),(1515,140754468331679),(1517,17181352089),(1518,141301472264276),(1520,131955958644760),(1521,972895731106570390),(1522,19948973304261589440970756),(1524,846776247694598292),(1527,9445872508952139899081),(1529,8707894651362471190696),(1532,99135754568063921825587268),(1533,11363649242107862130708),(1535,1071965575448985769),(1536,124259243729031),(1537,119687567288493311217205314),(1538,990909029500002437),(1539,1396163717401845785),(1543,549711271242537766876087525511),(1544,95668787273879),(1545,262470492037476332793527484460),(1547,846776246755106969),(1548,12544240880419607224340),(1549,193520556679241),(1551,32038674249289998237229062),(1555,1010191111911895880212456988738),(1557,59847953106111429574983815),(1561,105014904504479),(1564,1135026966690889852),(1565,1085493419445690537),(1567,981897982156013608),(1571,208915598770229),(1573,756690507694317608),(1578,76472823227379098217324640),(1579,125907236200617),(1580,1085469776657326242),(1583,981897982155915292),(1584,77380587633858429484122274),(1586,1387164214124494893),(1590,1139548706112372898),(1591,15089819494548301324294),(1596,529900603873446858035872211110),(1602,1851567),(1603,828761848983879828),(1607,15033892960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1562894 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2da419582771729 0x19f42de861507ba 0x1024497832c8213 0x4f6036877c8247) (w 0x2be20a0c311116d 0x656246849d177e 0x2b420cbcbbf0719 0x187c1f585d3047e)) (q (w 0x95420584471482 0xe042f185e1051a 0xbfc4cf419b8b7a 0x5a0d8c5bd18ae) (w 0xfa448b41b38fce 0x6d62de8305149a 0x6f62cb867505c5 0x6fe34684d11759))) (q (q (w 0x240a0e2c61f15a1 0x73641b892d1552 0x320efc523179d 0x3436241e587ce) (w 0x7b6017890683d7 0x28da0f9c69109d1 0x31bc613427784a2 0x19645de8106857b)) (q (w 0x269400f81671272 0x25343c287c90e2a 0x9ca16fc5a90f7e 0x25543b882e38f92) (w 0x240c580817a85ff 0x14b403d4305805e 0x306c287807480f7 0x20dc036812f0f5a)))) (q (q (q (w 0x2054381887100f6 0x1c4c4d5876d13de 0xdcc18b875913a2 0x24b4459892511c2) (w 0x1f440d28bca80eb 0x1ee3ac89e70eae 0x102097cad717f5 0x197433f41a58142)) (q (w 0x19ac29d4085810a 0x23b429189988613 0x1ffc3118a54865b 0x297405d8648866f) (w 0x9bc4b740bb8c32 0x89404243558bce 0x126a042c3c90bd6 0x23aa1acc5590ad2))) (q (q (w 0x2ec21c0c8f70422 0x2aa40d243879262 0x21842078392834b 0x2d3c5d480f701d2) (w 0x12f4014832509ae 0x26841fa802f00fe 0x1c4439e870d12aa 0x223203fc7130ee2)) (q (w 0xa460d8ba90ece 0xfac4224325969e 0x1f7c22287488713 0x1f543e586fb0206) (w 0x8942f583031796 0x50600481408207 0x9ca1c6c6d5032d 0x44c19942738af6))))) (q (q (q (q (w 0x49c1a54393861a 0xefa1d4cc0509f2 0x1c60c2816300e2 0x13c20b1c5770985) (w 0x1fa21e3c4c70a3a 0xd421e7c125190e 0x174c4cd83e31406 0xbbc63c43518b7a)) (q (w 0x161412882770872 0xf3c09282310fd2 0x252c36342ef8122 0xbbe1a282ee87a3) (w 0xf9617d87271565 0x83a1f3c3871479 0x172107c00d1262 0xc5c5a483af053e))) (q (q (w 0x27444aa87130ed6 0x39c3af8763129e 0x1a6214fc37301ea 0x1c2c4aa894d1112) (w 0xf4022816b0e1a 0xe6414f833f17ca 0xa41b98863073a 0x39c181813b0ce6)) (q (w 0x157c496429f81ea 0xa7c431839707f3 0x584189803f04b2 0x18bc2cf83d0881f) (w 0x72c0ea81c887a3 0x24b204dc5650136 0x26c61c859f16aa 0x2442dc83f91866)))) (q (q (q (w 0x72c1c188728397 0x25c071840f06ca 0x96414f885709f6 0x584189803f01e2) (w 0x11542dc8c388397 0x15dc4bd876710ae 0x1140e988590af6 0xa2c1e887330d1e)) (q (w 0x24a404b88730eb6 0xfc27d82590052 0x1c344e881610626 0x19cc19f8707129a) (w 0xe641ce83970606 0x59c385894f180e 0x1dc418a8a790276 0x59c386871313a2))) (q (q (w 0xbb20e5c13b0396 0x1ba42d6874d1652 0xe641ce87150f92 0x249438987710756) (w 0x74e4bf82590a52 0x26844b587a31206 0x75609d81670e1a 0x1fa4197866d1909)) (q (w 0x240c42a8345024a 0x2e4c0ea836506f2 0x1c344d0896b068a 0x21520eac13b02ce) (w 0x20540d6852905de 0x1e8c151890310e2 0x25ac0ea837705d2 0x1c744d087070ee2)))))) (q (q (q (q (q (w 0x59c386870b0e26 0x2e4c4bf813b09f6 0x1dc415241d5868a 0xddc386871312aa) (w 0x1a744ab8c1a8517 0x5ac24187a50c02 0xddc14280e50516 0x25cc3f2880e853f)) (q (w 0x205417788708547 0xa7c42a82a30706 0xa429488f507e6 0x2e9c5c9897f09f6) (w 0x1041a2813b0ce6 0x15d45a180788547 0x50c013885b10e2 0xa8c48185350c3a))) (q (q (w 0x13ec2d180910052 0x25fc09d81610ce6 0xa1402083451726 0x5de1cc817680f3) (w 0x21c42ba8b430fd1 0x18740a1802710b6 0x19cc01485291206 0x38c4bf813b02c2)) (q (w 0x50e1a28b93124a 0x161436383f11505 0x8c43188277074a 0xd1404883cf0fd2) (w 0x74c02e42318276 0x5dc12c8029075e 0x17649286730276 0x26ac555841502d5)))) (q (q (q (w 0x1dc40c8894d0e1e 0x39402e876b0ede 0x4ec014837901de 0x8c4438405d924a) (w 0x23d402e838310aa 0x38c03c81430a6a 0x58427d85a303aa 0x1041a28b9312fe)) (q (w 0x1c1c3df8b8480bb 0x2e4c02e892c80f3 0x72c02087dd068a 0x170457187aa80bb) (w 0x1eec62c81308287 0x165c2cf83a31866 0xe0c5aa855f1036 0x168c0488535106e))) (q (q (w 0x20dc3f884d509f6 0x10d40c3413185ae 0x38c59c8a2103a7 0xdcc4c18a0503f2) (w 0x13544bf80410606 0x50c3a941d58692 0x119448b4143953e 0x16f409c839b0d8a)) (q (w 0x7e407181431242 0xc0c1b98983140a 0xd2426a86930626 0x4e60ea853311ea) (w 0x50e2de839b0361 0x45c02a81830f2d 0xd2442a87fd0016 0x6a2005c81510e2))))) (q (q (q (q (w 0x4fc295834f01fa 0x104c3a285030e32 0x1a642bd85771806 0xde42d485ad1836) (w 0x25343e184a30016 0x279c4d887230fe6 0x248454f87ab0f42 0x23d409c80410286)) (q (w 0xd2443881d50a66 0x249441b827b0042 0x135425e81310d9e 0x1a4c33984fb0052) (w 0x20dc58689028017 0x1eec62c896e8043 0x1562cb859f0746 0x15440d86070049))) (q (q (w 0xd241cb804106e6 0x2e4c5aa855f13d6 0x2c01086cf0c46 0x1fc2005c6730122) (w 0x156005802597aa 0x1e6457682111799 0xd14415825900aa 0x3f641f882c80ab)) (q (w 0x20da08bc59d02a5 0x20ba02ac34900aa 0xd2441580550652 0x4c617281f680ab) (w 0x8602a8b930041 0x1561a2838502b9 0x4e641685c3121d 0x15d42c889871035)))) (q (q (q (w 0x244442883700de 0x4e401080550082 0x1be1a48b9280ab 0x2c02ac0550b99) (w 0x4e4037890e8273 0x1bc521809680df 0x20b2037c02109aa 0x1bc4ac88390016)) (q (w 0x2e02a802109aa 0x2c28c834514a1 0x1be100800a80ab 0x287a09cc7730755) (w 0x4fe02a804106e6 0x20dc0a9caf51051 0xf0c5ca8831153e 0x196409c87ab09ae))) (q (q (w 0x4fc62386990bf6 0x2c02a804106e6 0x157c41b40218042 0x1bc4178021072e) (w 0x22dc1ad87d88043 0x2b944be40558b26 0xc3c5d6406f8c26 0xd543dd41398d16)) (q (w 0x2d5431485090b26 0x2e3436a8aed0c46 0x20e411a882f106e 0x2c359800b0042) (w 0x860f688fa8017 0x255439d81750d39 0x164408d881a827f 0x188c33286bf0aea))))))) (q (q (q (q (q (q (w 0x261441686730ffe 0x20ac36d81e10a42 0x1374418882f0652 0x24c19c411b906e) (w 0x219a0aec029067a 0x24620c1c02f02f6 0x46c0d78397066e 0x303c0d189c08363)) (q (w 0x6bc3e281b08347 0x1fc448c41b18236 0x24fc233888283ab 0xa6406e899b0ba6) (w 0xc5c489821d0b7a 0x241c01788ad1546 0x244a0f0c30311f6 0x1ffc05485bb0206))) (q (q (w 0x253c4d986eb1232 0x88c2a581e10ea2 0x22b448a80290606 0xbc04c84bd0ce6) (w 0x323a081c8fb120e 0x40c0f0c041068e 0x40c1b981e08207 0x241c47d802f0132)) (q (w 0x149429989850a5a 0x2c0d8811b03aa 0x9d2081c11b035e 0x250a08dc5bd02f2) (w 0xc5c0d7c02906f6 0x7861ee811a8363 0x2f020f6c2910621 0x290449f81790c2e)))) (q (q (q (w 0x16f406e8b951336 0x88e28c80408423 0xb44064861717e5 0x8d611e87888463) (w 0x63433581730a29 0x9d629283b107fe 0xff458780770175 0x141a03bc625092e)) (q (w 0xa4418887250896 0x10142cd86088177 0x426294810884ef 0x91213dc4c90c81) (w 0x18bc1f3424587fa 0xa16336866f1586 0xa8e367862305f1 0x40c01488f3004d))) (q (q (w 0x29ec61942a58ce6 0x121c36786230abe 0x206c152837914d6 0x20cc08180910706) (w 0xe0c0f3881a85af 0x49453a8365091e 0x40c2ba83970b7e 0xde453a42e98016)) (q (w 0x15d41cb82e91032 0x2d542af834b0cda 0xb5c4158b930ffe 0xb5e41b800b0206) (w 0x168403c84871521 0x2d542af81dd1036 0x1a4c2d186cf0c46 0xb5c41b882d0206))))) (q (q (q (q (w 0x81a03cc5bf105a 0x191c32281dd017a 0x1b3c3118b550abe 0x77641b81030b46) (w 0xb8411d88330549 0x1b3c32284870c8e 0x20b403c85fb0c46 0x8ba103c103106e)) (q (w 0x14a45a5848f03ce 0x2064103882b024a 0x121c17082af0476 0x19b4335864708ee) (w 0x2d542af86450696 0x1b3c5c987ff0c46 0x1e42fd81dd0fe2 0x24408185a30b7e))) (q (q (w 0x20c203cc8370016 0x1e641b80790152 0xa8a060c1ff0181 0xacc5f941dd8122) (w 0x5e406482d103cf 0x2e742b68533010e 0x2484081800b0b7a 0x1e406081ff03ba)) (q (w 0x3263f889208183 0x18dc1c841dd8a5a 0x14cc33b8179056e 0x2f6c05342078b7a) (w 0xb4c15882fd0c7e 0x15b451c80a3018e 0x2c2de8b9d040e 0x1cc2053c1ff0206)))) (q (q (q (w 0x2734117c041068e 0x21440ee88fd097a 0x1a4c06080a700a6 0x305c428405380f2) (w 0xd941b983790082 0x3060f68724814f 0x20741c7863701c2 0x2c4cd85d307d6)) (q (w 0x3c0818b9d0b7a 0xc44392838883bb 0x16f40058291047a 0x7b60078103173a) (w 0x27d41f588a30d89 0x7b412083470cf2 0x16f4349800b03ba 0x296a0eec103173a))) (q (q (w 0x134c0f6c631045a 0x9041a3867913ea 0x2e742de80910016 0x68a116c44b0206) (w 0x134c5d686bd0d76 0x185c11e831112d2 0x2e742de822d0522 0x112c223800f0206)) (q (w 0x2c2b681dd06be 0x40c5ce85bd00f2 0x8b651c8ace8347 0xb941dd814903ed) (w 0x185435a86b10d6e 0x2e742de80911336 0x14cc0bc86770206 0x165c35b81f68547)))))) (q (q (q (q (q (w 0x2e541ec8875033a 0xef412081490572 0x124c05582a307fa 0x14cc33b8179045a) (w 0x1e4048800b0346 0x6760818b9d0b7a 0x15b429983e10f21 0x16f45ce819d000e)) (q (w 0x67603c81030016 0x24820fbc56d1585 0xa8e029819d0ffe 0xd941b98be90081) (w 0x8ec4288115121a 0x32208ac2eb0922 0x45447780c98a66 0x204c03c82a30cda))) (q (q (w 0x2c029819d115e 0x1b3c53d41158206 0x29c49082430c46 0x45406488ef121a) (w 0x14c0ce88af1026 0x14e03c81030016 0x15d411d802711f9 0xa43f88b550a5a)) (q (w 0x22bc175891d0ce6 0xaa2053c1030016 0x14cc0bc804106e6 0x168c05780a7096e) (w 0x2c45784870206 0x2be2cb8b54814f 0x248424f84a912ba 0x1e408180a71026)))) (q (q (q (w 0xdc0d140a780a6 0x18e45d98b950ba6 0x2e742de80790c7a 0x13c09840c98206) (w 0x24bc35a86b10d6e 0xf7421389c10926 0x14cc08d867702f2 0x2e7423c80c90962)) (q (w 0x2c02980a70b7a 0x1e434981030b46 0x18141018b0680a7 0x16f451c84031382) (w 0xe2c12640a78a66 0x3263b98765075e 0x29f408ac39f10e1 0x311c2fd85d3043a))) (q (q (w 0x10ac06180c90fea 0x29c24980ad084e 0x46c1ec81c503ce 0x10406e830306e6) (w 0x2804103817901d6 0x168c00585330cee 0x2e742de80790d26 0x2bbc2d340a78206)) (q (w 0x2b6459890310e2 0x12f44e683831075 0x2b41188203012a 0x112c00580410a0e) (w 0x168c22384b108da 0x7b204ac5bd0206 0x19e44fa84d3046a 0x7742258095068e))))) (q (q (q (q (w 0x15b400780071472 0x1e4048800b014e 0x1ffc0818b9d0b7a 0x214c11740958b7a) (w 0x254436839f028a 0x14e03c867300a6 0x2562de87ff121d 0x23c2029c0531212)) (q (w 0x104053c303044a 0x1e41cf890f04ca 0x2b600588ab00a6 0x25bc32584771705) (w 0x1b3c5aa80af0c46 0x14c081853905c2 0x2b4434800b1156 0x157a056c3730606))) (q (q (w 0x46e08180c9872e 0x46c05682650081 0x2152056c90f00f2 0x243440a414583f2) (w 0x7fc0a2837911ea 0x1e5c08e8902828b 0x2ce401581490cde 0x1040a2818b030e)) (q (w 0x1d4481402b8b7e 0xac181822511ea 0x2b434981030016 0xae02980791402) (w 0x894321807b11e9 0x1ee2df831f06e6 0x7fc0c489cb03a5 0x2054594806a823b)))) (q (q (q (w 0x4742df831f11ea 0x40c015807b0082 0x14c03c8a01015a 0x16a42bb83248057) (w 0x1e1c3e087f317f2 0x1e9c4d089e70ee6 0x12f454f806b8f56 0x249447a89030792)) (q (w 0x40c18f802b0a5a 0x280405680530b7e 0xae00588b300f2 0x38c4b583c900d5) (w 0x23d42df831f124a 0xc0c112807480d7 0x23d4035811f1206 0x2c500802b1166))) (q (q (w 0x14c03c86930206 0x167c308402b815a 0x1c45b081290c5e 0x16a2035c4cb03fe) (w 0x13e4035885504e6 0x1a0c53883c309ea 0x19cc01486810cae 0x1f443a8894f0606)) (q (w 0x1fd43ac89ab0eae 0x1db44f788150df6 0x1a641b9864313a2 0x190c37d87f511ea) (w 0x1dd4307406b86e6 0x6c2fe865704be 0x1a640f183750eb6 0xcf419f8797188e)))))))) (q (q (q (q (q (q (q (w 0x4a40a6814910aa 0x91450484eb16c2 0xc0c339806b081a 0x1d444a78225124a) (w 0x1bec3fa87570fa2 0x1db44f7881503fe 0x240c1b9864313a2 0xb8404680be8037)) (q (w 0x215405181e3063a 0x38c0be8119021a 0x2445f089030036 0x7fc05682250606) (w 0x27443b689ef102a 0x2c45980530c86 0xd1c02083730206 0x61200dc0790056))) (q (q (w 0x21c07183c3041a 0x1ec3aa84d70a66 0x20540ff801b097a 0x25344f3876d13de) (w 0x190c3a8875913a2 0xd1c02083731166 0x14c03c800b0056 0x214a00dc0ad0ce6)) (q (w 0x19cc4388a9d073e 0x9c40e89028057 0x1042be839f0c0e 0x6c492802b10e2) (w 0x19cc03c81030052 0x99403c401b815a 0x29a445440278036 0x2d541f8852d0aea)))) (q (q (q (w 0x295c1238ae10fe2 0x8943b5894f129a 0xc0c1b988f10756 0x6c08d80270082) (w 0x14c03c81030016 0x2cd200dc0ad0ce6 0x148c1d883ff0cd6 0x8ca013c01b0016)) (q (w 0x21540f280e30ff6 0x1014502890d1242 0x12ec28b807b139a 0x25b42ce81171206) (w 0x168c02083730a3e 0x149408186930122 0x22cc00d814f0556 0x9e01388f50016))) (q (q (w 0x21c401385190035 0xc241d84027906e 0x2554512402b8a46 0xeac10e876d0ba6) (w 0x104181837311e2 0x9c1cf85bd0a32 0x88a029c01b106e 0x22cc0298921014e)) (q (w 0x2c013839f106e 0x19545aa40278036 0x40c01380538f82 0xccc33687fe80d7) (w 0x2e9410e836501c6 0x1ac4d086ed0e76 0x2c41085eb0792 0x54c00d80270a32))))) (q (q (q (q (w 0x9400d80270a32 0x96013801b09f6 0x2c3f882dd1725 0x9601280270036) (w 0x2a43f885251061 0x6e00d8027004a 0x1494012c6510ced 0x3c06040278036)) (q (w 0x8440fb80e107c6 0x265c04b81e1036a 0x16f400d800b02f2 0x1ae0548103173a) (w 0x1ea459086130139 0x1a1c36489e9068e 0x14b40fb8097000e 0x2c2de806b0a66))) (q (q (w 0x5ec47e406b8036 0x2424226802f1766 0x2c013806b1246 0x7cc3dd40278036) (w 0x318414d871b0616 0x18c41a58a3f148a 0x37434386c913d2 0x20c441c85bd173a)) (q (w 0x244081800b004e 0x1fc449640278036 0x23e2035c9970036 0xc12038c8eb010a) (w 0xbc2df8a17171a 0x1ac292852d012e 0x1d6013800b0036 0x153461983830305)))) (q (q (q (w 0x46c2af8a7d06ca 0x1d4181822517c2 0x16fc0488103005e 0x25c0058967004e) (w 0x6c03585250a5a 0xd0c1e5833a80eb 0x279c3218c6506ce 0x1f543e987650df6)) (q (w 0x46c3ff85bb1796 0x89418185eb0052 0x3b4080890f004e 0x25c4b3890b00e2) (w 0x2f54005801b0a5a 0x149403a88eb004e 0x2e34487407180d6 0x1d40388041068e))) (q (q (w 0x1ac292852d012e 0x18a44ac406b8036 0x1c600d806b1072 0x2c41085eb0f99) (w 0x20a4013882b0792 0x164c3dd407580d6 0x40c038871b16aa 0x1ac00d883912b2)) (q (w 0x1c41b283aa80e3 0x20dc08d80750eda 0x1184259407180d6 0x2d6433282f30d4e) (w 0xb345bd86450c8e 0x1d636a85a30c4e 0x17ec03a8a450afd 0x244020883700e2)))))) (q (q (q (q (q (w 0x1ac41c810312b2 0x2e3441b40718036 0x20e403883130696 0x1c6005806b0036) (w 0x20e4038817b01f9 0x16fc00d800b00d6 0x1c6372806b804e 0x9ec4e180771871)) (q (w 0x46c42488570232 0x1ac58085290b7e 0x3ec02082250606 0x1c445a80271072) (w 0x1c4496801b0016 0x14f446540718036 0xe7c0188c3914fa 0x21cc07581df08ee))) (q (q (w 0x5cc13a85110dea 0x52c0a7817102de 0x2c8c18182250cd6 0xec41ab83ff0056) (w 0x3ec04b85330082 0x6c0058839116a 0x2e038806b004e 0x265c299852312b1)) (q (w 0x2e03580710016 0x135c42c88910b59 0x1c544d0894d0f92 0x6e25e870d0e16) (w 0x25344d087bf1269 0x5ac02d87290f5e 0x2a1407b80e90036 0x4ec339840d097a)))) (q (q (q (w 0x6e3f889030016 0xa6c4cd832706c5 0x35c5c1882707b2 0x1ac435b81bf01be) (w 0x16f44458a5b0c62 0x1ee4249847d061a 0x243a013c5bd16d2 0x2e7401385b30492)) (q (w 0x2c00d88ab0142 0x10433e867712fe 0x30fa00dc67706c2 0x16c1fd8a33031a) (w 0x16a43e4871502d6 0x2b4c27d800b0142 0x14442ba802b0252 0xffc4bf83b10cd6))) (q (q (w 0x9c10081d4804f 0x162a00dc0410036 0x251443840278276 0x2ac0fa8919121e) (w 0x2b0c02d86b70d6a 0x1f42308209087e 0xfc41fe820f001a 0x5841df849302b6)) (q (w 0x19ac33b897f0016 0x139426584c70992 0x10ea018c89b09c6 0xc2035c4031472) (w 0x19ac271806b0d9e 0x24447340318cee 0x2441de407189ea 0x31c577880280eb))))) (q (q (q (q (w 0xeb42d682e10166 0x7f41d9876b0f7e 0x1b1c1cb81db03d2 0x198c094800b0fe2) (w 0x2c0b0815912fe 0x150c2ec883503aa 0x5c315853d0a82 0x109c2158075061a)) (q (w 0x100c03883d707ba 0x25dc1f883fd07fe 0xac48340718062 0x5a03bc1290276) (w 0x22ac5a2853d07f6 0xf5c4bf800b0142 0x179a03cc40107ba 0x18bc2cf8b251822))) (q (q (w 0x1f662588b480f7 0xed2042c2c31259 0x15ec0fe870f003e 0x29d43b5876f0322) (w 0x32c20680850756 0x24945c040878276 0x1942046c8b3075e 0x1de41fb88890d32)) (q (w 0x1f242d4857b011a 0x1c544aa894d0ee2 0x7c386870b0e26 0x6005813b0002) (w 0x1c542bd895505c5 0x1eb442a80590e1a 0x2c014865105ee 0x166014808d0dd6)))) (q (q (q (w 0x26ac0b585830b59 0x2763b787710e1e 0xe6400080591165 0x155c043809d010a) (w 0x1b2403d80170a6e 0x32c33b840d0fe2 0x124c332840107ae 0x56409d897f001e)) (q (w 0x627d800b02c2 0x29741c9828d0ae5 0x18bc38285e7036e 0x1bbc49b80170d92) (w 0xf5c0ea80790002 0x25fc00784010226 0x603880310cee 0x16b436383410f91))) (q (q (w 0x12c21e848708ee 0x18bc33285e7048e 0x121c30540599786 0x12c1cb843d0672) (w 0x1e62f386c7048e 0x8b418084871491 0x1ee12385db14b6 0x16c3028c2b10e1)) (q (w 0x2163e4871502d6 0x82402381ef10e1 0x16b424380f3087a 0x1e403d8383010a) (w 0x155c29e85410a86 0x19cc0b081a10026 0x2c09d80590fe2 0x1cc25a40798cee))))))) (q (q (q (q (q (q (w 0x1ce21b843b08c2 0x22cc42a883d06d1 0x1f2438a8167124a 0x12421e84870b5a) (w 0x13bc00980790aae 0xec02c807307ae 0x4ec04e87f10f2e 0x25dc4bf800b0052)) (q (w 0x6ac00080710062 0x238a02cc0410036 0x42405088ab0072 0x2c3f886c90f2e) (w 0x1ce4bb867712fe 0x1c40188059042e 0x10400d81ab0002 0xc650e848a8003))) (q (q (w 0x60d5800103a9 0x1dbc483870f1201 0x16c024898b0056 0x2c079843d1022) (w 0x12d2015c403115a 0xf6c48c40598d9e 0x2664201802b00b2 0xeec0718125109e)) (q (w 0x1324371897709e6 0x1d3c33b844f0896 0x2a015c97f111e 0x18bc009405980ee) (w 0x179c33584f107ae 0xc2038c02b0bca 0x12642f08aef0cca 0x4c164849708ee)))) (q (q (q (w 0x12c21e89cf0876 0x1644568071048e 0x25da015c02b12fe 0xac24987c70cd6) (w 0xea2015c74f12fe 0x100c015403187be 0x19f4018874f0f8e 0x24cc0b3402b92fe)) (q (w 0x166005813b01c6 0x19ac26482c90bc1 0x282038c4f309f2 0x256a02cc00b00b2) (w 0x1ca03bc00b1266 0x16403b88ab098e 0x1c4071832b0c2a 0x1d3c33e897f090e))) (q (q (w 0x1fc44594059842e 0x20ec1bc887280e7 0x1c1c57781f50372 0x1fc436486b50d6e) (w 0x28409d81650e16 0x8244bf800b00e6 0x12c07181250bce 0x114c02d8049008e)) (q (w 0x16420d80f3087a 0xac33b800b02c2 0x19f4018874f10de 0x100c03a402b92fe) (w 0x43a780310056 0x25fc33e801b0356 0x86c05040018082 0x20042f184fb0c6e))))) (q (q (q (q (w 0x1e5c1de808b0cee 0x2c3e387690782 0x17ac3c0401b92fe 0x23b4483891300da) (w 0x11f45bd802b915a 0x13e420583c307d2 0x49c25d866b098e 0x2c1f8801b1676)) (q (w 0x2cea00dc74f12fe 0x21bc00d897f09fa 0x6e3a7897f0036 0x1c5403688b905fd) (w 0x23d442a870d0e26 0x2843398ba702ce 0x2542018c8b30052 0x20403680ef0126))) (q (q (w 0xa416188f510aa 0x11e050813b0ce6 0x28409d80311259 0x11c09a88548063) (w 0xfcc14f40478052 0x2e9c02388f510aa 0xc4339813b125a 0xa445980a1124a)) (q (w 0xc40bd86628063 0xc6005897f0fe2 0xfcc5d38c130189 0x229c45a880302ee) (w 0x4ec33980291162 0xc7c39e8268808f 0x202c0b587f10e22 0xab414e80c3008e)))) (q (q (q (w 0x13c1bf83330486 0x28e422a824704aa 0x19ac1f684690bca 0x28f427c80710cde) (w 0x5ec09d8031024a 0x2c0b081d50cc6 0xec003801112fe 0xe43e7404b8036)) (q (w 0x6c02584c70c12 0xc8c52d40398cee 0x16f433e867709e6 0x13e4195899a8097) (w 0x1641f1872480b3 0x16f4589804b0cde 0xe600d867d0072 0x16633e82d900b1))) (q (q (w 0x30c0b5880b008d 0xccc12182ad053a 0x18c41bf40478276 0x442f18031008e) (w 0x15c02680510076 0x11a422f84550cd6 0x1c33784e70026 0x21643da871502f6)) (q (w 0x1641e1802b0cc6 0x6c20484070992 0x25fc25d803907e2 0x229435640118016) (w 0xc445688ed120e 0x4427c80e3024a 0x2c25d84c900b2 0x101c1f8803b12fe)))))) (q (q (q (q (q (w 0x4600d80390812 0x244c3568adf156d 0xc445688ed120e 0xfc401d897f0016) (w 0xf0c00d80390812 0x13cc09280e309e2 0x12c2f140138022 0x15c00880130b7a)) (q (w 0x179a008c01b0072 0x6ac00840138812 0x6e211886c8023 0x4602080010021) (w 0x1d9a015c663120d 0x215460d8369174e 0x1c5449287710f92 0x4ec0b583f30e26))) (q (q (w 0x1b401480a10ce6 0x22cc00588f51232 0x2eb2018c97f0356 0x2e542e984e30642) (w 0xe62de869f0d46 0x1c94264846b12d1 0x16f411e832103da 0x5ac54c869c8077)) (q (w 0x243c03683790276 0x2c47a892d10aa 0x15b401d85d30bf6 0x2e7401c85bd1136) (w 0x1e5c1868bac8077 0x1ac401d81d7098e 0x25fc10f8b9d0d6a 0xe40da81ab031e)))) (q (q (q (w 0x25fc45980310cee 0x4008867d0fe2 0x37416c40318082 0x21c201cc5bd1482) (w 0x10e448c803b8706 0xdc015833306fe 0x19ac51e84f5033e 0xa143178ac30cca)) (q (w 0x226c092897f0016 0x15943f880390af2 0x6ac01885670aae 0x4600080410022) (w 0xc627d80a11165 0xde48980a1115d 0x5ac505810b02d9 0x1b4014870d0f06))) (q (q (w 0x66c3ae86c48073 0x1fc5d140478b7a 0x19cc09d81bb0e16 0x2494481890f097a) (w 0x1044bf88b30016 0x4600088f50022 0x266a025c92f0a2d 0x2dc0e7823f03ca)) (q (w 0x2a5420f404d81ba 0x24640b587110f0e 0xf0c01681d915ce 0x16ac0ab83910566) (w 0x8f418685d31336 0x4a428681ed14b6 0x12c02683f10812 0x37456184b10d6a))))) (q (q (q (q (w 0x2c44d81610da2 0x16f447a867712fe 0x12e18f88b2805b 0xb401886d11231) (w 0x19dc4bf800b0002 0x64cb80110082 0xd2008c13302d5 0x1fc4000402d8656)) (q (w 0x1362de835e8003 0x8f4190855b1759 0x11c22584d3009a 0xd142b6800f1002) (w 0xc9c35740478b7a 0x14652986130aba 0x1aac319868908b9 0x1a8406c40578112))) (q (q (w 0xc8419380570aa2 0x1441f5899b172a 0x3c0038047147e 0xd1440085bd0ada) (w 0x58429a867512a6 0x284c02080010016 0x2c0b085350152 0x14bc48c40478002)) (q (w 0x16f402387ff0002 0x16f43ff8918808f 0x11e02380010a42 0x191c12382e10279) (w 0x171428485fb0bce 0x19942dd83970d7e 0x1b3c3ff8623066e 0x148447685eb0016)))) (q (q (q (w 0x17ac01c89410a46 0x23b41e484fb115a 0x429089130a46 0x246402088df0016) (w 0x11c000852111f6 0x2044256836e8073 0x19941cb86bf0a36 0x1b3c3ff8623066e)) (q (w 0x2c483813b111e 0x323a028c8ad1232 0x14d40108051068a 0x4020800b02c2) (w 0x23d2010c039008e 0xa3a028c0010a5e 0x10402889bd068a 0x14600580010a5e))) (q (q (w 0x2a7c3d5817712f1 0x12f409d86730052 0x2a443128c3e80af 0x12bc2da84a50aa6) (w 0x1bc40e34059840a 0x258c53d8a910542 0x1642d78623066e 0x1b6c34984af040a)) (q (w 0x21643c982bc80b3 0x24f44a686e70c5a 0xa4386870b1342 0x2b840254071897a) (w 0xcbc19c8345048e 0x1a5c51a83650eb6 0xc0432d865f0bee 0x1cbc39b80570d1e))))))))) (q (q (q (q (q (q (q (q (w 0x10407180f710c2 0xf2425e813b0ce6 0x1eac3b283f507e2 0x279c3f987a70fa2) (w 0x256c014800b0302 0x402880710a5e 0x1cb445940578016 0x16440140738082)) (q (w 0x26f440083451082 0x1ec43c38ab700e6 0x1c440780570a06 0x19cc000852f0082) (w 0xf2425c84bd0276 0x24aa02bc00b00a2 0x14402b85ed0be2 0x1cb44554051897a))) (q (q (w 0x2c02888eb0086 0x146000852f0082 0x23ac02189eb1155 0x14404c86d7005e) (w 0x429780410016 0x14639680408087 0x1afc2ba85910035 0x2c3ff86230cca)) (q (w 0x14bc47789210db6 0x242402888af0002 0xe402380210086 0x861cb83368037) (w 0x1b447c813b100d 0x447d852f11d2 0x188c32240438016 0x1c4c0b540518bf6)))) (q (q (q (w 0x171c110815d0ec6 0x23fc153822700a2 0x1b447e85eb0ce6 0x8428d880d095e) (w 0x23e4005813b0db6 0x447d852f11d2 0x10e48180431282 0x23ec021872d1151)) (q (w 0x10402380390036 0x18bc2cc8a3a8037 0x10e31183b28073 0x8429488ed00da) (w 0x2c28e8907115a 0x11e000801b0a4e 0xcf40ae865f044d 0x2464367804680a3))) (q (q (w 0x237c000801b0a4e 0x6c29389190082 0x2ca440a401b8002 0x1b0a023c40d0b5a) (w 0x199c25d85010aea 0x15e005813b0ce6 0x2e9c4e3839d00a1 0x22cc490817704d6)) (q (w 0xfcc3398029125a 0x6ec2af88b280a3 0x2c09d801b0e16 0x1154025805080b3) (w 0x250439e857905b2 0x21c438687110ec2 0xe0c03681bb09ee 0x18bc49288b316c2))))) (q (q (q (q (w 0x15c4a7813b0a7e 0x173c0928059129a 0x2c0b084fb0a6a 0x103400d85a30002) (w 0x12e00d855f0082 0x1dc422a87670fc5 0xf442dc87130af2 0x249445988710376)) (q (w 0xa45d3838302ee 0x157c09d83f30ce6 0x168c00581610a6a 0x13ec20680010036) (w 0x19d4141855f125a 0x13ec29a80410096 0x168c000800b02c2 0x2a025c40d0036))) (q (q (w 0x12e025801b00ba 0x1b2438d88990af1 0xcd40de81ea80a3 0xf5411e8035009a) (w 0x144496812b10e2 0x2494487851d1206 0x2e7406e863106fe 0xa445980a10b7a)) (q (w 0x103400d80010082 0xd6048800b0096 0xd202bc13f0e19 0x4a01ac01b0abe) (w 0x4e5bd83c104a6 0x14d202cc55f0035 0x1c6092891f1802 0x1c4039c6310fd1)))) (q (q (q (w 0xb8408a8adc80e3 0x4a40aa804904fa 0x247c29a86b504ce 0x176c03980e3024a) (w 0x1c4332866d0cd6 0x10342d1800102c2 0xd402089eb068a 0x126005801b00b2)) (q (w 0x48408780130a69 0x1040058161024a 0x1c600d85a30002 0xa545ff8709121d) (w 0x19b403887e915b6 0x40248b7b0cca 0xd14025840d0036 0xd602c80350082))) (q (q (w 0x21c2024c8df0081 0x1dbc1d2870f0022 0xd941dc83ab00b6 0x1fa41978251059e) (w 0x1adc5bd80710cda 0x2c1a289eb0092 0xe5c206801b0082 0xc429a4011806a)) (q (w 0x168c000804102c2 0x2c008840d0036 0x198c28583b28063 0x1045ce80310a3a) (w 0xd41cb801b0002 0x15e2025c00b0022 0x226c61985b90136 0x198c317803b00b3)))))) (q (q (q (q (q (w 0x4018851d024a 0xdfc00580110036 0x226c020803505b6 0x138423681c88063) (w 0xc2c1ae8bad0e4a 0x4940fb8059074e 0x4420680010a3a 0x226c02082db06fe)) (q (w 0x1af431780310b7a 0x11a01dc04b006a 0x7040fd881502a2 0x174c0f582bf0332) (w 0x21c4619823d009a 0x14449689030256 0xe5c01488b3124a 0x226c16d837f0022))) (q (q (w 0x19e42de802d0c5e 0x12c01880350d6e 0x6c005803b0082 0x15d42f4402d881a) (w 0x91c0fe8b5107e2 0x4ec0dd89510e16 0x298c26d403180da 0x59c44a81070ec6)) (q (w 0x14d4385806509aa 0x4ec5a883b30f6e 0x10340b0802909f6 0x4cc170848a8077) (w 0x30fc42e824712de 0x164c2cc859d15c2 0x10401d802b0a12 0xe5c0d385a30002)))) (q (q (q (w 0x1b3c0058011006a 0x2d542ba86230152 0x282008c02d0036 0x2a431180110062) (w 0xe5c00d80410d9e 0x46016800b006a 0x324015c0430015 0xb6005801b00da)) (q (w 0xda460d81630ecd 0x1f24016892510aa 0x1c4c38a894d0ee2 0x1b40dd88b90e16) (w 0x19cc00d80110052 0x82016c00b0276 0x120c459802b0d9e 0x2c014894f0006))) (q (q (w 0x39424140038e6a 0xc385895b02d6 0x2c09d80290f4a 0xe00888411162) (w 0x374364824f094d 0x28d404688af00fa 0x15d4208841716aa 0x1984183896110b2)) (q (w 0x207c395868f0cbe 0x39403086dd108e 0x25344ad816b003e 0x1dcc3b287151282) (w 0x306c3e487c10f7e 0x21041f98ba70006 0x19cc09d802d10ee 0x58429a80110052))))) (q (q (q (q (w 0x6c2d180010016 0xa644874003881a 0x10400580030cc6 0x5b2001c40d0036) (w 0x24b442d837900ae 0x584054890310aa 0x7e005806d0022 0x5fc2bc8321157d)) (q (w 0x2e5430980dd13d2 0x33c1e185751336 0x240c42a885b11ba 0x58400f838d042a) (w 0x428e8011081a 0x13ec05085bd00da 0x6c020800b0006 0x2e6c4d08052803f))) (q (q (w 0x168c02080a9006e 0x4442084fb0016 0x147400f88a90036 0x7c45980010006) (w 0x50a00fc0490007 0xd14000823706a2 0x1c7a015c04113d6 0x1c043f98ba9011e)) (q (w 0x279c244876d076e 0x4b409b80650906 0x82c5d289e50e76 0xde410988d511b2) (w 0x240c328885b0792 0x58401489251242 0xac487851d13d6 0xc3ee800b00ba)))) (q (q (q (w 0x6c008801f0082 0x4400f88550002 0x23d429489028007 0x203417082928023) (w 0xe5c2ba80c50432 0x188c2af86cf16aa 0x23fc005801b0052 0xc474852311f2)) (q (w 0xb8410c401f8002 0x188c5aa8a730aea 0x2034256801b0016 0x24145ee80210a36) (w 0x148c47c813b003e 0x12400588a911d2 0x7e00080030022 0xb7a015c31902f5))) (q (q (w 0xe5c2ba83b300be 0x23dc311855f16aa 0x23ac339813b0056 0x7c294851d114e) (w 0x124005801b0052 0x4600080030022 0x2c33180a11731 0xc00d80010082)) (q (w 0x23d4291890e803f 0x14c43138c6c8057 0x16f45ce8881058e 0x2e3436a8345003e) (w 0x104349802f0056 0x44001801b0002 0x25c29188f6805b 0x253c3ad815c805f))))))) (q (q (q (q (q (q (w 0x115c385828b0ece 0x1f2426b85050b5a 0x24944bc87ab0f6a 0x15d42bd8b551166) (w 0x2a1420e805d01ee 0x4ec25e8177174e 0xbc00580290ce6 0xc00884d5005a)) (q (w 0x7a008c01b0002 0x44000802b0152 0x4401588df0006 0x600080030082) (w 0xe294851d11d5 0xc474852311f1 0xbc29488f68023 0x164c1aa878e8037))) (q (q (w 0x1b2429186290a12 0x1cfa00fc623171a 0x2de45a982a1085a 0x1fbc434402d8d0e) (w 0xb429e8b2f08ba 0xe5c00f838117de 0x188c2af8b550696 0xc349802b171a)) (q (w 0xc4c01f801101f2 0x244000800b02c2 0x14bc48340038d92 0xc4c01f86930702) (w 0x7e00581610002 0xc00f85210659 0x5043d440038d26 0xae1b8895e803f)))) (q (q (q (w 0x149c47c80f91749 0xfc4848003120e 0x2c0b080010626 0x1fbc487402d9342) (w 0xbe2aa85631706 0xbc5a9855f121d 0x213436f802717ae 0x241c34386c91116)) (q (w 0x4189803f0a4e 0xf32017c00b02c2 0x2e34570834b08f6 0x2bec3fb82cf05aa) (w 0x129c1e286310b42 0xbc3ed85670de6 0x222c001840d0a4e 0x5840008313007e))) (q (q (w 0xbe34386c90016 0x1c342ee802702cd 0x168c04f802d0502 0xbc47c853501f2) (w 0xfc4458003081a 0x2c0b080010626 0x129c30982c4805b 0xfc36b888b12fa)) (q (w 0x58429a80010626 0xb4001840d0016 0xbc04f8280805f 0x4189803f0a6a) (w 0xc206800b02c2 0x1c334893e805f 0xc6448740318b7a 0xb40178527120e))))) (q (q (q (q (w 0x5840008313007e 0x15a42bc402d8016 0x12345b9402f8ab2 0x65a01ac2150b7a) (w 0xc20686d5032a 0xde10a802d0a3a 0xd4037801f0af1 0xc20680010626)) (q (w 0xdc2de802d0a3a 0x184c02a8578803f 0x16f4000831315a2 0x16f402a40358522) (w 0x4e201dc02d003e 0x2e5411c83bb099e 0xec2bc8613009a 0xb400f80350d96))) (q (q (w 0x9fa00fc037042a 0x37400f40358cea 0x143c55c822a803f 0x3154427403780ca) (w 0xd941b8871b0d56 0x1d6201dc6870d92 0xf2401d894904b6 0x7c29080031226)) (q (w 0x3e401686c90072 0x2e9201dc0010016 0x3e44a4875913ce 0xfe001800b0002) (w 0x20ec43885590ff1 0x10601686c90072 0x16745aa802f10a9 0x1aac46a81330082)))) (q (q (q (w 0xfc1b283710e36 0xb436480390d0e 0xec000800b01f2 0x2a6a017c0030792) (w 0xd9443689490266 0x1a1c25386ab0b3a 0xbec404403b81f2 0x204c0368921115e)) (q (w 0x1d64389806902da 0x3e41b286a51292 0x1f641cb802a807f 0x25742ac859310a2) (w 0xbc01d803f0e36 0x7c001800b0002 0xb436480390122 0x7e036812e8007))) (q (q (w 0x2e2c015cb551205 0xd6442586df0266 0x23ec36480390016 0xb428e80030a42) (w 0x1834481402f8002 0x25f425385930936 0x1b2401c8003005e 0xe016851d0122)) (q (w 0x265a016c0f5006d 0x92c39c40038006 0x2c645fd402f826e 0x11e45198578806f) (w 0x57c3eb843d0c7a 0x19f41ff8ad30512 0x3e446a40398cee 0x23ec0e588f88077)))))) (q (q (q (q (q (w 0x18140fd80270076 0x15bc2a4810504ae 0x354187854f16e6 0xf740df84d105ca) (w 0xc52085790786 0x1ad43588bc30072 0x1f5c12e85bd1586 0x418986770696)) (q (w 0x226c00581610cfa 0xf645bf8b948073 0x5841a587d70072 0x19f400083130016) (w 0x19dc0e18b948073 0x4189834b0fae 0xee33e800b02c2 0xfe213863d1625))) (q (q (w 0xcc4020c30f0365 0x8b421e8075002a 0x21f461d803b007e 0x151c5dd834b0fae) (w 0x16f433e86770072 0x2c000831302c2 0x21ac42186f8802b 0xc4c0058099120e)) (q (w 0x283a01cc0030002 0x72c48888691086 0x2d40f780270072 0x9ec13182c10172) (w 0x18143f080d501b6 0x17d452d8a33087a 0x91c136827104de 0x17842f284930d6a)))) (q (q (q (w 0x2c00083030626 0x3c33b867d0006 0x2462013c7f109a2 0xd2c01dc90f00ba) (w 0x41898161007f 0x9c1ff867d0016 0xc1f787f10c36 0x5c0208009002a)) (q (w 0x13d4493862a804f 0x10e268867d10ca 0x11e47d89f7120d 0x72c024caa911f1) (w 0xc000800b012e 0x26a413881de8097 0x14e025804680a3 0x2c0b0834b00a2))) (q (q (w 0x10c028c0010626 0x19f400b8041004e 0x13244ff8bb0804f 0x4029800a8083) (w 0xfbc00685f30087 0xc4c1a5801500a2 0x2c0b0867d0002 0x2f40f88038802b)) (q (w 0x12d4487827900ba 0x2b0c005863d0bbe 0xd6c052853d0066 0x219427a87e10622) (w 0xf7c020843f0992 0x56c03a8083001a 0x9c33b83ff0806 0x19f400083130696))))) (q (q (q (q (w 0x3600a800b02c2 0x94c1388baf1321 0x5400682170bca 0x2c0b080270696) (w 0x2f0c33e80010626 0xb2c01e8c1e801b 0x1bec4b2816917f6 0xdb43da87650e2a)) (q (w 0x1d2c2818ac706f6 0x19cc09d80f9097a 0x241c48a891311f6 0x12400040158606) (w 0x9e00180970016 0x584023805d0695 0x19f400580010626 0x28cc0584033804e))) (q (q (w 0xe633583ff07f6 0xfa01ec1cb121d 0x58401c867d0fe2 0x3400083130016) (w 0x1fc401d800a801b 0xf1c2308b9e8073 0x9c40c6403b87ae 0x35452d403f9352)) (q (w 0x179403a84cb0342 0x2dec33b82710106 0xfc02183d700d6 0xf2020c00d0cfa) (w 0xf5c020843f0942 0x2c000803f0086 0xe201ec67d001a 0x1f3a01cc00d0076)))) (q (q (q (w 0xffc0c6851104e2 0x3433580390066 0x75401e86770cfa 0x344688000801b) (w 0x360d5800b02c2 0x241a019c8db1595 0x14bc0058033034a 0xc006801b0a46)) (q (w 0x411285bf081a 0x171c2fe83528067 0xcfc3bb82610b92 0x18c4a787d10dba) (w 0xdc3a8875700be 0x894181802917f6 0x172c2ff875a8073 0x6bc3bb8b1b07a6))) (q (q (w 0xbc419f86eb0dba 0x253c3e887f5180e 0xa43a887570df6 0x14a447f82250606) (w 0x131401c80f50cb2 0x44339813b0cba 0x34001801b0066 0x299c0058001081a)) (q (w 0x894001801b0606 0xe6206800d0002 0xc0c35485750055 0x14bc29488fb0002) (w 0x3401980110276 0xae01c800b081a 0x253428185f90a01 0x19cc0d786430ea2)))))))) (q (q (w 0x18c01b403b8496 0x225c01d403d81ea 0x4ec01c802b007a 0xc0c019801111fe) (w 0x3400d85290016 0x46000840d0006 0x1dec37083730729 0x1404239845907ee)) (w 0x3400d80290a06 0x19cc000840d0006 0x15c00b0276 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,52),(1,253),(2,1805979735667294212),(5,24),(6,1769673),(8,13489709097),(9,8781618545924162748513),(10,4624944051455534038895776475029529),(11,119860593524883),(12,702641815212294172),(13,138553028739144),(15,30528070408622419048865812),(16,17181843519),(18,1769596),(19,14363033686),(20,67),(21,103370573560026675919773702),(22,3726571094802541256709),(23,3726571094801937276935),(24,8449572673191046348933),(26,9482603831774214914184),(27,250079908047615778067237208072),(30,30527332525343722908598277),(36,7896161295393939169305),(37,117661972635745),(38,15369609380),(46,92915242819609),(52,1261048029516038161),(72,163),(74,15369683030),(76,16912449632),(83,563005482919698473),(84,1974501),(85,131401304367238),(87,132505849290849),(88,124809201172684),(93,325347996512148509436182401226098999353476),(102,1153031462212763720),(104,564567761267083848147019251844),(105,9445818464105129156777),(110,1876175),(112,623994323798576687746836136068),(127,37783433354946639397535773),(139,972895727884951684),(145,8338901217047823581319),(152,41542959242559109102093277577377661070),(163,11363757328498918924313),(186,15368822853),(215,309517048606306346713332465668),(216,51177813401379026006069153740953370628),(221,1261048030589820950),(226,623994323798635247736668389544),(230,1135039061721022517),(232,1955580071587468197908),(243,8449626698242686558376),(256,1843415),(269,15839568035),(288,810742502202318980),(315,118211795869855),(331,1207024624592855044),(332,132506520830152),(349,562997787881807897),(364,1031444175731146949),(370,9224389968032534266011),(371,4612154417530397818888),(378,837766848812695697),(392,102266662445202),(404,1843413),(411,17181843646),(423,1270082716897075218),(426,77380144857949219730170025),(437,132497661419545),(451,7969952822025702842501),(456,138554573168781),(458,3210012724991264759828),(464,98967322140813),(483,120960709206212),(498,5192920853161189769075268754063505),(548,549697972062271710891632468118),(557,990910679572783251),(576,1017932277471658191),(585,124258102870150),(597,531471488830922777),(628,1126025815756857522),(639,1540282755446259734),(649,567042734651289897722386210948),(687,16174792801),(720,1008928926440464542),(759,1878100008579719250),(801,1387164214594281513),(808,2105468),(820,125908376952965),(829,3726625148993387438105),(839,93702598237101348761026566),(845,32038969473756369778688004),(860,170975736021012),(864,16913391740),(869,125908511170695),(873,16913309820),(879,29139004497942),(880,14499438108649850052614),(893,3547445),(895,1261055727171215377),(905,3514649),(906,3547417),(912,3514653),(915,12819210398),(924,30528070408617471045214230),(946,3547447),(970,1134987379439861884),(971,131951194325124),(985,138000387637410),(990,16040845528),(1013,130856783405215),(1016,1974488),(1023,1974498),(1082,981897982156251301),(1126,132506520838351),(1131,175930249560117),(1183,8338892204900095426694),(1187,12618009843414641926169),(1188,1387155418501259289),(1191,3383607),(1194,3416445),(1197,153937466564628),(1204,8707894651365021622478),(1208,14430150840),(1229,15369535652),(1230,122609238007904),(1232,3416405),(1233,1396180759026589721),(1237,3514721),(1242,382851051860410397),(1248,15369552038),(1256,3416373),(1262,3136315825087020564500),(1267,3514709),(1272,126034243319974085320417305),(1277,4612235486722340921369),(1282,562996686692458516),(1283,270245118056062996),(1302,169328817643540),(1310,68916741670855888258367620),(1323,1396180759832076326),(1329,3514711),(1343,279256165802983444),(1349,17181630677),(1350,122060220833942),(1352,77380550699847784177729740),(1355,17181712597),(1362,69219341839917903522734100),(1363,186925231808532),(1364,68725181423641),(1366,1787965337627713540),(1369,77380550699847784177467564),(1377,1949922),(1392,16174858406),(1423,9298185943824139460677),(1450,16175054945),(1457,1135029716073283614),(1469,15973761121),(1477,1004420928631373854),(1481,1974456),(1482,15839568068),(1486,15973785697),(1493,132503232118936),(1507,140754267545822),(1508,1387155418031472669),(1521,972895731106570390),(1522,19948973304261589440970756),(1539,1396163717401845785),(1548,12544240880419607224340),(1551,32038674249289998237229062),(1561,105014904504479),(1583,981897982155915292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1562894 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x28b4114836d183d 0xb2c39986e10636 0x1d9437d8c070d1e 0xc0c014802b0f6a) (w 0x1034001800d0036 0x4ec33980110002 0x17445440338016 0x2c00a8aa90073)) (q (w 0x6c29185290a5e 0x42068003001a 0x1eba00ac0110b7e 0x11401580330bde) (w 0x41898673002a 0x12400540158022 0x3400d85230a52 0xae000840d0006))) (q (q (w 0xce4d080f909b1 0xcc01cc03911f5 0x4ec00a833f0ebe 0x4181802b0ce6) (w 0x34294852f0016 0x12f401c40158022 0x2c00880150056 0x4600685290a5e)) (q (w 0x14bc47d804b1151 0x2aa400685230a52 0xc006801b0016 0x1a5200ac001081a) (w 0x279c3fa84df02ea 0x87418d87590df6 0x16f407c8303154a 0x14a447c80111212)))) (q (q (q (w 0x6c29180010016 0xce2068003001a 0xe60058aa90001 0x1034001800d0036) (w 0x91c35c833e8077 0x418184291382 0x2c015813b0ce6 0x34294803b11fa)) (q (w 0x8740e8403f8022 0x4181803f1336 0x23f4005802b0276 0x4400685290076) (w 0x7ec3188448807f 0x251c27f88670aea 0x221c005802b0276 0x14bc47d8b9d1096))) (q (q (w 0x34294803b11fa 0x6c419f40418022 0x10e18187650df6 0x18c461987b30261) (w 0x10443385750156 0x124c1f8894709fe 0x904004800702b6 0x964291831302c2)) (q (w 0x14bc47d8b9d110e 0x1ed400888fd0b7a 0x39c07a821d0086 0x14a401d88ff007e) (w 0x5401586730276 0x1034001800d0036 0x722020c0010016 0x3c172831109d2))))) (q (q (q (q (w 0x10a443a84930d1a 0xad45ca80dd07b2 0xe8402082910572 0x5412c85230626) (w 0xec47e85bd1096 0x38c008800d0a52 0x30a01fc001007e 0x2a40e2839103ce)) (q (w 0x1d8c38986ff101a 0x124c123804f067e 0x10c421484331382 0xfc4cd804d0ba6) (w 0x4ec01d88fd0b7a 0x5412c802b0ce6 0x2c00083030626 0x44001800d0a52))) (q (q (w 0x1c4c078895a8023 0xc0c00881470eb2 0x1034001800d0036 0xca00ac00b0002) (w 0x279c00a88f9154e 0x4407881470eb2 0x3429485230036 0x2c0008303081a)) (q (w 0xd3c4fd400d8006 0x4dc00e80050e32 0x6b40d48133025a 0x1c4c390816d02ce) (w 0xa40a3837d0eb2 0x2c00080f10606 0x137c20c85ac800b 0x1c4c4f389ab02da)))) (q (q (q (w 0xc00688f70016 0x443ac8bc88023 0xc1818005120a 0x46000800b01e2) (w 0x1d6438980f102d9 0xc0088099028e 0x5600580010606 0xd340338be514ad)) (q (w 0x1c5c0c98297050e 0x2ab40d481ad0e02 0x3c40148133026e 0x1c843a8894f06fa) (w 0x59c18181470eb2 0x12fc260802301fe 0x26d426f86530cb2 0x1d644f3871301e2))) (q (q (w 0x2c0008303028e 0x23ec10088f88037 0x4404c80150036 0x1448840118006) (w 0x2d8c54640158006 0x436f81290266 0x540058003000a 0x144c4b440058022)) (q (w 0x233436587950c6e 0x227c2de8669173a 0xc4c1a586770006 0x58428e867d0002) (w 0x44400940118016 0x131c28e800d147a 0x2f8c13b81568027 0x5840048007070e)))))) (q (q (q (q (q (w 0x1e263851d0016 0x7c45a87bd0025 0x248c51e80d101c6 0x23dc44f80010606) (w 0x14740058003001a 0x24b2004c007098e 0x2600180090022 0x1fac35f82f50069)) (q (w 0x4cc40b887316c6 0x5b40b3806900b6 0x27743d5821d0e2a 0x2c7c07c889f1832) (w 0x23dc491867b116a 0xc0058001001a 0x2d8c32886be8023 0x199400886530956))) (q (q (w 0x2c000800316f6 0xc48280030d82 0x215c3698009004a 0x4601c80098006) (w 0x144c22d8565002d 0x4c31187968027 0x226c31b821a8027 0x25a423583c6802b)) (q (w 0x6428982d918be 0x2a2c24080150026 0x16f428e84c70cd2 0x1ffc48140158d96) (w 0x2e7400880150b7a 0x25c43ff81cc802f 0x5842de80170696 0xc00580010626)))) (q (q (q (w 0xb9c34d4017800a 0x894053802f01ce 0xa403685eb003e 0x240a00cc303005a) (w 0x2d5200dc3970abe 0x2c32789a31716 0x73434c80010606 0x253c1b9800302c2)) (q (w 0x235c3b689550ed6 0x6e00d80010016 0x21544388007022d 0xe7c28e87f10122) (w 0x1c3f88854803b 0x7453f80e3147a 0x5c00d851d098e 0x34181801106e6))) (q (q (w 0x2600080050012 0x6ba008c06d006d 0x4cc008873901ce 0x274432140118606) (w 0xf40dd870d0022 0x2b82008c3030266 0x194c52b8509048e 0x30643328021178e)) (q (w 0x279c3f887ff0d9e 0x27c43ac89190ebe 0x23b400580f91292 0x41b98913001a) (w 0x21aa00bc0030132 0x28f408b80e3140e 0x23ec28e84c7000e 0x223c4278373002e))))) (q (q (q (q (w 0x26400683030402 0x4a00bc0010006 0x131c00380150246 0x2812003c5bd0a3a) (w 0x2b0c00388fb01f2 0x5c2de800b01ba 0x41b9884f111e 0x2410080030132)) (q (w 0xca40138005800a 0x260028094800f 0x22ac23b83e50965 0x21a42d080111522) (w 0x242c00189110002 0x242400688eb0016 0x157c5aa86230012 0x1b3c0028007120e))) (q (q (w 0xd2c06980b08013 0x24057859f1866 0x188c5aa855f0d9e 0x2c0b087ff1726) (w 0x241c44580010626 0x144878005000e 0x38400780ba800b 0x1e06e8031127e)) (q (w 0x2c04c836b0009 0x62004c003125a 0x402e88b3124a 0x3e00480050016) (w 0x24842de80071739 0xc1898903001e 0x455484fb001a 0x14005805d0012)))) (q (q (q (w 0xc4c0b0805d1756 0x1e00580050002 0xd54559899d0e4d 0xa64003800304de) (w 0x188c5c9800d09f6 0x298c27f83f115c2 0xcdc1cb8c070ec6 0x19945e385750002)) (q (w 0x1409d86cf0ffe 0x5845c9834b0016 0xe00580010626 0x1b4454b82bb1205) (w 0x1400380031232 0xe00080090016 0xe5402e80f90199 0x1b3c1b980210696))) (w 0x2400188f51726 0x4189800d000a 0xb02c2 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h16 h27 h28 h32 h44 h46 h56 h58 h64 h115 h116 h122 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u124 (R u121 Z3026 121) 124) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1562894 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3899,(R u1 Z3 1),(R u1 Z3 1)⟩,Z810,Z1800,Z2773⟩,⟨⟨Z182,Z3993,Z182,Z182⟩,(R u21 Z1044 21),(R u101 Z1998 101),Z3105⟩,⟨⟨Z479,Z4119,Z479,Z479⟩,Z1235,(R Z2193 u44 44),Z3375⟩,⟨Z610,Z1533,Z2395,Z3652⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3922,(R u1 Z38 1),(R u1 Z38 1)⟩,Z896,(R Z1842 u44 44),Z2804⟩,⟨⟨(R Z323 u5 5),Z4017,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1078 21),Z2049,Z3192⟩,⟨⟨Z502,(R Z4144 u56 56),Z502,Z502⟩,Z1316,(R u124 Z2255 124),Z3456⟩,⟨(R Z668 u69 69),(R u32 Z1561 32),Z2430,Z3707⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3943,(R u1 Z102 1),(R u1 Z102 1)⟩,Z930,(R u37 Z1875 37),Z2899⟩,⟨⟨Z401,Z4041,Z401,Z401⟩,Z1128,(R u57 Z2074 57),(R u127 (R Z3259 u123 123) 127)⟩,⟨(R u27 Z529 27),(R (R u27 Z1366 27) u28 28),(R u101 Z2310 101),Z3515⟩,⟨Z718,(R u101 (R u65 Z1704 65) 101),Z2554,Z3759⟩⟩,⟨⟨⟨Z150,Z3967,Z150,Z150⟩,Z999,(R u101 Z1933 101),(R u57 Z2928 57)⟩,⟨⟨Z455,(R Z4095 u56 56),Z455,Z455⟩,Z1182,Z2144,Z3319⟩,⟨Z565,(R u85 Z1490 85),Z2371,Z3577⟩,⟨Z763,Z1754,(R (R (R u115 Z2641 115) u116 116) u123 123),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3905,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z829 u96 96),(R u115 Z1811 115),Z2791⟩,⟨⟨Z187,Z3997,Z187,Z187⟩,(R u21 Z1057 21),Z2016,(R u121 Z3137 121)⟩,⟨⟨Z486,Z4125,Z486,Z486⟩,(R u57 (R u27 Z1251 27) 57),Z2201,Z3417⟩,⟨Z616,Z1545,Z2412,Z3658⟩⟩,⟨⟨⟨Z61,Z3928,Z61,Z61⟩,Z901,Z1846,(R u127 Z2840 127)⟩,⟨⟨Z346,Z4023,Z346,Z346⟩,(R u21 Z1085 21),Z2053,(R Z3206 u122 122)⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,Z1326,(R u124 Z2263 124),Z3467⟩,⟨(R (R Z694 u16 16) u46 46),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3713⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3949,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u27 Z941 27),(R u101 Z1890 101),(R Z2908 u116 116)⟩,⟨⟨Z405,Z4048,Z405,Z405⟩,(R u21 Z1132 21),(R u121 Z2096 121),(R u127 (R u124 Z3291 124) 127)⟩,⟨Z539,(R u124 Z1440 124),(R u101 Z2317 101),Z3524⟩,⟨Z722,Z1726,(R Z2565 u58 58),Z3764⟩⟩,⟨⟨⟨Z159,Z3971,Z159,Z159⟩,(R Z1014 u28 28),(R u101 Z1938 101),(R u121 Z2941 121)⟩,⟨⟨Z463,Z4103,Z463,Z463⟩,(R u32 Z1196 32),Z2154,Z3323⟩,⟨(R (R Z589 u28 28) u44 44),(R u32 Z1503 32),Z2375,Z3613⟩,⟨Z767,Z1758,(R (R u115 Z2646 115) u123 123),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3909,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R u1 Z847 1) 21),Z1822,Z2795⟩,⟨⟨(R Z271 u5 5),Z4001,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 Z1062 85),Z2029,(R u121 Z3150 121)⟩,⟨⟨Z492,Z4131,Z492,Z492⟩,(R Z1282 u91 91),(R Z2217 u123 123),Z3436⟩,⟨(R Z643 u5 5),(R Z1549 u96 96),(R u127 Z2418 127),Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3932,(R u65 Z68 65),(R u65 Z68 65)⟩,Z920,Z1855,(R u127 (R u115 Z2850 115) 127)⟩,⟨⟨Z360,Z4028,Z360,Z360⟩,(R u85 Z1105 85),Z2058,(R u127 Z3239 127)⟩,⟨Z517,(R Z1338 u122 122),(R u124 Z2268 124),Z3496⟩,⟨Z702,Z1659,Z2466,Z3721⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3953,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u115 Z969 115),(R u101 Z1896 101),(R u57 Z2920 57)⟩,⟨⟨(R u65 Z434 65),Z4082,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1158 85),(R u121 Z2109 121),(R u127 (R u124 Z3296 124) 127)⟩,⟨Z547,Z1470,Z2358,Z3563⟩,⟨(R Z747 u16 16),Z1732,(R (R Z2588 u116 116) u122 122),Z3780⟩⟩,⟨⟨⟨Z172,(R Z3977 u56 56),Z172,Z172⟩,Z1023,(R u37 Z1960 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z471,Z4108,Z471,Z471⟩,Z1215,(R Z2164 u122 122),Z3331⟩,⟨Z597,(R u32 Z1512 32),Z2379,Z3618⟩,⟨Z773,Z1765,(R u37 (R u21 Z2720 21) 37),Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3918,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R u65 Z873 65) 85),Z1831,Z2799⟩,⟨⟨Z291,(R Z4009 u56 56),Z291,Z291⟩,(R u85 Z1069 85),Z2044,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z498,(R Z4137 u56 56),Z498,Z498⟩,(R (R Z1311 u28 28) u58 58),(R Z2222 u123 123),Z3446⟩,⟨Z648,(R u32 (R u27 Z1554 27) 32),(R u127 Z2425 127),Z3689⟩⟩,⟨⟨⟨Z87,Z3938,Z87,Z87⟩,Z925,(R Z1867 u116 116),Z2888⟩,⟨⟨Z394,Z4037,Z394,Z394⟩,(R u85 Z1109 85),Z2063,(R u127 Z3247 127)⟩,⟨Z521,(R (R u27 Z1362 27) u28 28),(R u37 Z2291 37),Z3509⟩,⟨Z712,(R u37 (R u1 Z1678 1) 37),Z2487,Z3755⟩⟩,⟨⟨⟨Z139,Z3961,Z139,Z139⟩,Z989,(R u37 Z1908 37),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z443 65),Z4086,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1168 85),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3304⟩,⟨(R Z561 u91 91),(R u85 Z1482 85),Z2365,Z3569⟩,⟨Z755,Z1750,(R u115 Z2632 115),Z3817⟩⟩,⟨⟨⟨Z177,Z3983,Z177,Z177⟩,(R Z1038 u116 116),(R u101 Z1987 101),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124)⟩,⟨⟨Z475,Z4114,Z475,Z475⟩,Z1224,(R Z2169 u122 122),Z3337⟩,⟨Z603,(R u32 Z1516 32),Z2386,Z3639⟩,⟨Z804,(R Z1791 u51 51),(R u101 (R u85 Z2746 85) 101),Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3900,(R u1 Z9 1),(R u1 Z9 1)⟩,Z814,(R u115 Z1801 115),(R Z2776 u56 56)⟩,⟨⟨Z183,Z3994,Z183,Z183⟩,(R u21 Z1046 21),(R u101 Z2000 101),(R u57 Z3111 57)⟩,⟨⟨Z480,(R Z4120 u56 56),Z480,Z480⟩,(R u57 (R u27 Z1239 27) 57),(R Z2194 u44 44),Z3380⟩,⟨Z612,Z1536,Z2400,Z3653⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3923,(R u1 Z39 1),(R u1 Z39 1)⟩,Z897,(R Z1843 u44 44),(R u127 (R u115 Z2837 115) 127)⟩,⟨⟨Z331,Z4020,Z331,Z331⟩,(R u21 Z1079 21),Z2050,Z3198⟩,⟨⟨Z503,Z4146,Z503,Z503⟩,Z1317,(R u124 Z2257 124),Z3458⟩,⟨(R Z669 u69 69),(R u127 Z1595 127),Z2435,Z3708⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3944,(R u1 Z103 1),(R u1 Z103 1)⟩,Z932,(R u37 Z1879 37),Z2900⟩,⟨⟨Z402,Z4042,Z402,Z402⟩,Z1129,(R u57 Z2076 57),(R u127 (R Z3260 u123 123) 127)⟩,⟨Z530,Z1434,(R u101 Z2311 101),Z3517⟩,⟨Z719,Z1712,Z2560,Z3760⟩⟩,⟨⟨⟨Z155,Z3968,Z155,Z155⟩,(R Z1010 u28 28),(R u101 Z1934 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z459,(R Z4096 u56 56),Z459,Z459⟩,(R u32 Z1187 32),Z2148,Z3320⟩,⟨Z567,Z1496,Z2372,Z3578⟩,⟨Z764,Z1755,(R (R (R u115 Z2642 115) u116 116) u123 123),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3906,(R u65 Z22 65),(R u65 Z22 65)⟩,Z830,Z1813,Z2792⟩,⟨⟨Z191,Z3998,Z191,Z191⟩,(R u21 (R Z1059 u5 5) 21),Z2020,(R u121 Z3138 121)⟩,⟨⟨Z488,Z4127,Z488,Z488⟩,(R u121 Z1268 121),Z2207,Z3432⟩,⟨Z617,Z1546,(R u127 Z2414 127),Z3660⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3929,(R u65 Z64 65),(R u65 Z64 65)⟩,Z903,Z1848,(R u127 Z2841 127)⟩,⟨⟨(R Z349 u69 69),Z4024,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1086 21),Z2054,(R Z3207 u122 122)⟩,⟨⟨Z513,Z4159,Z513,Z513⟩,Z1328,Z2264,Z3488⟩,⟨(R (R Z695 u16 16) u46 46),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3715⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3950,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u27 Z944 27),(R u101 Z1891 101),(R Z2910 u116 116)⟩,⟨⟨Z406,Z4079,Z406,Z406⟩,(R u21 Z1140 21),(R u121 Z2100 121),(R u127 Z3292 127)⟩,⟨Z542,(R (R Z1441 u91 91) u96 96),(R u101 Z2320 101),Z3525⟩,⟨Z723,Z1727,(R Z2566 u58 58),Z3775⟩⟩,⟨⟨⟨Z160,Z3972,Z160,Z160⟩,(R Z1015 u28 28),(R u101 Z1939 101),(R u121 Z2942 121)⟩,⟨⟨Z465,Z4104,Z465,Z465⟩,(R u32 Z1199 32),Z2156,Z3325⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u32 Z1504 32),Z2376,Z3614⟩,⟨Z768,Z1760,Z2663,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3910,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R u1 Z849 1) 21),Z1824,Z2796⟩,⟨⟨Z284,Z4002,Z284,Z284⟩,(R u85 Z1064 85),(R Z2034 u56 56),Z3158⟩,⟨⟨Z495,Z4133,Z495,Z495⟩,Z1288,(R Z2219 u123 123),Z3437⟩,⟨(R Z644 u5 5),(R Z1550 u96 96),(R u127 Z2420 127),Z3666⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3934,(R u65 Z69 65),(R u65 Z69 65)⟩,Z922,Z1859,(R u115 Z2851 115)⟩,⟨⟨Z372,(R Z4030 u56 56),Z372,Z372⟩,(R u85 Z1106 85),Z2059,(R u127 Z3240 127)⟩,⟨(R u27 Z518 27),(R Z1339 u122 122),(R u124 Z2269 124),Z3500⟩,⟨Z705,(R u37 (R u1 Z1666 1) 37),Z2484,Z3722⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3955,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u115 Z972 115),(R u101 (R Z1904 u69 69) 101),(R u57 Z2921 57)⟩,⟨⟨(R u65 Z437 65),Z4083,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1159 85),Z2112,(R u127 Z3298 127)⟩,⟨Z551,(R u85 Z1475 85),Z2359,Z3564⟩,⟨(R Z749 u16 16),Z1734,(R (R Z2589 u116 116) u122 122),Z3782⟩⟩,⟨⟨⟨Z174,Z3979,Z174,Z174⟩,Z1026,(R u37 Z1969 37),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z472,Z4109,Z472,Z472⟩,Z1218,(R Z2166 u122 122),Z3333⟩,⟨Z599,(R u32 Z1513 32),Z2381,Z3619⟩,⟨Z774,Z1770,(R u101 (R u85 Z2736 85) 101),Z3878⟩⟩⟩,⟨⟨⟨⟨Z35,Z3919,Z35,Z35⟩,(R u85 (R u65 Z875 65) 85),Z1837,Z2800⟩,⟨⟨Z293,(R Z4010 u56 56),Z293,Z293⟩,(R u85 (R Z1075 u69 69) 85),Z2045,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z499,Z4139,Z499,Z499⟩,(R (R Z1312 u28 28) u58 58),Z2251,Z3447⟩,⟨Z651,(R u32 Z1556 32),Z2426,Z3690⟩⟩,⟨⟨⟨Z88,Z3940,Z88,Z88⟩,Z926,(R Z1868 u116 116),Z2889⟩,⟨⟨Z395,Z4038,Z395,Z395⟩,(R u85 Z1110 85),Z2064,(R u127 Z3251 127)⟩,⟨(R u27 Z522 27),(R (R u27 Z1363 27) u28 28),(R u37 Z2296 37),Z3510⟩,⟨Z713,(R u101 (R u65 Z1692 65) 101),Z2488,Z3756⟩⟩,⟨⟨⟨Z141,Z3962,Z141,Z141⟩,Z992,(R u37 Z1909 37),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z446 65),Z4087,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1170 85),(R (R Z2141 u44 44) u58 58),(R u124 Z3307 124)⟩,⟨(R Z562 u91 91),(R u85 Z1484 85),Z2367,Z3570⟩,⟨Z756,Z1751,(R u115 Z2633 115),Z3823⟩⟩,⟨⟨⟨Z178,Z3984,Z178,Z178⟩,(R Z1039 u116 116),(R u101 Z1995 101),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨Z476,Z4115,Z476,Z476⟩,Z1227,Z2170,Z3339⟩,⟨Z604,Z1518,Z2387,Z3644⟩,⟨Z805,Z1796,Z2753,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3901,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z818,(R u115 Z1808 115),(R Z2777 u56 56)⟩,⟨⟨Z184,Z3995,Z184,Z184⟩,(R u21 Z1048 21),Z2009,(R u57 Z3112 57)⟩,⟨⟨Z481,Z4122,Z481,Z481⟩,(R u57 Z1245 57),(R Z2195 u44 44),Z3384⟩,⟨Z613,Z1543,(R Z2408 u63 63),Z3654⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3926,(R u1 Z43 1),(R u1 Z43 1)⟩,Z898,(R Z1844 u44 44),(R u115 Z2838 115)⟩,⟨⟨Z334,Z4021,Z334,Z334⟩,(R u21 Z1080 21),Z2051,Z3204⟩,⟨⟨Z504,(R Z4154 u56 56),Z504,Z504⟩,Z1319,(R u124 Z2259 124),Z3460⟩,⟨(R Z670 u69 69),(R u127 Z1599 127),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3710⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3947,(R u1 Z104 1),(R u1 Z104 1)⟩,Z934,(R u37 (R Z1888 u5 5) 37),(R Z2906 u116 116)⟩,⟨⟨Z403,Z4044,Z403,Z403⟩,(R u21 Z1130 21),(R u57 Z2080 57),(R u127 (R Z3262 u123 123) 127)⟩,⟨(R u27 Z531 27),(R u124 Z1435 124),(R u101 Z2313 101),Z3519⟩,⟨Z720,Z1723,(R Z2562 u58 58),Z3762⟩⟩,⟨⟨⟨Z156,Z3969,Z156,Z156⟩,(R Z1011 u28 28),(R u101 Z1936 101),(R u121 Z2939 121)⟩,⟨⟨Z460,Z4099,Z460,Z460⟩,(R u32 Z1190 32),Z2150,Z3321⟩,⟨(R (R Z586 u16 16) u28 28),Z1500,Z2373,Z3579⟩,⟨Z765,Z1756,(R (R (R u115 Z2644 115) u116 116) u123 123),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3907,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R u1 Z836 1) 21),Z1818,Z2793⟩,⟨⟨Z247,Z3999,Z247,Z247⟩,(R u85 Z1060 85),Z2022,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z489,Z4128,Z489,Z489⟩,(R u121 Z1271 121),Z2211,Z3433⟩,⟨Z618,(R Z1547 u96 96),(R u127 Z2416 127),Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3930,(R u65 Z65 65),(R u65 Z65 65)⟩,Z904,Z1849,Z2842⟩,⟨⟨(R Z352 u69 69),Z4025,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1103 85),Z2056,(R Z3209 u122 122)⟩,⟨⟨(R u27 Z515 27),(R Z4163 u56 56),(R u27 Z515 27),(R u27 Z515 27)⟩,(R Z1336 u122 122),(R u124 Z2265 124),Z3491⟩,⟨(R (R Z697 u16 16) u46 46),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3951,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z959 u51 51),(R u101 Z1892 101),(R Z2911 u116 116)⟩,⟨⟨(R u1 Z408 1),Z4080,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1156 85),(R u121 Z2102 121),(R u127 Z3293 127)⟩,⟨Z543,(R u21 Z1461 21),(R u101 Z2322 101),Z3545⟩,⟨Z724,Z1728,(R Z2567 u58 58),Z3776⟩⟩,⟨⟨⟨Z161,Z3973,Z161,Z161⟩,Z1017,(R u101 Z1941 101),(R u121 Z2943 121)⟩,⟨⟨Z469,Z4105,Z469,Z469⟩,(R Z1205 u56 56),Z2158,Z3327⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1507,Z2377,Z3615⟩,⟨Z771,Z1761,(R u37 (R u21 Z2710 21) 37),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3914 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R u65 Z862 65) 85),Z1825,Z2797⟩,⟨⟨Z287,Z4006,Z287,Z287⟩,(R u85 Z1066 85),(R Z2035 u56 56),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z496,Z4135,Z496,Z496⟩,(R Z1309 u28 28),(R Z2220 u123 123),Z3439⟩,⟨Z645,(R Z1552 u96 96),Z2421,Z3668⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3935,(R u65 Z70 65),(R u65 Z70 65)⟩,Z923,Z1862,(R u127 Z2852 127)⟩,⟨⟨Z383,Z4032,Z383,Z383⟩,(R u85 Z1107 85),Z2061,(R u127 Z3245 127)⟩,⟨Z519,(R Z1340 u122 122),Z2271,Z3501⟩,⟨Z706,(R u37 (R u1 Z1672 1) 37),Z2485,Z3724⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3957 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u115 Z981 115),Z1905,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z440 65),Z4084,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1166 85),Z2117,(R u124 Z3301 124)⟩,⟨Z556,(R u85 Z1478 85),Z2361,Z3566⟩,⟨Z753,Z1735,(R (R Z2591 u116 116) u122 122),Z3783⟩⟩,⟨⟨⟨Z175,Z3981,Z175,Z175⟩,Z1029,(R u101 Z1985 101),(R u124 Z3097 124)⟩,⟨⟨Z473,(R Z4110 u56 56),Z473,Z473⟩,Z1220,(R Z2167 u122 122),Z3334⟩,⟨Z600,(R u32 Z1514 32),Z2382,Z3620⟩,⟨Z775,Z1774,(R u101 (R u85 Z2742 85) 101),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3920,(R u1 Z36 1),(R u1 Z36 1)⟩,Z883,(R Z1839 u44 44),Z2802⟩,⟨⟨(R Z298 u69 69),Z4013,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1076,Z2046,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z500,Z4142,Z500,Z500⟩,(R Z1313 u58 58),(R u124 Z2252 124),Z3452⟩,⟨Z657,(R u32 (R u27 Z1558 27) 32),(R u127 Z2427 127),Z3691⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3941,(R u1 Z91 1),(R u1 Z91 1)⟩,Z927,(R Z1869 u116 116),Z2893⟩,⟨⟨Z399,Z4039,Z399,Z399⟩,(R u85 Z1111 85),(R u57 Z2067 57),(R u127 Z3252 127)⟩,⟨(R u27 Z524 27),(R (R u27 Z1364 27) u28 28),(R u101 Z2304 101),Z3512⟩,⟨Z714,(R u101 (R u65 Z1698 65) 101),(R u121 (R u115 Z2516 115) 121),Z3757⟩⟩,⟨⟨⟨Z146,Z3963,Z146,Z146⟩,Z995,(R u37 Z1915 37),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z449 65),Z4088,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1171 85),(R (R Z2142 u46 46) u58 58),Z3317⟩,⟨(R Z563 u91 91),(R u85 Z1487 85),Z2369,Z3572⟩,⟨Z760,Z1752,(R u115 Z2636 115),Z3830⟩⟩,⟨⟨⟨Z180,Z3991,Z180,Z180⟩,(R Z1040 u116 116),(R u101 Z1996 101),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124)⟩,⟨⟨Z477,Z4116,Z477,Z477⟩,(R Z1230 u96 96),(R Z2191 u44 44),Z3341⟩,⟨Z605,Z1519,Z2389,Z3649⟩,⟨Z807,(R u115 Z1797 115),Z2770,Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3904,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z828 u96 96),(R u115 Z1810 115),Z2790⟩,⟨⟨Z185,Z3996,Z185,Z185⟩,(R u21 Z1050 21),Z2011,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z484,Z4124,Z484,Z484⟩,(R u57 (R u27 Z1248 27) 57),Z2196,Z3412⟩,⟨Z614,Z1544,(R u127 Z2411 127),Z3656⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3927,(R u1 Z44 1),(R u1 Z44 1)⟩,Z899,Z1845,(R u115 Z2839 115)⟩,⟨⟨Z335,Z4022,Z335,Z335⟩,(R u21 Z1083 21),Z2052,(R Z3205 u122 122)⟩,⟨⟨Z505,(R Z4155 u56 56),Z505,Z505⟩,Z1325,(R u124 Z2261 124),Z3465⟩,⟨Z671,(R (R Z1600 u91 91) u96 96),(R (R (R Z2457 u16 16) u44 44) u46 46),Z3712⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3948,(R u65 Z115 65),(R u65 Z115 65)⟩,Z936,(R u101 Z1889 101),(R Z2907 u116 116)⟩,⟨⟨Z404,(R Z4046 u56 56),Z404,Z404⟩,(R u21 Z1131 21),(R u121 Z2093 121),(R u127 (R Z3263 u123 123) 127)⟩,⟨(R u27 Z532 27),(R u124 Z1436 124),(R u101 Z2316 101),Z3521⟩,⟨Z721,Z1724,(R Z2563 u58 58),Z3763⟩⟩,⟨⟨⟨Z158,Z3970,Z158,Z158⟩,(R Z1013 u28 28),(R u101 Z1937 101),(R u121 Z2940 121)⟩,⟨⟨Z462,Z4100,Z462,Z462⟩,(R u32 Z1193 32),Z2152,Z3322⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u32 Z1501 32),Z2374,Z3596⟩,⟨Z766,Z1757,(R (R (R u115 Z2645 115) u116 116) u123 123),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3908,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R u1 Z842 1) 21),Z1821,Z2794⟩,⟨⟨(R Z270 u5 5),Z4000,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1061 85),Z2026,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z491,(R Z4129 u56 56),Z491,Z491⟩,(R u121 Z1280 121),Z2214,Z3434⟩,⟨(R Z640 u5 5),(R Z1548 u96 96),Z2417,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3931,(R u65 Z67 65),(R u65 Z67 65)⟩,Z906,Z1853,(R u127 (R u115 Z2849 115) 127)⟩,⟨⟨Z353,Z4026,Z353,Z353⟩,(R u85 Z1104 85),Z2057,(R Z3210 u122 122)⟩,⟨Z516,(R Z1337 u122 122),(R u124 Z2266 124),Z3495⟩,⟨Z701,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2462,Z3718⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3952,(R u65 Z126 65),(R u65 Z126 65)⟩,Z968,(R u101 Z1895 101),(R u57 Z2919 57)⟩,⟨⟨(R u1 Z417 1),Z4081,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1157 85),(R u121 Z2106 121),(R u127 (R u124 Z3295 124) 127)⟩,⟨Z545,(R u21 Z1467 21),Z2325,Z3546⟩,⟨Z740,Z1729,Z2586,Z3778⟩⟩,⟨⟨⟨Z164,Z3975,Z164,Z164⟩,Z1020,(R u37 Z1959 37),(R u121 Z2944 121)⟩,⟨⟨Z470,Z4106,Z470,Z470⟩,Z1214,Z2161,Z3328⟩,⟨Z594,(R u32 Z1511 32),Z2378,Z3616⟩,⟨Z772,Z1763,(R u37 (R u21 Z2719 21) 37),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3916,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R u65 Z868 65) 85),Z1828,Z2798⟩,⟨⟨Z288,Z4008,Z288,Z288⟩,(R u85 Z1068 85),Z2043,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z497,Z4136,Z497,Z497⟩,(R (R Z1310 u28 28) u58 58),(R Z2221 u123 123),Z3445⟩,⟨Z647,Z1553,(R u127 Z2424 127),Z3670⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3936 u56 56),(R u65 Z71 65),(R u65 Z71 65)⟩,Z924,(R Z1865 u116 116),Z2887⟩,⟨⟨Z392,Z4036,Z392,Z392⟩,(R u85 Z1108 85),Z2062,(R u127 Z3246 127)⟩,⟨(R u27 Z520 27),(R u27 Z1358 27),Z2276,Z3505⟩,⟨Z707,(R u37 (R u1 Z1677 1) 37),Z2486,Z3752⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3959,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z983 u91 91),(R u37 Z1906 37),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z441 65),Z4085,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1167 85),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u124 Z3302 124)⟩,⟨(R Z559 u91 91),(R u85 Z1481 85),Z2362,Z3568⟩,⟨Z754,Z1749,(R (R Z2593 u116 116) u122 122),Z3813⟩⟩,⟨⟨⟨Z176,Z3982,Z176,Z176⟩,Z1036,(R u101 Z1986 101),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124)⟩,⟨⟨Z474,Z4112,Z474,Z474⟩,Z1221,(R Z2168 u122 122),Z3335⟩,⟨Z601,(R u32 Z1515 32),Z2383,Z3632⟩,⟨Z776,(R Z1788 u51 51),(R u101 (R u85 Z2745 85) 101),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3921,(R u1 Z37 1),(R u1 Z37 1)⟩,Z894,(R Z1840 u44 44),Z2803⟩,⟨⟨Z300,Z4014,Z300,Z300⟩,(R u21 Z1077 21),Z2047,Z3187⟩,⟨⟨Z501,Z4143,Z501,Z501⟩,Z1315,Z2253,Z3454⟩,⟨(R Z666 u69 69),(R u32 (R u27 Z1559 27) 32),(R u127 Z2428 127),Z3696⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3942,(R u1 Z92 1),(R u1 Z92 1)⟩,Z929,(R Z1870 u116 116),Z2894⟩,⟨⟨Z400,Z4040,Z400,Z400⟩,(R u85 Z1112 85),(R u57 Z2070 57),(R u127 (R Z3258 u123 123) 127)⟩,⟨(R u27 Z528 27),(R (R u27 Z1365 27) u28 28),(R u101 Z2307 101),Z3514⟩,⟨Z717,(R u101 (R u65 Z1703 65) 101),Z2541,Z3758⟩⟩,⟨⟨⟨Z149,Z3964,Z149,Z149⟩,Z996,(R u101 Z1932 101),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z450 65),Z4092,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1180,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3318⟩,⟨(R Z564 u91 91),(R u85 Z1488 85),Z2370,Z3574⟩,⟨Z762,Z1753,(R u115 Z2639 115),Z3833⟩⟩,⟨⟨⟨Z181,Z3992,Z181,Z181⟩,(R Z1041 u116 116),(R u101 Z1997 101),(R u124 (R (R Z3103 u116 116) u123 123) 124)⟩,⟨⟨Z478,Z4118,Z478,Z478⟩,(R Z1232 u96 96),(R Z2192 u44 44),Z3351⟩,⟨Z606,Z1532,Z2391,Z3651⟩,⟨Z808,(R u115 Z1799 115),Z2771,Z3898⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
