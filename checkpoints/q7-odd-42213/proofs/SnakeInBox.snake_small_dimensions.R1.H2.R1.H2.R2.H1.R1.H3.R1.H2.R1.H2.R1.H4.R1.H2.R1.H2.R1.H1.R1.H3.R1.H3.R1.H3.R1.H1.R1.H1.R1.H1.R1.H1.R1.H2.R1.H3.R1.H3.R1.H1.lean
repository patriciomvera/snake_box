import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2469728 : Store4 := (node (node (node (node (node (lf 155653) (lf 17047216314) (lf 53332622934048) (lf 3211615)) (node (lf 1543675923) (lf 114912455614601) (lf 15638241481) (lf 139652339056726)) (node (lf 53328528777233) (lf 114912858284177) (lf 2023669) (lf 53328528777233)) (node (lf 11745419407) (lf 16846151899) (lf 141304291786976) (lf 11745419407))) (node (node (lf 11074183301) (lf 46734412128261) (lf 55531981545509) (lf 3309947)) (node (lf 5704491029) (lf 6241787981) (lf 139104396091597) (lf 5704491029)) (node (lf 1368103) (lf 6107603027) (lf 16443547861) (lf 1368103)) (node (lf 12483715218) (lf 105180088500219139439820828) (lf 3178773) (lf 12483715218))) (node (node (lf 13356032135) (lf 1630279) (lf 61029808365607) (lf 126454307012636)) (node (lf 117657878806662) (lf 15906480269) (lf 13503521126143398363182) (lf 117657878806662)) (node (lf 1532077) (lf 414377900465750036) (lf 17114816699) (lf 1532077)) (node (lf 16845873339) (lf 121510330736797) (lf 3211559) (lf 16845873339))) (node (node (lf 1155085) (lf 127008023109831) (lf 7047274597) (lf 125357748158536)) (node (lf 51131384569883) (lf 16040714383) (lf 62129856716849) (lf 51131384569883)) (node (lf 15906349229) (lf 122609976533143) (lf 69827243532351) (lf 15906349229)) (node (lf 8389107741) (lf 123710025195735) (lf 3211591) (lf 8389107741)))) (node (node (node (lf 1204357) (lf 4094042145) (lf 1013431976714698912) (lf 3309923)) (node (lf 10134659219) (lf 1044949476249747592) (lf 68727060930661) (lf 138553498501216)) (node (lf 10805813393) (lf 132505178579145) (lf 2007219) (lf 10805813393)) (node (lf 16040452239) (lf 68725987057755) (lf 3195139) (lf 16040452239))) (node (node (lf 1105927) (lf 125907840344261) (lf 486445941139456068) (lf 109960827043856)) (node (lf 14295408787) (lf 5167947789) (lf 139104127590573) (lf 14295408787)) (node (lf 15503581351) (lf 14430150867) (lf 2056315) (lf 15503581351)) (node (lf 294932) (lf 139103322218715) (lf 3293463) (lf 294932))) (node (node (lf 1188989884648439812) (lf 47833655336967) (lf 495453140528414758) (lf 1638472)) (node (lf 1319061) (lf 7449747535) (lf 132507192058063) (lf 1319061)) (node (lf 3288703013) (lf 990909030104334484) (lf 68727664902236) (lf 3288703013)) (node (lf 1548349) (lf 9298154428528259072156) (lf 3162411) (lf 1548349))) (node (node (lf 112710479093893) (lf 1035941177416278150) (lf 7584161893) (lf 139651399532616)) (node (lf 51131384569877) (lf 62127843434569) (lf 508966138500743216) (lf 51131384569877)) (node (lf 4228259887) (lf 1108003719927611542) (lf 69826371108926) (lf 4228259887)) (node (lf 138551150198956) (lf 140202833862863) (lf 3162443) (lf 138551150198956)))) (node (node (node (lf 2483101701) (lf 4026925088) (lf 1153045214430625952) (lf 3342701)) (node (lf 12013723795) (lf 745551) (lf 68727060930605) (lf 138553766936676)) (node (lf 123156108116112) (lf 132506252353737) (lf 2056419) (lf 123156108116112)) (node (lf 7583703057) (lf 53332555767885) (lf 3293443) (lf 7583703057))) (node (node (lf 4765048839) (lf 125907571875973) (lf 486445941139210276) (lf 126453501706256)) (node (lf 14295408773) (lf 14027432133) (lf 1135037413527748780) (lf 14295408773)) (node (lf 1368229) (lf 14430134419) (lf 8523833435) (lf 1368229)) (node (lf 507926) (lf 139103053766813) (lf 3326235) (lf 507926))) (node (node (lf 9731907717) (lf 12027736546106405347334) (lf 9076870068535266394310) (lf 1867876)) (node (lf 1270064576834273307) (lf 7449862223) (lf 132507191861423) (lf 1270064576834273307)) (node (lf 3020201997) (lf 1098999269653250196) (lf 9445872513900345131228) (lf 3020201997)) (node (lf 8389107771) (lf 53332690001999) (lf 3326251) (lf 8389107771))) (node (node (lf 95667176464518) (lf 44535120453701) (lf 132506789404901) (lf 131955623329876)) (node (lf 6936696433977169445004) (lf 62128917192781) (lf 9445818464107210014896) (lf 6936696433977169445004)) (node (lf 7449468967) (lf 6241869907) (lf 9445881521099733975230) (lf 7449468967)) (node (lf 516155) (lf 1144037465621479630) (lf 3293515) (lf 516155)))) (node (node (node (lf 4630814725) (lf 42336097181701) (lf 15504023779) (lf 3342703)) (node (lf 1220629) (lf 1794255) (lf 13429788191944442740780) (lf 139653412798566)) (node (lf 6778298373) (lf 8855378520966094717072) (lf 1728691) (lf 6778298373)) (node (lf 11879686289) (lf 53332555702301) (lf 3178761) (lf 11879686289))) (node (node (lf 11208351879) (lf 125908377182341) (lf 9003056068993060733092) (lf 116558702215196)) (node (lf 5838659591) (lf 15906480325) (lf 62129856897071) (lf 5838659591)) (node (lf 483373) (lf 51132995510293) (lf 17114833147) (lf 483373)) (node (lf 8254906427) (lf 139103322218701) (lf 3178789) (lf 8254906427))) (node (node (lf 1187977) (lf 113812943986823) (lf 9076870068535266164902) (lf 2080894)) (node (lf 119859250954395) (lf 14966972615) (lf 1080995317645164718) (lf 119859250954395)) (node (lf 12685025453) (lf 51682885648454) (lf 9335178535360133824700) (lf 12685025453)) (node (lf 8389107757) (lf 69825364418639) (lf 3227973) (lf 8389107757))) (node (node (lf 7674566190327676371080) (lf 468414498119122952) (lf 16175145191) (lf 125358687682646)) (node (lf 8117414155484147122316) (lf 62128917192721) (lf 1007715) (lf 8117414155484147122316)) (node (lf 11879702695) (lf 4501428942933745877018) (lf 141304359002353) (lf 11879702695)) (node (lf 8523341871) (lf 53332690051105) (lf 3244381) (lf 8523341871))))) (node (node (node (node (lf 155655) (lf 17047216302) (lf 53332622835744) (lf 3318163)) (node (lf 1812111379) (lf 1044949476249747652) (lf 16175145161) (lf 125359358771296)) (node (lf 6509830173) (lf 132506252353743) (lf 2056437) (lf 6509830173)) (node (lf 16040452263) (lf 9224371956933029675162) (lf 141304157569248) (lf 16040452263))) (node (node (lf 13221666949) (lf 11953940561512800755716) (lf 59930430971973) (lf 3342715)) (node (lf 5704425477) (lf 7315529805) (lf 139104396091565) (lf 5704425477)) (node (lf 6912598055) (lf 5704933395) (lf 17114783975) (lf 6912598055)) (node (lf 4093943829) (lf 105181121531399715726917660) (lf 3293461) (lf 4093943829))) (node (node (lf 7305658333200028598407) (lf 47834058006599) (lf 56631493189671) (lf 131951865233436)) (node (lf 1237141) (lf 1695823) (lf 13503584177088541343790) (lf 1237141)) (node (lf 1532079) (lf 50583239688212) (lf 16846119099) (lf 1532079)) (node (lf 12819325083) (lf 139103053717661) (lf 3227943) (lf 12819325083))) (node (node (lf 9887797112474236461060) (lf 118211393151111) (lf 57731273498697) (lf 126457259802696)) (node (lf 33537319477269) (lf 8781650092566125265038) (lf 508967238281003088) (lf 33537319477269)) (node (lf 15906218125) (lf 1108007568553951430) (lf 69827176546398) (lf 15906218125)) (node (lf 139100906021021) (lf 140202833862875) (lf 3227975) (lf 139100906021021)))) (node (node (node (lf 1204359) (lf 4161241136) (lf 1153045214564941984) (lf 3342691)) (node (lf 10403094675) (lf 1044949476249731208) (lf 62129722662989) (lf 139653010145376)) (node (lf 15100813469) (lf 114912724066449) (lf 2056439) (lf 15100813469)) (node (lf 1450033) (lf 53332555816989) (lf 3227907) (lf 1450033))) (node (node (lf 4764803079) (lf 112713432342661) (lf 486445941139456036) (lf 116557896908816)) (node (lf 117108525670547) (lf 7315628109) (lf 130307497500845) (lf 117108525670547)) (node (lf 15503515783) (lf 14698586323) (lf 8523849851) (lf 15503515783)) (node (lf 4026826772) (lf 123709890977949) (lf 3162395) (lf 4026826772))) (node (node (lf 1122439) (lf 56630687948871) (lf 468430992672604198) (lf 1736788)) (node (lf 87970997764232) (lf 6375989319) (lf 132507192058031) (lf 87970997764232)) (node (lf 4094042157) (lf 1098999269653364884) (lf 68727664902204) (lf 4094042157)) (node (lf 499771) (lf 1826911) (lf 3195179) (lf 499771))) (node (node (lf 918828891648401540) (lf 1035945575462789254) (lf 62129454227529) (lf 117661971955796)) (node (lf 88521223397525) (lf 62128917192783) (lf 132507192107217) (lf 88521223397525)) (node (lf 7449485359) (lf 1108007568553853078) (lf 141304358985967) (lf 7449485359)) (node (lf 138551150198940) (lf 140202699612375) (lf 3195211) (lf 138551150198940)))) (node (node (node (lf 4630585349) (lf 1613893) (lf 1859683) (lf 3211631)) (node (lf 14161207443) (lf 181425459019852) (lf 68726792429645) (lf 139653278580836)) (node (lf 1351717) (lf 132505178546321) (lf 2056403) (lf 1351717)) (node (lf 11216124826914795126800) (lf 68725987057749) (lf 3318163) (lf 11216124826914795126800))) (node (node (lf 10134560903) (lf 125908377247941) (lf 9003074085041039229124) (lf 138548129792016)) (node (lf 117108525670533) (lf 14832771277) (lf 1957999) (lf 117108525670533)) (node (lf 1351817) (lf 14698569875) (lf 8523833403) (lf 1351817)) (node (lf 311318) (lf 123709890928845) (lf 3178785) (lf 311318))) (node (node (lf 110510650499205) (lf 12027736550504854511622) (lf 9076870068535266394278) (lf 1884262)) (node (lf 120407060603027) (lf 14027448519) (lf 140203773452495) (lf 120407060603027)) (node (lf 7315234853) (lf 1761367) (lf 9445872513900345131196) (lf 7315234853)) (node (lf 499757) (lf 69825498701911) (lf 3244337) (lf 499757))) (node (node (lf 113261375774854) (lf 57729259987013) (lf 128108608659657) (lf 138552693194836)) (node (lf 8117288054694580748428) (lf 62128917192777) (lf 9445818464107209818288) (lf 8117288054694580748428)) (node (lf 4228243471) (lf 8255152219) (lf 9445881521099197104318) (lf 4228243471)) (node (lf 8523341883) (lf 1144036915530088654) (lf 3342667) (lf 8523341883)))) (node (node (node (lf 10000343173) (lf 55531042054213) (lf 1876069) (lf 3252619)) (node (lf 1946329107) (lf 14631420108) (lf 139104396091621) (lf 138554572243056)) (node (lf 1315106069726666756) (lf 8855446076609906966672) (lf 9224480056518695862450) (lf 1315106069726666756)) (node (lf 16174686381) (lf 68725987057693) (lf 3211529) (lf 16174686381))) (node (node (lf 13355835527) (lf 954875284611965060) (lf 9003074085041038983332) (lf 117658213859356)) (node (lf 1252047976952643590) (lf 13758931085) (lf 69826572574799) (lf 1252047976952643590)) (node (lf 483375) (lf 50583239802948) (lf 16980599003) (lf 483375)) (node (lf 549473243426676762) (lf 123709890863261) (lf 3227941) (lf 549473243426676762))) (node (node (lf 13490069641) (lf 127008023060679) (lf 9076870067985174806694) (lf 116561655005256)) (node (lf 119859250946194) (lf 16040714439) (lf 1144046262788145326) (lf 119859250946194)) (node (lf 15906250925) (lf 51682885648406) (lf 9445872510601273245884) (lf 15906250925)) (node (lf 8389107741) (lf 12913153249393756520526) (lf 3293509) (lf 8389107741))) (node (node (lf 7674638247921714299016) (lf 468418346611163144) (lf 15638257865) (lf 126458199326806)) (node (lf 8117414157133615890572) (lf 101553901283135817486237712) (lf 1007699) (lf 8117414157133615890572)) (node (lf 12819243183) (lf 14967087323) (lf 141304359002337) (lf 12819243183)) (node (lf 8523341883) (lf 53332689952801) (lf 3277149) (lf 8523341883))))) (node (node (node (node (lf 141838207991812) (lf 4228358177) (lf 53332488618016) (lf 3342687)) (node (lf 5570224147) (lf 936859236700815496) (lf 1080992019110461640) (lf 126458870415456)) (node (lf 6509830161) (lf 132505178595473) (lf 2007267) (lf 6509830161)) (node (lf 12819226767) (lf 1810525) (lf 3162371) (lf 12819226767))) (node (node (lf 13221798021) (lf 11953940565911115702276) (lf 57731139018789) (lf 85771570872336)) (node (lf 10182981046450943836164) (lf 6241755205) (lf 132507057627309) (lf 10182981046450943836164)) (node (lf 6912532487) (lf 6107619411) (lf 17114783959) (lf 6912532487)) (node (lf 491556) (lf 105181121517887267174711324) (lf 3211543) (lf 491556))) (node (node (lf 1122313) (lf 56630151028807) (lf 61029808136231) (lf 138548935098396)) (node (lf 1319063) (lf 5436465223) (lf 13503584176538181550126) (lf 1319063)) (node (lf 12483674284) (lf 121510330671253) (lf 2072701) (lf 12483674284)) (node (lf 12550824091) (lf 139103053652125) (lf 3309863) (lf 12550824091))) (node (node (lf 86321394720901) (lf 127008023044231) (lf 7584161895) (lf 131954818023496)) (node (lf 51129505521685) (lf 1712209) (lf 508967238281003056) (lf 51129505521685)) (node (lf 1433647) (lf 999917328870719638) (lf 69827176546366) (lf 1433647)) (node (lf 139100905906333) (lf 123710025162959) (lf 3293511) (lf 139100905906333)))) (node (node (node (lf 9798992004) (lf 4161241120) (lf 9445746397716005126304) (lf 3178861)) (node (lf 12013707411) (lf 647245) (lf 62129722662957) (lf 126459138850916)) (node (lf 123705863938193) (lf 132506252353741) (lf 2023651) (lf 123705863938193)) (node (lf 7583703087) (lf 68725718605909) (lf 3252619) (lf 7583703087))) (node (node (lf 2617434119) (lf 125908377215173) (lf 468429893160960036) (lf 117657408552976)) (node (lf 10537312389) (lf 6241755149) (lf 1080994217999302828) (lf 10537312389)) (node (lf 126455515504774) (lf 14295916691) (lf 8389615707) (lf 126455515504774)) (node (lf 4228177943) (lf 139103053766869) (lf 3195163) (lf 4228177943))) (node (node (lf 13490004103) (lf 56630687883271) (lf 495453140528185382) (lf 1753174)) (node (lf 1270046982634954770) (lf 7449731143) (lf 140203907735759) (lf 1270046982634954770)) (node (lf 7315267629) (lf 1098995421161226388) (lf 68727664771132) (lf 7315267629)) (node (lf 8389107771) (lf 53332690034775) (lf 3244331) (lf 8389107771))) (node (node (lf 918828892453707908) (lf 1035945575865442438) (lf 7047258185) (lf 123159530176596)) (node (lf 103914654638235) (lf 53331750395977) (lf 132507192107185) (lf 103914654638235)) (node (lf 4228243495) (lf 9076798001593970114710) (lf 9445881521099734106334) (lf 4228243495)) (node (lf 138551150084252) (lf 140202699579599) (lf 3244363) (lf 138551150084252)))) (node (node (node (lf 2483200005) (lf 46734412161093) (lf 6913040483) (lf 3244399)) (node (lf 12013756563) (lf 1695949) (lf 13429734148748914294828) (lf 131956831289446)) (node (lf 3020201989) (lf 132506252353681) (lf 1859795) (lf 3020201989)) (node (lf 11879702673) (lf 53332555767837) (lf 3326211) (lf 11879702673))) (node (node (lf 13355786375) (lf 117111747289221) (lf 9003074085041039229092) (lf 1277980)) (node (lf 1237015) (lf 15906513101) (lf 69826572574823) (lf 1237015)) (node (lf 1908913) (lf 1744981) (lf 8255135803) (lf 1908913)) (node (lf 8254890043) (lf 139103322218709) (lf 3211553) (lf 8254890043))) (node (node (lf 1122437) (lf 118211393167559) (lf 8781695141208057757862) (lf 1966192)) (node (lf 120409073885339) (lf 14966989007) (lf 140203773452463) (lf 120409073885339)) (node (lf 7315365933) (lf 52232641470487) (lf 9445872513900345000124) (lf 7315365933)) (node (lf 499741) (lf 69825498701903) (lf 3350935) (lf 499741))) (node (node (lf 2951695233922430500872) (lf 57729796874311) (lf 15638257893) (lf 139652204838996)) (node (lf 8117414157133615939732) (lf 53331750363153) (lf 9445818464106941382832) (lf 8117414157133615939732)) (node (lf 7449600047) (lf 8255168603) (lf 9445881518900173848766) (lf 7449600047)) (node (lf 516143) (lf 1843297) (lf 3342673) (lf 516143)))) (node (node (node (lf 13221568645) (lf 46734143692805) (lf 59930162520133) (lf 3187075)) (node (lf 5704425491) (lf 1679437) (lf 132507057823949) (lf 139654083887216)) (node (lf 15369347237) (lf 1728595) (lf 16980549861) (lf 15369347237)) (node (lf 16174686353) (lf 68725718556749) (lf 3293449) (lf 16174686353))) (node (node (lf 11208417415) (lf 1026932878649892996) (lf 1892455) (lf 123155772080156)) (node (lf 14429642899) (lf 15906611405) (lf 69826572574767) (lf 14429642899)) (node (lf 163831125229612) (lf 50583239802900) (lf 16980598971) (lf 163831125229612)) (node (lf 12819341499) (lf 139103322218653) (lf 3309861) (lf 12819341499))) (node (node (lf 13490069641) (lf 118210990497927) (lf 1908841) (lf 117661166649416)) (node (lf 1286173) (lf 13893165199) (lf 1974385) (lf 1286173)) (node (lf 12684992677) (lf 47834259308566) (lf 2089087) (lf 12684992677)) (node (lf 4094009373) (lf 12913288357932669026382) (lf 3342661) (lf 4094009373))) (node (node (lf 7674638256168252850312) (lf 468418346611146760) (lf 132506789388489) (lf 131955757547606)) (node (lf 1318945) (lf 123709085573321) (lf 811091) (lf 1318945)) (node (lf 11879702671) (lf 16846135515) (lf 141304358904033) (lf 11879702671)) (node (lf 8523341871) (lf 53332555735073) (lf 3293533) (lf 8523341871))))) (node (node (node (node (lf 1106053) (lf 4228259873) (lf 1153045214564942032) (lf 3228003)) (node (lf 369309464572100627) (lf 1044945627757707400) (lf 1941613) (lf 131956428636256)) (node (lf 1297089471455658000) (lf 123709085556937) (lf 2007251) (lf 1297089471455658000)) (node (lf 16040583343) (lf 53332555817045) (lf 3187075) (lf 16040583343))) (node (node (lf 7231862348606289805445) (lf 117111747322053) (lf 59930162274341) (lf 1179664)) (node (lf 10537312403) (lf 7315497029) (lf 139104127590605) (lf 10537312403)) (node (lf 1324114368627269638) (lf 5839151123) (lf 16577781975) (lf 1324114368627269638)) (node (lf 491540) (lf 123709890978005) (lf 3277079) (lf 491540))) (node (node (lf 1188959098322862084) (lf 56630687899719) (lf 495453140528414790) (lf 139648446742556)) (node (lf 1237129) (lf 6376005711) (lf 140203907735783) (lf 1237129)) (node (lf 1417261) (lf 1098999269653364932) (lf 68727732019293) (lf 1417261)) (node (lf 9224227824150620029082) (lf 9298167940976811278492) (lf 3326247) (lf 9224227824150620029082))) (node (node (lf 112710479126669) (lf 963883583378350214) (lf 7047274569) (lf 138551887888456)) (node (lf 51131384602653) (lf 53331750412361) (lf 508967238012370992) (lf 51131384602653)) (node (lf 3288719399) (lf 1108007568553951382) (lf 69827176415294) (lf 3288719399)) (node (lf 103916332482716) (lf 140202833862871) (lf 3342663) (lf 103916332482716)))) (node (node (node (lf 1409359877) (lf 4161142816) (lf 1153045214564843680) (lf 3309933)) (node (lf 10403111059) (lf 745549) (lf 68727060930637) (lf 131956697071716)) (node (lf 15100813457) (lf 132505178579089) (lf 2023635) (lf 15100813457)) (node (lf 7583703085) (lf 68725718605853) (lf 3260675) (lf 7583703085))) (node (node (lf 4764917767) (lf 117111478853765) (lf 486444291670442020) (lf 125353990062096)) (node (lf 14295474325) (lf 3984911095072614285324) (lf 1135039063399170220) (lf 14295474325)) (node (lf 11879637157) (lf 14698602707) (lf 8389615675) (lf 11879637157)) (node (lf 507942) (lf 121510733455517) (lf 3293467) (lf 507942))) (node (node (lf 9731907717) (lf 12027664488512367419398) (lf 131407277777095) (lf 1835104)) (node (lf 1270064574820999186) (lf 5302181903) (lf 140203907735727) (lf 1270064574820999186)) (node (lf 4094009381) (lf 9003002017000365523092) (lf 68726725247036) (lf 4094009381)) (node (lf 4094124061) (lf 69825498701915) (lf 3309867) (lf 4094124061))) (node (node (lf 96216999387271) (lf 1646665) (lf 7584161865) (lf 126458065109076)) (node (lf 103914654638229) (lf 62127843418185) (lf 9445818464107210014928) (lf 103914654638229)) (node (lf 3154436111) (lf 6376104027) (lf 9445881521099734106302) (lf 3154436111)) (node (lf 1564735) (lf 1008928926708973774) (lf 3260747) (lf 1564735)))) (node (node (node (lf 4630683653) (lf 55530505183301) (lf 194620404039779) (lf 3285391)) (node (lf 7748434236364146507923) (lf 1794253) (lf 13429788193594314162220) (lf 138553901154406)) (node (lf 6778363941) (lf 8855446076609906966728) (lf 1859763) (lf 6778363941)) (node (lf 16174686383) (lf 68725987057741) (lf 3350935) (lf 16174686383))) (node (node (lf 10134610055) (lf 125907840311429) (lf 8707908163813707907236) (lf 109961632350236)) (node (lf 5838659603) (lf 14832738501) (lf 62129856897103) (lf 5838659603)) (node (lf 1044931881714614408) (lf 51132995624981) (lf 13946306041455445753914) (lf 1044931881714614408)) (node (lf 4228341787) (lf 123709890928797) (lf 3244321) (lf 4228341787))) (node (node (lf 13490004101) (lf 127007486189767) (lf 9076843046387410583718) (lf 2064508)) (node (lf 102265051635858) (lf 16040730831) (lf 140203773255855) (lf 102265051635858)) (node (lf 3984766962290204639244) (lf 52232641372183) (lf 9445872513899808129212) (lf 3984766962290204639244)) (node (lf 1024061) (lf 69825364451415) (lf 3178821) (lf 1024061))) (node (node (lf 6493974569610265067656) (lf 468418346611163204) (lf 132506789404873) (lf 123159664394326)) (node (lf 8117414157133615939724) (lf 62127843385361) (lf 9445818463007429755056) (lf 8117414157133615939724)) (node (lf 4058562945784431820814) (lf 6376087579) (lf 9408965512754617893054) (lf 4058562945784431820814)) (node (lf 1040447) (lf 53332690051153) (lf 3178845) (lf 1040447)))) (node (node (node (lf 13221601413) (lf 55531042086981) (lf 59930162520101) (lf 3219847)) (node (lf 1946329093) (lf 5436448837) (lf 132507057823917) (lf 139654889193596)) (node (lf 15369281669) (lf 5839167571) (lf 16980549845) (lf 15369281669)) (node (lf 12550824083) (lf 68725718556701) (lf 3244301) (lf 12550824083))) (node (node (lf 13355901063) (lf 1026937276964839556) (lf 57731273252903) (lf 125354795368476)) (node (lf 14429642887) (lf 14832738445) (lf 69826438291535) (lf 14429642887)) (node (lf 1433773) (lf 46734747664404) (lf 17114816731) (lf 1433773)) (node (lf 12685107355) (lf 139103053717709) (lf 3326245) (lf 12685107355))) (node (node (lf 1646729) (lf 127007083520135) (lf 62129454243941) (lf 123158724870216)) (node (lf 18143888236565) (lf 16040845519) (lf 62129856946225) (lf 18143888236565)) (node (lf 15906218149) (lf 51682885550102) (lf 69827243663455) (lf 15906218149)) (node (lf 8389107757) (lf 12913288357382577635406) (lf 3162439) (lf 8389107757))) (node (node (lf 7674638256168252833928) (lf 114912455614661) (lf 16175145189) (lf 138552827412566)) (node (lf 2214830097) (lf 132505178595529) (lf 8188084306) (lf 2214830097)) (node (lf 12819226791) (lf 14832853147) (lf 141304224686305) (lf 12819226791)) (node (lf 12819316910) (lf 53332622934096) (lf 3342685) (lf 12819316910))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd62350c24706b1 0x159a351c24b07a2 0xc7c1ad46a58a56 0x152427d833a8d4f) (w 0x1aae27d85668d53 0x155e2ad85030aad 0x156e29283ed06c5 0x10de21b85050875)) (q (w 0x161c21dc5b90235 0x1592356c0050b0a 0x144c2b646af896a 0x8c11e46b18a1e) (w 0x15441a3834b0936 0x1ace195851f0a76 0x3ae075808b01ad 0x3cc07d81bf01b5))) (q (q (w 0xd44283834881b7 0x1544289834a8693 0x14e42a843518a3e 0xc7c19e46b58a3e) (w 0x1ae629283668d6f 0xdaa35dc52b0a99 0x9541b2c3650a1e 0x8bc1a6436b87ca)) (q (w 0x1afe20a84468d7b 0x1552360c61f0bd5 0xc7c1ac46c38a72 0x1b1e12e80428d8b) (w 0x10b2364c4fd06b1 0x120421946cb89fa 0x1b3e12d84568d9b 0x158a368c25b06d1)))) (q (q (q (w 0x89c1a346d38a56 0x1b5e18f833e8dab 0x154a36cc52b0ac9 0x9741b246db8a72) (w 0x1b7e0fb85668dbb 0x15ec36146e18a56 0x1b9623086828dc7 0x6ba2d6c61f0b59)) (q (w 0xd220b7c17302de 0xc442084173844e 0x1ba60f7820e8dcf 0x16a2375c49b0aad) (w 0x180c2f845938b26 0x16a609e82930b9e 0x32376c4cf0289 0x165c2e846ef84ba))) (q (q (w 0x1aac1ac45d1827a 0x1bce25a85688de3 0x1bd61e1851f0695 0x1bde14382b10511) (w 0xf1437cc4a10aad 0xf0405583488df7 0x42c32746fd844e 0x1b761f086dc8dff)) (q (w 0xe0a380c5310acd 0xee420347038a76 0x173e2e7813c8e0b 0xe0a383c2b70535) (w 0x15a2069c33301a6 0x1aac1ad47098966 0x2fc05e800c8e17 0x1972387c64d0e1b))))) (q (q (q (q (w 0x69a388c26104ae 0xf040b9471383aa 0x1c5e0fb81ae8e2b 0x146a38cc1910421) (w 0xbcc20145438a86 0x1c760eb854c8e37 0x1c7e14986c10c25 0x14e42b647218982)) (q (w 0x1c9630d858a8e47 0x12ba393c0050b9a 0x1ca6219843902be 0xa4c00287250bd9) (w 0x1cae30d85ec8e4b 0xd62215c4f90855 0x86c19d472d87a6 0x1cc618f872c8e5f))) (q (q (w 0x10d2399c4a70865 0x7940a24735894e 0x60403941e583c6 0x16562cb85948e6f) (w 0x10a2098c1310871 0x10ca2cbc33b09fa 0x152239cc33b0426 0x14ec28d473b8a56)) (q (w 0xe54050833c8e7b 0x1d0610d83428e7f 0xa6a3a1c1d7034d 0x13d427882d3094a) (w 0x13d40ad84ee894b 0x1d160eb820c82b7 0x1d1e277815b0961 0x8423a4c5410289)))) (q (q (q (w 0xb94202474b83ae 0x14ac1c9871c8e9b 0x16342c580048e3b 0x163624485488b17) (w 0x5123a7c2a70a91 0x1c9c09e47518252 0x1d4e17a84048e4f 0x4f23aac2f304ed)) (q (w 0x13e421445cd8b9a 0x17b62f682928eaf 0xcec3acc4fb0a99 0x86c23582768eb7) (w 0x1d7e0a081fe8ebb 0x682255c4ab0869 0x12a421a4095812a 0x1d861c8833a8343))) (q (q (w 0x16162c385850009 0x15ba2c3c52b0b19 0xc7c1ae458d8a72 0x2641c2834a8ec7) (w 0x1d9e11c84388ecb 0x8322d5c61d0b55 0x1dae2bb876983de 0x1dc03e8067062d)) (q (w 0x13c03c43178212 0x1db602c807c809f 0x69a3b7c3c30695 0x1dce0f087718142) (w 0x152a3bac32906cd 0x1802248c49103be 0xf7c360c2930d82 0x13e032804e87bf)))))) (q (q (q (q (q (w 0xd623bbc1bf03d1 0xf4c32c477989f6 0x1db60ce876c8ef7 0x7ae0f5814103d9) (w 0x13c20f6c1d70a95 0x111a3bec4f5056a 0xe7c19e477f89fa 0x1e0e1f283628f03)) (q (w 0x1e1619783e106c5 0x112a3c3c2db09b5 0xe14203478989fa 0x1e3627c84468f17) (w 0x1e3e18183e5081d 0xd723c8c4890a95 0x91c1af47938f12 0x1e5e24d85528f2b))) (q (q (w 0x10423ccc52308ad 0x1654002479b856a 0x1e761f383648b2b 0x15da3cfc3e70d71) (w 0xbdc27447a18966 0x91c20a844a8f47 0xc4423b82888f4b 0x1ea61da834a8f4f)) (q (w 0x11423c0c0a10f01 0x133c3a447ab8832 0x17623d6c5750ae2 0x1cae11182930e56) (w 0x15ce2b9850b0ae9 0x15d6333821b0d21 0x25201cc0390e6d 0x147439a4095838a)))) (q (q (q (w 0x68628e81a0838b 0x1d9a027c109009d 0x118c3d247358a42 0x16462c880048e6f) (w 0x122c4c5890009 0x172409e40058b1e 0x4f62e5813c8b1f 0xa4a2e4c5e90525)) (q (w 0x17bc14945cb8bd6 0x17ae2f882928bd3 0x105a149c5f30525 0x182c20b45ef8c0e) (w 0x105e30484168be3 0x14da2f9c6230a6d 0x18742ef45378c42 0x163e30e858e8bbf))) (q (q (w 0x16222e4c61d0b91 0x187c09e45898c3e 0x172e30f85ca827b 0x170a2ddc61b0b75) (w 0x186c2ec45c38c36 0x178e30d85e28bb3 0x122f7c61b0bdd 0x185c2f440058c2e)) (q (w 0x1676301859c8bd3 0x16ba2d1c6030b45 0x180c2ed45af8c06 0x179630185e48bb7) (w 0x16422fec6030bf9 0x180c2f545918c06 0x16fe2ea85be8bd7 0x171a2d8c5d50b61))))) (q (q (q (q (w 0xa5c35945c78baa 0x180e1f4829a8bab 0x181e0ea81d70c89 0x11f418882310515) (w 0x182e0ea82108c13 0x13dc29e819b03cd 0x147424d85570aa2 0xc34277461788fe)) (q (w 0xf8c301461b893a 0x18760b085548c07 0x120c144461f895a 0x13c2311c3110c43) (w 0x7fa359c479098e 0x14e43918571030e 0x1e960c8820e8ecf 0x1ebe34984690d39))) (q (q (w 0x1ec6334846d0d25 0x1ece328846d0c91 0x1ed6234846f0cc1 0x1ede23084690d29) (w 0x101a30fc61f0aa1 0x1eee1f487b98606 0x14e41a382b90c3d 0x1ef61da851f0d6a)) (q (w 0x1efe348846d0ccd 0xd3a3d1c46f0f45 0xc8439247c18426 0xbcc13e47c38646) (w 0x1f1e29c85708f8b 0xa4a380c3cf0e01 0x1262175c2eb05e2 0xcea3e4c5eb0c1e)))) (q (q (q (w 0xf3c20047cb870e 0x14943e347cd870e 0x1f4615e84ac8f9f 0x156a3e9c2590509) (w 0xefc36a47d584aa 0x105425a84468faf 0x194029807e8fb3 0x1f761c2833c8fb7)) (q (w 0x14c14d830100fd 0xbc4202405380ca 0x1f8616884e28fbf 0x1e423f1c4890851) (w 0x14bc2a647e58a56 0x1fa629285768fcf 0x1fae0b4816b0ac9 0x1fb60b4816b0ad1))) (q (q (w 0x18362e4860d092d 0x6ba3f7c14d0546 0xd8a3f8c16902ce 0x1c8a3f9c52704b6) (w 0x52c2a747f58af2 0x7360e687e68297 0x111a225c02f0895 0x112a3f3c2cb05a2)) (q (w 0x131c27a444b805a 0x1fe620a84288fef 0x1fee15282ab0861 0x1ff60f985330acd) (w 0x11423ffc2ab0851 0x2006263847704b6 0x832401c4150895 0x107c27f48058392))))))) (q (q (q (q (q (q (w 0x1d5c2a545478a8e 0x33e2d680ce8eaf 0x160a0a5c14d0295 0x16b62b88577098e) (w 0xd92403c3290da1 0x1592404c2410796 0x1334391480b8a66 0x18941e18632901b)) (q (w 0x1b0e2bc86c28c67 0x203e23b84c708a5 0x16a2408c5110aed 0xc8419d48138ffa) (w 0x205e29e8558902b 0xa223f9c3290fe5 0xadc11e481984b6 0x116240dc34b069a))) (q (q (w 0x1c1c1a6481d8996 0xf3c2f547078696 0xf3c2f6481f87aa 0xc843e543cf87aa) (w 0x20861cd84008f97 0x208e1b6851508ad 0xa1a412c2550535 0x6c211fc6f7047e)) (q (w 0x74141482783ee 0x61c26c48298512 0x1f3e3e787231057 0x32416c0330509) (w 0x13343a3482f8662 0x12841df86b48e8f 0x9dc16584029063 0x91413b483385ce)))) (q (q (q (w 0x1f9e3f38402848b 0x183a127c031049d 0x20d624a82230bb6 0x55619e8155002e) (w 0x4da41bc52d0a99 0x48c0d74839825a 0x4940d9483b83ea 0xb241628446907b)) (q (w 0x130a3f3c7e70593 0x121c2a7483f8c26 0x210e1f583629083 0x9a2400c5251001) (w 0xd84133484585b6 0x49a423c03f05b2 0x7dc10648498172 0x213616e826c9097))) (q (q (w 0x80610081430405 0x1542101c2d904d9 0xed41a4484f8afe 0x214e24d855090a3) (w 0x10a242ac21b04f1 0x1340064857890e 0x16142eb822290b3 0x1e263c486a08baf)) (q (w 0xda242dc4190869 0x54c306485d8652 0x2186194834690bf 0x155a431c22d068d) (w 0x52c1084865876a 0x106428d414b83b2 0xd1c011834a83b3 0x21a6188840690cf))))) (q (q (q (q (w 0x21ae059822f0691 0x1142436c3150819 0x21be29184d304ae 0x21c629184c70ad9) (w 0x1c4a034c06901b5 0x8c414248738142 0x21de293836890eb 0xd32368c5270da1)) (q (w 0xf0c2ac4879845a 0x16ec08d487b8a3e 0x1ea628f87a890fb 0x21fe1a582b70699) (w 0x156a440c1d70349 0x12cc223488384c2 0x221e1d98348910b 0x22261b1803f06cd))) (q (q (w 0x10d2131c26306c9 0x8ec21c488b8936 0x223e01e8368911b 0x8f624d84a10479) (w 0x20ae2b6882b0ae1 0x69a370c3d30dc1 0x148443c48918132 0x1f5e28f87d690f3)) (q (w 0x2bc3b748938652 0x2256194876f8a3e 0x214a44bc25f050d 0x144c44448538a3a) (w 0x1e6c2ab48998a16 0xc1c11482848f37 0x227611683489137 0x1b761b586dd0535)))) (q (q (q (w 0x13ca44fc3e7080d 0x2fc13148a182f6 0x182602b860884c7 0x2fc12e889b0db9) (w 0x58c257489b809a 0x229619688789147 0x1c0a453c4190871 0x11406548a987c2)) (q (w 0x1e5e28e87969157 0xe0a456c1f70415 0x15ca457c3e30a7e 0x1162458c2d505ae) (w 0x2222459c52704b6 0xcc436848b5865e 0xc3c033807e8da3 0x22de0898436861f))) (q (q (w 0x832268c4d109e1 0x9a41b148b98206 0x22f619783669177 0xa2a45fc5150865) (w 0x2a445248c18622 0x156424384e8914b 0x126c2bc85509187 0xd1a462c51d0a72)) (q (w 0x1ad2463c3b50a3e 0x155a464c3b50af6 0xf2c20448cb837a 0x16762ce8046919b) (w 0x1d1a406c3e91019 0x1d1e2be82950606 0xd941b38265105d 0x2b4006482f8a4e)))))) (q (q (q (q (q (w 0x20439348cf814e 0x6bc41d81b303e2 0x132c0cb84f091a3 0x1142469c55703ca) (w 0x149c13348d58a46 0xa4a46bc45308aa 0x201a46cc2ab06de 0x148c22c48078a4e)) (q (w 0x7f42d448db898e 0x41431348dd83f6 0x5140f2881691bf 0x2740518594902f) (w 0x238e1c9875a91c3 0x22a61d4832f1151 0x239617e83070535 0x239e233846f0d29))) (q (q (w 0x15440b081bd0289 0xcbc42148e98aaa 0x77c2a648438a4a 0x23b619c81a691d7) (w 0x173236ac3b30da9 0x54c2a7487d90fa 0xd72477c1df034a 0x23c605c81b30062)) (q (w 0x1c2e0fb83d30e15 0x1632479c5e30c29 0x156247ac4c70a46 0x8441c284870392) (w 0xbe4082840509d2 0xae411d48f78322 0x23ee1c986b691f3 0x130a40ec1291039)))) (q (q (q (w 0x58c256471f8e3e 0xe443ef48fd8582 0x23fe02f80ca8fbf 0x100a16ac2d50821) (w 0x904143490185ca 0x1b4605e86d09207 0x13da482c0250475 0x1e6a483c4a1061a)) (q (w 0xc54207479b8772 0xca43d44909821e 0xb0616088a29217 0x1eea451c57911e9) (w 0x118440147bb8afa 0x218e29088629007 0x175240ec4791039 0x117c3ec45d5875a))) (q (q (w 0x1ef62bd87bc88bf 0x1f8a3e7c5250f9d 0x148c2d647d988d2 0x1f8e23c88d28b5b) (w 0x115622a850d08b1 0x116631784610c61 0x234e1c383910525 0x155c47ac8fd01f5)) (q (w 0x16542f884fe91fb 0xd6c1248247016e 0xc7c10d821d06b2 0x6a2486c31f0676) (w 0x15ec391490f8232 0x21b62be886c9223 0x24123eec7dd0aa1 0x23844694913856e))))) (q (q (q (q (w 0x111a48ac72f067e 0x246620a8917848e 0xd6413b831d0f81 0x172c30083dc8f83) (w 0x2476123835c9237 0x13f410b848b0851 0x248605b81b2923f 0x1d3e1ce874f0675)) (q (w 0x9ea491c1710989 0x1b1612186c5058e 0x1992492c77b0c99 0x249e3da868f08da) (w 0x2492215c42b0f21 0x144c28783cb0ae2 0x189c08086348f23 0x10a40a984968203))) (q (q (w 0x102a24bc4fd085a 0xeec20642d585aa 0x5c42734929861a 0x5343e4492b82ce) (w 0x2ea3e4c4e309ce 0x24b60d881af005a 0x24be01e804106c9 0x24c6019803506c9)) (q (w 0x1e16293825b0f09 0x158e29883d70ac5 0x16a22f3c5e704a1 0x1542499c3d707b2) (w 0x100249ac61f0952 0xd6a49bc4030542 0x17140934939816a 0x17a42fd493b8b22)))) (q (q (q (w 0xfc61bd83f0927b 0x139a49fc3d90ad1 0xf4c2b4494185e6 0x128418484ee9287) (w 0x20860818820928b 0x251e09181fd035d 0x25260b1816101f5 0x252e05f89310195)) (q (w 0x2fc49789310d8d 0x17242fb83a08d8f 0x69c00a86ac8743 0x5c40d745f7834a) (w 0xe3446e85a90db2 0x7460ef81d1073a 0x11b419f81a30861 0x90c1ac46d98436))) (q (q (w 0x23842f848dd87b2 0x79a497c2470492 0x6924a6c13f0286 0xf342f6494f822e) (w 0x854392495187a2 0x8bc058834892a7 0x255e238845292ab 0x24324acc171024d)) (q (w 0x179a486c52b07a6 0x2dc1ad45e78b2a 0x2576054800c92b7 0x22e011808b0019) (w 0x219a463c329118d 0x257e1da851f0652 0x25862e0814f0279 0x17424b1c3850675)))))))) (q (q (q (q (q (q (q (w 0x234c4b2c1cb03a6 0x25a635586a092cf 0x22ea02dc05b0511 0x91c3c4496b9112) (w 0x93405c87928f13 0x14b41c68548849b 0x223e020888e8f27 0x152a4b6c1130349)) (q (w 0x44c0d5496f8a56 0x1a8427e891692e3 0x25ce01d826889fb 0x16424bac21b067d) (w 0xa9420248039006 0x10124bbc2ed04fa 0x25e617682170ffe 0x15224bdc1f31015))) (q (q (w 0x82a2a4c52d06de 0x534271497d831e 0x9da4bfc4e7029b 0xe442024217842e) (w 0x6de0db80d09303 0x9da4c1c13d0b81 0x49a4c2c2c70596 0x7cc2e749839306)) (q (w 0x1e3435741f383f2 0x1d3e18f874e8f1b 0x11224c3c1490349 0x2e42c5498989f2) (w 0x26360f885cc9317 0x169a126c1250499 0x1b2a002c92d000a 0x4840d745a78436)))) (q (q (q (w 0x162a4c7c1ef0d97 0xb1c27349918146 0x38c105499385a2 0x15ec3e340e3841e) (w 0x87c3ff833a932b 0x265e1b984fe8fff 0xf641ac82cd0da5 0x17a42fd83a29333)) (q (w 0xe8e14883a28bd3 0x17b22fdc38d106d 0x24dc20082c5070e 0x20de18f840306b2) (w 0x13fa4cdc1f70ac9 0x209c1ee499d8a6e 0x180616585890c02 0x13da4cfc19109d1))) (q (q (w 0x11524d0c49b08fa 0x14e442949a38e12 0x8741218724934b 0x269e0da84fe8e4b) (w 0x19542be86e70c91 0x11dc46d49a98216 0x26b608786269357 0x26be16282cd09c5)) (q (w 0x23524d8c4bd0ad1 0x26ce23884c70832 0x91c4dac5eb082d 0x17ac4ce49b78486) (w 0x1b9a4cec243136e 0xe342f649b98216 0xef431b49bb873a 0x11f421b49bd8cbe))))) (q (q (q (q (w 0xa341d149bf8936 0xcfc15285d68747 0x6d42f949c1867a 0x269432a41b586e6) (w 0x6e427f43738cae 0x269c0d349a5835e 0x238418f89b7133a 0x90c1c3839111a6)) (q (w 0x15ec2bc8686933b 0x8541248724934f 0x1c8c0de86ec8e4b 0x10cc0ae850d0f5a) (w 0x126c28e847d137e 0x26e20aec5390f2e 0xa9c27446ed877a 0x21a4dbc2eb0526))) (q (q (w 0x2dc1ae49b9816e 0x13fc0dc85f2937f 0x6e60d7844d0be2 0x148c20c84c712ad) (w 0x270e16d84ee92af 0x10ca4e2c5110865 0x2dc0d849c788e2 0x272e007827c9393)) (q (w 0x3a607480e50419 0x173a4e3c419138d 0xb1c3f049cd83ea 0x152624485491236) (w 0x23023f0c8f111c1 0x10d24e7c05f0906 0x274623f811d093e 0x23842fb8149136d)))) (q (q (q (w 0x27418f88f1034a 0x47424f843693a7 0x12e422649d588fe 0x12e649784170246) (w 0xa36146828f07b9 0x147448884eb11f9 0x14e42aa85570a02 0xc7c3f044eb881a)) (q (w 0x153a497c6b70fc3 0x276632b89d783ae 0xf341e8892f0525 0x276615389d8925f) (w 0x1f844db820913a5 0xcec4ec892e936f 0x11d4453492f863e 0x69421385f6914f))) (q (q (w 0x23c44eb81d711de 0xc7c19d833d013a 0x17dc0a4820a93a7 0x48c20b49d9834a) (w 0x74c29b85cd09fe 0x6e40d689d90396 0x2d447f85750836 0x246c16582d106ba)) (q (w 0xa342c8858b063e 0x110c09341b98c0a 0x6c40d981f513b7 0x1e8c26149dd86ae) (w 0x6b4108844d020e 0x17dc4ec814902a6 0x74c2e7444d834a 0x20ec22684c38396)))))) (q (q (q (q (q (w 0x15d4333841b082e 0x27741ae80b511fe 0x6e4148837509fe 0x164408585b70b8a) (w 0x23c432286190b16 0x1a24050809d0fc2 0x5c04c892f13a6 0x6e618f833d0676)) (q (w 0x188a148c4270349 0x126c21b457580be 0x9241ae47a388fe 0x10b620a842c925f) (w 0xd720aec57902b9 0x1f2481c0b51206 0x1f8414949df8602 0x19424f0c3cd07a2))) (q (q (w 0xcf419d89e1043e 0x57432a49e3863e 0x85420289b70c92 0x84c1e589e1053e) (w 0xf4418f833d0676 0x278c20d81b9079a 0x26de05a88fe82bb 0x278e16589e186ba)) (q (w 0xdd427f89dd13c1 0x17324f0c9e31236 0x63c20e8127134a 0x264c27186bf031a) (w 0x278e16582c705a2 0x6340d7817109c9 0x72c0e985cd03ea 0x13fc20e8421034a)))) (q (q (q (w 0x10764f1891b06ea 0xb2c16886bf024d 0x14dc48d813b134a 0x4ee2e284ff06ea) (w 0x278432f89bd09d5 0x6940e4841d134e 0xf2c397813b0842 0x37404c81b90a8a)) (q (w 0x1f84302828d0b16 0x5c47885910b8a 0xc7c19e809d0676 0x4ee328815d0dfe) (w 0xcf409d80a10c69 0x644023413b863e 0x24ba20ec9930d8a 0x1bfc31a44eb8172))) (q (q (w 0x72c0e985cc8a6f 0x105c25c835d089a 0x246c1ba84ff13ba 0x162c30c80a1083a) (w 0x16643f08605051a 0x16442e285850b66 0xdd604e831f11e2 0xdce2a283bd06e5)) (q (w 0x1e5c3d181c912d9 0x269c32783730c86 0x181414685d706ea 0x1f8447880a1013a) (w 0x14e40ae813b0836 0xcec00b82130372 0x4ee32c831f067a 0x57631a81090c4d))))) (q (q (q (q (w 0x1e9431241b985f2 0xa3607e810b021e 0xdce0cb819b0289 0xdd609d83930c9d) (w 0x162c4e481b71371 0x1f840d4833f0032 0x6de2d8831f11e2 0xf4446983910bda)) (q (w 0xe5609d839506de 0xa9430288e1067d 0xf761b7891b07ba 0xe8c2ff81b70bf1) (w 0xc7c478836f07ba 0xdd41ca8873036f 0x63c2fb43758276 0xe560eb85491326))) (q (q (w 0x18da1eec5470ead 0xe5429b88ff1352 0x2d405b8099130a 0x75c1ae81a711da) (w 0xe141ce891b0596 0xdd41fa813b06de 0x13fa1cac31f11e2 0xe540db441d93b6)) (q (w 0x6de1ba83f50276 0x16e427f84210235 0x26e42ca85850be6 0x640e780e103ba) (w 0xe7c0d481a7067e 0xc7c47881b70142 0x38632c813b06de 0x15b209dc21b1339)))) (q (q (q (w 0x6d427f41b785b6 0x27040dac5950842 0x4ec48a41cf8032 0xe4c18f899d0486) (w 0xcfc0e781a88277 0x243c0da41cf834e 0x6d619f81a9034e 0x123408b818f02ad)) (q (w 0x13fc29a85cd03a6 0xbec41d841500c6 0x17d42f382930b3e 0xb14138858b0bae) (w 0x20400b88e1053e 0xffc19d8103020a 0xd6401784010d6e 0x6ba031c6a7063e))) (q (q (w 0x139c0c68207024e 0x18c1c9865682af 0x6540f241dd81c2 0xc2c033807f01f6) (w 0x26ac4c788a280cf 0xbee32a865304e3 0x18a41bac0590195 0x1a8c07e810505f6)) (q (w 0x23842c588d3106e 0x2dc0e780990146 0x4ec1c98241016a 0xc7c1ac86a7005e) (w 0x7760ee80e100c6 0x170435182cd02ad 0x162446982eb106e 0x73c05188e10b16))))))) (q (q (q (q (q (q (w 0xe4c1c381dd016e 0xd64353802f0276 0x18e0708063063e 0x273a09dc18b0dd1) (w 0x74c4a741578426 0x17dc0e585ce839f 0xbee031864e83bb 0x90c39289bb0675)) (q (w 0x43c3124243863e 0x1d408343958216 0x5440a4821100eb 0xf7416282cf0bee) (w 0x274c0d288ed1376 0x166c2da82430092 0x27405185890b16 0x1e040eb85fb034e))) (q (q (w 0x792083c02f063e 0x106437184570252 0x148c1de851d08ea 0x23f40e188a282a3) (w 0x3d60f2814501ea 0x49c2e781f1035d 0x155c25188fc8487 0x90c0b281e501ea)) (q (w 0x194c0a88651039e 0x192412383bd0af6 0x17042c882410cae 0x27401780a30b12) (w 0x26405a810711fe 0xbec18f83590a6e 0x18c05080e10d4e 0x1ab207ac0a10c6a)))) (q (q (q (w 0x69c0da801903a6 0xcf419f80b70352 0xd64017810701ea 0x38418f80630d4e) (w 0x63410740638cb2 0x64430540e183ea 0x15840fe841c81eb 0x9e2083c1b10366)) (q (w 0x54610e833f001e 0x272a0dac21d12a5 0x944260833f05de 0x16242f286190442) (w 0x17042e285c70b96 0xb342228171024e 0x2dc2b481af0a62 0xd6401781f70dbe))) (q (q (w 0x88603186a7063e 0x1592121c1490421 0x10543ff4279897a 0xbee0a981a4859f) (w 0xf4c15288730bd1 0xf7603183d907ae 0x274051858b1375 0x271220ec33f0676)) (q (w 0x214c23f849b0a3a 0x12360a984e8889b 0x6a40d3814f0235 0x17c436c894e8973) (w 0x7ec09e88d909fe 0x17042e3816d0ac2 0x91c08381b30362 0x12f61ec831f06ae))))) (q (q (q (q (w 0xa4c29ac2a104ed 0x54405b8595036a 0xc7c47884bd06ba 0x54603183d907ae) (w 0x179427f844304a1 0x6cc0d885c50ac2 0x41e1ec8357020e 0x1fc40b78075041d)) (q (w 0x74c0ee407583ee 0x49c16781dd93b2 0x16642e0804900ea 0x164415082ad0b6e) (w 0x17a42c585850b12 0x1c5c19f841d0146 0x23b2150c87303ee 0xf5c15083dd03a2))) (q (q (w 0x41c1ae80b707b2 0xc7c03188f102a2 0x6bc4ac8568820f 0x18c1e9810682a3) (w 0x1d40ee41078442 0x87c154829f03ee 0xf640da82930092 0xcec03183d307ae)) (q (w 0x16dc2c887e10142 0x28c2c285990b16 0x41c19e809d11e2 0x114a024c221063e) (w 0xb0401340638f0e 0x5c3e24075886e 0xa942f44107801e 0x7761e587a083a3)))) (q (q (q (w 0x114a0d0c11d0341 0x4143a942218996 0xa862bf8852853f 0xaa624d847f0869) (w 0x2432156c4a90289 0xc42f342cf8726 0x10d401188f887bb 0xeec14d40238872)) (q (w 0x1592221c3ab083b 0x24ac49d44bd82e2 0x158618f833a8a93 0x167e26985231221) (w 0x1f922d8c2590535 0x9041ac45b383ae 0x16de25984548b6b 0x173e280850d0871))) (q (q (w 0x1a9c0d982cb07b9 0x139a1eec31f06ba 0x6419f45f58316 0x17fe18684108bf3) (w 0x16da302c1250e4d 0x17e44e045b78482 0x4143d245f98352 0x3442d585b88c33)) (q (w 0x74c0e5811b070e 0xcf400080b7010e 0x1cfc2fc81a70352 0x6540a24087863e) (w 0x11140a840d18332 0x54638b87310ad2 0x66619f81d10679 0x2732033c3c500cd)))))) (q (q (q (q (q (w 0xc3414d41d183e2 0x14ec356c3030b57 0x229a30bc2a10c2e 0x17a235bc1130426) (w 0x28432345e985de 0x1b664b081268d8b 0x14e42b782df0f8d 0x1ba626484ee85bf)) (q (w 0x10e237fc51d1115 0x1a0a392c21312e2 0x114a398c68708d2 0x144439c473f89aa) (w 0x126c3758797070a 0x18c22b47398a3a 0x1d4e18889a080c7 0x1240d484250dad))) (q (q (w 0x1a3c232868c884b 0x1b5c35b81a88f0f 0x5143a8873e8d6f 0x8a4399473f8a46) (w 0x1e8625181448e67 0x141c28180d50705 0x1f96250829a8f4b 0x216a3ffc1210b6d)) (q (w 0x13642c6483788e2 0x216e2c884c289b3 0x1542156c53d0559 0x187a445c4a7078a) (w 0xab42ab48ed856a 0x1362156c1e50aaa 0x6f40f344d985be 0x1546476855091f3)))) (q (q (q (w 0x2032156c3bd0559 0x11ac48f480d8af6 0x241e2bf890691db 0xaa2376c57f0dd9) (w 0x15fc3a942a98a3a 0x222e28e888a8ea7 0xab2411c5271045 0x17403342ad8a3a)) (q (w 0x19e063890280bb 0x1142063c4631231 0x14f43d0490385a6 0x1e860f285550aae) (w 0x1562486c5110ab1 0x24561c28213138a 0x9b2479c8f30981 0x188c188849b1386))) (q (q (w 0x28431b426d8902 0x246605086408c47 0xc7c36b89150679 0x69a48ac04908ba) (w 0x1ffc2b4491f840a 0x1ffe1e9872d035e 0x2840ea87250dad 0x2352392c04908ba)) (q (w 0x1ffa2dac3cb0b6a 0x97c006492f83ee 0xdcc252873e929f 0x131c2da8870894b) (w 0xc7c32c85390af2 0x179a2dac04908ba 0x20413980170586 0xdec19e833b07de))))) (q (q (q (q (w 0xbc40e88e9070a 0xf2c1ad83590482 0x19642bc88a310e2 0x16d428685110a0a) (w 0x10f4024831f06a6 0xfbe37686c484e7 0x1ec41f781570dad 0x1b2c46d43ef8092)) (q (w 0x7bc1e583590482 0xfbc29c88a310e2 0x117418f82730afe 0x118434c42738092) (w 0x118432943ef8d26 0x9cc32885b58092 0x179e372868484e7 0x87c19d88d9085d))) (q (q (w 0x15940d1829309f2 0x22b42b18569127e 0x238449d87f102e2 0x109447889c90146) (w 0x10f418f81f70e2e 0x10bc4978682885f 0x9cc024845d063e 0xcec1e5878a885f)) (q (w 0x273c120821306b2 0x1ecc18f83110aea 0x10bc2b1c57f0092 0x1cb421f8716885f) (w 0x12418f868d0d06 0x158c139842f0b6a 0x10be462865884e7 0x158e18f833b070a)))) (q (q (q (w 0x15e44ab812f0d65 0x16d624d851d106e 0x106421982130ac5 0x12422e851d0936) (w 0x1174497456384e6 0x158c024831f0c9e 0x126c1de87e28ac7 0xc4437446b38afe)) (q (w 0xea41dc823b0536 0x158c2bf86b30c2e 0x106441b8433023e 0x1474024845d066a) (w 0x234a2b1c2730936 0x231434c86a30fc2 0xc7c36b833b070a 0x216a30bc56304e6))) (q (q (w 0x20ec0d2809d0146 0xc7c34c81a911e2 0x1b6c0e481a48d67 0x1e8c08986b30af2) (w 0x126c28e86170426 0xaa230bc56304e6 0x185c32742a992da 0x62c3a684f68c2f)) (q (w 0x44c3d146b38422 0xcfc0e482130356 0x126c28e831f122a 0x10fc0b8893a8d8b) (w 0xbc0fb87170ad2 0xc7c1e9872d104e 0x216c4ec402f8092 0x7dc38b88f10246))))))))) (q (q (q (q (q (q (q (q (w 0x274051802f0d0a 0x9cc20d831f0d8a 0x1f72017c6170ac6 0x1434406443f8a72) (w 0xee40e482a90536 0x1a6446286db0752 0xaa62bf849b0a3a 0xab430bc8730c8d)) (q (w 0x15fc3348753032e 0x158c01782a908ce 0x10fa156c04904e6 0x10fe2bf849b0a3a) (w 0x15d402f85b104d9 0xee41de843f0c46 0x119c15688c50752 0x12418f83530552))) (q (q (w 0xbc2bf856304e6 0x7dc47889d884db 0x27439c81c90553 0x117418f826d0d8a) (w 0x15fc139841b0092 0x1184331402f805e 0x119c346426d88da 0x1952136c26d0cc2)) (q (w 0x1edc3c3427388d2 0x14442828554855b 0x10944788086887f 0x9cc3284087863e) (w 0xbc1398048884b 0x14dc4db42738ca2 0x158e1fa826f07ba 0x16c634284650d0d)))) (q (q (q (w 0x188e139851d0d6d 0x4e609c81cb0bed 0xa3c1c382231029 0x11bc09c86b78be6) (w 0x17742f884ff0caa 0x28c49788f10fc2 0x117418f8545013a 0xbc139841b0092)) (q (w 0x1b163278623087a 0x10e42f9841309fd 0x84c2eb8113051e 0x130c19d82a9034a) (w 0xc7c351883b11a6 0x106c09c804908ba 0x21c04e80a30b22 0x7dc1e981508553))) (q (q (w 0xaa42f884ff0d6e 0x4e42c485dd0b82 0x21c04e80a30fc2 0x16c418f88f10836) (w 0x1242a286c511ce 0x21e139851d005e 0x19220a8c02f0ca9 0x1c9421e80870ac6)) (q (w 0x26413984190a3a 0x11bc31180a3013a 0x7420a8c04902a2 0xa944e482230bb6) (w 0xcf42fc801903a6 0x23c436b81a9034e 0x2d44134223863e 0x158e2b186628553))))) (q (q (q (q (w 0x158c2d8c4650ca9 0x88c04c809d0146 0x1240a888e710e6 0x21c139841b005e) (w 0x21e02f8664805f 0x54633284650cc5 0x2ae055832d0de9 0x1cd4010c0210691)) (q (w 0x187435a42238472 0xa6a11cc51f0a72 0x512139c3a90772 0xefc14d417b82f6) (w 0x47c39a4563875a 0xef431c45db8832 0x144447445dd876a 0x17e626181a68be7))) (q (q (w 0xf5c192853106f1 0x1f5c289884e86f3 0x824461461d8942 0x90c0d546238392) (w 0x74c0d341ab83a6 0xf4c35587fe8487 0x6cc018835e8d6f 0x212438b40318172)) (q (w 0xb6c14d435f904e 0x1d44119845708a6 0x144c29e853b069e 0x11d420c851f0a16) (w 0x142e119829a869f 0x79a362c0d30535 0x170c1af41e7837e 0x1fc4093435f8b9a)))) (q (q (q (w 0x16842e080a501c6 0x1c5c0fb85850b12 0x16142d080a481c7 0x161400a81a48b0b) (w 0x1b6e193895a8d97 0x16a2372c1f70d6d 0xf340b481f10732 0x834202814907a2)) (q (w 0x40c0d2871b0422 0x18d2374c2f303aa 0x1c4c32147258e26 0x26405787248e6b) (w 0x26b407a85368e73 0x32c07ac0fd0caa 0x1d323a8c0550e9b 0xcb43a8800d0096))) (q (q (w 0x3023a6c7390f52 0x1ce43d4832d06a6 0xac416b829a8183 0xf2c07a84088ea3) (w 0xf422d875106b6 0x145419580c1007e 0x1ea4428850f063a 0x1d3405a83b50e72)) (q (w 0x17542d5403f8c9e 0xed4373841105aa 0x75442540c18afe 0x42c07e86350cb2) (w 0x38a01fc03f0182 0x38e0d381a5002a 0x192c01fc03f0c9d 0x147441b435b805e)))))) (q (q (q (q (q (w 0x177416a829a8dcf 0x17760e481d50f36 0x1ce605783c311f9 0x8b423e88bf10f1) (w 0xd1a3a6c51f0936 0x1d4e28f83ad0656 0x142a3afc13f0ebd 0x1136429844d0a76)) (q (w 0x1ad430f82b90691 0x51230fc5390a3e 0x14f40d0837309a2 0x134623f849b0a22) (w 0xd4235ac7e510c9 0x72444885d50fca 0xd461da85d50d6a 0x273c11386030cb1))) (q (q (w 0xd461a883b510d2 0xfcc19580c90695 0x170e2e1861487e7 0x18561da87bb0cb1) (w 0x79a226c4d10899 0x1b8c19588af0ede 0x22c2268c51f076a 0xb54203810b11f2)) (q (w 0x239c0a842d587d2 0x187c064841082a3 0xed428f85390aa2 0x1e1e16b84508d6b) (w 0x15541a581c91121 0x253426c478b8a3e 0x1b8c11c80ef11f2 0x167a11cc3b50a3e)))) (q (q (q (w 0x129c14d44d987d2 0x1a840d686aa8b3f 0x21623c4c7890f2a 0x25541a580cb065a) (w 0xb3447982508f37 0x6bc396844502e2 0x7dc05c86ab0ad2 0x18d2128c3d30e16)) (q (w 0x1ce4323470b8206 0x1e8e36d85848e73 0x74218ec31d1271 0x1ea6108820d031e) (w 0x1fec1d2c93d0749 0xd2c18e879a8f6f 0xf0c47a887a863b 0x1b6c01885948f37))) (q (q (w 0x12dc12586be8fbb 0x2bc084879a8fc3 0x1f9605783488fc7 0x1f9218ec0af0639) (w 0x19a4323822d0786 0x39607281a68fcb 0xe2c17540e781ce 0xa4a175c4030802)) (q (w 0x100c17389370fba 0x1c4a1c5c4010716 0xe2e1c587fb813e 0x724365c6cb034d) (w 0x7c439347ff8aaa 0x83400a81690292 0x1c9e0d381a50422 0x144c29c876f0c8d))))) (q (q (q (q (w 0x1c9c0e481d50aaa 0xe1436d851f0062 0x15e432c481d8802 0x1ffa40ec81d1093) (w 0x147c08186350786 0x207436d802f0a72 0x1ffe32c85790062 0x15141d285310dbd)) (q (w 0x5c41af46df805e 0x1c5c0fb81d30ad2 0x1302071c7fd01c6 0x1a8446e81270b86) (w 0x15a435580b902e2 0x13740fb8827035e 0x13743ff82510ffe 0x192418e863486bf))) (q (q (w 0x40c31a83c3063b 0xd7c38d86548983 0x19540dc831c8b87 0x147c018872703aa) (w 0x10041c2840306be 0x16120dcc5c30db6 0x160439c4107820e 0x38c0e486230a72)) (q (w 0xfd428f802f034e 0xffc1c286db01fa 0x91c12481070b87 0xe1436d802f0f82) (w 0x40c32a82f307fe 0x9260dc835f0a3e 0x170c2c8883b0bf1 0x3431f8029121e)))) (q (q (q (w 0x26405880a9015e 0x40c32a82f30492 0x13040dc835f0db6 0xa628f81b901fa) (w 0xe2a0dcc7fb0fb9 0x1b7c32c42498206 0xa449b8249118a 0x10041c2840305ce)) (q (w 0x38a1afc71b0caa 0xe2e01886db0f12 0x13340ce857909e9 0x158c3198647060a) (w 0x11fc2a2842f0786 0xa401781050716 0x155a1c5c35f0492 0x13a429c84870b02))) (q (q (w 0xe140e482090c46 0xbcc08383ff034e 0x147c01780310caa 0x9241c586db07ea) (w 0x1204145410786be 0x21c332822d0493 0x8b402f8248810f 0x231412886688493)) (q (w 0x6e4175435f89ba 0xe14124835f010e 0xa4201840105ca 0xd7a0dcc103020e) (w 0x92432442eb8492 0x9221afc40305ca 0xf0c1ff863705ca 0xc0414d438b870a))))))) (q (q (q (q (q (q (w 0x8b4124830b0ea6 0xc72185c6370c4a 0x6e41af80fd0716 0xa608380290a3e) (w 0x1c7a083c0b71315 0x31c20a812312f2 0x15e443886530e6e 0xd4c49286510a72)) (q (w 0xf341e883d30796 0x1ea2091c02909ba 0x23b40e488f10b3a 0x2bc3cd811912ee) (w 0x18d40ae87b7074a 0xbcc37488f7080a 0x249432886550a72 0x147c01783530a8a))) (q (q (w 0x48c01483cd07a2 0x7d40f889828233 0x20fa091c1b10366 0x31c39b85cb02e2) (w 0xe140e486b28373 0x14e446285790f2e 0x11fc492831d8936 0xd7e08c802906a6)) (q (w 0x9ec13b80130449 0x91c49181b2844b 0x184c3e4822506ae 0xf4c4a885cb0bb2) (w 0xe2e17983cd07a2 0x48420c84750f31 0xd5c12381b30ca6 0x101415282770482)))) (q (q (q (w 0x106c32a838b05e6 0x184c0f8813c885f 0xd5c12384c50362 0x13a413b818d031e) (w 0xe2c15582a509c6 0x10ba260c3d107a6 0x4641af802f0a8a 0x1304202442f8052)) (q (w 0xd7c217869d05e6 0xa41e9802f0a8a 0xc7208cc1190836 0x17644a8435f88fe) (w 0x85c0dc4225844a 0x15e44388653048e 0x4da10bc53909ba 0x10f439b84850242))) (q (q (w 0x2e42c2442f84de 0x15dc0f781b11392 0x10bc329852309aa 0x6940ca80150226) (w 0x1e6c31181e5034e 0x18d402c83c3015e 0x85c32a810311be 0xf2c28f802f0ca2)) (q (w 0x3f41e683d107a6 0x14e4014811907f6 0x10be19389be842f 0x1216123824d0b0a) (w 0xabc0f1806101f5 0x68410984870e7e 0x106423a88a7086a 0x5408984850ca6))))) (q (q (q (q (w 0xe2c31181a7034a 0xf0c05788c50caa 0xbc2a281030c6a 0xfe41fd80fd0a3e) (w 0x106c29c80290232 0x10bc2c44061842e 0x9ec00980470b36 0x4e123824d04ee)) (q (w 0x1dea08cc51108b5 0x1cca030c02900c2 0x1da43c841e38a2a 0x15e4361878b0392) (w 0x85e29c851f06a6 0x7541cc85eb0f51 0x143c259876a84f7 0x1e6c3b784e30392))) (q (q (w 0x57431a848b015e 0x195447b827b074a 0x15142028385042e 0xf441e5851f005e) (w 0xa43288539079a 0x10a43f7860a855f 0xf0c20a82130c6a 0x120c10b86530516)) (q (w 0x151426e857910e2 0x14e41e683d10796 0x184014864900be 0x1f8c31a421785ca) (w 0x17ac3d481c903aa 0x195447b82f10c4e 0x147c32882af042e 0xa429c83cd07a2)))) (q (q (q (w 0xc2c057889c842f 0x101447b827b070a 0x9241af82e50caa 0xf4428f8649042e) (w 0x14e40308029079a 0x17ac26187a8842f 0x1e84037800c84f7 0x1f6c03e83c30156)) (q (w 0x18d402f819d0626 0x3f428f864911be 0x1842bc806f8206 0x277c14d407d842e) (w 0x341958195006e 0x32c3b7895503ca 0x2bc055805d0fc6 0x237c31a805f0786))) (q (q (w 0x14e408180fd0c92 0x2bc44e8648806f 0x1f401b830b0786 0x18410b8103020a) (w 0xa60148353124a 0x10f41568901010d 0xa1a01bc46708ca 0x17c452822d129e)) (q (w 0x11bc334405d8bb6 0x1f6230865080c3 0x1954014845d063a 0x13d2043c02908ca) (w 0xf2c107818b1202 0x131c451887103de 0xa422e85790ca6 0xa7413d40ab8a72)))))) (q (q (q (q (q (w 0x100c14d83d1079a 0xb94143875305a6 0x17c124822d01c2 0x117415681510d2a) (w 0x109401442178052 0xad41588432853b 0xac62378648855f 0xa7402e86550052)) (q (w 0x85e10b802908ba 0xfba043c0870156 0x119c232843d04a2 0xb941c282ea8157) (w 0x1d3214ec4030802 0x19a43f281d51122 0x119c055829d07a6 0xf4c01b40ab8052))) (q (q (w 0xa423280ab0d3a 0x9bc1284037810e 0x1962055c69904da 0x2ac014845d0dca) (w 0x2ae01b80870052 0x7dc20182750de1 0x9d634c83d304a2 0x191c1e1834f10f5)) (q (w 0x69404c81c903aa 0x10640d081a90dca 0x20dc089802908ba 0x2ac24d8275053b) (w 0xdc04380290a3e 0xde01b821709ba 0x2132043c50d05bd 0xc4c3b682890076)))) (q (q (q (w 0x1174136845900be 0x231412887e48157 0x85e26e830b0786 0xf4c01886db01c5) (w 0x19041e188c50d32 0x119c10b40e3805e 0x414055810301c6 0xd4c014803701fa)) (q (w 0x38e3d980288157 0x9bc128884900dd 0xa72037c4dd01c6 0x147c03785b50936) (w 0x18fa01bc0ab006e 0x78c3eb406f88da 0x1d4c14382d30536 0x8b428f805f0492))) (q (q (w 0x190423286428157 0xab4055815081c7 0x186030869c83c7 0x190a10bc2b10ca9) (w 0x78a128c63708de 0x17410b41e388ba 0xdc0f1845d084a 0x119c33440298052)) (q (w 0x147c30e40378d32 0x8e4208405d876a 0x1ef430f85510a1e 0xed428f85390af6) (w 0xa2c01a82828473 0x157c1aa84fe806b 0x9d620a80c712d2 0xa0e0c884e10025))))) (q (q (q (q (w 0x246a14ec0290c9d 0x1e5448e832511da 0x41c41e42b1835a 0x7c40e885cd0b22) (w 0x1fec04d820d020f 0x20ec29b872503aa 0x30408580fd039e 0xac439b42df8052)) (q (w 0x7dc34e86690fc2 0x754141820a8563 0x1a743348647018e 0x117c1ab86f2818f) (w 0x9d613a86650507 0x1b2c28981c90f35 0x31c06e80af0dea 0xac44e481b104ea))) (q (q (w 0x31e1268029005e 0x26405782830e69 0x7dc41380b511fe 0xa407a80c70cb2) (w 0xa7416f823905be 0x13e41ab8446818f 0x31e06386508473 0x9d62bf861506a1)) (q (w 0x80e43482030ae9 0x15d4101825907e5 0x15fc1da851f10d2 0x17443486030182) (w 0x31c156826d0afe 0x1761a9829d076a 0x30617f83090535 0x31e1da844d0541)))) (q (q (q (w 0x2142101c4810155 0x15ec16a84d10a16 0x12a41da851f0dc6 0x7240d380991192) (w 0x9661da851f0dc6 0xa0e14e805d0cb2 0x1642063c57f018d 0x130c49982770432)) (q (w 0x25a41e5840905ca 0x2724126883b048e 0x1bca10cc1d303ee 0x199425a86af0472) (w 0x3d44ec81390432 0x7dc413824d1392 0x106c10183b50052 0x17414e80c70506))) (q (q (w 0x31c055865e81eb 0x3d422e81e308ce 0x1ad202ec02900ba 0x3d613a80c78af6) (w 0x194a09cc18b1159 0x104133405d80ba 0x3d20f1c45108a6 0xa41ad829d0aba)) (q (w 0x2042c240f580ba 0xa412c803e8407 0xa614e80f500ba 0x153201fc3e706c5) (w 0xca41b1405d8726 0x86626487aa81eb 0x3211cc50706c5 0xe3c2c242599052)))))))) (q (q (q (q (q (q (q (w 0x9d62c585ed1376 0xa0e16482c70d91 0x1ca214ec1050805 0x1f3a150c5010a1a) (w 0x3b406b42b18af6 0x9a076c08f037e 0x5040b1815f01d6 0x12b413f8281001a)) (q (w 0x140428e83631112 0x23c07685550aae 0xa642ea831881d7 0x218c2a84141852e) (w 0xea429d81410622 0x118c3fc41418656 0x147c0a0415f8436 0x155449a81e68283))) (q (q (w 0x22a407583670a02 0xc4429d8297065e 0xea4205810b080e 0x9a2075c02f0c9a) (w 0x3b406b83650016 0x222413440ed837e 0x1554280896a82c7 0x209c32c40ed81da)) (q (w 0x149c43888bd016a 0x42c19788a901da 0x101c205810f0632 0xa5c1d4853b0532) (w 0x3ae017864d01d6 0x192a076c0c51179 0x101c205810f0282 0xd8a075c0eb0752)))) (q (q (q (w 0xb6c279410f84aa 0x43e1f2810e8283 0x149c1b1851508b5 0x79e2928910837f) (w 0x8e213fc3e101d5 0x149401f42398a02 0xf5425d8568807f 0x134c13088d48503)) (q (w 0x1b4c2db835885ab 0x14941f3899485bf 0x156429c858085d7 0x7409b42f18aae) (w 0x255a185c11f0872 0x21fa18cc9b30082 0xa4a18ec5090a32 0x184424c434f8712))) (q (q (w 0xa433643518ba2 0x223c12c4355805e 0x96612d85270da2 0x14d21abc49b0dcd) (w 0x1b041ed438b854a 0x79e1f381e6871f 0x109c1a483850a9d 0xb2412243998426)) (q (w 0x14e42bc8796848b 0x27405180048593 0x64e2e981928787 0xcf21edc09d1321) (w 0x9a21f9c09d0646 0x123c354442585a6 0x93c2234429842a 0xf9c3ba424f8892))))) (q (q (q (q (w 0xf841d3840a885f 0x112619c854e8817 0x136a214c39d0851 0x60e22b84510306) (w 0x2222226c05f050d 0xf84444445187ca 0x150425288d488b3 0x131c23c85110a7e)) (q (w 0xd7222dc57d10e2 0x15ec075435d89f6 0x117e058834c81d7 0x12e02580550019) (w 0xcea02ac3930d3d 0xe5c20244638b4e 0x98410c448585da 0x8601280208433))) (q (q (w 0xda41bd82d90a15 0x962938329105e 0xb661e083af0535 0x123e29382610f05) (w 0x12661d983a70535 0x62426d40218042 0x12a61d985fe894b 0x3ea256c1ef0361)) (q (w 0x17a2079c0f30eee 0xf8445e44bb85d2 0x117e117845e8983 0x1fda262c1db1095) (w 0xa641e344d18afa 0x8cc44344db852a 0xa5c1dd806889c3 0x13ce05680ca80d3)))) (q (q (q (w 0x5120c4c18900e5 0xfe41074509830e 0x58428445198ad2 0x5860de84f709ea) (w 0x2341b383810a35 0x24428d40898112 0xd2c1a6837d004a 0x149c29083290112)) (q (w 0x149c10c40258832 0x9600480248113 0x23642188b504d1 0x99a048c2e10311) (w 0x156a0c4c9b30632 0x86616b82d30d62 0x1e32133c4150fb1 0x112c41e4319896a))) (q (q (w 0xac61f382b08703 0x1fd2225c05710b1 0x142626683ed0a4a 0x22210ac2150ec1) (w 0xac129408988e2 0xffa28dc27704fa 0x21da29ac3d505ce 0x149c1b3455184ca)) (q (w 0xd1c04583828abf 0x161629f882a8117 0x1c8a2cec5791061 0x14e42b888e9030e) (w 0x16d628f85790b4f 0x1a22dbc1c302f5 0x260858009015a 0x7e00f82bb0475)))))) (q (q (q (q (q (w 0x13d42b6854106e5 0xa0e162828280d3 0x5660de815902f5 0x5ee2828501101d) (w 0x1cf215dc3330a85 0xefc2ac4333865e 0x170e30381a48a87 0x172e290850b0865)) (q (w 0x1c822cbc21b0b2d 0x5ac26f82d106de 0xaac10585670aca 0x75c35d852b03da) (w 0x89c184828a83db 0x5a415185a889bf 0x734108820d0a9e 0x244c1ab414b8296))) (q (q (w 0x21b2151c49b138e 0x14840ec410d821a 0x10be292842e83b3 0xef428e857b0b4d) (w 0x13e444285768acf 0xf8c07545cd8a52 0x174e28e873281d7 0x11622eac5050be5)) (q (w 0xfb410c432f865e 0x116628f85428433 0x5822a1c46d10a9 0x86c231416182b2) (w 0x1e40be807288c7 0x119c34b407980fe 0x1f4329407f8cce 0x1a5c230869080fb)))) (q (q (q (w 0x1766232869682fb 0x22da2ebc2a70bad 0xce44eb81a5090e 0x3ca2f4c1d70426) (w 0x1802160c2c11292 0xc7c04e80a311e2 0x1b5c19d836f0d4e 0x19c3b186a70426)) (q (w 0xc7c1fa88ff016a 0x1a6a033c04908ba 0x97c3a185d98bb2 0x1b5c0068213050e) (w 0x19c04c80a7015a 0x17c017804908ba 0x38c3c085d880cf 0x19c017831f0092))) (q (q (w 0x17fe30387708be7 0x2d41ee46018c8a 0x26404e80a311fe 0xbc13786010e86) (w 0x19e2f9843d00ce 0x190c1ca86070e31 0x42c2ff810b01fa 0x116a033c02f00ce)) (q (w 0xfd429b439587c6 0x55440a43dd8812 0xa3c1c685fb0f26 0xbc32b4155863e) (w 0xe7e1cf83dc851f 0xc7c1ac82410ae9 0xe141cf43dd80ce 0xf2c14780670622))))) (q (q (q (q (w 0xe7c0ab833a873f 0x19e033831f07ba 0x1e4c0aa84231029 0x114a0aac049071a) (w 0x148c288874902f2 0xe54356815a82af 0x5e62be845d098e 0x8ec003801d1071)) (q (w 0x275408e84f7061a 0x5e4136819b093e 0x4fe2be845d027e 0x19c02484670c91) (w 0x6243d941798ca6 0x19c1a983e902f2 0xc0c17141798092 0x1274097888c8337))) (q (q (w 0x4c2097c4ef09ea 0x1434097830d0476 0x1d24003856d0a02 0x15cc19a817f025a) (w 0xeac2e1412d8afa 0x42c07d412f805e 0x7a406b81a90132 0x44c09788af0386)) (q (w 0x1ac29f856d0b9e 0xc3418a829b0476 0x9b422e802f0606 0x15f42b986b108b6) (w 0x124033813f02f2 0x2e003800b066a 0x3c206bc12f115d 0xf240d480990216)))) (q (q (q (w 0x42c2e140f1866a 0x44c06b80f1081a 0x143411d806b0872 0x12740ce85b70a02) (w 0x13bc27a806902c2 0x117401780070016 0x15cc358845b04da 0x19c09f81790afa)) (q (w 0x1c2005c3350092 0xb8c27a8185033a 0xbc2e140698606 0x35c09786c481af) (w 0x9b4089811f001a 0x35e02480670536 0xc2c2db8963115d 0x35c21c82130476))) (q (q (w 0x14fc2b685010a1a 0x9ac30d80690536 0x15cc358812d0016 0x15f422e831f06a6) (w 0x4fc0bc845b04da 0x2e0248067066a 0x1a631b84670c81 0xc7c01787810cad)) (q (w 0x3e206bc04900d2 0x14540118439003e 0x70c1d587a5115e 0x9b422e80d7037a) (w 0x5e422d84cd0536 0x4fc00584cf028a 0x8e0248067066a 0x434035810b01ed))))))) (q (q (q (q (q (q (w 0x44c08f80d7025e 0x9b40e181bd0046 0x133414d84cf028a 0x4fc0bc845b0016) (w 0x8e0248067066a 0x1ae03380d501ad 0xeac0d480a100d1 0x514089806b115e)) (q (w 0x2c266829b099e 0x8c3d6850f08b6 0x19c0bc8335027e 0x20e2035c57d0092) (w 0x8ec00e84ed000e 0x143403585cf086a 0x117401187ad0a02 0x5e422d826d0afa))) (q (q (w 0x19c0248335027e 0x35a005c00b099e 0x15f4186840d0216 0x19c0bc845b0016) (w 0x44c05081a8803b 0xeec15b8069086e 0x9b4005849d003a 0x12422e817908b6)) (q (w 0x11bc34d400b80ce 0x2c10b401d8cce 0xde2005c04900ce 0x16bc2f589bb019a) (w 0x13fc0fd84170bde 0xc7c0908921035e 0x249c295843d0836 0x124017801d02a2)))) (q (q (q (w 0x1ae4da84fe8047 0x117401182df07ae 0x54421e89270836 0x2664295874f0ee6) (w 0xc7c024802f003a 0x1252011c04900c2 0x9d4308873b11d6 0x14ac051809d11c2)) (q (w 0x12403387b2819b 0xcf41c6806a81ab 0x124236874f063e 0x192418f84ea80d7) (w 0x14ac03540d780ce 0x1962035c31f1332 0x33403540f18016 0x14ac3a7831f1332))) (q (q (w 0x35c20d843d09ba 0x19c005802301aa 0x195c033864901e2 0x119c329400b805e) (w 0x19c324800b0092 0x14b41b7854c8017 0x15ec11c85a68047 0xbb44c0406787ce)) (q (w 0x106423986ce80d7 0xf9c44440cd8a4e 0x15fc43240d58a4a 0xbc014866e81af) (w 0x3de10c840e81e3 0x13ca07cc1630471 0xe9c431405780ae 0x20ec08340fb8656))))) (q (q (q (q (w 0xc8419181b4820f 0x1e7a086c343067a 0x1fe2096c0bd0662 0xaac3e1412f88c2) (w 0x4c610d834312ea 0x4fe1ff81dd09cd 0xd220b0c57d10d1 0x141c07c4163846a)) (q (w 0x76c0a5840481f3 0x7d42c7414b8736 0x52e081814a82f3 0x25ca0bfc2990b09) (w 0xb2c223418585ba 0xcbc228829a836b 0x148c29f857083bb 0x14cc0fd81ba83d3))) (q (q (w 0x7ee2bf87048377 0x2944e481f51319 0x46c2de85bb0b46 0xc43d14235802a) (w 0x8ee1d981628063 0x5fa135c0bf0aa1 0x1fc40bb42b787d6 0xa4017867082ef)) (q (w 0xfac06986ee85bb 0xa9c41a40d38a7e 0x6942a7842705bf 0x13ec051833b11de) (w 0xb8e1c9805d034e 0x181208cc1190aed 0xc2e0d881b302da 0xc5629283eb1179)))) (q (q (q (w 0x1a6a0b9c3b302e5 0xaf4258432f85ba 0x1a0400586748677 0x18ec0058638867b) (w 0x19ec005866e86f3 0x6e00d800c873f 0x19da078c0f10cf5 0xaec14d435586aa)) (q (w 0x8de11b829a8577 0xeae31c802f0c75 0x15821ddc4890855 0x23ec32b43dd8726) (w 0xb640b1440d805e 0x1d4414441638536 0xf0a20bc28708aa 0x1c5c0d48423805a))) (q (q (w 0x1932213c1f7104e 0x108c0d7442b805e 0x48441144238362 0x111e4138717016a) (w 0x114641780bf0019 0x114622880bd105d 0x12243ab83990775 0xeee28a881a8733)) (q (w 0x20a206dc3c501b5 0xf420b449f91ca 0xfb439140338066 0xf1414d403d89a6) (w 0x59403143c58762 0x18e21e81211306 0x152a0b2c19f0575 0x3e20cfc1df05f6)))))) (q (q (q (q (q (w 0x3e62818239036e 0x76c26280e50d75 0x1d5c22481a681cb 0x103c08583c8836f) (w 0xa5614c8295080e 0x75c0dbc489036d 0x5e60f881788577 0xeb428f808b0695)) (q (w 0x142c1a3408b8a76 0x156c16d872285f7 0x17b220bc52507da 0x23c42c585f70926) (w 0x13ec296809b013e 0x23bc2a681a70a9e 0xb143bc444983c2 0xb160f084490a9a))) (q (q (w 0x1da258c0af0e29 0x144c1a640918122 0x11dc45944c58a06 0x7ee18681fa88ef) (w 0x13ae26788a10add 0x23614c83eb0119 0x8ea14cc3890801 0x1114396423b8162)) (q (w 0x8421c4c9430d56 0x201a200c1d3130e 0xb441c744ed817e 0x13ce29585650d4a) (w 0x236227bc0a3034d 0xe6c224450b92ca 0xf4416283fe8893 0x192a162c39b0892)))) (q (q (q (w 0x148417d442b8856 0x11ec43742fb8652 0x96c29383630a2a 0x143e19487d48893) (w 0x14ee12e882d10b9 0x140429d895512b9 0xc1c11381730daa 0x99c34f43078652)) (q (w 0x3405f86dc84cf 0x14ee18389550152 0x7741a4822f0019 0xca429d834b0a02) (w 0x23c1c141dd860e 0x77414d83e1117a 0xd2c2808503021e 0x43e19483070a76))) (q (q (w 0x1a6434685870d29 0x99c34e41dd8d2e 0x2f41b5422f8d26 0x43c1d983a70536) (w 0xa14498801a84cf 0xca411688790037 0x6e1a2801a860f 0xc1c2878827045d)) (q (w 0xca411c834d0426 0x2d4183801b03ba 0x143c1b583e5091e 0xca414d88e5104a) (w 0xecc1d383b5070a 0x320eec267021e 0x8e4194801b0d7a 0x43c1f2826304aa))))) (q (q (q (q (w 0xa6c0ee831104ce 0x6e08783a70766 0x43e1d483b91049 0x149429f83eb0ad9) (w 0x257c11e88c683bb 0x3da06bc01b01ae 0x237c20240f787ce 0x32a117c64f05f2)) (q (w 0x10ea05fc04d017e 0x108c0d2823d82f2 0x56427842678146 0x17a447141598b1a) (w 0x6ba183c74303ae 0x21f20bac17102ea 0x23bc2a7852f0912 0x2bc43c43458a9a))) (q (q (w 0xd3615983c68697 0xa1c15a82d30535 0x8b429084810d9a 0x2294225832b0a2a) (w 0x1f4c14d432b8492 0x8b407d83b311ca 0x2294006804d10c6 0x3ee290832b08be)) (q (w 0x1b21b5c473112d 0x34409b8077023a 0x5fc0648201038e 0xdf428b858303d6) (w 0xa84394837b06fe 0xd34020803b0636 0x92414384db0566 0xdac43c84810156)))) (q (q (q (w 0x229400680fb009a 0xd2c431852108be 0xa2a01dc22d0656 0x404202404190b2) (w 0xb941c2834b0c9e 0x117c02083130622 0xcac43188a50a42 0xee116803b08fa)) (q (w 0x10da020c50d1021 0x1dfc1ac404d9082 0x1b61e884b70496 0xa7203bc02b0b29) (w 0xb1c41040ab85ea 0x153429684050296 0x239420340c98736 0x6940a984e481a3))) (q (q (w 0x69a07dc1d3031e 0x7e44d841018396 0x54e17484e28297 0x4f427c85e1049d) (w 0x262209ec80b0aca 0x264a0bfc7eb02ce 0x6c20a6c2c7029a 0x99a0c7c1af005a)) (q (w 0x71e0eb874311de 0x12541ff818d1325 0x163c2e4861105ce 0x117408d85b90b7e) (w 0xc1c0d2821513ae 0x17427d852d0a5e 0x1d0c05181d70836 0x7dc45c405d91de)))))))))) (q (q (w 0x275c14888e2831b 0x7920f5c39303ae 0xc2425086fb09d6 0x85617984ba8403) (w 0x166c4c280ab008d 0x2741ed85890bda 0x20cc10484e6845b 0x9dc09881a7059a)) (w 0x1f2c116846b05e6 0x9dc015848b08d6 0x124c46b05e6 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,387343654022332420),(4,123708816728197),(5,15100207189),(9,3837386685927331012624),(13,123709488275657),(14,1135039060915486825),(15,116561655931021),(16,1013427027972497541),(17,68725852823612),(18,8523427206779434082451),(20,16980287575),(23,16979255381),(24,3468379745206344523780),(25,70126220915305778919956615),(26,1044949476249731207),(27,1144040762612105321),(28,13825794191),(29,15369674953),(30,77380661434359820211380431),(31,1148541614467727558),(32,1148548762098712766),(36,6980034645),(37,1196169),(38,70126147029229946415054908),(39,936835043887792261),(41,539803519761609985081052635269),(42,9372080965826292457557),(43,905311496569012357),(45,1044949476249747601),(46,8449171789044884611145),(48,1144046260170244201),(49,42207978933214922353553953089818779654),(51,77078356160943125077614790),(52,1035937875927834652),(53,436895898267099168),(54,4169432591650964299855),(55,1026906483994468380),(58,5111761501465224958596606862622853),(59,1842011281465352196),(60,62871743399174749788635270),(62,15436906601),(63,1135033563357347945),(67,9445881522747726225598),(68,1085494519158989007),(69,9335052420825128517766),(70,9408947489558740263112),(72,72239811696543703319511174),(74,1466523),(85,53332622778385),(95,968384431541878919),(96,132505782591689),(99,9408979020254294057173),(100,563003283762053149),(102,1040457422434017446),(103,1769964133459124242),(104,9445746397716005208265),(105,631415919036265033522105000068),(106,1148541614467727495),(107,9335137992516717682876),(109,626463553899457148871869874316),(112,7583686688),(113,1080990364875956252),(114,8523849757),(115,6241394717),(116,51131451678741),(117,140204712927451),(118,1108007568822427809),(120,139103657705574),(121,76170443977821177584451724),(122,1108007568553976006),(123,9445881507353758130336),(124,633902378212016725990781411528),(125,62129789796397),(128,483348),(131,3800421126989318078468),(134,3394583758416736583686),(135,9335065932723656401095),(140,631423777755140872551546732710),(145,56078045986822),(150,140202833797267),(151,59380540940356),(152,269901457077455982749745725444),(156,11879309372),(157,12819243040),(158,21103725755664602350500046195415957548),(159,42374213577169033840686215347518963760),(160,77380144848943670346965168),(165,69826572435503),(166,4169459613798350053421),(168,131956832010345),(169,4169459615997977288777),(170,4612190471619271630920),(171,77078282337941882249027756),(172,5192928284428498146678623201722557),(173,9445818464106941382829),(174,10804756496),(175,486445391383535689),(176,9408924968812025708745),(177,8043739796118229385349),(178,74357940935334443680751763),(183,385039),(185,1013427027905683604),(186,909359),(187,495430047025643534),(188,26105864236),(189,9408942992007232037030),(190,1135033565236396137),(191,4685968447862754123823),(193,628947897750361596845895565510),(194,126457260597391),(196,77077913371533560258347208),(198,69825498415133),(199,507911),(201,14610325736477352624144),(204,307038147283241843596432998420),(205,72846562295392469364818062),(207,8389607469),(208,1139538264443338925),(213,3020161044),(218,4058752127208774164559),(219,4612194982366664106044),(220,2555860939762476901350322098241609),(221,69823015378970),(223,8781690632659889864870),(226,9335097462319832735908),(227,563004935177420885),(230,8389361723),(231,827437),(232,27112497196),(236,75566940564456010818404530),(238,1153061708313092311),(241,609138438975003871660595593416),(242,139100905914525),(243,1148557009174143191),(244,9445881510652762874046),(245,68726255525973),(246,69827377807422),(249,222109872152620),(253,1139543211977195725),(256,5192928284428645743150858201800861),(257,3099179117818564100100),(266,37480869791098411579678748),(267,16107765865),(268,1153061706769506511),(272,74357830281905344559308966),(273,8560320698775479427205),(274,17281992426353354334483322461829537862),(278,141573583354186630013335751723242993270788),(279,1008885488952246289),(282,30226355602161115267825685),(283,1031444175261311109),(284,134705074331846),(285,123709353992325),(286,450394600306417668),(287,70126110207819738898301060),(289,368660),(290,3837386691974577856580),(292,2292182186670158967271758783127556),(294,57181517570055),(296,1080973872201539612),(300,70126220901799928511668391),(305,122060220784775),(309,127008023134343),(310,126459139653737),(312,9408979020804251001030),(313,139103322218702),(314,309513120224685469469543284740),(316,572024230469156911),(317,4169369527510876143648),(319,1153060607929049303),(320,572019281593229374),(321,468430991934496847),(326,1013398434428207132),(327,8322211925),(329,224306412503116),(330,77380550627781392973037775),(332,563003286044237856),(335,53332488560657),(337,626471413245770012429454573768),(340,1237119),(342,131956832239721),(343,9003056068993060839629),(344,77078356133924276428005582),(347,77380661402831324217827543),(349,563012082808430677),(352,76171182140351087295832212),(354,68725987008541),(356,1148557009375502524),(359,4686035998007800537161),(362,9408884439714182652111),(364,121510330744989),(366,139104327958615),(367,33853944789817235360546820),(369,4612190474917672190012),(373,1148557008301646014),(376,76473561182726933536538812),(381,8449599697538193727694),(387,1044961016020738133),(389,3800290512153287475204),(391,72845344589573134576918664),(394,140202431144086),(395,4868332964281059952613237246247048),(396,4685981958661636407358),(398,117111747141780),(407,131949717749847),(409,76473634987712128990503090),(413,1135037413527888044),(414,1144038014773264510),(418,37783101241481974222462980),(420,120960574849172),(422,9298167940976811319452),(423,15053106167432971141196),(424,37480722248663321169739820),(426,139103255052384),(427,1139543212379906212),(429,1144053409075953751),(430,67625804152854),(431,9408979020804115931168),(434,122060220711062),(441,16174760113),(442,87970997764241),(444,1013427578130890780),(448,57181517660167),(452,38387195238944507204976679),(453,468425493705203782),(455,3542202753600629358668),(458,1148550411634614491),(460,64380760693736904388812860),(463,1035951623716372582),(464,29017651170518961356374044),(465,12839492374438441771036),(466,37480131907821365579317276),(469,1139528367697264668),(477,73752887734224218037059716),(481,387356301358964742),(482,139103053660317),(487,1783495277937418316),(494,563003285574426692),(495,4649007398023202455628),(503,1144040764491153513),(504,1144037465621504206),(505,6174711827),(512,368672),(517,9445746396066402181280),(518,53332153114644),(523,9445881522746920943823),(526,1013431426824650909),(529,47284704755733),(530,1035942826683719814),(531,69824760422436),(532,563012081533165641),(533,16980295892),(534,468430992873914404),(535,1148541614467752086),(539,1062977070777794724),(541,1747451633954234372),(543,1153060608063275196),(545,123709890871453),(547,8560329703775375245439),(548,9408879931166014693577),(549,13490077833),(550,127556839325892),(552,127008492937348),(554,1071984270166769830),(556,9335178530960543686844),(557,1148550411634614494),(561,3837377681477190885412),(571,8892402627247341117606),(578,563003284903239712),(582,4169432579003291901989),(583,1040455223410835663),(584,68727664943149),(587,901257829432703996034072281156),(588,123709890928846),(591,8560302679977648242821),(594,1144046262788145295),(596,9445818456958840709280),(597,73753035317191154129543332),(598,1564694),(600,117111747322013),(604,160535408705540),(606,572024227046481959),(608,1108009218089869462),(609,27112480814),(610,138003005079700),(616,77077913376038260135559344),(620,1148557008704381135),(623,8892375595753301155976),(624,1031448024021835924),(630,1040449725718405255),(633,38388006891177951707627582),(635,5704744965),(638,4058752127208505663561),(644,1148557009375387855),(645,4021818101165808132142),(647,1148536116775346377),(652,4685968444013792444464),(653,807168341448901064183173947460),(666,572010485164662857),(667,10805313564),(673,454910296508121096),(675,4612176966318350286885),(676,279805884713302022934367354884),(683,1153060608667254972),(687,1040453574143393942),(689,139103053717710),(691,77078356160945324436471965),(697,1153061708313116862),(708,216055242866692),(709,218254266122244),(711,213858904293420),(712,222652312633348),(713,3318039),(715,3984965149814021595209),(718,1148557009375371469),(719,1139541013222342862),(723,77380661434359821083853020),(724,3320765255823988736044),(725,1085491219885859022),(726,77078319285472674971369662),(728,16106987623),(729,69827377897573),(730,77078356160951921304895701),(733,3252517),(739,3350823),(741,71335183677961896652873934),(742,631423777164660360175984369734),(744,224854020571180),(745,9335097462319832735945),(746,9445872501254350430382),(747,32946918257610494450909188),(748,1135039062928752745),(749,1044962122512638085),(750,77380587521267337878208573),(751,3187015),(753,3252551),(754,3318087),(755,1035953273654026336),(757,222657145061452),(760,224307217989731),(762,797199263834374224),(763,450392951038820358),(764,27112357908),(766,3318109),(769,140202833862860),(771,16912711741),(772,1085493419378811013),(774,37480832969667857997201452),(779,139648446742613),(780,62128917037073),(781,77380144857964065217847501),(784,1085481872896082056),(785,5132068673496107380244853863981089),(848,463922444504809545),(849,463924093772251215),(850,69827377741886),(859,8560329651540653170750),(860,1148539965200285846),(861,69827377725500),(863,495453140528439366),(865,9408979022454189686972),(867,999917328266281095),(869,378335355927150598),(872,127008023060627),(876,30829859164184106292781062),(880,69827377766487),(885,9445872508951536042172),(886,1139543211977023645),(887,968384434159108228),(889,572019281996005438),(891,1044947826982305928),(892,9445872508950931939516),(894,959379434061930643),(895,9335137996365948010660),(896,69825498669118),(897,9335052421375286984858),(899,9002993009801110864020),(900,131400163115070),(901,10469777441),(902,14429642884),(903,10134519894),(904,1040445326731427912),(905,237588),(907,1040422),(909,508960090515644448),(910,69827377766485),(911,38085295888482371839295534),(913,9445881522749001547998),(917,30226466255621554296102916),(919,454914145604223049),(920,1080989269927731296),(928,454914145604149268),(929,1024020),(930,8389115936),(931,77078319244940828349309135),(933,8389001248),(938,4169432588350818664516),(939,4612172464368527114300),(940,68725651431484),(941,563000536661000252),(942,4169419070955336572998),(943,1564845),(946,1098995421160382485),(947,9445881522749001416890),(951,139102516822173),(952,5704744989),(953,8389304349),(954,1108007568553975958),(958,9445818464106941358256),(962,1040455223679312073),(963,74357498236005668240351430),(967,9445818456958974943392),(974,1148541614467629206),(975,1148541614467727510),(978,9039904516195933970589),(979,8892371098750475092104),(983,1144046262049292393),(984,1144039663100477545),(985,15302459497),(986,125357748265065),(988,9445818456959444811983),(989,1148550411231920335),(991,1135032463845720169),(994,4169432588350818648072),(995,9445881522749001416894),(997,53332421550148),(998,572010485097603104),(1000,1080994217999442092),(1007,508960089911697440),(1011,3837386691975785865248),(1012,9408965508355497582782),(1014,69825296998447),(1016,401455),(1017,1040453574143418569),(1022,8523595835),(1024,9408924972110828986569),(1025,14942326625993236824068),(1026,12684083232),(1028,118207567093831),(1030,9408979023553701355727),(1033,38386863166017186210103340),(1035,76473561164703735578198173),(1036,8560329699926614810760),(1039,1824027674583752780),(1042,981902929958609095),(1043,1040406),(1045,633902378359595187678180262094),(1049,3837359659931050475552),(1053,843823),(1057,140202431144134),(1058,1076486768202145926),(1059,122608969900183),(1065,9445872513900143747292),(1067,1067410293070250052),(1071,37480832969667857997201445),(1072,1098999269787607236),(1075,1098999269653364869),(1076,9445818456959444811977),(1077,990909029500035205),(1079,9408884439714182586569),(1080,9445881521099398504670),(1081,696349),(1082,8449545644995674964101),(1087,1098995421161300116),(1088,1024036),(1089,1148544913002610895),(1092,1108007568553951367),(1093,9445872513899338244253),(1096,1220668),(1097,1139528917520589001),(1098,139102651064477),(1100,138003609215111),(1101,1031448024156020871),(1103,9445881507354093740240),(1105,1148557009375518910),(1108,1139534415481462938),(1109,87970997764105),(1110,8523317296),(1111,9408852908469007302810),(1117,609136020754357694537387278470),(1120,8892375602350102446216),(1122,1148557009375502556),(1124,1148557009039925461),(1125,9445872506202152755387),(1126,1013430876397371487),(1127,10537312390),(1128,3800227458459902197764),(1129,1837521980522930254),(1131,589329584920792348176835461254),(1135,9664471073),(1136,224855832305670),(1138,123709689569481),(1143,8389361709),(1144,5839142919),(1151,110511657238676),(1153,74357719601440902302277839),(1154,954875284611965093),(1155,9335137996365679403184),(1156,1153054010859307153),(1157,1139534415213011092),(1158,9335151509363719110844),(1159,6778159109),(1160,9408979023553500029150),(1163,4058752127208774099017),(1164,1035913683047981077),(1166,463918595878494230),(1167,4228128788),(1170,139652338819167),(1171,131956697792617),(1172,77380144799411770892746909),(1173,508963937866604583),(1174,152837888131090),(1181,3763342978061292322820),(1184,4169459613798484222000),(1186,77380587593335931865243849),(1187,8523669551),(1189,999917325514866823),(1192,1783478785128718412),(1194,120960574890117),(1202,27448025134),(1203,3579087231799477641262),(1207,69827377856572),(1210,454910297112125460),(1213,8523726907),(1214,62126568210477),(1215,508967238012370989),(1217,3763397025106856566790),(1218,468426593351049284),(1219,4026933293),(1225,508963938873499696),(1227,53882311630930),(1229,8523825262),(1231,508966138500743185),(1233,70126220825214540153864254),(1239,508966138500735047),(1246,9335047906772287815708),(1252,5838979091),(1256,1099010815599329453),(1259,8389492828),(1260,450394051624189958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2469728,get4 s2469728 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2469728 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8b2125c0a3121d 0x1f141c882770056 0x342116c2f30f96 0x3461f3857b01d6) (w 0xcca127c3b90df1 0x240a133c8a9012a 0x63c4c1428785ae 0xa760c7893a8523)) (q (w 0xe00180810245 0x41c0d683271239 0x1934014842a8247 0x154c3e88554835b) (w 0x7f425e81ae8543 0xb1e167828e8567 0xb3e20c852113a1 0x116a16bc7650a99))) (q (q (w 0x3c03b42e987ce 0x10ea03bc27d04ee 0x75c440817909ee 0x7b60fb81ec85eb) (w 0xc2633a802f0d01 0x3ea01fc25b007d 0x15dc10b86550966 0x9bc0d881ef05ea)) (q (w 0x18ac017862c85eb 0xbde17b899e8627 0xc6e15c82b50509 0x1a4c33a872f0cd1) (w 0x18da193c6bb0eb2 0x21142bb406f80de 0xcce1ee828e8657 0x1a0c34982c70cc1)))) (q (q (q (w 0xb5e16b81a6858f 0x151a1a5c6d10019 0x11b432f4337866e 0x4ec3be43598d06) (w 0x1bdc14d413b8ade 0x224c045882486d7 0x9e2045c25d0652 0xaf414d41f983f2)) (q (w 0x54101427986f6 0xaf60d8818f0407 0x192a1bdc8df0c9d 0x15fc127437d8036) (w 0xfac1f6829a849f 0x17ac47085f886ff 0x9dc01589af11a6 0x5ac1c383910f8a))) (q (q (w 0xe0e17984e909c6 0x43206dc29701b5 0x227a086c423031e 0x8c14c42978afa) (w 0x4c6098815e8047 0x125c10681a3067d 0x183430781d10862 0x1f2c03588330bd6)) (q (w 0xada0d1c1cf0436 0x2cc0b142998a4a 0xf6291803c8167 0x1122046c5250119) (w 0x1474151416387da 0xade23685968547 0x19a0aac155051d 0x140407c40678a4a))))) (q (q (q (q (w 0x5ae0b5817e81f3 0x20620acc57902b1 0x8240d3417f8622 0x94c41982cd1282) (w 0xac02385990bbe 0x46a015c2f304fa 0x163c05d85b90002 0x130c0e581d30b26)) (q (w 0x6c409281a70352 0x275a000c1af0846 0x8c403a40478726 0x17c3104075823e) (w 0x19f4237865c8177 0xabc006849d006a 0x145419684330446 0x11742908233068e))) (q (q (w 0xecc119852110c2 0x54e25b8152806b 0x148420c84750869 0x46e00a811a8447) (w 0x25f2039c14300e5 0x1e1c204414383a6 0xb3616c886a84a7 0xb3442183af01a5)) (q (w 0x210c1b540d38a1e 0x8cc1a4416382c6 0x22441cc42338782 0x97c095845485b3) (w 0xdae23a85da865b 0x109a1c3c19d06f5 0x202418c43998226 0x5c0d443198de6)))) (q (q (q (w 0xec32f40178032 0x6634285e708ce 0x169a0a0c2d30281 0xfac1d887670f4a) (w 0x91442f42d38a4a 0x57e20a815f085a 0xea6266821909e9 0xebe0be803b00fd)) (q (w 0x4a623c81290441 0x7fc3af81bd0541 0x112c43a800c837b 0x24120ffc3310d8e) (w 0xdcc21986ff120e 0x1bac42981c10a22 0x70623f851d0936 0x13c2110c3e50f71))) (q (q (w 0x4a40cb841310ae 0x1c20cbc4790996 0x242413181bf0302 0x1c61f282610336) (w 0xa6c3b382b51195 0x9cc175827f080e 0xf61f38525007a 0x1e00380510121)) (q (w 0x61c29c81ff0379 0x9cc17084170432 0x43c1f3823903ce 0x16aa028c2eb01a2) (w 0x24604682970f76 0x22ea068c3030529 0x60629283e701aa 0x61e304889b0019)))))) (q (q (q (q (q (w 0x230411580ed0791 0x120c05d805f0dde 0x4b4188852507ce 0x42c49440ed8216) (w 0x28406886450536 0x11c430d40a18ce6 0x13440ad81568337 0x4742554157898e)) (q (w 0x150414d84d5028a 0x15c40f485730a06 0xb6c0c0411d8832 0xf9c19480f50ae6) (w 0x102c254829a82b7 0xf8c14d41bf8f1e 0x197402e867883d3 0x176024839303d6))) (q (q (w 0x105419c810106a1 0x20cc25b8153029a 0x10141b7827b0fce 0x20ec03582f30e36) (w 0x1924329865502a7 0x11143ae41ff82a2 0x8144a081af0002 0x81641d82f30412)) (q (w 0x81c09f83390459 0x69c27b842303de 0x192432982f3040a 0x14941a981ff0caa) (w 0x4fe29c854502a2 0x86c12582450261 0x20ec098c001082a 0x4fc32541ff8846)))) (q (q (q (w 0x27419c8076827f 0x1d1400a823c80ef 0x220420081eb0e86 0x71a10cc6570413) (w 0x195c0e3c1eb0726 0x192c11cc3530457 0x85413e413f827e 0xd0c19f80110642)) (q (w 0x85605180170352 0xc2a09fc13f0c9d 0x2d40f88207091a 0x69c1ba8423013a) (w 0x8144488313034a 0x85417980fd020a 0x19f432e865702a6 0x12402e88730cf6))) (q (q (w 0x142c108405d82a2 0x64405582f7053e 0x20ec1798013020a 0x19bc338866b00da) (w 0x193c0a8805d0cb6 0x7c4402405d827e 0x138c243835105e2 0x20cc168814d0436)) (q (w 0x10141b7838507be 0x124035871b01c2 0xb2c35f406d85e6 0x25fc15583510b52) (w 0x7d42bb84b309c6 0xdbc1e581ef03e2 0x2264422836281c3 0x14942b885730a26))))) (q (q (q (q (w 0x59c000868c827f 0x7bc0d7820f0346 0xf2c1c287c7118a 0x12426e80ab053e) (w 0xa6a0a6c5790a8a 0x1640848153861e 0x18fc31782d3033a 0x15e42a284dd0346)) (q (w 0x21cc1af814d0a12 0x19e20a6c6490a4a 0x13740a6865d0346 0x5361af85450092) (w 0x59e0ce805902a5 0x53602e814d0431 0x56426781e50e15 0x149423f849b0592))) (q (q (w 0xb4c0ce815282b3 0x9f43208631008a 0x13741c883fd02be 0x14242bc854501fa) (w 0xe0432940458436 0x27420f81d10b22 0x1d0415b84630846 0x92c0e787cb008a)) (q (w 0x40c08286510436 0x174326804902b2 0x59a022c14d0092 0x18dc314850905a6) (w 0x17402285790cba 0x40c08280fd0092 0x1241154045829a 0x21c14d4045808a)))) (q (q (q (w 0x222c1d886ff03de 0x69c03481130846 0x14e422e8873034a 0x7244628579005e) (w 0x1fa017c26d0592 0x1174136802f060e 0x265a017c05d008a 0x3a42fc404586e2)) (q (w 0x16a42f583a503e2 0x192a022c1cf008a 0x200c185402f805e 0x8340f881d1047a) (w 0x17644081d70802 0x180a017c02f0c9d 0x14e42bd85671116 0x7bc1468642810f))) (q (q (w 0xac4175808701ee 0x21cc32b85250af6 0x3e426b81bc81ef 0x14e415882eb03ce) (w 0x3dc32b83e70af6 0x3de017800b0c9a 0x73c248852905e9 0x6c40f8830b0caa)) (q (w 0x17407e80cb016a 0x1d0c04e80990a4a 0xf9c096804b0ca6 0x9d20a6c1d709ee) (w 0x3ec27c84b70702 0x274000823d0922 0x22043a1883b068a 0x19f41cf81b70852))))))) (q (q (q (q (q (q (w 0x5440eb84f7029a 0x3de07b802f0016 0x49416182750689 0x6cc0d8829b02da) (w 0x32c00680b50012 0x69c04c809d1296 0x2602584f7034a 0xfd403388731379)) (q (w 0x199c15881e705b6 0xd12033c00b0cba 0x2204004883b073a 0x1994096808d0216) (w 0x18dc005865d07ce 0x75c33184f70ee6 0x2601780f700ce 0x192a033c4450b99))) (q (q (w 0x203413940098012 0x23407c80a10b4e 0x69c29283e70afa 0x195a050c02f0012) (w 0x28605080f7835a 0x142425182730aad 0x70c45440f98afa 0x3e4267829b028a)) (q (w 0xbac0f38509049e 0x244068841c81f3 0x181c1f3857d011a 0x2405081c901f2) (w 0x108a046c0f7005e 0x2c2be813f03de 0x75c00481a707ce 0x1932004c08d005e)))) (q (q (q (w 0xbc004808d8016 0x3c0d440098c96 0x3e00b87c50022 0x142416982010535) (w 0xbc2008c5390af2 0x384201402f8636 0xba048c22f05f2 0xfb4283829b078a)) (q (w 0x1bbc0e4836506d2 0x29c05681a7062a 0xbe29280990186 0x195c29c80910c4d) (w 0x12cc2fa80068123 0xd8403c87e905ca 0x4d402d400784aa 0x210c14d80530602))) (q (q (w 0x17c03280db000e 0x1e05e80bf0a72 0x7bc003837b0121 0x23fc05a870f0362) (w 0xd4c0e38657005e 0x1954004852500be 0x5740488618800f 0x42432a80fd0412)) (q (w 0x194c06e8525000e 0xbe4398634800f 0x42003c64f000e 0x4601782390a4a) (w 0x1e32780070012 0xc2a017c5b10ca5 0x440174053816a 0x1e3278009000e))))) (q (q (q (q (w 0x1d2008c57b00a1 0x1d0c32b402f815a 0x4432b40518022 0x124403380fa80b7) (w 0x7bc0f8830b0caa 0x23fc05a81b10366 0x176292805d01fa 0x2fc24080750019)) (q (w 0x246415d810b0d1a 0x28c02d805d0d2a 0x440288099013a 0x146096805f07ce) (w 0xc442be8537081d 0xf9c1fa887300a2 0x3401780e280a3 0xab42ec889b0ee6))) (q (q (w 0x1174096805f0022 0x2ec08780ec8023 0xc442be8869081e 0x1c1f380510022) (w 0x1932003c64b0012 0xc1c14740118092 0x1a5a017c6870cfa 0x119434280f1060e)) (q (w 0x4422e82ad005e 0x1a8c153872a805f 0xc7c0aa8333008e 0x13dc26e864d051e) (w 0x195c164867880a3 0x16e0e481d7051e 0x118402d826f00a1 0x7ac183868c80a3)))) (q (q (q (w 0x193c02880f10d2e 0x2401784830022 0x1e003808d000e 0x2620083f911dd) (w 0x192a017c49313ad 0x240184007800e 0x1d0c4408015046a 0x1d6c109804c8013)) (q (w 0x9241c182b6809b 0x26143e583de80a3 0x1924328871b0436 0x8b415b405b8fbe) (w 0x1d7413e802b0492 0x194410a82f30436 0x195402d81050c92 0x1574015c873038e))) (q (q (w 0x117423a8353087a 0x14413e405b8c9e 0x14600782f30436 0xc5c0898039026d) (w 0x188c46f81a500b2 0x147417983c500da 0x195c32486350a72 0xe62ae8873060e)) (q (w 0x237c2438195102d 0xbcc1e2806d09d2 0x192431a851d0342 0x62c43983070cae) (w 0x106416a855d0072 0x85c32a800700b6 0xe4493802a8073 0x1c1a9843d0aba)))))) (q (q (q (q (q (w 0xa3c326402b8c9e 0x1c23a8039860e 0x14433c40598056 0x249c024865d0cfa) (w 0xae015864f00b2 0xc5428382370871 0x15ec01e40518f3e 0x195c2b582f4807b)) (q (w 0x4840f78453023a 0x2d401e81b30362 0x148c228811f00a2 0x11d416a841b07ce) (w 0x17da028c0070832 0x1443244059831e 0xaec32b40518056 0x249c01e865100b7))) (q (q (w 0x1d5c19b875a80bb 0x1d0c44081d700cb 0x1a3c01e821b0d36 0x144493805d0cca) (w 0x16201ec02b000e 0x3cc0a38051847a 0xe141608437003e 0x2244026809d0216)) (q (w 0x75c3a1811309ee 0x11d404386571102 0xde400385230836 0x7e01e802b10e6) (w 0x7c33c81ad00b5 0xf432e867d08de 0xd2a00fc02b0016 0x96c23d844d0462)))) (q (q (q (w 0x58a015c0cd0256 0xf612d847b00be 0xe2026c007003e 0x7c327800708f6) (w 0x28c2eb4039809a 0xccc02388f1013a 0x19e4147831f081a 0x7ac197867c80b3)) (q (w 0xe4008805908d2 0x13400f826f0c9e 0xcc4019800c8023 0x96c01f879d093e) (w 0x174c14d40338f0a 0x22bc14d403981d6 0x10dc049808f0452 0x1d416080cb001a))) (q (q (w 0x26408984430216 0x21cc3a181a506f2 0xe432b81d700be 0x44019841910de) (w 0xe6003801f08f6 0x1064291845704be 0xfe00f800708f6 0x1c01f812b0071)) (q (w 0x42c47284108073 0x15ec26c827301d6 0xaec439865706f2 0x19f401c867908d2) (w 0x1c00f847b0066 0x2312008c0110016 0xc1c327401f8546 0x4400f84790cae))))) (q (q (q (q (w 0xe1c09d4033800e 0x15e40ee829b0efa 0x148c32b85390a12 0xe60038479098e) (w 0x1a0c10d846d00c9 0x22043a181c70cbe 0xcc01c803f83ae 0x302019c3530022)) (q (w 0x11dc23c82591086 0x200428a825b098e 0xce00380110066 0xc1413c85d503c5) (w 0x18b40ce84f509e2 0x86c23681970156 0x1c8c00f83cb0cf2 0x19dc32e85791146))) (q (q (w 0x131c291828f0cae 0xc1a00fc00708f2 0x23bc11e403988f2 0xc7c478846d13b2) (w 0xb8c04e80a30092 0xe43a1803f1102 0x7c0eb864f0726 0xcc00884dd000e)) (q (w 0x72421181a6803f 0x5ec14d83b10d86 0x21cc09082570756 0x25140f781af04e2) (w 0xa3c32b85791146 0xe60038479098e 0xe40eb82e30c9d 0x4426e801f04de)))) (q (q (q (w 0xb542d5401f8066 0xf9c438851102ae 0x7c04683950afa 0x46003801108f2) (w 0x7e00782f30a91 0x1682008c0110c95 0x5405282bd02f2 0xa6a019c1170006)) (q (w 0xe6289853f091e 0x11a01fc32309fd 0xa6a023c8ef05be 0x131c2be83950336) (w 0x3d4444832a809b 0x116202cc3290a4a 0x26415c81a70392 0x147c1df887f068e))) (q (q (w 0x17605a84ac80b7 0x16c1bf836700b2 0x14e400883290a4a 0xd9a032c58300b3) (w 0xca4292813f00ba 0x8cc328405d8022 0x1d0c38582d90132 0x195432b871b03ae)) (q (w 0xdfc1e5805902a2 0x166327801100ba 0x192202ec2bd1101 0x3d202cc06500b2) (w 0x1494449837f0116 0x19e0eb82d880cb 0x2f400680b10989 0x14943ba88891056)))))))) (q (q (q (q (q (q (q (w 0xa6414d82270652 0x1ea036c0110a1e 0x4d406c811100e6 0x9741b0809711fe) (w 0x9c142828b0dde 0xc741a482bf069a 0x69c0d280990226 0x12c4113805f0652)) (q (w 0xa6c03684b10c0e 0x143c03285830532 0x1d0a013c01100b2 0xeb414d405980ba) (w 0x14942ce85090b6a 0x12140f885a880bb 0x834011864902d2 0x8e0eb874b0802))) (q (q (w 0x8c385804f11bd 0x9a400682c30cae 0x22240c28425017a 0xca429280f506ce) (w 0x44013805d0022 0x13e0ed80c88047 0xb5a011c0230c9d 0x7bc3f485030a52)) (q (w 0x2d419481d70362 0x149407a82db085e 0xb6c48886570022 0x604292801101ea) (w 0x19601380110652 0x44032801b004d 0x220c2b18866804f 0x9c28f832908a2)))) (q (q (q (w 0x13142d640658022 0x6c43aa81ef0426 0x1b632486550022 0x1a1c34480670d05) (w 0x2c41b580b500da 0x3d422883670482 0x9c3f983290a4a 0x13a032c0650022)) (q (w 0x129c2e5404f8206 0x76404a87030536 0x1b620c85390ac6 0xca40d880b50d71) (w 0x160c08e81ef0022 0x249c20c82d500da 0xca4292806508ba 0x19600880270fe6))) (q (q (w 0x6cc0f781210231 0x9841b680b50362 0x44194852509a6 0xb94273865480db) (w 0x4dc0c580c50812 0x4842bb84b3089e 0xe9c0d881b303de 0x8ec01080390536)) (q (w 0x3d409684510096 0x9c194848f0a4a 0x44032842f016a 0xa6c012800c8043) (w 0x84493803506d6 0xd4c03280d5091e 0x4401387f30652 0x1bbc37e88248043))))) (q (q (q (q (w 0x9628782cd01a6 0x7bc2a685cd0ca5 0xe6c0f0870b041a 0x9432b864f0c6a) (w 0x149401183630482 0x44010805d0652 0x48402088d6804b 0x2d40d881b303de)) (q (w 0xca4292826b06ce 0x131c03680110fe6 0x96010802508f2 0x94011803b00f9) (w 0xdac3d940238022 0x9ac1b380bd001a 0x443f983290a4a 0xcea011c0250046))) (q (q (w 0xea40a0847f0ebe 0x1eec2b6854106e6 0xca40c0815b099a 0x149407a801b00ba) (w 0x8401182e90afa 0x14e402d40218022 0x4419486570022 0x841f683eb0536)) (q (w 0x96058800c8047 0x1c32013c2d90ca1 0x189c31a83750166 0x1d0c055809902ba) (w 0xfac1f683cb009e 0xf9c32780110042 0x18f201cc0230042 0x75c0ea8689112a)))) (q (q (q (w 0xf401d82ac8083 0x181c16c403d8022 0x12c401e80230ca2 0x192432a88930076) (w 0xfb41f5829b0022 0x137a011c0390042 0x192201ec48300be 0xfac14d803d0072)) (q (w 0x8c008802107da 0x8e30b86748043 0x834107816b12c9 0x196201cc1ab03e6) (w 0x86c25c404b8042 0x1dc01c851b043a 0x101403587cd0526 0xf3c40f85bb0bc6))) (q (q (w 0xe61ea806b06a6 0x13e1a981f70219 0x12c01c83f707aa 0x7cc3f6820e8073) (w 0xb9c20085eb1026 0xe403587cd0806 0xe6324864b0096 0x69a011c0210045)) (q (w 0x108c0ff81750db2 0x1c5c0fb802d0ad2 0xfe43fe8827084e 0x14d4027402d86a6) (w 0xb601c804b005a 0xe60fe81750ad1 0x16941a180170b11 0xfcc0c7892d0846)))))) (q (q (q (q (q (w 0xb60168648802f 0x17942f884210a35 0x17142e384ff0352 0x7c09380850102) (w 0x24ac299897b096a 0xb6016864a803f 0x205a027c91f0ad1 0x147424d81a10252)) (q (w 0x149c20c869f0546 0xdc03087b1038e 0xb422e802106a6 0x10fc2938062806f) (w 0x842c08151003a 0x243437f401d88ba 0x9b403f851d0936 0xfe4027405b88ba))) (q (q (w 0x260c3f88171041e 0x72c00e805b087a 0x69c089814f0392 0x5c2118427070a) (w 0x7dc38e8717031e 0xb41fa8353006e 0xd5a011c023003b 0x1bc03486450732)) (q (w 0x8c439871d04a2 0x192c016801d06a6 0x7dc1548318803b 0x15fc07781be8047) (w 0xa6a016c90b01ae 0x15fc0fd827f0442 0x13e02a8674806f 0x1561f083e505f5)))) (q (q (q (w 0x7f40b7892b02ed 0xb42bf81c080b7 0x27c002402d877a 0x132403840058136) (w 0xbfc12a80ba80bb 0x9841f2825280cb 0xecc14d406b8a4e 0x63202ac3e500aa)) (q (w 0x121c111406d83aa 0x1c61db816080df 0x11a012c0a90049 0x28c0eb875b03d6) (w 0x892023c3930e86 0xf440dc407387ee 0x1bc4b74075879a 0x16e0ba805a80df))) (q (q (w 0xa6a03bc0f10d2d 0x11d413382af050e 0x25d203cc51d0832 0xbbc1c7407b89f6) (w 0x16c01c89930a62 0x33a01cc7f103f2 0x83406f808306ee 0x6ec3fe85c1034e)) (q (w 0xe44c181270396 0x1c5c0fb8143031e 0x19b400e866a8073 0x15fc15181c080fb) (w 0x1a7c010867e8103 0x216025864c8107 0x21e33b80210d15 0x22b2045c1f70845))))) (q (q (q (q (w 0x80a046c1d3130e 0x1d0c0d2818f0116 0x75c0fb882701ca 0x245c16886a08117) (w 0xe2c27c84fb04ea 0x2dc477819f022a 0x91c1268243034a 0x64a047c1df08ce)) (q (w 0x82c365858b01fe 0x234409189c90e8a 0x20ec3a18881002a 0x75c2338049049a) (w 0x23c1ae819e8123 0x46c0d3408f848e 0xa740d74093834a 0x7dc1488716812b))) (q (q (w 0x2764728818812f 0x8434e409f8f0a 0xf2c4d140a18cfa 0x7dc38b84470242) (w 0x1974147865a8147 0x15a427c81b4814b 0x2a60fb899b027a 0x19d200cc0190cd9)) (q (w 0xe5c1a740ad8022 0x1c43dd81e88163 0x18d40b983b70cb2 0x1d1c24c40718caa) (w 0x2ce241803b02c2 0x19e205bc08d0151 0x1a0205fc65d08da 0xa6c1ca80c183da)))) (q (q (q (w 0x17c32787a70e22 0x2552061c26f007a 0x5fc032834b07e2 0x17c01084ed0fe6) (w 0x6b4061867e80cb 0x302032c45d00ca 0x7b404340c38022 0x17c22e80c302fe)) (q (w 0x6b433f406580ca 0x3140bf864e818b 0x19602f845d00ca 0x1e1400d849f047d) (w 0x19433e868704b6 0x1ec200dc45d00be 0x13ba032c02103da 0xc3425083cb0e12))) (q (q (w 0x174139829b006e 0x1efc2bf827f03ee 0x1ec4493845d00ca 0xd6400d80bf0042) (w 0x31200dc6530036 0xec01580110182 0x694089806e806f 0x55c438405d83ae)) (q (w 0xd4301830300cb 0x17434081890afa 0x19f406280c308ba 0xd600d80370c9e) (w 0x9400684e102c9 0xb3c194814504d6 0x4a4044852106d6 0x196202ec5270832))))))) (q (q (q (q (q (q (w 0x152037c02103da 0x1561b5845107c2 0x2332037c06f0069 0x12cc14d8569061a) (w 0x114c260810b0886 0x21cc09080b50c8a 0x19cc0fb8717104e 0x22402e80810106)) (q (w 0x25ea02ec5270832 0x48403184530966 0x7dc0468717031e 0x106402e80a100c7) (w 0x156202ec5270042 0x6940e480410546 0xd5c0a281130a7a 0x4a428e849b0342))) (q (q (w 0x1bc02e86870d12 0x106401b80350a4e 0x6e329801b08ba 0x1cc433c805f013d) (w 0x11a426e845d0f6a 0x1c4417e8288806b 0xcb42528042806f 0x23fc053800d04be)) (q (w 0x209c09080b500ae 0x3601b805f0e2e 0xcf4439863b0216 0xec02f80110cd6) (w 0x137422e864f0cba 0x10600d803508de 0x71446781330195 0x60c14d8265108e)))) (q (q (q (w 0x1e44de840900d6 0x7b4333851d04ce 0x117443982510216 0x8403085270832) (w 0x137432f80550cb6 0xd4020846f0056 0xa6a00dc6530036 0x1a040088395007a)) (q (w 0x9bc02f803703da 0xeea01ac67b08f2 0xa6c0f1823b0a0a 0xe5429184c70e8e) (w 0x2640f686810022 0x19ec23c81d7034e 0x31433e80350a8a 0x17c0bf40378c9e))) (q (q (w 0x242c32b404188f2 0x96194826b004a 0x7dc0c780050e25 0x241c0e48138800b) (w 0x233c4554043849e 0x19cc32285430216 0x1402186670d22 0x98413284c10536)) (q (w 0x209c05180b50482 0x11e429381ed004a 0x272012c04b0082 0x1952020c05f08f6) (w 0x193c3298037004a 0x19e42d980c4804b 0x19c063867e806f 0x1a04008867909ba))))) (q (q (q (q (w 0x9400d864f006e 0x1063c28040806f 0x10400d80390c91 0x12c01b80250ca6) (w 0x11ec0514041806e 0xe432f804384b6 0x21c3428037004a 0x192012c01b0082)) (q (w 0x15f401bc30307d2 0xd40f686810312 0x19ec33e80c508ea 0x7b402e4035804a) (w 0xd401284750056 0xd401086530cb2 0x9bc02f800c8057 0x1972006c10b0aba))) (q (q (w 0x1431d800d0072 0x137433d801b08ea 0x142006c0250056 0x88c25781470006) (w 0x13840d28113002a 0x15140eb81a70132 0x3ac2cf40038836 0xc33f88c909b2)) (q (w 0x19ec00686810022 0x3601584dd004a 0x149c23a802100c5 0xac26e800d0832) (w 0x340258653004a 0x7b432b400d8c9e 0x195a00dc00d0052 0x157400681ed06b6)))) (q (q (q (w 0xa6c1ca86588043 0x17c3d3803d04ae 0x1c1a012c00b015a 0x78c04c85050a2a) (w 0x148c26387470e86 0x9432c8657072a 0x2b4014835308f2 0x34327800b0042)) (q (w 0x11a432840258caa 0x2bc30381a68057 0x19c32b40358132 0xa4012802b0ca2) (w 0x193c0058021015a 0xdc0264025801a 0xc23a86590afa 0x195c32780250036))) (q (q (w 0x192a001c00d0052 0x8433a401b8016 0x193c00580030022 0x22001c653001a) (w 0xb143a18033058a 0x195c010c0031102 0xcd421e8029004b 0x80c0d3402b810a)) (q (w 0xca42af4033834a 0x5c42b483cb124a 0x63c01981cb012e 0x2d4036808d0e2e) (w 0xcd421e80030362 0xae01581f70aba 0xca01bc46905b1 0x5401840398172)))))) (q (q (q (q (q (w 0xb1a018c1a7034a 0x19a418f83070e5e 0xfd43708675009e 0xc32685450022) (w 0x19e2020c02b087a 0x25c1ab82b300f6 0xf0c21381010226 0x23435b818f00fa)) (q (w 0x195c052830903ee 0xfd400884790082 0x136015843d0006 0x75c23a804f064d) (w 0x442a2804103da 0x106015843d0006 0x11bc007814b0129 0xc16e83d31392))) (q (q (w 0x16c2d4400f83ee 0xbcc140801f0722 0x1f433e801708de 0x1c5c0c78701001e) (w 0xc240fb808d104e 0x1340208657014a 0x10f400183f50022 0x11c33a400f8056)) (q (w 0x1eba00fc1ed0022 0x19d43408049060e 0x7c26e81ed0022 0x62c0b88518803f) (w 0x44c0808137012e 0x19ac2138423002e 0x23438b86b70242 0x7c32b830903ee)))) (q (q (q (w 0x3c137805f08f6 0xac008843d0006 0x72008c04b001f 0xc015800f0086) (w 0xba007c011087a 0xf342e885eb0162 0xc40f881d107a2 0x240e781d700b2)) (q (w 0xcd401082c51076 0x8440a480928013 0xa4c2dd8965034a 0xfec176807512a2) (w 0xf341e8883b05e6 0x1cc20a80448023 0x4c13b829f054a 0x91c41d83d10022))) (q (q (w 0xbcc176871e8023 0x2ac19280130506 0x20ec00886a109fa 0x2403f80770cce) (w 0x460148335001e 0xd1409180e90469 0x93404888d1006e 0x20ec19a8467011e)) (q (w 0x22043a1801503ae 0xa432b80030c92 0x1c2001c64d0022 0x14a008c03b004e) (w 0x39c47f88ef039a 0x75c0d3809b01fa 0x1d140a481068027 0x4404d80130422))))) (q (q (q (q (w 0xd40d381a5002a 0xcd4014802503ae 0xf43a381e88023 0x11741f782ad0166) (w 0x3c004864f0022 0x195c01480030076 0x1b84001c64d0052 0xf5c07383a08013)) (q (w 0x1a9410682ab07b2 0x7dc0eb896f0d76 0x195c0018009066a 0xe2001c64d0052) (w 0x2c41380e503ae 0x1962004c6e10c9e 0x2e0078003000e 0xe240d740098012))) (q (q (w 0xd52008c1f707a6 0x195c03b80110036 0x2c001800f0012 0xe741c684f28013) (w 0x75c38e852b0a9a 0x3c003868103ee 0x31400480030cd6 0x1e02580038012)) (q (w 0x2600183530116 0x1432b88950c69 0x240018353000e 0xc1a9808a8013) (w 0x5c4b381a68017 0x2dc25f864b0846 0xd4c00e826f128e 0x24329800303ee)))) (q (q (q (w 0xc1a98085001e 0x2ec05386ee8023 0x42c18888ff00ae 0x4e00186450d36) (w 0x5631c86ed0ce1 0x19c42bf827f0bb9 0x4c344401b8066 0x5600a866c803f)) (q (w 0x19b408580230035 0xaac097401b8c72 0x14c42d4821f0682 0x92c2c88323007e) (w 0x69c08080010986 0x12fc220801f002a 0x23fc05480230132 0x1c5c046800904de))) (q (q (w 0x7dc0c7800d128e 0x4429b8827016a 0x560018353000a 0x19cc33384230261) (w 0x7e001818f06a6 0x14c400b83a30331 0x16442fe8323007e 0x420a824b0bf2)) (q (w 0x5400f801b0846 0x144138947031e 0x44006800903ee 0xd4c042800306a6) (w 0xd4c042800b0006 0x1dbc31f40058006 0x3c19483af0076 0x225433340098006))))))))) (q (q (q (w 0xc007801d00d2 0x192c4a380008023 0x118423380110012 0xc1a9806d03ee) (w 0x6002800f0ca6 0x176400980bd030d 0x1194007868902fa 0xc1a98005001a)) (q (w 0x18d437686548013 0x3423280090c9e 0x260018353000a 0x199c0a8802d0cbd) (w 0x3c004826d00d2 0xc1a9800d08ce 0x21cc00c4009800a 0x1dc41be400f801e))) (q (w 0x19240ea8003001e 0x400684670012 0x2c002800306a6 0xe) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h20 h28 h32 h44 h58 h59 h64 h76 h79 h92 h108 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u91 := (R u92 (R u84 (R u76 Z1428 76) 84) 92)
  have u90 := (R u92 (R u84 (R u76 Z1434 76) 84) 92)
  have u124 := (R u92 (R u84 (R u76 Z1440 76) 84) 92)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u26 := (R (R (R Z3964 u15 15) u79 79) u90 90)
  have u27 := (R (R (R Z3965 u15 15) u79 79) u91 91)
  have u60 := (R (R (R Z3978 u15 15) u79 79) u124 124)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2469728 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3752⟩,⟨(R u1 Z408 1),Z1851,(R u84 Z2689 84),Z4132⟩,⟨Z792,Z2044,(R u121 Z2930 121),Z792⟩,⟨(R u85 Z1167 85),(R u101 Z2316 101),(R (R Z3315 u96 96) u124 124),(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1730,Z2551,Z3871⟩,⟨(R u26 Z478 26),(R u37 Z1907 37),Z2793,(R u26 Z478 26)⟩,⟨Z936,(R u57 Z2070 57),(R u121 Z2980 121),Z936⟩,⟨(R (R (R Z1282 u81 81) u90 90) u91 91),Z2351,Z3412,(R (R (R Z1282 u81 81) u90 90) u91 91)⟩⟩,⟨⟨(R u65 Z130 65),Z1765,Z2607,Z3954⟩,⟨(R (R Z564 u79 79) u91 91),(R u101 Z1941 101),(R Z2829 u53 53),(R (R Z564 u79 79) u91 91)⟩,⟨(R u85 Z1062 85),(R (R Z2142 u58 58) u170 170),(R u121 Z3144 121),(R u85 Z1062 85)⟩,⟨(R u85 Z1482 85),Z2373,Z3500,(R u85 Z1482 85)⟩⟩,⟨⟨Z247,Z1808,(R u60 Z2649 60),Z4106⟩,⟨Z681,(R u101 Z2000 101),Z2869,Z681⟩,⟨(R u85 Z1111 85),Z2214,Z3227,(R u85 Z1111 85)⟩,⟨(R u26 Z1519 26),Z2409,Z3644,(R u26 Z1519 26)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 Z1620 32),(R Z2483 u108 108),Z3773⟩,⟨(R u65 Z434 65),(R Z1869 u108 108),Z2764,Z4139⟩,⟨(R u76 Z814 76),Z2049,(R u121 Z2934 121),(R u76 Z814 76)⟩,⟨(R u85 Z1171 85),Z2332,Z3319,(R u85 Z1171 85)⟩⟩,⟨⟨Z88,Z1750,(R (R Z2562 u58 58) u178 178),Z3906⟩,⟨(R u76 Z489 76),(R u37 Z1912 37),Z2797,(R u76 Z489 76)⟩,⟨(R u84 Z969 84),(R u121 Z2093 121),Z3105,(R u84 Z969 84)⟩,⟨(R (R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58) u154 154),Z2358,Z3428,(R (R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z1774,(R (R Z2616 u59 59) u179 179),(R (R Z3969 u15 15) u79 79)⟩,⟨(R u92 (R u76 Z603 76) 92),(R u37 Z1961 37),Z2838,(R u92 (R u76 Z603 76) 92)⟩,⟨(R u21 Z1077 21),(R Z2165 u108 108),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1077 21)⟩,⟨Z1500,Z2380,Z3517,Z1500⟩⟩,⟨⟨Z291,(R Z1814 u97 97),(R u60 Z2658 60),Z4113⟩,⟨Z690,Z2017,(R (R Z2885 u64 64) u184 184),Z690⟩,⟨(R u21 Z1131 21),(R Z2220 u108 108),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1131 21)⟩,⟨(R (R Z1548 u90 90) u96 96),Z2416,Z3661,(R (R Z1548 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R Z2487 u108 108),Z3817⟩,⟨(R u65 Z446 65),(R u37 Z1879 37),Z2768,Z4146⟩,⟨(R (R Z827 u79 79) u96 96),Z2054,(R u121 Z2939 121),(R (R Z827 u79 79) u96 96)⟩,⟨(R u32 Z1202 32),Z2340,Z3325,(R u32 Z1202 32)⟩⟩,⟨⟨(R u1 Z104 1),Z1754,(R (R Z2567 u58 58) u178 178),Z3911⟩,⟨(R u76 Z500 76),(R u101 Z1932 101),(R Z2804 u117 117),(R u76 Z500 76)⟩,⟨(R u92 (R u84 Z1017 84) 92),(R u121 Z2106 121),(R u57 Z3117 57),(R u92 (R u84 Z1017 84) 92)⟩,⟨(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),Z2365,Z3449,(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u84 Z179 84),(R Z1788 u33 33),Z2641,(R (R Z3973 u15 15) u79 79)⟩,⟨(R (R Z642 u5 5) u15 15),(R u37 Z1972 37),Z2842,(R (R Z642 u5 5) u15 15)⟩,⟨(R u21 Z1082 21),(R Z2169 u108 108),Z3205,(R u21 Z1082 21)⟩,⟨(R u26 Z1507 26),Z2387,Z3525,(R u26 Z1507 26)⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z1819,Z2674,Z4120⟩,⟨Z718,Z2025,Z2907,Z718⟩,⟨(R u21 Z1142 21),(R u37 Z2281 37),Z3260,(R u21 Z1142 21)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R Z2432 u79 79),Z3668,(R u32 (R u27 Z1554 27) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1725,(R u121 Z2516 121),Z3825⟩,⟨Z459,(R u101 Z1895 101),(R Z2778 u53 53),Z4153⟩,⟨(R u26 Z903 26),Z2060,(R u121 Z2944 121),(R u26 Z903 26)⟩,⟨(R u84 Z1220 84),Z2344,Z3351,(R u84 Z1220 84)⟩⟩,⟨⟨(R u65 Z126 65),Z1758,Z2591,Z3950⟩,⟨(R u27 Z532 27),(R u101 Z1937 101),Z2813,(R u27 Z532 27)⟩,⟨(R u21 Z1046 21),Z2135,(R u121 Z3132 121),(R u21 Z1046 21)⟩,⟨(R u21 Z1462 21),Z2369,Z3488,(R u21 Z1462 21)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z1798,Z2645,(R (R Z3980 u15 15) u79 79)⟩,⟨(R (R Z668 u69 69) u79 79),(R u101 Z1995 101),(R Z2855 u117 117),(R (R Z668 u69 69) u79 79)⟩,⟨(R u85 Z1104 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3209,(R u85 Z1104 85)⟩,⟨(R u32 Z1515 32),Z2399,Z3635,(R u32 Z1515 32)⟩⟩,⟨⟨Z401,(R (R Z1842 u44 44) u164 164),(R u84 Z2680 84),Z4125⟩,⟨Z722,Z2031,(R u57 Z2923 57),Z722⟩,⟨(R u85 Z1156 85),(R Z2299 u173 173),Z3292,(R u85 Z1156 85)⟩,⟨(R u32 Z1562 32),Z2439,Z3745,(R u32 Z1562 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3756⟩,⟨(R u1 Z411 1),(R Z1865 u108 108),(R u84 Z2692 84),Z4133⟩,⟨(R u32 Z793 32),Z2045,(R u121 Z2931 121),(R u32 Z793 32)⟩,⟨(R u85 Z1168 85),Z2325,(R (R Z3316 u96 96) u124 124),(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1735 u33 33),Z2553,Z3872⟩,⟨(R u26 Z479 26),(R u37 Z1908 37),Z2794,(R u26 Z479 26)⟩,⟨(R u27 Z954 27),(R u57 Z2074 57),(R u121 Z3036 121),(R u27 Z954 27)⟩,⟨(R u26 Z1305 26),Z2353,Z3418,(R u26 Z1305 26)⟩⟩,⟨⟨Z139,Z1770,Z2610,Z3957⟩,⟨(R u92 (R u76 Z594 76) 92),Z1958,(R Z2830 u53 53),(R u92 (R u76 Z594 76) 92)⟩,⟨(R u85 Z1066 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3150 121),(R u85 Z1066 85)⟩,⟨(R u85 Z1487 85),Z2374,Z3501,(R u85 Z1487 85)⟩⟩,⟨⟨(R Z269 u5 5),Z1809,Z2650,Z4107⟩,⟨Z683,Z2009,(R (R Z2880 u64 64) u184 184),Z683⟩,⟨(R u85 Z1112 85),(R Z2217 u108 108),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1112 85)⟩,⟨Z1536,Z2411,Z3645,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2484 u108 108),Z3774⟩,⟨(R u65 Z437 65),(R Z1870 u108 108),Z2765,Z4140⟩,⟨(R u76 Z816 76),Z2050,(R u121 Z2935 121),(R u76 Z816 76)⟩,⟨Z1182,Z2333,Z3321,Z1182⟩⟩,⟨⟨(R u1 Z92 1),Z1751,(R (R Z2563 u58 58) u178 178),Z3907⟩,⟨Z492,(R u37 Z1913 37),Z2798,Z492⟩,⟨(R u84 Z972 84),(R u121 Z2096 121),(R u57 Z3106 57),(R u84 Z972 84)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),Z2359,Z3441,(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z1782,(R (R Z2618 u59 59) u179 179),(R (R Z3970 u15 15) u79 79)⟩,⟨(R (R u76 Z613 76) u108 108),(R u37 Z1969 37),Z2839,(R (R u76 Z613 76) u108 108)⟩,⟨(R u21 Z1078 21),(R Z2166 u108 108),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1078 21)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z2382,Z3519,(R u32 (R u26 Z1501 26) 32)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1815 u97 97),Z2659,Z4114⟩,⟨Z698,Z2019,Z2888,Z698⟩,⟨(R u21 Z1133 21),(R Z2221 u108 108),Z3239,(R u21 Z1133 21)⟩,⟨(R (R Z1549 u90 90) u96 96),Z2420,Z3663,(R (R Z1549 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1712,Z2488,Z3820⟩,⟨(R u65 Z447 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2770,Z4147⟩,⟨Z883,Z2056,(R u121 Z2940 121),Z883⟩,⟨(R Z1205 u20 20),Z2341,Z3326,(R Z1205 u20 20)⟩⟩,⟨⟨(R u65 Z116 65),Z1755,Z2588,Z3916⟩,⟨Z503,(R u101 Z1933 101),Z2806,Z503⟩,⟨(R u92 (R u84 Z1029 84) 92),(R u121 Z2109 121),(R u57 Z3118 57),(R u92 (R u84 Z1029 84) 92)⟩,⟨(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z2366,Z3469,(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z180,(R Z1791 u33 33),Z2642,(R (R Z3974 u15 15) u79 79)⟩,⟨Z651,(R u101 Z1985 101),Z2849,Z651⟩,⟨(R u21 Z1083 21),Z2170,Z3206,(R u21 Z1083 21)⟩,⟨(R u32 (R u26 Z1511 26) 32),Z2388,Z3547,(R u32 (R u26 Z1511 26) 32)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1821,Z2676,Z4122⟩,⟨Z719,Z2028,Z2909,Z719⟩,⟨(R u21 Z1143 21),(R u37 Z2284 37),Z3261,(R u21 Z1143 21)⟩,⟨(R u32 Z1557 32),(R Z2434 u79 79),Z3670,(R u32 Z1557 32)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1726,Z2541,Z3854⟩,⟨(R u26 Z465 26),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2790,Z4163⟩,⟨(R (R Z906 u17 17) u20 20),Z2061,(R u121 Z2945 121),(R (R Z906 u17 17) u20 20)⟩,⟨(R u84 Z1221 84),Z2345,Z3352,(R u84 Z1221 84)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1760 u97 97),Z2593,Z3951⟩,⟨(R (R Z534 u12 12) u15 15),(R u101 Z1938 101),Z2814,(R (R Z534 u12 12) u15 15)⟩,⟨(R u21 Z1050 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3137 121),(R u21 Z1050 21)⟩,⟨(R (R Z1470 u25 25) u157 157),Z2370,Z3491,(R (R Z1470 u25 25) u157 157)⟩⟩,⟨⟨(R u76 Z185 76),Z1799,Z2646,Z4103⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1996 101),(R Z2856 u117 117),(R (R Z670 u69 69) u79 79)⟩,⟨(R u85 Z1106 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3210,(R u85 Z1106 85)⟩,⟨(R u32 Z1516 32),(R Z2404 u15 15),Z3639,(R u32 Z1516 32)⟩⟩,⟨⟨Z402,(R (R Z1843 u44 44) u164 164),(R u84 Z2683 84),Z4126⟩,⟨Z723,Z2034,(R u57 Z2924 57),Z723⟩,⟨(R u85 Z1157 85),(R u101 Z2304 101),Z3293,(R u85 Z1157 85)⟩,⟨(R u27 Z1566 27),Z2444,Z3746,(R u27 Z1566 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u32 Z1609 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3757⟩,⟨(R u1 Z421 1),(R Z1866 u108 108),(R Z2694 u124 124),Z4134⟩,⟨(R u32 Z797 32),Z2047,(R u121 Z2932 121),(R u32 Z797 32)⟩,⟨(R u85 Z1169 85),Z2329,Z3317,(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1737 u33 33),Z2557,Z3896⟩,⟨(R Z481 u12 12),(R u37 Z1910 37),Z2795,(R Z481 u12 12)⟩,⟨(R u27 Z956 27),(R u57 Z2076 57),(R u121 Z3037 121),(R u27 Z956 27)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58) u154 154),Z2354,Z3424,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z141,Z1771,Z2613,Z3959⟩,⟨(R u92 (R u76 Z597 76) 92),(R u37 Z1959 37),(R Z2832 u53 53),(R u92 (R u76 Z597 76) 92)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2161,Z3158,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u85 Z1490 85),Z2375,Z3505,(R u85 Z1490 85)⟩⟩,⟨⟨Z284,Z1811,(R u60 Z2652 60),Z4110⟩,⟨Z684,Z2011,(R (R Z2881 u64 64) u184 184),Z684⟩,⟨Z1129,(R Z2218 u108 108),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1129⟩,⟨Z1546,Z2413,Z3649,Z1546⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2485,Z3810⟩,⟨(R u65 Z440 65),(R u37 Z1873 37),Z2766,Z4141⟩,⟨Z818,Z2051,(R u121 Z2936 121),Z818⟩,⟨(R u32 Z1191 32),Z2335,Z3322,(R u32 Z1191 32)⟩⟩,⟨⟨(R u1 Z102 1),Z1752,(R (R Z2565 u58 58) u178 178),Z3908⟩,⟨(R u76 Z496 76),(R u37 Z1914 37),(R Z2802 u117 117),(R u76 Z496 76)⟩,⟨(R (R Z988 u81 81) u91 91),(R u121 Z2100 121),(R u57 Z3111 57),(R (R Z988 u81 81) u91 91)⟩,⟨(R u27 Z1358 27),Z2361,Z3443,(R u27 Z1358 27)⟩⟩,⟨⟨(R u76 Z176 76),Z1785,(R (R Z2619 u59 59) u179 179),(R (R Z3971 u15 15) u79 79)⟩,⟨(R (R Z639 u5 5) u15 15),(R u37 Z1970 37),Z2840,(R (R Z639 u5 5) u15 15)⟩,⟨(R u21 Z1080 21),(R Z2167 u108 108),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1080 21)⟩,⟨(R u32 Z1504 32),Z2383,Z3521,(R u32 Z1504 32)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1817 u97 97),(R u60 Z2661 60),Z4115⟩,⟨Z700,Z2022,Z2889,Z700⟩,⟨(R u21 Z1140 21),Z2222,Z3258,(R u21 Z1140 21)⟩,⟨(R (R Z1552 u90 90) u96 96),Z2425,Z3665,(R (R Z1552 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1723,(R u57 Z2490 57),Z3821⟩,⟨(R u65 Z449 65),(R u101 Z1889 101),(R Z2776 u53 53),Z4150⟩,⟨(R u26 Z900 26),Z2057,(R u121 Z2942 121),(R u26 Z900 26)⟩,⟨(R u84 Z1214 84),Z2342,Z3327,(R u84 Z1214 84)⟩⟩,⟨⟨(R u65 Z118 65),Z1756,Z2589,(R (R Z3940 u15 15) u79 79)⟩,⟨Z512,(R u101 Z1934 101),Z2811,Z512⟩,⟨(R u92 (R u84 Z1033 84) 92),Z2117,(R u57 Z3124 57),(R u92 (R u84 Z1033 84) 92)⟩,⟨(R u21 Z1456 21),Z2367,Z3470,(R u21 Z1456 21)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z1796,Z2643,(R (R Z3977 u15 15) u79 79)⟩,⟨Z654,(R u101 Z1986 101),Z2850,Z654⟩,⟨(R u21 Z1085 21),Z2183,Z3207,(R u21 Z1085 21)⟩,⟨(R u32 (R u26 Z1512 26) 32),Z2390,Z3613,(R u32 (R u26 Z1512 26) 32)⟩⟩,⟨⟨(R Z376 u136 136),Z1824,(R u84 Z2677 84),Z4123⟩,⟨Z720,Z2029,Z2910,Z720⟩,⟨(R u21 Z1144 21),(R u37 Z2290 37),Z3262,(R u21 Z1144 21)⟩,⟨(R u32 (R u27 Z1558 27) 32),Z2435,Z3696,(R u32 (R u27 Z1558 27) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1727,Z2547,Z3866⟩,⟨(R u26 Z469 26),Z1905,Z2791,Z4164⟩,⟨(R u84 Z922 84),Z2064,(R u121 Z2977 121),(R u84 Z922 84)⟩,⟨(R u84 Z1227 84),Z2346,Z3357,(R u84 Z1227 84)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1761 u97 97),Z2594,Z3952⟩,⟨(R u76 Z542 76),(R u101 Z1939 101),Z2815,(R u76 Z542 76)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3138 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u85 Z1475 85),Z2371,Z3495,(R u85 Z1475 85)⟩⟩,⟨⟨(R u84 Z186 84),Z1800,Z2647,Z4104⟩,⟨Z671,(R u101 Z1997 101),Z2859,Z671⟩,⟨(R u85 Z1107 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3211,(R u85 Z1107 85)⟩,⟨(R u26 Z1517 26),(R Z2406 u15 15),Z3641,(R u26 Z1517 26)⟩⟩,⟨⟨Z404,(R (R Z1844 u44 44) u164 164),Z2685,Z4129⟩,⟨Z777,Z2042,(R u57 Z2926 57),Z777⟩,⟨(R u85 Z1158 85),(R u101 Z2310 101),Z3298,(R u85 Z1158 85)⟩,⟨(R u27 Z1571 27),Z2450,Z3747,(R u27 Z1571 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 Z1614 32),(R Z2482 u108 108),Z3769⟩,⟨(R (R Z429 u25 25) u137 137),(R Z1868 u108 108),Z2753,Z4137⟩,⟨(R (R Z799 u12 12) u15 15),Z2048,(R u121 Z2933 121),(R (R Z799 u12 12) u15 15)⟩,⟨(R u85 Z1170 85),Z2330,Z3318,(R u85 Z1170 85)⟩⟩,⟨⟨Z87,Z1749,Z2560,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u76 Z486 76),(R u37 Z1911 37),Z2796,(R u76 Z486 76)⟩,⟨(R (R Z959 u17 17) u20 20),(R u57 Z2080 57),(R u121 Z3039 121),(R (R Z959 u17 17) u20 20)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58) u154 154),Z2356,Z3427,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z1773,(R (R Z2615 u59 59) u179 179),Z3960⟩,⟨(R u92 (R u76 Z599 76) 92),(R u37 Z1960 37),Z2837,(R u92 (R u76 Z599 76) 92)⟩,⟨Z1076,(R Z2164 u108 108),Z3166,Z1076⟩,⟨Z1496,Z2379,Z3506,Z1496⟩⟩,⟨⟨Z288,(R Z1813 u97 97),(R u60 Z2655 60),Z4112⟩,⟨Z687,Z2016,(R (R Z2884 u64 64) u184 184),Z687⟩,⟨(R u21 Z1130 21),(R Z2219 u108 108),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1130 21)⟩,⟨(R (R Z1547 u90 90) u96 96),Z2414,Z3651,(R (R Z1547 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2486 u108 108),Z3816⟩,⟨(R u65 Z443 65),(R u37 Z1875 37),Z2767,Z4144⟩,⟨(R u76 Z821 76),Z2053,(R u121 Z2937 121),(R u76 Z821 76)⟩,⟨(R u32 Z1197 32),Z2339,Z3323,(R u32 Z1197 32)⟩⟩,⟨⟨(R u1 Z103 1),Z1753,(R (R Z2566 u58 58) u178 178),Z3910⟩,⟨(R u76 Z498 76),(R Z1931 u166 166),(R Z2803 u117 117),(R u76 Z498 76)⟩,⟨(R u84 Z1016 84),(R u121 Z2102 121),(R u57 Z3112 57),(R u84 Z1016 84)⟩,⟨(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),Z2362,Z3447,(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u76 Z178 76),(R Z1787 u33 33),Z2626,(R (R Z3972 u15 15) u79 79)⟩,⟨(R (R Z640 u5 5) u15 15),(R u37 Z1971 37),Z2841,(R (R Z640 u5 5) u15 15)⟩,⟨(R u21 Z1081 21),Z2168,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1081 21)⟩,⟨(R u26 Z1506 26),Z2385,Z3524,(R u26 Z1506 26)⟩⟩,⟨⟨Z332,Z1818,(R u60 Z2664 60),Z4117⟩,⟨Z709,Z2023,Z2906,Z709⟩,⟨(R u21 Z1141 21),(R u37 Z2278 37),Z3259,(R u21 Z1141 21)⟩,⟨Z1553,(R Z2430 u79 79),Z3666,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1724,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3823⟩,⟨Z455,(R u101 Z1891 101),(R Z2777 u53 53),Z4152⟩,⟨(R u26 Z901 26),Z2058,(R u121 Z2943 121),(R u26 Z901 26)⟩,⟨(R u84 Z1215 84),Z2343,Z3328,(R u84 Z1215 84)⟩⟩,⟨⟨(R u65 Z125 65),Z1757,Z2590,Z3949⟩,⟨(R u27 Z528 27),(R u101 Z1936 101),Z2812,(R u27 Z528 27)⟩,⟨(R u84 Z1038 84),Z2124,(R Z3129 u53 53),(R u84 Z1038 84)⟩,⟨(R u21 Z1461 21),Z2368,Z3471,(R u21 Z1461 21)⟩⟩,⟨⟨(R u76 Z182 76),Z1797,Z2644,(R (R Z3979 u15 15) u79 79)⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 Z1987 101),Z2852,(R (R Z665 u69 69) u79 79)⟩,⟨(R Z1102 u150 150),Z2188,Z3208,(R Z1102 u150 150)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z2394,Z3632,(R u32 (R u26 Z1513 26) 32)⟩⟩,⟨⟨Z400,(R (R Z1839 u44 44) u164 164),Z2679,Z4124⟩,⟨Z721,Z2030,Z2911,Z721⟩,⟨(R Z1154 u151 151),(R u37 Z2291 37),Z3263,(R Z1154 u151 151)⟩,⟨(R u32 (R u27 Z1560 27) 32),Z2437,Z3742,(R u32 (R u27 Z1560 27) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1729,Z2548,Z3868⟩,⟨(R u26 Z476 26),(R u37 Z1906 37),Z2792,Z4167⟩,⟨(R u84 Z925 84),(R u57 Z2067 57),(R u121 Z2978 121),(R u84 Z925 84)⟩,⟨(R u121 Z1280 121),Z2348,Z3375,(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1763 u97 97),Z2604,Z3953⟩,⟨(R u76 Z547 76),(R u101 Z1940 101),Z2823,(R u76 Z547 76)⟩,⟨(R u85 Z1060 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3143 121),(R u85 Z1060 85)⟩,⟨(R u85 Z1481 85),Z2372,Z3496,(R u85 Z1481 85)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z1801,Z2648,Z4105⟩,⟨Z672,(R u101 Z1998 101),Z2863,Z672⟩,⟨(R u85 Z1109 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3225,(R u85 Z1109 85)⟩,⟨(R u26 Z1518 26),(R Z2408 u15 15),Z3642,(R u26 Z1518 26)⟩⟩,⟨⟨Z405,Z1845,(R u84 Z2686 84),Z4131⟩,⟨(R u32 Z791 32),Z2043,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),(R u32 Z791 32)⟩,⟨(R u85 Z1166 85),(R u101 Z2311 101),Z3304,(R u85 Z1166 85)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3749,(R (R (R Z1600 u79 79) u91 91) u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
