import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2722615 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 4228243495) (lf 9003002018649834291348) (lf 1157563659344150720)) (node (lf 1187857) (lf 35738221977645) (lf 139103322218709) (lf 3293521)) (node (lf 1261025489527668744) (lf 1613893) (lf 13134568226422340206660) (lf 3408255)) (node (lf 106113677910169) (lf 15906513101) (lf 16980549861) (lf 125357211287616))) (node (node (lf 11074183301) (lf 12953460911) (lf 136903762043081) (lf 3522841)) (node (lf 1728659) (lf 106115557138589) (lf 69825498701911) (lf 3277149)) (node (lf 981871590655615122) (lf 125908377247941) (lf 7449894983) (lf 98966247473176)) (node (lf 8264866511433774596240) (lf 14027448519) (lf 8389615707) (lf 136353669906516))) (node (node (lf 40133852274697) (lf 29140480991253) (lf 6376104027) (lf 3326257)) (node (lf 117108525670547) (lf 69823216705567) (lf 140202833862863) (lf 3408231)) (node (lf 10551960982613844549658) (lf 1646665) (lf 68726792429613) (lf 117658213859356)) (node (lf 1368199) (lf 123709085573265) (lf 141304224768189) (lf 139653278580836))) (node (node (lf 86321394720901) (lf 8120705077) (lf 53332555767885) (lf 3227973)) (node (lf 14429659283) (lf 17114325151) (lf 123710025179297) (lf 3408249)) (node (lf 53328528793617) (lf 1695949) (lf 811091) (lf 138549069316126)) (node (lf 7315267629) (lf 14698586323) (lf 1153061709118554334) (lf 7315267629)))) (node (node (node (lf 1089541) (lf 11879702695) (lf 188022327492678) (lf 3326211)) (node (lf 114910844690577) (lf 68723839311901) (lf 139103322218653) (lf 3473749)) (node (lf 972865490711117960) (lf 46734143692805) (lf 130307497681061) (lf 83572547584016)) (node (lf 123708011454623) (lf 15906611405) (lf 16443547829) (lf 139650862661696))) (node (node (lf 1105927) (lf 11879686289) (lf 136904298930389) (lf 3359007)) (node (lf 46732801122323) (lf 139101174472861) (lf 69825498701855) (lf 3408225)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 1908841) (lf 117657945423896)) (node (lf 1315079681447600132) (lf 16040714439) (lf 17114833147) (lf 1753174))) (node (node (lf 84122371432581) (lf 33538661720085) (lf 104576584825608357357961242) (lf 3391797)) (node (lf 117108525703317) (lf 140200686117051) (lf 122609976598687) (lf 3178861)) (node (lf 10805829775) (lf 12101532526851584983048) (lf 139104127590573) (lf 136349911810076)) (node (lf 96768164659336) (lf 123709085524113) (lf 139104127525053) (lf 138555109113976))) (node (node (lf 918828892453732493) (lf 4228358203) (lf 53332555702301) (lf 3457353)) (node (lf 1253511) (lf 106115691421873) (lf 9445746397716005191840) (lf 3506553)) (node (lf 35736342732817) (lf 1679437) (lf 2007251) (lf 116560312827956)) (node (lf 7315234829) (lf 1744981) (lf 1148555359906676926) (lf 7315234829)))) (node (node (node (lf 4630683653) (lf 11745419407) (lf 999917878962176198) (lf 3514795)) (node (lf 7674638256168252850316) (lf 95507501207548606221221916) (lf 9298167940976811344076) (lf 3408215)) (node (lf 50029859676187) (lf 11953940561512800755716) (lf 130307497435301) (lf 109960827043856)) (node (lf 106113677893777) (lf 6376005711) (lf 141303956185305) (lf 1638472))) (node (node (lf 13355835527) (lf 3959840787) (lf 136903762026649) (lf 3309861)) (node (lf 46732801155093) (lf 139100905906333) (lf 69825364418639) (lf 3539297)) (node (lf 103914654638229) (lf 47833655336967) (lf 66527500738633) (lf 136349643374616)) (node (lf 15369412773) (lf 8781650092566125265038) (lf 17114816699) (lf 125359358771296))) (node (node (lf 13490004101) (lf 1098981675319574692) (lf 14698569883) (lf 3309881)) (node (lf 99516339626117) (lf 106115691307167) (lf 1843297) (lf 3285391)) (node (lf 1318945) (lf 114912455614601) (lf 8523735119) (lf 105563719991326)) (node (lf 127555161325704) (lf 1008921229187940496) (lf 9445872513899808129212) (lf 127555161325704))) (node (node (lf 43432789811215) (lf 16845873339) (lf 68725718556701) (lf 3244363)) (node (lf 14429708435) (lf 141300197728433) (lf 1859683) (lf 3375485)) (node (lf 53328528744465) (lf 5436448781) (lf 1859795) (lf 1474612)) (node (lf 12684992677) (lf 1531270608053633044) (lf 141304358969569) (lf 12684992677)))) (node (node (node (lf 11074084997) (lf 8781505959783715618958) (lf 119311441764505) (lf 3326223)) (node (lf 3422724115) (lf 103916399665309) (lf 53332690034775) (lf 3539287)) (node (lf 120407194837147) (lf 112713432342661) (lf 9003056068993060733092) (lf 1179664)) (node (lf 123705863905425) (lf 5302181903) (lf 136905574121688) (lf 117661971955796))) (node (node (lf 13745036271623) (lf 12148170899) (lf 136903761928345) (lf 3162411)) (node (lf 83417800140907063963435012) (lf 1564735) (lf 123710025195735) (lf 3457381)) (node (lf 8117414157133615939724) (lf 118211393167559) (lf 16712016073) (lf 98966515908636)) (node (lf 1026919682631049348) (lf 53331750363153) (lf 1711436586065690684) (lf 139653010145376))) (node (node (lf 13490135177) (lf 1564851) (lf 68725987057755) (lf 3408193)) (node (lf 6641530511650192507012) (lf 17114325179) (lf 12986944728738600452128) (lf 3391859)) (node (lf 53328528793629) (lf 8560262138234951729288) (lf 16040706222) (lf 123155906297886)) (node (lf 1532077) (lf 5704933395) (lf 1720444884832075870) (lf 1532077))) (node (node (lf 96217938927759) (lf 35738222026805) (lf 139103322218715) (lf 3490125)) (node (lf 1761415) (lf 1153027620231151792) (lf 59930162520133) (lf 3506557)) (node (lf 88521357631633) (lf 7315496973) (lf 16980582645) (lf 109964048269376)) (node (lf 15906218125) (lf 8117540287063797563540) (lf 141304224751809) (lf 15906218125))))) (node (node (node (node (lf 1106053) (lf 7449468967) (lf 1761367) (lf 3227907)) (node (lf 44531361898505) (lf 35738221977629) (lf 123709890928797) (lf 3375445)) (node (lf 10805780629) (lf 46734412161093) (lf 13134568226422340206628) (lf 3441023)) (node (lf 123705863954585) (lf 14832738501) (lf 16980549845) (lf 1572928))) (node (node (lf 13221666949) (lf 11879702673) (lf 119311441666201) (lf 3162395)) (node (lf 1220629) (lf 139101174472885) (lf 53332690001951) (lf 3211615)) (node (lf 981886983952621714) (lf 117111747289221) (lf 1612349146718289990) (lf 105563317338136)) (node (lf 8265006124671490523280) (lf 14966989007) (lf 8389615675) (lf 138552693194836))) (node (node (lf 9731907719) (lf 4094074917) (lf 6241869851) (lf 3227955)) (node (lf 117110136283283) (lf 69823216607263) (lf 140202699612375) (lf 3424615)) (node (lf 86441664369572614550798350) (lf 44535120453701) (lf 1639370194458083372) (lf 123155772080156)) (node (lf 11745419399) (lf 123709085556937) (lf 139105067180253) (lf 2031736))) (node (node (lf 95118293082253) (lf 8120606745) (lf 68725987057749) (lf 3293509)) (node (lf 10671562887) (lf 1581121) (lf 141302345490593) (lf 3424633)) (node (lf 53330676293663) (lf 1794253) (lf 1666398938913718322) (lf 139648580960286)) (node (lf 4094009381) (lf 14295916691) (lf 1153061709118554302) (lf 4094009381)))) (node (node (node (lf 4630585349) (lf 12819243183) (lf 188022797295686) (lf 3350935)) (node (lf 6493974569610265067656) (lf 68723570810925) (lf 139103053717709) (lf 3490133)) (node (lf 1269787) (lf 55530236715013) (lf 130307766132933) (lf 85771570872336)) (node (lf 88521223381137) (lf 15906480269) (lf 16443416757) (lf 116561655005256))) (node (node (lf 2617368583) (lf 106114751766673) (lf 123709622493337) (lf 3440927)) (node (lf 29139004497941) (lf 103915996946589) (lf 69825364451415) (lf 3440993)) (node (lf 85837127663781805736230924) (lf 47834058006599) (lf 8121032805) (lf 123155503644696)) (node (lf 12148121765) (lf 13893165199) (lf 16980599003) (lf 136353804124246))) (node (node (lf 9731907717) (lf 11363464594523139899412) (lf 14967087323) (lf 3473717)) (node (lf 99516071190661) (lf 12953575599) (lf 140202699579551) (lf 3309933)) (node (lf 14966595743) (lf 12101532530700077023240) (lf 130307430383788) (lf 138548935098396)) (node (lf 127555161342116) (lf 1008921229322191048) (lf 9445872513900345131228) (lf 139654620758136))) (node (node (lf 918828892453707908) (lf 4228341811) (lf 68725987057693) (lf 3490121)) (node (lf 14429659271) (lf 106115691421857) (lf 9445746397716005126304) (lf 3539321)) (node (lf 53328528777233) (lf 5436448837) (lf 2007219) (lf 117659824472116)) (node (lf 11879686309) (lf 51132995510293) (lf 141304359002361) (lf 11879686309)))) (node (node (node (lf 4630814725) (lf 16040452263) (lf 123709622509781) (lf 3547567)) (node (lf 7674638256168252850312) (lf 106115557187765) (lf 8265136760400524181660) (lf 3424599)) (node (lf 10404369013426366930962) (lf 11953940565911115702276) (lf 9003074085041039229124) (lf 116557896908816)) (node (lf 123705863938193) (lf 7449747535) (lf 1153058410180968664) (lf 136352864600136))) (node (node (lf 1368199) (lf 1378133375302656018) (lf 136904298930377) (lf 3227943)) (node (lf 46731190509573) (lf 7084401006900703232156) (lf 52232641437727) (lf 3375461)) (node (lf 6936696433977169445004) (lf 4899528711) (lf 136904835899593) (lf 138548666662936)) (node (lf 15369281669) (lf 1712209) (lf 2072701) (lf 1835104))) (node (node (lf 10268844169) (lf 1098981675319574676) (lf 9224371956933029675162) (lf 3178813)) (node (lf 117108525670533) (lf 140200686117039) (lf 1585320401457348688) (lf 3342703)) (node (lf 18144022470681) (lf 119310502109321) (lf 8523735087) (lf 109961766567966)) (node (lf 483375) (lf 1728595) (lf 9335178535360133824700) (lf 483375))) (node (node (lf 9961593105863934074886) (lf 12819325083) (lf 68725718491165) (lf 3260747)) (node (lf 1761427) (lf 141300197728417) (lf 827491) (lf 3391869)) (node (lf 53330676293657) (lf 6241755205) (lf 1859763) (lf 136351522422836)) (node (lf 15906218149) (lf 12544200348022960848916) (lf 141304358969537) (lf 15906218149)))) (node (node (node (lf 13221568645) (lf 1450033) (lf 123709622509769) (lf 3326229)) (node (lf 1220755) (lf 139100906021045) (lf 69825498701915) (lf 3391835)) (node (lf 102814874558611) (lf 125908377215173) (lf 9003074083391570215076) (lf 136349106503696)) (node (lf 123708011454617) (lf 7449862223) (lf 140754200363224) (lf 123159530176596))) (node (node (lf 40133315338247) (lf 1532083) (lf 8265118743802991411352) (lf 3244331)) (node (lf 99516071190675) (lf 69823350956091) (lf 140202833862875) (lf 3506533)) (node (lf 8117414157133615890572) (lf 113263121064070) (lf 136355080077512) (lf 105563585773596)) (node (lf 1368103) (lf 12396576851988690042896) (lf 1711436586065559612) (lf 1867876))) (node (node (lf 7379382255801213173892) (lf 1564839) (lf 53332555816989) (lf 3506497)) (node (lf 7822122132367603810436) (lf 140200551866527) (lf 1585320401457250336) (lf 3506547)) (node (lf 35736342749209) (lf 8560262142083443753096) (lf 1007715) (lf 125354929586206)) (node (lf 1532079) (lf 6107619411) (lf 1720444884832075838) (lf 1532079))) (node (node (lf 927828394321764486) (lf 68723839311931) (lf 123709890977949) (lf 3359055)) (node (lf 963857191877623942) (lf 1153027620231151776) (lf 59930162520101) (lf 3539325)) (node (lf 106113677910173) (lf 100344827939109294114897932) (lf 16712114405) (lf 116561118134336)) (node (lf 8707709976289488437388) (lf 9003002018649834406036) (lf 141304224555201) (lf 8707709976289488437388))))) (node (node (node (node (lf 1204357) (lf 7449600047) (lf 1540282755446358086) (lf 3252619)) (node (lf 44531361882121) (lf 68723839311925) (lf 139103322218701) (lf 3391829)) (node (lf 10805780617) (lf 55530505183301) (lf 13134550210374361710628) (lf 3506559)) (node (lf 106113677910161) (lf 15906480325) (lf 16980549813) (lf 136352327729216))) (node (node (lf 13221798021) (lf 106114751783057) (lf 136903762043033) (lf 3326235)) (node (lf 46730922074131) (lf 106115557073053) (lf 69825498701903) (lf 3318163)) (node (lf 1286173) (lf 125908377182341) (lf 1612349146718289958) (lf 109961363914776)) (node (lf 1351717) (lf 16040730831) (lf 8523833435) (lf 139652204838996))) (node (node (lf 10268778631) (lf 4094074901) (lf 8255168603) (lf 3309875)) (node (lf 86321931657349) (lf 12953575611) (lf 122610245099679) (lf 3457383)) (node (lf 10551960982613844549646) (lf 57729796874309) (lf 1639378441399271468) (lf 125354795368476)) (node (lf 15637733541) (lf 114912724066449) (lf 141304224653533) (lf 2064508))) (node (node (lf 112710479126669) (lf 8120705049) (lf 53332555767837) (lf 3408201)) (node (lf 1302681) (lf 35738356260897) (lf 123709890961569) (lf 3449251)) (node (lf 35736342732825) (lf 1794255) (lf 2056437) (lf 105565196386356)) (node (lf 7315234853) (lf 14698602707) (lf 1153061709118423230) (lf 7315234853)))) (node (node (node (lf 2483134469) (lf 11879702671) (lf 14967054551) (lf 3416479)) (node (lf 7674566190327676371080) (lf 68723570810909) (lf 121510330736797) (lf 3539285)) (node (lf 17044376608787) (lf 55531042086981) (lf 130307766132901) (lf 86871082516496)) (node (lf 106113677893785) (lf 1695823) (lf 2039929) (lf 123158724870216))) (node (node (lf 1122439) (lf 12953460881) (lf 136903762026697) (lf 3522847)) (node (lf 46731190542357) (lf 139100905971885) (lf 52232909938719) (lf 3490145)) (node (lf 88521223397525) (lf 5302198343) (lf 7047258185) (lf 125354526933016)) (node (lf 11611185285) (lf 16040845519) (lf 16980598971) (lf 138552827412566))) (node (node (lf 10268778629) (lf 103915996881045) (lf 14832853147) (lf 3506485)) (node (lf 117108257235077) (lf 12953575583) (lf 9371954918371161129118) (lf 3342701)) (node (lf 10671579279) (lf 12101532530700077006856) (lf 138554371571884) (lf 139648446742556)) (node (lf 127554490237064) (lf 941365585509941392) (lf 9445872513900345131196) (lf 139654889193596))) (node (node (lf 17043571204103) (lf 12819341499) (lf 68725718556749) (lf 3162443)) (node (lf 1761433) (lf 106115691323553) (lf 9445746397715736690848) (lf 3187075)) (node (lf 53330676293661) (lf 6241787981) (lf 2056403) (lf 123157382692916)) (node (lf 12685025453) (lf 1531274456545771588) (lf 141304359002337) (lf 12685025453)))) (node (node (node (lf 9463472261) (lf 16040583343) (lf 119311441764553) (lf 3383707)) (node (lf 7674638256168252833928) (lf 106115557187741) (lf 9298167940976811278492) (lf 3473751)) (node (lf 87421711769747) (lf 117111747322053) (lf 9003074085041039229092) (lf 117657408552976)) (node (lf 123708011454621) (lf 5436465167) (lf 140754200461544) (lf 138551887888456))) (node (node (lf 1630343) (lf 1482931) (lf 123709622395033) (lf 3309863)) (node (lf 46732801187861) (lf 9298023808194401632412) (lf 69825364418591) (lf 3391845)) (node (lf 8117288054694580748428) (lf 5839118407) (lf 16712016101) (lf 139648178307096)) (node (lf 99517413499013) (lf 53331750412361) (lf 68727732019293) (lf 136354475212896))) (node (node (lf 110511187435657) (lf 1098977826827436180) (lf 1810525) (lf 3350935)) (node (lf 117110136348821) (lf 140200686117023) (lf 12986944728738600452128) (lf 3482023)) (node (lf 18144022470673) (lf 7969930299079227113608) (lf 1648386740299874350) (lf 116558836432926)) (node (lf 163831125229612) (lf 5839167571) (lf 9445872510601273245884) (lf 163831125229612))) (node (node (lf 87420906365063) (lf 9224227824150620029082) (lf 105181121531399715726917660) (lf 3293515)) (node (lf 1302663) (lf 141300197630113) (lf 1868003) (lf 3416479)) (node (lf 53330676293649) (lf 7315497029) (lf 1728691) (lf 138550545711156)) (node (lf 12684992653) (lf 1531274456545656852) (lf 141304358772929) (lf 12684992653)))) (node (node (node (lf 11074117765) (lf 35737416605713) (lf 136904298930391) (lf 3408153)) (node (lf 10403094675) (lf 139100906021021) (lf 53332690034719) (lf 3440987)) (node (lf 120409073885339) (lf 117111478853765) (lf 9003074085041038983332) (lf 85772107743256)) (node (lf 123708011454609) (lf 7449731087) (lf 2056315) (lf 125358553464916))) (node (node (lf 40133852209159) (lf 1466515) (lf 9150562459341049888920) (lf 3309867)) (node (lf 117108257235091) (lf 69823350956079) (lf 123710025162959) (lf 3539301)) (node (lf 1302559) (lf 117661167575174) (lf 1941613) (lf 109961632350236)) (node (lf 161631296610310) (lf 123709085573321) (lf 14020088513050138345532) (lf 136354743648356))) (node (node (lf 42333143932933) (lf 12752142502) (lf 68725718605909) (lf 3522881)) (node (lf 10671562899) (lf 12819226783) (lf 1585320401323032608) (lf 3252619)) (node (lf 53328528793625) (lf 745551) (lf 1007699) (lf 1294366)) (node (lf 12483674284) (lf 5839151123) (lf 1720444884831944766) (lf 12483674284))) (node (node (lf 927837190414786694) (lf 68723570860085) (lf 139103053766869) (lf 3178833)) (node (lf 1253401) (lf 1153027620231053472) (lf 59930430971973) (lf 3359103)) (node (lf 123705863954589) (lf 14027432133) (lf 16712114389) (lf 117660629778496)) (node (lf 1433647) (lf 9002984002601856041108) (lf 141303956119745) (lf 1433647))))) (node (node (node (node (lf 9798992004) (lf 7449468943) (lf 188022797295698) (lf 3293443)) (node (lf 114910844559501) (lf 68723839311917) (lf 123709890863261) (lf 3424597)) (node (lf 14563877001) (lf 55531042054213) (lf 13134568224772871192612) (lf 3539327)) (node (lf 123705863954577) (lf 13758931085) (lf 16443547861) (lf 138551351017536))) (node (node (lf 7231862348606289805445) (lf 12953460909) (lf 123709622493385) (lf 3522845)) (node (lf 46731190509587) (lf 139101174472877) (lf 53332689936415) (lf 3375457)) (node (lf 51129237069845) (lf 1026932878649892996) (lf 1612345847780524070) (lf 116558433779736)) (node (lf 55528894341157) (lf 14027448463) (lf 8523833403) (lf 123159664394326))) (node (node (lf 13490004103) (lf 3557072917) (lf 6376087579) (lf 3375413)) (node (lf 99516339658901) (lf 106115691405471) (lf 140202699579599) (lf 3506535)) (node (lf 10805829787) (lf 12101532530700077023300) (lf 139104127590605) (lf 1277980)) (node (lf 15637717129) (lf 123709085556881) (lf 141304224653501) (lf 2080894))) (node (node (lf 95118293049477) (lf 171531867422744) (lf 68725987057741) (lf 3424585)) (node (lf 14429708441) (lf 11806208975238779502624) (lf 9445746397716005191888) (lf 3473785)) (node (lf 53328528777241) (lf 14631420108) (lf 2007267) (lf 109963242962996)) (node (lf 7315365933) (lf 981902380739747986) (lf 1153061708313116862) (lf 7315365933)))) (node (node (node (lf 2483200005) (lf 16040468655) (lf 14564384967) (lf 3449251)) (node (lf 7674638247921714299016) (lf 68723570745373) (lf 139103053717661) (lf 3359063)) (node (lf 32437673631771) (lf 55531042021381) (lf 128108474179749) (lf 98965710602256)) (node (lf 123705863938201) (lf 5436465223) (lf 25233924200) (lf 125357748158536))) (node (node (lf 11208351879) (lf 864788446912544912) (lf 119311307448473) (lf 3227941)) (node (lf 46730922074117) (lf 139100905971869) (lf 69825364451359) (lf 3514795)) (node (lf 103914654638235) (lf 5839069255) (lf 8121032777) (lf 1245208)) (node (lf 12148056197) (lf 16040714383) (lf 17114816731) (lf 139652339056726))) (node (node (lf 110511187370117) (lf 846776247694688404) (lf 14967070875) (lf 3227961)) (node (lf 117110136316053) (lf 17114341567) (lf 9371950412022486253726) (lf 3211631)) (node (lf 8191210140627843104910) (lf 114912455614661) (lf 1957999) (lf 98966650126366)) (node (lf 127555161342088) (lf 1008921229322158224) (lf 9445872513900345000124) (lf 127555161342088))) (node (node (lf 25840603766799) (lf 12685107355) (lf 51132995575837) (lf 3195211)) (node (lf 1302675) (lf 106115557105825) (lf 9445746396616225063072) (lf 3219847)) (node (lf 35736342700049) (lf 7315529805) (lf 2056371) (lf 125356405981236)) (node (lf 15906250925) (lf 1531274456545771540) (lf 141304359002305) (lf 15906250925)))) (node (node (node (lf 10000343173) (lf 16040452239) (lf 136903762043093) (lf 3178765)) (node (lf 1812111379) (lf 139101174472891) (lf 1826911) (lf 3490135)) (node (lf 102815008792731) (lf 125907840344261) (lf 8707908163813707907236) (lf 123154966773776)) (node (lf 106113677861009) (lf 6375989319) (lf 140754200461528) (lf 139651399532616))) (node (node (lf 1122313) (lf 12550840499) (lf 136904298930329) (lf 3326247)) (node (lf 46732801122309) (lf 9298010295745849426076) (lf 105785658228184424664121374) (lf 3424613)) (node (lf 8117414157133615939732) (lf 5839052807) (lf 15638241481) (lf 86871887822876)) (node (lf 125906229436549) (lf 53331750395977) (lf 1711436586065690716) (lf 138553498501216))) (node (node (lf 13490069641) (lf 1098981675319459988) (lf 53332555817045) (lf 3375425)) (node (lf 117110136283269) (lf 12819325087) (lf 1585320401457348640) (lf 3359091)) (node (lf 35736342749213) (lf 8560226109437932765320) (lf 17047609550) (lf 117658348077086)) (node (lf 1433773) (lf 6107603027) (lf 2089087) (lf 1433773))) (node (node (lf 96216999387271) (lf 1548349) (lf 105181121517887267174711324) (lf 3342667)) (node (lf 1761439) (lf 869299194305052832) (lf 1876069) (lf 3441021)) (node (lf 88521357631641) (lf 7315628109) (lf 1126034062429536434) (lf 139650057355316)) (node (lf 15906349229) (lf 9003002018649834406084) (lf 141304224751841) (lf 15906349229)))) (node (node (node (lf 13221601413) (lf 1369121227842879504) (lf 123709622509721) (lf 3490073)) (node (lf 1269907) (lf 106115557138605) (lf 53332690001999) (lf 3178845)) (node (lf 837756402579759250) (lf 125907571875973) (lf 7449944135) (lf 86871619387416)) (node (lf 7084274890716363292816) (lf 100949364644900102929432590) (lf 8523849851) (lf 1736788))) (node (node (lf 40133852209157) (lf 1482805) (lf 9150593986187708924056) (lf 3326251)) (node (lf 99516339626131) (lf 69823350956063) (lf 140202833862871) (lf 3359079)) (node (lf 10551960966121102983182) (lf 117661570228358) (lf 68726792429645) (lf 116558702215196)) (node (lf 1433767) (lf 114912858284177) (lf 1711436585126035516) (lf 138553766936676))) (node (node (lf 9887797121270329483268) (lf 4362510361) (lf 51133398294557) (lf 3547567)) (node (lf 1253523) (lf 17114325167) (lf 123710025212065) (lf 3375481)) (node (lf 35736342749201) (lf 181425459019852) (lf 1007667) (lf 136350046027806)) (node (lf 3288703013) (lf 14430150867) (lf 1720444884026638398) (lf 3288703013))) (node (node (lf 927837191354310790) (lf 68723570860061) (lf 121510733455517) (lf 3211601)) (node (lf 2214797321) (lf 1153027620096835744) (lf 59930162274341) (lf 3383707)) (node (lf 88521357598865) (lf 14832771277) (lf 16712114357) (lf 123158187999296)) (node (lf 7449485359) (lf 9003002017000365523092) (lf 1157564759124213952) (lf 7449485359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95a3e7c32f0809 0xaac127c24f0ad6 0x93a0dac0d1036a 0x17723e8c0d1035e) (w 0xf5420347d38b3e 0x16dc2ae83ec8fab 0xb2416981dc8faf 0x1f662ae85dc8593)) (q (w 0x1ad23edc5f509dd 0x15942e847dd8dea 0x128c20545d18baa 0x1f7e37f868e8bab) (w 0x1aa43f0c6f50de5 0x1f9626b85b70fc7 0x14723f3c53f08ce 0x1f228bc5170ace))) (q (q (w 0x15b42f0407d842e 0x4b404e811e8a3b 0x4ec1378122825b 0x15a41fc47e9826a) (w 0x15b41fd43f98802 0x172a200c5830b96 0x1fb62c187eb8b52 0x1bf23f7c3d507dd)) (q (w 0x177437887f18dfe 0x1fce2cf84b50b76 0xff23fac0e3000d 0x1faa3fbc0d7063a) (w 0x1f223f5c5790bd6 0x1d823fcc57f0b0a 0x1fee3db87870312 0xb1e16382d103b9)))) (q (q (q (w 0x1e2a168c4f30a45 0x1e823fec4310872 0x1ff63fe8793085e 0x1cc4392842d0e4d) (w 0x10dc3c647fd8ffa 0x10d43c947ff8872 0x1caa3ffc7ff0f6a 0x1ffc39887250866)) (q (w 0x1bf437f86de8fff 0x16a42f785ce9003 0x201606783fa9007 0x201e34786ff0d05) (w 0x1b5e30a86d70ac5 0x20260cd81810eb1 0x200a405c5a90b9d 0x1a9a406c2a30b0a))) (q (q (w 0x1bf637e880f8dfe 0x17d4274481189b6 0x16a415685ce9027 0x1aa426c48158bda) (w 0x184435684da902f 0x1b5434a46118cb6 0x14e42cd48198d8a 0x20762b085049037)) (q (w 0x1aa440fc6f50d09 0x1e1429a87809043 0x1de4217877a9047 0x203e407868e904b) (w 0x1a1430686a909b9 0x20a64078404904f 0xb9a356c6af0d59 0x167c2ec46118c22))))) (q (q (q (q (w 0x20b62bc85969057 0x1762343c6e50d0d 0x20c6202882f8aba 0xfda419c8110bb9) (w 0x10d43bf4315862a 0x10d43ac48358ef2 0x167c2ed48378ea6 0x20ee2d485cc9073)) (q (w 0x202a402c58b1009 0x16b413a480b8bda 0x20fe0c68736907b 0x1cfa420c1ab03b9) (w 0x772421c739019e 0x15e43ba4845844e 0x14e42cc48478afe 0x15e42c187a09093))) (q (q (w 0x16142c187689097 0x1dc4067879e909b 0x18f43528674909f 0x94a428c1d506be) (w 0x215606188538472 0xe661cc839d1061 0x173a418c1ab049d 0x18fa42bc5850546)) (q (w 0x173a31fc1d50c16 0x77242cc2af0b0a 0x3243b4485b8b5a 0xfea421c843018e) (w 0x94a42ec48f0b06 0x7ac0ee485f846a 0x192637a864890c3 0xfc435c86d50d11)))) (q (q (q (w 0xabc12948638a0a 0xb6616c81dc90cb 0x1a2a413c82707e9 0x17ac2ca468b8d5e) (w 0x1e6c0cd877a90cf 0x1e9c0cd877c90d3 0x63c0c6877e8f4f 0x138e27185ce90d7)) (q (w 0x21b60c781770eb1 0x1b82437c6e50dc5 0x1bfc35f4871903e 0x21ce2d285dc8d7f) (w 0x75243ac5ab08a5 0x15ac2e5463d8c7a 0x21e6438858e90ef 0x21ee11381ab03a1))) (q (q (w 0x1a43ec5650bc9 0x2192070c0eb01c2 0x1a075c2350b0a 0x21fe074886581be) (w 0x16ea440c6e50ded 0x15f42cc488388d6 0x221e0628108910b 0x22262be842d0b31)) (q (w 0x1a4a445c1630e3d 0x223e381888d8dca 0x199e35586e50ccd 0x224e26d88918696) (w 0x180a44ac5a90bc1 0x7cc0e848978dba 0x15362a6889983de 0x226e14d82ad03b9)))))) (q (q (q (q (q (w 0xd7c00088970ce1 0x22763f185ba912f 0x210412a489f89ba 0x228e36e86709143) (w 0x1012452c23504a9 0x12c0e848a78942 0x144e2a385129153 0xa7614e82b103b9)) (q (w 0x20ca455c6fd0bb9 0x1822419c2bf0952 0x1bb433646098c16 0x1402305c35f0c2e) (w 0x1ad41f686178ac2 0x1bc235ac60d0d0a 0x1abc34b48ad8fbe 0x214e05f88528d2f))) (q (q (w 0x3aa457c0bf01d5 0xb943e948b181a2 0x1bc438184d70b76 0x1a4c30a860f0d4e) (w 0x167c1ea84050d1e 0x167c2db42e588c6 0x119405a83ee8c1f 0x22ce2bf85948d27)) (q (w 0x135a45ac59f0b75 0xc1c3bc48299052 0x208426b48b78f02 0x227644e84d69173) (w 0x77245dc80f09ad 0x1abc33548bd8b62 0x184e30986208cd7 0xbfc17e82a5058d)))) (q (q (q (w 0xc1c1f6462182f6 0x23060568738917f 0x1bda461c3b309b9 0x15741f748c58d0e) (w 0x180c00048c78b76 0x201c45346038c0a 0x1652302c3d507de 0xc1c3b748c98af6)) (q (w 0xdd42db48cb8ece 0x233e11a8250919b 0x1372468c1170271 0x18ec0ea48d38cce) (w 0x235646283ee8c77 0x772338c67106bd 0xa8442f48d78526 0xaac14c81dc91b3))) (q (q (w 0x228246ec73b11b7 0x16ea450c56f04e2 0x1bcc1f688df8aba 0xd1a379c60d0d0a) (w 0x1f12470c4dd0cce 0x23963e388e38bd6 0x94a473c0ad0e8d 0x7c412948e98042)) (q (w 0x15e42fc859491d7 0x19a636a866891db 0xfd2460c0b11181 0x1452306c60d0d0a) (w 0x59c39d48ef8a92 0x157c2ee48f182e6 0x23ce40f861c8abf 0x15da47ac2cd05ed))))) (q (q (q (q (w 0x119426b48f78142 0x23ee0b384d691f3 0xb9247ec2cf0bc5 0x23cc1f742e58942) (w 0x1854347840891e7 0x23fe1f786158d06 0x229a480c5a90bc5 0xc9428c490387aa)) (q (w 0x241608a8136864b 0x136a311c6ed0c45 0x15da483c40b101e 0x17a2484c3e3047a) (w 0x105c2cc490b85b6 0x2d42328604921b 0x243e21888848c0b 0x2272488c48f07f5))) (q (q (w 0x1662489c28d02b2 0x84404549158af6 0x242e2d8890a922f 0x10e448cc0590211) (w 0x24762bf85989237 0xad246bc29f11ad 0x10dc48e41f183e2 0x248637f86b2923f)) (q (w 0x248e25a82bf0bb9 0x11c43f788c50b75 0x2432492c28d016a 0x84403f490d8afa) (w 0xcbc25a840a8423 0x10242b08522924f 0x24ae2bf85969253 0x165a496c09b01b5)))) (q (q (q (w 0x7ac128492f883a 0x24c60f785cd0ade 0x2142499c47107dd 0x165a087c10f0222) (w 0x17f449ac57d0852 0x1400180fa926f 0x24ee2b5825c9273 0x15fc497c5fd125d)) (q (w 0x24fe44086b6927b 0x8d4474c8e9119d 0xf9425c84109283 0x251607980069287) (w 0x7ae17f81eb049d 0x251e16784bf0bc9 0x25263ea880707dd 0xa5614a82a503b9))) (q (q (w 0xfc2479c8f30201 0x23542dd48b7916e 0x252e2cf88d588e2 0x65417f494d815a) (w 0x254637a86c0929f 0x254e2a8855310a1 0x23fe1ea832f11fd 0x32c084801904a9)) (q (w 0xbfc165829492ab 0xf0c277495785fa 0x23142de4959890a 0x1b9435b495b87e6) (w 0x1b1636a86c48d6f 0x1a124aec47111fd 0x13c443468592a2 0x1be037810e92a3))))))) (q (q (q (q (q (q (w 0x1d82087c80707d9 0x257e3d687cd096a 0x7c235cc6d50d71 0x7c612a825304da) (w 0xb1a36ac20905f9 0x258617d82ff0456 0x163c2dd88810dc5 0x1b7a440c59f0dc7)) (q (w 0x163c20589638fbe 0x11c44404965865e 0x2006400858e92cf 0x258e2c78963080d) (w 0xb140ee496987aa 0x25b608b827492d7 0x9724b7c88f0fa9 0x20043e94971859e))) (q (q (w 0x25d6180850492e7 0x25de00b8019049d 0xfba4a3c5f5128d 0x25ca438c58f10e2) (w 0xcbc3c84979896a 0x2484347497b8f52 0xcbc18384090a0a 0x82c430468f89e6)) (q (w 0x94c12b823710c3 0x15cc128425785fe 0x15cc12a49218ace 0x83c2f145678ace) (w 0x1aa2b9c2c905fa 0x1824000406b8716 0xb2c36a825c8c13 0x23f62b288fc8dab)))) (q (q (q (w 0x3b44af89690f59 0xafc3f947ad81ca 0xb6616f82d88fe7 0x25f62c481b704a9) (w 0x972093c1270281 0xb7c2f1897f8426 0x13cc29249818b52 0xf5443c89329307)) (q (w 0x23ae4758254930b 0x1fca4c3c6e10b1d 0x19724c4c28908e2 0x1c1c173865d8cbe) (w 0x263627985269317 0x223c203498f865e 0x223e2cf84b51246 0x264611a89811135))) (q (q (w 0x264e2bf85fd0b2d 0x1b0a4cac03304b9 0x12041fd46c38dca 0x265e10788bc8dcb) (w 0x2666153829703b9 0x24024cdc0b51265 0x25224cec999041e 0x6c1fe494987aa)) (q (w 0x167c4c58922933f 0x197c31649a1857e 0x268e2cf89228c5b 0xc441af88a30cc1) (w 0xa8c12b82fa8623 0x1d1c49987c484af 0x1e5418387be8cc3 0x269625a87d29147))))) (q (q (q (q (w 0x84203ec3af00f9 0x15fc467402f805e 0x22962bf88a48423 0x23ba40ac5851029) (w 0x161c19248ef8b02 0x263e296898e864b 0x2282498c2ad1261 0x6144b048a18aca)) (q (w 0xe66258839892c3 0x2672489c46b1225 0x181c00042f185e2 0x75631c81d48003) (w 0x8ca303c6430465 0x19b41af42338c8a 0x190e337835e8c73 0xd7a322c67306bd))) (q (q (w 0x19dc1af466d8cea 0xdee33c837a86bf 0x11221cfc67b073d 0x1a74224466f8d36) (w 0x19ce36c85628893 0x18a22b1c6db0ac5 0x1bfc1cf46298dfe 0x19be37a866e873f)) (q (w 0x187a339c6f50ce5 0x1abc1bd461f8d5e 0x189e32f862686f7 0x18e20eac6ed03a9) (w 0x1bbc32146398dda 0x18be36e862e8c87 0x193a319c6dd0c65 0x1b74303464f8dba)))) (q (q (q (w 0x191636886448c0f 0x1a0232fc6a50cc5 0x1a9400046638d4a 0x19b6352866c8003) (w 0x189230cc6550c31 0x195431b46258caa 0x186e32a861a8c6f 0x2502320c6550c81)) (q (w 0x161449846558afe 0x19de0b188328ceb 0xbc233cc52f12c9 0x14b434742e985d2) (w 0x16fc29e851a85e3 0x19ee0f8825c8a37 0x1a0623880b511fd 0x152c347c1f70b9d))) (q (q (w 0x1a761c2856d0d37 0x94a117c20b045d 0x15bc2d888eb056a 0x6c411c82548d4b) (w 0x7841ba88508d5f 0x1a368c5030a0a 0x6bc12a46d981d2 0x161436ec2350db7)) (q (w 0x1e74298878a8ddb 0x1a962b286a48ddf 0x1a34dc69b0b95 0x1bfe40286f587c6) (w 0x1c40a0806f0289 0x7b44cb406f828a 0xbf417d85e50bce 0x1e2e26582d500e3)))))) (q (q (q (q (q (w 0x266417482d305f9 0x894115896a85d3 0xbf2402c2ff05f6 0x266411288338596) (w 0xba417d4931900a 0xf641eb889685d3 0x250605683f487b3 0x265e23280ad104d)) (q (w 0x1412469c8d30699 0x28c2b0824f034a 0x152a4cec3f507da 0x1f744ce49a783e6) (w 0x7bc42d499d903e 0x165a0f7c5d10b9e 0x179242dc57d082e 0x8940ee49a98b52))) (q (q (w 0x126c439422b8456 0x26ae24e84d690e7 0x17824b6c23712d9 0x135a4d6c54f092e) (w 0x126c43989af8dfa 0x3dc3af49b188ae 0x26d624d84d69367 0x26de16682cf0ec5)) (q (w 0xfba4d5c4571355 0x1a9c40f87f10fb2 0x1b5a4dcc4d70d52 0x16b42e749bb89f2) (w 0x26d622d89b4937b 0xc524dfc3890b9d 0x18404a43158916 0x270e2f789a89383)))) (q (q (q (w 0x1d424e2c2c10bb9 0x118c26e49c781ee 0xa4632982909393 0x7e1c3801f064d) (w 0x9fc1c3c5a30b75 0x1fde2c587f68ca7 0x15124e5c0f91289 0x7842a2c6390d92)) (q (w 0xeec31c867c83c3 0x273617089a88cfb 0x9ae13586070c75 0x1ad2303c4f30ce5) (w 0xe1a31dc53f061a 0xc341ec438784f6 0x1d2a1ecc3ef07ea 0x217a4e7c2a30542))) (q (q (w 0x14024e8c5850546 0xed433849d389e6 0x161415188ce93ab 0x27661bb81e093af) (w 0x276e15d85a70bb9 0x1f143e385ef0f05 0x277e2c587a293bb 0xffa4f0c1130281)) (q (w 0x14f42e549e387be 0x279e1dc834c93cb 0x1a4efc58513bd 0x1b1437349e981ae) (w 0x19b436585428dcf 0x136c333834c93d7 0x224644884dc8ccf 0x174a4edc9db10a1))))) (q (q (q (q (w 0xc2c1a449ed8b5a 0xa8406a885e8617 0x147420849ef8b16 0x16dc49f85008a3b) (w 0xc9a4f8c53f06d6 0x27ce1fd83fd0706 0x1f4a4fac0050186 0x12a43e649af935e)) (q (w 0x167c44e49f78ec2 0x4e24fdc4a913f3 0x126c338413988aa 0x2b44dc49fd894a) (w 0x105c1fd49ff88ca 0x17ac41d4a0187be 0x281623184d69407 0x1bca503c46b09ad))) (q (q (w 0x1fda504c99d04ee 0x30c4f447f787be 0x208641083ee93d3 0x8542ac4a0b89ae) (w 0x26fe4df8a02941b 0x283e26b86fd0bb1 0x284606a88db04a5 0x279a03ac0750115)) (q (w 0x14fc28049e78082 0x197c3654305860a 0x1aec34583ec8cbf 0x14fc4f885010aba) (w 0xc343eb4a1386d6 0x1f5e3f0881f0a7e 0xe3e1c9838f0a45 0x242367c6cf0aa9)))) (q (q (q (w 0x136a048c093002a 0x6fc12e4093894e 0x285e2618410942b 0xfd20d4c1e50351) (w 0x149250cc30f015e 0x156c2f48a1b8a9e 0x1b8a50ec5bb0b3a 0x21bc2c746e38aba)) (q (w 0x288626b8a1f8d56 0xf9a511c3a90675 0x10942cb4a258142 0x28a606380ea944f) (w 0x1f3a515c16d11f1 0x17dc4164a2d8aba 0x28be2f88596905b 0x21c2518c57d07f9))) (q (q (w 0x32c0844a3387aa 0xa7c0f54a35809e 0x95a0f5c5f50592 0x138a12bc5fb0b0a) (w 0x14bc2c744e389be 0x28e621b882c946f 0x1a6a174c2cf05d1 0x28244c3450b8a16)) (q (w 0x15844ad4987860e 0x1a2c1f9495b8ab6 0x16f4280855d0d76 0xb3c17e43f392b6) (w 0xe841d2851c8b7b 0x256e2f985968a3b 0x1a9c504c7df080d 0x28f62cf89129477)))))))) (q (q (q (q (q (q (q (w 0x135a3f1c7e309b1 0x11ac5104a3b9476 0x28f62548a3c947f 0xa34520c55d1139) (w 0x135c354881f1336 0x17bc1744a4388c6 0x29162f7890085d3 0x165a523c0490211)) (q (w 0xa52524c5790bf2 0x1022152c2a50ae6 0x287c47c4573865e 0x287e50f84dc9497) (w 0x148a526c02d0211 0x26b619787cf135a 0x43e183810f0f9d 0x1412527c58b04a5))) (q (q (w 0x207c3ee83f1048e 0x58c25184da94a3 0x261e298898694a7 0x295603c82090115) (w 0x26524bfc21512fd 0x15745044a57846a 0x19de26d86770d4e 0x2502504c3ad0ab1)) (q (w 0x1040804941860e 0xaa4247880294b3 0x22ae45584d694b7 0x151252ec5f910b5) (w 0x2ac0804a5f83ca 0xe661cc839e94c3 0x16542cd857d0875 0x102c40c8522873f)))) (q (q (q (w 0x64411582fe94c7 0x14cc210859894cb 0x179c107829494cf 0x18840bd82d505f6) (w 0x17944bf88bc94d3 0xd5a535c2d90bce 0xc1c43148c39186 0x29be2f985e494db)) (q (w 0x29c6213831b07ed 0x24a63ef86bf1251 0x1042539c4810ba1 0x18541f84a75806a) (w 0x674498461587aa 0x185e30b83f09263 0x28ea53bc30707e9 0x8c1fd4a7987b6))) (q (q (w 0x29f62be8a7b87ee 0x1372443c04d110d 0x11941fa4a7f82ce 0x12845154a81815a) (w 0x128c0ac8a3a9457 0x2a160d8824e9507 0xff2543c2a90b9d 0x123c2e94a898636)) (q (w 0x160c3724a8b8b06 0xfec1c183fc8dcb 0x2a3e2bf88e8951b 0x135a548c16309ad) (w 0x15fc1294a9382ba 0x2a5e1c2854a952b 0x2a661ef841714e9 0x28362f08a0d0bc9))))) (q (q (q (q (w 0x212254dc5391111 0x161c5444a9d8872 0xc562c183149513 0x24462c180c91221) (w 0x29d254fc3df0832 0x66c2744aa18ada 0xc6c1fc4aa38bf6 0x2a9e295858e954b)) (q (w 0x2a22554c3e307f5 0x12e443a4a8987c6 0x21d62c18a5a8973 0x172a52dca75000d) (w 0xe041fb8aab8ada 0x133a1bec58306fa 0xf9453a44cf8306 0x2abe23c869a955b))) (q (q (w 0x135a558c8110bbd 0xcec2084ab38946 0x2ade43c83ec956b 0x14c42c74ab988c6) (w 0x2af62d489469577 0x1abe2c480bb0d5d 0x149a544c0bd1511 0x17ac2cb4abf8376)) (q (w 0x10c42cb4ac18af2 0x11544f24ac38afa 0x90433949e58a02 0x1b9e373858e958b) (w 0x2b1e240858307ed 0x2b26067858b04a9 0x2b2e11a858904a9 0x46c13a4acd8362)))) (q (q (q (w 0xb6e16d896c8237 0x25b605d80cb000d 0x2b3e0d8823704a1 0x1662422c2211089) (w 0x56445c4ad18af2 0xd7a45cc4650d26 0x1f921bbc3770882 0x6f2220c4630b3e)) (q (w 0x2b4e29185270406 0x2b56231859f141d 0x2b5e0ba81630e19 0x27b2445c1731115) (w 0x182214ec1dd053a 0x1bca4f6c0a9016e 0xf9425c4ad988c6 0xb6448044b988f2))) (q (q (w 0x7dc13681dc95b7 0x72256ec5cf0b96 0x72200ac01d002a 0x285a00ec021002e) (w 0xa344414a1787ca 0xa2c2dd48838b3e 0x164217810895bf 0xee40b084da95c3)) (q (w 0x85c1d7855895c7 0xa942b786d4842f 0xb3c2fa82fb052a 0xebe34b87d4854b) (w 0xf54572c4631475 0xbc61ea82f095cf 0xcbc4c788190815 0x11ac144889c95d3)))))) (q (q (q (q (q (w 0x2bb6065897c95d7 0x28ba577c3b3011d 0x7b40e44af18866 0x760f6801c95e7) (w 0x28ba57ac2cb1429 0x35c36d4af7886e 0x10543fb46db8b16 0x1fde1838504882b)) (q (w 0x72a57cc0cb0dd9 0x125c4b14afb8416 0x20bc20349638bd2 0x12142a585cc905f) (w 0x2bfe0c082fa95fb 0x289a580c0cb049d 0x17c42ca4a278afe 0x167c25085d89607))) (q (q (w 0x1fbe23187ee960b 0x2b3a583c3b909b9 0x2aca149c5890526 0x10cc2cd4ab382ba) (w 0xe2c0fc854a9613 0x246621a89188717 0x11da585c3a309dd 0x3a419f4b0d86da)) (q (w 0x14dc1ac835b0742 0x2c3e21780590636 0x422522c2cf1489 0xc042834b11809a) (w 0x280e2bc8a029627 0x2a22500c57d1401 0x14ac4c64a89885e 0x2c562958982931b)))) (q (q (q (w 0xdf22c3c58714e1 0x1624567437d86fe 0x1a962d486a494e3 0x1f5a4fac58b13e9) (w 0x16a44df47d788da 0x27c61b689f0937f 0x24c2508c58b1421 0x63415249318bf6)) (q (w 0x265e0b38996959f 0x27fa509c46d1425 0x128433b49ff82ce 0xf441b083ce8cef) (w 0xf461f189f4879f 0x18ea4dfc5eb137d 0x6ac4eb463b88da 0x115c230835e93eb))) (q (q (w 0x2c6656283f0962f 0x1b0434885651359 0xe2e1c5813a935b 0x17b444a4b1b8ba2) (w 0x2c7e244873a963b 0x1742590c4f50aed 0x27b458b4b23870a 0x1022592c8bf07e2)) (q (w 0x21fa593c32f07ba 0x143c1934b298196 0x1a287ca8d004a 0xcbc2914a8d808a) (w 0x1d82595c4f30a47 0x2cbe3998b2d81ca 0x2cc602281c10399 0x12de32186a3096d))))) (q (q (q (q (w 0x207c23688cd07d9 0x32c523446d8fc2 0x10ac0cd81088d47 0x2cce11a86da948f) (w 0x2cd625484a30f5d 0x2cd43ab84a10ec5 0x2cd6407840a8ec7 0x2cde386816b0e6d)) (q (w 0x2cdc0ac81610e15 0x2ce61dc8790966f 0x1f52585cb0b09d1 0x203e23184d3101e) (w 0x16ea59dc413158d 0x12b42034b3d850e 0x12ac2588850967f 0xf1c1e083669683))) (q (q (w 0x1a6c2a485ca9687 0x136c1b684d6968b 0x2d2629a8598968f 0x1cc25a5c7c30f76) (w 0x141c5a54b4d81da 0x160c2ad83f70602 0x2d3c1ef87a8969f 0x1cc420c87aa969f)) (q (w 0x105c21887288833 0x2d3c3e244198832 0x141a5a7c4550832 0x15e45a5879f060e) (w 0x10943d445078ab6 0x1f0c3e285070e5e 0x77c1dd87cf169e 0x2764428867f043a)))) (q (q (q (w 0x136c5a383930c86 0x1362283c1ff09ae 0x2a7c1db874708d2 0x196428382e688d3) (w 0x19243ef86b90d5a 0x58c323864b0c9a 0x21cc3e985df0fb2 0xafc25485dd0b4e)) (q (w 0x1e64212872689b3 0x1ff43e787988a0f 0x192658b89b88c8f 0x191e21884250c8d) (w 0x1c9a325c8850f3d 0x1ff432387cf0832 0x1a9c3ef86490c96 0x58c2a88953168e))) (q (q (w 0x97c13088730fb2 0x169c2ef81ff0c7e 0x191e15f84a90bba 0x1f3c324c0ed0f51) (w 0x1a9c3ef872f0f22 0x14e42a88851168e 0x1f640ff81df0c8e 0x92c2d388730bbe)) (q (w 0x58c130825f09b2 0xafc25485dd0abe 0x1ea4234885083bf 0x1eec2a987cf034e) (w 0x195c3ef872f0f22 0x1e7c2a8865b0d5a 0x1f6429a85390f8a 0x169c43987d30bbe))))))) (q (q (q (q (q (q (w 0x98412f84d90496 0xb9c25485dd0abe 0x11a60b182bf03be 0x191e39784310f3d) (w 0x11a612f84690c96 0x1e443d483431205 0xfc43978439084a 0x195c3ef825f0c22)) (q (w 0xd0e1738659103e 0xd0c308cad10f89 0x254a1a1c7d30fb2 0x1ab45a387bb034e) (w 0xd0c29a82e70cb6 0x21cc2ef81df08d2 0x97c26c824b0b4e 0x17742af816304c2))) (q (q (w 0x9843e182bf0952 0x101c07687aa83bf 0x2c3405489e08497 0x18e4312869f024e) (w 0x136c5a3839306be 0x195c314834389ae 0x1cc2234c65b0d5a 0x1f6444682610496)) (q (w 0x92e15f84a904be 0x92c31586ab0685 0x21cc3e985df02c6 0xafc25485dd0b4e) (w 0x112c266424b83be 0x13365a487448687 0xac00086350379 0x13660a08145012e)))) (q (q (q (w 0x50a04bc0970281 0x18944f04143873a 0x44c0a1455f86be 0x11dc34f86230c72) (w 0x2c9419985268227 0x18b435f868b09b2 0xc1c35e86b30d76 0x15443dd87910da2)) (q (w 0x12a429485350a72 0x157a0a1c0b703fe 0x1a9c26d8b470726 0x2d434c87df0c5a) (w 0x1f3c3d441ff8152 0x184421c84250f22 0x1f640a183338e5e 0x169c0ff855b0fa6))) (q (q (w 0x58c2ef88730bba 0x141a0a1c2bf0952 0x25ea0ffc58d0832 0x100c45383330a72) (w 0x2d1c09381128833 0x18b4353809709ae 0x1cba04bc6990fbe 0x50c04b84190c92)) (q (w 0x58c12f846905ce 0x21cc3e985df0fb2 0xafc25485dd0b4e 0x77c123824b03be) (w 0xc1c0f08500812f 0x2c4a089c9ab08c6 0x7241fb81e1034a 0x1f3c0dd83d307b6))))) (q (q (q (q (w 0x13cc10d8649131e 0x16cc2be85350f76 0x13443cf8ac30bfe 0x14c27981130c8e) (w 0x11541da87190f76 0x135c26d8b4715c6 0x1f7425485d705c6 0x1c0c361888d0e02)) (q (w 0x97c17387050d5a 0x1c1c32e85350a52 0x1e440b182bf012e 0x44e12f872f0a72) (w 0x1ea2093c25f0e5d 0x1094199879f07aa 0x97c381888d0c22 0x44c09384a9121e))) (q (q (w 0x2ce438c4143812e 0x786231879e83bf 0x1c1435684d70286 0x44c093890f0952) (w 0x9843e18163012e 0x44e20e882c812f 0x26e20a1c5351229 0x2944360421b8942)) (q (w 0x91e2798b2b060e 0x92e24c84571415 0x29b2199c88710fd 0x5b4503441989e6) (w 0x11a614a894e884b 0x72a1c1c3831645 0x21da23bc1cf0032 0x2ac39f44d98ade)))) (q (q (q (w 0x76c15945078162 0xb642f4452783ae 0x184621783f88abf 0x422311c31d019a) (w 0x15ec53346258136 0x2a641ef8ab48c53 0x14ce2998b088c57 0x291a31cc5f30bc5)) (q (w 0x1936027864b819a 0x2b2232bc0cd0211 0xf7c59d4659846a 0x160c1ef8a7a8cb7) (w 0x25d41ff467f8902 0x1ace11a825c8d3f 0x78e0f181e70a05 0x1f3a281c57910cd))) (q (q (w 0x1af63ef87f10fb2 0x11762d0845d0b6d 0x18523ecc59f0b71 0x1f7c2b947fd865e) (w 0x2b4c0008634905b 0x21ce22c895290cf 0x21de381888d124d 0x1b0c3e785610a45)) (q (w 0x12845828703111a 0xc6018833a8a47 0x19e2361c463130d 0x6a428047038942) (w 0x15442ec41a98a0a 0x12ac20245d9894a 0x1b22442c32f07b6 0xcdc4c646c983aa)))))) (q (q (q (q (q (w 0x27b418883f0911b 0x23ee23588fa9207 0x18f248ac46109b9 0xbf2493c2bd0576) (w 0xf54236494f859a 0x804102852492eb 0x26361d983548403 0x102240ec3071039)) (q (w 0x11d24dcc609066e 0x16e223ac6450d42 0x8406d46458a82 0x2c6a350c9d113ae) (w 0x12260ca85fb0912 0x1d622d1c5a30b71 0xa8c47a82ff0bf6 0x5ec0ca875893b3))) (q (q (w 0x27b6000823293c3 0xd7a244c2a90911 0x12ac258859f12ea 0x291e0b98a1e940f) (w 0x1d62528c2870c89 0x3943a94a6781ca 0xc24195889694db 0xa8c2fd82fe8613)) (q (w 0x2a7e072875c8657 0x1c824e2c5a71389 0x9a42ee4ab593a2 0x2c7c3bf45a78b4e) (w 0xc0c19883089593 0x2a41ea83098812 0x60c39b4331895a 0x1e0c56787469613)))) (q (q (q (w 0x2c3639787c70f66 0x1e044e1c2cf1385 0x2c7e2fd87b89627 0x1ccc3db8acf0e95) (w 0x1dfa567c7cd0f0e 0x1e22591c5ef0bda 0x179258fcb23163e 0xe5c2044b23859e)) (q (w 0x1dfc4eb876c964b 0x25f443f4b3b8f6e 0x1dd439987bf046a 0x2d2e533872a9693) (w 0xbea5a7c0e50ea1 0x1d8a5a8c19b03d6 0x2d5639a8b5381ca 0x235a5abc8d7049d))) (q (q (w 0x66c5a882fd041e 0x15cc1884b518bea 0x62438f4b598022 0x1d0a5adc8090e56) (w 0x179a5aec18d0336 0x20d20f5c1eb16a2 0x28ca5a8c1090ae6 0x17d45344b5f88c6)) (q (w 0x2d86072873694d3 0x26ea5b1ca850f61 0x75414849bb8b6a 0xa464bf855e83ab) (w 0x94c2af897f1135 0x8d42d48b6591d6 0x1eb63d6873296cf 0x20545b4c2d90bc9))))) (q (q (q (q (w 0x1ccc40ac5ed0b52 0x2dae390872b0e6a 0x1c5abc1af16ad 0x97405180ef037e) (w 0xb345af80f5046a 0x2db639187330e3e 0x29418689b906bd 0xf5450c83ef07da)) (q (w 0x1b8436f881f0fbe 0x126424f8b6f8b1e 0x235c17d4b6d96da 0x17d416a82350daa) (w 0x1cd438f8b4b16b6 0x2c9425b46d58e46 0x207c3ef83ed061a 0xf542c786e10dbe))) (q (q (w 0x18d40e981bc896f 0x149419b800113da 0x27b20dec4f305a2 0x15540e98203111a) (w 0x2644dc86d3037a 0x19cc35f8a1907de 0xf5437086df103e 0x163c36f87df09e6)) (q (w 0x12dc1ae8445047e 0x1eca0decb6d0daa 0x159446741d38bea 0x29ac59181ab053e) (w 0xcdc301435d846a 0x19c420480b3014e 0x207c31d87df07de 0xcde1ea86e10dbe)))) (q (q (q (w 0x1cac1aec5f506b9 0x128c24b8b6f0e46 0x1f1c0de84ad0966 0x12de0588770837b) (w 0x12dc5af82630ee9 0x1c2292c1bd0e5e 0x15563958b5b0bea 0x23043a78a690ed9)) (q (w 0x26dc2aa8a330162 0x149629281bd092e 0x15563b282630e45 0x18d63bb82630e69) (w 0x1c74360881f1335 0x21140dd84691306 0x16c42a7897112fe 0xb3c59185e70ade))) (q (q (w 0x1ccc39587210bea 0xa52234c3d50aaa 0xbf417d86d38442 0x22360ca82a48dab) (w 0x28cc05888c10eda 0x18d429284a308d2 0x6f624b81bd0aaa 0x6f2234c0a31465)) (q (w 0x207c45f4525953e 0x27b643c88be936f 0x29a607e840316a9 0x28c48c89ed0f2d) (w 0x1eca4f6ca3307aa 0x7ac3d94b258336 0x7ae05181d3164a 0xbf417f829f0591))))))))) (q (q (q (q (q (q (q (q (w 0x235c16482fa964b 0x2c965928221044e 0x2c320f5c1eb1465 0x15ca586c771016a) (w 0x3f45864b5b900e 0x1c61678070961b 0x2c362518b0d1465 0xade2d88227056d)) (q (w 0x128c24b81eb1619 0x27b20f5c1bd0a4a 0x6f40f587b90336 0x14120dec5250946) (w 0x6f43c141eb89e6 0x2b41508746837b 0x28c3dd872f150a 0x14960de83d510e2))) (q (q (w 0x27843a181890e6d 0x27b62fa8b2490e3 0x1cba586c1bf11ad 0x89c16444b7896e) (w 0x12da5afc2fb05fe 0x1a292ca330a4a 0x1d740718b6d809a 0x74c10984a30392)) (q (w 0x15bc16485e50bd2 0x211412a829f11ae 0xa4c0d88589150a 0x28c24b87bb0d5e) (w 0x38c03e89628427 0x211445e8117029e 0xbdc110822d044e 0xc4203ec2d5031a)))) (q (q (q (w 0x9dc2df83750612 0x1b7c3f087df00fa 0x2ae43ae858f0dc2 0xf54251849f0932) (w 0x1c203ec7c5092e 0x1d1c0c6807d03a6 0x1dc405a80b70152 0x6f42928213092e)) (q (w 0x9dc28d40718f8e 0x6c42c48a850ace 0x1c60388a3280fb 0x1e042aa80a31599) (w 0x2a651981bd00e2 0x2d3a05bc4a3169d 0x1dfc48c87790662 0x1cec43586df0fbe))) (q (q (w 0xc0403e8765016a 0x1f841ea881f07da 0x1e04051858f0dc2 0x6f403880b70f0e) (w 0x270a038ca330152 0xbda03ec071092e 0x5ec054c2c7108a 0x94c3a681ab046e)) (q (w 0x28cc05180ad049e 0x1d320a7c4030ec6 0x1cd405180ad0912 0xa8c0a787b91466) (w 0x1f439a86350b0a 0x275a0a7c07109ee 0x1f0431a81bd8362 0x53e038814f00fa))))) (q (q (q (q (w 0xba20e9c2971089 0x60441f42138336 0x2bf2184c2e9053f 0x21140f782930b5a) (w 0xa8c19582210cea 0xb14422432b8b0a 0x20ca162c2ff05f6 0xb1414b8999108a)) (q (w 0x2c7c3dc819b0913 0x1c40a7807d14d2 0x2b4075873a80fb 0x28cc2aa87230146) (w 0x2da0a7c07100fa 0x217a05bc14f00fa 0x28c28dc5851322 0x173c2c08b1a8a4b))) (q (q (w 0xac45b445558b52 0x1cec564886b0aaa 0x28c2928765016a 0x1562158c5a9092e) (w 0x28ca1d2c4eb074a 0x2c7c0a787890562 0x1c603e80b700e2 0x1f638f80b10e9d)) (q (w 0xf5439080a51371 0x16341718600816f 0x1d3a0a7c07109a2 0x13ae13082b181ca) (w 0x23aa292c2850b7d 0x1c7c53582e110fa 0x128c24b8265046a 0x53c0388a330146)))) (q (q (q (w 0x16ea2aac4a3153e 0x99405b8733050a 0x25d45238732816f 0x167405b835f06d6) (w 0x1f8403e82e10bca 0xfb400886df0fbe 0xf542c786e1103e 0x125c2aa84eb1466)) (q (w 0x1c424c849f0946 0x9942018b55029e 0x994038407d80e2 0x1d1a0a7c72f016f) (w 0x1e4448c818f066e 0x53c03e83970f66 0x1b8440f83d5117e 0x102451980a30b1e))) (q (q (w 0x163c1ea86df0fbe 0x1d6c2598b58866f 0x28c566833701ca 0x207c1f686df0fbe) (w 0x28cc1ea858f0dc2 0x63c48c4337829e 0x94c2c4878f0e8a 0x16fc13b828916c6)) (q (w 0xcdc186830306ea 0x28cc051807d029e 0x1b8440f83ed0fc2 0x8d41ea80710b1e) (w 0xc36132872e829f 0x39453689870eb5 0x2d845a5818f1232 0x94c2c4830d01fa)))))) (q (q (q (q (q (w 0x11142dd82770512 0x1f411a814f095a 0x1b843f08a330146 0x1c820a7c0710b1e) (w 0x1c8219bc26504c2 0x9843b8444584ca 0x53e038814f095b 0x6fc00388db0fa1)) (q (w 0x97407a80ef0967 0x1562275c23505c2 0x157c034897f06c2 0x6bc013824f03ea) (w 0x63c06f86a5000e 0x8d448c80e90332 0xc04451846900b2 0x2dc3998ab705c6))) (q (q (w 0x1c424b83d509ee 0x1f40a787b70f9a 0x1efc2348acc80d3 0x1e52034c14f00d2) (w 0x39448c87610662 0x2d4399874b031e 0xfbc1f680a30162 0x1b8436f881f0fbe)) (q (w 0x1edc034858f0eea 0x1a61ea807d029e 0x16a451980a316c9 0x99411a85850e6a) (w 0x1f60348071092e 0x21fa05bc5a90521 0x1a403e814f95f2 0x1c7405a872080d3)))) (q (q (q (w 0x2c4396407d9182 0x2c243a141f58ede 0x1a14595429190da 0x1c403484ac8663) (w 0x1d84275874a80d3 0x11a62c28b6680e3 0x1a275c80d0f05 0x6ac16c8555932a)) (q (w 0xabc45788b1119e 0x1c72300c585046a 0x1c4275860104ca 0x119423184a308aa) (w 0x28a459744eb80d2 0x119427580fd16c2 0x13ae03484a308c6 0x6bc43f46018f66))) (q (q (w 0x19d616c8a148c6b 0x1a1611a82ab11ba 0x125c300835d0f05 0xb6446d88308e43) (w 0xc34390480d85be 0x97406f84b28e43 0x3a40638235101a 0x20c6579824e8967)) (q (w 0x97408282d90356 0x96c2f44833846a 0x20cc0dd89830a9e 0x40c56686a50e8a) (w 0x66c2c786df0d7e 0x6ac0268830907f 0x97406f82d9000e 0x6ec4c74831846a))))) (q (q (q (q (w 0x3a43a2873d1062 0x1afc5948acd1232 0x12cc41f858f0dbe 0x1a424b84710e42) (w 0x9943c347218c02 0xd765b5881506ba 0x258c2a786e71629 0x20cc41fc1bb04b6)) (q (w 0x66c0c786a507aa 0x205408180fd1692 0x13ac300872106ba 0x20ce24b806908aa) (w 0x3a4352883f1061 0x12cc07e83d51692 0x205441989ed1652 0x13ac300872106ba))) (q (q (w 0xd760348455092e 0x1d92259c0790115 0xe9458e44eb84ca 0x17b42d485e505be) (w 0xd761ae8770874b 0x1eca300c2630e55 0x1dfa390c06908c6 0x984391481584c2)) (q (w 0x1ccc38f89cd0bde 0xd74251849704c6 0x1806390835d0c02 0xa7e14f81770ea1) (w 0xa7c59682e9169d 0x20c607a8006853f 0xc2439d48338ec2 0x1194130829f0e96)))) (q (q (q (w 0x1c8430084a300d2 0x270c40a429f86ba 0xa7c3db835d092e 0x6543a8429f8e42) (w 0x2234391430982fa 0x98c1ae46018e3a 0x1c8413086008e43 0x1c8a300c29f06ba)) (q (w 0x98c13087331386 0x1a424b860108e2 0x63c39d460186ba 0x3145a847218336) (w 0x21fc26883d5009a 0xa942c786df0fbe 0xadc17e42a58e42 0x17d416782c51646))) (q (q (w 0x16cc152873b056f 0x1c8424b835d047e 0x2b3a152c29f0c02 0x125c39082a5074a) (w 0xa7c268806908aa 0xd74130860101fa 0x139c1de8558854b 0x66c26888350ef2)) (q (w 0xd0419888b6874b 0x2b742c08b13074a 0x17842f2854f05be 0xf543c385a90bda) (w 0xd7405a8455092e 0x66c03482a508e2 0xd741308601053e 0xade15b87868663))))))) (q (q (q (q (q (q (w 0x2b742c082471625 0x13a42a782df106a 0x17b44e18b1d1352 0x125c1ea82b70b52) (w 0xa7c268823f08aa 0x11c41ae81250c02 0x9841988069054a 0x6c4467406986ba)) (q (w 0x1a43e342478b12 0xb7416b81dc80d3 0xa962798ad2853f 0x1b7c3ef83d50ae5) (w 0x26c35042b78b1e 0xcc60e9894e85af 0x233a034c06912d1 0x2b343d8435d8356))) (q (q (w 0x34400343a58eda 0x1c8638e8601817e 0x72240ac23d000d 0x3ac3a64835805a) (w 0x1cca41fc0a3015a 0x25a2435c723156a 0x281a436c0690942 0x1b7c3ef83d51372)) (q (w 0x1b8439780af014a 0x23d2057c0690b1e 0x1d741508117108a 0x1a425a82a1026e) (w 0x21f42d9866090fb 0x207c1ea83ef08aa 0x12d4438858f0dc2 0x1d72438c069130a)))) (q (q (q (w 0x12d405f80d11062 0x16cc438866100d2 0x163c370881f07aa 0x2a2438c0af10da) (w 0x45441840a9822e 0x26e208ac7d1026e 0x26ec2a08b410462 0x9dc46e85b903fa)) (q (w 0x2b343c0830f022a 0x11543ef859f07aa 0x45639d84b50ea2 0x45405f80d11061) (w 0x1dfc3a8873b0612 0xfbc4c28a0710e2 0x21b41ea80af07e2 0x25d43f0881f096a))) (q (q (w 0x163c36f859f0dc2 0x26c00340af80d2 0x2be0578770822b 0xcaa08bc9d10ff5) (w 0x27443db42318bf6 0x1d8407788328613 0x95e12781af04ae 0x235c16581bf0d65)) (q (w 0x95e1848257061f 0xfa416b4117822e 0x20f216bc7fb13c2 0x6bc0038845013a) (w 0xb3411a89d90546 0x1d643db8b3b01ea 0xc2411887c48613 0x12d4057811705ae))))) (q (q (q (q (w 0x1a08bc86d00d2 0xcae07a82d781de 0x45c3c146b38dda 0x1fee19882c4822f) (w 0x21c62fd883d8312 0x1db43b287750e9e 0x1a425a886d022e 0x2192057c969015e)) (q (w 0x1d1a08bc24f035e 0x45c13b82a112ce 0x95c08bc06901d2 0x128425a88090146) (w 0x3d439b486d80d2 0x31c05d80cb000e 0x1a425a8985022e 0x202412b411790da))) (q (q (w 0x45c03484a1096a 0xc24118883284af 0x14dc42281d08463 0x8c2184c1b10526) (w 0x45c12b80bb0196 0x12d425080af1012 0x12d45a7411780d2 0x45e057811700d2)) (q (w 0x2bc118c4b50561 0xb1a057c11700d2 0x45e57f82ff044e 0x25a212bc2cb12d5) (w 0xa7c50a40af815e 0x1f440da82b191b6 0x26411942cb846a 0xe1c30784f90dae)))) (q (q (q (w 0x167c00883eb0622 0x1acc39940118cda 0x3d439042338e3e 0xc3405743118e3e) (w 0x183c1838542870f 0xf541f58011167a 0x25d433686cb0fc2 0x24643c740118b3e)) (q (w 0x26430343a5874a 0x2e400781ea8133 0x1f7456683a50132 0x167c3ef857301fa) (w 0x11c425084b50522 0x1b7c1ea801107da 0x186c25884ab103e 0x163c3708387140e))) (q (q (w 0x1d6a007c069015e 0x461838acd01ca 0x3943ac89190ea5 0xfc44c282910022) (w 0x1b8440f83d5001e 0x1a425a84a10b1e 0x1bb443f400f870e 0x1a42eb800f0f5a)) (q (w 0xe1c594838701fa 0x8c4034400f92d2 0x3c0578445001e 0x20b436f400f92d2) (w 0x1cba04cc58f0023 0x246453640af8162 0x3a44a881148173 0xadc3a988370172)))))) (q (q (q (q (q (w 0x128423882910e6e 0x1d4205cc069096a 0xadc41b8aa304c2 0x115407280b90ec2) (w 0x12d42508497001e 0x2643a940b980d2 0x28c05a82911232 0xf5405c80e51466)) (q (w 0x1a425a84a1001e 0x1a425a84a114ce 0x1cbc131800e80d3 0x98c397400f80d2) (w 0x3e007896880d3 0x26616286d312ad 0x71c08440b9831a 0x1d3c21b891f114a))) (q (q (w 0x71e0c780e50ebe 0x714148c2350cf5 0x1d3c2bf891f114a 0x16cc17180e50ebe) (w 0xac20e3ca67038e 0x8d42bf825311d6 0xade165832a8563 0xb162b98819131d)) (q (w 0x1662165c2b70ee1 0x1d4a1c3c5390866 0xe1c0d2875b05e2 0x1d3c2bf88a5159a) (w 0x2b439843a58ebe 0x6bc19544458e92 0x1f422288a50957 0x12d40e383a50596)))) (q (q (q (w 0x13e600780a30942 0x1cac15880ad0e85 0x13e43da876d0eb2 0x128400780a3038e) (w 0x3ac3b041c7896a 0x1acc3db44f98e9e 0xb2e16584f88c0f 0x1fe411a84ab04a9)) (q (w 0x28e43ba44ab8146 0x8ca30dc77300fa 0x1d8439b8a39015a 0x28c30d84ab0ebe) (w 0x1db430387588957 0x12d40e382cb0956 0x71e051800f0942 0x1c0ee809f04e9))) (q (q (w 0x93c3e885650356 0x6fc0e088db10be 0x8d43e5880d04ba 0x1f0417887968597) (w 0x236c0df825d05be 0x22941298387034a 0x8d456682cb0afe 0x10dc19944ab801e)) (q (w 0x10cc40d4607831e 0x14d42bd8b028c37 0x1ace25587708cf7 0x97416f87630f71) (w 0xac412988db037e 0x1b2e11a82cb0afe 0x17a41f383650ab1 0x1b2c3b843e78aee))))) (q (q (q (q (w 0x1ace00784030d66 0x9740e481ed05b1 0x1b5e00787c28d97 0x13d42bb80a1000d) (w 0xad452b82710f5b 0x23ac1298acd03e2 0x22940d782350afe 0x11a441f873484e3)) (q (w 0x28c36b82711472 0x128c3af42b585c6 0x11a63da844501ca 0x21fc3a680ad0e69) (w 0x13d447b83e69013 0x1a9416c855f12fe 0x229447581af1012 0x2b3415a84690afe))) (q (q (w 0x3c20183e9046a 0x1dc424b82e30146 0x71e05181c70d66 0x1f24234c3d5111d) (w 0x20b600780a301d6 0x3c41682b70ebd 0x2be444787c8905b 0x1114072887f0ebe)) (q (w 0x20b600783d5105a 0xe1c3998ab30f6d 0x14141f588a3153a 0x177427c87bf0ab6) (w 0x6fc12e82b90fa6 0x2b3407582b111b6 0x69411a857f04a6 0xb5a1f5c0a3114a)))) (q (q (q (w 0x223c0f883a514ae 0x22940d783d50b66 0x7c6171857f046a 0xb5e3df88a30a09) (w 0x15dc5128363155d 0x156c16b85f709ea 0x15fc11a83e90b3a 0x1c077873685af)) (q (w 0x8cc15c80ad14ae 0x21fc16b89230bba 0x2b34201838703e2 0xfac45281af034a) (w 0x1f7c35386970e0a 0x15fc3ea86910fba 0x1caa0f8c0a3001e 0x1d1a119c743015a))) (q (q (w 0x21fc11982d79456 0x1a9c38283eb03e2 0x1a443ef86970fba 0x20b445281af0faa) (w 0x7c63b881c70146 0x1cd43dc817315c9 0xb7c3e6887f0956 0x6bc46d81bf04ba)) (q (w 0xb2c2bf88a504a6 0x8d400783d501d6 0xf0c18c83548467 0xb143c987ff0633) (w 0x93c36581bb067e 0x21fc074804d035e 0x1ef426882350806 0x12ec0568367159a)))))))) (q (q (q (q (q (q (q (w 0x1f2c3a484450982 0x3c1ea85b304e2 0x21fc22243eb8146 0x20242fb851a8957) (w 0x9540d784ab04e2 0x3c15a83eb0ff2 0x9c611a82e30146 0x1ed4232816d1475)) (q (w 0x1eb215ac3d50e92 0x202435282d914ae 0x15fc45288eb035e 0x2b341198271056a) (w 0xb8c051800f046a 0xad60b18a3a84e3 0x71c0f882710ee1 0xadc0728444838f))) (q (q (w 0xa843a841f18ebe 0x8d42bf82530562 0x7144c9829084e3 0x15fc51c891f086e) (w 0xcac3ac41c5914a 0x1cdc056871e856f 0x9c415b81c50656 0x12d40f888a5035e)) (q (w 0x3ea0e2c0a30942 0x6fc0e081dd0236 0x1c143e982b904ba 0x21fc19587d50d2e) (w 0x93c3e885650356 0x8d420182a110be 0x177208dc9d10f92 0x1f5415c86970e0a)))) (q (q (q (w 0x1e1c0df859f04ba 0x94c07582a111b6 0x18d445241f1846a 0x1cec586825c856f) (w 0x16ec3e984710572 0xfae13b82350b3e 0x21ac05689cf0e75 0x1f8438282b707d6)) (q (w 0x7c43ea86910d2e 0x7143e1857f04a6 0x1b520e2c0a3046a 0x1d3c4f085fd059a) (w 0xfae25084b50eda 0xe9c2c8802f08ed 0x1840458957012a 0x1a9c571870f045a))) (q (q (w 0x134443874f0fbe 0x63443f80e50faa 0x246c3b386070eda 0x262017c3eb031a) (w 0x752255c1950bfa 0x130610281d583ce 0x20ac2dd85b704d2 0x146e2cf84630fa6)) (q (w 0x10ec29c88470b29 0x146c3ba85f91492 0x1db41d786f90e0a 0x4941f5802f0956) (w 0x1d94051840307d2 0x66c588887e805f 0x5643a743eb886e 0x1db423280e51476))))) (q (q (q (q (w 0x1ce403e823107d6 0x7143b98765005e 0x2d5a017c0a307aa 0x11144b8887f037e) (w 0x28c3e582cb0f0a 0x1a143c441c5846a 0x1c8a118c1250542 0xfae39d80ad10fe)) (q (w 0x8c41f58af511ad 0x15fc4528253035e 0x1dc40518235038a 0xbe00781c7005e) (w 0xb7414f88db06b9 0x28ac2328820838b 0x156c36841c787aa 0xa2446a435d873a))) (q (q (w 0x1be450e43eb8b3e 0x1a0c34584970d7e 0x111623889331292 0x86a28dc0c7056d) (w 0x1d6410dc17308c6 0xf5444783a50e3e 0x177c221835c874b 0x5040a28923138a)) (q (w 0x18b43ee870505ce 0x1a6434886970cba 0x13e44a487d502b6 0xe9439987bf12be) (w 0x7f40df825d0572 0xac40d2827711b6 0x2b3407588a504a6 0x146c2bf82350806)))) (q (q (q (w 0x3ea0fec5d7001e 0x9740e2820b106a 0x15fc11a88db037e 0x2fc20181c5849a) (w 0xe1c20c87528563 0x295c15c821b0eb2 0xc4441880fb0eb6 0x15fc1ea8403111e)) (q (w 0x20c039421b834a 0xd7c23a86190cee 0x110c103839d06e6 0x5040a283f10bbe) (w 0x18b440f87050202 0x1a6434886970c26 0x12d40ad89490faa 0x1cbc3ae808387aa))) (q (q (w 0x3ec0148a570572 0x844123821b1062 0x7f405f80d10562 0x146c092802f0806) (w 0x1acc11941fd8dae 0x71605f81c48437 0x14e41c385ff0b29 0x4e44a442338f2e)) (q (w 0x1d8c1398089010e 0x73c3dc8861045e 0xc0429c838706ae 0x13cc20c88630f2e) (w 0x1f040d283d50806 0x70401a802d05b2 0x6ac41880fb14ae 0x100c0e28211048e)))))) (q (q (q (q (q (w 0x86c06880bf0afe 0xb8c017851b03fa 0x25bc49140878dae 0x15dc2ce875d096a) (w 0x8d42bf8acd09ea 0x22620180fb0142 0x2c086839d112d 0x5040a283f10bbe)) (q (w 0x18b440f87050202 0x1a6434886970c26 0x25243ea846f08be 0x1d7425a815b0106) (w 0xe9439780890052 0x3c1ea82b9053e 0xadc2bf823511d6 0x1eb2005c02f0dae))) (q (q (w 0x974041c1bf1142 0x94c0d7800b14ae 0x15fc11a8acd114a 0x7414f400b8dae) (w 0xfac3a3401d84b6 0x226c3e2808987aa 0x24e400e825d037e 0x26c59480db0caa)) (q (w 0xbc20183e90016 0x2e04386d7046a 0x1e5c2e085391165 0x8d427a84190aee) (w 0x1c05087c10afe 0xf5412e829105b2 0x8d44758253159a 0x15fc45281af034a)))) (q (q (q (w 0x15fc1298acd0106 0x20e45281af046a 0x73c29c84190f2d 0x9b416c88610f82) (w 0x20c52b81c1005a 0x229412988eb034a 0x15fc11a83d5159a 0x36c00e80fa8107)) (q (w 0x1a050c09b12da 0x97405081398caa 0x8ca050c09b046a 0x1d343e6847111fe) (w 0x133433d843a8283 0x100c39e82c50e8a 0x6961ea83e9088a 0x242c35f84f11435))) (q (q (w 0x7f624b868307ce 0x118c51d821b87de 0xfa438e874302e6 0x2522117c3d50806) (w 0x8bc238893303fa 0x7440f681dd117a 0xfa40d28539070e 0x69613b83d50806)) (q (w 0x1efc232867b0f6d 0x7f61ea82c511fe 0x28ec0ee88bd0435 0x7443db81ed08ca) (w 0x7f43ca8539070e 0x694597807102ca 0x24e400b813d0282 0x93444d80070196))))) (q (q (q (q (w 0x26c2bf823507aa 0x28412d81bf0376 0x2c01782e30106 0xfa420186d7010e) (w 0x2c041809b0272 0xbc17186d7010e 0xc07480da80e3 0x20c03880a18136)) (q (w 0x1b5c171802f07d2 0x46a005c00b010e 0x2692038c2cb096a 0x8d43fc825d0572) (w 0x46e12b825c810f 0x1c1404382510356 0x1f2c25a87d50d2e 0x2fc00381c112e2))) (q (q (w 0x8d4195875f00e2 0x1e1400782a10fa2 0x12d40f84071801e 0x8d412982710462) (w 0x20c407d40878afe 0x100c3c1825714ae 0x100c0e282110356 0x21c06880bf018e)) (q (w 0x22da038c00b00e2 0x1a443bf881f070e 0x12d44a487d508ca 0x20c0d7832b0ea2) (w 0x15fc1ea8acd114a 0x23c446140838e76 0xe1c204877f0652 0x1de43ef86a90a72)))) (q (q (q (w 0x24cc47f8683103e 0x6fc44d878708e2 0x5c011801d04ba 0x1c8c07d80db0caa) (w 0x20c594809b0142 0xf5420183e90e76 0x7636b857f046a 0x23ac46b82571429)) (q (w 0x20e2bf8235152a 0x26c050830f0271 0x1b5c1f4801d0106 0x1dc4017800b00e2) (w 0x77445e82da8017 0xbe0ba8b06803b 0x1d7c038c4a30569 0xf545ad88be8107))) (q (q (w 0x248447781dc810f 0x744104889b14e2 0x16429b80bf839a 0x64417b40db8362) (w 0x31c46d824e8273 0x13bc26784e68283 0x172c1b083630702 0x6c405f41a58d36)) (q (w 0x7162f588b2817f 0x94c12782371081 0x7f60ae8a3a83e3 0xd9a10dc5f70c35) (w 0x7f2117c47b090e 0x27941f641fd8946 0x85610a8adc8463 0x8ce3d984370b2d))))))) (q (q (q (q (q (q (w 0x1f1a126c1950131 0x10ea138c7b315ee 0x10e440d42738a72 0x1a4440f8b188523) (w 0xc1c1ea857305e2 0x90428242b189e6 0x207c3ee867307e2 0x394447875c8483)) (q (w 0x37400342b587aa 0xb1615a87c6856f 0xb14165c1270015 0x63c19942db8be2) (w 0xd6c1d0833e85cf 0xcd453142f186b2 0xb6c3e243118962 0x293443242db8dae))) (q (q (w 0x1d1421b818f110e 0x8fc05180b503ea 0xcce12f800a83eb 0x14dc0d9831f0a2d) (w 0xf54072808286af 0x20e12f873108c6 0x1f221aec1750775 0xb6c3da800b0106)) (q (w 0x22b43ea4083801e 0xe7623184a1116a 0xf541d2c0710eb9 0xb6c07287b308c6) (w 0xf9e2518a908777 0xb2a1cec2850739 0x81c42842cb8776 0x19dc0a285df0726)))) (q (q (q (w 0xa0413c846108ae 0x58c15f862d0e0a 0x1a6434b809700e2 0xf5407287d50ec2) (w 0x201c3e742798942 0x43e1ea810e8777 0x1edc00582790f99 0xb2c47182cb05b6)) (q (w 0xccc39940838106 0x254a041c2cb0106 0x1e0a13ccb470502 0x1ecc04186d70bfa) (w 0xb6e146894c8597 0x1e0a1f5c6c90a85 0x8b44e040838106 0xecc02687470e32))) (q (q (w 0x1c05a815102c2 0x252451d880f0eba 0xf5407280e901be 0x1cbc3e384a108c6) (w 0x1b5c04185f30016 0x252220cc7c50596 0x118c3e384438942 0x10643e284458162)) (q (w 0x2c36b80830be6 0x16d428040838596 0x13cc18382b1010e 0xf542b986910fba) (w 0x118c1ea80708597 0x115e0c0894e8833 0x2322230c2cb0ef1 0xb14397446f8a6a))))) (q (q (q (q (w 0xb2c00542c58f06 0x63c44388648597 0x10dc07482cb0e7a 0x186c05a81f50e5e) (w 0x20c36b800b08de 0x207c27989ac88eb 0x11ee1ea830707e2 0x1d12243c6250db1)) (q (w 0x11bc23d868105ce 0x186c3c8843715ee 0x1b5c00584750e5e 0x97c3e282c50106) (w 0x4d2162c7830016 0x20644c142e78232 0x125c2a781bb0faa 0xb842f285e304ba))) (q (q (w 0x29b223ac56b0aca 0xb2c3c687250832 0x1c7c23a873488f7 0x16543ff8419073a) (w 0xd0429c881b0522 0x20c005800f08f6 0x1b5c23787bb0dae 0xa44230439d8106)) (q (w 0x2c1ce87230f02 0x20c36b846f058a 0xb141998782858b 0xa545af42c58f8a) (w 0x88417e4333831a 0x1e42169c33305a6 0x6fc50443338522 0x15944b88b2311fa)))) (q (q (q (w 0x2824537439d8ad6 0x89c11082c90c72 0x10661ce85948593 0x20c16583330e5d) (w 0xb2c3c843338dae 0xb2c30d87b28597 0x256a165c6d70106 0x10ec2228461873a)) (q (w 0xb14041840307d2 0xb2c26880fd0dae 0x111223ac00b0666 0x1064222447b8bae) (w 0xccc16584750a72 0x1b5c16280830016 0xcce05c87448597 0x1f3c348881f1336))) (q (q (w 0x115c3c7875b0946 0xf54237872d0522 0x1cb4148878e888b 0x12ac4ae874488af) (w 0x11bc3d8845703ea 0x20c36b82c50596 0x14d43dd41f58016 0x10ec237833288eb)) (q (w 0xd0449284750b36 0x167c268840307d2 0x11d4237845688eb 0x1b5c16280830016) (w 0xb2222bc1f50596 0x11141138221117a 0x115c162800b0f82 0x20c36b81f50596)))))) (q (q (q (q (q (w 0x7d636b808308de 0xf5425582db0e89 0xb14041846f0f62 0x2c0fa82cb0dae) (w 0x1ec430d878e85b7 0x1d145ad899a888b 0xf543d887c1111a 0x11bc222445788de)) (q (w 0x20c00582db08ae 0xb6e16586d7058a 0x166c29a84610f81 0x15ec1ce87c0888b) (w 0x111421d85390b2a 0x3f416d84d108f6 0x100c1f482cb03ea 0x1b5c16280830016))) (q (q (w 0x63416940838f8a 0xe5410389da83eb 0x18b438281450bbe 0x1f541b686990d2e) (w 0x12841ea867700e2 0xa0415f81631362 0x91404b4071812e 0x6041988116840f)) (q (w 0x20c2fb87b2822f 0x2a7c39742818dae 0x1e0c005828100e2 0x1c604186d70bf2) (w 0x1c4140c5b311c9 0x2c12f86d70106 0x1b5c04185f90f06 0x15e4119872e80e3)))) (q (q (q (w 0xb1623787ba8467 0x15e43d983870f21 0x1cbc54e87908597 0x1f7411842d38af2) (w 0xac4348859d103e 0x13cc18383d50ae6 0x9042ce82308563 0x165a118c81f0fba)) (q (w 0x128c54f42418876 0x15e415882c485b7 0x20c36b800b0663 0xb4c36b436d80e2) (w 0x2c12f836d0106 0xcce19987808107 0x8c627983070461 0x1a44118846f0665))) (q (q (w 0xf5419787cf0c0a 0x2a1b6c4a10af2 0xeea1c3c0710562 0xccc5898693092e) (w 0x2c1ea83870f82 0xdb42ca853500e2 0x100c1f483410482 0x1c411984d10af2)) (q (w 0x2ce440b42418016 0x1a4c38884a3103e 0x5440cb875308ca 0x2e424481170e7a) (w 0x165c29c843b0ef2 0x8cc26882410b2a 0x15e41ea840307d2 0x165a119c0710016))))) (q (q (q (w 0x1344120c59504e6 0xfa4201857901fa 0x2254272821484e7 0x16a44ad82e90bca) (w 0x85630d85790f2e 0xb12199c46f0eb5 0xf5420286910462 0xcca118c32f0af2)) (q (w 0x12d441e85790562 0x9cc12082cb0462 0x1c411980fd0016 0x8c61f484030af2) (w 0x1654139c2b11045 0x186c2c682310ef2 0x8cc07e800b0482 0x1c41f484030af2))) (q (q (w 0x165c27084888463 0x2c4a10ac579042a 0x1f0422282e909c2 0xac42bc85950a6a) (w 0x100c07e8241042a 0x1de210ac57907d2 0x8c42ca821504e6 0x100c1f482410c36)) (w 0x8cc07e85790b1a 0x38c00b00e2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222652312633348),(5,57180443811892),(7,66527433515093),(8,207263780978761),(10,96768164470917),(14,77075957791451526288629917),(15,125357748953229),(23,12986944727637813633041),(24,113263121064079),(52,10201538613),(53,1067447680156934276),(55,5801001902343641559859667077931025),(56,9335173954784692183104),(58,53198639737299335484866695),(62,810733705034899477),(65,57180443811905),(67,454914145738465353),(68,47152793000963047921557524),(72,7674638256168252850309),(73,12986944721041146249247),(75,4685909879624235917343),(76,140750441676957),(80,116558702747783),(84,58337607546884679980523675),(87,83568588398613),(91,9408979010355333554348),(92,140750441652377),(95,1139538264442970248),(109,1139536613296480409),(112,14429659268),(117,139100368904340),(135,3726665691837676298313),(137,139104932864215),(138,10000318596),(139,1153060605781074073),(141,106114818867366),(147,10201079861),(150,837758051981418645),(156,7121298999746992775313),(160,815247201072816281),(161,16711983320),(167,16980025497),(210,348491351847975831161863326501266834243737),(212,881501563393400308432514744324),(218,99517413433477),(222,139103590424757),(226,1148557009912398005),(227,38386973832974677137661972),(233,139101174472881),(234,32945590042491546430193692),(239,109960827248721),(240,116556621946973),(241,13134550210374361653293),(245,1603338648727093284),(247,77380587606836832189685934),(248,1098981675319541908),(250,1153061705292685465),(254,3579082729299630088217),(255,1121515609998917656),(256,1612345847780466735),(259,4685909879623765975061),(264,136901815607460),(265,1148557008301465753),(267,1958031),(269,139104932864201),(277,106115355779217),(279,123709890871453),(288,77380440032886443281645720),(291,15369470133),(293,29319808824936074953621524),(294,140752589430941),(295,103366241058964),(299,12953575596),(309,2324523968508660645906),(312,1121530457902530656),(316,479138676370702096881948043677055016411168),(320,141304224751742),(328,140754200109209),(329,125907034923189),(330,106115557081245),(334,76473561164703735578198173),(335,12819202207),(338,13209192872247869095942),(346,5645275712433114751041),(347,87421443162244),(355,106115691282591),(356,1148555360644636849),(357,139104931807304),(360,1612349146718314566),(361,139104931610648),(363,106391228082248849583415361),(364,17114325164),(365,84119149862999),(370,38388006895679902000398401),(371,66499000473372251483439244),(372,140204712665248),(376,70125667494969168989585542),(386,107599010100150317097787465),(388,1031434828539928712),(389,99135754586070623149162501),(390,10201538625),(391,12953559221),(392,4685968447862418890831),(394,9335025395928628043977),(396,68010047270111171421732997),(402,8560320698775009263749),(405,1302660),(408,633901773859152296946715664437),(411,98966248038465),(417,9371954918371362455710),(427,129757741654149),(430,831925025839625061987854589985),(431,224306412503116),(443,1837528577726980174),(445,129661279064764051601522700),(446,9445872495206566863053),(449,1153060606586691772),(453,71637267518359673010102420),(455,1612345847780614223),(460,68629144009654251201440942259461283910),(463,77380439978843247753101464),(466,5829608027039447269441),(471,235851553103957),(487,123159329702032),(488,8412688192242479177875),(492,841829755485587614731245502468),(499,12986944727638753157151),(501,4021840609816753848364),(505,63140865368410444705342629295335899156),(508,990910679573102740),(512,77380587570808037050065044),(522,968391031363379333),(524,1153061709051396289),(530,12987070831177568362525),(544,38388006945224996063715360),(545,4685909894469455093780),(548,126941712488478997090025498),(558,1711436585126027349),(564,4686035992510108016671),(566,15385147574503101579341),(567,17181909221),(571,127555161342085),(579,972865490711019652),(580,140754468479136),(597,136904298733725),(598,12080586817),(601,53199193144132843315757192),(603,98966247743509),(604,1139534415481462938),(608,274855634311405921422960656412),(620,1153060608667254963),(625,76473782561664169179316385),(629,864790092622233625),(641,140204713124072),(643,954848886466486293),(645,5192923331761572835453108523466949),(647,4949484888639168088682494141178004),(649,76473561146694288360972484),(651,1062977070777794724),(654,77380661294731738014687439),(657,38388006954236043810496585),(658,14020088505352482988085),(659,864795044384989340),(665,1153058409174278345),(674,4575283472122610548780),(678,1135037413796184200),(682,104465551212676),(687,1148555359906676908),(689,1927607717301207090),(691,124806717800596),(697,188022327492681),(707,8449622216635707965641),(721,1711436585125773371),(723,1720444882952626235),(734,1153061705292841120),(744,1153060608667254972),(746,1540284404713701407),(748,1720444884831969359),(768,99516339626118),(769,218254266122244),(772,224851335888900),(773,147890354372684),(774,1878051627853185044),(775,1711437685778645084),(776,8117526769666905809044),(777,3547417),(778,391859901523591188),(779,881516070650823149021578166292),(780,3350799),(781,140754200305865),(783,3514649),(784,1153027619291390109),(785,990909029500002437),(786,972865490711109768),(787,3547421),(788,136904567349449),(789,75263823598275124474265800),(790,3547423),(791,3252517),(793,3252519),(795,3350823),(796,9408965514403885097150),(797,15385147564608570695757),(798,222105241501740),(799,224854020571180),(800,3350833),(801,216060075294796),(802,14020088513049668321325),(803,136903760969752),(804,1253462),(805,8301994206003068993669),(806,8301994210403799998597),(807,3252537),(809,1711436584052023325),(810,136901815607429),(811,7969952794534355206277),(812,117110136406169),(813,1139534415213011140),(815,2990405),(816,12544920962996204355604),(817,3318097),(819,257520848090832965900827885576),(820,3481929),(821,3514697),(822,222657145061452),(823,126035018123768025208995866),(824,217709342736460),(826,140199679353004),(827,38386973832971928358617119),(828,66526762426441),(830,3320778767723590647824),(831,9335065929974877429893),(832,4612077878329112698909),(835,3449173),(837,3514709),(839,77380587633871627382128813),(843,3514711),(845,77380587633871626778149068),(846,633901773675283912484691009733),(847,59155595265130047685563758155202838564),(848,76472380379406792505098386),(849,7969808679346279424133),(850,9408969986663605567636),(854,3514721),(855,125906229338259),(858,126034501659974905484714052),(859,3449189),(860,3481957),(862,15237582613719651262526),(863,3383655),(865,54708505568571484302647369),(866,3481959),(869,9408690755789120635016),(871,1765480330611507246),(873,106115557105821),(875,136346421878869),(876,10268852356),(877,117110136520837),(878,134152566505605),(881,4612231011163079073852),(882,9335065929974743187604),(883,24093073512),(886,139100368830597),(887,8412670170691841892436),(889,15385147558010427047996),(890,117112149426308),(894,3137889),(895,66498890031610683836121220),(897,572023679639806025),(912,6678405983748827086872),(945,1144031963700273247),(965,9445881501854723211423),(979,7895931627206777421888),(999,1540282755446358089),(1000,103366241001605),(1001,1720444885033271358),(1002,188022797295701),(1003,1878069770868924493),(1004,1711437685778645052),(1005,77077323026176458423279776),(1006,3416421),(1007,3383639),(1008,3416445),(1009,14056855885013754445856),(1010,37783433354953239219109920),(1011,37783433323428041827393568),(1012,544759509646406076895413289100),(1013,1148557009912430812),(1014,9445881522748330311893),(1015,12544348973408069525524),(1016,3383679),(1017,38388006873161902521286687),(1018,87421443260548),(1019,107598235323386772274618404),(1021,1153060605781082271),(1022,391859901724917780),(1023,977347096280104984),(1024,25703686248),(1025,9408979022452780179644),(1026,1153027620096704657),(1029,9408979022453115945148),(1030,1148522920487919764),(1032,1724931989905735712),(1033,77077323035185857238147232),(1034,12013584516),(1037,140754200232137),(1038,107598235323379625314820132),(1039,3416405),(1042,8006751703236677795904),(1043,29319845709414273399390228),(1044,29319919527919614859722784),(1045,1720444885033402462),(1047,14094852773213029253207),(1051,8006598580850152505374),(1052,1720444885033402430),(1053,9445881522748867313852),(1057,689132662241525788),(1058,12953534641),(1060,136905573990601),(1061,139104663568468),(1062,139104663273524),(1063,84122639433780),(1064,3320765255823988736044),(1065,1098981675319402643),(1066,1098995419684708499),(1067,9445872513898734166197),(1068,9445872513898734067869),(1069,140754200223957),(1070,9335025395928627650708),(1072,105015844151461),(1074,10268754052),(1075,108202698219667890320228356),(1076,7822144650911939199040),(1079,3449209),(1080,139103321989279),(1081,314474553005963631645853958188),(1082,1148557007496159389),(1083,1724948482110332959),(1084,22885113960),(1085,1044941228570157192),(1087,1253508),(1088,4686036011203080978492),(1089,14020097521897922011165),(1090,1540300897656692809),(1092,136904768659657),(1093,711652310518341665),(1094,140202833617053),(1096,257520848017045989606123896840),(1097,257520848090832965900962103304),(1100,130307698565256),(1101,139100905971886),(1102,37783433305411993916112928),(1103,37783433305410893599178784),(1106,136901345706132),(1107,12618144956902162448454),(1108,1044931881580241029),(1109,38387896215219308503482400),(1111,139100368904339),(1112,139100368904325),(1113,140754200363189),(1114,1711437685778513980),(1116,29319919496391666742583325),(1117,1544788004811014176),(1118,140204578291884),(1119,12544240884268099321929),(1120,810733700538114069),(1122,3121493),(1123,114860497212360430753120276),(1125,8412616116498780954676),(1126,14020088513049064480837),(1127,134153036538020),(1128,66497856896837421320347788),(1129,257520848017045989605989679112),(1131,106115557138606),(1132,1098984424098472084),(1133,103915996954781),(1135,1711436584052219964),(1136,257520848017045989606124191776),(1137,141304358969468),(1138,141303955308668),(1139,85767611424789),(1140,1098981675319574661),(1141,1098977826827509908),(1142,139104932921537),(1144,864776896871931929),(1145,27808430166941764950327304),(1148,12986944728738130296861),(1149,12987070831177568067609),(1151,414379000178745364),(1152,1153061709319880894),(1153,4560965193735700483404734173709575926138847236),(1154,66497856775239681491239059),(1155,3579091736498750930976),(1156,1126034062429560979),(1158,136904768676053),(1159,136904768659609),(1160,9335025395928627650713),(1161,37783433305411991298629661),(1162,12986944723789992796192),(1163,53199193175658590463164552),(1166,136904768684213),(1168,124807187701924),(1169,14093884496542821785631),(1171,1819524072808636460),(1172,1860047126223577158),(1173,140754200232117),(1174,954848893111279748),(1175,1121530462735098049),(1176,139103321989265),(1178,140754200305877),(1179,136904298897601),(1180,117658348617861),(1181,16443228326),(1182,1121520016703365301),(1183,3121509),(1184,102762421323924269040902169),(1185,1013430327178879174),(1186,14429503620),(1187,1148555359034204353),(1188,423388948346871828),(1189,38388006841633956014825492),(1192,7969898751339095335045),(1193,4685972943763988234284),(1194,73752444805181622010978437),(1195,1153027619291398301),(1196,77380587521266241387438240),(1197,1148554810553467073),(1198,4612077878329112502292),(1200,1153027620096696465),(1202,544992735825420361),(1206,99516071190662),(1208,140200686010534),(1209,4686036011203080994878),(1211,103366240837765),(1212,38388007003775639040278559),(1213,14362935367),(1214,1031423832416747653),(1216,1153061709319389359),(1219,54708505568571483967103049),(1220,38388006850642804872568861),(1221,14130498728526183006240),(1222,7969898772232433369169),(1223,1612344197774909478),(1224,1153061709319479477),(1227,3579051200253008257049),(1228,139101174472878),(1230,1032498818955718821412696924228),(1231,73752444949314401467441285),(1232,314474552120375782775898505247),(1233,14093884498192089227295),(1235,130307430383781),(1236,1153061709319749822),(1237,12986944727088862855199),(1239,38388006895683750760792096),(1241,136353871233054),(1242,12987079838376621506589),(1243,15385039471619370270793),(1244,15090976931201232814084),(1246,9445872510600199241915),(1247,9408979025203169960124),(1248,62870636594536924620849285),(1249,140204712902849),(1250,1720444882952609823),(1251,118210385412126),(1252,12987070831176964505632),(1253,1761412),(1254,1153061709319749791),(1256,139101174407316),(1257,1603340847951945796),(1258,14610258205025279508553),(1259,139101174407332),(1262,141295700901952),(1263,134702322122836),(1265,9003002018100078477460),(1267,99135754568056224505602065),(1268,117110136283270),(1269,4021840617514677665836),(1271,117110941851805),(1272,37783433336941040001228877),(1273,604183655912936430039030988932),(1274,139101174407341),(1275,9372080983420290474079),(1276,38388006895683750760775712),(1277,38388006895682649101434911),(1278,1783495277937418316),(1279,38386973864499874327928857),(1280,1121517267924459668),(1281,1148557009912430780),(1282,12987070831177568526368),(1285,29319919527918515347783700),(1286,1153061709118423246),(1287,38387896273767753061204000),(1288,959366238379032733),(1289,37782769240641937435402317),(1290,12752142511),(1291,1148538315999994054),(1292,12544240884268098854917),(1295,4464580493531446640672),(1296,4464580493531580956704),(1297,131405062922374),(1298,119861130461395),(1299,1153058408234393753),(1300,139100368904345),(1302,1540298698834763849),(1303,1148554810553540824),(1304,9187451443338951557268),(1306,7969898762884168753285),(1307,25233924169),(1308,139104932864153),(1309,3579091739247999860768),(1310,4686035998005518393373),(1311,37783396443450693290033181),(1312,37782510954696409440813088),(1313,37782510954692559136620573),(1314,140204713033921),(1316,139104932790465),(1317,36573843403010710727557149),(1318,972865490711117959),(1319,959370086871089300),(1320,14020088513049668362285),(1321,12986944724889504325663),(1322,52896666541324006669254792),(1323,12752167047),(1324,10330505461644010881041),(1325,8191327264458146988164),(1326,1139547609352544449),(1327,4575283472122610548773),(1328,10330415389651731947528),(1329,4058752124459726594118),(1330,9445602263833949479057),(1334,109961431023646),(1337,9445872506202488479932),(1338,999917878962176135),(1339,12544240884268099248148),(1340,3579091739248268337184),(1341,9003002018649834406021),(1342,9187469459386929922181),(1343,12986944727638283100185),(1344,12544222866020157857817),(1345,3579082729299630088221),(1347,77380587633871626241056925),(1348,1031441426146336915),(1349,9335178530960543547549),(1350,84122438541444),(1351,1121499673456427141),(1353,12986944728738600050713),(1354,1121499673456427156),(1355,130307430326444),(1356,1121518367436087431),(1357,16711852233),(1358,136905573867673),(1359,1253406),(1360,1130525566757953671),(1362,8449599696438547783828),(1363,25233924197),(1364,9003002018649833898131),(1365,9445872510601273245907),(1366,999919528296767623),(1368,38387453493361538668937248),(1369,12986944727638752878617),(1373,206716307021897),(1374,1148557008301646017),(1375,1612380482799681606),(1376,140204713124056),(1377,140754200207513),(1378,126035018141776923609833493),(1379,9335065929974743187652),(1381,125906229428372),(1382,15369412756),(1384,139104932921560),(1385,13209192872247667769350),(1386,38388006954232195318456352),(1387,711647912471830561),(1388,15385147560759206117436),(1389,1153061709319880876),(1391,14020088513049064284205),(1392,959377232287178900),(1393,12986944728737324982289),(1395,4612122919274128515104),(1396,454915245249994790),(1397,37783433305411992103944221),(1398,1031423832416788613),(1399,6493907013966452818001),(1400,1148554810553540809),(1402,12953469103),(1403,1148554810553540761),(1405,1044940128655818916),(1408,846776246755074181),(1409,1148554810553598177),(1410,14093884498193632993367),(1413,9445746396616225054880),(1414,106115557138599),(1415,1031441976707850393),(1416,972865490711117957),(1419,1837521980522930254),(1424,1126034062563754162),(1425,1153061709118423233),(1426,1153061705292882080),(1427,188022327418899),(1429,13208364209916433064009),(1432,127554355929223),(1433,14295670917),(1434,194070111248454),(1435,711654512695975969),(1436,109957673000977),(1437,8264880003536931782708),(1439,1540281106178916383),(1441,123709689569425),(1442,77380587633871626241147053),(1443,1585320401457225760),(1446,136353871233048),(1449,1144031963364728927),(1454,869283249036984348),(1456,85772174868508),(1462,84122438541446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722615,get4 s2722615 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722615 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26a210ac20b03dd 0x8c62d485e3075a 0x1e0c038852911d9 0x8ce11082f880e3) (w 0x1eca139c845039d 0x1f0a109c7c70426 0x22e43d942b180e2 0x122405c819b0e8e)) (q (w 0x1d7406d84b50ee2 0x45c1ea87910f76 0x124c2258b22822f 0x134441d88030712) (w 0x84c2d481f50b02 0x1cbc08b87c70f76 0x1b4481411787d2 0x2d1c09f838d162e))) (q (q (w 0x207c35389ab09ae 0x1f7c0b083670c5a 0x42c08e86990d22 0x211409b87d50e32) (w 0x7442e2854700c2 0x6cc1ab80c5004e 0x37c0038009063e 0x1d7445c8747031a)) (q (w 0x12843b880e901ca 0x1eec3d9805901b6 0x17ec4ee87910e5e 0x3c294852b022e) (w 0x262d983d50562 0x9ca036c0710dad 0x14a4085c059037e 0x1e4c398829700da)))) (q (q (q (w 0x1b603880091332 0xa5c4cc810b0f21 0x24397800f0a52 0x14bc007400980da) (w 0x95a004c0090562 0x98c3b8406d93ea 0x16e016805a80e3 0x91c085c52b0f75)) (q (w 0x241588071001e 0x45e2328a0a8013 0xb408ec81504b9 0x95c0df8477039e) (w 0x2664422800f0a52 0xac40048297054e 0x4fe18b85128013 0x1e0a0fac52b0f01))) (q (q (w 0x5943a140098012 0x1cbc21c85968427 0x156448042738f22 0xac64a8887e852f) (w 0xa5a162c3810d35 0x9b415942978462 0xb1616285ca862f 0x2bb2199c579137d)) (q (w 0x104c33f436d846a 0xe261ed8b3e870f 0x721c6c4170c55 0x17cc20c401d91b6) (w 0xe760b18676872b 0x92a05bc1d7016d 0x5ec05441d787b6 0x1be0aa806e8153))))) (q (q (q (q (w 0xffc28881f3152d 0x94c2b785d30aea 0x3541278585091e 0x17dc49a424b855e) (w 0xeee2968b2a875b 0xb4a0e3c1c70e79 0x14a4041441981fa 0x112e12f8008888b)) (q (w 0x15e422bc5f70b29 0x112e225877088c3 0x11d62bc8a9d0e5d 0x1662169c44b05a5) (w 0x7143e3444b8ffe 0x289223dc009088a 0xa742bb854b06c6 0x218410584550b5a))) (q (q (w 0x70452b81cf1416 0x1c0d584f5008e 0xabc45788cf048e 0xf5420183e91162) (w 0x1d1a14ec2350af2 0x12841ea829d022e 0x166208bc00902e6 0x45c165429d8876)) (q (w 0xfa407e847b053a 0x111423085790806 0x2a7439a41178012 0x28a40e3429d8f2e) (w 0x112c14e84750e4a 0x11140e28579022e 0x140a08bc2d30012 0x71e00487c7088a)))) (q (q (q (w 0xfc41a28a53153d 0x1a443ef881f0d4e 0xf543d984a10f9e 0x1114568843b0012) (w 0x241f483410806 0x24222857908ae 0x45c0e380090106 0x16ac23c81a48107)) (q (w 0x20e04187c2822f 0x6960b681730e39 0x101c3ef86a705ad 0xf5420187630f8e) (w 0x71e00480e51452 0x2a7214ec4b70105 0xcc2157c29d0af2 0x15e42ca84190a52))) (q (q (w 0x1d4a140c29d0502 0xa743c680e5040e 0xa0404182af0012 0x271413c85de840f) (w 0xafc0b180971356 0x1a9c38280e50eba 0x128445387df0d2e 0xa741ea832f0f66)) (q (w 0x1dc410382810012 0x239a103c29d1472 0x20c051872f01d6 0x71c3d94083840e) (w 0x111410381c50106 0x11142bc84570012 0x7c2041c7c30012 0x14ac3e040eb9136)))))) (q (q (q (q (q (w 0x71e28f8404838b 0x772075c58501d5 0x81e2c2889b137a 0x20c13cc10b001d) (w 0x20c25680088503 0x6fc57d825c853b 0x145c2e385c9040e 0x91c15682350362)) (q (w 0x1cbc02c8790855f 0x14a400480bf04ca 0x3c297829d0502 0xf8c42e40098106) (w 0xb3c11840838182 0x8601083f8817f 0x160c2d4868f0fd9 0x184069813a8463))) (q (q (w 0x5345a1808c8503 0x85417f414d8232 0x7cc0dc421585f6 0xd9a14ec1cb08ee) (w 0x772165c47d0916 0x97c3bf420b8416 0xb5e130877a85a7 0x536030817d0299)) (q (w 0x24120bec0c1000d 0x109c55242ff8182 0xfe434e84008663 0xd16247858310ba) (w 0xd12190c32106cd 0xcc624784270662 0x2d1c26d89b513a9 0x10160668006868b)))) (q (q (q (w 0x17ec24440bd817a 0xc9e1938ac68833 0x21a2225c2610ed1 0xf841fb445784c2) (w 0x73a1fbc58308fa 0x15e0df81a100ae 0x11861e985610d3d 0x1e4a23ac1ab04a1)) (q (w 0xd9a23dc71b0082 0x6ec574447d8a8e 0x123c54341bb84ba 0xe141fc448b8b06) (w 0x16a42c187ed0d36 0x1dfc130876c8927 0xeec39244ad829e 0x133e13184ea899b))) (q (q (w 0x12042c18a7b064d 0xc562178314864f 0x120421580cf0925 0x45c1be836689c3) (w 0x160c215819b09de 0x66c58541178902 0x14bc3c844eb8856 0x2ccc061855489e3)) (q (w 0x94227cc23500da 0xa8c42b81b10ade 0x14162ac85e68a07 0xcc2288c09b01b1) (w 0xcc621389590262 0x45e24084eb022d 0xa8c23a854b14e5 0x160c240869b0ade))))) (q (q (q (q (w 0xdf42b68326884f 0xc9e2408583058a 0xc8423e8aab158d 0xa5a190c4810b06) (w 0x8c409883170a4e 0x4c624085831016 0x135c55981590e39 0x1c740b58708862f)) (q (w 0x2a2431186d886fb 0x101a23ac7530e3e 0x10bc00f447d87a6 0x2a2c2b6891107fe) (w 0x3240c6838b0276 0x7e154848f0b06 0x324217847d07f5 0xffe18d86108717))) (q (q (w 0x11f63a38159153d 0x2b8407486250809 0x1de4412840580b2 0x1d4c1c5873689d7) (w 0x144e311887e8717 0x10bc31180e90dfd 0xd6a28dc7910ee2 0xc6c21780590a6e)) (q (w 0x2a2431187f48a3f 0x19c00345478e7a 0x4ec09b82ff0152 0x151c06482a901c6) (w 0x147a033c5830716 0x123c269873d0766 0xefc1b340a988aa 0x10bc28f83c507ee)))) (q (q (q (w 0x4de39e870b0636 0xbfe07e80e508e9 0x134c1d9851f14d9 0xbfe0ac82ff08aa) (w 0x4ec388806110fd 0x4dc06482a907fe 0xbfc054806702c2 0x19e0a8800909d6)) (q (w 0x2a63b8884f1599 0x11544b285130f21 0x163c37486ad09ae 0x7e00f847c826f) (w 0xbfe0a8842f0809 0x19a1c5c16314d9 0x1ba43ef801f0d5a 0xe2c275858f0dbe))) (q (q (w 0x259409b815105fe 0x33c075401f8012 0x80c36740678e9e 0x3ae1dd898f0c86) (w 0x2da09bc9c30ea1 0x9843a78067046a 0x7c2518497026e 0x15c409f406781ca)) (q (w 0x7c0338b52816f 0x226a00fc72f0806 0x19e11a82ad0cea 0x4fe3b88263003d) (w 0xbfe0238051000d 0x1b40618a57000d 0x4fc599878313a2 0xc5200fc01f04ca))))))) (q (q (q (q (q (q (w 0xd641d08367016e 0x10bc02c851f07ee 0x1cbc05bc31b0b06 0x4fe294810b09e2) (w 0x36218ac52f0e49 0xabc038409d813a 0x42c278813f0636 0x28b200fc01f0a52)) (q (w 0x1fc43ef8923096a 0xc041e98ac6855f 0xecc24b83470f9e 0x66c21584ef09d2) (w 0x13ba18dc32f0902 0x124c27082c50262 0x12042c185a90bda 0x26641758a148263))) (q (q (w 0x7c3d943598aea 0x45c19387da8717 0x10ac24085fb0336 0x45e1c584030f06) (w 0xe2c08b84810a25 0xc9e37384cc822f 0x274208bc1170e5d 0x45c131877109f2)) (q (w 0xb8c25641178f06 0x7c08b872b003e 0x9840a78776877f 0x45c171842b0262) (w 0xcc41934131877e 0xa5c033854f0a4e 0x8c456d82d90d36 0x1cd42d485ed1016)))) (q (q (q (w 0xb8c2c181310e5a 0x19e1df8481022e 0x2a7c15782610a35 0x1cbc240858f0dbe) (w 0x42c1df811700ce 0x4c601f830a80cf 0x219a0a7c3dd080d 0x19a118c32f164e)) (q (w 0xbf2033c11704ca 0x14dc05b411783a6 0x1e0c2fd831a816f 0x1ba433587910fbe) (w 0x19c05b858f0dbe 0x2de130838b0e5e 0x4fc05b80090151 0x17ec28140a980ce))) (q (q (w 0x2a6054872e816f 0x98c3b681b11675 0x7e132801f0b66 0x160c3c180b70ee1) (w 0x2a4131801f0902 0x7e054826500ce 0x19e3ef86bf0461 0x2a601e803f0d4e)) (q (w 0x2de197889309b6 0xada09fc3ad0e61 0x2f408481d38092 0x7220bfc17f01c6) (w 0x6bc0a08223122e 0x506029818b00c2 0x15b425f841b0821 0x35c4be4223928e))))) (q (q (q (q (w 0xb7c1d485588463 0x15a42f285e10822 0x12fc2f88a2f0aca 0x14344d342af883a) (w 0x26441088a030666 0x104c208430b9166 0x15a4208431b87be 0x11ac146889c864f)) (q (w 0x17e1bc805e8663 0x47a199c3750a85 0x51c04f826f025e 0x7cc0968026825f) (w 0xd4400381d903f2 0x104453a854b069e 0x4bc2e785d10b02 0xf32013c09f028e))) (q (q (w 0xb121a7c36306ca 0x11e42d5834f0b0e 0xf9401384b886a3 0xd461f0835086eb) (w 0x12e21bcc7a11096 0xde400487ab028e 0x11e4274818709ce 0x15e429982c48717)) (q (w 0x16ac23c834f077f 0x13a40c384e70716 0x9943bd418788f2 0xe2e004801f0e4e) (w 0x1ca21a8c58306a1 0x13a21e2c77d04ca 0xf120a3c479028e 0x61c1c581470972)))) (q (q (q (w 0x11e427481890306 0x16ac42c8336828f 0xb8c27383c9033e 0x61e0a3847909d2) (w 0x139c2d5836306e9 0x159a19bc47909d2 0x2d142bb82b30a12 0xd8c2e785cb058a)) (q (w 0x9843b5438b8b56 0xfde004858507bb 0x4b408f82390715 0x173c5a2826f0566) (w 0xfdc22885ab06c6 0xe2e0c782e308f2 0xf76004829b07b9 0x2d141ee80db0565))) (q (q (w 0x114c2b485cf058a 0x61c0c783370716 0x13a42d5836305c6 0x61e23c84e7028e) (w 0x13a426883370f4d 0x98c3b542b388f2 0x1df43948857066f 0xe2e00484790b56)) (q (w 0x12e4273802709d1 0x61c159838b07ca 0x11e400485ab06c6 0x61e53a833a804f) (w 0xd8c1b281990799 0xace23c84e909ce 0x61c208438b804e 0xf120c3c36507ca)))))) (q (q (q (q (q (w 0x16042a543c58012 0x47c2e785d103b2 0x12e408fc09f025e 0xf340ce8193078a) (w 0xd8c1b280270716 0x11e427484e70b56 0x11bc2a54027828e 0x15e42e785cb03ee)) (q (w 0x16ac1b181870f56 0x7de013800908f2 0x7dc1df83750f55 0x139c27485ab06c6) (w 0x9e013800908f2 0x7de3bd801f0ef9 0x1dac229829b0259 0x16ac00f83e10dca))) (q (q (w 0x994393429b88f2 0x16ac42685cf0536 0xacc1a7819d03ee 0x11e427484e7028e) (w 0x1c9a0c3c027030e 0x27422941f784c6 0x160c1f086e514f6 0x64c0c3823f03ee)) (q (w 0x139c2d582b3069e 0x276013847909d2 0x1b94229826f0259 0x4b623c85ab07c2) (w 0x139c2c985350589 0x212c2e7812d0f42 0x11e427485ab013a 0x1da204ec027028e)))) (q (q (q (w 0x67c42b812d84c6 0x216426741878e4e 0x61e3938187032a 0x61c43480db0895) (w 0x16ac162853306f2 0xd440a384e909a2 0x11e4273809d0792 0x115c0c340db804e)) (q (w 0x21340a384e909a2 0xd4406d884b0b56 0x11e4273809d0792 0x185c3b74027804e) (w 0x65408f409d9196 0x17ec25c84190312 0x36e23c85ab06c6 0x173c2bc85830879))) (q (q (w 0x17ec2278027025e 0x66c06d84790b56 0x15a41ac85ce804f 0x1da4004876a823f) (w 0x1ca413187aa825f 0x240fb87a0828f 0x4be2c1812f028e 0x36c42b84e30af2)) (q (w 0x17ec08f84530336 0x9e01384790b56 0x73c0e4850d0371 0x24ec2e5805b023f) (w 0xbbc4cc81bf1272 0x215c01382a705d6 0x36c2fd85ab08f2 0x9e0cd819d0312))))) (q (q (q (q (w 0x8f408f804701f5 0x26640df825d1272 0x172c15382eb05de 0x86c09788570b9e) (w 0x16ac23c8857004e 0x66c0c480db0bf6 0x16e25d8b22804f 0x1f0a013c0270831)) (q (w 0xbe206dc3ad003e 0x36c3cf411f908a 0x4be07986a081b7 0x1b920c3c3390821) (w 0xf7c209838701b2 0x1eac1c389ca81b3 0x12f40798a5a8313 0xf7c20983870642))) (q (q (w 0x1ca40de83368327 0x9c2fd81890326 0x51a0c4c3ad01b6 0x36c3b583ad01b6) (w 0x1b41198206828f 0x17ec0a382a313ea 0xe0c213406d8902 0x3620a3c5fb0546)) (q (w 0x196c0a3824d01e6 0x1b62fd818900da 0x4bc089812d0f41 0x1b43cc8727049a) (w 0x47a036c5fb01b6 0x211206cc23b04b2 0x23ca06dc2f904ea 0x72401b8b2107a6)))) (q (q (q (w 0xbb412d854903e6 0x173c22a80db04ae 0x48424481510b9a 0x3640138871049a) (w 0x540fd411f8bf6 0x170c00ac007035a 0x51e13187c2825b 0x187440f87dd013a)) (q (w 0xdc00380510202 0x7cc14e81c90a52 0x174429e8549006f 0xbe412b825b025a) (w 0x44c08f85ad108a 0x934460848902a2 0xda04ec0f90bf6 0x12240a881130a7a))) (q (q (w 0x16042fd824d1182 0x95c176825b002a 0x36404e856501b6 0x93407981210912) (w 0x3e401388710bf6 0xeac1d48218802b 0x137c272841106ce 0xe041b34037890a)) (q (w 0x27620884e70742 0x1d9a06cc2630e1d 0x11ec06c804104c6 0x1ec2ab821881b3) (w 0x1ee01b809d097a 0x2762948477000d 0x1f0a06dc30713a5 0x187c374811f8b1e)))))))) (q (q (q (q (q (q (q (w 0x106c04e80d90202 0x97401b84d900f6 0xbbc4cc8359037e 0x3cc07c801505d6) (w 0x24c40a8812f1182 0x17ec12688710912 0x2af403683e9004e 0x1ea200ac72f0226)) (q (w 0x5600a806d0012 0x9e25e841b030d 0x5600a819b0831 0x1c3201bc40f0679) (w 0x15602a804f056e 0x1543a981d30e21 0x28fa02ac109149a 0x159c192406d82d6))) (q (q (w 0x15d4208407b836e 0x366007877c813b 0x9dc144884304a5 0xa0c04b412d847e) (w 0x4be59a8424812f 0xd9a0c3c8d703e1 0xa5a0c4c4c70986 0x107c27641938bd6)) (q (w 0x6761968346832b 0xe5c428419f871e 0x6de37183ee835b 0x6520dcc8011055) (w 0x186a0cac5f5097e 0x120c1fc41bd8bfa 0x8d446b8a94839f 0x7c6187824683a7)))) (q (q (q (w 0x73a0f9c5f310b5 0x66c40941cf8856 0x81e2ae840883f7 0x25c2119c1c10391) (w 0x293a019c2350066 0x11c44c3423b819e 0xe14285859284b3 0xfec1fc84010ada)) (q (w 0x20741f6426f8b06 0x19a14bc81f0fba 0x1372033c03f007a 0xff214dc3b708ce) (w 0x94010429d8a1e 0x2541d3808a8043 0x89414a40258322 0x11fc01283668117))) (q (q (w 0x11fc1b34025891a 0x18dc1bb42b3891a 0x27c09942b795a6 0x1134091409b8136) (w 0xb161b583128247 0x15320e7c0c9039d 0xc7c1ab835b0786 0xfec00d86f485d7)) (q (w 0x120c0e78a4d0212 0xd9424a401b831e 0x12844fc41cf86c2 0xc4e2068ac085db) (w 0x250218fc6ad0d75 0x29d45114321918a 0xcde11688a8864b 0x1aa41a680ff09a9))))) (q (q (q (q (w 0xc942f040ff8cca 0xc962b28569064e 0xcf623183d51415 0x7f61ea846303f9) (w 0x22e4ab808b1009 0xcea1a3c98b0fa5 0x180a19dca17155a 0x21fa01fc03f007a)) (q (w 0xf7c20842eb85d6 0xd941d08491082e 0x21e40db434d86fe 0xd3e2988a20836f) (w 0xd4625283b509a5 0x1fc42db84c11055 0x1b8436f82690fc2 0x167c2c789731102))) (q (q (w 0xd6602589c086af 0x5f2066c0cd133d 0x2a6408a417d81a6 0xd5e0b3835686b7) (w 0xd5a1b5c4a91525 0x1ba435684d702e6 0x3e40be43578b1e 0xdde4a982d086eb)) (q (w 0xb9a1bcc46b06ad 0xa5417b42e788fe 0x8ac14a88d085ef 0x16bc5064225844a) (w 0x29f41ad8a008457 0x24a1c0c3df082e 0x167c1984093876a 0x17a42b7825c8663)))) (q (q (q (w 0x9b40f6820a8707 0xb12136c1c90417 0x79427f83330cbe 0x5b457540138026) (w 0xb160ad873683cb 0xcce39380090e51 0xe1638b815f0eb1 0x14120eac26903a9)) (q (w 0x2bd416785f5097e 0x1f4c102882a84d3 0x2fe2f780be870f 0xda02fc1e900bd) (w 0x162c42a4035806a 0x1ee06b807a806f 0x16a0cac19b0329 0x131c28e405b8b5e))) (q (q (w 0xc2e2f5830a8717 0xc421a6c3a30699 0xc1c14b43118aa2 0x8960c88224852f) (w 0x1fa18bc4a3062d 0x1fe04a808d041a 0x1a046c52b0eb5 0xdb435781b11662)) (q (w 0x98429482790ee2 0x42a106c30d001e 0x834007878303e2 0x7c4034877083e3) (w 0x16421a82ea83e3 0x240f8810b09e2 0x20aa0f8c00f0a52 0x4641b341c7838e)))))) (q (q (q (q (q (w 0x8361db89148233 0x7640ed85590abd 0x1dec0f8877c83b7 0x30455442eb8f0a) (w 0xe4c1c8882a8183 0xe46026887e871f 0x6c414988450395 0x3342ba89548527)) (q (w 0xe4e2f9846e819b 0x1f621cbc0c90211 0x1f843ee854103c6 0xe1e250838683c7) (w 0x2722008c011146d 0x12a445543a182e6 0x8321d1c2bf02c6 0x23821d3c7d70d52))) (q (q (w 0x20a2196c3b5065a 0x11721d4c49907b6 0xefe366835f0a86 0x29fa02dc5f500b5) (w 0xafc4bc43c388d6 0x134c1b785b6878b 0x18fc1df43db88ce 0x15bc19c8268877f)) (q (w 0x1aa111c9470446 0xd94115406b83f2 0xc61d5803083f3 0x8ae3a380ad0e5d) (w 0x1dc2134c8d70ee1 0xdcc46642a38546 0xdce23287a28673 0x89614a82250965)))) (q (q (q (w 0x1dc2047c061011d 0x41406643ab8d4a 0x1e42066c58b020e 0x17cc14841058872) (w 0x6f43d942918f22 0xbcc0818a9487bb 0x1eca081c92b046a 0x1dc43a387c5147a)) (q (w 0x6040c6875d0206 0x292414887c70336 0x28f41ee4103820a 0x1d7400389510e8e) (w 0x29243e280e501be 0x40c07482910f8e 0x2122081c1050f22 0x40c179c7710afe))) (q (q (w 0x1e42081c1050f22 0x4162bf85990a72 0x110c05188d90455 0x1f1c00487c508c6) (w 0xf863d987a90f3e 0x10b41f085f31649 0x1e442bf84330842 0xf963b88103020a)) (q (w 0x7e21f6c1bd0f21 0x220c3e341f98986 0x14e404c83950e8e 0x118c1f7868b0df2) (w 0x2c400487c507aa 0x108421687a90f3e 0x2663d9872f1036 0xf662318a1907b1))))) (q (q (q (q (w 0x1d721fbc46307dd 0x12a43d483f981ee 0xce44a943fd8942 0x207c3f08ad507ea) (w 0x79c354827d07ae 0x1104502889d1416 0x1e7c23180b10b3e 0x1ea20f3c5391112)) (q (w 0x5743ae80f71292 0x2c423183fd03ce 0x1f1c29c88890f3e 0x2642fc87c50be6) (w 0x1e4439783ed0f66 0xcf204cc3e50206 0x17cc12041e78942 0x10cc210842d07c2))) (q (q (w 0x40c3c8857f020a 0x90629c8394820b 0x243e281e70f8e 0x1e7a1cac1510162) (w 0x1e4404c83951536 0x4143b881030e5e 0x254a1cac79107ba 0x1f9c50583dd87ae)) (q (w 0x12a4145827d141e 0x118c2cf875d13f6 0x1e7c3e380f70162 0x6f454d82410f66) (w 0x18a452487bb0f8a 0x5441ca87a90842 0x40c39787910132 0x1e7a04cc1050ee2)))) (q (q (q (w 0x382082c01f0012 0x9d2070c423146a 0x9060ee82cf117a 0x135c355886f154d) (w 0x41425187c508d6 0x1f0c3dd80ed0f52 0xe560c6874702a2 0x1dc41ca80590611)) (q (w 0x14dc5868292872b 0xbbc02b4293848e 0x1e7a02bc2a111ae 0xf963d483e1801e) (w 0x46a1f6c0f3006e 0x8d41f682ff10f6 0xcdc0d0411b80ae 0x1a19bc1af0fa2))) (q (q (w 0x46c0e0833707da 0x15e09e810b00ae 0x19f208dc52907d9 0x287c253849d1426) (w 0x1f142358a4b0102 0x1e7c4eb87470342 0x4f459981af0fa2 0x1f0c02b84f30a52)) (q (w 0x1dc41ca82930f76 0x2643c887b302a2 0xde44f787468103 0x41400787c50f3e) (w 0xcc3d487630f8e 0x72219bc77101f2 0x20446b82ef037e 0xcdc17f8007035e))))))) (q (q (q (q (q (q (w 0x1dc414980570a52 0x4f43c883950e5e 0x20604c87c30f66 0x15c040830f0235) (w 0x1ecc3b883950526 0x15e04c87c30f22 0x414251833d0f89 0x1f0c05a80ed0f52)) (q (w 0x6343a381510f66 0x1f14085806c8103 0x1ea458781050946 0x2043cf80ed0f66) (w 0x65c0c687190e8e 0x1f0c02b80690f86 0x51a02bc7910132 0x290c3cf406d8132))) (q (q (w 0x4243a380bd02b2 0xd62027c04f12a2 0x134c38c83b3045a 0x28ec3a386a702c2) (w 0x1f542318a830fbe 0x13c217879f07aa 0x1f1407480df000e 0x3b43d481050946)) (q (w 0x2643e1806d0e5e 0x13e02b87b30f22 0x1ea43e2846b062d 0x1d1c06180f313a2) (w 0x23ec3e2406d93de 0x1a040c1050946 0x2043d480f9082a 0x27bc3a3872f00da)))) (q (q (q (w 0x19f401c83d880db 0x40431d89c9094e 0x1d1c11587c511f2 0xc3c0d787d113ae) (w 0x1ea407c80f3000e 0x1b43cf800f1356 0x1ba4309881f0d5a 0x42c08f86eb0dc2)) (q (w 0x1cbc0ae82930f76 0xe63c880990f86 0x28d4085842f07c1 0x37c3d4800706da) (w 0x1dc401c80e101d2 0x2643e18057009e 0x1f1201cc7b30f22 0x9e43cf404f820a))) (q (q (w 0x8d417f86db0612 0x1cbc03887c300af 0x3bc3d480070f86 0x1d7407280f701ea) (w 0xe63c880990072 0x1e7c0c384b707e1 0xf4c180802315ea 0xd5404e831b064e)) (q (w 0xd9c1de84bd004e 0x14407e89430632 0x193443240238836 0x3b43d481f10f3e) (w 0x1741bd402781d2 0x11cc19c853f13e2 0xe240a7835f0002 0x78c3ef863f0c7a))))) (q (q (q (q (w 0xc4416082c30fc2 0x25cc37086df0dd2 0x167c25a811f09e6 0x1d743e387bb0216) (w 0xa407a80330612 0x1f0c3e2800705fe 0x174187803680bb 0x7c43cf89ef0e8e)) (q (w 0x1ea202ec7c3002a 0xdda02ec05d1396 0x8c32983d70652 0x1f5c35f84710cc2) (w 0x8ac40f87e103c6 0x1f4437086df0e8e 0x13cc3e3830f023e 0x1e7c3dd810b0446))) (q (q (w 0x15c59983090f52 0x1dc402e800500a2 0x1f14013872f04c6 0x1f0c3c88039002a) (w 0x7c43d240238132 0x7c439f40278f5e 0xa340db40398e82 0x1764f7877080af)) (q (w 0x1b60e180770431 0x1c6231846b0e7d 0x102a03bc46710e5 0xa1c31f40819176) (w 0x2f62478a00813b 0x4ca070c16b0661 0x22cc3b841058246 0x47e300873e8237)))) (q (q (q (w 0x48e00487ef0f89 0xe8a09eca950ee1 0x9dc56c41478b3e 0xf320a7c463133a) (w 0x46608c813500c2 0x4d63bd80090ef9 0x58624c845b14f1 0x1e420b5c3011461)) (q (w 0xbca0c3c5f10c36 0x243a0dbc43304be 0x262432441c38a72 0x63c0c187470eba) (w 0x86c3e281c30f3e 0x262415887468307 0x70c3cf821b0f8a 0x10cc0c180ed0f52))) (q (q (w 0x1e0c3978a9f0f22 0x61c3e38791037a 0x1f7c3f881c68307 0x6f60768722830f) (w 0x1d6a0e1c4a9138d 0xc7417841c781ee 0x88e15087708437 0x1dc213cc55d141d)) (q (w 0xb9c1b3429391d2 0xacc03089e30646 0x3543b8417982f2 0xa8622c83a881ab) (w 0xcea063c0c70ee1 0x1dc2160c3650986 0x290441442398472 0x168422c889c85cf)))))) (q (q (q (q (q (w 0xbfe32a877085e3 0xc260ca85f50715 0xc4634686fb118d 0x11c418886270255) (w 0xaae1558770862f 0x1dc20d5c1ab0ee1 0x9543b8425184a2 0x6d60da877084ab)) (q (w 0x1dc2129c2530ee1 0x93c3b840cf819e 0xc663e88770849f 0x1dc2068c0d10ee1) (w 0x30c3b840bb8176 0x32e06587708187 0x1dc206bc0d70ee1 0x16143b8431b8afe))) (q (q (w 0xc9e2c587708647 0x1dc2194c5890ee1 0x8d43b841af835e 0x8de11b8770846b) (w 0x1dc214cc2990ee1 0xab43b841b18362 0xcde4678770855b 0x1dc2108c2110ee1)) (q (w 0x236c3b843399162 0xd5645287708677 0x1dc21acc91d0ee1 0x23ac3b8437792ee) (w 0xdee44d877086f3 0x1dc21c4c9550ee1 0x159c3b8438b9242 0xe8e3768770872b)))) (q (q (q (w 0x1dc21dec99d0ee1 0x27443b843cd93be 0xf664eb877087a7 0x1dc21e8c3d10ee1) (w 0x27a43b843e19422 0xfc652b877087db 0x1dc21feca8f0ee1 0x25b43b843ff944e)) (q (w 0x101656687708803 0x1dc2204cacb0ee1 0x2ccc3b8440d8d46 0xdb61b68770881f) (w 0x1dc2209c6c30ee1 0xc3c3b844159452 0x1f611f807c861f 0x1dc220cc7210ee1))) (q (q (w 0x91c3b8401d803a 0x106e4068770848f 0x1dc2212c8530ee1 0x22bc3b8424b8496) (w 0x8ee11d8770884f 0x1dc20a0c1410ee1 0x1ec3b8412d825a 0xc2e185877080f7)) (q (w 0x1dc211fc23f0a21 0x74c3b8442d927a 0xde01b877083a7 0x1dc2019c0330ee1) (w 0x8c43b844338c02 0x10f658087708463 0x1dc2221c6dd0ee1 0x19643b8425984b2))))) (q (q (q (q (w 0x33606687708897 0x1dc208fc11f0ee1 0x11c402b414f829e 0x16c411b857680af) (w 0xe561ca8518889b 0x27200dc42b0035 0x1f8c441409d84f6 0x24fc1f9427b88d6)) (q (w 0xd0401143f393a6 0x11460118782889f 0x1d22229c0090f89 0x41409d40398072) (w 0x6541bf81fa820b 0xf2c03f413b897e 0x1843f4836506c6 0x1400180c501ca))) (q (q (w 0x32c43f40058316 0x31635c81ea80ff 0x26ca0cac36d10fd 0x30c12a41fb8952) (w 0x404051840886c7 0x30e061800686ff 0x1fc43ef84a1105d 0x102625489c48797)) (q (w 0x1f6283807d0e4d 0xcca22bc1af049d 0x8443f413f827e 0x31434440218896) (w 0x31653b83070a5a 0x9720bcc0d302f1 0x972199c2350836 0x12c41cc445984da)))) (q (q (q (w 0x1fc43ef838f0aa2 0x36e29680da871f 0x1d2a1ccc4550fe5 0x1e0a1b9c07106e6) (w 0x11a43d0445b824e 0x117620f842b0f56 0x90213cc2791415 0x8e412a41218242)) (q (w 0x103438d40bb8176 0xc1c1dc88268483 0x9d611b827488d3 0x11d62b2856f04a5) (w 0x1c5a22bc45710fd 0x2cdc3ac874302aa 0x115c57a826882ab 0x1eea03fc07f046a))) (q (q (w 0xa442318393010e 0xa44340807e88af 0x2bdc2b282c88523 0x17cc05c87428593) (w 0x11dc16485bc88ef 0x17cc22b829116ba 0x2e605c87468523 0xd441c385a7077d)) (q (w 0x1a9c38285bb15be 0x1f7c34b87e108da 0x1284453810f0d22 0x40c3e3832f0b3e) (w 0xa441ea807f08c6 0xa442fe87b28523 0xf544a540b98172 0x2d447f81028523))))))))) (q (q (q (q (q (q (q (q (w 0x192405c847100fe 0x2e422986488173 0x1f142fc8ac28173 0x1e7a164c0b90f3e) (w 0x77c13d40b98172 0x5440c681970e8e 0x244c03f419780fe 0xb243ae84a90b3e)) (q (w 0x1c643538ae284f7 0x1c20580490fbe 0x3b406f87a912f6 0x3240848a4d0682) (w 0x12a40cb827b0e8e 0xd0405c84310eba 0x1a081c2c90206 0x32406e80e31622))) (q (q (w 0x40c0c080b90862 0x1c64070874681c7 0xb2403f817f01c6 0x1ea425080b90862) (w 0x6a070c10301ce 0x24dc3d9401b8192 0x256c3e380b901c2 0x2e605c857d0862)) (q (w 0x1162070c41f0611 0xa4c00b837b037e 0x6bc11a83230746 0x38e0df833a802f) (w 0xb64081c23504ba 0x1520c0c2ab02ff 0x104c3ab87530846 0x1d543ad808d001e)))) (q (q (q (w 0x604129823b0652 0x15606380e5046a 0xc6c09e837902fd 0x31c3e280550ebe) (w 0x8d40728b61082a 0x6d40df801c80ab 0x97407a80ef000e 0x69400ec2e1046a)) (q (w 0x58c0ba80551116 0x2c0a02ac15102da 0x1cc4046c31b088a 0x103c393413d83e2) (w 0x3bc3948007027a 0x15439580f701ea 0x18c04d8104827b 0x9d204dc1d90556))) (q (q (w 0x11d40ee8007013e 0x40c0df809b0632 0x1c7420c841b0666 0x8a40d582328137) (w 0x704021825d05b2 0x55c0af87090136 0x54411a813d0e3e 0x1d5423880868137)) (q (w 0x103c3e2875b106e 0x1c00b836d081a 0x3a40a881570eae 0x15407280df01da) (w 0x50400340178136 0xd5401c409f8e6e 0x103c0a081af0e86 0x5c00380cb020b))))) (q (q (q (q (w 0x3a402a80ed01be 0xe40aa40178136 0x1b2c076825b0206 0x103c026843d06aa) (w 0x39411a80cb035e 0x1c3202ac0e910ca 0x5c02a816902ae 0x1d7a00bc09b01ca)) (q (w 0x1563ab875503e2 0x1d6204dc241000d 0x1d72081c743003a 0x7600b815b003a) (w 0x1d0439f808d0071 0x3d40778007081e 0x40c00e873701ee 0x5c0b9815b02ca))) (q (q (w 0x5940ab871e802f 0x74162871c803b 0x1d640ad872a803b 0x84c395408d9116) (w 0x7c43ab4103834a 0x55c02a413d8eaa 0x10ac21b841f0072 0x5a4024870c8073)) (q (w 0x1c2a02ac737000e 0x55c0af80070092 0x293408480df00aa 0x284200405582a2) (w 0xe601c8055019e 0x1c5438d81f10e25 0xe6072803880ab 0x5443af815f0135)))) (q (q (q (w 0xc6c1c480068137 0x57c09e40a1846a 0x21fc02480cd00aa 0x37c08380a10136) (w 0x3940a880ed01d2 0x1d5437783c48093 0x5c01387a903e2 0x3b407284150f8a)) (q (w 0x42421a842b032a 0xe406381510092 0x1d7c22e87ca804f 0x1240848437004e) (w 0x105406387c501ca 0x9e00b81510072 0x41201ccad70709 0x32c076815702c6))) (q (q (w 0x3a406f80070072 0x27a024c02701ca 0xe4024875902da 0x9c07280e901be) (w 0xddc0a68132804f 0x9c186403980c2 0x1c240b987168093 0x5bc0ba872a80ab)) (q (w 0x6452a825c8137 0x954030829f0676 0xc6c00cc37904a6 0x8d43988419000e) (w 0x34400c409f824a 0x5cc3da832b0636 0x15407a80ef013e 0x54411a808d0136)))))) (q (q (q (q (q (w 0x46200cc049004e 0xf041e383c9045e 0x1c03c80d10122 0x97407780f50412) (w 0xe202ac23505ba 0x3d419d800701a2 0x1d7201cc05501de 0x54400c803902b6)) (q (w 0x1a00cc0270e5e 0x3d407784190886 0x1c2418d815f0e3e 0x12409280270e62) (w 0x5bc38c40398032 0x1cc200cc0190072 0x7201cc74902ca 0x156013801901ea))) (q (q (w 0xa4203cc1ab066d 0x110c3e2879f0146 0x9dc394813f081e 0x1c11a831b0526) (w 0x1cd438e80f701de 0x154081801d002e 0x9c00c80490072 0x5c0b28746802f)) (q (w 0xfb408f40178032 0x7617284528033 0x4ea013c1e708a5 0x6440454039883e) (w 0x15619e84528093 0xe52045c1fd08a5 0x1a04229408d8652 0x26e142812c8123)))) (q (q (q (w 0xeba012c0610049 0x614112409f8942 0x31e19a838e8143 0x21c06d85b51589) (w 0x7ac3fe800b09e6 0xf542b986910fba 0x2e18384530a5a 0x29da043c25705ed)) (q (w 0x207c14b8ad90492 0x1492065c30708c6 0x10bc10d40cd88c6 0xc1c1f940038006) (w 0xac03940d188e2 0x136026864a8057 0x37c0268a8d090d 0x6fc0318086809b))) (q (q (w 0x18e11681c9012a 0x1b62039c0d306b5 0xc43f408787c6 0x2560d7844a8007) (w 0xa72081c657090d 0xc6c067844b010e 0x34c00340cf86b2 0x112a05ec0bd0106)) (q (w 0xb641f840d38362 0x4160d781ab000e 0x72a03ac04300e9 0x20e2083c25d0416) (w 0x6b208cc2bd0aa6 0x176c168882b0402 0x47e2cf84f312a6 0x36c0f5819f14bd))))) (q (q (q (q (w 0x543bd412d89e6 0x19943ee80da8267 0x34305805e8277 0x36094812b0222) (w 0x3840fc803906cd 0x10ac0cd804c8073 0x1160228b6c809b 0x17e19182ad00f1)) (q (w 0x1ea203cc0d90ef5 0x3b41f240d9801e 0xc343c140e189e2 0x288c20840e181c2) (w 0x17942f3856d1542 0x4f6076830c8257 0x15a00cc019049d 0x89c0904057816a))) (q (q (w 0x14ec12781d10866 0x3cc0d78377037e 0xc3c4e58971048e 0x3ce07c858d046a) (w 0xb0407080f700d2 0x4862c680ed087e 0x4ae16a84cb0255 0xe413180150e65)) (q (w 0x223438e413f8bea 0x13c409f805704c6 0x3ca01cc5f50072 0xe40fc805781ee) (w 0xe607081210bea 0xe601c80ed03ed 0x48401c805b00ad 0x13c406c403981c2)))) (q (q (q (w 0x1a201cc79f0072 0x6cc43f405781da 0xc0429e805b8a2e 0x118c3f08ad90b7e) (w 0xf54348840681b3 0x48a070c7510946 0x207c06c80f3848a 0x36407280e081b3)) (q (w 0x14a40fa87c500d2 0x1e409a877d0efe 0x15c2c6826105d6 0x4f43c1406985ae) (w 0x38600787a901b3 0x41a090c0ed0e5d 0x14dc0d8824701c6 0x237c1fb40e3846a))) (q (q (w 0x4fe231881f0fc2 0x1a408581950619 0x21433e410b81c2 0x127c35489c906e2) (w 0x75c09f831711e6 0x9dc051894911e2 0x65412384050e46 0xf5423180e30e76)) (q (w 0x1df43bf878703ea 0xe41a0810b026a 0x1a606c80e100d2 0x36403481f10f51) (w 0x96c13640698f3e 0x3861168138810b 0xe6034844f0071 0x942034c26105d5))))))) (q (q (q (q (q (q (w 0x24c33640e3846e 0x1a049c9ab041a 0x1d2021c0430096 0x5e41b3800700ca) (w 0xc3c14989ca80cb 0x36402b8327046a 0x3dc3aa40578072 0x1d4a06cc4a900eb)) (q (w 0x97c090410b81ee 0xed42a88ab08273 0x14d42ca4141894a 0x280453e823e829b) (w 0x1e1a0aac3df082e 0x1dec0adc77f08c6 0x55407c80bc82bf 0x53205ec455082e))) (q (q (w 0x4e43c185f90af2 0x14f409d89e6829b 0xaa402485d10e32 0x11443a387bb060e) (w 0x59602086668277 0x165429484550275 0x1e7c23285790bf2 0x4e405e8783029a)) (q (w 0x59205ec7b30e5e 0x4ee228871902e2 0x1154500837502a9 0x5960f087c4829b) (w 0x1f0c05e814d0f66 0xed440885d8817b 0x18402580a0829b 0x18a030c17b0502)))) (q (q (q (w 0x1d1a025c1b30096 0x1f14126879f08e2 0x10742fe8a49126a 0x50a031c0bd0f86) (w 0x18c3c140a1883a 0x27aa031c0ed0272 0xfd42db83d70606 0x2f640f87e107de)) (q (w 0xbea09cc3b50339 0x1bf41a84169858e 0x444224416f8bb2 0xedc2a285a507ae) (w 0x1aa40cf850109aa 0x69c35f86690d72 0x1a0c344881f0d0e 0x13cc06283070952))) (q (q (w 0x1d1c3ae815d1282 0x1e7c3dd872f0046 0x107420b87b300fa 0x1654294846f0b66) (w 0x3dc3e385790bf2 0x89c0b4407d8f06 0x9e20b4c62102f6 0x3fa0bac4a902ba)) (q (w 0x29dc25481df103e 0x2bc3ae83070092 0x1e7c3dd872f0046 0x11bc2ca852902d2) (w 0x15e420b82a90bf2 0x10743d9807d0f06 0x1f0c03181270f8e 0xc1c14580bc80fb))))) (q (q (q (q (w 0x2724413889f0d52 0x3fe0ae83f8817b 0x282c13e828b07b9 0x1d7425489fb02ea) (w 0x3fc05e83b701ee 0x2bc3e2859f02de 0x1e7c39787830046 0x49c3e1841700c6)) (q (w 0x1f0c20e87b300fa 0xc4c4e1407d8f8e 0x1f43e1825f0f06 0x2f60c2878a815f) (w 0x12600680490e8d 0x1d7409c815d0486 0x36c1828719017a 0x189c33486b913ce))) (q (q (w 0x13cc062868d0d12 0x1eec183852d14ee 0x116c3e285f308de 0x105c031879f015e) (w 0x1e7a03ec07d0f86 0x1f0c20b807d0162 0x10743d987910e5e 0x10c047407d8f86)) (q (w 0x3c41a6803113e6 0xe042088073071a 0x15f41ef81431492 0x3040324031845a) (w 0xc426484c50566 0xd0c1c64031845a 0x4ea032c155039e 0x3840be81df02d6)))) (q (q (q (w 0x26bc13b82b901f2 0x1d7403284a913f6 0xf7c17184d101ee 0x1f143e3890d0a52) (w 0xc438c40659492 0x59c0b8875d0e8e 0x15f4032815102ba 0xfe2018c79f09a2)) (q (w 0x32c032c6a906d6 0x1f1c3e287bb0a5a 0x50c52480630062 0xc639787c300fa) (w 0x116a039c25f0f05 0x12438c40318062 0x4e44f380db0486 0xda431386690d72))) (q (q (w 0x6240ae868d0d12 0x2c453b80c5060e 0x4ac3cf83250eba 0x14b42f981f312b6) (w 0x18c0a187bb08b6 0x1cbc3e1807d0062 0x44c16940318f22 0xc4089872b1492)) (q (w 0x1ca024c7c300fa 0x15f439787b3125e 0x32047c7c30062 0x1d1c146815314b2) (w 0x17f407b824d0eba 0x1fdc06d830500e6 0x1afc33486b9033e 0x1a0c34486130c4e)))))) (q (q (q (q (q (w 0x13cc18383f50d1a 0x2c40a187bb0a5a 0x18c39787b30f3e 0xc402487c500fa) (w 0x3b43c8808f0f86 0x36313800c8063 0x12612f83410305 0xd04397825f08a1)) (q (w 0x1912018c0ed0062 0x2c1420489530516 0xbbc0f740638b3e 0x5a203ec2f50442) (w 0xe5a047c6210da6 0x45c17d40af885e 0x32e1c88102817b 0x11cc10e862d00dd))) (q (q (w 0x12d43f989a10e0e 0x227a037c2bf1346 0x167c3a3828d08d6 0x1a6a06dc1df0f8a) (w 0x9742ab856f06c2 0x26640a481bf0432 0x1f6166807d05f2 0x1cd43cb804114c1)) (q (w 0x5241d8854f0796 0x1ac43538613006a 0x1f422a82cb09ba 0x15f42fc815108de) (w 0x1f0c01887a90e8e 0x36c3e3403583be 0x10ec3d98151006a 0x1c641e781a30342)))) (q (q (q (w 0xd60d0814b0062 0xf431982a50f75 0x1a9c080834508de 0x1a543ef86130d8a) (w 0xcbc3ae85d50d32 0x1cbc3c8803d8156 0x1d8c2ca85290f8e 0x1ea40a881850bf2)) (q (w 0x1d1c22d87c30062 0xc401a843b0afa 0x1f1a01ac7b30f86 0x1ea2020c7470662) (w 0x1f1402087c70942 0xd40a880418062 0x116c3e18a490f66 0xd402087b2806b))) (q (q (w 0x25c54f403582a2 0x1d1c03ec0b90f06 0x1f1c3e180350f66 0x14a43fd803c806b) (w 0x97c3c185f90b2a 0x1ea425085790e5e 0x1cba01ec7c30062 0xd401e809782ce)) (q (w 0xd63e387910e8e 0x2f44b082a7058d 0x10401a87b2807b 0xd63d98747012e) (w 0x1d1c3e3807d0f85 0x4da01ac0350f66 0x10624b84a3139a 0x241c0d0802d15dd))))) (q (q (q (q (w 0x52c49c80fb00d6 0x85c107823d0fd6 0x64c17489810596 0xb3c05f8a450082) (w 0x17ac3d482e31646 0x25ec3cf80730b52 0x1ea400480350e5e 0x1c7a020c0310f86)) (q (w 0x5641be8723007a 0x1040a8816702da 0x1d1c01a87c30bd6 0x106561879e807b) (w 0xd42f58009007a 0x1ecc3e180310f52 0xf601887a88013 0x15bc31c854f14c5))) (q (q (w 0x2a41e1406b8376 0x1f60b3846b1122 0x61434b85d50eb9 0x8b407582fd0d8e) (w 0x1f40ef83b7076a 0x175c1c987bb09e6 0x17cc0b3846b0752 0x17cc167839f0a52)) (q (w 0xc4039872f12f6 0xd43e2872f0f86 0x4ba01ac009007a 0x1f144bd878305b6) (w 0xc401e80350172 0x1e443a380090f86 0x13cc03540098f66 0x114201ac2cf065e)))) (q (q (q (w 0x152035c25f0682 0x2a6c3cf80b505b6 0x243e1806b0e5e 0x5b42284073807a) (w 0x1d1c004834100e6 0xeb409940098f66 0x1e7a039c4530f8a 0x11443c1893712ba)) (q (w 0x1f0c055803d00e6 0x2e4397403d8012 0x1f0c01e80738f06 0x1e7a03ec25f007b) (w 0x14c0814097875a 0x114c04b40538332 0x1ba054c7c30f8a 0x9c43ae871902ae))) (q (q (w 0x13442be80e500a6 0x1e7a029c4370506 0x1cbc05480530122 0xf403e87a90f22) (w 0x14e00487c30062 0x14c3e180490011 0x241a004c747007a 0x29940a8803d83be)) (q (w 0x17e41548579042a 0x21d42d687c70942 0xcbc24785f90916 0x1e0c3e2879f0682) (w 0x114c00484510f66 0x12601887c30f52 0x114084405384be 0xe72037c0dd02ee)))))))) (q (q (q (q (q (q (q (w 0x4243ae818b03be 0x32403780451536 0x324041826f11ca 0x123c029872f0c8e) (w 0x1243d987c50f3e 0x1f0c3d484530012 0x25c3e240498062 0x1f0c3d484530092)) (q (w 0x10c01240498062 0xcaa012c22d00c2 0x94195404380c2 0x17cc047402581de) (w 0x128c250875d0f8e 0x6fc036811c80a7 0x1eec070804b052a 0x1f4c031854f0572))) (q (q (w 0x1f84382875d1056 0x1a5c0c8822d0086 0x102c1d981df0d22 0x119c22a82a1120e) (w 0x1eec29480348087 0xd62f983930b2a 0xd43e380430101 0x1e0c02987910afa)) (q (w 0x1d740128718806b 0x1e0c01a815d02e2 0x124004897b04be 0x1ecc01887a90f86) (w 0x1401e402580d6 0x3041fd8045010e 0x58c25182e708aa 0x191c2be806f0eba)))) (q (q (q (w 0x124039828507d2 0x25ec004872f0192 0x943d987a90f86 0x163e18a9b0062) (w 0x1e0a00dc57d0035 0x6c0934025926e 0x1f0c0048005004a 0x1cc05888fe800b)) (q (w 0xc43d487c308a2 0x16cc3d981650f3e 0x2a7a00dc0050092 0xa1409f86a907ce) (w 0xf543488572806b 0x1eec29a805a807b 0x334180853d117e 0xf440f87e115b2))) (q (q (w 0x1e7c1ea81650f22 0x1f0c14280310f52 0x16cc3d9801b024e 0xe9201ec0050092) (w 0x10e401a80a300de 0x5943e18009007a 0xc43d4879f07aa 0x16cc3d9801b024e)) (q (w 0x1e0a00dc0050092 0x243e1825f0956 0x50c3dd40358036 0xac43c8403d8016) (w 0x63c21b872f007a 0x1ea43cf80350e5e 0xc400480050036 0x126417840058f86))))) (q (q (q (q (w 0x126424f80ea8013 0x135c1ae84d28037 0x1cbc13180048063 0xf61308004806b) (w 0x1e92021c56100cd 0x3b401a40458072 0x12e0c680ae8093 0x14e3e282610269)) (q (w 0x1bc434180f30b75 0x186065803480b7 0xa01ec03d0f05 0x2afc1c1400380b2) (w 0x24a424b85610a9e 0x1f7c19786790ae6 0x142c786df0d7e 0xf43e382cf0f22))) (q (q (w 0x2632031c00509e2 0x11540e784dd067e 0x37c003831d0c46 0x1ecc02c804b01d2) (w 0x10bc0308151009a 0x163c37486ad006a 0x1401e8063003e 0x12c29480028097)) (q (w 0xe3d4803500c6 0x14025c7030045 0xf402687b300b3 0xe3d480350006) (w 0xd61ea818700b5 0x1400180390f8d 0x1e40ad8034807b 0x13442cf85b30ef6)))) (q (q (q (w 0x1413084a1000a 0x1eca01ac03d0006 0x142c6803500d2 0xc00280530006) (w 0xd402c803c806b 0x1ecc0f8879e806b 0x1ea40018005006a 0x22144a940038092)) (q (w 0xc06940058776 0xcda01ec30d006b 0xf43c381b1061e 0x30a01ec0030652) (w 0x8d407c84050462 0x14dc08340498006 0xc12382350362 0x7c02487a8809b))) (q (q (w 0x7041f6401f807a 0x8d41238405020e 0xf600185350362 0x7e01e801f0f85) (w 0x14e00181950e51 0xd8a02cc38b0a29 0x183a02dc0030472 0x704026406188e6)) (q (w 0x112c202872507da 0x16e2031c0030362 0x1584371839b056e 0x440148929040e) (w 0x9dc1f68679065e 0xd41238405062a 0x1b7c3f087df0d7e 0x18c1a0801f0dc2)))))) (q (q (q (q (q (w 0x7e001804900a6 0x7c2c780350629 0x73200fc0630682 0x1d4201ac1c1005a) (w 0x8840e4406381ea 0x91c0d88269005a 0xdfa034c0030382 0x18c0a980110086)) (q (w 0x1a439d877d0ef2 0x163c37586df0c26 0x35400381c1009a 0x8d402484050462) (w 0x7c0d8805b04ca 0x1a008c0030652 0x44294807b006a 0xc19481b100b6))) (q (q (w 0x1a008c03d0f86 0xc17080ef07e2 0x9601287b2803f 0xca40f6889900b1) (w 0xf600181b103a2 0x1c423582230031 0xa6407140198006 0x9ac2b140438006)) (q (w 0x27c1438521057a 0x744d78ad5014a 0x167c250802705da 0x7600183d502e6) (w 0x11c1a984330119 0x772023c0030362 0x74401e81cd0412 0x6c41948043008e)))) (q (q (q (w 0x114c3d4403d8006 0x11e00182548087 0x35a024c003049d 0xc133404d8006) (w 0x16e001831a80b3 0xc9a031c0030645 0xc19440698006 0x1b6001823480d7)) (q (w 0xcda037c0030545 0xc10840718006 0x1e6001833880e7 0xd5203dc0030675) (w 0xc17f407d8006 0x20e001811a8103 0xef2043c00306f5 0xc1d5408d8006))) (q (q (w 0x24600183cc811f 0xf6204bc00307a5 0xc1e8409f8006 0x2a600183e0814b) (w 0xff2055c0030525 0xc1ff40af8006 0x2d6001836c8163 0x109205cc0030825)) (q (w 0xc21340bd8006 0x306001830a817f 0x10b2061c0030495 0xc0e940c98006) (w 0xde00180368197 0x752019c0030065 0xc0d440cd8006 0x356001835681a7))))) (q (q (q (q (w 0x96206bc00307d9 0xc02e40db8006 0x376001814e80bb 0x10ca06fc0030445) (w 0xc22640e18006 0x3a6001837e81c7 0x1fa075c0030361 0xc0d7407f8006)) (q (w 0x5e001801681df 0x6aa010c0030041 0xc06740f18006 0x2ee00180ba819f) (w 0x1012079c003048d 0xc02f40fb8006 0x3fe001810480bf 0xc3a080c00305e5))) (q (q (w 0xc04a41038006 0x4421d81428007 0xf5c088866e812b 0x4162d284af08be) (w 0x1eba022c0450f41 0x1cd2084c7ab0072 0x1e7a088c7310072 0x48402941178022)) (q (w 0x27fa08dc11708a6 0x3dc3ae89f7057e 0x21c03d87b70e96 0x41c47188e5037e) (w 0x1f0c05085350106 0x3cc075806d04ca 0x45c02181170236 0x2d405d8006820f)))) (q (q (q (w 0x1cbc05ac0eb00d6 0x44208dc0f90177 0x14a40138035016a 0x16340f8800f0f66) (w 0x3ec05180eb0022 0xd405d402780a6 0x46c01387c30a6a 0x9e00b80eb022e)) (q (w 0xfc074405384ca 0x1d74223810d0ce2 0x3dc14d83b50252 0x1e4431383c3140a) (w 0x1d1c188861d0d52 0x3840b2813f0c52 0x3ac00887b30f86 0x3ec05180f304ee))) (q (q (w 0x45c01385b3002e 0xfe07c8053020e 0x14c01f80a10f85 0xdbc0f489ea807f) (w 0x1be43a385bf062e 0x1a2c01e849f0742 0x14d404a80550d52 0x4fc09180090286)) (q (w 0x1ecc3e187a902ca 0x3cc13b801109ee 0x16cc00b80fb0146 0x41c08b802701fa) (w 0x1f0a004c03f00a6 0x384044401180a6 0x2c0c01a87a90f8e 0xfc00480110a6a))))))) (q (q (q (q (q (w 0x3ac0358107022e 0x1e0a004c0fb0146 0x2607980090206 0x72008c2bf1365) (w 0x2ac003401d88c6 0x11a013c069006e 0xd6034804d01de 0x4f43d0803d9396)) (q (w 0xf201fc7a900da 0x1dec3be803d80da 0x18c4069403f807e 0x14e13b808c808f) (w 0x135c354855d136d 0x13ec02340559156 0x1f7414b86b50002 0x1aa405980a70076))) (q (q (w 0xee4017846911a6 0x6183816d08ca 0xbe05f8079000d 0x11044d782050199) (w 0x57425489fb15aa 0xbc3a8815f0f0e 0x1dfc1f4812501ee 0x7d4525403b81f2)) (q (w 0x23c439d81c30012 0x4f43bf81bd0076 0x118c4d7403b807e 0x1d7c3e482bf0952) (w 0x3e400b80f7005e 0x440fd89fe808f 0x1ed45a680470e92 0x1ea401f803b0f0a)))) (q (q (q (w 0xee07780488023 0x1b407c8103004d 0xfe03f8727004f 0xee003804d0075) (w 0x24b2023c0270021 0x3e404b80ab005e 0xbe037807f00da 0x4404880470f46)) (q (w 0x1360778944808f 0x14c4011406b81f2 0x3e4035801901aa 0x1d4004879d0952) (w 0x4401f8047004e 0xde01b803a8033 0x4400c80270f35 0x1aa427e860c8033))) (q (q (w 0x1cba01dc4d70fca 0x384024403f80fe 0x11e06f80f900d6 0x243ad80b90ec1) (w 0xc0c14783ea80df 0x167c2db85bb0586 0x1f844ff8a810ca6 0x1aa43a287bf103e)) (q (w 0x574254836b069e 0x8c023837300de 0xfe004803f07d2 0xfa401f8063005d) (w 0xfe008801901ee 0x3843a180db0045 0x1ac04f80490f6e 0xfc3d880f90206))))) (w 0x1ea400480190022 0x33 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,257522057127355562970195402769),(1,14295441541),(2,7261949427481290618803466510221356),(4,229),(5,55531176370249),(6,4828259713881561606973191629919274505055928336),(7,66527433515093),(8,1117015865776136278),(9,490938544308133925),(10,16980385985),(11,532513),(12,1117015861414010966),(13,886403153018329341932601966665),(14,38388006895679902000357401),(15,17114062980),(16,120960776315033),(18,136903492632640),(19,14430150849),(21,9961593105865477586959),(23,1139544860573466817),(24,7140240105511707292688831318917185),(25,17114341511),(26,14295646341),(27,14295728262),(28,17114497145),(29,20771662148108893223880573244879929364),(30,1761493),(32,140754199715924),(33,14362312789),(34,136353669955668),(36,12617810068),(37,869264555191836759),(38,14429757574),(39,8322490455),(41,126034354072506568653963325),(42,2576116112871617318575345280466976),(43,17114521721),(44,20938948632),(45,2040053),(46,14295769245),(47,2072749),(48,14020097521898660405277),(49,2072821),(50,15348659413071730278425),(51,124825428239378391012417545),(52,2007253),(53,1761445),(54,179),(56,16376103076),(57,16711647396),(59,38388006958735794878496812),(61,12685000861),(62,16711450772),(63,1581209),(64,16711647365),(65,17181909224),(66,105016045371528),(67,16980091054),(69,436896998315253785),(71,1148555906574942356),(73,122416726180704993461665823),(76,16711688264),(77,73751042726502088359551037),(78,1842040971433844782),(82,1026939476592099475),(84,117109935161501),(87,136901815582853),(88,140754200223897),(91,2109613264347393164022162189975577),(94,134153036341395),(96,17114833145),(97,16980287645),(98,3726656680789190934548),(99,1860056473481699407),(100,136904298913985),(101,136902151094420),(103,9187451443338280116356),(104,2535568626940742380262137021046804),(105,107605171312670936087953412),(107,14295408774),(108,7933054784641608441940),(109,4612231009513341788189),(110,126035128849273411945013316),(112,10537312390),(113,1148552060566388923),(119,1351813),(120,1417381),(127,17114112146),(128,16711876809),(129,1581245),(130,15385156564659925671965),(132,1117010369560166486),(133,118210922348574),(135,3726665691837676298313),(137,139104932864215),(138,10000318596),(140,1720444885033033775),(143,63477898215842392976895787607509123116),(150,487343506729533698999185288273296638943300),(152,99135754586070623149301765),(160,4685909887321689800736),(163,4686035998008135917599),(166,38387896215219307631157280),(176,436899197472735261),(178,138552692973661),(219,1121520015762792473),(220,4686036011203483730014),(221,7010564444274947711049),(226,1144039658134380649),(227,125358754791454),(237,1148555358832804027),(241,126035202730826948493983789),(242,4612235510914549817373),(248,123703179010133),(255,1121515609998917656),(277,85772108210197),(299,12953575596),(312,1121530457902530656),(313,1153058410179657752),(333,12987070831176427577376),(335,12819202207),(336,4612122917624860950560),(343,140204444491991),(346,5645275712433114751041),(364,17114325164),(386,107599010100150317097787465),(390,10201538625),(392,15938549880221713530900),(399,2924897),(400,115153910974974218081640473),(406,31435650392705259522261024),(419,314474552378630200908149293088),(431,224306412503116),(441,1135023664799686749),(460,66797837569700770668314655),(467,37782658542155949306093600),(470,139104932864213),(493,114860939934234693262360653),(544,38388006945224996063715360),(552,589888),(553,8322211925),(560,7221142000137944994869303342424100),(657,38388006954236043810496585),(721,1711436585125773371),(772,224851335888900),(778,391859901523591188),(780,3350799),(790,3547423),(791,3252517),(800,3350833),(803,136903760969752),(804,1253462),(807,3252537),(809,1711436584052023325),(817,3318097),(820,3481929),(821,3514697),(835,3449173),(854,3514721),(859,3449189),(860,3481957),(862,15237582613719651262526),(863,3383655),(889,15385147558010427047996),(1006,3416421),(1007,3383639),(1008,3416445),(1011,37783433323428041827393568),(1016,3383679),(1039,3416405),(1069,140754200223957),(1083,1724948482110332959),(1087,1253508),(1090,1540300897656692809),(1114,1711437685778513980),(1118,140204578291884),(1156,1126034062429560979),(1171,1819524072808636460),(1184,102762421323924269040902169),(1209,4686036011203080994878),(1213,14362935367),(1227,3579051200253008257049),(1233,14093884498192089227295),(1241,136353871233054),(1242,12987079838376621506589),(1244,15090976931201232814084),(1277,38388006895682649101434911),(1278,1783495277937418316),(1282,12987070831177568526368),(1290,12752142511),(1292,12544240884268098854917),(1298,119861130461395),(1309,3579091739247999860768),(1320,14020088513049668362285),(1326,1139547609352544449),(1329,4058752124459726594118),(1357,16711852233),(1373,206716307021897),(1395,4612122919274128515104),(1396,454915245249994790),(1400,1148554810553540809),(1427,188022327418899),(1436,109957673000977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722615 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x8e182831f0535 0x1afc3f8827f023d 0x150401d8749020a 0x38435486a713f6) (w 0x281423184410146 0x40c3d080490fce 0x9c035815d0952 0x1fc39889b301f2)) (q (w 0x1ed43e487bd0b3e 0x4400c87ab0012 0xfe296812c8077 0x1eac0318027005d) (w 0x4600c80110076 0x3e4070804d00f9 0x1aa44da803e8033 0xedc35f86690d72))) (q (q (w 0xee3418689103e 0x7944fe864f00b1 0x1cb4392871d074e 0x167c210858d03fe) (w 0x71a01fc009002e 0x11e0048373028e 0x1aa4183852d01b9 0x79426b873f0e7a)) (q (w 0x10842cf80d9009b 0x1adc50c80d280c7 0x27445a86f70d0e 0x126c4fe835f0c5e) (w 0x1c0408c406f894a 0x13cc29680dd00de 0xc8445a406f860e 0x42c1d3806e80eb)))) (q (q (q (w 0x11c02684a900c6 0x10841b98017007e 0x643d4403f8b3e 0x1e0c01f87c4808f) (w 0x16c42d80b10b2e 0x175c2ff87a9008e 0x14c379403f8022 0xa242388074809b)) (q (w 0xfe01f87b280a7 0x402031c03d0f51 0x243dd406f8842 0x11e023801080eb) (w 0x1d7425482bf00a9 0x1d1c0b6846501ce 0x1bc39787910f3e 0x443d4806300ea))) (q (q (w 0xec4cb4055808e 0x1d1c18384651282 0x1540b987910f3e 0x18c03a806f0b66) (w 0x11c008803f0f52 0x19201dc7b30f06 0x1e7c0b2830701ba 0x1ecc3dd852d004e)) (q (w 0x1fc04c87c50e5e 0xfe008803b0012 0x16c01f8a5d005d 0x463d4803b0022) (w 0x1e84017c00310fd 0x44229804f0e62 0x1433180308077 0x1ab41ed892700ee))))) (q (q (q (q (w 0x1f840f187df0d7e 0x1b7c37482bb0aa2 0x163c4b981b90dc2 0x167c250852b09e6) (w 0x163c180090f76 0x12840178ae70f41 0x143c280170e62 0xda002c0110076)) (q (w 0xc60df81c1010e 0x1f0c00282650f05 0xc54d80ce800b 0xe3cf872f0c8e) (w 0x18b430c802b0289 0xedc101869906be 0x298c20581611672 0x2dc0a0875d15d2))) (q (q (w 0x97429682b9053e 0x17c3a3879112f6 0x5cc0368a9b0062 0x1e0c3e280c309e6) (w 0x10c00184a10f76 0x2400880050806 0x4420180430f3e 0xd1c528821e8007)) (q (w 0x1af4320809d0de2 0xae42a98b3906be 0x2dc011814d0542 0x14a439781bb0a46) (w 0x20c020879112f6 0x13cc0368a9b002e 0xfa43dd87830bfe 0x4425084030bae)))) (q (q (q (w 0xc2cf85b3000a 0x7413940238012 0x1e7c0b285ff021e 0x16cc01187bb0f06) (w 0x175c002805b0006 0xe00480110942 0x1f0a002c04f0f85 0x7600180110096)) (q (w 0x6ec03980f104ad 0x12843dd806d0206 0xc00e80090132 0x1d1a001c7b30022) (w 0x40c06d804901c2 0x1ac07c87c50f3e 0x1e0c2288015004e 0x1d4324872f04ca))) (q (q (w 0x1e7a008c7a90006 0x6401e874700a6 0x1e443c186490e5e 0x44c03780c90f8a) (w 0xc3d480110f86 0x14fc030401180ea 0x13cc0f1811e802b 0xa406b84608033)) (q (w 0x26e4304801308aa 0xd7c13f85a30ca6 0x4c41a4834b0032 0x19c0638885164e) (w 0x1a41f484f3065e 0x1afc3ef87dd0a62 0x1ba433586df0fe2 0x2aec37087e1002a)))))) (q (q (q (q (q (w 0x1d72009c0750022 0x394010809b0732 0x1a4002842b00da 0xc3e181f10f3e) (w 0x563e1830d0022 0x1cbc02e80130e8d 0x543c1845100fe 0x1f0c00281f10f3e)) (q (w 0xeb4002c0110006 0x21dc4d140138006 0x29400380f50eba 0x4454d80350f22) (w 0xc00987c50852 0x94004800500da 0x4e002800309a2 0x4c3cf82b508a5))) (q (q (w 0x2c3c840158022 0xc00a872f036e 0x4c3cf80050022 0x2c228400380ea) (w 0x44009879f0006 0x40c01b400380ea 0x1ca402b8734800b 0x3b4084400b8006)) (q (w 0x2e001800b005e 0x35c003808f1211 0xd443f872e800f 0x714007401180da) (w 0x2c00880450072 0x2852005c0030012 0x1a007c06d05be 0x994005400780d2)))) (q (q (q (w 0x3c404280708017 0x70412e802d05b2 0x1a401a80a9000e 0x1f0a003c00f00da) (w 0x10e4080400b8016 0x1e9454d87968023 0x1e7a009c0030016 0xb8c0098015800e)) (q (w 0x1f1a009c00909ea 0xd9451240198006 0x77445e81db01c6 0x28ec0e8849703da) (w 0x7c04080ef00a2 0x1cbc1ea808b0eba 0x1bc29c80110f52 0x304007879102ca))) (q (q (w 0x16c00983e90032 0x24005801709ea 0x1cc05e80fe8023 0x3c005805b00f6) (w 0xb8c00a80188027 0x16200ac00909ea 0x1d7404986510b1a 0x135c00d87a901ee)) (q (w 0x1aa400b86c1074e 0x1f141b98307009a 0x14b406083e90026 0x54005801900ea) (w 0xc4200ec0030022 0x2b406280d1001a 0x1ea407b875d003a 0x1aa436084d70036))))) (q (q (q (w 0xa24000804d065a 0x1d1c18383a70a5a 0x1f141b9801700ea 0x541f480110026) (w 0xc00580190182 0x16c57887b28003 0x1e44000800b0032 0x1ea44bd8614801b)) (q (w 0x9c418382af0456 0x4c02d80750f66 0x54000800b0032 0x6001800d0682) (w 0x13d400380330009 0xc0048019008a 0xfa401c87c28007 0x1e0a001c0190006))) (q (w 0x45406540018002 0x3c0198103015e 0x64001800100da 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h56 h58 h59 h64 h75 h81 h91 h115 h120 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u84 := (R (R (R Z4030 u20 20) u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u51 := (R (R (R Z4150 u56 56) u115 115) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2722615 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1140 21),Z2169,(R Z3316 u120 120)⟩,⟨Z353,Z1511,Z2367,Z3694⟩,⟨(R (R Z587 u11 11) u44 44),Z1712,(R Z2562 u58 58),Z3882⟩,⟨Z809,(R u101 Z1934 101),(R u121 Z2977 121),Z4071⟩⟩,⟨⟨(R u65 Z69 65),(R u84 Z1213 84),Z2257,Z3439⟩,⟨(R u75 (R u65 Z447 65) 75),Z1538,Z2388,Z3746⟩,⟨(R Z666 u69 69),Z1755,(R u51 Z2606 51),Z3923⟩,⟨Z825,(R u101 Z1985 101),(R u57 Z3111 57),Z4121⟩⟩,⟨⟨Z159,Z1296,(R u37 Z2278 37),Z3551⟩,⟨Z492,Z1569,Z2416,Z3786⟩,⟨(R Z747 u11 11),Z1818,Z2771,Z3951⟩,⟨(R u91 (R u84 Z970 84) 91),Z2046,Z3188,Z4147⟩⟩,⟨⟨Z284,(R u28 Z1407 28),Z2340,Z3635⟩,⟨(R u75 Z542 75),(R u91 Z1598 91),Z2468,Z3859⟩,⟨Z786,(R u101 Z1889 101),(R u57 Z2926 57),Z3979⟩,⟨(R u21 Z1080 21),(R u121 Z2096 121),(R Z3258 u123 123),(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1156 85),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3327⟩,⟨Z399,Z1516,Z2371,Z3712⟩,⟨(R Z617 u92 92),Z1727,Z2574,Z3895⟩,⟨Z813,(R u101 Z1939 101),(R u121 Z2981 121),Z4078⟩⟩,⟨⟨Z88,(R u84 Z1220 84),Z2261,Z3460⟩,⟨Z469,Z1542,Z2392,Z3759⟩,⟨Z694,Z1765,Z2647,Z3930⟩,⟨(R (R Z904 u17 17) u20 20),(R u101 Z1996 101),(R u121 Z3132 121),(R (R Z4129 u56 56) u120 120)⟩⟩,⟨⟨Z178,Z1305,Z2299,Z3564⟩,⟨Z498,Z1583,Z2426,Z3810⟩,⟨(R u75 Z755 75),(R Z1842 u44 44),Z2797,Z3958⟩,⟨(R (R u84 Z1036 84) u92 92),Z2055,Z3204,Z4165⟩⟩,⟨⟨(R Z297 u69 69),(R u21 Z1449 21),Z2344,Z3656⟩,⟨(R u91 (R u75 Z546 75) 91),Z1634,Z2484,Z3863⟩,⟨Z791,Z1905,(R u121 Z2933 121),Z4039⟩,⟨(R u21 Z1086 21),Z2117,(R Z3263 u123 123),(R u21 Z1086 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1167 85),(R Z2217 u123 123),Z3337⟩,⟨Z403,Z1521,Z2376,Z3718⟩,⟨Z622,(R Z1735 u33 33),Z2586,Z3906⟩,⟨Z817,(R u37 Z1960 37),Z3095,(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1254 57),Z2265,Z3495⟩,⟨Z475,Z1546,Z2399,Z3764⟩,⟨Z709,Z1774,Z2661,Z3937⟩,⟨(R u84 Z924 84),Z2009,(R u121 Z3144 121),Z4133⟩⟩,⟨⟨(R u84 Z183 84),(R Z1336 u92 92),(R u101 Z2320 101),Z3586⟩,⟨Z502,Z1587,Z2435,Z3823⟩,⟨Z777,Z1851,(R u51 Z2823 51),Z3966⟩,⟨(R (R u84 Z1041 84) u92 92),(R Z2063 u120 120),Z3208,(R (R u84 Z1041 84) u92 92)⟩⟩,⟨⟨Z309,(R u85 Z1482 85),Z2348,Z3665⟩,⟨(R u75 Z551 75),Z1647,Z2488,Z3873⟩,⟨Z795,(R u37 Z1909 37),(R u121 Z2942 121),(R (R Z4046 u56 56) u120 120)⟩,⟨(R u85 Z1107 85),(R (R Z2141 u44 44) u58 58),Z3296,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1180,Z2253,Z3390⟩,⟨(R u1 Z414 1),Z1532,Z2383,Z3724⟩,⟨Z648,Z1751,Z2591,(R (R Z3914 u56 56) u120 120)⟩,⟨Z821,(R u37 Z1971 37),(R (R Z3102 u92 92) u123 123),Z4114⟩⟩,⟨⟨Z146,(R u121 Z1271 121),Z2269,Z3517⟩,⟨Z480,Z1553,Z2409,Z3780⟩,⟨Z721,Z1796,(R u84 Z2693 84),Z3944⟩,⟨(R Z934 u81 81),Z2029,(R (R Z3180 u58 58) u64 64),Z4140⟩⟩,⟨⟨(R u84 Z187 84),(R u91 (R u75 Z1379 75) 91),Z2332,Z3615⟩,⟨Z506,(R u91 Z1592 91),(R Z2459 u64 64),Z3835⟩,⟨Z781,Z1868,(R (R (R Z2855 u115 115) u117 117) u120 120),Z3972⟩,⟨(R u85 Z1062 85),(R u57 Z2074 57),(R (R Z3232 u59 59) u64 64),(R u85 Z1062 85)⟩⟩,⟨⟨Z334,Z1501,Z2358,Z3677⟩,⟨(R u91 (R u75 Z558 75) 91),(R Z1654 u92 92),Z2547,Z3878⟩,⟨Z805,(R u37 Z1915 37),(R u121 Z2973 121),Z4067⟩,⟨(R u85 Z1112 85),Z2165,Z3303,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1142 21),Z2170,Z3321⟩,⟨Z360,Z1512,Z2368,Z3707⟩,⟨(R u75 Z592 75),Z1723,(R Z2563 u58 58),Z3883⟩,⟨Z810,(R u101 Z1936 101),(R u121 Z2978 121),(R (R Z4075 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z70 65),(R u84 Z1214 84),Z2258,Z3441⟩,⟨Z459,Z1539,Z2389,Z3752⟩,⟨(R Z670 u69 69),Z1756,(R (R u51 Z2615 51) u59 59),Z3925⟩,⟨Z829,(R u101 Z1986 101),(R u57 Z3112 57),Z4122⟩⟩,⟨⟨(R u84 Z173 84),(R u28 Z1299 28),(R u37 Z2285 37),Z3557⟩,⟨Z495,Z1573,Z2420,Z3787⟩,⟨Z748,Z1819,(R (R Z2776 u53 53) u56 56),Z3952⟩,⟨(R u91 Z979 91),Z2048,Z3192,(R (R Z4162 u56 56) u120 120)⟩⟩,⟨⟨Z287,(R u28 Z1410 28),Z2341,Z3639⟩,⟨(R u75 Z543 75),Z1606,Z2471,Z3860⟩,⟨Z787,(R u101 Z1891 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3980⟩,⟨(R u21 Z1081 21),(R u121 Z2100 121),(R Z3259 u123 123),(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1157 85),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3328⟩,⟨Z400,Z1518,Z2372,Z3713⟩,⟨Z618,Z1728,Z2579,Z3896⟩,⟨Z814,(R u101 Z1941 101),(R u121 Z2982 121),Z4103⟩⟩,⟨⟨(R u1 Z100 1),Z1222,Z2262,Z3463⟩,⟨Z471,Z1543,Z2394,Z3760⟩,⟨Z697,Z1770,(R u51 Z2649 51),Z3931⟩,⟨(R u84 Z920 84),(R u101 Z1997 101),(R u121 Z3137 121),Z4130⟩⟩,⟨⟨(R u84 Z179 84),(R Z1313 u58 58),(R u101 Z2304 101),Z3568⟩,⟨Z499,(R u91 Z1584 91),Z2427,Z3816⟩,⟨(R u75 Z757 75),(R Z1843 u44 44),(R (R Z2802 u117 117) u120 120),Z3959⟩,⟨(R (R u84 Z1037 84) u92 92),(R Z2058 u120 120),Z3205,Z4166⟩⟩,⟨⟨(R Z298 u69 69),(R u21 Z1458 21),Z2345,Z3658⟩,⟨(R u75 Z547 75),Z1635,Z2485,Z3864⟩,⟨Z792,(R u37 Z1906 37),(R u121 Z2934 121),Z4040⟩,⟨(R u85 Z1103 85),Z2135,Z3291,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1168 85),Z2250,Z3339⟩,⟨Z404,Z1527,Z2377,Z3719⟩,⟨(R Z643 u5 5),(R Z1737 u33 33),Z2588,Z3907⟩,⟨Z818,(R u37 Z1961 37),(R Z3099 u123 123),Z4111⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),(R (R Z1256 u17 17) u27 27),Z2266,Z3501⟩,⟨Z477,Z1547,Z2400,Z3775⟩,⟨Z718,(R u51 Z1775 51),Z2687,Z3938⟩,⟨(R u84 Z925 84),Z2011,Z3158,(R (R Z4137 u56 56) u120 120)⟩⟩,⟨⟨(R u84 Z184 84),(R Z1337 u92 92),Z2325,Z3598⟩,⟨Z503,Z1588,(R (R Z2456 u44 44) u64 64),Z3825⟩,⟨Z778,Z1859,(R u51 Z2824 51),Z3969⟩,⟨(R u21 Z1050 21),Z2064,Z3209,(R u21 Z1050 21)⟩⟩,⟨⟨(R Z323 u5 5),(R u85 Z1487 85),Z2349,Z3666⟩,⟨(R u91 (R u75 Z554 75) 91),Z1648,(R u57 (R u51 Z2490 51) 57),Z3874⟩,⟨Z796,(R u37 Z1910 37),(R u121 Z2943 121),Z4047⟩,⟨(R u85 Z1109 85),(R Z2142 u58 58),Z3297,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1182,Z2254,Z3420⟩,⟨(R u75 (R u65 Z434 65) 75),Z1533,Z2385,Z3735⟩,⟨Z650,Z1752,Z2592,Z3915⟩,⟨Z822,(R u37 Z1972 37),(R (R Z3103 u92 92) u123 123),Z4115⟩⟩,⟨⟨Z148,(R u121 (R u91 Z1274 91) 121),Z2271,Z3521⟩,⟨Z488,Z1557,Z2411,Z3782⟩,⟨Z723,(R (R Z1814 u97 97) u115 115),(R (R Z2694 u115 115) u120 120),Z3946⟩,⟨Z936,(R Z2034 u56 56),(R (R Z3181 u58 58) u64 64),(R (R Z4144 u56 56) u120 120)⟩⟩,⟨⟨Z189,(R u91 (R u75 Z1384 75) 91),Z2333,Z3618⟩,⟨Z507,Z1595,(R (R Z2460 u44 44) u64 64),Z3840⟩,⟨Z783,Z1870,(R u57 Z2923 57),Z3973⟩,⟨(R u85 Z1066 85),(R u57 Z2076 57),(R (R Z3233 u59 59) u64 64),(R u85 Z1066 85)⟩⟩,⟨⟨(R Z348 u69 69),Z1504,Z2359,Z3680⟩,⟨(R u75 Z560 75),(R Z1655 u92 92),Z2548,Z3879⟩,⟨Z806,Z1931,(R u121 Z2974 121),Z4068⟩,⟨Z1128,Z2166,Z3306,Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1144 21),(R (R Z2191 u44 44) u59 59),Z3322⟩,⟨Z366,Z1513,Z2369,Z3708⟩,⟨(R u75 Z596 75),Z1724,(R Z2565 u58 58),Z3885⟩,⟨Z811,(R u101 Z1937 101),(R u121 Z2979 121),Z4076⟩⟩,⟨⟨(R u65 Z71 65),Z1216,Z2259,Z3449⟩,⟨Z463,Z1540,Z2390,Z3756⟩,⟨Z671,Z1758,(R (R u51 Z2616 51) u59 59),Z3928⟩,⟨Z883,(R u101 Z1987 101),(R u57 Z3117 57),Z4123⟩⟩,⟨⟨(R u84 Z175 84),(R u28 Z1300 28),(R u37 Z2290 37),Z3560⟩,⟨Z496,(R u91 Z1580 91),Z2421,Z3789⟩,⟨(R Z749 u11 11),Z1830,(R (R Z2777 u53 53) u56 56),Z3953⟩,⟨(R u84 Z1019 84),Z2050,Z3198,(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨Z288,(R u28 Z1413 28),Z2342,Z3653⟩,⟨(R u91 (R u75 Z544 75) 91),Z1609,Z2474,Z3861⟩,⟨Z789,(R u101 Z1895 101),(R u121 Z2931 121),Z4035⟩,⟨(R u21 Z1083 21),(R u121 Z2102 121),(R Z3260 u123 123),(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u85 Z1158 85),(R u75 Z2203 75),Z3331⟩,⟨Z401,Z1519,Z2373,Z3715⟩,⟨Z619,Z1729,Z2580,Z3897⟩,⟨Z815,Z1958,Z3052,Z4105⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),(R u84 Z1225 84),Z2263,Z3467⟩,⟨Z472,Z1544,Z2395,Z3762⟩,⟨Z698,(R u51 Z1771 51),(R u51 Z2650 51),Z3932⟩,⟨(R u84 Z921 84),(R u101 Z1998 101),(R u121 Z3138 121),Z4131⟩⟩,⟨⟨(R u84 Z181 84),Z1331,(R u101 Z2311 101),Z3569⟩,⟨Z500,(R u91 Z1585 91),Z2432,Z3817⟩,⟨(R u75 Z761 75),(R Z1844 u44 44),(R (R Z2803 u117 117) u120 120),Z3960⟩,⟨(R (R u84 Z1039 84) u92 92),(R Z2060 u120 120),Z3206,Z4167⟩⟩,⟨⟨Z305,(R u85 Z1475 85),Z2346,Z3661⟩,⟨(R u91 (R u75 Z548 75) 91),Z1640,Z2486,Z3866⟩,⟨Z793,(R u37 Z1907 37),(R u121 Z2940 121),Z4041⟩,⟨(R u85 Z1104 85),(R (R Z2138 u44 44) u58 58),Z3293,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1170 85),Z2251,Z3341⟩,⟨Z405,Z1529,Z2379,Z3721⟩,⟨Z645,Z1749,Z2589,Z3908⟩,⟨Z819,(R u37 Z1962 37),(R (R Z3100 u92 92) u123 123),Z4112⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),(R u121 (R u91 Z1265 91) 121),Z2267,Z3505⟩,⟨Z478,Z1550,Z2401,Z3776⟩,⟨Z719,(R u51 Z1782 51),(R u84 Z2688 84),Z3939⟩,⟨Z926,Z2016,Z3166,Z4138⟩⟩,⟨⟨Z185,(R Z1338 u92 92),Z2329,Z3613⟩,⟨Z504,Z1589,(R Z2457 u44 44),Z3830⟩,⟨Z779,Z1866,(R (R Z2830 u53 53) u56 56),Z3970⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2067 57),Z3210,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z331,Z1496,Z2353,Z3668⟩,⟨(R u91 (R u75 Z555 75) 91),Z1652,(R (R (R (R Z2537 u81 81) u97 97) u115 115) u117 117),Z3875⟩,⟨Z797,(R u37 Z1911 37),(R u121 Z2944 121),Z4048⟩,⟨(R u85 Z1110 85),(R (R Z2143 u44 44) u58 58),Z3300,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1196,Z2255,Z3433⟩,⟨(R u65 Z437 65),Z1536,Z2386,Z3737⟩,⟨Z654,Z1753,Z2593,Z3918⟩,⟨Z823,(R u37 Z1974 37),Z3105,Z4116⟩⟩,⟨⟨Z150,(R u121 (R u91 Z1277 91) 121),Z2273,Z3524⟩,⟨Z489,Z1562,Z2413,Z3783⟩,⟨Z724,(R (R Z1815 u97 97) u115 115),Z2753,Z3949⟩,⟨(R (R (R Z957 u17 17) u20 20) u27 27),Z2042,(R Z3183 u58 58),Z4145⟩⟩,⟨⟨Z265,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2335,Z3619⟩,⟨(R u75 Z539 75),(R u91 Z1596 91),(R (R Z2461 u44 44) u64 64),Z3854⟩,⟨Z784,(R u37 Z1879 37),(R u57 Z2924 57),(R (R Z3977 u56 56) u120 120)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2080 57),(R (R Z3234 u59 59) u64 64),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R Z349 u69 69),Z1507,Z2361,Z3689⟩,⟨Z565,(R Z1657 u92 92),Z2553,Z3880⟩,⟨Z807,(R u101 Z1932 101),(R u121 Z2975 121),Z4069⟩,⟨Z1129,Z2167,Z3309,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1145 21),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3325⟩,⟨Z395,Z1515,Z2370,Z3710⟩,⟨(R u75 Z600 75),Z1726,(R Z2566 u58 58),Z3886⟩,⟨Z812,(R u101 Z1938 101),(R u121 Z2980 121),Z4077⟩⟩,⟨⟨Z87,(R u84 Z1219 84),Z2260,Z3458⟩,⟨Z466,Z1541,Z2391,Z3758⟩,⟨Z678,(R Z1761 u97 97),(R (R u51 Z2618 51) u59 59),Z3929⟩,⟨Z901,(R u101 Z1988 101),(R u57 Z3118 57),Z4124⟩⟩,⟨⟨(R u84 Z177 84),(R u28 Z1302 28),(R u37 Z2291 37),Z3563⟩,⟨Z497,Z1582,Z2425,Z3791⟩,⟨(R u75 Z751 75),(R Z1839 u44 44),Z2796,(R (R Z3957 u56 56) u120 120)⟩,⟨(R u84 Z1031 84),Z2052,Z3199,(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨Z290,(R u28 (R (R Z1418 u20 20) u27 27) 28),Z2343,Z3654⟩,⟨(R u75 Z545 75),(R Z1630 u64 64),Z2482,Z3862⟩,⟨Z790,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2932 121),Z4038⟩,⟨(R u21 Z1085 21),(R Z2112 u97 97),(R Z3262 u123 123),(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1159 85),(R u75 Z2205 75),Z3333⟩,⟨Z402,Z1520,Z2374,Z3716⟩,⟨Z621,Z1732,Z2583,Z3901⟩,⟨Z816,(R u37 Z1959 37),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4106⟩⟩,⟨⟨(R u65 Z126 65),(R Z1232 u120 120),Z2264,Z3491⟩,⟨Z474,Z1545,Z2398,Z3763⟩,⟨Z700,(R u51 Z1773 51),(R u51 Z2655 51),(R (R Z3936 u56 56) u120 120)⟩,⟨(R u84 Z923 84),(R u101 Z2000 101),(R u121 Z3143 121),Z4132⟩⟩,⟨⟨Z182,(R Z1335 u92 92),(R u101 Z2317 101),Z3583⟩,⟨Z501,(R u91 Z1586 91),Z2434,Z3820⟩,⟨Z774,Z1845,Z2806,Z3964⟩,⟨(R (R u84 Z1040 84) u92 92),(R Z2062 u120 120),Z3207,(R (R u84 Z1040 84) u92 92)⟩⟩,⟨⟨Z308,(R u85 Z1481 85),Z2347,Z3663⟩,⟨(R u91 (R u75 Z550 75) 91),Z1646,Z2487,Z3868⟩,⟨Z794,(R u37 Z1908 37),(R u121 Z2941 121),Z4042⟩,⟨(R u85 Z1106 85),(R (R Z2140 u44 44) u58 58),Z3294,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1171 85),Z2252,Z3372⟩,⟨(R u1 Z411 1),Z1530,Z2382,Z3722⟩,⟨Z647,Z1750,Z2590,Z3909⟩,⟨Z820,(R u37 Z1969 37),(R (R Z3101 u92 92) u123 123),Z4113⟩⟩,⟨⟨Z141,(R u121 Z1268 121),Z2268,Z3506⟩,⟨Z479,Z1551,Z2406,Z3778⟩,⟨Z720,(R u51 Z1785 51),(R u84 Z2689 84),Z3940⟩,⟨Z929,Z2022,(R (R Z3179 u58 58) u64 64),Z4139⟩⟩,⟨⟨(R u84 Z186 84),(R Z1340 u92 92),Z2330,Z3614⟩,⟨Z505,(R u91 Z1591 91),(R (R Z2458 u44 44) u64 64),Z3833⟩,⟨Z780,Z1867,(R (R (R Z2853 u115 115) u117 117) u120 120),Z3971⟩,⟨(R u85 Z1060 85),(R u57 Z2070 57),Z3211,(R u85 Z1060 85)⟩⟩,⟨⟨Z332,Z1500,Z2354,Z3670⟩,⟨(R u91 (R u75 Z557 75) 91),(R Z1653 u92 92),Z2541,Z3876⟩,⟨Z804,(R u37 Z1913 37),(R (R u121 Z2945 121) u123 123),Z4049⟩,⟨(R u85 Z1111 85),Z2164,Z3302,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1205 u20 20) u56 56),Z2256,Z3437⟩,⟨(R u75 (R u65 Z443 65) 75),Z1537,Z2387,Z3742⟩,⟨(R Z665 u69 69),Z1754,(R u51 Z2600 51),Z3919⟩,⟨Z824,Z1983,(R u57 Z3106 57),(R (R Z4120 u56 56) u120 120)⟩⟩,⟨⟨Z156,Z1288,Z2275,Z3525⟩,⟨Z491,Z1563,Z2414,Z3784⟩,⟨(R Z746 u11 11),(R (R Z1817 u97 97) u115 115),Z2770,Z3950⟩,⟨(R u91 (R u84 Z967 84) 91),Z2044,(R (R Z3184 u58 58) u64 64),Z4146⟩⟩,⟨⟨(R Z270 u5 5),(R u28 Z1406 28),Z2336,Z3620⟩,⟨(R u91 (R u75 Z541 75) 91),(R u91 Z1597 91),Z2465,Z3858⟩,⟨Z785,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2925 57),Z3978⟩,⟨(R u21 Z1077 21),(R u121 Z2093 121),(R (R Z3236 u59 59) u64 64),(R u21 Z1077 21)⟩⟩,⟨⟨(R Z352 u69 69),Z1510,Z2362,Z3690⟩,⟨(R u28 Z582 28),(R Z1658 u92 92),Z2560,Z3881⟩,⟨Z808,(R u101 Z1933 101),(R u121 Z2976 121),Z4070⟩,⟨(R u21 Z1133 21),Z2168,(R Z3314 u120 120),(R u21 Z1133 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
