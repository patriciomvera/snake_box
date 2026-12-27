import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2742999 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117658348077086) (lf 57349) (lf 57349)) (lf 15637815465) (lf 14966989007) (lf 2039929)) (node (node (lf 110512261111943) (lf 136351522422836) (lf 110512261111943) (lf 110512261111943)) (lf 97318390276241) (lf 999917328870719638) (lf 3326211)) (node (node (lf 12147925125) (lf 1925220) (lf 12147925125) (lf 12147925125)) (lf 139101174472885) (lf 1053968771877191842) (lf 3375433)) (node (lf 105014031999119) (lf 56630687883271) (lf 68727060930637) (lf 83572547584016))) (node (node (node (lf 4630585349) (lf 1335363) (lf 4630585349) (lf 4630585349)) (lf 4094042157) (lf 62128917192781) (lf 17249050813)) (node (node (lf 1171471) (lf 13422362691) (lf 1171471) (lf 1171471)) (lf 4228177943) (lf 16980385997) (lf 3473689)) (node (node (lf 118208171548823) (lf 16913358972) (lf 118208171548823) (lf 118208171548823)) (lf 8523341883) (lf 1071984270166999238) (lf 3490135)) (node (lf 123705863938201) (lf 8486466157489704943750) (lf 110620845065368920025317422) (lf 136349106503696))) (node (node (node (lf 2617434119) (lf 16643981347) (lf 2617434119) (lf 2617434119)) (lf 4228243495) (lf 132506252353741) (lf 1153061709118554302)) (node (node (lf 7674638256168252850316) (lf 16913031292) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16711491737) (lf 69825364418591) (lf 3424553)) (node (lf 10268893333) (lf 1441187619047702576) (lf 66528037642341) (lf 3506535)) (node (lf 29139809902597) (lf 936859236700815496) (lf 1974385) (lf 126454038577176))) (node (node (node (lf 40133852209159) (lf 15771959336) (lf 40133852209159) (lf 40133852209159)) (lf 62125695688745) (lf 1728709) (lf 141304224751809)) (node (node (lf 29139004497941) (lf 14362173526) (lf 29139004497941) (lf 29139004497941)) (lf 35738222026781) (lf 9371954918371161194702) (lf 3473719)) (node (lf 1286173) (lf 1613893) (lf 136905372803273) (lf 3424633)) (node (lf 127005338427527) (lf 12249124497688531337228) (lf 9445818464107209818288) (lf 10469802012)))) (node (node (node (node (lf 1204357) (lf 10604077086) (lf 1204357) (lf 1204357)) (lf 1433773) (lf 16040714439) (lf 17114833147)) (node (node (lf 110511187370117) (lf 13087801408) (lf 110511187370117) (lf 110511187370117)) (lf 132504104607889) (lf 2056411) (lf 3482023)) (node (node (lf 47830433718291) (lf 17046683748) (lf 47830433718291) (lf 47830433718291)) (lf 139100905971869) (lf 61029808136231) (lf 3539273)) (node (lf 8191210140627843104910) (lf 118211393167559) (lf 110016824868412175078228012) (lf 92368640737296))) (node (node (node (lf 10000343173) (lf 14362001443) (lf 10000343173) (lf 10000343173)) (lf 12685025453) (lf 62127843385361) (lf 69826438225983)) (node (node (lf 96217938927759) (lf 15033172035) (lf 96217938927759) (lf 96217938927759)) (lf 20804059158) (lf 1135030266031079580) (lf 3359007)) (node (node (lf 711652314142883974) (lf 138554572243056) (lf 711652314142883974) (lf 711652314142883974)) (lf 140200686117051) (lf 1071983720075411622) (lf 3375457)) (node (lf 8265006124671624773784) (lf 12101532530700077023300) (lf 132507192058063) (lf 86871619387416))) (node (node (node (lf 10134560903) (lf 17046683683) (lf 10134560903) (lf 10134560903)) (lf 11879702695) (lf 132505178546321) (lf 141304359002361)) (node (node (lf 1543675923) (lf 123158724870216) (lf 1543675923) (lf 1543675923)) (lf 4228358203) (lf 140202833862871) (lf 3162411)) (node (lf 10268876937) (lf 12953575613) (lf 66527500738601) (lf 3244399)) (node (lf 88255274414894044026257412) (lf 12175328519692063703106) (lf 13577312605488510992432) (lf 136349643374616))) (node (node (node (lf 40133852209157) (lf 139649252048936) (lf 40133852209157) (lf 40133852209157)) (lf 62125695672361) (lf 1761367) (lf 141303956250817)) (node (node (lf 99516071190675) (lf 138552827412566) (lf 99516071190675) (lf 99516071190675)) (lf 68723839311925) (lf 193520556818512) (lf 3350935)) (node (lf 10537361549) (lf 11953940561512599404548) (lf 1080992019110232232) (lf 3539321)) (node (lf 1384489) (lf 1679557) (lf 2056403) (lf 131951865233436)))) (node (node (node (node (lf 1335431) (lf 138549069316126) (lf 1335431) (lf 1335431)) (lf 1433763) (lf 16040714383) (lf 17114816699)) (node (node (lf 7379454317793297612932) (lf 12885721152) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12148170899) (lf 1843419) (lf 3178761)) (node (node (lf 47830433718279) (lf 136354877866086) (lf 47830433718279) (lf 47830433718279)) (lf 4362592315) (lf 13208364209916567142438) (lf 3293515)) (node (lf 88521357631633) (lf 118210990497927) (lf 1080994218401956012) (lf 109960827043856))) (node (node (node (lf 11074117765) (lf 819235) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 132505178595529) (lf 1720444884026638398)) (node (node (lf 113811198828687) (lf 15435874371) (lf 113811198828687) (lf 113811198828687)) (lf 12953493657) (lf 53332690034719) (lf 3227941)) (node (node (lf 963857191810515078) (lf 139654889193596) (lf 963857191810515078) (lf 963857191810515078)) (lf 140200551866527) (lf 57731273498697) (lf 3490145)) (node (lf 319523) (lf 12101532530700077006856) (lf 132507191861423) (lf 98966247473176))) (node (node (node (lf 13355835527) (lf 11274838056) (lf 13355835527) (lf 13355835527)) (lf 12819226791) (lf 8855446076609906933904) (lf 141304358969585)) (node (node (lf 12013723795) (lf 15772221512) (lf 12013723795) (lf 12013723795)) (lf 12685107355) (lf 140202833862815) (lf 3309867)) (node (lf 50029859676187) (lf 9445602264933595480224) (lf 62129453998121) (lf 3375473)) (node (lf 3154452519) (lf 1695939) (lf 132507192074417) (lf 10940022812))) (node (node (node (lf 40134926016521) (lf 109963242962996) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446953) (lf 1540282755446259734) (lf 9482761497348356702400)) (node (node (lf 12147925139) (lf 15033262176) (lf 12147925139) (lf 12147925139)) (lf 68723570810909) (lf 193520556818512) (lf 3473729)) (node (lf 12684861581) (lf 13758931077) (lf 1941739) (lf 3391869)) (node (lf 26940786647049) (lf 15906480269) (lf 1728691) (lf 10603487262)))) (node (node (node (node (lf 873787397950718084) (lf 12080021539) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925307) (lf 62127843434569) (lf 17249050875)) (node (node (lf 95118293082253) (lf 131954281152576) (lf 95118293082253) (lf 95118293082253)) (lf 12685058227) (lf 16980336797) (lf 3277077)) (node (node (lf 5838659591) (lf 16108052592) (lf 5838659591) (lf 5838659591)) (lf 4362592287) (lf 131407143526599) (lf 3244369)) (node (lf 106113677910161) (lf 127007486173319) (lf 62129856897103) (lf 126453501706256))) (node (node (node (lf 1105927) (lf 1335403) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 132505178595473) (lf 141304358887647)) (node (node (lf 97317584773257) (lf 16107724912) (lf 97317584773257) (lf 97317584773257)) (lf 16711590041) (lf 69825498701903) (lf 3309863)) (node (lf 153933305790484) (lf 9371810785588751483038) (lf 62129454243881) (lf 3539301)) (node (lf 1859747) (lf 114912455614601) (lf 140203773255855) (lf 109961363914776))) (node (node (node (lf 7305658333200028598407) (lf 123156577386536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452239) (lf 1728659) (lf 141304358904001)) (node (node (lf 1220629) (lf 139651399532616) (lf 1220629) (lf 1220629)) (lf 12550824091) (lf 140202699579599) (lf 3391797)) (node (lf 120407194837147) (lf 1614019) (lf 132506789404841) (lf 3506545)) (node (lf 6912598055) (lf 1925339) (lf 141303419314353) (lf 13087506460))) (node (node (node (lf 84122371432583) (lf 126455917625396) (lf 84122371432583) (lf 84122371432583)) (lf 97318524493969) (lf 122060220809414) (lf 3227907)) (node (node (lf 12147957909) (lf 138553498501216) (lf 12147957909) (lf 12147957909)) (lf 139101174472891) (lf 17248821457) (lf 3178821)) (node (lf 10551960982613777399830) (lf 56630687899719) (lf 1941613) (lf 3441023)) (node (lf 10920940892388331929608) (lf 7449731143) (lf 991285) (lf 105563719991326))))) (node (node (node (node (node (lf 155655) (lf 123155906297886) (lf 155655) (lf 155655)) (lf 8560081976655523119240) (lf 16040730831) (lf 25233924200)) (node (node (lf 84122371432581) (lf 138550545711156) (lf 84122371432581) (lf 84122371432581)) (lf 106114751766673) (lf 1794139) (lf 3350935)) (node (node (lf 6641530511650192507012) (lf 16107044964) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 139101174472877) (lf 59930162274341) (lf 3424585)) (node (lf 7010483411371519295630) (lf 98530627489893313900199942) (lf 68727060930605) (lf 85771570872336))) (node (node (node (lf 4630683653) (lf 1597603) (lf 4630683653) (lf 4630683653)) (lf 7315267629) (lf 53331750395921) (lf 16980484285)) (node (node (lf 9961593105863934074886) (lf 13423370312) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 170428463366166) (lf 2072781) (lf 3490073)) (node (node (lf 118207768879239) (lf 17046683755) (lf 118207768879239) (lf 118207768879239)) (lf 8523341871) (lf 1071984270166999206) (lf 3539287)) (node (lf 123705863905425) (lf 1646665) (lf 110621361578709332567638062) (lf 138548129792016))) (node (node (node (lf 4764917767) (lf 16644333688) (lf 4764917767) (lf 4764917767)) (lf 7449468967) (lf 132505178579089) (lf 1153061709118423230)) (node (node (lf 7674638256168252850312) (lf 17046683715) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 105565197238424) (lf 123710025195735) (lf 3457321)) (node (lf 10805780631) (lf 175926223028284) (lf 62129454227529) (lf 3539303)) (node (lf 55528894308389) (lf 1044945627757707400) (lf 62129856716849) (lf 10201423896))) (node (node (node (lf 40134925950983) (lf 131952670539816) (lf 40134925950983) (lf 40134925950983)) (lf 35737416622097) (lf 1728661) (lf 141304224686273)) (node (node (lf 29138736029701) (lf 15772336214) (lf 29138736029701) (lf 29138736029701)) (lf 68723839311931) (lf 8265145767599913156766) (lf 3506487)) (node (lf 15944730714125) (lf 55530505183301) (lf 136905372803241) (lf 3449251)) (node (lf 783718705347707014) (lf 14027432133) (lf 9445818464106941382832) (lf 126454307012636)))) (node (node (node (node (lf 1335429) (lf 15771877406) (lf 1335429) (lf 1335429)) (lf 1417379) (lf 13893165199) (lf 16980599003)) (node (node (lf 110511187435657) (lf 109964048269376) (lf 110511187435657) (lf 110511187435657)) (lf 7084346957107568115856) (lf 1794203) (lf 3514795)) (node (node (lf 2080579607) (lf 15435915366) (lf 2080579607) (lf 2080579607)) (lf 7084401006900703232156) (lf 1612349146718330950) (lf 3162443)) (node (lf 8191210140627843072142) (lf 127007486189767) (lf 139104396091597) (lf 98965710602256))) (node (node (node (lf 11074084997) (lf 14362632278) (lf 11074084997) (lf 11074084997)) (lf 11879686285) (lf 62128917192721) (lf 210015244632158)) (node (node (lf 113810124972175) (lf 15033983072) (lf 113810124972175) (lf 113810124972175)) (lf 170428463366166) (lf 1826911) (lf 3490079)) (node (node (lf 963857191877664914) (lf 139654083887216) (lf 963857191877664914) (lf 963857191877664914)) (lf 106115691307167) (lf 1908841) (lf 3408225)) (node (lf 8265006124671624773776) (lf 12101424440460528091144) (lf 132507192058031) (lf 10200834072))) (node (node (node (lf 11208302727) (lf 17046986878) (lf 11208302727) (lf 11208302727)) (lf 12819243183) (lf 132506252353681) (lf 141304359002353)) (node (node (lf 1812127763) (lf 13422592072) (lf 1812127763) (lf 1812127763)) (lf 4094124059) (lf 123710025162911) (lf 3195179)) (node (lf 720660063086346376) (lf 12953575585) (lf 57731139051561) (lf 3285391)) (node (lf 99517413499013) (lf 1695949) (lf 13577312605488242360368) (lf 138548666662936))) (node (node (node (lf 40134925950981) (lf 105565196386356) (lf 40134925950981) (lf 40134925950981)) (lf 35737416605713) (lf 188022797295686) (lf 141303956119745)) (node (node (lf 10268876947) (lf 139652339056726) (lf 10268876947) (lf 10268876947)) (lf 35738221912093) (lf 193520556818512) (lf 3375425)) (node (lf 12684861595) (lf 13758963909) (lf 1117020816129196200) (lf 3187075)) (node (lf 26940786663433) (lf 13758931085) (lf 2056371) (lf 136349911810076)))) (node (node (node (node (lf 1597575) (lf 139648580960286) (lf 1597575) (lf 1597575)) (lf 1532079) (lf 8781650092566125265038) (lf 9372081034554964132026)) (node (node (lf 86321394720901) (lf 126456722931776) (lf 86321394720901) (lf 86321394720901)) (lf 837768498751226002) (lf 16980386011) (lf 3211529)) (node (node (lf 5838675991) (lf 138553901154406) (lf 5838675991) (lf 5838675991)) (lf 35738356244511) (lf 128108608643271) (lf 3342667)) (node (lf 106113677910173) (lf 127007083520135) (lf 1135037413930401964) (lf 117657408552976))) (node (node (node (lf 13221601413) (lf 1335396) (lf 13221601413) (lf 13221601413)) (lf 15906218125) (lf 114912858284177) (lf 1720444884026638398)) (node (node (lf 927837190414786694) (lf 15436636262) (lf 927837190414786694) (lf 927837190414786694)) (lf 16711688373) (lf 53332690001999) (lf 3309861)) (node (lf 1253401) (lf 140200551768223) (lf 57731273498665) (lf 3514795)) (node (lf 1351843) (lf 114912455614661) (lf 140203773452495) (lf 105563317338136))) (node (node (node (lf 11208417415) (lf 13087604776) (lf 11208417415) (lf 11208417415)) (lf 11745419407) (lf 8855446076609772716176) (lf 141304358969569)) (node (node (lf 12013756563) (lf 131954818023496) (lf 12013756563) (lf 12013756563)) (lf 12819325107) (lf 140202699612375) (lf 3326251)) (node (lf 50029725442067) (lf 1597507) (lf 66527500509225) (lf 3441009)) (node (lf 2751782919) (lf 1794255) (lf 141303419363537) (lf 92369446043676))) (node (node (node (lf 40134926082057) (lf 117659824472116) (lf 40134926082057) (lf 40134926082057)) (lf 62125695639569) (lf 1540282755446259734) (lf 3162371)) (node (node (lf 86321931657349) (lf 15772418144) (lf 86321931657349) (lf 86321931657349)) (lf 68723570745373) (lf 23623114832) (lf 3506497)) (node (lf 6936696433977169445004) (lf 918844288368394372) (lf 1958123) (lf 3416479)) (node (lf 10920688686960707141640) (lf 1695823) (lf 137454121795762) (lf 10940039198)))) (node (node (node (node (lf 1089541) (lf 12080930868) (lf 1089541) (lf 1089541)) (lf 1053944579064430754) (lf 62128917192783) (lf 16980599021)) (node (node (lf 112710479126669) (lf 136352327729216) (lf 112710479126669) (lf 112710479126669)) (lf 12148170901) (lf 1843405) (lf 3375385)) (node (node (lf 87421443301523) (lf 16643981419) (lf 87421443301523) (lf 87421443301523)) (lf 8523358271) (lf 131407143526567) (lf 3359063)) (node (lf 123705863954577) (lf 127008023044231) (lf 62129856897071) (lf 9664552976))) (node (node (node (lf 2617319431) (lf 1925283) (lf 2617319431) (lf 2617319431)) (lf 4228259887) (lf 123709085556937) (lf 141304358887615)) (node (node (lf 6493974569610265067656) (lf 16643981379) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12953395353) (lf 69825498701855) (lf 3326247)) (node (lf 1261021641035644936) (lf 1581121) (lf 66527500755017) (lf 3359079)) (node (lf 1351717) (lf 114912455598217) (lf 9372026984762366017710) (lf 117657945423896))) (node (node (node (lf 1122313) (lf 11275108392) (lf 1122313) (lf 1122313)) (lf 8781505959783715618958) (lf 14698602707) (lf 141304358772929)) (node (node (lf 15944596496403) (lf 123159664394326) (lf 15944596496403) (lf 15944596496403)) (lf 9224227824150620029082) (lf 122609976598687) (lf 3522869)) (node (lf 102815008776339) (lf 1630403) (lf 136904835915977) (lf 3539313)) (node (lf 6912532487) (lf 1053962173398220994) (lf 9445818464107210014928) (lf 109961632350236))) (node (node (node (lf 92918464454791) (lf 12080472116) (lf 92918464454791) (lf 92918464454791)) (lf 106114751783057) (lf 122060220809366) (lf 3252619)) (node (node (lf 99516339626117) (lf 139653010145376) (lf 99516339626117) (lf 99516339626117)) (lf 103916399665309) (lf 15101206689) (lf 3227975)) (node (lf 10551960982613777367054) (lf 47833655336967) (lf 68727060930661) (lf 3473791)) (node (lf 10920940892388331913224) (lf 5302181903) (lf 1024101) (lf 10603749406))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10604019742) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 385069) (lf 14027448463) (lf 17249018089)) (node (node (lf 92918464454789) (lf 139650057355316) (lf 92918464454789) (lf 92918464454789)) (lf 132504104607917) (lf 190221820583962) (lf 3416479)) (node (node (lf 1237015) (lf 16643981412) (lf 1237015) (lf 1237015)) (lf 103915996946589) (lf 13134568226422339960868) (lf 3457353)) (node (lf 8191075032088930599054) (lf 98531217785703672605851654) (lf 68726792429613) (lf 86871082516496))) (node (node (node (lf 4630814725) (lf 13422362659) (lf 4630814725) (lf 4630814725)) (lf 7315365933) (lf 62128917192777) (lf 1153060609606910140)) (node (node (lf 87420906365063) (lf 14362001475) (lf 87420906365063) (lf 87420906365063)) (lf 20804255782) (lf 1679517) (lf 3522841)) (node (node (lf 118208171532435) (lf 17047576702) (lf 118208171532435) (lf 118208171532435)) (lf 8523341855) (lf 1044962122311188646) (lf 3359067)) (node (lf 123708011454609) (lf 40136939708425) (lf 110621361574202983892762670) (lf 139647641436176))) (node (node (node (lf 4765048839) (lf 16912449571) (lf 4765048839) (lf 4765048839)) (lf 7449600047) (lf 132506252353737) (lf 1153061708313116862)) (node (node (lf 7674638256168252833928) (lf 17047249022) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 136352328122520) (lf 140202833862875) (lf 3506473)) (node (lf 10268893321) (lf 175926223028272) (lf 62129454227497) (lf 3309933)) (node (lf 55528088969221) (lf 1044949476249747592) (lf 62129454063665) (lf 15771828248))) (node (node (node (lf 13745036271621) (lf 136350717116456) (lf 13745036271621) (lf 13745036271621)) (lf 62126769446959) (lf 1613973) (lf 141304224555201)) (node (node (lf 10182836931262867980292) (lf 131955757547606) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 35738221977645) (lf 9371954918371161129118) (lf 3522871)) (node (lf 33537051025429) (lf 42336097181701) (lf 136904835670185) (lf 3473785)) (node (lf 1035923583082487970) (lf 1712333) (lf 9445818463007429755056) (lf 10469859356)))) (node (node (node (node (lf 1597573) (lf 131951999451166) (lf 1597573) (lf 1597573)) (lf 1532077) (lf 16040845519) (lf 16980598971)) (node (node (lf 110512261177481) (lf 117660629778496) (lf 110512261177481) (lf 110512261177481)) (lf 8855301943827497320616) (lf 16846151899) (lf 3547567)) (node (node (lf 47830836387863) (lf 15772467302) (lf 47830836387863) (lf 47830836387863)) (lf 9298023808194401632412) (lf 1612349146718330918) (lf 3195211)) (node (lf 8191210140077751713934) (lf 113812943986823) (lf 139104396091565) (lf 105562780467216))) (node (node (node (lf 13221568645) (lf 15033172003) (lf 13221568645) (lf 13221568645)) (lf 15906250925) (lf 101553310987325458780586000) (lf 210015244632126)) (node (node (lf 113811198713999) (lf 819267) (lf 113811198713999) (lf 113811198713999)) (lf 170428463366166) (lf 53332690034775) (lf 3522847)) (node (node (lf 963853893275631750) (lf 138555109113976) (lf 963853893275631750) (lf 963853893275631750)) (lf 140200686117039) (lf 62129454243941) (lf 3440993)) (node (lf 8265006124671490523280) (lf 12101532526851584983048) (lf 140203907735759) (lf 10939990040))) (node (node (node (lf 13355786375) (lf 98967321215016) (lf 13355786375) (lf 13355786375)) (lf 11879702671) (lf 8855446076609906966728) (lf 141304359002337)) (node (node (lf 10134659219) (lf 126457259802696) (lf 10134659219) (lf 10134659219)) (lf 4228341787) (lf 140202833862863) (lf 3244331)) (node (lf 1269787) (lf 141300197744801) (lf 66528037642313) (lf 3309935)) (node (lf 774711505958748292) (lf 1679555) (lf 13577312604388730732592) (lf 139648178307096))) (node (node (node (lf 22541666230281) (lf 12080144436) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446957) (lf 188022797295638) (lf 9482770506746634698944)) (node (node (lf 99516339626131) (lf 15033204832) (lf 99516339626131) (lf 99516339626131)) (lf 68723839311917) (lf 23623114846) (lf 3408193)) (node (lf 12684894365) (lf 112713432342661) (lf 893035) (lf 3219847)) (node (lf 57727649128487) (lf 1941709) (lf 1859795) (lf 138548935098396)))) (node (node (node (node (lf 1335443) (lf 11274616867) (lf 1335443) (lf 1335443)) (lf 1925295) (lf 1712209) (lf 2072701)) (node (node (lf 95117487743109) (lf 12885778496) (lf 95117487743109) (lf 95117487743109)) (lf 1482805) (lf 2072795) (lf 3326217)) (node (node (lf 5838659603) (lf 139653412798566) (lf 5838659603) (lf 5838659603)) (lf 69823350956091) (lf 131407277777095) (lf 3391821)) (node (lf 88521357598865) (lf 127008023109831) (lf 1957999) (lf 123154966773776))) (node (node (node (lf 13221798021) (lf 15435874339) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488437388) (lf 132506252353743) (lf 141304358985967)) (node (node (lf 1187857) (lf 1925187) (lf 1187857) (lf 1187857)) (lf 12148088985) (lf 69825498701911) (lf 3211559)) (node (lf 13745439023113) (lf 864796144299262110) (lf 66528037642343) (lf 3539297)) (node (lf 1368227) (lf 128106595147973) (lf 140203773452463) (lf 10201096216))) (node (node (node (lf 13355901063) (lf 109962437656616) (lf 13355901063) (lf 13355901063)) (lf 16040452263) (lf 1761491) (lf 141304358969537)) (node (node (lf 14161240211) (lf 136352864600136) (lf 14161240211) (lf 14161240211)) (lf 12819325083) (lf 122610245099679) (lf 3178801)) (node (lf 87421711769747) (lf 565315) (lf 136905372803303) (lf 3457393)) (node (lf 6912548903) (lf 1925327) (lf 132507057856689) (lf 98966515908636))) (node (node (node (lf 79790579942186610048679940) (lf 123157382692916) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 62126769446929) (lf 118211661586583) (lf 3187075)) (node (node (lf 10537345173) (lf 131956428636256) (lf 10537345173) (lf 10537345173)) (lf 95509714816837451367415836) (lf 17248821471) (lf 3522881)) (node (lf 1302559) (lf 1630279) (lf 1925347) (lf 3359103)) (node (lf 10920940892388331929636) (lf 7449747535) (lf 1024121) (lf 92369580261406)))) (node (node (node (node (lf 1409359877) (lf 12885426211) (lf 1409359877) (lf 1409359877)) (lf 1417261) (lf 53331750412305) (lf 16980598973)) (node (node (lf 112711552868493) (lf 138551351017536) (lf 112711552868493) (lf 112711552868493)) (lf 12685058197) (lf 2072801) (lf 3408153)) (node (node (lf 118207768879251) (lf 16644923512) (lf 118207768879251) (lf 118207768879251)) (lf 69823350956079) (lf 127008828350631) (lf 3424599)) (node (lf 123708011454623) (lf 7896134315035445444742) (lf 69826572574799) (lf 15771762704))) (node (node (node (lf 4764803079) (lf 16107044899) (lf 4764803079) (lf 4764803079)) (lf 3288719375) (lf 132505178579145) (lf 140203773386943)) (node (node (lf 7674566190327676371080) (lf 16644595832) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16711688361) (lf 69825364451415) (lf 3375401)) (node (lf 153933305790472) (lf 35738356260913) (lf 66527500754985) (lf 3424615)) (node (lf 29140078370853) (lf 128106595131529) (lf 8855513644349823500462) (lf 123155503644696))) (node (node (node (lf 22541129293831) (lf 126455112319016) (lf 22541129293831) (lf 22541129293831)) (lf 1450033) (lf 14430134419) (lf 141304224751857)) (node (node (lf 29138736029715) (lf 14362116182) (lf 29138736029715) (lf 29138736029715)) (lf 1548349) (lf 140202699579551) (lf 3359031)) (node (lf 981886983952629915) (lf 1728707) (lf 136904835915945) (lf 3252619)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 9445818464107210014896) (lf 117658213859356))) (node (node (node (lf 110510650499207) (lf 15772057652) (lf 110510650499207) (lf 110510650499207)) (lf 132504104607919) (lf 118211594469526) (lf 3260675)) (node (node (lf 10537312389) (lf 15435874404) (lf 10537312389) (lf 10537312389)) (lf 139100906021045) (lf 17248821409) (lf 3293511)) (node (lf 105014166282391) (lf 56629748359175) (lf 62129722662989) (lf 3506559)) (node (lf 11879653543) (lf 100949364644900102929432590) (lf 1024053) (lf 13087522846))))) (node (node (node (node (node (lf 1106053) (lf 126454441230366) (lf 1106053) (lf 1106053)) (lf 10994736881380318609442) (lf 14966972615) (lf 17181909224)) (node (node (lf 110510650499205) (lf 12885450816) (lf 110510650499205) (lf 110510650499205)) (lf 132503030833297) (lf 1827035) (lf 3449251)) (node (node (lf 1677910035) (lf 16912449636) (lf 1677910035) (lf 1677910035)) (lf 139100905971885) (lf 1892455) (lf 3490121)) (node (lf 8191210140627843104918) (lf 98531217821735768159698950) (lf 110016824881924623630434348) (lf 10939924496))) (node (node (node (lf 9463472261) (lf 13423108168) (lf 9463472261) (lf 9463472261)) (lf 11879686309) (lf 53331750363153) (lf 2089087)) (node (node (lf 113809185431687) (lf 14362894422) (lf 113809185431687) (lf 113809185431687)) (lf 20804255766) (lf 2072733) (lf 3522845)) (node (node (lf 118208171532423) (lf 136355548954736) (lf 118208171532423) (lf 118208171532423)) (lf 106115691405471) (lf 1071984270166769830) (lf 3318163)) (node (lf 7084274890716363292816) (lf 44535120453641) (lf 140203907735783) (lf 85772107743256))) (node (node (node (lf 9597689991) (lf 16912769148) (lf 9597689991) (lf 9597689991)) (lf 7449468943) (lf 123709085524113) (lf 1148555359906676926)) (node (node (lf 1204243) (lf 117661166649416) (lf 1204243) (lf 1204243)) (lf 1531963) (lf 123710025162959) (lf 3522857)) (node (lf 10805780629) (lf 175926223011888) (lf 66527500738633) (lf 3211631)) (node (lf 88255274378863047984037892) (lf 1044949476249731208) (lf 13577312605488510992464) (lf 131951596797976))) (node (node (node (lf 22541666164741) (lf 138549740404776) (lf 22541666164741) (lf 22541666164741)) (lf 35737416605737) (lf 14094467220) (lf 141303956250849)) (node (node (lf 86321931657363) (lf 136353804124246) (lf 86321931657363) (lf 86321931657363)) (lf 35738221977629) (lf 1843297) (lf 3277117)) (node (lf 1279055281468424212) (lf 55530236715013) (lf 1117024664621465768) (lf 3506553)) (node (lf 1035920284480454790) (lf 14027432077) (lf 2056419) (lf 15771861020)))) (node (node (node (node (lf 1204359) (lf 136350046027806) (lf 1204359) (lf 1204359)) (lf 1925293) (lf 14966972559) (lf 17114816731)) (node (node (lf 6198790635083801870468) (lf 123158187999296) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12550840499) (lf 14967070875) (lf 3383707)) (node (node (lf 1677910023) (lf 131956831289446) (lf 1677910023) (lf 1677910023)) (lf 1564735) (lf 1612345848116068390) (lf 3244363)) (node (lf 88521357631641) (lf 127008023060679) (lf 132507057627309) (lf 13087408144))) (node (node (node (lf 10000375941) (lf 15033720928) (lf 10000375941) (lf 10000375941)) (lf 11611185293) (lf 123709085573321) (lf 210015244501054)) (node (node (lf 113810124955783) (lf 1597540) (lf 113810124955783) (lf 113810124955783)) (lf 12953493673) (lf 69825498701915) (lf 3178789)) (node (node (lf 963857191877664902) (lf 139654620758136) (lf 963857191877664902) (lf 963857191877664902)) (lf 140200686117023) (lf 66527500755045) (lf 3473761)) (node (lf 303139) (lf 12101532530700077023240) (lf 140203907735727) (lf 92369177608216))) (node (node (node (lf 11208351879) (lf 105564391079976) (lf 11208351879) (lf 11208351879)) (lf 16040468655) (lf 8855446076609906966672) (lf 141304359002305)) (node (node (lf 10403111059) (lf 13422649416) (lf 10403111059) (lf 10403111059)) (lf 12819341499) (lf 123710025097375) (lf 3260715)) (node (lf 32437673631771) (lf 12953559217) (lf 66528037642281) (lf 3342703)) (node (lf 1368103) (lf 1925325) (lf 132507192107241) (lf 86871887822876))) (node (node (node (lf 40133852274697) (lf 13087703092) (lf 40133852274697) (lf 40133852274697)) (lf 35737416572945) (lf 188022327394326) (lf 9482770504547611443392)) (node (node (lf 10537312403) (lf 126458870415456) (lf 10537312403) (lf 10537312403)) (lf 68723839311901) (lf 193520556818512) (lf 3440961)) (node (lf 10537312397) (lf 13490495621) (lf 909419) (lf 3375485)) (node (lf 57727112241161) (lf 1679501) (lf 1859763) (lf 139648446742556)))) (node (node (node (node (lf 1597587) (lf 11275624488) (lf 1597587) (lf 1597587)) (lf 1532067) (lf 53331750412361) (lf 208915598770236)) (node (node (lf 112709673787525) (lf 15772155968) (lf 112709673787525) (lf 112709673787525)) (lf 1387141674136010772) (lf 1794205) (lf 3293455)) (node (node (lf 5838725143) (lf 16107044971) (lf 5838725143) (lf 5838725143)) (lf 4362592303) (lf 128108608413863) (lf 3359055)) (node (lf 123705863954585) (lf 118211393151111) (lf 69826572574823) (lf 9664495632))) (node (node (node (lf 7231862348606289805445) (lf 15436374118) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433647) (lf 123709085573265) (lf 141304358985951)) (node (node (lf 44533509398537) (lf 16107044931) (lf 44533509398537) (lf 44533509398537)) (lf 16711590057) (lf 53332690001951) (lf 3227943)) (node (lf 1261021641035644936) (lf 1144019871287689390) (lf 62129454243913) (lf 3391845)) (node (lf 1466531) (lf 110514274869385) (lf 131407143362735) (lf 13087473688))) (node (node (node (lf 13356032135) (lf 117659019165736) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 1794259) (lf 141304358904033)) (node (node (lf 7748434236364146507923) (lf 138551887888456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16845889723) (lf 140202699612319) (lf 3211569)) (node (lf 102815008792731) (lf 581699) (lf 132506789404873) (lf 3482023)) (node (lf 3154436103) (lf 1794243) (lf 141303419314385) (lf 105563585773596))) (node (node (node (lf 79791760605864921497911300) (lf 12080414772) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 91882494582086001678942224) (lf 122609976533143) (lf 3195139)) (node (node (lf 10268876933) (lf 136354475212896) (lf 10268876933) (lf 10268876933)) (lf 106115557187765) (lf 15101321377) (lf 3547567)) (node (lf 10551816850382935736334) (lf 47834058006599) (lf 2056427) (lf 3383707)) (node (lf 10920940888539839889416) (lf 6375989319) (lf 991333) (lf 98966650126366)))) (node (node (node (node (lf 2483101701) (lf 12886237248) (lf 2483101701) (lf 2483101701)) (lf 3288703013) (lf 53331750395977) (lf 17249050861)) (node (node (lf 918828892453707908) (lf 139650862661696) (lf 918828892453707908) (lf 918828892453707908)) (lf 846776247694688404) (lf 1843357) (lf 3424537)) (node (node (lf 87421443301511) (lf 16912449643) (lf 87421443301511) (lf 87421443301511)) (lf 69823350956063) (lf 131407143297191) (lf 3473751)) (node (lf 88521223381137) (lf 8486430125394151096454) (lf 69826572574767) (lf 131951059927056))) (node (node (node (lf 4764852231) (lf 16107462768) (lf 4764852231) (lf 4764852231)) (lf 7449485359) (lf 114912724066449) (lf 1153061709118554334)) (node (node (lf 7674638247921714299016) (lf 16912449603) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16711688345) (lf 69825364418639) (lf 3408169)) (node (lf 153933305774088) (lf 1441187619047702576) (lf 57731273269289) (lf 3457383)) (node (lf 55528357437477) (lf 1044949476249747652) (lf 9372026984762365821102) (lf 10201366552))) (node (node (node (lf 22541666164743) (lf 11275165736) (lf 22541666164743) (lf 22541666164743)) (lf 35737416622121) (lf 14698569875) (lf 141304224751841)) (node (node (lf 15944596496389) (lf 126458199326806) (lf 15944596496389) (lf 15944596496389)) (lf 35738222026805) (lf 140202699514015) (lf 3424567)) (node (lf 981886983818403986) (lf 1859779) (lf 128108608430249) (lf 3375481)) (node (lf 127005338443943) (lf 7315497029) (lf 8892402629997261095088) (lf 123155772080156))) (node (node (node (lf 110511187370119) (lf 131953475846196) (lf 110511187370119) (lf 110511187370119)) (lf 132503030849681) (lf 122060220711062) (lf 3293443)) (node (node (lf 12147990677) (lf 876644) (lf 12147990677) (lf 12147990677)) (lf 106115557138605) (lf 1153045214564843680) (lf 3342663)) (node (lf 105014166282383) (lf 56630687948871) (lf 62129722662957) (lf 3539327)) (node (lf 11342766217) (lf 14027448519) (lf 827445) (lf 109961766567966))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11aa499c3190685 0x20c00c493586f2 0x1d8c396493780f2 0x13b449dc69f1273) (w 0x24fe192862e927b 0xca6194832d0435 0x250603f80890031 0x11c239bc7730e6d)) (q (w 0x4f434d868f0e36 0x11c24a2c4b71287 0x136423c4947896e 0x252e3bb871a9293) (w 0x1c7c344873f0a1d 0x14fc0ea84710d13 0x1ddc36e494d86f2 0xa9c4a8c69b129f))) (q (q (w 0x24fa4aac13912a7 0x1dcc3b849578976 0x17c033800492b3 0xc8c0e882a492b7) (w 0x1abc36681c7040e 0x19cc33c86750cf6 0x964059495d800a 0x257e2f785228167)) (q (w 0x2fa4b0c5970c59 0x258e1ed809f014e 0x1a6a4b2c5e90c7d 0x25a623689679296) (w 0x25b6037896b827a 0x1c7434387790c5d 0x25c608b82a692df 0x1dd24b9c12108f5)))) (q (q (q (w 0x47c00c49758eee 0xdbc23349778236 0x4344a349798202 0x226c160884e928f) (w 0x198432f888e92f7 0xad4158884e92fb 0xc9c195821a92ff 0xcae3b986ec864f)) (q (w 0x22724c0c2bf12f5 0x227a4c1c6550c92 0x26164c189310cc2 0x25ec4c082bb10c9) (w 0x25ee3bb87288577 0x262627889878eea 0x262e15a82b910c9 0x156c4c6c6490c0d))) (q (q (w 0x23ec46488f911ee 0xe4402c498f91de 0x24bc327889a9323 0x1c7a4c9c985125a) (w 0x1c6a4cac73f0eae 0x1ccc398499792f6 0x13c44cdc6f31333 0x267e19586d8933b)) (q (w 0x1f224d0c38f08f9 0xaec3d787b3057a 0x268e265847a8577 0x1eca4d2c68b0ef9) (w 0x25fe4bf87af055e 0x262c42682c11101 0x269e30486249317 0x13744d4c39108fd))))) (q (q (q (q (w 0x26b618d862e9357 0x1baa4d7c7770dd5 0xd1415289b1929e 0x26d63bb87509367) (w 0x3e444049b78e76 0x1b4439387109373 0x624ddc2070792 0xfec23549bd81e2)) (q (w 0x27061c88018937f 0x1b4e10386830da5 0x24fa4b9c4dd12e5 0xf6a4e1c4ef130e) (w 0xd124e2c497094a 0xf8c1e249c79336 0x1dcc36c49c98786 0x210c45e80189397))) (q (q (w 0x27361c8847c917b 0x273e3e385410f7d 0xd1a4e8c9af0ee9 0xd6c4e0499f933e) (w 0x1d863b187609383 0x1ddc39d49d38dde 0x275e160886893ab 0x13fa368c6d1040d)) (q (w 0x1dd24ecc19709a2 0xfa41ed4775936a 0x27444b049b5890e 0x1a3c38d846c93b7) (w 0x13c44efc72913bb 0x48c08e801893c3 0x1fcc3fe801893c7 0x484091811d0ffb)))) (q (q (q (w 0x229c4bb880093cb 0x231a4bbc9e51056 0xd0a4f2c3950716 0x17ec46549e79362) (w 0x12544f5c8d713d3 0x234423383e907b6 0x1a3c36e82a893db 0x27c62ff88ca93df)) (q (w 0x6408089f390e2 0x6d423d89ed019a 0x4044de49ed88aa 0xf6c25189ea937b) (w 0xa5a4fac8d1090e 0x267e0e18271133e 0xd6c1ce89f513d9 0x198444649ed80ae))) (q (q (w 0x27d617882e711d2 0x21cc4fbc5ff11b9 0xf1c015829e93f3 0xdac25183e5061a) (w 0x115c22c83db0032 0x12242f949fb8be2 0x641ed829113fb 0x27ec233836f06d6)) (q (w 0x82410989fb937a 0x27e415982b703c6 0x27e647181b502c2 0x27fe4fc89c50fb9) (w 0xdac500c3e5078d 0x115c22c83db1282 0x164c2ef866c9283 0x1224502c6471407)))))) (q (q (q (q (q (w 0xecc1ed8487092a 0xd6c4a0846706d6 0x3dc07580189283 0x25061ad8941140f) (w 0x26ca504c08b0295 0x239418d8a0b84e2 0x2836324865d11d6 0x27141b884890951)) (q (w 0x115423d4a0f88ce 0x26d64da84669423 0x55449b4a07940e 0x191c1b88a02926f) (w 0x640808a0f08ce 0x11541ad8477024a 0xa8e4d882a29407 0x1f2c509c5fb0f7d))) (q (q (w 0x1154503847a942b 0x50450789e2942f 0x17f43e549e388aa 0x286630c85f2941f) (w 0x115450b811d0526 0x78c10982151437 0x287e25589ac943b 0xa92510c31b1365)) (q (w 0x1bac1a14a238636 0x3cc0738018944b 0x3ce4f382a481cf 0xcac3b84a278636) (w 0x1b043b186ee8657 0x28a61c589c48ee3 0x15c0da838b1281 0x27ea4a0c51f0a2e)))) (q (q (q (w 0x78c1048213138a 0x28ae1738a2693f7 0x6d415982b713f5 0x28b62ff87be93f7) (w 0x289c3e64a2f8f62 0x283c33086490f66 0x1ca42764a318c0e 0x28d638d868f1467)) (q (w 0x28e625a8a3788d6 0x1f2a518c1cf1461 0xb9c17887b30cc2 0x1ec428b86071462) (w 0x1ec42538a0e85e3 0x2712178c2f10f4e 0x1c842354a3186b6 0x12d415286e30d16))) (q (q (w 0x192450a4a3b8636 0x73c5104a3d8c0e 0x1de43b1871c947f 0x2852520c46b0e3b) (w 0x28fc13887c70cba 0x1ecc3d78a3d0f9a 0x181c17882b3056e 0xc7c1a242f18a2e)) (q (w 0x28fe38d846a947b 0x1cb4521c7630e05 0x13c4523c3af148b 0x292e304863e9493) (w 0x1de4526c7630dbd 0x294631782a5149f 0x28fa529c0710f01 0xc1c10d4a3f896a))))) (q (q (q (q (w 0x295e3b186c094ab 0xbf452a4a598ea6 0x25ee4bd86dc85fb 0xc6425b82ad09e2) (w 0x296e25a846a94ab 0x18ba52ec31b0689 0x29862788a5f930e 0x62c0c282d5066d)) (q (w 0x1a06341868094c7 0x1c82341c29101ad 0x299e3718a658e66 0x29a62a281c303e9) (w 0x17ca535c31b14a1 0xc945284a6d8c16 0x266c1a14a6f8976 0x10942794a7189da))) (q (q (w 0x178c11685da94e7 0x251e51a894694eb 0x181a51ac1910185 0x9c41a24a778a2e) (w 0x29ee16985f294f3 0x29d62ed8a750b25 0x29f612481fd03c5 0xaa253fc6110435)) (q (w 0x44c2388a6794ce 0x251608689449503 0x1b14541c7330e0d 0x1094542c1f9075e) (w 0x2a261388551150f 0x4fc352c68d0d49 0x2a36082813c9517 0x2a3e33d86790009)))) (q (q (q (w 0xeb2548c0731511 0xc6c53c4a938a96 0x29e642a888b11a6 0x2a4a54ac06d0279) (w 0x1b4c3a74a9780e6 0x1f4c03987da9533 0x24e649c86c09537 0x1b92363c68d0d8d)) (q (w 0x29141d546e58d1a 0x15441d743ab89e6 0x2a7e0398a9d884a 0x13ca346c68d0db5) (w 0x10941d546db948a 0x222c427889900e6 0x2a8621283a88757 0x191a366c6cd040d))) (q (q (w 0x152c4814aa3861e 0x1c3e38783c8954b 0x86a17bc2f70435 0x218a17dc30505f6) (w 0x1d52553c42500e6 0x2aa639787558eae 0x2422555c4f30b9a 0x24a2556c9070c92)) (q (w 0x24aa557c6490ca2 0x2ac655789310cba 0x242534c27114d1 0x1d5c38240918056) (w 0xa4a559c6a10e0b 0x2acc09f40d381a6 0x2ade36e8a22956b 0x13c43948ab98d1e))))))) (q (q (q (q (q (q (w 0x2af637783449577 0x2afe039806f0f11 0x2b0633d867912b5 0x2572561c10b0555) (w 0x254409e4ac58382 0x19d43398004958f 0x2b261928ac28ceb 0x1b0a562c1c31589)) (q (w 0x2b2e35086c38eae 0x299c23741f383e6 0x251a567c113159b 0x15dc53f4947896e) (w 0x183c26b864694ff 0x2b4e25584ec95a3 0x4f256ac06d0f25 0x256c0028ad7821e))) (q (q (w 0x1a7a33cc67b0cf2 0x256e377867b8ec6 0x16c5464ad98272 0x2b7618c82aa95b7) (w 0x29f256fc6090c81 0xc3c1554a7d836a 0x168418a8a9895c3 0x2a66315862f048a)) (q (w 0x2012571c069027d 0x26bc38d4ae58bfe 0x9a456249af868e 0x7dc083810f0642) (w 0x1b1415482a503f2 0x1c1c347868b0dba 0x1cc2a88a9d0e02 0x215c43988c711d6)))) (q (q (q (w 0x2b16452882911c2 0x6445318adb0185 0x1a3c3ee87930d36 0x1b744fa825d04ea) (w 0xa945138a2103be 0x102c1ff831b158a 0xe7443988e51002 0x73c1ba835b111a)) (q (w 0x12ec25a84ab00ae 0xa4c10c83da93eb 0xfa40688495158b 0x17ca068c4671432) (w 0x18642518495158a 0x115423d80d1019a 0x14740da835b072a 0x18664fc87dc81a3))) (q (q (w 0x238c4fa838b13fd 0x145c02b835b01a2 0x197432486610a3a 0x231a4fac4b50956) (w 0x215c54889e513fe 0xd6c44688e311ca 0x145c02b81cf06ea 0x2a4446349e58a3a)) (q (w 0x27e644688e510ae 0x13c4394868f147d 0x225c51d88e293ff 0x2b162e184f0947f) (w 0x271430c83751501 0xd6c1c7838b147e 0x145c02b81cf06ea 0x186633089f50a3a))))) (q (q (q (q (w 0x1f6c3f484251575 0x10944384a3f8fae 0x1bac1a182e710fe 0xc6c55b8abb0d1e) (w 0x198432e89f5147e 0x17fc44849f5839e 0x27d455bc86b147f 0x29dc30c84a70cc2)) (q (w 0x1dac357461985e2 0x9b400281c70ce6 0x7c2ff8107021e 0xa5c09c813f068e) (w 0x1a2c36c869f0de6 0x1cb439886850d0e 0x109454884f10e56 0x28c43f780e105ce))) (q (q (w 0x23ac1c7839511b2 0x21240e783751502 0x23aa339c9251186 0x19cc25580d1159e) (w 0x221455881cf06ea 0x185430c89850c92 0x27ea068c2f114ee 0x2a4446c86198716)) (q (w 0x2ac449282b710d2 0x145c0e78375130a 0x15c32486150a3a 0xd6c30c467386b6) (w 0x186628e851700ae 0x119c1f4849507b5 0x1a161ad839d08aa 0xdd40f48a3913f1)))) (q (q (q (w 0x18643428395039e 0x15c4de865d0cc2 0x344339835b036a 0x78a357c2f114ee) (w 0x6d40f486af042a 0x12d44ff46af80ae 0x1a14212839513f2 0x2184431861910aa)) (q (w 0x15c4de81cf06ea 0x1abc15b835b036a 0x198432e80d10ce6 0x216a068c2f114ee) (w 0x28d43c446738bf6 0x4f456e806f0fea 0x1a3c345869b0dc6 0x11bc089871b0e42))) (q (q (w 0x17ac14f84a90122 0xffc20388690c8e 0x44c51d83cb07a6 0xdd41ad8857073a) (w 0x21a2345c85509ce 0xf6c2448647144e 0x119c3e983e905de 0xe5422a89c5136a)) (q (w 0x218428f81cf06b6 0x251c0c487f48d1f 0x101c186816d02d6 0x1a3c42b839d0d16) (w 0x824109825304a2 0xacc0f18a7d109e 0xdd443388610c32 0x26f4178851f039e)))))) (q (q (q (q (q (w 0xadc1ad81b500ae 0x2a443ff468b81a2 0x251c0c483ab101a 0x119c0b6816b06c2) (w 0x184c322865113ca 0x147c0e783750bd2 0x101c1e980d105e2 0xeae02b835b073a)) (q (w 0x164c2ef866d0c0d 0xacc18683ab0c8e 0x6d44de851f0a2e 0x1a2c27380d1056e) (w 0x94412982130412 0x101c1ff83cb0492 0x85430c835b073a 0x1c6c23743ab80ae))) (q (q (w 0x2714159830c8c27 0x3441ad83ab072a 0xeae10a82130412 0x4a427984151405) (w 0x17cc34382910e5a 0xf6c09e84890d3e 0xacc03983e9020a 0x26d44f6846708f6)) (q (w 0x139c1ca860708aa 0xbc428e851f0a2e 0x6d402b89bd01a2 0x944104868b06b6) (w 0xbc610a86190492 0x19b2343c5eb1409 0x164c2f485df0c8e 0xa7c0e6803508ce)))) (q (q (q (w 0x147c28b86070d0e 0x34415b81b5137a 0x924128820909ce 0x101c1ff83cb0756) (w 0x18641ad82f1073a 0xbc61598057042a 0xd1c1d5c95b0279 0x4f2345c0730d0f)) (q (w 0xbc40f1468f80e6 0xbc602b81b5056e 0x27ba34fc1130c25 0x27143eb46af8216) (w 0xba407946d9912e 0x11ec08282a88e37 0x1cc62fe889c8e43 0x251e238899709e1))) (q (q (w 0x2acc09e4997896a 0x27162ff8906936b 0x123427049e581a2 0x1fd2246c4070c6e) (w 0x18ba31bc7ff00e6 0x12d443449ed8976 0x55406b49f590ae 0x27ee198864693f3)) (q (w 0x13b406c8a8b0e69 0x280e2fd887693ff 0xbc45014a059106 0x27944414a318bfa) (w 0x34606882f11462 0x28ec43983951435 0x21ac3248213110a 0xafc441887d03c6))))) (q (q (q (q (w 0x73c30382b90582 0x15c1ad8375036a 0xbc6068851d0a2e 0x2ec061809b0899) (w 0x266c27949e5833e 0x1c02518c3451437 0x20c05e4a358eee 0x2a2e0388a889503)) (q (w 0x30c05d83e70899 0x11363bb86bc87cf 0xb0450e4a918dba 0xd6c0da83950c0e) (w 0x34428e851700ae 0x215a50ec2f1052a 0xb040684ab39476 0x28ec50686069577))) (q (q (w 0x19742f14a0d86ea 0x2aec5068ab2959f 0x287428b8375039e 0x265c08b87f8941b) (w 0x129c04f4997832a 0x265c06180c10106 0x102c1ff83cb06ea 0x1c41398a86932f)) (q (w 0x10942a889970f1a 0x1984446888b1132 0xd6c1ce8375039e 0x7a40f182490412) (w 0x2b3c3038057036a 0x6d40f481e30492 0x15c1ad839d07fe 0x145c3008a0d1302)))) (q (q (q (w 0x260650e80d10a3e 0x654409811714a9 0x16c03887a50186 0x78c43482491512) (w 0x23ac46c84251576 0x73c32489851562 0xffc0688375036a 0x15c1ad839d0816)) (q (w 0x145c50e89810c0e 0x265e12889409303 0x29f40f18209042a 0x260430382c1057e) (w 0x139c28b8057036a 0x24dc0a5498181a2 0x168249bc1210306 0x12ec31884f107ea))) (q (q (w 0x1db43a389371022 0xb7c3d182070d96 0xd14513826f04ce 0x15c1ad81b501ce) (w 0x23a418d891f108a 0x1ca437583751476 0x1d8c3bc86dd0eee 0x39e0e78a230dbe)) (q (w 0x67c1a2826f0f45 0x94451587ed01ce 0x78c433823704a6 0x1b743bb86eb0582) (w 0x19b418d8a230b82 0x73c31382bf113a 0x39e2738057036a 0x204413a83191365)))))))) (q (q (q (q (q (q (q (w 0x1b760cf818f0f46 0x16c03889e50f45 0x78c43382531512 0xe5446b82c114fa) (w 0xdd40da81cf071e 0x194455884e700ae 0x34407389851262 0x1b7e17889810a0e)) (q (w 0x24de1ad89211451 0xffc02d80c30f45 0x235c1ce8a891516 0x78c4338253126e) (w 0x6d40e782c114fa 0x2ac402b835b06ea 0x141c06880e7130a 0x1b744c086df05e2))) (q (q (w 0x39c5588985039e 0x141c06882f11302 0xf2c1e984a88dbb 0x15c1ad839d0dbf) (w 0x8244cb493789ce 0x24dc1608a7d03c6 0x24842738057036a 0x39c36e89310caa)) (q (w 0x141c06882f11302 0xe540a18a16926f 0x15c1ad81b5126e 0x24de06889811242) (w 0x2a2c02d83e70f45 0x78c43382531512 0xe5446b82c114fa 0xdd40da81cf071e)))) (q (q (q (w 0x194455884e700ae 0x34407389851262 0x24dc17889810a0e 0x57c06a85f2932f) (w 0x60c24684d701a6 0x41408b88110316 0xd1c37587770c26 0x84c129825104e2)) (q (w 0xdd40da81e310ce 0x265c16088e900ae 0x1b743f682e7126e 0x39c49889851562) (w 0x344273851d0a0e 0x181c4c082f1052a 0xe5450b40e78a2e 0x17f4073418386b6))) (q (q (w 0x123630889fa85e3 0x191a28ec26f068d 0x9440c18a0713c6 0x115416081e3042a) (w 0x147c02b835b036a 0x344073861509ce 0x29bc3fb40e7872a 0x39c0c188850242)) (q (w 0x6d40e782b910fa 0x39e17880d100ae 0x67c04f803308cd 0x17a406180bf028e) (w 0x2a24323878b00b6 0xf2c20383ff1516 0x73c4a0839d10e2 0x147c02b835b06ea))))) (q (q (q (q (w 0x21fc435887d09ce 0x94451d88850ca2 0x78c435820904a6 0xafc4c58a7d10e6) (w 0x6d40e782b90582 0x34402b83750c02 0xbda068c0e705e2 0x34430340e785fe)) (q (w 0x17f443a40d18a2e 0x94e15183448307 0x21d4151c5fd11f1 0xbde2fe893085e3) (w 0x29dc06888fb0cbe 0xbbc24f87ee85ff 0x1b043b186ef068e 0x2364039855103f2))) (q (q (w 0x24c449281cf0c32 0x9c415c87cd0cbe 0xbfc44282b710d2 0x19ac44f86671256) (w 0xbfe53b80d111f6 0xbc228bca5903f1 0x194c06886490572 0x1a7a178ca7705fe)) (q (w 0x1cc0fc86bd0eee 0x154432a888f04e2 0xe2c464865111ea 0xbc43de839511b6) (w 0x194c06881cf06ea 0xd1a28fca7705fe 0x18641ce461395b2 0x194c32482a28c33)))) (q (q (q (w 0xa8e0688a7705fe 0x23cc02b835b0c31 0x194c15188750a3e 0x147e0688a7705fe) (w 0x26f430cc45508cd 0x1ccc38383ad06c2 0x1cc2a881f90d8a 0xdd428f838f1192)) (q (w 0xbc43de827106b6 0x194447a8655111e 0x21d402b81b5039e 0x29dc17f86530546) (w 0xbbc1a342a381a2 0x23e415b818285e3 0x194c15188590c92 0x60e0688a7705fe))) (q (q (w 0xa8e0858ac71585 0x62217fc07303f1 0x2a4061451f8162 0x1b062cb862a8d3f) (w 0x18ba362c7630ef1 0x11e236ec6a3134a 0x117423e4707898e 0x250622a847c926f)) (q (w 0x1e424c0c45702bd 0x16fa3c8c07300da 0xd6c4de49978812 0x26ce3b18752934b) (w 0x172a4dec73d0b92 0x26f428649e38ea2 0x24fe260893e937b 0x18ca156c6e10559)))))) (q (q (q (q (q (w 0x18ce39e87630ef2 0xab619281170559 0x24624f2c6330a19 0x1cf24fdc8d10ac2) (w 0x18cc28546c58d8a 0x1cfe3ab873e8c67 0x13fa3abc43509fd 0x1cea503c435098e)) (q (w 0xdd4294444d889a 0x17344d98702941b 0x1c0e03884290762 0xb6a4d9c3750a1d) (w 0x14f4466415782ae 0x13429242db8aa6 0x287607c8466942f 0x28a629485e70c81))) (q (q (w 0x12515c4551439 0x152448146818d02 0x84c1864a558a9e 0x27464e8863094b3) (w 0x191a537c3930789 0x1e7a53bc30f0b2a 0x1bd2543c27104de 0xde428746f58dee)) (q (w 0x1e0413987c69517 0x2aee05584129567 0x4aa561ca7f0c81 0xeb2095c12f001e) (w 0x1cf2097c73b146a 0xbe410d473b8ec6 0x9cc44c42f98606 0x1ab23b1c78d0e7b)))) (q (q (q (w 0x16bc53f46ad8dee 0x1f8a51ac6450c86 0x1f6a567c91305de 0xd1256cc8d705de) (w 0xcc43214adb8dea 0x732573ca7f0436 0x2ca117c031045e 0x6cc11740b38822)) (q (w 0x79e0da81e6845f 0xa4a0f2c1b503c9 0xd6c1d04293836e 0x16f62b985bc8743) (w 0xe7a2ddc5730b75 0xd7c280439f86b6 0xe761ad839c8a03 0x78a1b9c35906e5))) (q (q (w 0x15cc2df41e3836a 0x16462b885908b7f 0x7322c9c5710b25 0xb6406941cd8366) (w 0xb662b9899681a7 0x161a2c4c56d0b11 0x6c40ee45878ada 0xda61aa836883bb)) (q (w 0xe1a1c1c3570705 0xd5c1c2438786ae 0x168e2b785a2870b 0x16822d2c56f0b49) (w 0x6bc0e345a18ade 0x7260d781c8838f 0x2a2a4cbc1271355 0x45c56e49ab8a62))))) (q (q (q (q (w 0x26fe25f89be9517 0x1b62381c2730e05 0x4c4b146d99112 0x25760d7895c92c7) (w 0x1233fc67f0009 0x19f400246778cee 0x19f63648206800b 0x81a364c6cb040d)) (q (w 0x1c2c1e442078d9e 0x1b3e38683c88d97 0xf22385c7110791 0x1c541f043c98e26) (w 0xff638b83fc87c3 0x1aa2242c7250909 0x1ddc1fe46a98eee 0x12163bb848487fb))) (q (q (w 0x1a8a1f0c77307c1 0x1ccc35546a38e66 0x1a9e37b86a68d57 0x1b2a33ec76b0cf9) (w 0x1db433b46cb8ed6 0x1b263b686c88cef 0x1ac2367c76d0d9d 0x1d7435b46b18eba)) (q (w 0x1bde3ae86fa8d6f 0x81a002c74b0009 0x1c9c34b42078e96 0x1bee39386fc8d2f) (w 0x1c2a33fc7270cfd 0x1ba435d46fd8e4e 0x1a5637486948d77 0x621e8c3d10031)))) (q (q (q (w 0xd6400c435d86ba 0xd4e1a9801886b3 0x621adc35b0031 0xf3400c435f86be) (w 0xf5e1eb8018879b 0x62374c8530031 0x228c00c470b915e 0x1c4644480188e1b)) (q (w 0x62389c8c10031 0x22e400c4715918a 0x1c9645380188e2f 0x62393c8b30031) (w 0x22ac00c47338f6e 0x1d7643780188e97 0x623b5c78f0031 0x5c1ed40198fb2))) (q (q (w 0x1db641183da802f 0xf6a006c00d07b5 0x20ec3b640138026 0x14060dc850087b7) (w 0xd4a069c1b701a5 0x6e41af43539042 0x1ba640b86e886bf 0x1c32385c8330e15)) (q (w 0x207c388470d904e 0x1c4e42387128e23 0x1c5a38ac84b0e29 0x20ac3924717907e) (w 0x1c9e41b87268e4b 0x1d2a399c7ad0e65 0x206c3ae474b905e 0x1dae3c3876a8ebb))))))) (q (q (q (q (q (q (w 0x1c0a00cc7d10031 0x1c4b147038aa2 0x154c2a488ca8edb 0x4c00b88bc8ee7) (w 0x25c23bbc91d001a 0x1b9415347878632 0x24fc3dbc77f0f1f 0x4a3ecc117064a)) (q (w 0xd0a411c4c5099a 0xde443c483b93a6 0x95c19a485390e2 0x21be3048a4b0c86) (w 0x222643f859710f1 0x228e2a0854d1195 0x229e2978541121d 0x22ae2fa85f7120d))) (q (q (w 0x21da457c3190ffd 0x18b2459c5f70bf2 0x41423e48b98b2a 0xe3c54f88d49183) (w 0xb741a348c586ea 0x2ba621283b092c7 0x7ea36dc6db0761 0x2aac39a85030d8e)) (q (w 0x1cc1388a730db6 0x10845554aeb884a 0x18243214aed8afa 0x15e42ca85c895df) (w 0xa0c13d821a95e3 0x2bce02d80c484f7 0x7a40dd822f03f6 0x2bde0838a8e95eb)))) (q (q (q (w 0x165c57cc1d50a19 0x7d40df86d095f7 0x2bf619182a10642 0xf2257fc4af0c5d) (w 0xf22580c41b0842 0x13c42e684b90afa 0x19fc57e8aff1602 0x19c02f81070d02)) (q (w 0x2c0257ec13f0272 0xaaa581caff0d02 0x12bc3154b0583d6 0x18b2583c5c31602) (w 0x37c09f4b098b86 0x12c625884ec9617 0x7e20abc28f02ad 0x18fa586c13d0542))) (q (q (w 0x13b4587c5950956 0x18244d385790b92 0x1054579813c9623 0x18a42784af38216) (w 0x9c41a34b138b96 0x15b42b785c8962b 0x6c40d781f4962f 0x117409280d69633)) (q (w 0x2c6e07681550522 0x2c3636386a51619 0x2c7640281990f2d 0x162637e87450b11) (w 0x1a0258fc10f0d01 0x13b2590c06700be 0x16741e44b23930e 0x2c962e685cb0afa))))) (q (q (q (q (w 0x1a04593c107054d 0x7ec0fc81c503a6 0x2412594cb271642 0x13b2595c54f0a8a) (w 0xfb42c84b2d895e 0xcbc4074b2f8c4a 0x103426987769663 0x1722599cadf15de)) (q (w 0x81c3734b358afe 0x129c3f0420785ea 0x1b9e25387ee85eb 0x2ca457f8b011649) (w 0x2cde1978aee964b 0x1b4a002c0050d31 0xc8c1908629166a 0x106c25783c91652))) (q (q (w 0x1f842798aed09da 0x1b1c37284a70fde 0x1a045968b008d33 0x17c0338afd01b6) (w 0x11ec093835895db 0x89c0e64b358522 0x12ac59a829f15ea 0x7a4233836f09da)) (q (w 0x26643b486c708aa 0xa0c04f4af58ece 0x2f406183c107d6 0x40438a80a50722) (w 0x2cd64258af501e2 0x36c34084b11601 0x2cd4409810b0272 0x1da435287a511b2)))) (q (q (q (w 0x16c0b087671332 0x1b402f806700e6 0xfac04f4b35882a 0x257405e83c1043a) (w 0xa84052839103ea 0x40409c870b020e 0x232c57a80d901e2 0x2bb441988050f2e)) (q (w 0x105459a83250642 0x25d436386a50dca 0x1d543b389990ebe 0x1cc02d81610eca) (w 0x2c34036805f00ce 0x1d5434c84f30ed2 0x1da43b389990eca 0x1e9457a88d887d7))) (q (q (w 0x2bd44654b399096 0x2c0459488330f2e 0x1b1c3728b3915fe 0x10543af89750ed2) (w 0x13b259cc42b084a 0x2ca44028b3b8976 0x4f259ecaff1602 0x2cf459a88130216)) (q (w 0x1da436386a50dca 0x1d9c4cc875f12ea 0x19c5818b34967f 0x36409c813f021e) (w 0x25d43528b3f1672 0x1da43728b270ebe 0x1d5434c83eb09e6 0x1da43b389990eca)))))) (q (q (q (q (q (w 0xc945768b1c87d7 0x17dc4844b038856 0x1a945868b03166b 0x1d7c4ba87690d8e) (w 0x1d943aa87671332 0x2ca458e4b038c06 0x2bfc59e8b0102ea 0x12c44094b398856)) (q (w 0x1e9459481991602 0x10ac5818b391212 0x25d43b486c70dca 0x180c3b389990ebe) (w 0x1d5434c83eb09e6 0x1da43b387651332 0xe3c23c43eb8c06 0x2c5c58c83ea8963))) (q (q (w 0x1da436387650eaa 0x2c421f5cb2b0c06 0x1d9c4cc83eb0c9e 0x2cac30187650eaa) (w 0x2c34576889087d7 0x1b1c58c86a50636 0x2ca44484699962e 0x2cb45808699068a)) (q (w 0x1b1c58c86e50dea 0x17dc4484699962e 0x2c462cb850c9607 0x18ba59cc03506e5) (w 0x4043884b3d8956 0x41c06d8138967f 0x2c3456086cc9683 0xd1418883171583)))) (q (q (q (w 0x2c6437a834705d6 0x2d0e3528b410d8e 0x2d160f481330589 0x2d125a3cad308f1) (w 0x75428743eb87d6 0xdd41c788931693 0x1da45a1888b08f2 0x1154301875f13aa)) (q (w 0xc9425d86309697 0x2d3e2fb88ac969b 0xe341e043eb87d6 0x2d4e2fb88dc96a3) (w 0x129c3f543eb87d6 0x172431484ec96ab 0xc8c19086d30afe 0x2ca25abc91b1082))) (q (q (w 0x2a3a5acc6e50d8e 0x2bb406f813d021e 0x1b8c3518b4115fa 0x108420d870f1652) (w 0x2cb45808b590efe 0x2cf659e847895db 0x1dfc57d8911071e 0x23544208b590e86)) (q (w 0x246c5968b01084a 0x2cb45808b571176 0x2d5e22a88bb1236 0x13541e083e90eed) (w 0x2c34407805b09b6 0xe3c23c8b3d064a 0x27544ba8afb1222 0x2d6e22a87350e52))))) (q (q (q (q (w 0x1a945868b411641 0x2d5c580875b16b2 0x109446a8b5b165a 0x22ec48d8841082a) (w 0x2d5e46284789643 0xf242558b590e12 0x210459684f11626 0x15f422a88bb1236)) (q (w 0x24442ce89050b9a 0x2c4e59585cb0b2e 0xf22560c3211581 0x2d045608aff16b2) (w 0x1cd439486a512ea 0x15f42cf859d1626 0x2cac2e685cb0afe 0x241445d891b1082))) (q (q (w 0x24442558b569583 0x290c4cc8afb09e2 0x1d443a9875913aa 0x24145958b211582) (w 0x1d4e4978b5508aa 0x2b064d383ed1665 0x1dda589c3891291 0x269c1f68b33892a)) (q (w 0x2d6e2518b3296af 0x2b025aec4551626 0x226c4c9810b1662 0x18543528b43027a) (w 0x2cc631388bb1236 0x2cc45afc73509e5 0x1cc21284a70fd6 0x2cac3a98b5d11aa)))) (q (q (q (w 0x136c26a87768ea7 0x239a5b0c47b1663 0x19fa1f5c3eb0ea6 0xe24599475381b6) (w 0x128c5988b3388f2 0x165c2854b6388aa 0x1a6634c84f296cb 0x3400980170e21)) (q (w 0x128c5b4c4d316cf 0x225c1d18b4b1626 0x17325a5c455110e 0x10941d881fb0a06) (w 0x1a6444f4b6b80e6 0x26643af89751696 0x2dac4458887162e 0x2a0c3b287551122))) (q (q (w 0x180c3b486c70ece 0x1bd41a3888d0fae 0xb7459586030ed2 0x1a661f583010612) (w 0x2d744978b2109e5 0x24145958b6b11aa 0x295c52187551332 0xd1c37786f10de6)) (q (w 0x1a64473889b0fd6 0xfac16e83010612 0x1a660e982a887d7 0x249400680130e29) (w 0x24c04380c49643 0x2db63278aee9697 0x245426e89151126 0x2dbe1ba838f1692))))))))) (q (q (q (q (q (q (q (q (w 0x171a5b8c32f06a1 0x2bda5b9c56d0ade 0xe3c3f14af7821e 0x6c43904b758fb6) (w 0xc84369472188aa 0x2452583cb071612 0x11e45b7838f065e 0x193c59b4b0988aa)) (q (w 0x2c2658488d9166f 0x182428082910be5 0xe4448a890d0252 0x115423c847b071e) (w 0xc3c582813c96df 0x1ffc3278aef0216 0x2be45848b6f11b2 0x13cc2e18ad30266))) (q (q (w 0xe3c5b48478960b 0x13cc2e18af91126 0x13ca584c89f1626 0x20c447f8b69960e) (w 0x17dc4488b05115a 0x9a4130827114e6 0x27543b486a50dca 0x1d9c4cc875f12ea)) (q (w 0x2da25b7cb2b0c06 0x25d45b4c26904c2 0x180c3b389990ebe 0x2dde47088a51052) (w 0x13cc1198af31001 0xd442518591065e 0x2ddc475864f134e 0x17045b7888d0f26)))) (q (q (q (w 0xfac138827304ba 0x1d9c4cc87690d4a 0x2c72579cb2b0c06 0x2d325b7c2730bee) (w 0x2c0a5bbc4bb158a 0x25d41388b7716de 0x180c3b389990ebe 0x9c45824b6f9656)) (q (w 0x11e41c78892960b 0x6a42e184dd15f2 0x222c44f84a709e6 0x11545398b6f160a) (w 0x1b9413884e70266 0x1d7c4ea87690d4a 0x2cac30187671332 0x2dbe08582a6960b))) (q (q (w 0xfac5798b0516a5 0x20744438b6895e7 0x128c5848271112a 0x223422a8a731116) (w 0x26645798301112e 0x1d7c3b389d512ea 0xfac1388b2b0c06 0x26a609389a895e7)) (q (w 0x2d0409e80df163d 0xc8415281eb027e 0x1dfc36986e50d4a 0x9a41308b071602) (w 0x246c4208b2d09e6 0x128c5984b059176 0x1cc09e81050902 0x2c1e22a8b6311aa))))) (q (q (q (q (w 0x42c56481eb0279 0x24444628b07101e 0x1a944ea8a4315f6 0x1cd4394872d0dca) (w 0x18ba462c8e7160a 0x2cac4624b0592ea 0x2bcc1f584a70fd6 0x10441a580c0918b)) (q (w 0x13641198a4b0806 0x2b045ab84a30b22 0x23144978993134e 0x239c44d87a10602) (w 0x974139827115e6 0xfae2e0861507d6 0x11fa462c1271399 0xfac45549cd89b6))) (q (q (w 0x2c262fd890495e7 0xfac5798b1f925a 0x49409388bc87d7 0x8ec11f862c95e7) (w 0x2da632789a69683 0x2da42c6832915dd 0x64e0c98b7096ef 0x17825b8c65916e1)) (q (w 0x192c52548b99172 0x2dee0828a1096f3 0x1b9409e81eb0551 0x192c5774b7d8d4a) (w 0x8ec11c82aa96ff 0x2dc60cc8b709703 0x227a002c00501c9 0x2dda072c7f909ba)))) (q (q (q (w 0x3243404b778602 0x7c40e2813f027a 0x2e0e352876883e3 0x269a5c2c07303ed) (w 0x28c0bd4b878602 0x2e2e2b7862a9713 0x5ea5c6c3150c5d 0x180a11ec23b047a)) (q (w 0x2e3e09e8b839706 0x180a5c8c5a70c89 0xd0a5c9c6c30eca 0xd0a5cac30f05ba) (w 0x3240024b97862a 0x2e6601a83588193 0xc4e17183130685 0x2df256bc05f15ad))) (q (q (w 0x12ac301876916f6 0x180c3b3899909da 0x2dee2558b7a96fb 0x3400b80130e15) (w 0x71403381fa9737 0x2e7e22a89a0973b 0x7e25d0cb830271 0x7ea5d1c6a10d86)) (q (w 0x1d9a5d2c13f1596 0x6cc5cc4ba79506 0xd1c4e986029733 0x2d9e44b8b6693a7) (w 0x12a25d4c4b90c5d 0x292a5d5c46707d2 0x16344d34bad8b5a 0x10e40604baf860e)))))) (q (q (q (q (q (w 0x5c1ad4bb18156 0x17d45bb89069767 0x20cc32c84ed0956 0x180c3b389991202) (w 0x2ed63a785a096ef 0x232c3cb8b1d15e9 0x4f406c807300da 0x1a944198b7b0272)) (q (w 0x12ec40284150ed2 0x241c18084f309da 0x26645bb89090bea 0x2d1448186030ece) (w 0x2bd61f58b7d0bee 0x4f258ec4150789 0x2dee2768b779276 0x11e423e84ab020a))) (q (q (w 0x11243cb4b7d88aa 0x2df402d806d078a 0x23f41c78a550a56 0x2bd43b985490a7a) (w 0x2df61718b9695eb 0x2e5e12f82670da1 0x1c925dbc64b175d 0x238c00b800d0026)) (q (w 0x2bd657a8b529773 0x29162788a450761 0x7e25ddcb050dd5 0xc5c3b8c3450ee2) (w 0x2c8c4d64bbd83a2 0x2f062f38646977f 0xd0a5e1caf51611 0x11542404bc58dea)))) (q (q (q (w 0x291e52384f2978f 0x2f261708bbb0685 0x2ad25c6cb8d1375 0x2c9c33c4bcb81b2) (w 0xd8c37286a50e1e 0x13cc36d873506ce 0x26b233cc0730a96 0x2f3e3948bcd92ea)) (q (w 0x2e5a5e8c9d10689 0x253c1534bd38cfe 0x2f5e4cc84f297ab 0x2f6632c83291469) (w 0xec25edc44d03f1 0x109c5eec6a10e0a 0xca45614bdf827a 0x9f632c828504fa))) (q (q (w 0xc045d783291581 0x24bc32c8b09125a 0x249c473891d1086 0xa165a283eb15ea) (w 0x13cc33c8b0d0e69 0xe1a560c0730a96 0x275457c86f715ae 0x1ca4314870f0d4a)) (q (w 0x13cc33c83630e6a 0x1cc2a58a470db6 0x2104314c4af0972 0x235414288bb1236) (w 0x1dda33ccaf5120a 0x182c2b585a90946 0x163431285e50bc2 0x182e0cc8351064e))))) (q (q (q (q (w 0x19e420a84270f42 0x247442181e904ba 0x24b4331830111aa 0xfac4938b451786) (w 0x2bd414284bb101e 0x246c4208ac08cf3 0x12e446a89051176 0x1dfc45c4ac1895e)) (q (w 0xc3c1938b590b1a 0xf24144819906a2 0x1054213841f0f42 0x12ec40786791582) (w 0x210442184b9095e 0x152c45d891d1236 0xc04142890511aa 0x2d145e1892d0cc6))) (q (q (w 0xc9e1f58af5124e 0x42c1ba8b07101d 0x1a94521813d075e 0x152c27587350e5a) (w 0x254c09e467980e6 0x203a45cc3250216 0x1e8414488b90c16 0xc9c33c8415084e)) (q (w 0x2f0c49683010cc6 0x7a446a8073050a 0x239c482891d1086 0x2d141f58af5124e) (w 0x182e2fd892c864f 0x24742558bd9175e 0x19e649386591086 0x24ba4a9cac70555)))) (q (q (q (w 0x2d8c40746798cf2 0x239c2fd892d0976 0xfac57a89050cf2 0x143a33cc327168a) (w 0x7542998af907f2 0x754357869a9583 0x2b0e331860a8d5f 0x11e2258c4550961)) (q (w 0x128c5994ac78712 0x241422a85fb125a 0x1bfe37f8382960f 0xc9c57a8b0711cd) (w 0x4f44a88ac8960f 0x163404f4b338216 0x103420785e1017e 0x129c598849509ca))) (q (q (w 0x2b0c2fd892d0946 0x239c273845512f2 0x241422482890c4e 0x2d1402d8285160e) (w 0x2bd4493806d0f42 0x2f521f5c32707d6 0x4f4407869b064a 0x25e423e810515e6)) (q (w 0x119a561c38f08aa 0x11541b589ff93fe 0x754599880f1662 0x2c1c1f58ac31222) (w 0x2bd447383270cf2 0x293c4ab4285850a 0x13921f5cac9064f 0x149c2d48679890e))))))) (q (q (q (q (q (q (w 0x189c27383eb039e 0x2bce1f483729587 0x240788af588ce 0x12a40c880bc960f) (w 0x2cce1e980ab0872 0x86c17e860d0c49 0x2fc143827f0baa 0x1a1430380ab0872)) (q (w 0xcc2fd88d70cba 0x4a4386810108ce 0x11ec23c8055160e 0x234441388cb08aa) (w 0xd140f58ac896c7 0x18ba5e1c6f50dca 0x95c5734be19646 0x2f8e5d78aef1496))) (q (q (w 0x2d8a5f2c951164d 0x1e4402d82850266 0x26642764b6380e6 0x75415586e317cf) (w 0x2fa60858555119a 0x23644ab8bc30efd 0x1cc5f486070ca2 0x1cc0f48637115e)) (q (w 0x2c9c5e949578956 0x1bd43728b7d068a 0x2df618d862f0efe 0x27544ba89b31679) (w 0x23340ea84ed0e52 0x1154303852b0aaa 0x2df446b865d0636 0x17c41288cf1142)))) (q (q (q (w 0x137446c807300ce 0xa145b184ab12ae 0x18924abc0731116 0x26ce10d82fd0b1a) (w 0x11ec23c80550251 0x2df622a8b0716c7 0x1c1423383610759 0x4f41ad86a10202)) (q (w 0x11e4082812706ea 0x2f4e22a8b0708f6 0xfa45f4c00d06e5 0x20dc5e94beb88ce) (w 0xc3c15581d5119a 0x15541cf85ad0c8a 0x11e432886070a56 0x253c0998b7d024e))) (q (q (w 0x11ec082813d0d36 0x152c5e94bed88aa 0xa9a5f7c8d91096 0x2df45f78bf18636) (w 0x4f434d894f0266 0x2fbe22a847b020a 0xc6c15581ed0689 0x20cc465890917a6)) (q (w 0x253c0998b7d17de 0x4f433d86ef0d36 0x2fb422a847b020a 0x2fbe372874297db) (w 0x1bf251ac3331469 0x7da5f9c4b9095e 0x1b1c5ac8ad703e2 0x97c5de41f18d4a))))) (q (q (q (q (w 0x2ef64a882aa96b3 0x2fd625c84af0e1d 0xd9c1b18af714a2 0xa925fbc31b12a6) (w 0x107c1d887090dca 0x2fe65fb831b0a96 0x14142c38225144d 0x2bdc0f881c50e72)) (q (w 0x2fcc5fa83c90e8a 0x152c25c84af17f2 0x29445fb831b12a6 0x2f9409e41f18636) (w 0x2922112caf7151e 0x18c438783f9082e 0x8945fa8b2315fe 0xc6c2a5836706c6))) (q (q (w 0x1c044ba862c844b 0x1bdc2d08387152e 0xc6c5f98bf50e9a 0x107c31445878972) (w 0x7542a58b590b0e 0x161e0f881d3044a 0xb1c4cc8b2d1375 0x16ac318821b0efa)) (q (w 0x17942f1858d0b2a 0xd0c1a2822104ba 0x17965f68284858f 0x222c2a58bd316f9) (w 0x4cc2f28891103e 0x5c59045e592ae 0x11544ff4629924a 0x1d161b084ab0e73)))) (q (q (q (w 0x27fe45784dd11b1 0x1364405846517d5 0x1ce422a84dd09a6 0xdd45494b218956) (w 0x49c350847d0e0a 0x4041e68a93827e 0x136c5f58be901b2 0x212c492881309aa)) (q (w 0x1ce458389ff1642 0x12ac18d831908aa 0x2a5c5e58bea9647 0x204c1ba840709aa) (w 0x2c8423e88d9124a 0x2ae45194bcb88aa 0x254c082810b1796 0x1d163a284ab1646))) (q (q (w 0x1ffa5f2c3751181 0x20125f6c8d909ba 0xc6c18c890909ba 0x4fc55c869a97ef) (w 0x13544848beb01b2 0x11f4402840709ba 0x2fdc4a981050216 0x1d163a2890108aa)) (q (w 0x12ac39c83611645 0x15543034b2397ee 0x23345fcc65117ef 0x42c5bd4bfb91b2) (w 0x2c862558b2116f7 0x136c38a810117d5 0x2f2c409812709aa 0x1ce41b08455160e)))))) (q (q (q (q (q (w 0x2e5a5e5c9250956 0xd1418980a30d2e 0x19ec35486ef02f6 0x2f2c085813d0d36) (w 0x24542aa86071562 0x109c20b8b211246 0x2c8c2e0854b148a 0x2fec255873906c2)) (q (w 0x1aa632886068627 0xc4c47e8bf91211 0x2c862fd88d68627 0x23342aa86070cba) (w 0x2c1658287009797 0x16845fdc77f0c61 0x4143a4813d0d4a 0xdd41c3847d0dee))) (q (q (w 0xe1c5828a96870f 0xe1e2a58a45082e 0x115439c8bcb06c2 0xc4c25585c1050a) (w 0x2c8c0d881d103a6 0x2a5e142874503aa 0x2fac06c86dd027d 0x240426a84db08aa)) (q (w 0xc4c45c8a97100a 0x74c0e881b10956 0xa143a281d51646 0x155435788928627) (w 0x19440858607027a 0x2cfa072c89f01ca 0x136c5f580d91526 0xd8445c87f909aa)))) (q (q (q (w 0x224444b84ab0e72 0x39422a8b071116 0x17944ab82850626 0xa8e18c82a281cb) (w 0x1fea189c99b09d9 0x2d9a2f2c8c309ba 0x143a357c4d509b6 0x1b7629981d517b6)) (q (w 0x20323a2c649134d 0x1c1454f883f17a6 0xdd4082813d0d42 0x1fee22a847908f6) (w 0x4f24abc5511549 0x2a5e0fc8a939596 0x2a9639c83611489 0x2d0c0ea87430a1d))) (q (q (w 0x129c1ca8a9b119a 0x1c340808b210d0a 0x11e423d837500aa 0x228446888cf03d2) (w 0x1cc465854504e2 0x2bf254dc455160e 0x19ec52b87551332 0x1bc437980d912ea)) (q (w 0x29e45f586eb0dde 0x18dc5f684d509b6 0x2344467882503d2 0x151444582711142) (w 0x115403988cb11a6 0xc6418983448c6f 0x9c454d84ab0c6e 0x18de039888b11a6))))) (q (q (q (q (w 0x2fac1a3849715b1 0x19ec1ca86850dde 0x1c3409e88cd0202 0xdd402a81050dba) (w 0x1154583847908f6 0x234c13888d11196 0xeaa342c6371116 0x27fc5f683450216)) (q (w 0x13cc57680c88757 0x2e7445088cf104a 0x266409e813f0a8a 0x74c33d8a570eaa) (w 0x1dc437786f10de6 0x1a141d5831b14f2 0x222c46982710a8a 0x18dc0f482951196))) (q (q (w 0x2df40ba87fa8757 0x2daa342c9570266 0x1bc452b8a430eaa 0x2c341a247fb8dde) (w 0xeac31b868493ff 0x2dec406468581ca 0x2ae253cc4ab09ba 0xe434d838703aa)) (q (w 0xdc406c8717027e 0x135426d8be917d6 0x24ac18d88b9101a 0x2d6439c836114f2) (w 0x246448184ab12ae 0x18dc44c8455160e 0xe1e34280e50756 0x1cd439cc6f513fd)))) (q (q (q (w 0x2a9245cc27109e2 0x1a141c384250956 0x39431b83ab12ae 0xe1e21184f281cb) (w 0x15cc2bb863f1249 0x108e5d783288757 0x18de08283750901 0x4fc342c93b09e1)) (q (w 0x29e61cd847c93ff 0x39614282b301c9 0x2a6e07f81010031 0x3fc54d81270f9d) (w 0xe241c88bb2954b 0xa7c11885929597 0x2e60b680b90bbe 0x1974576c5fb1021))) (q (q (w 0xe3c22a8b3c95fb 0x27544ba8afb100e 0x204c18d83450dd6 0x9c42fd88110c92) (w 0x201457e880d0a8a 0x8bc0b94afd8ff2 0x9fc0604b05853e 0x2e458282fb02e2)) (q (w 0x1c5405cc291019e 0xf14206840f00fa 0x18a4565847908fa 0x3fc23383e9092e) (w 0x212c3f7845512f2 0x7a43d28449124a 0x194432e860501ca 0x2e438940cf850a)))))))) (q (q (q (q (q (q (q (w 0x1394206840f00fa 0x2b2c23c847d078a 0x125c2fd88471242 0x139c07f846706d6) (w 0x112422a897903d2 0x2dd456184b08173 0xe8c1f581d50fc6 0x11e456188fc82e3)) (q (w 0x125c1f58acb03aa 0x119c419890106d6 0x25e40b880ff0172 0x17ec3d140b988aa) (w 0x194406780b90f2e 0x39457e86050cba 0x4c1ac40b9850a 0x1c5a0b8c017019f))) (q (q (w 0x2b0e48c80170026 0x119c1b5849702e1 0x211c3f6892101fe 0x2e6a0b8c45512f2) (w 0x3fc233836b092e 0x5c42fd89010fc2 0x5c622a86491626 0x139c0b886e70cd9)) (q (w 0x25d45ba8b3c82e3 0xd145e886eb0b2e 0x1f5c3f4831904e2 0x189c25d866d094e) (w 0xe8c273845502e2 0xa140728afd0172 0x5c65ea86ea8173 0x2c1648485fb1561)))) (q (q (q (w 0x4da591c6510b82 0x1ab45e1817902ca 0x26b259ec3250216 0x1bac4998b3d0efe) (w 0xc9459ecbd50d36 0x227259fc4bb0216 0x2dae4488b438bf6 0x2c8e32e8b23167e)) (q (w 0x2cfe48185fb155d 0xe3c25886390a4d 0x2dee2fd88fc96eb 0x73c0ea8b751226) (w 0xd14375894f0556 0x192418c8b3f04e2 0x2aa42774b3f8216 0x2cfc5b54b7d8b9a))) (q (q (w 0x2ebe59186050c92 0x42c49584bb1679 0x2c042e54b3d8632 0x1bac18c8bd49767) (w 0x9c45e5c3451787 0x2f4e0858319167a 0x8bc0e682270181 0x1f43888291053e)) (q (w 0xefc1e2840f08ca 0x2d9c565841508f2 0x297c24a862109de 0x1e3444f84bb064a) (w 0x128c5e9881f112e 0x25e45918baf0cda 0x2bf430281e908aa 0x4cc27381610352))))) (q (q (q (q (w 0x2e614280e50172 0xf1a113c45512f1 0x1c2a1b6c43f06da 0x2c8e3898afd8bf6) (w 0x2ebe5088227024a 0x13744cb8bd38c92 0x2f6e05c828501ca 0x2fa61c484db08f1)) (q (w 0x11f4247836b1595 0x49406b84671422 0x89c22a829101e2 0x2ffe03e83c497fb) (w 0x119c1b583db06b1 0x11f426a8125154a 0x2fa4113817508f2 0x3c454d417588aa))) (q (q (w 0xd6c24b83da9537 0x1f9c5fe4aa58032 0x2a92600c0151636 0x5d454d846706d6) (w 0x300422a8be9044e 0x1c5c32e871282eb 0xd141a1827105de 0x1c5418d8bd50dd6)) (q (w 0x11f408281250e22 0x300e2fd87129803 0x284424783cf0951 0x3c409280d717fa) (w 0x139c59180150522 0x23140ba8161044e 0x29b41ed448f88aa 0x30161af835b036e)))) (q (q (q (w 0xa445fe85751431 0x123c2518c05002a 0x2fa446281751802 0x2f52600c455044e) (w 0x9540f14c078636 0x2af212ac5250a42 0x12ac5304abd8cf6 0x21c1b64a6188f2)) (q (w 0x1f422483c486db 0x2e45ed8c009813 0x23a05cc28501ca 0x27242274bdb8092) (w 0x1b744034c0b878a 0x1b41378b3f100a 0x2cfe1c783750ca2 0x226444982730db9))) (q (q (w 0xdd41c78b3f1122 0x302a59fc65100da 0x2c4c59f847d17b6 0x7a427381330ca2) (w 0x2cfe1138455016a 0xf14243843109c9 0x125c00b4bdb88f2 0x2012606c7e3121a)) (q (w 0x75436e890907d6 0x2a9436c826f181a 0x2f6c1ba838f0712 0x2a6c047846706d6) (w 0x2d40f484e70266 0x1b66113845500da 0xe4423e804917b5 0x115427386d91537)))))) (q (q (q (q (q (w 0x122428085f28db3 0x2f6c254838f07b2 0xa44078846706d6 0x1154273808f1646) (w 0x1b6454d8161044e 0x7a427381330cba 0x181459f8455016a 0x302c20083c48db3)) (q (w 0x1402552c4791537 0xa4450c85018aea 0x2a941c78389180a 0x11542518227011e) (w 0x11f40248aa49433 0x1b643368a190722 0x139c0998455167e 0x2d605a860503d2))) (q (q (w 0x1b661e2802d077d 0x224c1f5c1d507d5 0x39250cc7f9113e 0x2d605c8285016a) (w 0x300446284dd17a5 0x1bac1a240b988aa 0xd12552c31b180e 0x2cfe18d8b239776)) (q (w 0x1cf249cc93903f1 0x2e405a473d84de 0x94a05ac28501ca 0x2eee18c80b983aa) (w 0x20325e9c8111226 0x2eec48a4b3d967a 0x2cf41388aa51026 0x3006078846697b7)))) (q (q (q (w 0x1dc25bec42b16f9 0xb2c3644c0d83aa 0x168c255874702f2 0xdd412f826708f2) (w 0x2be428783450686 0x1cfc35586eb1582 0xaac37086e3129e 0x243c085831903aa)) (q (w 0x240c48b883d101a 0x20440858bd28597 0x119c2b880ce9583 0xa4414c829b0e8a) (w 0x128c2f98495036e 0x181c2ad85010c12 0x23f40858bba819f 0x9c456085fb100a))) (q (q (w 0x156c2b0852b0596 0x2eba14dc4550c4e 0x1c42165c4dd132e 0x119c1e080f100fa) (w 0x134c5b3836b087e 0x1154589822708f2 0xed4600835a932f 0xe4611384550722)) (q (w 0x12ac3c6873d16f9 0x15ec1c88479132e 0x224440f889d1132 0xb2c22a852b0536) (w 0x89c58980cf0ac2 0x16f2067c60708aa 0x2bbc525825784ae 0xb2e1f687448537))))) (q (q (q (q (w 0x39414280b5019d 0x243c1f5880c819f 0x5409443eb9256 0x284423c80550722) (w 0x17ec484499788aa 0x9c45608b3f16fb 0x265c2558a1907d6 0x15842ad8133091e)) (q (w 0x39414280b50c0e 0x231438b43eb819e 0x20fc3f48b3d17fa 0x123e11384551232) (w 0x204c3f7810b17b5 0x42c2cb88069433 0x286418d8aa517a2 0x9c409989970956))) (q (q (w 0x4946024997891e 0x2fa42518a1108f2 0x230250cc455118a 0x18a41ed8aa50722) (w 0x265c5f48a1909aa 0x129c113848f04e2 0x1fe2247c4550946 0x1d0c35786e51592)) (q (w 0xe440ea8afb08f2 0x207c44f88991126 0x14ac22a84a3091e 0x1abe5f782aa891f) (w 0x156c067848f07d5 0x39405a86070ac2 0x261c31540b5850a 0xacc05a40cf89da)))) (q (q (q (w 0x17ec49840b5850a 0x20121f5c90901cb 0x23140ba448f95da 0x16b453a417588aa) (w 0x23742fd88e88c57 0x2c343ad48c1816a 0x1fec2bd83450b9a 0x2394474842504e2)) (q (w 0x223430386510c92 0x2374463854b00e6 0x1902462c285016a 0x19024c3c5af0666) (w 0xbf419887450b9e 0xa8c40089871366 0x237c460860903aa 0x1cc41588e30aaa))) (q (q (w 0x223446388c50c0a 0x2392462c285016a 0x152c44688c515d6 0x231605a88dd118e) (w 0x2d44cbc5fb11b9 0x107c18982c69433 0x8945228415082e 0x7c40ea81d311be)) (q (w 0x20a441588e30b0e 0x23a42e088e1114a 0x23742a5807316b2 0x2864474865d0636) (w 0x231447588c7050a 0x7c2112c0b5111a 0x155446f81d50bf6 0x20a414285c1044a))))))) (q (q (q (q (w 0x231c03988e1114a 0x223446288eb11ba 0x1fec52e41f1816a 0x23ac0f888e504e2) (w 0x2374463854b118a 0x2f420f8c0b5111a 0x1bba112c4bb063e 0x197430342c78e76)) (q (w 0x1fee46082850b0f 0x2316460898d0509 0x25d452b87551649 0x1bac37786f1129e) (w 0x2314475831b068a 0x1fec472854504e2 0x237447088a51052 0x1d123fdc0b5111a))) (q (q (w 0x1d0c2bc86f512c6 0x7541388af9137a 0x143c59486fe918b 0x17c4a789d514ae) (w 0xd143b886eb0dde 0x16542cc8adf061e 0x7541388649118a 0x2bec16383448b33)) (q (w 0x9c42cc88eb0636 0x15842ad88e511be 0xe8c46087fb0a56 0x20a4142888d03e2) (w 0x2d605a88dd114a 0x2d20f8c10b1001 0x16fa142c2850566 0xe4423c42c78806)))) (q (q (q (w 0xc64153439188aa 0x1141c145998216 0xc5c0ec82a48707 0x2bdc0ed82a88b7f) (w 0x1bfe36886cd0cfe 0xd5c1aa83a91141 0x30c01380c08ff7 0x9ae1358346804f)) (q (w 0x2b72460c4d308f1 0x60c29148c58216 0xe7a0c1c6270a42 0x1d9a28ac5150812) (w 0x10bc27f48e19332 0x5bc04f4a19899e 0x30c115802f07de 0x169c13e402f817a))) (q (q (w 0x291628a863e82df 0x292250bc04b142d 0x277c2764ac186f2 0x216c2a0886293bf) (w 0x2b763278ade9593 0x2bb613a842b1555 0x11f423d8407073d 0x18c2594c45d164b)) (q (w 0x2aa42794b3d8b2e 0x2c3c2854b3f8b96 0x732587c379126a 0x2640624b5986de) (w 0x14840688522975f 0x2a412480ba81a3 0xbbb83c6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,163423802475829895813851561988),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(19,7674638256168252850309),(23,7674566192526900969608),(72,7379454324941129851014),(89,131401304367238),(90,7084364929169107525657),(92,3800322047248028737558),(100,163423802475829896913564516356),(103,69826371133534),(104,9187550532977523703905),(105,12081062043),(114,139654889193573),(115,8633945525140149616802),(121,35738289143846),(149,117658348617879),(151,13245230659421577183240),(171,75564874335441879479607453),(183,77077913385045457242562722),(184,21542453270),(186,968384432951255068),(193,9408961004756541432034),(201,77380661164111953040498845),(227,10773348923201055662084),(228,10773348927599370608644),(230,94569275629700),(238,10847144907794660253702),(241,95668787273862),(242,126455515512999),(243,126455112851590),(248,963857187447447575),(249,10367286364749420593160),(259,2515281252579394438835855339831324),(274,4685968444011913281567),(275,118210990350469),(279,11275640973),(286,10551960975468025602070),(297,292768063861080086),(298,8560329705973257404550),(299,1080995317645164735),(309,1441187618913361937),(317,8633945523490613641361),(318,77077913403061505019486370),(322,815204864639705113),(329,102266662445202),(333,77380661434356521609445582),(337,292754868580589576),(342,1909596066832236575),(349,65974992961560),(355,1144046262788169902),(357,1148557009912176828),(364,1144046262788087982),(365,1035937873579024425),(376,1441220604597764125),(378,16979361820),(379,139654889193525),(380,9335106449725394895010),(381,8633927506343123763357),(382,9335106447525834768546),(383,89464347903039054343880729),(393,21542740062),(403,170982581739551),(404,9408893426020367302818),(405,3121473),(425,80273342496835),(428,887298196832829572),(429,896305396087570564),(430,950348591616016516),(431,124804368744580),(436,1459221259950268420),(438,1044947826981871749),(441,112163609419908),(449,12027664488512367419431),(450,12027736546106405347334),(451,193520556679185),(456,8597182655676917653666),(462,963883583378350214),(463,1035941177416278150),(464,1035945575865442438),(469,140753260757118),(484,15053020595190753755202),(486,923326993851793540),(488,932334193106534532),(491,986377388634980484),(493,119860593524899),(496,15385070990219155111948),(499,4868332964281059952614886513688712),(501,17047715966),(510,124825649582289029129879566),(529,5192928284428313647687946682671266),(550,2941225),(578,227055460114458),(582,1148548761762881695),(583,16912728094),(600,127008492937417),(640,1884387),(650,1076488417469587590),(651,13614165527149926465544),(654,1441187618913329169),(655,67103020796438582157107354),(707,139104932995304),(708,2515288693821595319438654726225964),(712,131957301805228),(713,138554371571884),(716,170428664635417),(720,13503521126143398363182),(721,13503584177088541343790),(722,13503584176538181550126),(733,1144046262788341934),(734,1080995317645164718),(735,170431215050799),(754,1004420922859872286),(773,138555109081189),(777,2398346971949840908308),(780,14430011540),(788,1144034165945630846),(789,5192928284126082192805731006800076),(793,38387453524891684802445374),(795,999917328869679127),(825,11275313192),(826,14351864145614343290884),(827,14499438098204019703812),(828,1144037465621381278),(829,3449113),(830,14352044302795457003554),(831,14942159955973048942596),(832,15089733908562725355524),(833,7748447747163028619411),(834,154487894032464),(835,2398346971949840908296),(836,1544791853705510950),(837,22065294554938933353062422),(838,3547445),(839,1261048030589820950),(842,3350793),(843,3318031),(844,170427053948935),(847,62870636662092569238446216),(849,3514649),(850,3547417),(851,3547421),(852,140204444623080),(853,3514655),(854,3547423),(855,197366498246678),(856,3252517),(859,3252519),(861,3350823),(864,1720444884228038750),(865,3481897),(866,3137895),(867,3547433),(868,14499618255385133416482),(869,14352044320389790793794),(870,14610298719827390726178),(871,14499618272979467206722),(872,14905446625006743552034),(873,15089914065743839068194),(876,1044949476249747589),(877,3837359660480806289416),(878,3800484181232660586504),(879,138553499181212),(882,3547447),(883,139654956302364),(884,756685010740740136),(890,3547457),(891,3252551),(893,3318087),(894,14942340130748496445506),(895,421967749342159459622329895565776155459588),(897,4169450589554852831249),(898,3481929),(899,1013428127752904902),(901,80273342496868),(902,900800198816596040),(903,14610298737421724516418),(904,864771401797632064),(905,1134987379439861884),(906,1143994578694602878),(907,1080944183911415920),(909,562985691710398502),(910,3137879),(912,170439202234403),(914,963850593599782998),(915,1035908187637710950),(920,138551350526005),(921,684627416702812184),(923,3416421),(924,130870057188811306558496776),(925,3449191),(926,1080969466973855761),(927,3481959),(930,1148557009912430780),(933,1008886589873487968),(937,1002751380351690879196421210116),(938,3481969),(939,9445818456959444705440),(942,810728206269186100),(944,3449209),(945,8855301925678172479529),(949,657604719426961424),(950,38884340957047103400135936313234882695),(952,31434469665959508711882760),(953,109959283810345),(954,3137905),(955,1117012568181407864),(963,170430141308959),(967,29058646038),(968,900799093062967305),(987,25703202838),(1004,8523538463),(1021,1477290635920277571),(1022,711649014467035166),(1041,9408893443614701092999),(1053,207262304419900),(1065,8486403092793753395252),(1079,77380661434346623454363806),(1092,8855473082259450224692),(1105,109959283875945),(1107,1080990362527146085),(1109,2064505),(1111,900806791725064255),(1113,1474681),(1116,2292169806060729590867540364697608),(1118,1116972980930379896),(1120,1148538315932844230),(1122,1396151621163147289),(1136,3088737),(1177,175926223011871),(1178,1540287703718486089),(1179,118210788769939),(1180,13023869716791220813832),(1181,2892057),(1182,18858385502),(1183,210015244443679),(1184,14430027926),(1185,3468379737509561810952),(1186,3579060201952221798408),(1187,3579091736498750930966),(1188,1148536116574019782),(1189,3383639),(1190,3800452665382795550742),(1191,3383607),(1192,2547993),(1193,279244069295800328),(1194,34086538362900),(1195,131948442361897),(1196,3416445),(1197,2629913),(1198,421971238626579806178417046278520461901828),(1199,1071984270166614182),(1200,1720444884228038718),(1201,175934544551984),(1202,1153061708313116883),(1203,2810137),(1204,154487692648470),(1205,423386195406536712),(1206,3468379739158829252625),(1207,188574767759422),(1208,170430141284383),(1209,1148536116573626521),(1210,3383679),(1211,689133764974657566),(1212,115462211281029),(1213,2892087),(1214,1157564209166024768),(1215,99510097608728),(1216,950361786426810514),(1217,1157565308677881920),(1218,1157562001888608320),(1219,9445881521099398045855),(1220,210562987049040),(1221,84120693014568),(1222,140204713124072),(1223,67704495036438139928051784),(1224,64987179143083960426365063),(1225,1157494381789249600),(1226,2941271),(1227,14362320982),(1228,3514721),(1229,2892097),(1230,176478126587984),(1231,34155880939183128199897108),(1232,1040449725517078678),(1233,1013428127752511638),(1234,896315842521899142),(1235,1153061709319864508),(1236,999917328266420359),(1237,13208332683068834390054),(1238,210015244501057),(1239,188570606731312),(1240,2629943),(1241,5192923331761462141452026243301538),(1242,180871340670984),(1243,3023207),(1244,1116976830227611700),(1245,2150158270771006118241827568320546),(1246,34156213174255431560069158),(1247,1540300897388191759),(1248,7933005284632488460420),(1249,572010485298888735),(1250,16912449589),(1251,194068164886576),(1252,1044947826982305928),(1253,3416373),(1254,968387732626989206),(1255,1080947481573662744),(1256,1445725306757038142),(1257,544992733879042096),(1258,3383655),(1259,1144051204818452520),(1260,9445881507353287975065),(1261,1445725306958438462),(1262,227055460081686),(1263,53332622893078),(1264,436900846740570134),(1265,15200626083974682902576),(1266,38387453524891684802379814),(1267,170978420703292),(1268,13422796872),(1269,16913072200),(1270,1720444883153960991),(1271,27716272150),(1272,13422362677),(1273,13423247432),(1274,9371909852130196578344),(1275,14362001461),(1276,63475173286816934754680979),(1277,1121525515468800072),(1278,124259512500402),(1279,3579091732646768836616),(1280,1044947826982289544),(1281,12080619572),(1282,16912908340),(1283,9445818456958974943392),(1284,7416311777694326096017),(1285,508942496181854246),(1286,1071983720075149383),(1287,138548666081304),(1288,14899929238),(1289,10201571352),(1290,16912678936),(1291,1044962122310688903),(1292,9445746389468392456351),(1293,21542740048),(1294,115461875736729),(1295,210021687222337),(1296,69823350833190),(1297,170432825663526),(1298,226503757905980),(1299,69823350931494),(1300,77380661366797577248817318),(1301,118210654806169),(1302,10200981528),(1303,12080840728),(1304,436893148682633264),(1305,27649646686),(1306,633902378027445672222330732703),(1307,53332622893126),(1308,69825498636358),(1309,4685909891719535009830),(1310,1441221704109391903),(1311,12885426229),(1312,210562785665094),(1313,3449161),(1314,633902378359536630985406341254),(1315,3837359660480806305800),(1316,31435650401713008532832264),(1317,1153061709319880926),(1318,3449143),(1319,3137847),(1320,69825297104934),(1321,5608458756888971116553),(1322,131949516365865),(1323,3449129),(1324,9298023808193663434908),(1325,1540300898059345990),(1326,175930383802416),(1327,194072325898302),(1328,64987511328579827870072894),(1329,628940642424295230179183345806),(1330,3514711),(1331,23018651670),(1332,89464680070542517336350758),(1333,69825297129510),(1334,1139534965237235890),(1335,8560329696077853819015),(1336,436900845264027708),(1337,193521630584905),(1338,633901471333153051284107559116),(1339,1148555358832025663),(1340,1040449725516660871),(1341,1126024165750988987),(1342,11879637126),(1343,1148555905367113890),(1344,62870046267194771252543621),(1345,3514697),(1346,257515709381291302889053274120),(1347,1080943079768596521),(1348,279803768023161519357078847496),(1349,1396163717603049503),(1350,153941761531912),(1351,14647012050793696116740),(1352,2548009),(1353,163279154626568),(1354,1261030437330010129),(1355,31433842382079911780335624),(1356,63473212942080005791004769966870593570),(1357,594281344819665938696702656648),(1358,99136086609449551411879944),(1359,99136086609449551411879961),(1360,99136086640987943144570948),(1361,1148555359906676799),(1362,69823350833174),(1363,72541747719780215866728457),(1364,3023201),(1365,4169450606599229538352),(1366,1157562001888608356),(1367,1157565308677881968),(1368,1157562001888608368),(1369,8855121781692070961176),(1370,180871340654600),(1371,12886376512),(1372,227057674493990),(1373,71939277558301698171330705),(1374,154485746286640),(1375,756683907134595081),(1376,257522661590305910379017478152),(1377,8855419053362740494448),(1378,12987016795678822875185),(1379,999917328870793417),(1380,1080956277666684968),(1381,579421832775745762476176982148),(1382,47833453740054),(1383,9298194926832661831741),(1384,1148548761561579679),(1385,23624147041),(1386,7895855029175781105673),(1387,153934379556871),(1388,9298059818841827450941),(1389,238048629997616),(1390,1148557009173881022),(1391,1153061709319880894),(1392,170437120409622),(1393,1261048029516038149),(1394,10603634718),(1395,633902377769191254640641196191),(1396,99136086640987943144554504),(1397,279805884676485114675465625625),(1398,4169450606599229415441),(1399,1153061709319749822),(1400,13577880128860883583024),(1401,13423386756),(1402,115462143901828),(1403,14647012050794166018052),(1404,1612349146718330921),(1405,13208440776058102145065),(1406,80273342496893),(1407,1720444883154198590),(1408,123314603042287727034376258),(1409,12885893184),(1410,1157564758922084464),(1411,115462144172179),(1412,16644022392),(1413,1261023840260128773),(1414,130870057179804107303755784),(1415,7261949466474830632652094374076489),(1416,13208440776058102145062),(1417,1148536116574019785),(1418,1441214007528095785),(1419,1657386792460812336),(1420,1333122667527872547),(1421,968373436358566035),(1422,1044945627757215825),(1423,16913465464),(1424,138551887700040),(1425,572008834085142576),(1426,8486470663288422318214),(1427,170428463259667),(1428,8486470657787508711558),(1429,136347026006057),(1430,193522570109019),(1431,9445872513900076302508),(1432,9150589481488032718968),(1433,5111763974926640269414703129788552),(1434,17046683769),(1435,1148557008100139167),(1436,112163609419941),(1437,193522570108959),(1438,14093884491596093440062),(1439,4169459613798484279344),(1440,210015244132399),(1441,138551350829120),(1442,136352327082009),(1443,1585385280428884065),(1444,1612345848116068393),(1445,62871559003799854209179781),(1446,1720444884026662943),(1447,991299),(1448,7674777890300112208007),(1449,14362288214),(1450,139104864895004),(1451,77380661434360918045065336),(1452,905331838540906661),(1453,139104865599608),(1454,9408979024651467956344),(1455,28991823952),(1456,74961333861926786544353400),(1457,8191322758106250936466),(1458,13208440776058102145094),(1459,981897982156210240),(1460,1148557009039663292),(1461,16913006656),(1462,1148557008100139198),(1463,170428463308825),(1464,77077913200374231879377041),(1465,1657386792460812368),(1466,77682892794679637919211686),(1467,194065480204296),(1468,1148557009375576286),(1469,15436062822),(1470,17046683773),(1471,1148557009375445182),(1472,170427591024662),(1473,18858582120),(1474,89464347903035205851840537),(1475,9445881522748330090677),(1476,47525377332660032134062992879561867270),(1477,210015244607582),(1478,4259615213975922570278424086425014243451830306),(1479,544992731194376200),(1480,9445881516150925017278),(1481,19932323944),(1482,175934679785537),(1483,122105418783587037975224354),(1484,108312969494662),(1485,1053962173398220900),(1486,89464348029139843910148101),(1487,127008023060630),(1488,544992731194376212),(1489,10367538570177045381128),(1490,31433842382078812268691464),(1491,3088713),(1492,1720444883154100286),(1493,9298167939327006572692),(1494,9445881522748665872591),(1495,62870636653085369849487496),(1496,72845418376549429549342860),(1497,67798091991572551582523688412303081520),(1498,15053047628335000698926),(1499,1148557009375109293),(1500,981902380337037398),(1501,415998331756530938785947517062),(1502,154485544763414),(1503,69825498693697),(1504,1148548762098712766),(1505,176475978588182),(1506,238048629997628),(1507,122060220711062),(1508,4685896368825488072733),(1509,292768063861022742),(1510,227057674731585),(1511,194072325898305),(1512,4685968442362645954608),(1514,27716468758),(1515,28790497360),(1516,77077913385040509440196770),(1518,10367538587771379154952),(1519,257520847316015645218132074504),(1520,69825498693694),(1521,5192928284428313647703888930029727),(1522,118211593429015),(1523,28790497374),(1524,968389382498754719),(1525,8634058126677383905428),(1526,8228216240753963761694),(1527,2941239),(1528,170432825663510),(1529,122408425186410819356295234),(1530,119688342092277903713206338),(1531,140754200436967),(1532,140204444623079),(1533,1945624865395163198),(1535,8560226109437932347527),(1536,115461875736723),(1537,1134987379439861861),(1539,227057674493974),(1540,8892375589155761168519),(1541,594281344819589377503037358216),(1542,31435871632027606571098120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742999,get4 s2742999 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742999 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f4e08080f10dd1 0x17825edc6c50a19 0x26fc1fe4bfd882a 0xff64a5859d06ee) (w 0x26fe23889950a15 0x171a602c38f077d 0x195432147758eea 0x303e4a5846e8cab)) (q (w 0x277a608c6c50c59 0x111427f4c13895a 0x305e0d882a4982b 0x4e260cc11308dd) (w 0x17ec4564c1b81c2 0x12d418d896e983b 0x22c45a48850983f 0x109445b85550ac6))) (q (q (w 0xd541ab852b0752 0x1c8a610c73f0e0a 0x16bc3224c238f1e 0x309e3048646984b) (w 0x16cc614c38b0a41 0x30b62d3863e9857 0xd5c52d84b512dd 0x30c622a8972985f)) (q (w 0x19125d3cba70759 0x30d62d68c33899a 0xd4a61bc49d117d 0x2d221a9c017001a) (w 0x13443224c3986ae 0x30f61c783c29877 0x30fe2d684df0c89 0x22b415c85ff10d9)))) (q (q (q (w 0x310e30489869883 0x311643685ff1159 0x311e23d840708f9 0x1aa2504c1951411) (w 0x1b944b84c498ac2 0x2bba625c4730e46 0x156c3034c4d8c92 0x31461f48466989f)) (q (w 0x21b2629cc1d117d 0x30e44284c558bfa 0xe544a44c579162 0x30e629f8c3898b3) (w 0xd1262dc1710685 0x156c4e44c5d84de 0x194c3034c5f871e 0xc6408b8c4a98c3))) (q (q (w 0x31561598c549897 0x315445f4c63910e 0x31961928b6e98ab 0x22fa633c6670c0d) (w 0x66c27f4c698bfa 0x31b622a847898d7 0x31be23c805508f5 0x49c638c39708fd)) (q (w 0x31d618c834498e7 0x21b263bc45518dd 0x18ca63cc5fd056e 0x221c46185970636) (w 0x19743308649116e 0x116c009463386ae 0x272423e847f0802 0x27260258053078a))))) (q (q (q (q (w 0x314a63dc05308f9 0x198462a4c7d8c92 0x31544d6888698ab 0x296c25a8a650efa) (w 0x197c6294c5586ae 0x190a62acc551152 0x318a63fc63f04ae 0x2942617cc2f0636)) (q (w 0x3062631c31b03aa 0x12d44d64c8186ae 0x19a446188871907 0x230c52d871d0ca2) (w 0x22fa38ec3570ca2 0x10943fd4c7998f2 0x31f663e88c2990b 0x22ea643c1e500b1))) (q (q (w 0xe5c2404b4f969e 0x322e3af86029913 0xd0a646c6e50b31 0x117406b4c8f85de) (w 0x3a608e80e90522 0xd4e45a801306a5 0x31c222ec24b0bc1 0x100c32248b58246)) (q (w 0x11543834c718802 0x2a92649c3951923 0x30e44584c9584e2 0x30e62b085551142) (w 0x31aa61bcc1d186d 0x116c6374c6b89a2 0x1d0454187fa992f 0x1bba64cc5370a16)))) (q (q (q (w 0xe8c6424c9b9486 0x1c142958c371152 0x15942ad8c56990b 0x14ac39f8c851142) (w 0x1ed4640828498af 0x321661b88a90572 0x22b464ec5ff10da 0x315c38f856510a2)) (q (w 0x315c38f8c84993f 0xc3c5b74c45988a 0x16545258adf0bca 0x314c5b2850b1186) (w 0x1ed43fd870113aa 0x1b8429583570582 0x327c450842518ae 0x15744588c371152))) (q (q (w 0x2c3a2f2cc4510a2 0x1c044ea8c530c12 0x229452d87fb1186 0x21442ae88b10bca) (w 0x327c4508425188a 0xd5c2958c570e3e 0x17963038c371152 0x1792587c2710b95)) (q (w 0x31162f28c7d18aa 0x143a629c5431159 0x1b945fd4c5593aa 0x2a9415384f10b86) (w 0x2684255810514be 0x30dc45484550962 0x221c32488c30636 0x311445285e50cc2)))))) (q (q (q (q (q (w 0x14925fdcc1d117e 0x156c1c782551392 0x297c2e284f09393 0x11e42558bd10c66) (w 0x30dc45485970636 0x221c5fd88b108aa 0x179432488c30cc2 0x31144528c1d117e)) (q (w 0xe2424a83528b8b 0x311445284a30b8a 0x32621a9cc1d117e 0x171645083570b2e) (w 0x13c2319c31b0c59 0x17b423d8bfb8956 0x1cbc452855d01a2 0x25d431985950e0a))) (q (q (w 0x198444387fb0e02 0x10942e288b1188a 0x192446183531142 0x22a42f28c1d117e) (w 0x32744284c45986e 0x1c04456894b188a 0x22a445084250ff6 0xa9a622c353186e)) (q (w 0x1b946228c57820a 0x221c18d87fb0e12 0x22a445084250cc2 0x19244618353186e) (w 0x17962f28c1d117e 0x17923fdc9890c61 0xd4e1a988a118a6 0x1ed415b828510a1)))) (q (q (q (w 0x11a461b88a90572 0x181c32e8c688bcb 0x22dc2b085e510da 0x158430345e586a6) (w 0x22dc60ec65d110f 0x22da45fc8bf06a6 0x22a2622c3531892 0x17944528c37185e)) (q (w 0x179645f8c451186 0x28ea45fc1211421 0x26c0624a3b83aa 0x30843034c2f8886) (w 0x22dc38e8c810e3e 0x228462087b506a6 0x1c7661b88a90bca 0x22dc3348c410585))) (q (q (w 0x7a4303828506a6 0x1ed438e8c371152 0x4bc61c471d9882 0xd5c039871d0a56) (w 0x1ed41a988b706aa 0x4be2f288a11882 0x158c303865d18f1 0xd4c45b812f10a2)) (q (w 0xd4e21885e2825f 0x2f8a1aac64b1885 0x4bc5a745e58c96 0x1c762fb88ba825f) (w 0x15aa45bc12308f9 0xe2c1e24b4f83d2 0x30de25b84ec9843 0x289261cc39f08f1))))) (q (q (q (q (w 0x116c23d4a2585ce 0x22b4620871c9887 0x2b6e1878ada8e3b 0xd0a5d6c4cd1759) (w 0x21c1e04c4185d2 0xf2c21a862a988b 0xcc40ab462b8cae 0x86c53f82fb02af)) (q (w 0x149a629c28704fe 0x10cc55d4c698b4e 0x31e62a686029577 0x3400980170e65) (w 0x3c43414c7d8f8a 0xb540af4c8188b2 0x10bc21d801285ab 0x14ec2a6890e990b))) (q (q (w 0x327608982a69933 0x129c3f44c9f929e 0x2b0a651c0e11943 0x2302561c919001a) (w 0x1a640e348c188b6 0x1b3433f86b10232 0x10442de41c78da2 0x2a4458c425984b2)) (q (w 0x212413885451446 0x6c43338653107a 0x1ac625a846c8d33 0x212432485fb1089) (w 0xaa43718a650d62 0x1a6441682850226 0x1eac159881d0362 0x1a6615b88150572)))) (q (q (q (w 0x165441484dd0c89 0x21243f8830f0226 0x231460b82a90a1a 0x1af44a789d51446) (w 0x20f441a82711632 0x6c429585610ab6 0xacc40e86990c0e 0xadc40a82b90f56)) (q (w 0x21142fd88308d33 0x26ac4ca8470908b 0x2c4441a499586f2 0x6bc0d88b84906b) (w 0x21042fb88309623 0x3296255846c970b 0x2c42653c6f70e91 0x9c458c4b119726))) (q (q (w 0x1432654c54f1633 0x20c2655c6e10e7e 0x253c6454cad8a82 0x1b945704c8b9446) (w 0x209434c883095c3 0x1b8436181f700e6 0x6bc0d881130552 0x181c29582b7102a)) (q (w 0x6bc15c87aa835f 0xacc05a87aa835f 0xadc40a81af0572 0x2d65c2849d105a) (w 0x21020d7c5a715bd 0x10ac2794699995a 0x20f458c8814905b 0x198432e82b7103a))))))) (q (q (q (q (q (q (w 0x1b0c3af86031082 0x2c6605a86e1129e 0x2f6e4b0859717b5 0x32b61a289b1182d) (w 0x20944ea8b9f1069 0x180c58888290ebe 0x1eac42088150226 0x207415882b3055e)) (q (w 0x209608281b10636 0x44c41484dd0e41 0x32a440a82b50f56 0x180c3f887690d8e) (w 0x192440e88410632 0xaa441288490c9e 0x2d40d88b19182e 0x207464588488e43))) (q (q (w 0x1974331864b1082 0x2d40d88721107a 0x20541388cac8363 0x2e1432e883d056e) (w 0x1c86424831b016a 0x198434cc6991079 0x1a623d5c0b50cc6 0x2074390864b0c92)) (q (w 0x211405a81b10f56 0xc6c527862c816b 0x1a6621384f28363 0x1c8629184090739) (w 0xd4a3d5c5950b8d 0x8cc2c843538b5a 0x1a5458043f187e2 0x197c303469580ee)))) (q (q (q (w 0x2d42ff88188fe3 0x205660f86b0816b 0x2d441848198226 0x20762d782f8816b) (w 0x6ba38ec71d0f69 0xa245b841af8c96 0x209629c8afa8f6b 0x2ca2414c52d16c9)) (q (w 0xf543154831801e 0x16262b685888c57 0x2cca211c6590845 0x12fc1fe48358796) (w 0x114c1e5845087fb 0x114e2998af888a3 0xff241ec459160d 0x2343d043fd8832))) (q (q (w 0x33449b484190ca 0x2d406f8752908b 0x1e4452987b88ea7 0x24de3268a4a9093) (w 0x12dc44f8be30ff1 0x225c40f84ab096a 0xa1424e888e94a7 0x250a57cc2b90f66)) (q (w 0x12744478a530226 0x224c32e8af906f2 0x158444580730aaa 0xae43d98563109e) (w 0x128c24a8b6694a7 0x1974529860695f3 0x259e4b38c1894a7 0x143257dc2c90549))))) (q (q (q (q (w 0xde42854b07847e 0x2c66089813a9623 0x11b2594c9011735 0x47438a4b338212) (w 0x17dc4974b658246 0x2e161bc846e96e3 0x7225cdc1150551 0x22ac49641c9843e)) (q (w 0x305e2fd892097c7 0x12dc4754c8b9202 0x12d44094ca98976 0x234a654cca91002) (w 0x228e45189030a8e 0x22f231ac6350be5 0x191a656c70b0bee 0x45c4ef4caf8b6a))) (q (q (w 0x32c62fb88dd100a 0x32ce48085f71239 0x23dc65ac5f711d9 0x32e62fa88f8996f) (w 0x1e163c2842b1019 0x162265dc6491495 0x32f62e385cb0446 0x147a65fc9890d81)) (q (w 0x5c41a0451f8666 0x3112661c31b1983 0x12fc4dd4c4586de 0x4f225ec0b5097a) (w 0x2d454c44bf821a 0x19d605a86749533 0x1a0233bc0b50ced 0x2d45474681816a)))) (q (q (q (w 0x19fe05a867e951f 0x1b4a368c0b50da1 0x2d436646d3816a 0x19f605a867c8d9b) (w 0x2e32364c0b50d91 0x2d44dd4b8d816a 0x2e5e05a8b969377 0x12103c0b5040d)) (q (w 0x2d40644005816a 0x2bde05a8af68193 0x71a37fc0b50dfd 0x3bc37440b5816a) (w 0x71e18f89ec81df 0x27b633f86b903b9 0x19e623e84070cf1 0x71c5e2cbc50efd))) (q (q (w 0x19d434841c7863e 0x19fc359467580ee 0x1ace21285ca8d23 0x5c00680130e95) (w 0x1a041e44cc591e6 0xd1c1888b96998f 0x12743de4cc98686 0x121c2068c7c9997)) (q (w 0xfb45ec8add199b 0x1eb4211830116d2 0x1f22211cbb70f8a 0x33345774bd98bee) (w 0x2da41f6864f15ba 0x125463e4ccd8602 0x334625387a6999f 0x1ea423484b71961)))))) (q (q (q (q (q (w 0x32c66658ccd065e 0x292c24384d918f9 0x32c415987c89997 0xfb43278ccb0f76) (w 0x26f2658c30116d2 0x1f0406081d51566 0x31f42d984030822 0x15044bf834b092a)) (q (w 0x32c42ca82b30f92 0xca411682330f7e 0x15e421187c7199a 0x1f141808b6907da) (w 0x2b72119c33b0f5a 0xf941e04423903a 0xdac6288029103b 0x35606a89809567))) (q (q (w 0x260625984ad0e1d 0x24ca658c23f0b41 0x332e18c82a71362 0x14a2666c1cf1419) (w 0x15dc3124cd383c6 0x73c2944cd58ae2 0x148c02b852099af 0x336e2ba857319b3)) (q (w 0x337638786f70709 0x30e266fc1d50549 0x26ea670cc7708aa 0x7540fc4ce38b06) (w 0x339e2fb890099cb 0xacc674c5ff10f9 0x3352676c90119d7 0x17f44904cef8cc2)))) (q (q (q (w 0xacc677ccef10fa 0x44c4f7434f869e 0x248425387e699e3 0x24742fb8b288fcf) (w 0xf3c1ea83d9069e 0xf3e0688cc4869f 0x78a1eac11508d9 0x44c55243d980a6)) (q (w 0x12d460f847099e7 0x148c66d81e299eb 0x336e10a85750ae6 0xa3466d85551965) (w 0x336e1a78215041e 0x1f9e17482e70fcd 0x24742ae81fd0a45 0x336c2ba857319ce))) (q (q (w 0x336e253830a83fb 0x83c3a28cf7856e 0x322c1a785710432 0x1b4a67ccce7123a) (w 0x24d267dc2df05ca 0x13b44794cfd9296 0x115450889a30956 0x42c4cc88e31016)) (q (w 0x330c37981050226 0x97443e87e70682 0xadc1a788970636 0x339c48e8cf9124a) (w 0x1f9c16087c48fcf 0xa123f3cce7123a 0x181c33388f319e6 0xa3412e87c50586))))) (q (q (q (q (w 0xd3c44b8215041e 0x22c1e2480b90c2 0x21f415c880a99f3 0x202e3f389010bfe) (w 0x33fe43e85ff1201 0x2b02680c0730ee1 0x202c6594ac1896a 0xe0408c846e9017)) (q (w 0x137449a88e29a07 0xd3c10c8215066a 0x252c0fe890d0956 0x339c354891c91c7) (w 0x1f9c146880b124a 0x1f9e1a78215041e 0x9741a288e30dd5 0x18fc187834f112e))) (q (q (w 0x202e2b985770c82 0x170440589fb1965 0x85410781e9051a 0x2182405c7e7069e) (w 0x202e3f3880b0402 0x83c10a82010519 0x1f9c40585d9069e 0x238e08b894c9017)) (q (w 0x340443e82b90f89 0x9740ea831b0bfe 0x218429581fd121a 0xa3448085c113f6) (w 0x225c3f38215041e 0x7f64058925069e 0xd3e48082b919d1 0x32cc3f3820103f9)))) (q (q (q (w 0x80602b8c7a83fb 0x1d3a3f3cc550ebd 0x17f443e480b8da6 0x279c64e487d8566) (w 0x15dc268863e923b 0x21f449044d18ae6 0x32fa43ec6070cc2 0x18c2490c4b5084a)) (q (w 0x12d4089831b0f6e 0x344486859713cf 0x197448c85750ae6 0xd3c3e28649124a) (w 0x197c479887d112e 0xa1443045758c0e 0x1f1432f88f3056e 0x33fc3038575069e))) (q (q (w 0x252c5c24575982e 0x33d42848a5090fb 0x44c18d89e7096a 0x15d62ba8900982f) (w 0xd1a4dbc9b71621 0x15f44dd4c558626 0x256c25f457f8afe 0x194c268495b868a)) (q (w 0x44c3db89ac89a3 0x29043604c7b8636 0xd246774a4186f2 0x181449286410566) (w 0x32fe2b985770aea 0xc3c1d584ab14e1 0x32fc44b85730c82 0x15c449289a705ba)))))))) (q (q (q (q (q (q (q (w 0xeae2ba86050aee 0xeac47984d10669 0x24943208219042a 0x15cc2bb85750c0a) (w 0xb0a10acc8b197e 0x10542958ac1050a 0x15c430285730bc2 0x1f140398ceb03fa)) (q (w 0x21842aa890d1202 0x15d44fd89190ac6 0xc6c60643ab842a 0x23cc225879d04de) (w 0x1cc67588970756 0x1784430890d1202 0x24644fd85630aaa 0x14ac0fe85710ae6))) (q (q (w 0x1f1410a85750c0a 0x8641078cf683fb 0x15d43028cd519da 0x156c412890c841f) (w 0x27544cc8a7311a2 0x8541a386eb0de6 0x15d43028cd505ba 0x225c107886104e2)) (q (w 0x23ca0fec1fd19da 0x7f664581fd093a 0x7f2028c051073d 0x8c00241fd869e) (w 0x6fc13381fa841f 0x7f60fe8cb2842b 0x1b5a10cc41f09e5 0x9dc03480610cee)))) (q (q (q (w 0xeae18a862c869f 0x74e36681d3151d 0x1a021a0c2710681 0xaaa225c1090222) (w 0x88c2e344d183aa 0xec15442238b96 0x1b2435a45718226 0xc54368457383ba)) (q (w 0x73c1554575863a 0x1b264ba86c08aef 0x13a236bc83b0c05 0x1140fc44e9884a) (w 0x1a0201ec385007a 0x171c48b479d8232 0x7dc0e481f88f8b 0x20ee1388b168393))) (q (q (w 0x1ec43e582330f99 0x70c0de895c8467 0x225e052805890c3 0x9a613482610d99) (w 0x11ba0b2c165067d 0x169c32048d1822a 0x240608a82a691e7 0x86a194c1fd0651)) (q (w 0x7f43b6421b83fa 0xbee0fe82fa8edb 0x29d2073c1fd01cd 0x7f417c490d83fa) (w 0xbf60fe82fc85f3 0x3248cc1fd15cd 0x7f413d400d83fa 0x4e0fe801284f7))))) (q (q (q (q (w 0x208a00bc1fd002d 0x7f42f2482383fa 0x9f60fe827c8bcb 0x2faa492c1fd1365) (w 0x7f40b7495d83fa 0x26ce0fe8aca82df 0x314a4e4c1fd1391 0x7f464249fb83fa)) (q (w 0x7f60fe842294e3 0x1fdc4358b371109 0x169413085cc8847 0x343ae42618b8e) (w 0x2b0613885cc94eb 0x1c4a565c3170da1 0x29c40068ae7802e 0x1c9a59bc43b085e))) (q (q (w 0x2fae00680170026 0x29d2606c5e70c7d 0x1ba253ac0170026 0x2462629c00d002e) (w 0xccc6124987930e 0x3216199821a984b 0x2b9a645c28f10dd 0x1b42573c00d0026)) (q (w 0x1f4a16fc2df05ca 0xccc6574cb385de 0x32fe11987b2995f 0x2bbc56f840d09c5) (w 0x5c009801899ab 0xccc17d4019801a 0x314e0098c5299cf 0x2e6c480824103b9)))) (q (q (q (w 0x1c86390852499d3 0x2aa42e54ceb8aba 0x86c53f81569553 0x1a263448c1882af) (w 0x1dda676c1130271 0x1bd43ad4cef89ae 0xb2c2c8874499ef 0x106c1bf894699ff)) (q (w 0x7642864d018966 0x1604671459b8b36 0x341608d875c99c7 0x195267bccf70689) (w 0xfd42e44d07865e 0x2af409e43f58b9a 0x342613283448b9b 0x4f2685c5b90c8d))) (q (q (w 0x1c141d74bdd97ba 0x246651a89189a1b 0x1dda43ec87d0d35 0x33ba51ac4c5099a) (w 0x308c5c24cef89be 0x308e626830f170b 0x343e24984a114e9 0xe82688c0610275)) (q (w 0xe861e183c707fe 0x331a689c5950a4d 0x266c1a34d1586f6 0x3044286499b89e6) (w 0x2c7602d8b1c9a2f 0x331e1c0837f198d 0x172a689c3751a25 0x9d41a24d198856)))))) (q (q (q (q (q (w 0x347605580c29a37 0x264c33284b511ed 0x2b2a332c6151136 0xccc56f4acb8622) (w 0xc7c59e4d1f8b6a 0x348e21383ae9a43 0x2182692c10d0271 0x299c23648618382)) (q (w 0x10342088a6294cf 0x155447e4d278b6e 0x19042068aee9a53 0x18345974d2b8c12) (w 0x9ee1a8827b0506 0x6743308a191a1d 0xd462d485268507 0x21aa50cc58d0651))) (q (q (w 0x28644d34d0f94a6 0x16a42f14d2d835e 0x6bc50c85dc9a5f 0x14922eec16f0b4e) (w 0x15244194a1980a6 0x295652a8ac89a63 0xc0c19485b515b9 0x32ac15442f985f2)) (q (w 0x34009870c9593 0x14d447e470d802e 0xe2c1a84add9206 0x32ae2188d2e86a3) (w 0x2352697c3310435 0x1a7a699c5550aae 0x16a4614469f84fe 0x176e2d885da8b53)))) (q (q (q (w 0x3212614cc4910e1 0xde451d4c858662 0x34de21980bc9a6b 0x13c269cc5bd15bd) (w 0x137c386441d883a 0x135c6294d3b89ae 0x337c5278b3c9a7b 0x350602f813c9a7f)) (q (w 0x2faa6a1c07313fd 0x34ac69c4d4589ae 0xc2e167830a9a73 0x242a6a1c4251a85) (w 0x26de2b78b17136e 0x10641fe859d13c5 0x106613282de87fb 0x25924cec99d068d))) (q (q (w 0x155c1a849e38b66 0x19363268bac86a3 0x20ea28fc4df0a3d 0x199c60a483b8a9e) (w 0x16a62ab85a8975b 0x33922f2c4dd0bc9 0xbec0ab4c158a7a 0x177632c85dc82af)) (q (w 0x349a66ec35719b9 0x15b46714ce58b66 0x15fe2b6857e99c7 0x2c1a663c357198d) (w 0xc6744b0783b2 0x2a665c58a988007 0x2c6232fc65f189d 0xcc44924b1980e6))))) (q (q (q (q (w 0x20cc402833319d3 0x165c4f24d278c12 0x2b6e56d873493cb 0x243a6a3cd3511d9) (w 0x178a6a4c5510a7e 0x1bc09f4d4b8b62 0x353e2608d209a9b 0xf126a8c2bf109d)) (q (w 0x329c2d04d5380fe 0xa945f7850e9aab 0xfb61f689a69aaf 0x356626f85b31575) (w 0x1a6a6adc53903e9 0x202c2d24d5d93de 0x32ac12481e29abf 0x1c006855706a2))) (q (q (w 0x75435788249957 0x209603685cc8d5f 0x261c17e82cb1a75 0x192430487ff06aa) (w 0xccc6854355976e 0x2ac69b4d0b89be 0x1bac0b281789a6f 0x596371894f0d56)) (q (w 0xd1469dcc9f0dd5 0x358e2b8813c9ac3 0x1bac377894f0cf6 0x359e32e8bf69acb) (w 0x1b4a4bdc97b09e5 0x216a6b4c26d04ca 0x27b26b5c5470aa6 0x14bc4664d6d8486)))) (q (q (q (w 0x14ec47e4d6f8a8e 0x148a29dcd6f1196 0x6d40dc884b0b4e 0x229e4538adc9adf) (w 0x233256ec11f1a09 0x241229ac8d30a6a 0x35c64408d058bfe 0x17fc4424d738c0e)) (q (w 0x2a626bbc9091aeb 0x17fc4764a9992ea 0x1f7a6bdc49d1af3 0x17fc4404d7d894e) (w 0x25a64b481389aff 0x25a26c0c5ff1211 0x11644fc41098212 0x360e2ff885a93f3))) (q (q (w 0x1f6a6c2c5ff1205 0x128c6294d87894e 0x362e24e88ec9b13 0x36226c6c49d10e9) (w 0x31343e64d89892a 0x13c418784ab096a 0x2aa42784d8f868a 0x12d425b84229553)) (q (w 0x24ec09c44238956 0x2e0e5c1813e9b23 0x20ca6c9c0730aa6 0x17fc3854d958bfe) (w 0x36666c2887e9b2f 0x21fa6cdc5f91109 0x128c63e4d9d8bf2 0x10641a24d9f892a))))))) (q (q (q (q (q (q (w 0x2ac0c544198686 0x368e25a89de9b43 0x1a826d2c24b0435 0x353403784291a1a) (w 0x125425180188853 0x1b42686c4a70033 0x1ac26a6c2e105d6 0x98c1a24da79296)) (q (w 0x1ee03d88969b53 0x31326d5c11313b9 0x36b647d8ca5994a 0xb9414b821f068d) (w 0x7740228c18843f 0x87c14bc6cd0d6e 0x272c0f485071236 0x1a8c379894b0d3a))) (q (q (w 0xaa464e83170622 0x44c676869b129e 0x248c14b42e59166 0xc440898bf10552) (w 0x87c6528c9d062e 0x1bcc64e830f05ca 0x1a8c4e5894f1296 0x141c676869d0d36)) (q (w 0x36aa14bc1e90226 0xa5c51f42e5896a 0x1a7615e8d04852f 0xa5a4e5c2e50d35) (w 0x221214bc8b30d3a 0x4e434d82e5131a 0x22042ae87f110ea 0xa5e4598113052e)))) (q (q (q (w 0x32745f8830f1b59 0x44c34d894f1296 0x36b614b82c28d3b 0x1f4a6d7c8b31a09) (w 0x272c6764db1894e 0x36ce49d8a729397 0xbe469688630272 0x205c42c89cb10d2)) (q (w 0x24226dac6610226 0xc3c47686b1194a 0x253c4a585ff193a 0x44c6da8b190d36) (w 0x12746d78dad052e 0x36d66278854994b 0x361a6dbcc4f1191 0x1a6a6dcc661189e))) (q (q (w 0x128c3864dbb9b4e 0x313c46c8d2b092a 0x253c64e830f0cc2 0x36dc4e581390d36) (w 0x36bc3308113194a 0x21fa4e5c49d1b5a 0xb9444281af1a86 0x21d42118c9f061e)) (q (w 0x21c458c869b093a 0x36b419d8661189e 0xa5c4e58881109a 0x320c3e642979166) (w 0x19fc35b80028847 0xa5c51740038d9a 0x32ec2d98d9e852f 0x17e448246b78956))))) (q (q (q (q (w 0x17e43f549cb8bfe 0x17fc3f04b1981c2 0xebc1b18d14994b 0xd5c23543b18762) (w 0x1841bd894286af 0x3456459888088d7 0x4446a049cb9396 0x30661ba8c188223)) (q (w 0x1d7a6a0c1130d61 0x6f405a4d43980e 0xc3c64f40b58386 0x70e25a8a32837b) (w 0x255c46985451195 0x36b625387d69b3f 0x127414b80e11af9 0x279c5628cf29b5f))) (q (q (w 0xaf46d649e7896a 0x36f6089881501c2 0xc84430826903f5 0x2a3c391896f0dca) (w 0x1c0454f837b08da 0x12d409781130d7a 0x44c4ee80730aa2 0x129c3e987e5096a)) (q (w 0x36f406e80e301c2 0x36e46d642699946 0x272c6d7881504d2 0x359c089829701c2) (w 0x10944f042699396 0x129c3ea4861896a 0xb9439489e693c3 0x156c303866110d6)))) (q (q (q (w 0x21d4089886110e2 0x1a6c09e4861893a 0x328e6b3887e93cf 0x9a613489cb10c2) (w 0x2c6205ac12f0169 0x1b9a430c297094e 0x272e134829701c2 0x1094342c6850279)) (q (w 0x43458cc4b700e6 0x1fa43e787d30fb6 0x36e626f8cba9b5f 0x38400c4dbd8b66) (w 0x1cd200ccdbd094e 0xaf427887d7191a 0x1f6c3f48daf084a 0x8f2646c7cf096e))) (q (q (w 0x247437182df0d56 0xc3c3eb89711ac2 0x32342aa81af0bba 0x1f6c25b846b0cfe) (w 0x1f443f287df0f9e 0x642538113025e 0x12744e58649189e 0xa5c06e80e301c2)) (q (w 0x37668a801990c2 0x31e411ec8e114e5 0x11ae2518a7485bf 0x22146de85dd892a) (w 0xe942be83e08fa3 0x5442a183b10e1e 0x2a3c0bc887702c6 0x335406d80df061e)))))) (q (q (q (q (q (w 0x290c25384950faa 0x1cd4395872d0d5a 0x251c278837b06ee 0x21b443d8469084a) (w 0x22143248c4f10e2 0x1f443fb84b7021a 0x37424e887504d2 0x3746518019052e)) (q (w 0xb405e40dd8032 0x58e1b981518066 0x18c23880411511 0x374517426986f6) (w 0x73c6898a5a81bb 0x252c4ba8a230c62 0x289418d84b5129e 0x9c44ce42978636))) (q (q (w 0x9d43c44373884a 0x2a1c431437b84e2 0x13043fc43a586f6 0xf8605280bc8763) (w 0x4a387c5f91179 0x2ed21f1c3e30806 0xae443547d18da6 0x7544f74861857e)) (q (w 0x26766ae813892e3 0x2ca24e5c2f91a59 0x2a262518a25892a 0x2ed63118bfd09d5) (w 0x14a42ab84070739 0x440da81b91ade 0x44c070896897fb 0x323667e872892d3)))) (q (q (q (w 0x30b24b8c11712e1 0x189c4e585a717fa 0xc044594bfd8c12 0x12541948cd49947) (w 0x139c6518b690b1a 0x17dc4194b6988d2 0x23f25b4cb691947 0x17dc4024d138bee)) (q (w 0x30fc2fb8a889a2b 0x34ac5614a89865e 0xcbc54484950946 0x34b60898a949513) (w 0x2e5a6d7c331187d 0xfec01f80a30d2e 0x5e40bd8471029e 0xcfc3558a6504de))) (q (q (w 0x25c454586eb0dc6 0xfe18c811703aa 0x2ed2051c94f0f0d 0xfc48881af0496) (w 0xb7417e82370b5e 0x1fac25b88431236 0x21940518729094e 0x202a125c80f1136)) (q (w 0x91c01f85a305d6 0x114c0bc817b029e 0x1b84371873f0d56 0xc6408b81d51516) (w 0x14a41288334807f 0x31a2123c5ef051e 0x1e8405f85d514fa 0x32ac01588d5084e))))) (q (q (q (q (w 0xa7c11781cd000e 0x33b43e445a3882a 0x91c2d180d91372 0x6bc616840f080e) (w 0x2414275803f1222 0x269c1e983f30b5a 0x1a6c394824b16ae 0x12dc48d88650146)) (q (w 0x189c25387eb101e 0x2edc25185c10c12 0x86a123c89b1102 0x33bc6128b5b1b5e) (w 0x92e42184a3176e 0x7f6181832903f9 0x6e41ed84570be5 0x16343a24303836e))) (q (q (w 0x29ea0fec1fd0652 0x34009886f06ba 0x182418184e3002e 0xde4625430399aa) (w 0x101e6a887f510aa 0x232c467803f0fb5 0x299449a888b0ffe 0xfe2038cdf0dc6)) (q (w 0xfc203c5ff1a51 0xfe2b085630b82 0x1fdc43c88e31099 0x12ac253803f1852) (w 0xc0c1f985ad1976 0x12542808cd5061e 0x11a43038d670ac6 0xfe251862709ce)))) (q (q (q (w 0x1ea2181cc9f13cd 0xcd2271c1170226 0x33fa275c209041a 0x17fc594458d8616) (w 0x168e24a84a3187e 0xa4a3c3c5ad1b71 0xd742f985a30662 0x34009835f07b6)) (q (w 0x12543c380170c12 0x17fc47e45a38946 0x21be4da83ae9017 0x238e1bc81d51599) (w 0x18044b8c98b0f5d 0x1ea43c38cce936b 0x359c3e04a658946 0xa544da8117129a))) (q (q (w 0x299425b88870f72 0x253615c87cd0572 0x2b7c4dac30f054d 0x26fc39185950dca) (w 0x14c41bc811308e2 0x261c3fa472390b6 0x1c8c40b84ab096e 0x44c5db860911c6)) (q (w 0x53c5cb4723929a 0x1aac3a9816502f2 0x1a6c371805f0272 0xc6405188c512a6) (w 0x1f6c0ea8355096e 0x1c8c42a8827119e 0x44c52984a7110e 0x53e4a682b3025e))))))))) (q (q (q (q (q (q (q (q (w 0x201a0b2cd6710b9 0x31340d78d2b1a8a 0x4f434d80a3037a 0x294c251816500e6) (w 0x23320b2c2b30226 0x59644381651ace 0x114a0a7c94d029e 0xc3c2ca82ab17de)) (q (w 0x5e60ea8c4d1976 0x30b20dec2b314a5 0x7544d54355898a 0x261e26f8c248e47) (w 0x6324d5c5f710b5 0x30fa058c0b1099e 0x128c662418d865e 0xcb461949bf892a))) (q (q (w 0x294e0ea8688865b 0x29960ea83790d11 0xcb253dc5f71205 0xe64294432d8b72) (w 0x14d20f0c5b703c2 0x17fc43a45359932 0x327c34d84be959b 0x2e5e0ea88ee95bf)) (q (w 0x23b4566c2b91599 0x38434e8138976b 0x36f4275469d8226 0xb04303858d0ad2) (w 0xc0a5f7cd2b0572 0x2164181c0730226 0x1a7415b8874984b 0x223c695830f184a)))) (q (q (q (w 0x1a764df84a70fbe 0x26fe3d982b3145d 0x2332517c3db06b9 0x30966a488d30a72) (w 0x218c42a853710b9 0xc943574c29984a 0x149c4a58c188d5f 0x254c09e81cf0d36)) (q (w 0x14fc5324c198226 0x3266057841298d3 0x2da2655c4cd09fd 0x180465b8a899512) (w 0x261c6974b698b82 0x2da45814cd5987e 0x349c61f8a2496d3 0x180c3af80a3100a))) (q (q (w 0x17dc46588771ad6 0x28962fc8b690946 0xd125b4cd4d1991 0x33be18b8cc984be) (w 0x2f9c3b34b6996d2 0x12d467fc60317cf 0x23b446589091ad6 0x2a22512ca250bee)) (q (w 0x2a2644889090b82 0x279a5f3c4b517cd 0x180c53382e503de 0xac43df811317ce) (w 0x17e443b84b510b6 0x32d42fb88911512 0x30fc4c38ce893cf 0x35541c249878c12))))) (q (q (q (q (w 0x296c284824307f2 0xc6c08c8631054a 0x30da121c4b50d62 0x142605183f98e52) (w 0x12545948987100a 0x20cc25185f910ee 0x90a358c9e70bee 0x90e4a7894b12ea)) (q (w 0x1d7c30181ed14a1 0x12d418d8b230486 0x10c653838483db 0x28e44ef82450b42) (w 0x180c29e80cf0c5e 0x1cb41f989750ec2 0x128c2768b290e52 0x1ac448484b5092a))) (q (q (w 0xe8c2e085f710b6 0xc746644043944a 0x10e0218cb48487 0x86a2d0c071148d) (w 0xc04581427f84fe 0x16e432246b19166 0x2db41978d1493bf 0x266427684ab096e)) (q (w 0x279e52a86030ece 0x2b5c67680df151d 0xc3c4c08901144b 0x13cc0cc827b0842) (w 0xac465f882d0f4a 0x230c49587ef1952 0x11a44f389231096 0x1a943728295094e)))) (q (q (q (w 0x1d9c4cc84ed0ed2 0x26ac45986150c06 0x33fa0cccb0314aa 0x279e25a827b94aa) (w 0x66602186b10332 0x26ea358c2711b39 0x218c13684210622 0x296e11d885110be)) (q (w 0x24ac56189df05f9 0x296c13886b1107e 0xc3c25584b3095a 0xd1c1a184ed09e6) (w 0x266416e87690dea 0x128c52a86030ece 0x279c0218199092a 0x9142e446b18086))) (q (q (w 0x22b44efc5891376 0x20ec30a82eb0bee 0x9c430187650eaa 0x108425684b30592) (w 0x269c57886449077 0x129c279883b0fde 0xd141878cff0956 0x1bd453d827113a6)) (q (w 0x1d543b389990ed2 0x26ac52a86030eca 0x10c0cc86b113ce 0x666114828c8087) (w 0x274a146c1d51591 0x32d22a7c2710a9e 0x9b456540438086 0x13ca358c3470686)))))) (q (q (q (q (q (w 0x198c581483b8842 0x24224f3c4e70086 0x12d42fb88910c9e 0x1ac1b38ae894b7) (w 0x299e033844a86cf 0xd5e1ab83d50f39 0x9ea3cec0671615 0x139c02189e714b6)) (q (w 0x112e225846e84f7 0x242425a89ad04f5 0x17dc27380430c96 0x279e301875f12ea) (w 0x26ac4f38d6b03d9 0x192c48485c104f6 0x10e2fb84e70086 0x7b61758267068d))) (q (q (w 0x106c27684ad13bd 0xd1417582e109e6 0x22b447f86150a9e 0x9ec2fb890304e2) (w 0x26643b486f51356 0x180c3b287550ece 0x17dc17a804314aa 0x180c3b389991076)) (q (w 0x17dc0218a551206 0xea403583688087 0x162213dc425153a 0xde413085a5040a) (w 0x1b3c37c874704f6 0x109465e856f0d96 0x10fc2198628840b 0x9ee25684ec84c3)))) (q (q (q (w 0x34221b4c2b11165 0x1ac46a6854f862e 0x232a365c6fd0b13 0xec54746f98bee) (w 0x15b42b787c48077 0x1f1615a88768e8f 0x1f12358cd4d0d61 0x1f162fc80430bee)) (q (w 0x2be2456c8e10c05 0x19da470ca4b0b66 0x8403a869311a2 0xde468183a9075e) (w 0x10cc61040218e3a 0x234641d86ca80eb 0x306a4efc4a70f9d 0xe9c23849e78226))) (q (q (w 0xabc43d447189e2 0x26042384a55912a 0xe1c4c044718432 0x1a4c238807709da) (w 0x7406d8a8f0cee 0x36b415789e080ef 0x4f42b88a5500ee 0x44c09781e90272)) (q (w 0x1b94352894b1332 0x180c3b4875f0ece 0x10c30a85f9197e 0x3472238c6270f8a) (w 0x9ec46846778866 0x261c667427b825e 0x1a4e3d6864b0946 0x1a4c3e3827b19a1))))) (q (q (q (q (w 0x1ea43d88cff0966 0x28c3b486f50f86 0x180c3b389990ebe 0x1a4e2fc87c508e2) (w 0x7a403b85f711fd 0x26643af894b0086 0x1da4352813d0ece 0x30fc6864a558c06)) (q (w 0xc3c4ef8ca10c96 0x4bc52a8005164e 0x1b942b8801d0146 0x1a9409c813d0ebe) (w 0x1a4c08986030ed2 0x2dca238c4710bf2 0x36c03b8675084a 0x1d9c4cc875f1296))) (q (q (w 0x1de00e87650eaa 0x1a524efcbd70ecd 0x129c3f289df084a 0x12b4238882d00ee) (w 0x4f42b8801d19fe 0x7a434981130272 0x1a94372812f0086 0x180c3b389990ed2)) (q (w 0x17e44bf87b080ef 0x11c63e2804303d2 0x12d444f82af1b35 0x180c3af894b08da) (w 0x1dc02184710226 0xe1437d86b888e3 0x1dc211438583ba 0x11c4301875f12ea)))) (q (q (q (w 0x350459a44238f8a 0x180c3af894b0846 0x17dc3df407780ee 0x2c0a238c7c50847) (w 0x1a4e02188b3055e 0x1efa34ac0dd0f81 0x1dc2978043056a 0x10c15788908d73)) (q (w 0x35823e2c0770a5e 0xd4c402825d0632 0x14ec24a8b29130e 0x128c03b852b1066) (w 0x1dc29785070c96 0x24221a9c7c50d72 0x1dc089852f102a 0x22cc1a986b90f8a))) (q (q (w 0x1ae640a891486a7 0xc3c2558c9f1465 0x182432581af185a 0x6bc40c8b34835f) (w 0xd4c34984711a26 0x106c13d82f4835f 0x36ac375872909e2 0x9ee03b854111fe)) (q (w 0x11bc18b80450709 0x252c4a782a70552 0x116089804303d2 0x1bac39488d105e9) (w 0x9ec25984ad008a 0x273c53d854111fe 0x228c28383a3056a 0x1a4c03b8043114e))))))) (q (q (q (q (q (q (w 0x10e09788b3035e 0x22ca022c5470fc1 0x341ae4077855e 0x1f0439187be835f) (w 0x32d213dc7b90f5e 0x3532021c49d0086 0x8c1d643538ea6 0x4e43a986b0870b)) (q (w 0x1a4e3628b1088e3 0x9523e2cd6308e1 0x2b8c33f48158bde 0x17dc3f048a78ea6) (w 0x261e2fb870a92ff 0x198e32e86631135 0x10c6b882bf156d 0x277e5208898939f))) (q (q (w 0x290252ac0431ae1 0x235448889270cca 0x199633186151326 0x12d444989df1115) (w 0x19944be866113bf 0x199633186151326 0x202c4bec5ff1a8d 0x34d44424a5b9b02)) (q (w 0x2a760218d729513 0x192c3638a69124d 0x1c8c0ea892f0e86 0x219448888811a6a) (w 0x2ade47b88d5120a 0x27d44318a4110d1 0x2906234885910ba 0x2ac4391844d14d1)))) (q (q (q (w 0x202c4be81d51212 0x21e45448874889b 0x34fa226ca41089a 0x236446984b50636) (w 0x113446688c910aa 0x2a7455b86490cba 0x11364e780430c2a 0x21824bec0431a09)) (q (w 0x2a2615f89cf947e 0xfa54ec44d0ad6 0x168c01f4ab78f0e 0x29d201fcd790cba) (w 0x128c01f8875156e 0x15ac2b484950cba 0xfe54e833b089a 0x2212226ca5b1b05))) (q (q (w 0x21d442688531476 0xfc54e844d10f2 0x2994516403f93e6 0x360c4f9880b0a7e) (w 0x31a4426444d807e 0x113443c87b110e2 0x24843e3403f807e 0x1f24324865d0f9a)) (q (w 0x15ae24e803e889b 0x168e43282b90f5d 0xa54021824b048d 0x91c51d892e848f) (w 0x23dc3e482b11136 0x10c2b585a306f2 0x1ef451d894c8497 0x168c12582b9037a))))) (q (q (q (q (w 0x92e2b583790086 0x2414432853314a5 0x253612583790086 0x33d2516c14f10d1) (w 0x21645168a3b8226 0x28e2516c1bd06f2 0x31a45164a5b86f2 0x92e2b5894d0496)) (q (w 0x1b945b48b9b0cfd 0x1d0c03580630dea 0x9c40ea87230dba 0x22ec1bc82b11136) (w 0x249c43289051236 0x253625380430fd6 0x21944a68a530f91 0x363a4a6c3790086))) (q (q (w 0x1d0c3a086f51332 0x1ecc13d842504e2 0x10c2d187c70f7a 0x9ee2b582b30572) (w 0x44c4a384ab1845 0x21644318a41084a 0x253413d8a5306f2 0xde42b5824b1852)) (q (w 0x23dc51c892e8497 0x92c1bc865d0c96 0x140c560427b8086 0x2a0c3a881f50752) (w 0x1d0c3a089d50d8e 0x9c41bc81d50e46 0x24144328927084a 0x10c125866511ee)))) (q (q (q (w 0x1ef24a6c27b1852 0x290415c8a53089a 0x9ec614894d0c92 0x15ac02183790496) (w 0x44c0b286b88497 0x10c48882b90f82 0x9ee20b8b8c82cb 0x244447781650379)) (q (w 0x1bcc36541658086 0x12cc25686a306c6 0x44c45c813d17ba 0x243c15984251126) (w 0x1f8c3e0807302ca 0x24442b584a70572 0x23bc48588b10086 0x92c42e88fd0a96))) (q (q (w 0x9c467987c082cb 0x197448a890f0572 0x21740b286650c92 0x15ac021824b1222) (w 0x53e313814e82cb 0x6f40a78c1711b1 0x10c46a82b90f72 0x1a6c238414f9192)) (q (w 0x35844f783170dd6 0x7540898a530702 0x234c159888b04e2 0xae43ed87b9029e) (w 0x10c46a856b094e 0x232c29988a1119e 0x53e0b28855119a 0xae41388cf30f71)))))) (q (q (q (q (q (w 0x192432e88d911a6 0x235442a814f0cca 0x12742b5804302ca 0x5960218d7e829f) (w 0x1f24039811312d5 0x2ff449784b50562 0x6f6021886508d2 0x4f2125c4b5177d)) (q (w 0x92c49743639b76 0x10c0de889b048e 0x10c46a814f14aa 0x15fc0a98484837b) (w 0x9a41b38ac1151e 0x252c52187550d9a 0x1cbc2cf82eb05c2 0x2aa41b987290e5a))) (q (q (w 0xff425a842509e2 0x2d540a9c54b04e2 0x249c482891b1176 0x12ac55442478086) (w 0x18243208aef0b2a 0x92c1878a308497 0x9a4123892e84d3 0x1094482854b04e2)) (q (w 0x1ca2123c043124e 0x1f24134c4f105ca 0x249c21283fd8562 0x10c43282471136) (w 0x10c4828165096a 0x11363948a7282cb 0xac418787c9193e 0x17fc5ab88811a56)))) (q (q (q (w 0x226c0b2892f05f2 0x53c0de8927048e 0x241446a884311ee 0x16920b2c04310ca) (w 0x1b4c3a78b5b07e6 0x2c3c17582e1048a 0x1bd43aa8345068e 0x9c448d87350e5e)) (q (w 0x10c212850709e6 0x18544c984a70fd6 0x2194482854b11ee 0xff433741bd8086) (w 0x10940de8627096a 0x6f602188f7124e 0x53c0de897d1101 0x6f60b2804311aa))) (q (q (w 0x292439483771531 0x91625a854b09e2 0xd0a123ca990e51 0x277217cc2431a9a) (w 0xbe4375894b06ae 0x2cb437e83c90aea 0x91420b841f048e 0x219425a81c5037e)) (q (w 0x6fe45d891b120a 0x13c4596825f04f5 0x26640fd82150432 0x1bbc379897514ae) (w 0xbe212fc54b0dd6 0x91c59686fd0aea 0x12d41228417083e 0x22ec0df825f03da))))) (q (q (q (q (w 0x12d443289051236 0x91618d892e837f 0xbe433f8c1f07a9 0x18c1228313096a) (w 0x22ec28381bf00d6 0x24bc25a88651236 0x23540a784a70fd6 0x170432586630086)) (q (w 0x10c47b8165037a 0x19745fb814e80c7 0x140c0fd416580c6 0x10941388ae91582) (w 0x255c484892b037b 0x6fe3aa87050d86 0x1d5438286c30379 0xb2c24a8ac2837b))) (q (q (w 0x20346de8d1f05fa 0x12b41024245907e 0x2a7c0de84f107ee 0x8640df8245084a) (w 0x28c38287550e6a 0x4f434d86a10d4a 0x1cc4ab86150226 0x2b6c12541bd825e)) (q (w 0x109413886b709e2 0x255c0de87c70f9a 0x28c3fa41bd81ba 0x36245398dbd0e52) (w 0x28e0de886310d2 0x1c34695830f1ac1 0x234c13884950946 0x28c42a87b911b2)))) (q (q (q (w 0x28e0a7816500c6 0x36dc3de869d11f5 0xcec0a780630146 0x2ca42ff8a748147) (w 0x129c24a84a317de 0x18c0b282b90676 0x28c15c8d77037b 0x54c3ea40a380c6)) (q (w 0x17fc43d8871040b 0xdca122c1330e3a 0x21dc123c7e105ce 0x366425a82451196) (w 0x10945e784f0848b 0x3741228db510c6 0x53c0318165094e 0x9a2122c0a3096a))) (q (q (w 0x36d443185a3084a 0x44c1b1424b896a 0x1e9a13dc07304bf 0x1f1c3df87c302a6) (w 0x9c467941538f72 0xbe413d88d285f3 0x92c13dc12f02a6 0x28c02182450572)) (q (w 0x53c0318165094e 0xc6c08985cc848b 0x36dc3de80730497 0x2b3442c88f504e2) (w 0x18c051824511da 0x18a051c165029e 0x9c41254245976a 0x1ef442c807311ea)))))))) (q (q (q (q (q (q (q (w 0x59446488fb048a 0x91603180a30c92 0x6fc08986a10279 0xc6c43441bf84f6) (w 0x6fc12f886886af 0x1ebc0a987cc837f 0x27d41344153825e 0x6fc0398aa710d2)) (q (w 0x23620a9c46902a6 0x129c0a9885504f6 0x35d455641538c92 0x12d42ff8246837f) (w 0x1fa43028296848f 0x81443f4247848e 0x6fc123887710f6 0x1c743248615094e))) (q (q (w 0x360c42641bf8266 0xae40a781bf040b 0x28c0b2824502a6 0x54c15c89f300c6) (w 0x18c0b280a3048a 0x18c33089ce8147 0x9a43d941538146 0x226425a842502a6)) (q (w 0x185433089851116 0x227a0a9c0a300c6 0x11b46d384ab11c2 0x44c09e869b1296) (w 0x213c44587b300e6 0x54c05180dd0566 0x18c544814f00c6 0xafc06e41538146)))) (q (q (q (w 0x359c0a9888f0566 0x18e0a780630146 0xc8431740a3893a 0x54e2648a10829f) (w 0x59648b84250e8d 0x217a0dfc5fd123d 0x59413888cf0aca 0x9162958917162e)) (q (w 0x74a123c2b91409 0x17f448341d383a2 0x24a2134c5ff04bf 0x1aca13dc8f90cce) (w 0x136c1cf42978aa2 0x256a1b1c47b08fa 0x15142e443738632 0x15c0f143d58af6))) (q (q (w 0x22321fec5230a42 0x18dc1d744858086 0x1d9c3528a83027a 0x6e42f943af8ed2) (w 0x10c4154503836e 0x15d62fb88e68ad7 0x11e42f985130a01 0x168e2638ac68a27)) (q (w 0x215c473854911b9 0x17362f685288a93 0x2dda31bc0070251 0x1674318466380e6) (w 0x7409c46658972 0xe04344466f827a 0xc6c62d469d83b6 0xbb417184bc8d6f))))) (q (q (q (q (w 0x2c9c3378680897b 0x1bac377894f0cf6 0x4f405b84f08d73 0x44c64f869b0e52) (w 0x19bc01d813c8e8f 0x1b943528b270556 0x12cc1e483870e6a 0x98c36686d30e8e)) (q (w 0xd0c1a282ed05c6 0xee69d81131826 0x11e211cc2390549 0x61a131c35b06ba) (w 0xcdc0af83db09b6 0x82c1868c31092a 0xfa41ac82170422 0x17d438941878242))) (q (q (w 0x61e0c38309066f 0x1bbc3b08d310c05 0x1ba41ac83190686 0x34c413789d28613) (w 0xb740c381950ed6 0xc243fe871106b2 0x1c44374872505ba 0x71e17381c6830f)) (q (w 0xc26070887d0271 0x14921edc28510ad 0xe3c1f4c1b50372 0x199c5fb47479056) (w 0x21f60398b8e8ec3 0x1d7245cc5fd108d 0x36543ae48e19b2e 0x2c00a8afc929b)))) (q (q (q (w 0x115428149578022 0x17fc3ae45038c12 0x4400582b912b7 0x25ae4198843002a) (w 0x22e44bec6491a71 0x25ae4b587ac9173 0x1c824e7c2710dd1 0x1c860dc81b50022)) (q (w 0x25ac02185f5108d 0xad40c3829e93a7 0x17e440d80f9143a 0x1c940d981b708aa) (w 0x61e008800b002a 0x11fc26c84db0671 0x85e10b82110712 0x1eb44b589d3030d))) (q (q (w 0x76c1be8510830f 0x61c15f87ac8673 0x4400a800b0e1e 0x25ae1ff839e86fb) (w 0xdf44e9c2b11035 0x1d6a1bec1870f5a 0x1cc1388b0f0e72 0x1d6e4cc8a728e73)) (q (w 0x2e543a247598eb2 0x171c2bd884712fa 0x10942e082110eb2 0x4400580150e16) (w 0x27763ad86f28eb3 0x16ec1e585910eb2 0x844105855d0b7a 0x109439c88170b82)))))) (q (q (q (q (q (w 0x1654295833b030e 0x16ee15b881a8417 0xc6c4b0875b0ef9 0x1ace67b86b28b7b) (w 0x9c454f8c9b0689 0x191461386708e73 0x1c94281884a8eb3 0x2c16f88bc8eb7)) (q (w 0x1aca4f9c011002a 0x308c3934a05939e 0x32ec10581130e42 0x5423484b51096) (w 0x61c1d180110016 0x210c3ad84ab0676 0x44005801505be 0x5400587270b7a))) (q (q (w 0x1ce4374420b8022 0x148c294855d06ea 0x6d4008800b002a 0x16f619d81870372) (w 0x54295855d1409 0xb6239cc0110016 0x165439c83e9131a 0x8442e0820b0b7a)) (q (w 0x212a105c2df1086 0x165439c8631131a 0x140c39245bd8b7a 0x1c9c59e884b126a) (w 0x1ca44a589750b7a 0x2c00a820b09e2 0xb7c42184250022 0xadc4e783448417)))) (q (q (q (w 0x206c008800b002a 0x210c39a86f51882 0x29cc105884705be 0x34431a86068417) (w 0x6de22a81b9036e 0x1ba42fe82851035 0x4400580150aba 0xb622dec33b030e)) (q (w 0x6e406883e9036e 0xc6c42541b78422 0x6dc2de88470a06 0x27cc23488370b82) (w 0x2bac38541b78416 0x1c84675852b0dd2 0x2c00a8837036e 0xe8c0dc81b50022))) (q (q (w 0x6de4f9833b030e 0x27cc18d88b91095 0x141c2e0820b061e 0x27cc2dd8211036e) (w 0x9c45868b5e85b3 0x109416c86e900e6 0x6dc29b833b030e 0x82c00880150016)) (q (w 0x82e3d58528836f 0x18b216cc957108d 0xacc4a643218642 0x2c00a8ca31086) (w 0x6dc40f83e98022 0x2c65188bc836f 0x142a281c011002a 0x205a1c1c50d0706))))) (q (q (q (q (w 0x16ee142850d856e 0x212c15b82f90dd1 0x4400a800b131a 0x1cdc28242f98a06) (w 0x2e745d286bf0046 0x1ba403381c504e2 0x140c0db88270aca 0x4400580150e16)) (q (w 0x365440d85bb05f2 0x8e2818957108e 0x206c01182b3103d 0x258a011c5031b2a) (w 0x212c35187450de6 0x9c4089824b0cde 0x8c2bc85bb00ce 0x5428182b30e22))) (q (q (w 0x140c28680110016 0x7142bd8846838b 0x4400580150e16 0x2c00a88e10046) (w 0x3743a340238022 0x2343b541c58ab6 0x5412e82750406 0x6d40d980110016)) (q (w 0xa9c4d883448367 0xc6c4be884a8407 0x6ca125c211061e 0x209c13888170aca) (w 0x80c0d9c503036e 0x71417c87468407 0x140c0db88270ab6 0x165c5d942f98266)))) (q (q (q (w 0x141641c882115fe 0x25f426e821718fd 0x141442586490c12 0x1d5434087f30e4a) (w 0x42c089810f12ea 0x1bac3788105020e 0x84412583450406 0x140c0db88271042)) (q (w 0x1c9c0d985c10046 0xfa438882d905f2 0x8e008800b002a 0x1bcc101c999186d) (w 0x8e011837c8423 0xdd417489af08dd 0x1d1c29288470226 0x1c2c2968837038a))) (q (q (w 0xdf409981b9036a 0x14ac15b875d0366 0x140c0db88270046 0x6ce00a800b0022) (w 0x6cc37485451065 0x8c008800b002a 0x151415e88168367 0x8c0d9881f0e16)) (q (w 0x4400580150a06 0x6ce1928d3e8047 0x8c417849d05b1 0x73c29487268047) (w 0x6de0118262836b 0x6e63bf86e517e1 0xf5c30185411651 0x71601183cd07a2))))))) (q (q (q (q (q (q (w 0x119c0a084dd0251 0xd6c1ac847908fa 0x6d210bc02306ba 0x2f4455c8b3d0b2a) (w 0x25d4011835b06be 0x6d618d83450dd6 0x6d4125c4ab04c5 0x85c38a802304e2)) (q (w 0x98e52682a6836b 0x1482125c0230495 0x2cf42ca87270aba 0x8c1ad835f0c62) (w 0x11f4082826285b3 0x1ba412582d90ef2 0xd741ad831b036a 0x6d610b87150046))) (q (q (w 0x6d60da81c51179 0x132c3188ac51989 0x42c3fe84810956 0x26641a282a7020a) (w 0x1d9c37a86e512ea 0xc6c0da87690ebe 0xf341e8835b07ae 0x85c38a802306ba)) (q (w 0x71624e8336836b 0xd1413882c10dd1 0x7143bb8c070dd6 0x11f4082812109ca) (w 0x85c38a835d06b6 0xf441e681b518fa 0x2cf20e2c02307ae 0x7140db424b8f6e)))) (q (q (q (w 0xc7c4bb847c836f 0x1c540da8c7d036e 0xf441ad83d7042e 0x11a4011835d079a) (w 0x1d741598cac836b 0xf340da8b671b2e 0x6d601183d707a2 0x1b020dbc6f70705)) (q (w 0x18ba0e2c6e50efe 0x156c12a42178f6e 0xbe604c817285b3 0xcde45e8043066d) (w 0x1824324855b18fd 0x12d420a8715077e 0x1cd427684f30956 0x1ccc6628ced0d4a))) (q (q (w 0x119c50e849d01b2 0x2bf438980430eee 0xd741ad83590b82 0xf5c38681b51772) (w 0x1d7401183cd07a2 0x28c601437d9b2e 0xdf415b83a30e16 0xf341e881b51772)) (q (w 0x256c1bec02307ae 0xb0406e43e98e16 0x2ee41f4833689cb 0xf5c1e883cd036a) (w 0x131c63741b58046 0xfa62618c6e866f 0x131e37a86a508e1 0x140e02185f50f95))))) (q (q (q (q (w 0xf82282c10b1529 0x256430b450d80fa 0xcac58a45258dda 0x16ee177832b8c2e) (w 0x16f66288b3908cd 0x392317c2b91109 0x229c35846358c42 0x17ec4c946bf820e)) (q (w 0x24bc15b88848d83 0x7ee54981fa8e43 0x1cde25983771285 0x21a2342c0730d09) (w 0x29405f4739850a 0x1d6e63488d88e8f 0x18e27383a300c5 0x20ec25684b30d95))) (q (q (w 0x1a94379873509da 0x20ec4c0476b8d46 0x2da4379899909da 0x4e406d8753151e) (w 0x7ec02f80670ed6 0x242425385450fde 0x248c6278ab104e2 0x44c43481bb1186)) (q (w 0x1dae03188d90c2a 0x9c40fa8cf10d79 0x221a0fac1d50a72 0x24540fa892b1562) (w 0x185403188d90ed6 0xacc44f873907d6 0x18bc43487cd0376 0x18e4978721110a)))) (q (q (q (w 0x7d6484849d01c9 0x2ac2031c06311f6 0x10e405e462f962a 0x17f455847218156) (w 0x1dae1388d5a8e73 0x14762138a1b0a39 0x1eae2598417128d 0x76c3f9cd5d0279)) (q (w 0x360403141db80c2 0x1024206847e80c7 0x207e24b87ee8ffb 0x32410ca1904a9) (w 0x1c1a413c4a5092e 0x2cd40314707872a 0x20be22c8c0080c7 0xbce17985830c2d))) (q (q (w 0x172c2c089810859 0x1d3438c85a50b92 0xfdc01e86fb0dee 0x90423781d503d6) (w 0x1464e8b331736 0xf6033805f0226 0x220a0f5c75316d1 0x150430142418bfe)) (q (w 0xe3c06e887287ef 0x11be25a80ce885b 0x322c0c54310ed 0x29d22d2c9b30712) (w 0x1726243840107ca 0x22142ca831b17a1 0x1e2c5ba852704ea 0x21ac303808d03fe)))))) (q (w 0x220a0ffc38f057a 0x304422945cb8bf6 0x1c6632989e28def 0x1d3643b849d0b95) (w 0x20ce091811d0eb9 0x116441080550eb9 0x125412348378bda 0x48f))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,4516322870451773115206901572792506304826490884),(2,19949194611137382822494212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,76473081297118850762317849),(16,56831149707677812535844777336183652368),(17,1335409),(19,7674638256168252850309),(23,7674566192526900969608),(29,2535563673064448460008581669003281),(30,10160523287737198726729345595460183469085524699746453903289852466368217097),(31,76473044601815481468649559),(33,16979533911),(34,702628069370306588),(40,1035941177416278159),(49,17047003262),(58,8560329695528098078856),(59,12953395321),(61,59848063818106017361830023),(72,7379454324941129851014),(81,139101644062807),(88,68009715161149553970987158),(89,131401304367238),(90,51509734987502575367690101888523583492),(92,3800322047248028737558),(100,19949194611138482535448580),(103,69826371133534),(104,9187550532977523703905),(105,12081062043),(106,116010960257179),(110,1139537711398584407),(114,139654889193573),(115,869298644079460514),(116,968373436022988947),(119,6198813155830516449320),(121,35738289143846),(132,423386195406520339),(136,1261055727171215367),(149,117658348617879),(151,67),(167,210015244501051),(168,7674732831760427630725),(169,140202833797270),(171,77075699505508196780597405),(177,62871669792371028689821838),(178,13577884560991651110985),(183,9408924972108614082722),(184,21542453270),(186,968384432951255068),(188,631425893781112969950113636374),(193,9408961004756541432034),(195,12886237208),(198,9445881516149314166943),(201,77380661164111953040498845),(204,8855301950424768430248),(215,65894242622850079749456006),(216,170982581846081),(217,4685981958111276376095),(218,80273342496881),(219,983032594112199574789009555528),(220,210565000077334),(222,5192928284427686305253306781065281),(223,16912310325),(225,226507918942295),(226,1400689310684733534),(227,4685909879623765975069),(228,6004316231099598000573751083728900),(230,94569275629700),(233,262463237744544753136515039236),(237,463910895471476743),(238,10847144907794660253702),(240,1040455772629491847),(241,95668787273862),(242,126455515512999),(243,126455112851590),(245,6490633536406537321315891968909318),(246,1441187617906696221),(248,963857187447447575),(249,10367286364749420593160),(250,17047494782),(253,31433842382078812268707848),(254,77078356174462718240612514),(255,338959789750901465585427925542123562844212),(256,118211594215559),(257,235851754430495),(258,12080971816),(259,307041168527758110209454997532),(261,7464498730753579028238997021065296),(263,20856405592772658119983110),(264,176478126530591),(266,89464348029149190027550728),(267,69825297104918),(268,193520556679241),(269,102266259734690),(271,11807303351597028188180),(273,13577312605488242360365),(274,4685968444011913281567),(275,118210990350469),(279,11275640973),(281,7121127828872801714200),(284,170428463456303),(286,207265525932105),(288,138550545711205),(289,1441221704109383721),(290,111230362964086602284671041),(291,136903895752756),(293,4685981958111276548118),(297,292768063861080086),(298,8560329705973257404550),(299,1080995317645164735),(300,131957436235919),(303,16912252981),(304,9371927889075674161278),(305,28253339670),(308,2064437),(309,1441187618913361937),(317,9482761497890326970464),(318,9408924975956904779938),(319,8892168410377017901201),(321,626472923812613592574434992180),(322,815204864639705113),(326,495453140527947798),(329,102266662445202),(331,111225344864155832655675433),(333,77380661434356521609445582),(337,292754868580589576),(342,1909596066832236575),(349,65974992961560),(355,1144046262788169902),(357,1148557009912176828),(362,981889732597473426),(364,75264155684696749931561094),(365,1035937873579024425),(367,66528037576777),(370,1860056471602651161),(376,1441220604597764125),(377,1711436585461194781),(378,16979361820),(379,139654889193525),(380,56825896815999337094086801),(381,851279847053607069),(382,1139514621721690274),(383,89464347903039054343880729),(385,391853303916732441),(388,31133049917337438513209366),(389,7084410015749225414812),(393,21542740062),(400,210015244632123),(403,170982581739551),(404,1148524020670759074),(405,4612194984563271237673),(406,9445881507353221144751),(411,1013428127752904839),(412,13208364209916567166983),(416,11806425149670295044137),(423,152458630924802334858062705820768063848457),(424,1085494517682479270),(425,2150098845719558013830939430526982),(426,77380661420846272550281435),(427,1144006668691431464),(428,887298196832829572),(429,896305396087570564),(430,950348591616016516),(431,124804368744580),(433,69521167673658756234920070),(435,812122821762991257833175326725),(436,12953264249),(438,1044947826981871749),(441,3210026229191600709640),(445,756683909819277361),(446,9187293780513253261425),(449,886463599641382996313480216648),(450,99135754459968181027012613),(451,193520556679185),(456,8597182655676917653666),(462,963883583378350214),(463,1035941177416278150),(464,70126184003803232857030790),(466,1080956279209861169),(469,1720444884026400827),(471,7647018130941633363885791708913672),(472,7084261362870956777536),(484,15053020595190753755202),(486,923326993851793540),(487,5050909320894186727920939218616524),(488,932334193106534532),(490,111225787599531549271654441),(491,986377388634980484),(492,95668787273879),(493,7896021707445729148953),(496,62870046294216368882516103),(497,1076480171736342663),(499,4868332964281059952614886513688712),(500,1013430327111729287),(501,17047715966),(502,1153061709319610556),(504,16108069005),(506,13577312604388730724400),(507,206716307120229),(508,226505905594399),(510,8781695141208057561256),(515,1121528814003601461),(524,122113314206249757130080309),(526,1585320401457242129),(529,10201538584),(532,34155991655681863155089425),(534,76473081391720287702286388),(549,123625283020393905364606980),(550,226506979418185),(552,1080987069898621072),(553,1612349146651205673),(558,77380144857966262831538351),(565,1139530566318063668),(567,69826371133527),(568,435607954930828453739312696836582212288518),(578,1139528366354800704),(582,1148548761762881695),(583,16912728094),(600,127008492937417),(606,21104029996757999467943174895263260718),(607,1261055726500126728),(611,71946757446607022262484633946763214854),(616,1396172513494769686),(625,86871619854359),(626,9335174024609922359383),(628,1585329197751713865),(629,105565935476894),(640,1884387),(641,83571004596248),(642,1261030437732687889),(644,53332152950815),(646,62871558931741709610090631),(649,9224421497628173942962),(650,1076488417469587590),(651,13614165527149926465544),(654,3578997148810605830161),(655,9408771818932743168154),(658,176480005750844),(666,1080990367828877417),(669,126457259958377),(676,1117010366607204438),(679,175929444278319),(693,139102583545977),(696,1396163714918457351),(697,262474118076930293647676858374),(698,136353803968598),(699,170435509993494),(703,279807395833728110513388732462),(704,810710062380687412),(707,139104932995304),(708,14906410425567597305885),(710,5172640921855541933487838641619100),(712,131957301805228),(713,138554371571884),(716,170428664635417),(717,1612350795985772591),(720,31435650338658765257383953),(721,1013428127752904905),(722,8043748802220925706402),(724,1085494518957596873),(733,4612194984563271082013),(734,115462144041108),(735,170431215050799),(738,7379269648765816537155),(740,122609573724212),(741,138550545522740),(742,1071983719068778662),(749,77380144848956864553672879),(750,139102046814260),(754,77078356138419626764943519),(773,138555109081189),(777,2398346971949840908308),(780,14430011540),(788,1144034165945630846),(789,9408974517204690936015),(791,792359307813599686294403252265),(793,210015244632129),(794,1157564754895552613),(795,711652314142883973),(806,1148557009375469775),(810,9408965514402811355326),(815,1139547610426384585),(817,1589810803387867158),(818,14093884491595690663998),(823,153933305790469),(825,11275313192),(826,178283314408939000453610389508),(827,62569327548896197049720968),(828,76775054691294902970728598),(829,3449113),(830,1751958533056086060),(831,1823994134176776196),(832,1842008532686258180),(833,7748447747163028619411),(834,29319919473868719998050326),(835,2398346971949840908296),(836,3837386685926659637273),(837,22065294554938933353062422),(838,3547445),(839,1261048030589820950),(840,1319590975911280644),(841,14130701413602044862537),(842,9334863232799689334808),(843,3318031),(844,193520556646417),(846,468430991934038023),(847,72845455265533977341075592),(849,3514649),(850,3547417),(851,3547421),(852,140204444623080),(853,3514655),(854,3547423),(855,4685981958107719524374),(856,122113314206249757129949213),(857,279807698175895001061485166640),(859,69823350931478),(860,123624508162562816590659590),(861,3350823),(863,3568500366793346710363913094988347182801936390),(864,1157494381520658496),(865,3481897),(866,3137895),(867,3547433),(868,1860056472676524126),(869,6490650879657268016648745269075997),(870,1783483730447679532),(871,14499618272979467206722),(872,1819512527466643500),(873,1842030525603495980),(875,544992733879058492),(876,1044949476249747589),(877,3837359660480806289416),(878,3800484181232660586504),(879,138553499181212),(882,3547447),(883,139654956302364),(884,756685010740740136),(890,3547457),(891,4685968447312864198697),(892,13422764104),(893,3318087),(894,14942340130748496445506),(895,51509735027119074660928942329202622468),(897,4169450589554852831249),(898,3481929),(899,1040455223410835663),(901,80273342496868),(902,981897982156275784),(903,1116972980930379829),(904,864771401797632064),(905,1134987379439861884),(906,1143994578694602878),(907,1080944183911415920),(908,77078208519436541124829391),(909,562985691710398502),(910,548888),(912,72845418304491284816035976),(913,13208332683068834390057),(914,963850593599782998),(915,1035908187637710950),(920,138551350526005),(921,684627416702812184),(923,29319661214948087363190792),(924,1157562001888510005),(925,3449191),(926,1080969466973855761),(927,3481959),(930,1148557009912430780),(931,62870636590026727588167815),(933,1008886589873487968),(934,15100969012),(937,14942159953224739758086),(938,3481969),(939,9445818456959444705440),(940,631424382291869182459486142654),(941,76774168810668620150808601),(942,810728206269186100),(944,136905372786913),(945,8855301925678172479529),(949,89464680079549715785760804),(950,4422080338314117699579800034803847),(952,31434469665959508711882760),(953,109959283810345),(954,14130714927699797540944),(955,1117012568181407864),(962,8855148803293056737310),(963,9408979025202968649887),(967,29058646038),(968,900799093062967305),(974,1261030437598470149),(981,3579060206902843064342),(986,9408924951217557463185),(987,25703202838),(994,3568541228425153693567262598868319842064343062),(1000,277332120402588641210264829996),(1004,8523538463),(1011,1697914241036107814),(1016,139104932921569),(1017,20892398829576),(1021,4685968444013859700798),(1022,131406069620886),(1029,15435874357),(1034,8560329690578819547270),(1036,572010484829003801),(1038,923348437818704008),(1039,139652674600988),(1040,8560329705973257404567),(1041,1148541615004549255),(1042,19647332181198187853430801),(1043,13825712261),(1044,13208440776058035019846),(1046,193521630584849),(1047,13154820243),(1048,1035946125218201747),(1049,7932910683750807928884),(1050,623994625845537117522585813128),(1051,574474001479835931795501645876),(1053,193521630584909),(1054,13423255699),(1056,9150490359409638965264),(1058,118210788761747),(1060,900803498021822473),(1065,8486403092793753395252),(1072,136899465838644),(1079,31435023117833409453539336),(1086,4464580480333884104726),(1091,140754200436937),(1092,8855473082259450224692),(1099,59847953106111429574983815),(1105,131954818097257),(1107,1002816059322052934992117514246),(1109,2064505),(1110,23690420328),(1111,900806791725064255),(1113,1474681),(1114,999917328669024391),(1115,968389381894381703),(1118,1116972980930379896),(1119,122060220391577),(1120,140202431144134),(1122,1396151621163147289),(1128,58492522465415955934092620724578033693),(1137,463918595274252310),(1145,9445881521099398504638),(1152,170430141284371),(1158,77380550699847784446165196),(1164,77380661380303426583543967),(1166,391848905870376985),(1168,4685981958111478079561),(1170,633901773896662832675353378978),(1177,175926223011871),(1179,1148557009174143198),(1180,13023869716791220813832),(1181,2892057),(1182,18858385502),(1183,210015244443679),(1184,14430027926),(1185,3468379737509561810952),(1186,3579060201952221798408),(1188,1148536116574019782),(1189,3383639),(1191,3383607),(1192,2547993),(1193,279244069295800328),(1194,34086538362900),(1196,3416445),(1198,981900181313749140),(1199,1071984270166614182),(1200,1720444884228038718),(1202,1153061708313116883),(1203,154487222747161),(1204,423386197285642265),(1205,1035942826683719814),(1206,3468379739158829252625),(1207,188574767759422),(1208,756670711585898520),(1209,1148536116573626521),(1210,3383679),(1212,115462211281029),(1213,20871651408),(1214,77078356174462170967818414),(1215,10469974044),(1216,119687567288493311217205314),(1217,1157565308677881920),(1218,1157562001888608320),(1219,80273342496889),(1220,210562987049040),(1221,84120693014568),(1222,140204713124072),(1223,67704495036438139928051784),(1224,64987179143083960426365063),(1225,1157494381789249600),(1226,31133566520765789206003734),(1227,14362320982),(1228,3514721),(1229,436893148682616880),(1230,20892398829588),(1231,34155880939183128199897108),(1232,1040449725517078678),(1233,1013428127752511638),(1234,896315842521899142),(1235,1153061709319864508),(1236,999917328266420359),(1237,11275280424),(1238,210015244501057),(1240,2629943),(1242,20805312534),(1243,69517404073944176476626992),(1244,1116976830227611700),(1245,262470492037476332793191841836),(1246,34156213174255431560069158),(1247,136899398729752),(1248,7933005284632488460420),(1249,572010485298888735),(1250,16912449589),(1251,194068164886576),(1252,9187519004480523280552),(1253,77380661434357071432130722),(1254,968387732626989206),(1256,1445725306757038142),(1257,106113812078644),(1258,3383655),(1259,1144051204818452520),(1260,9445881507353287975065),(1261,1445725306958438462),(1262,176479200354377),(1263,594280739471172763566899650624),(1264,139100300935196),(1266,38387564205356127059689510),(1267,1261055727976554521),(1268,13422796872),(1269,16913072200),(1270,252559716987521837668862312452),(1271,27716272150),(1272,13422362677),(1274,9371909852130196578344),(1275,14362001461),(1276,6567757048903082606739),(1277,631422264494694302494345109649),(1278,124259512500402),(1279,3579091732646768836616),(1280,1044947826982289544),(1281,12080619572),(1283,9445818456958974943392),(1284,7416307274094698725521),(1285,508942496181854246),(1286,1071983720075149383),(1287,138548666081304),(1288,14899929238),(1289,10201571352),(1290,16912678936),(1291,1044962122310688903),(1293,21542740048),(1294,115461875736729),(1295,210021687222337),(1296,69823350833190),(1297,170432825663526),(1298,983009019209995691254937231378),(1299,69823350931494),(1300,77380661366797577248817318),(1301,118210654806169),(1303,65894242622850078675615876),(1304,436893148682633264),(1305,27649646686),(1306,9408956494009484279928),(1307,53332622893126),(1309,4685909891719535009817),(1310,1441221704109391903),(1311,12885426229),(1313,3449161),(1314,633902378359536630985406341254),(1315,3837359660480806305800),(1316,31435650401713008532832264),(1317,1153061709319880926),(1319,3137847),(1320,69825297104934),(1321,3837386685926659661849),(1323,3449129),(1324,9298023808193663434908),(1325,572013784035156041),(1326,175930383802416),(1327,194072325898302),(1328,64987511328579827870072894),(1329,628940642424295230179183345806),(1331,123615875086324775648419849),(1332,89464680070542517336350758),(1333,69825297129510),(1334,1139534965237235890),(1335,8560329696077853819015),(1336,1013429776953188487),(1337,193521630584905),(1338,981897982156111924),(1339,1148555358832025663),(1340,1040449725516660871),(1341,16107118704),(1342,11879637126),(1343,1148555905367113890),(1344,62870046267194771252543621),(1345,3514697),(1346,257515709381291302889053274120),(1347,1080943079768596521),(1348,16711360576),(1349,1396163717603049503),(1350,153941761531912),(1351,1787965337157812228),(1352,2548009),(1355,31433842382079911780335624),(1357,594281344819665938696702656648),(1360,99136086640987943144570948),(1361,1148555359906676799),(1362,69823350833174),(1365,4169450606599229538352),(1366,1157562001888608356),(1367,1157565308677881968),(1369,945868635180155013),(1370,180871340654600),(1373,71939277553794800009076881),(1374,154485746286640),(1375,756683907134595081),(1380,495453140527923222),(1381,1819512527936544812),(1383,9298194926832661831741),(1384,1148548761561579679),(1385,23624147041),(1386,7895855029175781105673),(1387,153934379556871),(1388,9298059818841827450941),(1390,6641544022998964535348),(1391,391847254522273800),(1392,238057085517846),(1394,10603634718),(1395,1135026966690889852),(1396,99136086640987943144554504),(1398,4169450606599229415441),(1399,1153061709319749822),(1401,13423386756),(1402,115462143901828),(1403,1787965337627713540),(1405,170428396429350),(1406,80273342496893),(1407,1720444883154198590),(1408,123314603042287727034376258),(1409,12885893184),(1410,1157564758922084464),(1411,1612345848115896367),(1412,16644022392),(1415,111225344864159681416273961),(1417,1148536116574019785),(1418,1441214007528095785),(1420,279803768539683851025017675798),(1421,968373436358566035),(1422,1044945627756765193),(1423,16913465464),(1424,138551887700040),(1425,572008834085142576),(1426,8486470663288422318214),(1427,170428463259667),(1428,119860593524836),(1429,136347026006057),(1430,193522570109019),(1431,9445872513900076302508),(1432,9150589481488032718968),(1434,17046683769),(1435,9298172442926567202940),(1437,193522570108959),(1438,14093884491596093440062),(1439,4169459613798484279344),(1440,210015244132399),(1441,138551350829120),(1442,136352327082009),(1443,1585385280428884065),(1444,1612345848116068393),(1445,62871559003799854209179781),(1446,1720444884026662943),(1447,1117020816129196073),(1448,7674777890300112208007),(1449,14362288214),(1450,139104864895004),(1451,77380661434360918045065336),(1452,905331838540906661),(1453,139104865599608),(1454,9408979024651467956344),(1455,28991823952),(1456,74961333861926786544353400),(1457,8191322758106250936466),(1458,9371914347487110922366),(1459,981897982156210240),(1460,14906410421716554948637),(1461,16913006656),(1463,170428463308825),(1464,139654620758117),(1468,1148557009375576286),(1469,15436062822),(1470,17046683773),(1471,1148557009375445182),(1472,170427591024662),(1473,544992731194359816),(1474,463918595274424342),(1475,9445881522748330090677),(1476,47525377332660032134062992879561867270),(1477,210015244607582),(1480,9445881516150925017278),(1481,19932323944),(1483,1035951066040311847),(1484,108312969494662),(1485,170430141087763),(1487,127008023060630),(1488,544992731194376212),(1489,10367538570177045381128),(1491,13909313446075121041416),(1492,1720444883154100286),(1493,9298167939327006572692),(1494,9187564039927510933664),(1495,62870636653085369849487496),(1496,72845418376549429549342860),(1498,136904231297120),(1499,1148557009375109293),(1500,981902380337037398),(1501,415998331756530938785947517062),(1502,154485544763414),(1503,69825498693697),(1504,1148548762098712766),(1505,176475978588182),(1506,210560839303228),(1507,122060220711062),(1508,4685896368825488072733),(1509,292768063861022742),(1510,227057674731585),(1512,4685968442362645954608),(1513,815243901531111464),(1514,27716468758),(1515,28790497360),(1516,136349643218968),(1517,4685981958661636341798),(1518,31435023117832309941911560),(1519,257520847316015645218132074504),(1520,69825498693694),(1521,16913465468),(1522,118211593429015),(1524,968389382498754719),(1525,1035947774888738918),(1526,8228216240753963761694),(1529,122408425186410819356295234),(1530,119688342092277903713206338),(1531,140754200436967),(1532,140204444623079),(1533,193529012559952),(1535,8560226109437932347527),(1538,8560329699926614810820),(1539,227057674493974),(1540,8892375589155761168519),(1541,594281344819589377503037358216),(1542,1153061708313157854),(1543,227054990180374),(1545,53332421566486),(1546,10921017483819036778504),(1547,4685936918815998222361),(1548,71939646596699983966314504),(1550,139104932995273),(1554,1080990367828746281),(1557,9408884439714182586569),(1558,9445881521099398504670),(1559,72845344589573134576918664),(1560,140202162249881),(1561,9445881514501254799550),(1562,9445881516150522241214),(1563,193520556761119),(1564,69521425950599287018160262),(1565,9445881514501254660255),(1566,8560329699926145007752),(1569,122060489285782),(1570,936859236700397701),(1571,118211594543254),(1572,140204444623049),(1573,423386198426787871),(1574,1148557009912316094),(1575,140754200355017),(1576,14094540948),(1577,981897982156013608),(1578,436900845264011312),(1579,20804984894),(1580,1148544913002610895),(1581,35738289143830),(1582,1441187619047546897),(1583,9187518998432538239112),(1584,140204444549345),(1585,572013783833649193),(1586,170432825384985),(1587,136905372795105),(1588,463918595274252313),(1589,9445881507353287975057),(1590,14899929286),(1591,122060220809351),(1592,1153061706366836926),(1593,999917328669073543),(1594,175926222913567),(1595,14899929223),(1596,206716307120201),(1597,572008835561562137),(1598,981897982155882520),(1599,77380661420845722727334094),(1600,99516138307731),(1601,1720444883154165825),(1602,1148522919883980959),(1603,569512266319569475458969960583),(1604,8191322758109539254407),(1605,633902378470167539337812926622),(1606,1589827299619561545),(1607,1441220604597878813),(1608,123709488226502),(1609,127008694264015),(1610,572019279445434390),(1611,122060489285767),(1612,71939277558301698171330695),(1615,227054990114841),(1616,139104327958556),(1618,10469416988),(1620,1144031963700273247),(1621,9445881507353288368288),(1623,9408965504507206557855),(1624,13503521126143398363185),(1625,6198808639032118452264),(1626,15033376864),(1627,16644833376),(1628,138553498476640),(1629,1148557009912447198),(1632,292768064666468374),(1633,571992890830880790),(1635,262474421489161483201370275844),(1637,35738154688534),(1638,1071983720074371111),(1640,139098421690392),(1641,71939609680754868823064710),(1642,77380661380295180246335647),(1643,1071983720075411495),(1644,1071984270166999175),(1645,9334917296341820801196),(1646,262474119257666047147497807878),(1647,170431215026217),(1648,1035949974515990728),(1649,309519165997544756919495245870),(1650,72241841050086833722220694),(1651,77076068507948613184512157),(1654,153937466564628),(1655,175926222905385),(1656,227054989918233),(1658,4685909891719535009814),(1660,8560226109437932413073),(1661,15089914069593136472110),(1662,1860043277261791305),(1664,4169428084752130891798),(1666,16643981365),(1667,9408965514402811355295),(1669,1148555357825917087),(1671,9335174030108284944436),(1672,10330505457795518857223),(1674,10604191774),(1675,4685968447862754230310),(1676,111225344864159682556985361),(1677,1441214007528112145),(1680,115457101755155197461012511),(1681,99135754568056224639754248),(1682,1261055726500126740),(1685,1153061709319626942),(1686,1261055727171215377),(1689,1085495618804056136),(1690,38387195238940657974779945),(1691,62569327476838052316414088),(1694,77077249176143169047486504),(1696,1540300898059345945),(1697,207266465194006),(1701,77380144830929271837294767),(1702,14905446628856040898589),(1703,115457101755155196991250463),(1705,8560226109437932413063),(1707,468430990793490470),(1708,77077544328550300773507217),(1711,311994441502579288907440308268),(1714,1445703310819639303),(1715,139104932995303),(1716,15089945617330784911409),(1718,274853518764904977228000968708),(1719,1085495069048594558),(1723,17047126142),(1724,15033172021),(1725,16979329077),(1726,139103254085660),(1728,17046683701),(1730,16107044917),(1731,139101643276316),(1732,139102046715944),(1733,16979361888),(1734,139100301295668),(1736,194065480204308),(1737,544975689837912084),(1739,80273342496821),(1743,131954817966121),(1744,67103020796430335752716433),(1745,69825498636310),(1746,860289795288826018),(1747,1860056471602651158),(1748,1441187619047596049),(1752,139099495530524),(1753,154488967798857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742999 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21fc39a86f51a35 0x10cc21884ef0f16 0x29d41c583c5082a 0x20dc6288af5048e) (w 0xafc43581450632 0x20cc43984b70582 0x1d3443a8add0fee 0x14c3aa820a906f)) (q (w 0x15ec3ae871f00aa 0x220c2f6845908da 0x21c40518af5084a 0x14ac2aa855b10fe) (w 0xb040828877106e 0x1fdc4198873096e 0x82e3a6887515ba 0x2a043c584270b41))) (q (q (w 0x11b61ba840b07fe 0x149a2d0c0710db5 0x20d45dd866d0b66 0x1e2c21385a08db7) (w 0x21cc09880a30db6 0x21dc438854b10ea 0x31743c54131909a 0xc646038a810dd6)) (q (w 0x1fdc44285c9081e 0x4c4090894908f2 0x21dc438854b08da 0xd84019836f14ea) (w 0x21d42338c51048e 0xb0442681050e9a 0x21ac10580070012 0x50c0a28607057e)))) (q (q (q (w 0xe741b88a008263 0x2084068840914ea 0x4c42f6845508ae 0xb043a68875028a) (w 0x172a098c20b000e 0x1864105c8730146 0x4c42ad88770582 0x11b66068528848f)) (q (w 0x21dc2ad82c10415 0x12542e5420b8262 0x168643b839512ba 0x25744a489c31109) (w 0x168423c84ab090e 0x118410581210fee 0x155443f8425048e 0x21d4098855b10e2))) (q (q (w 0xc6c37b41318e9a 0x262c430820b8b2e 0x336c16542478c02 0x135c53a82090426) (w 0x19246268d2b12fa 0xc643fb85fb1106 0xafc28385c1061e 0xae4123888510c2)) (q (w 0x7545058860848f 0x21fa2aac6011316 0xb0401f8555183a 0x155644185070e9a) (w 0x91c4428c4910fd 0x218401f85550636 0x220c283874d0582 0x91e2b28606807f))))) (q (q (q (q (w 0x1a6c0ec847113c1 0x303c344869d0dd6 0xb0c089824710a6 0x21ec436803f0f62) (w 0x14b444186490676 0x313c05142478a0e 0x91c43c84e50aab 0x91e43b88830c92)) (q (w 0x125465d84d914e9 0x163416589a70b9e 0x30c425384eb0616 0xc2e44186490c0e) (w 0x13ac62381250525 0x17cc2c68a7505a6 0x140425384a3092a 0x182416185630aba))) (q (q (w 0x115444186490c0e 0xe542b442938616 0x125453a8b131292 0xaf40fe83490596) (w 0x1924303881b0526 0x11aa0fec4551106 0x7f46268d2b09a6 0x17720fec8830c92)) (q (w 0xa4e44186491a56 0x21cc15e824710d5 0x44c3d8424783fa 0x2134441803f02f2) (w 0x16cc43f8879048e 0x7f4439840d0b5a 0x91e44185dd10ee 0x21e2169cc9f07f1)))) (q (q (q (w 0xfc16081bd0ab6 0x1fdc16987b110c2 0x21d41238cbb09be 0x21cc324849d0bba) (w 0xa4c187887703fa 0x1fda01fc883131a 0x1abc43c41bd8242 0xaf42ad884d0216)) (q (w 0x198415f86070f62 0x307443f803f110a 0x6dc36641fd9106 0x1fdc45f8872836f) (w 0x279411284ab096a 0x21fc44482710a72 0x7543a688750636 0x22144418c1d10f2))) (q (q (w 0x21ac4268871007e 0x2f3437542258586 0xc6c25a8b22848f 0xfc442874d10ea) (w 0x220c6b3887f04e2 0x2e7c0a081308527 0xb0c112829310e6 0x4c6426887110d6)) (q (w 0x1fdc0a0cbe90bb9 0x21c4441845503fa 0x7540e282a883fb 0x8966788a32838b) (w 0x22141418875096a 0x313c43c81d5007e 0x220c42688710cc2 0xafc3d881fd10e6)))))) (q (q (q (q (q (w 0x1f643fb42838262 0x4c40fe88730506 0x2dba098c03f110a 0xc6c5a6877f0dca) (w 0x11540a042838b2e 0x7fc2e483c48283 0xa0c43c842d0962 0x1fdc25d8c1d10fe)) (q (w 0x1ec401f88850282 0x220c3f888750582 0x21ac43881310aca 0x1fc4441414183fa) (w 0x7f643881310aca 0xaf43d88c1710d5 0xfc44281ff8582 0x50443984e510f2))) (q (q (w 0x7f443a81311106 0x4c41d180a28263 0x7fc43c41419106 0x2214441814109ca) (w 0x158c2c34141807e 0x184263873483fb 0x21bc53987d504ca 0x4141ba84a7154a)) (q (w 0x1fec2558a1108f2 0x2214441887b10da 0x5044398455007e 0x28420ffc131084a) (w 0x6f625584bb037a 0x1ec40de89891679 0xfc442888903fe 0x21fc21285370a0e)))) (q (q (q (w 0xaf4435813103fa 0xc6c441814110e6 0xfc44282bd10d6 0xa4e26d81288507) (w 0x11e4293884500a6 0x18642ee8395188e 0x2342185c4551106 0x1bd44ba872f15fe)) (q (w 0xea438487010e0a 0xc2c1b08a6106ea 0xc6c0ff85950b3a 0x21b409984550b02) (w 0xfc442855d10f6 0xa0c43c82bd10d6 0x4c4212814110e6 0x21fc16087b10faa))) (q (q (w 0x15742c38883094e 0x7fe441828310f2 0x11e4082837510dd 0x2922141c4551422) (w 0xa0c255868517ca 0x1544185c4250507 0x1154098807310fe 0x50443981ff109a)) (q (w 0x257400381028693 0x11f46238831073e 0xdd45a443f988aa 0x275443c85870a56) (w 0xfe4082868f0d36 0x4cc1a48d67092a 0x7fc42681310746 0x2d1c441814110e6))))) (q (q (q (q (w 0x41434786a50e6a 0xd246b3849507f2 0xe8c441813308aa 0x21340a088730262) (w 0xc645f0413183fe 0xafc43581210fee 0x21cc09887b1037a 0xfe01f88850282)) (q (w 0x1772098c1d5144d 0x220c22a803f188e 0x220a01fc14110e6 0x220c6c6803f094e) (w 0x5064408a03007f 0x6f6663894f1735 0x1484291805714f9 0x7fe6c884f280af))) (q (q (w 0xd264608c97073d 0xe7e0348061151d 0x270a1fcc8ad09e5 0x25944a4442d8976) (w 0x506459814088d7 0x131e20183ff08d5 0x1342272c1211885 0x130c67044d18632)) (q (w 0x25d44b044c387a6 0x12ec18f86308b03 0x167625d84f08b1b 0x2de22d0c44718d5) (w 0xf822e4c5ad09b2 0x175c06245cb80f2 0x12ec1928be08b9f 0x177613786dc8baf)))) (q (q (q (w 0x1abe18d87b70c65 0x31dc50880cd06b5 0x12ec5f046db98da 0x1c1618d86d68def) (w 0x180a38fc2210689 0x2fd4276474d9a86 0x1e2e3078c7e8ebb 0x1da23d8c6591721)) (q (w 0x31723c7c6030f1e 0xc6c5ed47b78636 0x348436288288fab 0x219c16087ca8d8b) (w 0xb3c1148da48fb3 0xb3e21f850c8453 0x1f22286c5530c05 0x53464045038a06))) (q (q (w 0x28405381770e26 0x311463684130256 0x114c287859506ea 0x1b84371873f0d56) (w 0x227418c88c50216 0x13dc0cd81a51022 0x126c2488ae709f6 0x244c433853303aa)) (q (w 0xadc15c87cb189e 0x191449840a189fa 0x104c155817f0636 0x114c47485950226) (w 0xdd44a789d518da 0x69c0fc86dd0d7a 0x14cc0ea833b04de 0x5363e587a300da))))))) (q (q (q (q (q (q (w 0x2840a682b31139 0x127c15b88670572 0x124457384fb09ee 0x13f462789130936) (w 0x117c4fe40a18482 0x5de078829e829b 0x14320bfc1b50e2d 0x6960398553174e)) (q (w 0x29b2011c023107d 0x17d4494445f88b6 0x249c36ec0430d57 0x1fde2de829e8e2f) (w 0x1d8a260c4c117a1 0x21240fc8763950e 0x2ac21b80be9037 0x5fc2ab83c29043))) (q (q (w 0x1dda414c35b06b2 0x8a418c4910936 0x19640c648339ade 0xcb632d832c831b) (w 0xfa2272c4d509c9 0x133438c43e988b6 0x131e26c84c688b7 0x11aa38cc64f1395)) (q (w 0x15bc3e8446b89b2 0xd9e2a583668fa3 0x20921bbc3770f55 0x44c4ce47ab84de) (w 0x8e61918238904b 0xd520edc10f03b5 0x9aa191c6570c1e 0x340bf426b85da)))) (q (q (q (w 0x20de1048a5886ab 0xefa41cc65713b1 0x3441c585b7058e 0x17f448945b78ab6) (w 0xb2616482a6907f 0x31ba167c09b059d 0x2f14319484d8992 0xe7c36648538636)) (q (w 0x198e3318a7290c3 0xfa260c31f0981 0x2714441486b8572 0x319a437c2b910db) (w 0x13ac18648718ac2 0x184427f829f02fa 0x19142de84c70bd6 0x14544d28ae70c7e))) (q (q (w 0xe4424f849b0922 0x11546368a1118ee 0xacc2648653108e 0xe464e28c61007e) (w 0x2042263c3e509fd 0xc6c5c248739346 0x1cfc3bd863290eb 0x219c15b886c8ef7)) (q (w 0x21de13a8a5c90db 0x21ee18c807315bd 0x1334262849b15cd 0x21bc18187ca90ff) (w 0x21b443f89310636 0x21b418d830290ff 0x1f2c15c82408607 0x1f52120c9070606))))) (q (q (q (q (w 0x21b2181c53903aa 0x21bc3e58113192a 0x41408588728fab 0x301c439c86f0f96) (w 0x23a422a83450dd6 0xc6c43682710faa 0x21c42618ae68fab 0x24a45fb849b140e)) (q (w 0x2432440c4e704f6 0x2eb42488ae7081a 0x90446b8561088a 0x9ec24d888111d2) (w 0x9ee27387d51252 0x18fc4a985e719ad 0x31c41ff8403061e 0x13fc489849115ce))) (q (q (w 0x21fc0398c690936 0x23a4089865310da 0x1f2c13d89310722 0x32ac573488190de) (w 0x235c248849b166e 0x9ec49886531102 0xdd427b8c6c84f7 0xaac370873f0a1e)) (q (w 0x24a45fb891303aa 0x13f430387d50a56 0x904474845510e6 0x906436827b0636) (w 0x191430785b315cd 0x253c153830f0c86 0x126c09e89130d36 0x23a4089887f18d2)))) (q (q (q (w 0x90449886530722 0x21bc3e5886d00e6 0x9ec05089068483 0x2a5a050c24111ae) (w 0xacc01f424180da 0x227448385ff007f 0x194c2d040a18142 0x44c25a81c484f7)) (q (w 0xe461378770838b 0x143e30784d70c85 0x1686489892111ad 0x1cfe547898109d9) (w 0x355a3b8c2b917c5 0x41c5d047d583aa 0x1bd45b4867f0ea6 0x180c3b486a50f3a))) (q (q (w 0x9dc33288d090db 0x1d4c36a8b8300ca 0x8e46a6867d0cfe 0x25d44cc8a5d15fe) (w 0x43c08386f50dca 0x1d7c3b382e105d6 0x180c382874d0ed2 0x9c465840658636)) (q (w 0x4bc57b89ed0e92 0x17342404277821e 0x9dc00d87130736 0x2ea40e784ab0b2a) (w 0x2c6c57d814f0756 0xc6c59387ed040e 0x414489891f0442 0x9de441810b1022)))))) (q (q (q (q (q (w 0x9dc032c86d00c9 0x23a43a6810f0bf2 0x8e4382812f123e 0x1da437a8a5d0dca) (w 0x1d7c4a589751a82 0x43c03242778c06 0xfe2032c12f0e9a 0x1aec3a78cb11602)) (q (w 0x2bec1d58ba903ba 0x1d7c4ba8aff040e 0x1d3408785f90442 0x1bd452e8239025e) (w 0x180c3b4831b0dca 0x17d428380650e0a 0xe5c03d87988737 0xf746588beb04ea))) (q (q (w 0x1aec39386cf0e9e 0x27b40ee801b0d6a 0x2bec1d58ba9039e 0x17d413b82070932) (w 0x21e43f1885d1636 0x252c6a088df100e 0x8843af897515fe 0x43c2fc810b020a)) (q (w 0x297411c812f0e9a 0xc6c3728b270dea 0x19438286030ed2 0x299c09f401b8736) (w 0x14941a3407b8272 0x77613382ed0b0a 0x13b42568b0109e5 0x9de2228838840f)))) (q (q (q (w 0x1ada1cbc27505e1 0x2ffa1cdc2ef0226 0x156c60243ab8726 0x14960ea8d168933) (w 0x81a171c2e318b5 0x75c2c2c9990d72 0x9941a282530de6 0x161437941d78226)) (q (w 0x44c6b245858226 0x9fe143827e8ccb 0x1bda33ec6051489 0x1b6c57a46b5863e) (w 0x1bd43db46bb88aa 0xa430c46cf8efe 0x1bde177899a8dab 0x2bd2367c6cf1905))) (q (q (w 0xc6c1a1470588b2 0x1d262568a368e4f 0x13c20e4c6910391 0x43c6884417882e) (w 0x1d361e9878a8d23 0xe7c09a82c90d99 0x102c0284135964e 0x1d3e266875680a3)) (q (w 0xc3c1978b6f1001 0xa2456a8c148f17 0x39c0a0428984ba 0xc06180814081cf) (w 0x2ee23dbc5fd0281 0x50241cc4c5099a 0x10c455486d8bfe 0xfa419b801290df))))) (q (q (q (q (w 0xfa6089887c866f 0x2012342c4b70d09 0x2ca2439c285186e 0x10c46348798802) (w 0x21fe55e813890fb 0x502440c5fb1121 0x22162ff88838572 0x240a444c5fd1251)) (q (w 0xacc0a048ad8bf6 0x22e6269874c9167 0x221a45fcd851165 0x235a45fc8bf0cd2) (w 0x2bdc5fa48c38bfa 0x22cc45f89f091c3 0x24362fe80a0917f 0x243a49ac32718c9))) (q (q (w 0xaa449481d50032 0x279c34d894f0bfa 0x251e3e381130282 0x22fc4a6ca7b124d) (w 0x256e021892892af 0x2b9a4b1c3891921 0x17d446b49778bea 0x2626492814092fb)) (q (w 0x236a4cdc7710f95 0x10c46e499d8086 0x269e15b87b69347 0x17f44d7c0a111f1) (w 0x270e15b886c9367 0x11ae2d9839508d5 0x11e423e81451535 0x272e4e4838f0bda)))) (q (q (q (w 0x24a24e7c49d0141 0x17ec43349d98bf6 0x1cc18549e190b6 0xa0e03982828617) (w 0x1a124f1c2850281 0x17f4474410d821a 0x9c421286f68d0b 0x17ec44888cb0fc2)) (q (w 0x27b62fd88ec93cb 0x267e17380e1133d 0xb0a4d0c5ed1341 0x52602689a50292) (w 0x1f824f9c9451021 0x17f440849fd8bf6 0x280e13883d49403 0x264a502c9c31211))) (q (q (w 0x180419d82b30f6e 0x9bc3434a0b989e 0x18d4627468780da 0xa440bb46359212) (w 0x242431a886d02ef 0x1f438a463580c6 0x12543364a19810e 0x3024130c261088e)) (q (w 0x156c62783930756 0x112413044479416 0x111c414836f078e 0x18d4627855b1096) (w 0x1bdc47d42619416 0x24c427c8447882a 0xf943f78629092a 0xe4c1c58829104e)))))))) (q (q (q (q (q (q (q (w 0x9bc42583c70786 0x1bde44f88690f4a 0x10c43148447103d 0x13e444f89310cda) (w 0x17bc14f886c888f 0x125431083e301a2 0x13e423288fb088e 0x1e9413780631212)) (q (w 0xf141b5889f10d2 0x1bdc1b788290726 0x313c5028a0b04c2 0x9862ad884b0c6a) (w 0x119c02580290e29 0x16dc20185ed0a4e 0xf942238c1d089e 0xee41dd84f911f6))) (q (q (w 0x1e94137855b189e 0x21a431a82611432 0xa6505889f140a 0xee614f82dd0d0d) (w 0x17c43e682c30226 0x52438a84670112 0x12641df88eb0726 0x21a42ad80631096)) (q (w 0x1e94505889f140a 0xa431a82611432 0x18c23283b88053 0x17bc50282c310d2) (w 0x28643d2855b142e 0x23ac0898a0b113e 0x1fc3e68049173e 0x18d4014836f0e2a)))) (q (q (q (w 0xacc6bb402984c2 0x226142886c80c7 0x2243e682b110d9 0xaf4335886911f6) (w 0xc644e341499212 0x484255881309de 0x25741ca8c4718da 0x139c212866d092a)) (q (w 0x1194230802911b2 0x986495889f04e2 0xee6248870712b9 0x150c13082830f99) (w 0x24ac47d84251212 0x118423283b911b2 0xb0414942618052 0xe54623886918da))) (q (q (w 0x19b424a895d04c2 0x2423481490772 0xa42328af5000e 0xac40a0414988c2) (w 0xac605180e484c3 0x24240a488eb1386 0x17fc43541498052 0x109414187cd0777)) (q (w 0x127405188fb11d6 0x242443485fb1262 0x524303852b0aba 0x118401488d91256) (w 0x17045828bf68293 0x275c3e641498292 0x111e159886c8507 0xac648481e90561))))) (q (q (q (q (w 0xb0415b80dd01c9 0x242401482b110d2 0x1c5424d833681cb 0xa14417810111f6) (w 0x23ac22a81330586 0x29e438a433790d2 0x3ae07580f716ca 0x181c2ae83370f9a)) (q (w 0x39447584550c32 0x3aa031c14900c6 0x364427640e588aa 0x36422a8a79020a) (w 0x18c27a88fb0956 0x52430c80e50f9a 0x18a425182f680c7 0x20f40668141188e))) (q (q (w 0x1aec24380630e2a 0x186422a80291096 0x4046bb40638292 0x18e0a4861900c6) (w 0x23ac50282b110d1 0x2bd2014c02900c6 0xc5c0eb40cd904e 0x39609782070da6)) (q (w 0x19942c289990622 0xb8a075c12f0de6 0x4d433a40f78622 0x75c01d83431202) (w 0x15c433780eb025e 0x1cd437286a5027a 0x4d608980f701ca 0x4d418b80031595)))) (q (q (q (w 0x1a9409e866f0ae2 0x4bc07287350dca 0xf12001c11301ee 0x287c508413587c6) (w 0x1bac0a4c10512ea 0xc6c3dd834318b6 0x75c1738cd083af 0x3743dd898d00c6)) (q (w 0x17f43ec40638282 0x5042ae82c100c6 0x7a430082bb056e 0x4140dc863080c7) (w 0xc6c23c847d0956 0x1ef424e8a1481bb 0x81e2d98c328373 0x26ba158c5fb1009))) (q (q (w 0xcde47682e38bf6 0x6e21f1c2b90f6d 0xffc2364499976a 0x12744d9446d8b66) (w 0x6e60dc88830932 0x317c2f6814508f9 0x17320a2c9c9071e 0x4844e644998096)) (q (w 0x161626d8c6c8ae3 0x6e22dbc105188d 0x26fa2e6c7a9085a 0xe2c6ac46299512) (w 0x60c2d980cc8c63 0x284a31ac5ef0be2 0x6542e543e387c6 0x19ae64081408b97)))))) (q (q (q (q (q (w 0x502343ca1714dd 0x15ec42d40f981f2 0x149c08285768d77 0x26844e4447d88fa) (w 0x134c64b867c8aef 0x128c59446f79182 0x313c37b846b0f6f 0x241c556898d0c12)) (q (w 0x155240fc62707c6 0x207c48388dd155a 0x155631383e300c6 0x301c0828455188d) (w 0x15c44028a3d0dd6 0x9c405188dd072a 0x241c42d8d671206 0x155401483e300c6))) (q (q (w 0x241a40fc7bf0c52 0x207e40f83e30f6e 0x73c293838b0f6d 0xb9c5e88a270b2a) (w 0xc6c25a84a70fc2 0x9c40a081b90052 0xf8c4838d671206 0x156c15c885b0c52)) (q (w 0x18c2aa881f0f7e 0x33e443c84788573 0xe3c0a289cb0bda 0x359c15c88dd1392) (w 0x18c40f855b120e 0x1efc1f181b909ce 0xf8c24a8906828b 0x1dc44364145828a)))) (q (q (q (w 0xc6c1388b228573 0x5141f183ba8aab 0x144c1498c468777 0x125430e8007001a) (w 0x20f414c84a315ea 0xcec30382c3053a 0x28c3dd84550c52 0xeec03183e30f96)) (q (w 0x19240eb80288527 0x28c31482dd0526 0xeec1f187cb00c6 0xe542c285cc83af) (w 0xa424a84a318fa 0x359c3e384250f76 0xf8c3e580630146 0xa4e1dd87b90372))) (q (q (w 0xb2c23586f718f9 0xa4c4c686090c92 0x1f2c05187bb03ae 0x75e1f180630776) (w 0x12ac25a84b10f75 0x6e43d787c70aaa 0xa460e80630c52 0x22140eb8c4f0c92)) (q (w 0xae43e54063828a 0x18e0a283e300c6 0x51605483330311 0x5140ab82fb05f1) (w 0x55a076c0ed02aa 0x5560a281730132 0x39417685830655 0x2e6a072c11301ee))))) (q (q (q (q (w 0x4e4002803d03de 0x1b1c4a5875505e2 0x1cbc37a86e50d4a 0x1b407287350e52) (w 0x44c097806700be 0x44c0f8400584e2 0xc6c1d28252807b 0x126c248801281cb)) (q (w 0x5fc248801682e7 0x25e424d876102e6 0xbbc1a041738282 0x1bd42fd885b0fc2) (w 0x2b40f141898efe 0x214a0dcc5270826 0x18cc0c487e905de 0x75e44081898636))) (q (q (w 0x13d424f81b90b2a 0xadc0318133011e 0x197c05082b3189e 0xf1463080290ec2) (w 0x23e1c5855b085e 0x7be2ca849f03ad 0xf14047804b0a4e 0x25e40b9842f0716)) (q (w 0x1d8432f80a10566 0xadc2ad8c610052 0x29c40d7408f8282 0x320b9c43b085e) (w 0xd7416c849b0716 0x115c22c81730d0e 0x1d84011808f0bda 0x23e2ad8141056e)))) (q (q (q (w 0x5ce4d789f311d1 0x1aec1ea887311d9 0x25643aa89990c2e 0xd1c37686f10de6) (w 0x251440641af86f6 0x1fe20f8c8f511ca 0x6bc447888d128a 0x62c16e817303e2)) (q (w 0x18ec31c80b3053e 0x60c02d802b0b2a 0xf9433681ad078e 0x209c00684a306da) (w 0xb6409683750716 0xadc031813306ba 0x17c42ad82b3189e 0x116422a84570bda))) (q (q (w 0x5ce011846108c6 0x6be1c98a170785 0x156c21e85d3079d 0xa4e0068a2e83e3) (w 0x2cc5318ca9019d 0xa40998087035a 0x1c92059c0630b2a 0x16ac05987111032)) (q (w 0x4cc096855b01a2 0x1f7a059c02900c6 0x26bc46d888f0736 0xf1c14984a50166) (w 0x194401484e103e2 0xb640b9838b1ace 0x115422c8461035e 0xadc03185ed08ae))))))) (q (q (q (q (q (q (w 0x2ce2ad82b3189e 0x1d2c3928a3b1065 0x20bc4d280d18e22 0xd6a0b9c37508ce) (w 0x1e22068c37501a2 0x97405b80c3150e 0x1bac394834509e6 0x5f40c08bd51832)) (q (w 0xa45fc8647061e 0xf6c082806319ea 0x4cc095855b056e 0x2de1598b6b00c6) (w 0xcda0d7c57b0b75 0x122c28c8c81016e 0x53424a84870912 0xedc0688291002e))) (q (q (w 0xe4c0b9836b0766 0x18c1ba838b071e 0x2cc4bc855b0566 0x34624a82e2816f) (w 0x30744c78c9511e9 0x141c30086df0c2a 0x23b406880170746 0xacc44782b710b2)) (q (w 0xcda0a6c82f06d6 0x236a0a6c14d094e 0x53408281130aee 0x1f420a6c2b700c6) (w 0x16340a782210b86 0x13bc1298a27046e 0x297c0e781e30efe 0x11f401485270dca)))) (q (q (q (w 0xc641f98b13081a 0x12ac24387f5002e 0x15dc2588105024a 0x141c142884f10ae) (w 0x156c15982b700c6 0x53e417836b001e 0x137c65783d90a4d 0x32cc43341738b66)) (q (w 0x9c4075834483e3 0x3ae17787e50fd2 0x21fc0fd801d03a5 0x9c42a282e104a6) (w 0x247c48389290fda 0x2d6410e81f101d6 0x4bc16e81770376 0x44c62d8113018e))) (q (q (w 0x2c54456862e803b 0x3ae03181131b46 0x266409e8b1d09e5 0x7ee37786f30cf6) (w 0xa432480eb13c1 0x3ae03181131b46 0x247c48b85bb0fc9 0x7cc08842378ada)) (q (w 0x4bc0e9867f00be 0x24a417787e880bf 0x1a9439a84f31602 0x2b2c369805f0cde) (w 0x6ec5ac821d046e 0xb7419e81f102ee 0xc5c18881fb01d6 0x5c2418497003a))))) (q (q (q (q (w 0xa45fc864902e6 0x156c627812f1b46 0x179c417836b018e 0x44c15b800f05b2) (w 0x11a403181330256 0x17ec1728984803b 0x260a02fc0630d36 0x16c1e282c71102)) (q (w 0x44c2ad805f027a 0xa202fc89100c6 0x165402f865108de 0x2d6410483d90a4e) (w 0x156c1598c4f02ee 0x2daa063c2b7105e 0x313c00e80c70c42 0xb940e1401d8566))) (q (q (w 0x3ae3608890818f 0x78c0bb820916b1 0x16cc5d5852702d6 0x5c06380290c92) (w 0x53c00e86830916 0x20bc078836b029a 0x313c15b8063001e 0x3e05b80b30ab6)) (q (w 0x13cc3238ae10e69 0x12c1e284150802 0x16cc2f38527039e 0x10544bd401d9856) (w 0x12c18783c50556 0x4462938647039e 0x1a1c20a897b0551 0x20420a6c1cf0a36)))) (q (q (q (w 0x1fd4402880d1406 0x4f402d8c0b112e 0x1cd439786a50eaa 0x11c0c28784829f) (w 0x10541d583c5035a 0x17c284814f09e6 0x4442ca85b5029a 0x125c24384890916)) (q (w 0x2fe40998c510026 0x31c014801d0c92 0x156c62780630226 0xf9403e844e829b) (w 0x120a7c3bf0786 0xbcc0014005846e 0xe002885f0fa6 0x219c4838545161d))) (q (q (w 0x7ac3f440038006 0x4f4001891710c6 0x1a944ac87550272 0x13cc39a872b0e5e) (w 0xf142ca805f082a 0x4ac0248111195e 0x53424b84870912 0x53c1b584650026)) (q (w 0x19240bf8039003a 0x31c0fd802917f2 0x4bc28384690226 0xe8c15b80630266) (w 0x2cc4bc82b3189e 0x23c007855b016e 0x4d461e40038282 0x80402484870a4e)))))) (q (q (q (q (q (w 0x215c37485770962 0x25e415b8063050a 0x2dc05980030ab6 0xe0a0808f001e) (w 0x3941298aa30051 0x236c2f381cf0226 0x12c454385210a4e 0x100421984310806)) (q (w 0x156c03183e50026 0x6b4672400590b2 0x19b426084a71006 0x236c2ca85b30052) (w 0x9bc2bb852706a2 0x1e54024804b0026 0xefc1d583c506d6 0x156c0318133000a))) (q (q (w 0x23b2002c859111e 0xc3a5800501a2 0x2cc4bc80b7001e 0x5041598c4f056e) (w 0x28c1714003811e 0x2272002c8db11da 0x3e427889913ca 0x235c212807317b9)) (q (w 0xa144f0401d9252 0x12e361881a8073 0x31ec445896d0f19 0x323c4fe405f8226) (w 0x23e18d877f0dea 0x9c417840b3935a 0x34608987aa816f 0x104c37084370095)))) (q (q (q (w 0x14a40e7804f0556 0x31ec31684ab0b2a 0xe64099831b011e 0xf7425e404b8226) (w 0x4c3f487e50b3e 0x31ec02582ef0c5a 0x4bc440831b011e 0x223417787dc8097)) (q (w 0x1f3a025c04b009f 0x10a43c141119932 0xdd420580bd0fd2 0x95404882ef15b2) (w 0x8bc02588810526 0x17b422a8463053e 0x124424e81330be2 0xb746cf849f0936))) (q (q (w 0x24fc2ca81108097 0x220404782ef0312 0x5fc02780130732 0x44601181010db6) (w 0x4d61548a911035 0x15c20581cf0176 0x7bc2f7881512be 0xb40198113053e)) (q (w 0x25740278007006a 0x4441dc8af508ce 0x124409986050096 0x13d427e84f90936) (w 0xa43398d9f107a 0x127c27389af0ca6 0x1d8403182b7093a 0x73c09a404b85ba))))) (q (q (q (q (w 0x58c302829f12be 0x367c03181331732 0xab407287f88223 0x57c40d80b10d86) (w 0x2fc10981cf04a2 0x2441fe80570a46 0x17b414f8605045e 0x102c08884670be2)) (q (w 0x194c01482b70266 0x20f40bf800d1b3e 0x15e03181130ec2 0x2462f686050a41) (w 0x2e643028815053d 0x7bc02b809108ce 0x13e4099804f025a 0x194c014867309fa))) (q (q (w 0x127424f84e7135e 0x36416e8063056e 0x126c3b0883d0096 0x11541dc40b18922) (w 0x17b40f78cd881cb 0x2c40038af50c0a 0xadc02580d901ca 0x139c24e89af0ec2)) (q (w 0x2202025c6530052 0x31dc4cb81130d6e 0x26bc329802909ea 0x12c031849d09ce) (w 0x1e342bd87028163 0x446448888b1132 0x44c0888a871985 0x102c30281b8826b)))) (q (q (q (w 0xd8409a8151056e 0x5fc080806308ce 0x20dc0cc4135907a 0x19cc209802700ae) (w 0x40415b84e7135e 0x1d8441e817f001a 0x102c0568cd2829b 0x5fc00682b7029a)) (q (w 0x17a056c761107a 0x20dc53186b70762 0x2b4048840b00ae 0x44c0f781350bda) (w 0x340728997025a 0x12c058817f0202 0x18c099883d0ce6 0x126c2488761056e))) (q (q (w 0x13d427e84f9093e 0x12744d786530052 0x75c014404b89ce 0x139c4d785950b66) (w 0x29c05781a680af 0x1e5a02fc4ff0826 0x17ec048c8dd01a2 0x10dc056c8810636)) (q (w 0x2f4115809e815f 0x2cc440409f8186 0x2bc02f84ab0163 0x18c09980290ce6) (w 0xe6402b84e7135e 0x14c0c283348167 0x13ec236840503c2 0x17c16b82d50bce))))))))) (q (q (q (q (q (q (q (q (w 0x2cc41182070c7e 0x15c03181330732 0x2f6088884e8167 0x2f42fd809110b5) (w 0xc3411484eb1042 0xd840168033053e 0x16f418782d70bd6 0x116c103863f08ce)) (q (w 0x139c4d7802300c6 0x5fc08082b700ae 0x1f3a02bc761107a 0x1adc02782ef127e) (w 0x66c440803d011e 0x19cc05784ff015a 0xadc03180570052 0xa202bc4e7135e))) (q (q (w 0x15c25584cd0162 0x12443b082b70166 0x12744d7849f0936 0x12e025883d09ce) (w 0x12a02bc01306a9 0x1d8441e80571926 0x12e159849b0922 0x1bf2047c3db11b5)) (q (w 0x1fa410c8b691826 0x198c11b86f30e6a 0x3c1bb86a30d4a 0x4bc1428113027a) (w 0x6bc4d7400f80e6 0x23d447687df111e 0x278403189eb001e 0xd5c1bd887e801f)))) (q (q (q (w 0x1a6a048c84f10c6 0x223c09b80ad980e 0x36404882850f22 0x1c0248af5005e) (w 0x103c26d81a90252 0x31b408280290802 0x11541ca8c4718b2 0x1254251808f00ae)) (q (w 0x4cc41e800f0146 0xadc03182b30096 0xcdc0638038801f 0x359c5fb86510052) (w 0x18c001804b001e 0x31b2007c141056e 0xe545f0802f8956 0x31c047828518a6))) (q (q (w 0xa1201cc0630636 0x18c01c884f018e 0x2fdc3288029056e 0xe6159804b066e) (w 0x2460758509091d 0x200c039827106e5 0x216446488f5111e 0xbec6858091015f)) (q (w 0x316401a808f053e 0x179c2f68af508ce 0x189c31a85b30306 0x18c30086070cda) (w 0x24601180ff056e 0xe441e80570c0a 0xacc2538497094a 0x29cc40640b18096))))) (q (q (q (q (w 0x327c16987290ffe 0x16cc3208d0b061e 0x1424158801c8167 0x2c643fc401d8226) (w 0x44c00e888b1132 0x213c28487f4803b 0x5ac0b6851f003a 0x119c2de8361053e)) (q (w 0x14ac05985e90bd6 0x2c4235808f0122 0x3fc01c883d00ae 0xacc2538497094a) (w 0x7603182b70096 0x2594048c5eb0fed 0x17a404840b38c7e 0xc3c169848e8123))) (q (q (w 0x2cc26f80910c82 0x16cc011801d05f6 0x15c058846b011e 0x129407f8039107a) (w 0xadc02584a7092e 0x339c059401d80c6 0x7405784df0c8a 0x18c23585b3011e)) (q (w 0x20f402b8023056e 0x3fc24b84a50072 0x2c402582b3094e 0x1440c8b6a803b) (w 0x18da002c063011e 0x311c6368af509b6 0xa40028455072a 0xe441e8057003a)))) (q (q (q (w 0x129c07f8497094a 0x4cc02582b3001e 0xc0a082b700c6 0x1600b80568007) (w 0x218a007c0ff0281 0x217c427812f11a2 0x1a9439a86a30de6 0x2cb425c86ca803b)) (q (w 0x1bac394883b09e2 0xc3c6264039825e 0x121c002404b8956 0x17fc00140578596) (w 0x1b8c351813a8123 0x181c2ae82c2815f 0xc14a80630266 0x125425180048163))) (q (q (w 0x2f652f859c8167 0x3463bf86e518c9 0x14ac072c4550615 0x2374465890310b6) (w 0xaf43308c4f0c0e 0x4cc00182950032 0x3ae6c58d6700c6 0x38401c814912a9)) (q (w 0x1094031831b0006 0x359c48188ff05ea 0xc14a801911ba 0x22440318d8b0266) (w 0x3ac05886490052 0x129c17387e08073 0x232c5cf810518b6 0x2374448831b0072)))))) (q (q (q (q (q (w 0x4cc00182950032 0x2c4324802900c6 0xa00cc09101d6 0x24448340038bfa) (w 0x12001c0190006 0x22fc44540198876 0xe649d882c8053 0x26ba031c2b70281)) (q (w 0x139c4d38091893a 0x2864f480a08163 0xe82075c1d50ed5 0x41435740ff86de) (w 0x218c2cb8661109e 0x21a4001885d0cba 0x36c2088c8670c92 0x307463f4135838e))) (q (q (w 0x32ec304867d0812 0xffc629413b8006 0x11dc24984ff098e 0x52630a81110286) (w 0x1fd40a4813510b1 0x1ebc15d812110d6 0x181c09d88690c02 0x11dc02a86150222)) (q (w 0x1e240be8026826b 0x18942ea869904b6 0x144c1478299124a 0x181c2b08855102e) (w 0x9e13f80268277 0x5263c48abf1a45 0x52413f861b0bc1 0x14428a813b0c1a)))) (q (q (q (w 0x205c2b0885512d6 0x14ac23a800306ea 0x18540888607026a 0x1ba439a870908ee) (w 0x2f7a02ac055024a 0x79a09dc789157e 0x12744f0405380a6 0xc262874c8293)) (q (w 0x3460688b4c829b 0x8120a7c4ab12d1 0x102452541518566 0x34f20afc4d91292) (w 0x137c6d0416389be 0x5b62f4846682d7 0x21920b9c3890ae1 0x11fa0c1c1511356))) (q (q (w 0x3f40774189824a 0x2acc42286e881df 0x207207ec45518a2 0x25041b580fd0092) (w 0x230422a8b1318a6 0x21a41ab824a8093 0x250425581050092 0x21940018c6d10ba)) (q (w 0x60c42783751356 0x16bc22e864081fb 0x66626e89188307 0x29720d4c4b3082d) (w 0x134c1a441ad84ba 0xa440a041b987a6 0x70e08b88e28377 0x5020e9c0e1043d))))) (q (q (q (q (w 0x72c0a041d7860a 0x78614f81408397 0x502081c2950205 0x3c40a040fb81f6) (w 0x406080814081e3 0x5020f3c2af0281 0xa3c0a041ef856a 0x7ce14a82c283e3)) (q (w 0x5020fdc3070281 0xa54069420185f6 0x81650e814081a7 0x502109ca2b0281) (w 0x2c6c0a0421d85fa 0x8ae5db81408453 0x502117c5e50281 0x2f4c0a0424b907a))) (q (q (w 0x5d60ba814084a3 0x502074c0e90281 0x27ec0a04227844e 0xa164d2814084ab) (w 0x502147cc8b0281 0xa5434a415782ae 0xa4e1be81408523 0x50214cc82f0281)) (q (w 0xa544a3429d8ee2 0xa7e4cd8140852b 0x5020bbc1770281 0x3b40a042ad970e) (w 0x5560aa814081db 0x502047c08f0281 0x1294002405580aa 0x2ad45744141892e)))) (q (q (q (w 0xace4fb88b2855f 0x34c06a85010be5 0x2be05782a881a7 0x3560ec82651441) (w 0x38c0348365055d 0x2c9c19086ff1376 0x12e429b894f12ea 0x165c21287fb095e)) (q (w 0x354359826d089a 0x35618d85970a6e 0x1e9c2dd84470f65 0x12743e5857b093e) (w 0x1efc05887af0f8e 0x127449640e38f92 0x2c2415ac9cf055f 0x35c02c817e856f))) (q (q (w 0x10440ae836f077a 0x17ac308816d0812 0x79432a86450bd2 0x2c4001832d0696) (w 0x127c21784ff0c0e 0x126c0a68005099a 0x7c42f940598ca6 0x16e464340d78c22)) (q (w 0x19ac0bf805f014e 0xed41de80d702ba 0x127c0d3836f08c2 0x17e266842f09fe) (w 0x31141e0807d02fd 0x119c14c89650812 0x1640f981a700be 0x181c05880030256))))))) (q (q (q (q (q (q (w 0x127c21784ff12c6 0x126c0a68005099a 0x6bc3c440598ca6 0x90202fc7970f1a) (w 0x1e7c089873d03aa 0x35e4728863121e 0x1f8444883970f2d 0x7e436186f10bf6)) (q (w 0x6bc449412b83aa 0x1e0a0b6c8fd0fc6 0x1b4095405f80be 0x17c339816d0ec6) (w 0x1640ce827b01ae 0x14ac05880030a02 0x13fc24f89630c0e 0x53400284cd085e))) (q (q (w 0x38c15b849b0ca6 0x10bc00c4059856a 0x17e245815c8033 0x802058c9d51691) (w 0x11c206bc155028a 0x1a9409e80610a9e 0x38e53987350dea 0x422095c4551625)) (q (w 0x24f4512410981b6 0x1f220a2c1091176 0x255c44c414d8846 0x11542d1800482ab) (w 0x20c20aec49b0922 0x574438896312ee 0x57624e84910936 0x5b631f834d0c8d)))) (q (q (q (w 0x67630784d30c7d 0x69e08b84b71329 0x80624d849116cd 0x52e03f81230295) (w 0x220a15cc2e718b5 0x1522161c8e713ee 0x2d4c16142c78c02 0xb5e0dd89f885ab)) (q (w 0xb66255841509e1 0x23a03bc0771119 0x23e3dd85f909ce 0x191441c858b1155) (w 0x23c46d86590bc2 0x180c3b486e50f16 0x19642f1852b0f76 0x1cd43528504811f))) (q (q (w 0x2ee426b84f11002 0x1054224843d0f26 0x266416c42e38956 0xb8c463850d0ece) (w 0x110441c42d998e2 0xb6632282d911b6 0xcbc01e82c70f1d 0x1eec32c82d9061e)) (q (w 0x2e4c14442d990ae 0x20ac0b782c711be 0xb64047416f90ae 0x722047c7bb02de) (w 0x1f743c9879d00da 0x17e407381930f6a 0x1a9436389d508a6 0x1d7c01e810f020e))))) (q (q (q (q (w 0x7543018ac90ed2 0x169c2d788df058e 0x215c0b7808f0b2a 0x1964452882b00ee) (w 0xb543dd88e5111a 0x1dc15988e680ef 0x2d4c4734077911a 0x39e1f284a8811f)) (q (w 0x5be0ea811704a5 0x32e20c9c43316a1 0x6ec2f941c9933a 0xa2626f8bc08377) (w 0x872159c07d0e8d 0x64a163c6210bb6 0x2e8c09b419380fa 0x1ea16cc11303aa))) (q (q (w 0x1ee33d8a2501b6 0xa4a171c2dd1629 0xacc05f8177010e 0x1d141f882310146) (w 0x1e2416e82e704ba 0x346c1a183450806 0x9641878257190a 0xc40b8cbb189a)) (q (w 0x10c4328151109e 0xb9c4b842578b82 0xd5c4348343182e 0x213c001885d04ae) (w 0x95e021886502a2 0x2e22067c597019d 0x11cc356837f0702 0x45c6a7896f0efe)))) (q (q (q (w 0x13ac2c842598632 0x21a462687450596 0x994368869704b2 0xb7417082eb04ea) (w 0x1fd425b893318ea 0x213c001885d10be 0x1704021886502a2 0xa4e32b8c3484b3)) (q (w 0x75e0eb81cb03c1 0x24e12a80931761 0x12159c5c91b11 0xb2e2518be9092a) (w 0x26ac4328455183a 0xb9626d8d8885bb 0x6b405f42f198da 0xb402a813b0dea))) (q (q (w 0x186443183610066 0x14ac434810101c6 0x1ba40f988590fa6 0x1274253860702be) (w 0x44409a812500a6 0x33844b581050242 0x1441728c6f08f6 0x217c16e885505e2)) (q (w 0x544427800310a2 0x18544d5886508aa 0x71c441812880a7 0x2bd43e98c470012) (w 0x54442784a712ba 0x125402987f508aa 0x1f4a02ac9ab10ca 0x213c0778251038e)))))) (q (q (q (q (q (w 0x1544d5886502a2 0x263202ac0530fea 0x38e43482b30ad2 0xc24e885900aa) (w 0x169202ac9ab10ca 0x205c02480ef892a 0x1b1442d40498946 0x12443484bb0223)) (q (w 0x574431885901fa 0xc42e8055183a 0x26ac4328151109e 0x44202ac0530fea) (w 0x124431886901fa 0x213c001885d183a 0x12ac02987f502a2 0x26ac432805518de))) (q (q (w 0x297c59d404988aa 0x115402a8c6f0956 0x213c02987f5063e 0x14e4d5886502a2) (w 0x38c029849d10b1 0x26ac43280030092 0x45c15c404993c2 0x2c042e340538632)) (q (w 0x304c35c87550af2 0x44c33286f10e8a 0x32140f9825703f6 0xc3c0a8885110be) (w 0x16b44318595189a 0x14ac65d88171b12 0x26ac43289e1131a 0x216402488570266)))) (q (q (q (w 0x84412c40558292 0x12442b80550fea 0x32ec6c485ad10c6 0x21940a4885913c2) (w 0x34c0c240559356 0x362420886090006 0x3134198898b1976 0x34e4d5886513c2)) (q (w 0x6543c4837b1a31 0x1fd4378875501a6 0xae40298343020a 0x1543d7898b05ce) (w 0x12442b898d0a56 0xc3c0a8884f02c2 0x16b44318595189a 0x21644f08cbb1b12))) (q (q (w 0x1564d588650292 0x218a069cc1d0145 0xc42e80d3019e 0x21944f0804910ae) (w 0x216402489f51356 0x15602a88690292 0x36c2071c0d310c5 0x220a02ac9e100aa)) (q (w 0x1bd43e9834305ce 0x2cf43d7877f094e 0xc42e831b182e 0x12442b8151109e) (w 0x26ac43280550956 0x2bb207ec49d10b2 0x1a0433a83c90afa 0x304c00e813d0cde))))) (q (q (q (q (w 0x44c680869d0212 0x220c25387af0fa6 0x544427885110be 0x154255804910ae) (w 0x216c29683a30b82 0x127442c800310ba 0x1fd200ec9ab10ca 0x128c3e9816300a6)) (q (w 0x215c0a8884f094e 0x1544d588650092 0x28c07e8869003a 0x215c071804910ae) (w 0x27844d588650092 0x12638f86d6803b 0x18da029c0030985 0x41c45340098012))) (q (q (w 0x38e089887480ab 0xe4207ecd051371 0x22446e410980e2 0x1a457b875c8223) (w 0x266409f81390432 0x7f400e41298d46 0x1eec088801c826b 0x1eea09dc6010586)) (q (w 0x44630082c30222 0x4ee24e813b11b5 0x4ea0a4c7750c59 0x250209dc9f700c6) (w 0x1143ed4151809a 0x9545d78156808b 0xc5bd41638d3e 0x8460ea8a84835b)))) (q (q (q (w 0x94625184950025 0xafc13083691a09 0x96608b89ee84af 0x1b4a077c4a301dd) (w 0xd0c1a3831504ce 0x237a159c24319f6 0x17d414f42b98006 0xb962c0875e85bb)) (q (w 0x72178c46913c5 0x136400242f393c6 0x307442142f589a6 0x211c60e8af285f3) (w 0x261c421817f15fa 0x2243a542fb86b2 0x1c2c0c38469093a 0x15ac17c80a2830f))) (q (q (w 0x740c3817f0e4a 0x7f442141878e26 0x7f6389817f130e 0x28c0444187830e) (w 0x1d2c00e870b0746 0x17e44f14089893a 0x22445f88bd0086 0x7424e874b036a)) (q (w 0x274c15f870e8113 0x1c4c0fe80890f5a 0x365c1024089830e 0x28e044835d05f6) (w 0x1ddc0bf806301a5 0xf5c1e687130086 0x40a069c08907a2 0x34a081c467094e)))))))) (q (q (q (q (q (q (w 0x40c17940d39b2e 0x40e32e86070ac6 0x4144cc8ad308fd 0x61e3018ba10ece) (w 0x16c255841513fd 0x1c3441484b1077e 0x14ac297854717d6 0x186406c870b030e)) (q (w 0xf341eb83d106b6 0x28c3998103117a 0x1d2c0bf808906ba 0x1c9438982fb093a) (w 0x111400c408981a6 0x28e13082328033 0x31ca069c64f0559 0xc670410389b6))) (q (q (w 0x6d60c882ce830f 0x357a0fec00318fd 0x2c01342338ade 0x3b600a80ec804f) (w 0x35a156c0030eb1 0x2c04940d78322 0xb3e30080588127 0x2d2163c623058d)) (q (w 0xb0400e40b58382 0xb062b1801c8383 0x72140c2810039 0x156400e42f38aca) (w 0xbee2af801c85f3 0x7215ec2bd0039 0x9e400e41e783ce 0x236046801c84f3)))) (q (q (q (w 0x72042c0850039 0x77c00e40818102 0x7be0f7801c83bf 0x79200ec0630039) (w 0x7a40f1406383d2 0x7360f481cc83c7 0xb120f2c1e90515 0x7a42b4428b83d2)) (q (w 0xbf60f48566858b 0x2220f4c1e903e5 0xd6c290408995fa 0xd7c0bf85a71066) (w 0x7ce0bf82f90e2a 0x3ee2f580fb03ad 0x75e48d80031215 0x22fc44e8c1d1115))) (q (q (w 0xafc44942f982aa 0x182a182c0030f82 0x26c463a4307894e 0xc2e18c827119be) (w 0x22207fc00701fd 0x3600b8013001a 0x5e463804312f9 0x11e06280470181)) (q (w 0x12060c0430f95 0x46c044430d8922 0xb140e0411b823e 0x18fa08fc0030c0e) (w 0x137409081fd0ffa 0xc866bc88b2863f 0x16fc07583110169 0xba05ac2a51736))))) (q (q (q (q (w 0x1440c5402f86ea 0x9c405c418b88fe 0x161c0f482c08657 0xcc622a8b24865b) (w 0xc22a815106c5 0xb601686d482a3 0x2ed447b84690391 0x17442ec86408393)) (q (w 0xc3c5e08a0c866b 0x99c56582a4867b 0x8741f281828683 0x60e304858b07da) (w 0x3210ec32f0f61 0x30e21a4c4a10926 0x7921a6c4c9109a 0x31a448941e5849a))) (q (q (w 0xa14628830c849b 0xd5621a800c861b 0x81c1abc49b0019 0x12441ab42078646) (w 0x133c0064357940e 0x124400c43598922 0x1314006435b89fe 0xd6e24d835b099a)) (q (w 0x236a0b2c165119d 0x35a41e4435d8392 0xd8e617800c86bf 0x30c04d80a70009) (w 0x143c0064047808e 0x22204dc6570526 0x2e00a800b0022 0x1ef2008c4d30019)))) (q (q (q (w 0x674006401586ba 0x29e2e4864b0306 0x64404c82810189 0x2a413c825a8187) (w 0x2a62da81df0666 0x6763668af708e1 0x77e23f83750161 0x29dc146425b820a)) (q (w 0x180c3b486e50556 0x13443d9427983aa 0x96c13c428d8f82 0x135c006425b8a7a) (w 0x135c0ac80d684f3 0x2c0466e844a82b3 0x42199c41b0842 0x192c5bf85c90306))) (q (q (w 0x60e32683488023 0xa4c321860f0019 0x1efa1a4c4c90cae 0xd8a1aec89104c2) (w 0x1072049c0930106 0xc3c61d43638966 0x4144da43658b2a 0xdb62fc81ee86d3)) (q (w 0x128c17a80ef18d9 0x49c64442f58046 0xdce21283f8824f 0x14d41fc437b8f8e) (w 0xe9c5468bc686fb 0xdf4285838186ea 0x182418786470b2a 0x243c3af89d50d4a)))))) (q (q (q (q (q (w 0xdf629a86030ed2 0x83a037c06f069d 0x1bc5c183ad06a6 0x414087848106ea) (w 0xd140248b07054e 0x243c1be8b270dae 0x4bc22a837b06e6 0x1bd430086710bf2)) (q (w 0x1d7c4ea87690dca 0x1d540b287671506 0x14d41b686030eca 0xfe420d83828093) (w 0x129c3ed86b10df6 0xc3c18b86470b2a 0x18243af89d508d2 0x1d943aa816511a6))) (q (q (w 0x83e30187690dea 0x1be21a7c5c30a15 0x166440640498092 0x16643dc437d8f8e) (w 0x13c41be842517da 0x189c02484ab09ba 0x1d9c4cc87690dca 0x12629a836d0c06)) (q (w 0x129c111819d0fbd 0xc4418b86470b2a 0x23d44788609061e 0x1ac46be419d89ba) (w 0x2c9c1a2867f04ca 0xebc0308069033a 0x1a9437286f508aa 0x23c43b287550ed2)))) (q (q (q (w 0x11c20cec4dd11ea 0xce428887df0542 0xc5c3238595094e 0x23d44788609061e) (w 0xd3c1a2422389ba 0x1a940ce83810446 0x137447a875f13aa 0x1bd437285991006)) (q (w 0x1ef40cec6030ed2 0x4bc02488ef1192 0x1804338853506da 0x2264539888a8093) (w 0x180c3b38999111e 0x12629a80490447 0xdb43e3853506e5 0x229c5838d4c8543))) (q (q (w 0x2c9c36b83450672 0x129c18785950fd2 0x1b9437a8aef1496 0x1d7c4ea87690d4a) (w 0xdf426e86ab0c06 0x4bc15082df121e 0x5943b486e50092 0xdb430187650eaa)) (q (w 0x315c5e341658a6a 0xa6c525820f0812 0x1b942cc8bed119a 0x189c29a86030ed2) (w 0x1240b287b912fa 0x67465c404986da 0x1ef446488ef025e 0x88c024853506da))))) (w 0x498a6a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2040039),(2,131956026753228),(4,86871620378757),(5,163),(6,14631420108),(7,10537312308),(8,77078356138419627368923188),(9,119860593524871),(10,123159664394264),(11,117661166936136),(12,123709689569481),(13,2576165633193640807843323885977625),(14,16710533160),(16,56831149707677812535844777336183652368),(17,1966243),(19,72845455315073572302602373),(20,1121506265894813760),(22,14429528197),(23,14429184071),(28,154488967798801),(29,2535563673064448460008581669003281),(30,117658347577367),(31,136902150684724),(33,16979533911),(34,900805695502098460),(35,4868318109604165922084120947654791),(36,5172608729671532678208584015618088),(37,1148557009911275583),(39,7896071240446439505981),(40,126457260597391),(41,1121520016971981000),(42,1002816059322052934992117555206),(43,77078356174462170498187452),(44,77077876451008417751007352),(47,102265185861787),(49,126455515504681),(50,314473343895708103675260149785),(55,18610672720312785016853357644136726537),(58,8560329695528098078856),(59,1148535560240545856),(61,1042469140390452431277776936985),(64,110510113611816),(66,79723788017704),(68,9798992004),(70,110510650499112),(71,16644751446),(72,136904298168416),(73,347128061674731350176105489395230287372340),(77,9408924968810817503391),(79,515044717463179285298995593348),(80,1135044010396155976),(81,869264005636980760),(83,77078356138432273430364212),(84,9408879905323732836392),(86,154489907060758),(87,171150531211984904),(88,1860043827621445673),(89,16980508878),(90,51513588709714660182604869862009675814),(91,11806479219254303727645),(92,3800322047248028737558),(94,4685909895568496771103),(96,684615321202122776),(97,62870525909568882736169000),(99,69825498636313),(100,19949194611138482535448580),(102,945869184868524180),(103,572019281996030046),(104,572017632325394457),(105,1148557009039663156),(106,21103786607845173868458687461906096153),(107,5172564143275981133106339327909940),(110,7933045816477029875777),(113,4685936913317500559385),(114,64983932236874668958883865),(115,1135030266031120540),(116,968358592548855860),(117,10920981455023158665252),(118,631416521322206814367086944308),(119,1139528916715233442),(120,10000425012),(121,35738289143846),(123,68723839295510),(124,10268876852),(125,1130498624762978356),(126,136349710721144),(127,8560325195776761331845),(128,10000310324),(129,118211392823431),(132,31434764827383183528214545),(134,29319661219451688064376857),(136,1121513961469689897),(141,87421443301508),(143,1153058409912271001),(147,8191322758109539328135),(148,1062190941012775673266629189652),(149,140202162643145),(151,67),(152,572013781887451177),(154,139104932995112),(157,139104932773974),(160,16107815069),(162,8052730667180552387098780100698137),(164,38387564232380474274218046),(165,7933005263191407755399),(166,16644243480),(167,1004350549216436249),(168,9187446932589075677321),(169,140202833797270),(170,131948912115776),(171,77075441242078467832651828),(172,631415614701629079690111230004),(174,15101255881),(175,9445881522746920943823),(177,42374030941390697243467870422810296372),(181,77076658808251026444042385),(182,9408965508355497402529),(183,31133049881313590571769887),(184,21542453270),(185,968387732828315801),(186,968384431473983516),(187,103365100068916),(188,631425893781112969950113636374),(191,131951194325124),(193,140204713058529),(195,1121518367436030152),(196,999917328065093779),(197,569519521387264314457717989526),(198,1148550410023739551),(201,932355636938809479),(204,77380661380299578292846751),(210,4464440867097980248089),(211,31133566534276588088115231),(212,1585320400987480137),(214,16711131238),(215,4612194980714980384797),(216,170982581846081),(217,4685981958111276376095),(218,7564070381167729320071),(219,487302628465918862921066335602695125450796),(220,1148544363515273416),(221,1126024165750628404),(222,8376897640729629046573416151564292),(223,16912310325),(224,16711360552),(225,463918595274252319),(226,38387564200849228427501593),(227,4685909879623765975069),(228,123155570753623),(229,95118829854772),(230,94569074032681),(233,96725429056282854917644313),(235,8053940326),(237,56629747982343),(238,563005483120959529),(239,124829782197935579566235689),(240,846774597487591476),(241,95668719894569),(242,7084346956006177234985),(243,12952436776),(244,105563317248041),(245,6490633536406537321315891968909318),(246,1441187617906696221),(247,10268082216),(248,12550823988),(249,8523053361275547402280),(250,17047494782),(253,139100905906228),(254,77380661420850671200747726),(255,436893145997950996),(256,123708884123712),(257,235851754430495),(258,115461875507252),(259,9445881516150925041854),(261,4685981958111746334761),(264,257522660963022026932721360904),(265,118210654576692),(266,89464348029149190027550728),(267,69825297104918),(268,193520556679241),(269,102266259734690),(270,9408924972110560370847),(271,11807303351597028188180),(273,72543814219048259072884800),(274,436900846740226073),(275,118210989957172),(276,968361341596360756),(277,1148557009375043636),(279,77078356138419625489850420),(281,38085258954455229361668140),(283,9298239962829271081001),(284,170432825532463),(286,207265525932105),(288,31433842382079911780335633),(289,1441221704109383721),(290,111230362964086602284671041),(291,176480139853889),(293,13422977076),(294,76170812696489731849265177),(296,16980230279),(297,292768063861080086),(298,631422264347052794260856381492),(299,1581209),(300,227054989918239),(301,1022615550695096493854237188137),(303,16912252981),(304,12953264180),(305,28253339670),(308,2064437),(309,1441220604597739537),(315,9408924968810615922841),(316,1148540514352070815),(317,9408960997607634886801),(318,9408924975956904779938),(319,1085469776657268881),(320,97318390079528),(321,1144051203005808664),(322,896305396288897076),(324,9408911459111648346271),(325,136352327991337),(326,767592344675797905604899700758),(327,633902378470167539337678536756),(328,9334737104521325355032),(329,1148550411231813822),(330,72541157491527148764471325),(331,111225344864155832655675433),(332,13154541620),(334,138548733771828),(335,138546787024920),(337,292754868580589576),(342,631421964366411451708906930366),(343,136354542354552),(344,10604224542),(345,123624471543818438381576233),(346,15100510328),(347,16644841592),(348,136903559790678),(349,65974992961560),(350,16711688232),(352,136905372803112),(353,117658012811350),(354,1080992019110232105),(355,626470506219260313242596294708),(356,170428396429334),(357,9335133483419196530847),(359,77078208559968936361394324),(361,436896996771749913),(362,14362550358),(363,5866771763054439981108),(364,257522661221163838029508542472),(365,1035937873579024425),(366,138546585698328),(369,1441255792191217705),(370,1697926886091186238),(376,968327249688600601),(377,136904835670056),(378,1148557009308278985),(379,139654889193525),(380,1121464484452958272),(381,128108608430120),(382,1117024664621465641),(383,89464347903039054343880729),(384,139101174472756),(385,572019281995767849),(386,136896043286552),(387,136349978919013),(388,31133049917337438513209366),(389,508963387104108575),(390,594279228682896216736186548276),(393,21542740062),(399,633902378359608698476055224473),(400,136904231624800),(401,1148550411634614491),(403,170982581739551),(404,1148524020670759074),(405,4169428067158266814486),(406,9335174030108285665333),(408,1035946125218201734),(409,31240857634348440055852013311651984294608388538372),(410,9408965510005503017137),(411,138555177042016),(414,77077802691065266488008767),(416,122112945239820544485171238),(420,9408924968811555815614),(422,77077507516134644034158792),(424,1085494517682479270),(425,2150098845719558013830939430526982),(426,1085491219885859020),(427,1153054010859249824),(428,123710025072799),(429,1153061707440529568),(430,54979876782104),(431,2292174755704676234238833057022001),(433,1585320400987480081),(434,9445881507349999247423),(435,99136086627477144262221829),(436,20805312663),(441,544997684298915913),(443,436896997912944662),(445,72541157532068894212694040),(446,11438062276482110980161),(448,84632998695711224275460121),(450,99135754459968181027012613),(451,193520556679185),(462,963883583378350214),(463,14647043593583743614985),(471,7647018130941633363885791708913672),(484,15053020595190753755202),(488,932334193106534532),(496,62870046294216368882516103),(497,16711131160),(499,4868332964281059952614886513688712),(500,4464580488032613113881),(501,17047715966),(504,16108069005),(506,13577312604388730724400),(507,206716307120229),(515,1121528814003601461),(523,1585320401457242185),(524,122113314206249757130080309),(529,10201538584),(534,69825498578975),(550,226506979418185),(552,1080987069898621072),(553,1612349146651205673),(559,1139534965237276850),(565,1153061707843297487),(568,435607954930828453739312696836582212288518),(578,1139528366354800704),(582,1148548761762881695),(588,8781690626611434561671),(600,127008492937417),(607,1261055726500126728),(625,86871619854359),(626,120410952949913),(628,1585329197751713865),(629,105565935476894),(640,1884387),(641,136349643104280),(644,53332152950815),(646,206716306792489),(647,1153061707037786271),(651,13614165527149926465544),(654,3578997148810605830161),(658,4685968447862754230313),(666,1080990367828877417),(669,126457259958377),(682,572019281391788073),(696,968387732626989209),(697,262474118076930293647676858374),(698,136353803968598),(703,279807395833728110513388732462),(708,14906410425567597305885),(713,138554371571884),(716,170428664635417),(717,1612350795985772591),(720,623991300413729154540505931863),(722,8043748802220925706402),(724,1085494518957596873),(731,118211594543127),(733,4612194984563271082013),(735,170431215050799),(738,7379269648765816537155),(740,1148557009375387855),(741,7674561691126296838279),(743,636374026570292702559656312968),(747,8523620383),(750,31133566412667301373550600),(773,138555109081189),(777,2398346971949840908308),(780,14430011540),(788,16710631448),(789,9408974517204690936015),(792,9408879922918737567889),(793,210015244632129),(810,9408965514402811355326),(818,176477454934023),(821,84672462872628),(823,153933305790469),(827,62569327548896197049720968),(828,76775054691294902970728598),(829,3449113),(830,631424987086797864001720606854),(831,1823994134176776196),(834,138552827101237),(836,3837386685926659637273),(837,22065294554938933353062422),(838,3547445),(839,1261048030589820950),(840,1261048029516038151),(841,14130701413602044862537),(844,193520556646417),(846,468430991934038023),(847,72845455265533977341075592),(849,3514649),(850,3547417),(851,3547421),(852,140204444623080),(853,138554572218480),(854,3547423),(857,279807698175895001061485166640),(858,69825498456095),(863,3568500366793346710363913094988347182801936390),(865,3481897),(866,314470925933374897526839713823),(867,3547433),(868,1860056472676524126),(869,6490650879657268016648745269075997),(870,1783483730447679532),(871,4685909891719199268881),(876,1044949476249747589),(878,131949516423255),(879,138553499181212),(882,3547447),(883,139654956302364),(890,3547457),(892,13422764104),(894,14942340130748496445506),(898,109961096093828),(899,1040455223410835663),(907,136355548889175),(908,9408979020804250935458),(909,562985691710398502),(910,548888),(912,72845418304491284816035976),(913,13208332683068834390057),(915,175930383802428),(920,138551350526005),(923,29319661214948087363190792),(924,1157562001888510005),(925,3449191),(927,7139670653093377691281150787502084),(930,1148557009912430780),(932,53332421566534),(935,9445881516150522241184),(937,14942159953224739758086),(938,3481969),(939,9445818456959444705440),(941,76774168810668620150808601),(942,119696643221691613122756674),(945,1080969473349263401),(950,4422080338314117699579800034803847),(953,109959283810345),(957,197370860912705),(963,9408979025202968649887),(994,3568541228425153693567262598868319842064343062),(1000,33854018585804027250196524),(1002,468430990793490473),(1004,1135044003616849944),(1011,1697914241036107814),(1016,139104932921569),(1017,20892398829576),(1029,15435874357),(1036,572010484829003801),(1038,923348437818704008),(1042,47831306149908),(1048,136354543026296),(1050,623994625845537117522585813128),(1053,193521630584909),(1055,138553900974133),(1056,9150490359409638965264),(1060,900803498021822473),(1062,1148541614467727495),(1072,2150116177182228783602249391816713),(1079,991319),(1080,136905372737737),(1083,1441221707330756625),(1085,3210062267335139647513),(1086,1139528366891671624),(1088,12885925952),(1089,16711360564),(1091,140754200436937),(1092,138554572144693),(1105,131954818097257),(1107,1002816059322052934992117514246),(1109,2064505),(1110,16107151472),(1111,900806791725064255),(1113,16711688244),(1114,999917328669024391),(1115,968389381894381703),(1116,9445881515601102069975),(1119,136902150586440),(1121,138551887462453),(1122,1396151621163147289),(1128,58492522465415955934092620724578033693),(1136,2576128492272046993798199070875652),(1137,463918595274252310),(1145,9445881521099398504638),(1158,138555177050165),(1166,391848905870376985),(1168,4685981958111478079561),(1177,175926223011871),(1178,69825498177561),(1179,1148557009174143198),(1180,13023869716791220813832),(1181,2892057),(1184,14430027926),(1185,3468379737509561810952),(1186,3579060201952221798408),(1188,1148536116574019782),(1189,3383639),(1190,16644964464),(1191,3383607),(1192,2547993),(1193,279244069295800328),(1194,34086538362900),(1197,1080932088410931287),(1198,981900181313749140),(1200,1720444884228038718),(1202,1153061708313116883),(1203,154487222747161),(1204,423386197285642265),(1209,1148536116573626521),(1210,3383679),(1214,138551887863880),(1215,10469974044),(1216,119687567288493311217205314),(1220,633901773896662832674883518516),(1222,140204713124072),(1224,64987179143083960426365063),(1225,1157494381789249600),(1227,14362320982),(1228,3514721),(1231,34155880939179279103795225),(1233,139102583201892),(1236,999917328266420359),(1238,210015244501057),(1239,138555176222816),(1241,138555175993397),(1242,20805312534),(1243,69517404073944176476626992),(1245,262470492037476332793191841836),(1246,34156213174255431560069158),(1247,136899398729752),(1248,7933005284632488460420),(1250,16912449589),(1255,16711950460),(1256,1445725306757038142),(1258,3383655),(1260,138554572144741),(1261,1445725306958438462),(1262,176479200354377),(1263,594280739471172763566899650624),(1265,436896446344929305),(1267,1261055727976554521),(1268,13422796872),(1269,16913072200),(1270,15033409632),(1271,27716272150),(1272,13422362677),(1280,138549068734494),(1281,111225787599531549271793705),(1284,7416307274094698725521),(1287,138548666081304),(1288,14899929238),(1289,10201571352),(1293,21542740048),(1297,170432825663526),(1299,69823350931494),(1300,77380661366797577248817318),(1304,436893148682633264),(1306,9408956494009484279928),(1307,53332622893126),(1311,12885426229),(1313,3449161),(1315,3837359660480806305800),(1319,3137847),(1320,69825297104934),(1321,3837386685926659661849),(1323,3449129),(1325,572013784035156041),(1326,175930383802416),(1332,89464680070542517336350758),(1333,69825297129510),(1337,193521630584905),(1341,16107118704),(1343,1148555905367113890),(1345,3514697),(1349,1396163717603049503),(1355,31433842382079911780335624),(1360,99136086640987943144570948),(1365,4169450606599229538352),(1366,1157562001888608356),(1367,1157565308677881968),(1373,71939277553794800009076881),(1381,1819512527936544812),(1383,9298194926832661831741),(1384,1148548761561579679),(1387,153934379556871),(1394,10603634718),(1402,115462143901828),(1403,1787965337627713540),(1408,123314603042287727034376258),(1409,12885893184),(1412,16644022392),(1418,1441214007528095785),(1423,16913465464),(1424,138551887700040),(1425,572008834085142576),(1427,170428463259667),(1429,136347026006057),(1430,193522570109019),(1431,9445872513900076302508),(1432,9150589481488032718968),(1434,17046683769),(1438,14093884491596093440062),(1439,4169459613798484279344),(1440,210015244132399),(1441,138551350829120),(1442,136352327082009),(1444,1612345848116068393),(1445,62871559003799854209179781),(1447,1117020816129196073),(1449,14362288214),(1450,139104864895004),(1451,77380661434360918045065336),(1453,139104865599608),(1454,9408979024651467956344),(1455,28991823952),(1456,74961333861926786544353400),(1457,8191322758106250936466),(1460,14906410421716554948637),(1461,16913006656),(1464,139654620758117),(1469,15436062822),(1470,17046683773),(1472,170427591024662),(1473,544992731194359816),(1477,210015244607582),(1483,1035951066040311847),(1485,170430141087763),(1492,1720444883154100286),(1493,9298167939327006572692),(1502,154485544763414),(1503,69825498693697),(1505,176475978588182),(1508,4685896368825488072733),(1509,292768063861022742),(1514,27716468758),(1515,28790497360),(1516,136349643218968),(1521,16913465468),(1526,8228216240753963761694),(1529,122408425186410819356295234),(1533,193529012559952),(1539,227057674493974),(1540,8892375589155761168519),(1543,227054990180374),(1545,53332421566486),(1547,4685936918815998222361),(1550,139104932995273),(1554,1080990367828746281),(1557,9408884439714182586569),(1558,9445881521099398504670),(1559,72845344589573134576918664),(1560,140202162249881),(1563,193520556761119),(1565,9445881514501254660255),(1570,936859236700397701),(1571,118211594543254),(1572,140204444623049),(1573,423386198426787871),(1574,1148557009912316094),(1576,14094540948),(1578,436900845264011312),(1580,1148544913002610895),(1581,35738289143830),(1584,140204444549345),(1585,572013783833649193),(1588,463918595274252313),(1590,14899929286),(1594,175926222913567),(1596,206716307120201),(1602,1148522919883980959),(1606,1589827299619561545),(1615,227054990114841),(1616,139104327958556),(1618,10469416988),(1623,9408965504507206557855),(1626,15033376864),(1627,16644833376),(1628,138553498476640),(1629,1148557009912447198),(1632,292768064666468374),(1637,35738154688534),(1638,1071983720074371111),(1642,77380661380295180246335647),(1647,170431215026217),(1649,309519165997544756919495245870),(1654,153937466564628),(1655,175926222905385),(1662,1860043277261791305),(1664,4169428084752130891798),(1666,16643981365),(1667,9408965514402811355295),(1671,9335174030108284944436),(1674,10604191774),(1677,1441214007528112145),(1682,1261055726500126740),(1685,1153061709319626942),(1686,1261055727171215377),(1689,1085495618804056136),(1690,38387195238940657974779945),(1691,62569327476838052316414088),(1701,77380144830929271837294767),(1702,14905446628856040898589),(1705,8560226109437932413063),(1718,274853518764904977228000968708),(1724,15033172021),(1725,16979329077),(1728,17046683701),(1730,16107044917),(1731,139101643276316),(1737,544975689837912084),(1747,1860056471602651158),(1748,1441187619047596049),(1753,154488967798857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742999 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27040bf80810781 0x89c14c814101ce 0x16002836b0046 0xbd433888b90bf2) (w 0x8e30080490256 0x1724024c4950019 0xe041c240818946 0x4f45c183af0192)) (q (w 0x2a0c3b486a508aa 0x17e416e40c98ece 0x31b4204893701cf 0x50622a8023069a) (w 0x17e40b2c5f50145 0x11c20a0c6270282 0x247c3f687e703b2 0x1bd4097889d1226))) (q (q (w 0x1842fa87690d4a 0xd8424f8105075a 0x180c3b38a830c32 0xa14355897d0a6a) (w 0xdd420489370bf2 0x54c1a6884d18da 0x2c0a084550046 0x5062fc81e68047)) (q (w 0x14040dd40238046 0x89c00289c10c1e 0x4ac17a84790bf2 0x2c22a802302ba) (w 0x115462c80b2800b 0x17e405982dc8047 0xab41b4848082ff 0x1da42d983950dca)))) (q (q (q (w 0x1422a860302fe 0x5962fc862702ca 0x5fe37285991005 0x1b941b985990ffd) (w 0x594301876902fe 0x4cc1be80050962 0x59430187690dca 0x12c41b9897c82cb)) (q (w 0x1afc238417f800a 0x1aac0bf8cb8833b 0xa0405d417f8166 0x7cc2288085012a) (w 0x60464281250826 0x16cc313812702fa 0x59400583950902 0x12c40bf85b3055a))) (q (q (w 0x12c41118455000a 0xc32042c141000a 0x11544268c6d0e0e 0x228c04240bb8016) (w 0x1425885f90176 0x1404088aa800b 0x2a8412d890e800b 0x31b4109837506c2)) (q (w 0x1d9c541875f0aa6 0x18241bd80050a1a 0x142a985f9053e 0x2141788004810b) (w 0x8c14f40858bf2 0x7ac06440bb8bf2 0x1bd42a98d9315ae 0x1cc28687690d4a))))) (q (q (q (q (w 0x2d1405d40c9800a 0x2163008005010a 0xa7c48f80c91139 0x4bc2fc80850102) (w 0x233408280b8810b 0x30c401188af08f6 0x204469827108aa 0x8c4f187b88047)) (q (w 0x11a404288d71116 0x1432011c5f9000a 0x278c14f4081847a 0x8c4f180a2810b) (w 0x17e4002862708d2 0x11e407780848047 0x1422a84690046 0x32d42fa800b0bf2))) (q (q (w 0xd840d282dc8047 0xa1424e83750c32 0x1154636884d0bf2 0x25f400580050046) (w 0x16011849d02ba 0x134c011c4a30019 0x16455800509b2 0x3142042c19f185d)) (q (w 0x3205dc45501f2 0x15bc31940c98872 0x1bd4346821e824b 0x5065de8138824f) (w 0x2f20b2c23f0fa1 0xb0430340bd8976 0x6060858cca82ff 0xc6c4ed419f85ce)))) (q (q (q (w 0x14b448241a58e4e 0x91c39341bb9222 0x135400641eb85ce 0x83e001880a83e7) (w 0x101c303421f9a0a 0x8f612480628447 0xb8a11fc2c50c0d 0x165c0a442478dea)) (q (w 0x92649a88068293 0x96e1cf8af70279 0x28fa0d9c4bb0365 0x166c0db4281857e) (w 0xa1621089ba836f 0xa6625284970019 0x1a433f8acb0831 0x49c09f8691020e))) (q (q (w 0x1a9437a842503fe 0x2182034ca730e6a 0x4fc11d82cd0196 0x74c0b3834703fe) (w 0x32e17380e10686 0xca2083c5c916b5 0x2c10d41278016 0x59e0058a7e827f)) (q (w 0x8ba0e9c00b07a1 0x2c13e421b8016 0x8ee0058988845f 0x95213ec00b0b49) (w 0x2c0ab42558016 0xa6e005871882af 0x9fa150c00b1909 0x2c0cc427f8016)))))) (q (q (q (q (q (w 0x35e00580d68333 0x2702156c00b058d 0x2c0b142c18016 0xb1e0058cd482c7) (w 0x29a077c00b01dd 0x2c0ac40a78016 0x2e005801082b3 0x165c0ea8517052d)) (q (w 0x57c05940118aa2 0xb9c0d2415f88aa 0xc941938cde834b 0x1c41398010859b) (w 0x75418c871a8023 0xb76020857284e7 0x341216fc003107d 0x129c3f142e3857a))) (q (q (w 0x22c437a80cb05e3 0x1a3435384250d4a 0x242c4878a730e6a 0xc44982df0006) (w 0x41462380b28197 0xc3622a842503fe 0x4bc3eb80d50fdd 0xc6c0a44325894e)) (q (w 0x5262b68923112a 0x52418680e10649 0x341406584250a6e 0x1cc2186cd8505c6) (w 0x14dc0a485c501aa 0xc346c283eb084a 0x32e1718d050196 0x1f0425381a50f4d)))) (q (q (q (w 0x1ecc68280030f8e 0x283c06587cd05c6 0x19240af40cb8196 0x5260658d0501ab) (w 0x2522034c12f00d1 0x23f20afcaa106ea 0x57a186c5370a86 0x364233895d06c2)) (q (w 0x1cb452181bf00d2 0x6e422a8b6b14e6 0x34141718003061a 0x52444481490196) (w 0x1a40a48a0e80d3 0x32e08181d280d3 0x36140018c2501c9 0x181c33081e881cb))) (q (q (w 0x3945078003058a 0x361a034cd0500d2 0x234c00188cd034a 0x1a468282bd1116) (w 0x39603488d913d6 0x341407280d51185 0x267c6c340d580d2 0x232c30386611116)) (q (w 0x35400187b9058a 0x230c03488d31a0a 0x26cc6bd806980d2 0x704034cd0500d2) (w 0x1441f340d59a0a 0xa5c12e81511282 0x12ac26d86c90ea2 0x1e3409081950316))))) (q (q (q (q (w 0x149400887f9061e 0x224c2cb8c250366 0xafc44f82bf0006 0x1461818d808023) (w 0x4600880e5841e 0x23bc447830311f5 0x4600182bf0022 0x354008849d1219)) (q (w 0x1c9a008cd0500d2 0x1bac650814985ce 0x7544948a23129e 0x2264001890f0bfa) (w 0x1a4008892b057e 0x47a008c0d51a0a 0xafc398811f8c92 0x30c41858a0082a3))) (q (q (w 0x5460a8811f05be 0x243c1398c311019 0x2264001811f1252 0x1a40088151057e) (w 0x2362008c0d51a0a 0x222c00188cd0606 0x235a0a8c8d3057e 0xc7c58a864905d2)) (q (w 0x25cc0ef85e90dd6 0xc2c3ff8bed0242 0x234c00188cd184a 0x54431382bf1116) (w 0x341403480d50022 0x1a622a82ca8023 0x223c2cb80d10ff2 0xaf43d9889f1126)))) (q (q (q (w 0xaf433640d18006 0x34406ac2f30c0e 0x3bc06e40d182ba 0x376008859708aa) (w 0x1a4409819f0dcd 0x341400880d10f9a 0x44068821f01ba 0x341400880d51a0a)) (q (w 0x3466c2801102ba 0x181c31385ff1559 0x4406885fd05e6 0x92448a40d19a0a) (w 0x6cc6c040d58006 0x55403480d515ca 0x1ea206ac9c50746 0x1f343e581b300d2))) (q (q (w 0x341400180d50f82 0x34400883a302aa 0x1a46bd89ae80d3 0x202a034c5fd1a0a) (w 0xc6c08d850606 0x1a60348d0501a2 0x223a068c2f504d1 0x3760ae80d58642)) (q (w 0x1a600880d100d1 0x702068c4bb0aa9 0x3414034828101ca 0xbd448940e59b0a) (w 0x2ab2077c0030bfa 0x1af458a8a6905d2 0x17a40fe81df0dd6 0x4840b9897309ba))))))) (q (q (q (q (q (q (w 0x3bc0ea85390c4e 0xa04077830b15ca 0x1a40728d850382 0x2272008cd050022) (w 0x442fe8135057a 0x24d43fc40699a0a 0x342db80ae81cb 0x12543f084a301c2)) (q (w 0x1efc4838073094e 0x1a400885c1117e 0x7542ff8d0508aa 0x341420385fd00d2) (w 0x4433486070022 0x8a034ca3f1a0a 0xcb2011c2690b92 0x1a468280110676))) (q (q (w 0x311c4ae406984d2 0x3be2fe82f8815f 0x4d62fe8c1d1389 0x17f449881eb0fd9) (w 0x4c62880f504a2 0x28441988c470956 0x484140800308aa 0x71c3f1401389ca)) (q (w 0xb9c65240f5900e 0x360407a81d5144e 0x204207ac003094e 0x54641f85fd059a) (w 0x245449882731025 0xa0400180f502a2 0x2ba009c0130382 0x199c1ab8143028e)))) (q (q (q (w 0x4c6bc845500a6 0x4c0dc80228027 0x4403481350006 0x323427840119a0a) (w 0x8e6958b568027 0x24ba029c0ab013d 0x1a625584b5043a 0x7aa04fc18d0531)) (q (w 0x6a41e440af896a 0x1ca41598219165a 0x27406240f58dd6 0x14fc1bc8210813b) (w 0x50e0898304826b 0x1f6a0a3c9e70609 0x1fa43f187ef1242 0x369c08987b882a3))) (q (q (w 0x2bc4ef415f9242 0x62e089830882e7 0x5cc3e6891511b2 0x38c477418d82a2) (w 0x5446488fb111e 0xc008813b031a 0x168449440e39a0a 0x1a1468280030bfa)) (q (w 0x279a0c6c2f70022 0xa4427887350d4a 0x4ec25a8921084a 0x243a0cfcd050022) (w 0x4ec001819f14b6 0x4ec0a88d050022 0x67e68280030022 0x1ee40af869b13cd))))) (q (q (q (q (w 0x5440cf88cd11a6 0x341400180110276 0x67e63482bc82bf 0x24543e688d901c6) (w 0x4409d800302be 0x259c4f340e39a0a 0x23240c5801482bf 0x4409d800311de)) (q (w 0x38e07187df1a0a 0x341407189b3031a 0xafc001817281c7 0x360400882c31a0a) (w 0xb0c682800302a2 0x38c16181c90022 0x2fec32a40e38022 0x2554352830f0e6a))) (q (q (w 0xa440a1814701c2 0x1ea20a1c33b0c12 0x12ac25b8d0702be 0x50c1bc80130c12) (w 0x290c0104143884a 0x1cb413882751296 0x13cc59f87b30e52 0x109465d859502be)) (q (w 0x4a010c53706f2 0x109410780210956 0x62c3e340138286 0x4ec0018013121e) (w 0x2ca009c0111a0a 0x4c07140219a56 0xde4607844c8027 0x1f8c3d387e90226)))) (q (q (q (w 0x3414008813b0006 0x53c62640138026 0x3840898955061e 0x38c00987b90fb6) (w 0x4e68280110276 0x4c071811f1a09 0xc0c588ee8027 0x4c00a88c90fbe)) (q (w 0x9a468280110276 0x4409d86848027 0x12d46c040e39a0a 0xc6c4e88148823f) (w 0x341415d82830b2e 0xafc3e6413b843e 0x4ec02880cf113e 0x25a408f8d05043e))) (q (q (w 0x24aa028c0e3023e 0x47c028815503d6 0x14607180130746 0x244c44e81d50579) (w 0xc3c4a78c4d0552 0x44c4f389550d36 0x12ac0708d050006 0x6fc46840cf92d2)) (q (w 0xc3c3798735189a 0x279c48e86a30d4a 0x12cc25684ab05ce 0x4bc68280cf12d2) (w 0xa541798606819f 0x341409980cf155e 0x1efc15f8890819f 0x26343ec40e18bfe)))))) (q (q (q (q (q (w 0x75405a413b85e6 0xc4c6824511fa 0x253c52b8755120e 0x2c5437586ef0de2) (w 0xb9c682813b0bfe 0x33c68280e11b0a 0x17f4071801300a2 0x34144e78d79194a)) (q (w 0xb0c3dd40138bfa 0x2460488d0480a3 0x2d668282bd147d 0x4e4e284a70025) (w 0x32067c1c10f81 0x17f4009413b8866 0x50e3ad89148027 0x128c65d85ad0091))) (q (q (w 0x34140bf8012828f 0x17f440c89ae8293 0x2d400981490cba 0x170439c8d0501c6) (w 0x2d60098d050292 0x12441ac87570019 0x31a410f414f8936 0x7a2071c0b501c6)) (q (w 0x4c2e080e3117e 0x2d609980b51a0a 0x38e2b786931715 0x11246228c090111) (w 0x57e00188fc82a3 0x23620a8c37502a1 0x1f620b9c8fb10e2 0x4c682865d016a)))) (q (q (q (w 0x34120a4c1490bfa 0x3d2070c0b501c2 0x2bc17840f599fa 0x4405a805101c2) (w 0xc41f8d050006 0x1c7407a40af9a0a 0x14425a853f01c6 0x5240578011016a)) (q (w 0x33a057cd8101c2 0x1e1c13c40cf8006 0x51c2558c4b0f52 0x4405a80510946) (w 0xde45078d050026 0x7040088051019e 0x341405a80af0576 0x2bc3288222819f))) (q (q (w 0x222070cd050026 0x1e1c00640e38e0a 0x201412f84a3092a 0x4405a80510386) (w 0x2bc68280cf01c2 0x142057c5ff0026 0x33e00880b5023e 0x341400985c101dd)) (q (w 0x754535890881c3 0x38410f85ff0292 0x27c2067c0af019e 0x341400980cf1892) (w 0x24400a4013815e 0x4c2fe8011016a 0x4e44387b88023 0x23a2048c12f0251))))) (q (q (q (q (w 0xcbc61d40af893a 0x1dc47540b58cb6 0x24c400288e880ef 0x236c00288fa819f) (w 0x3be220835481c3 0x227207ac04311f1 0x105c37e411f890a 0x4a610c8b2d17e6)) (q (w 0x107c1d483df0c2d 0x1262518048828f 0x526484800511b9 0x5fe47280051255) (w 0xa220c5c15d11a5 0x4ea0c6cc2b0b66 0x294044413b887e 0x22403e8046814b))) (q (q (w 0x136c0f940479696 0x462fc8010834b 0x222023c13b008d 0x9f426d81030312) (w 0x119c24a804906de 0x1d3c006410388aa 0x65c0c4c4910936 0x128c08141978cae)) (q (w 0x6a61ca85708207 0x6220b4c1691a6d 0x68e0d181898cae 0x15c440284bb14a1) (w 0xc6c0ea87d506ea 0x4414e804911fa 0x4444141b385b6 0x2394040887c8373)))) (q (q (q (w 0x220c46a40818086 0x258400d41bf8022 0x180414541c18636 0x71e08981fe8387) (w 0x232200ec0110039 0x1a3a0e9c8cd182e 0xbbc09840ad815a 0x77e00882d68263)) (q (w 0x1e40b180850191 0x24c08d81df0112 0x125c0c780f904aa 0x9bc09a40798022) (w 0x3ca042c42700e2 0x14fc058409383aa 0x51c4dd40b186f2 0x1bac3b7870103da))) (q (q (w 0x24c18b83110162 0xbbc51b87490966 0x2143d080790fd6 0x246c097853f06f2) (w 0x44130889b125e 0x2c60c588e48127 0xa62079c94f1369 0x32e00882290196)) (q (w 0x4469a88830f71 0x4d444187c0826b 0x1baa09ac0110006 0x941d6414793de) (w 0x1c0435e806b03ee 0x30dc12c8728804b 0x62e0948b6880d7 0x1a620c7c6f51332)))))))) (q (q (q (q (q (q (q (w 0x7a6038826f1272 0x7ae04482c1116d 0x58a0f6c2d50f75 0x34b20b1c0110322) (w 0x34ac00640398072 0x2220f9c6490a1e 0x55a03ec07d010e 0x2641c68abb049e)) (q (w 0x1f40da83e1001a 0x21e008819101da 0x22ca04cc0110395 0x440f041b58022) (w 0x3e008800e8397 0x402078c01101e1 0x440f841018022 0x7c6008830083c3))) (q (q (w 0x8120fbc01103f5 0x4410941fb8022 0x816008822a83fb 0x8ea107c0110435) (w 0x4412542118022 0x86e00889e28427 0x3a20bac01102e9 0x4433540e98022)) (q (w 0x87e0088226843b 0x343a111c01104a9 0x4405142278022 0x8a6008828e8147) (w 0xfa0abc01102ad 0x4414f403f8022 0x5de00881768457 0x3e2069c01101a5)))) (q (q (q (w 0x4406b40f98022 0x3b600880ec81af 0x7ba11dc0110559 0x440f341ef8022) (w 0x3ee00880fa83cf 0xd72005c0110015 0x4405342458022 0x5660088158814f)) (q (w 0x200a008c0110175 0x31a446a40bb8546 0x6fc3dc424991ce 0x93e4d7892c8497) (w 0x239a128c9bf0f91 0x38447b42558572 0x7263de81c904bf 0x18c11e82090ed9))) (q (q (w 0x52c03f89910356 0xb440e6817680c7 0x17e074805f041a 0x48c45a840f00c5) (w 0x87c218805f0112 0x10b2031c01101f2 0x352c108407f882a 0x8d42d8813e81d3)) (q (w 0x8ec074861f0bbe 0x3a412e8b2281d3 0x8ec0e585eb03c2 0x2d3c18c84bb00fe) (w 0x17dc407407f8a0e 0xd4019807f100a 0x1254024806315ea 0x115407c81fd03de))))) (q (q (q (q (w 0x17dc44d40358a0e 0x1ad415840639122 0x129c03fc22b00c6 0xd601a806281d3) (w 0x2efa09fc6b5100d 0x4fc1ca8c6d0956 0x175c3fc413f8092 0x3a403f8035027e)) (q (w 0x32dc0f6894d029a 0x1fe49a8810806b 0x3452074c5f51611 0x1ad4407413f926a) (w 0x32dc01a80e5027e 0x87c4d48088806b 0x6a42fb81b281cb 0x3e40f781030092))) (q (q (w 0x22ac211813f8c2a 0x4845988a108297 0x7b40a587c90022 0x694072414b80c6) (w 0x39608184a301e2 0x1944bf41039156 0x180c3af8975024a 0xa9416e82a680cb)) (q (w 0x5920a6c31b0472 0x1b940d8877f1752 0xd0c11082e1029a 0x17dc47f831b14ba) (w 0x37c0208d6c829b 0x2c9c15282a70c66 0x1bcc4a789750122 0x23fc465814d0dd6)))) (q (q (q (w 0x14ec02285070bee 0x40c45584a700ca 0x106097821b0636 0x11648280e50c15) (w 0x2bda032c4a71259 0x1b34453813d0002 0x2c9c5a08d4d00de 0x297411086e50d4a)) (q (w 0x618d834305c2 0x1cd40948b411a99 0xc6c1a18a5d0002 0x13b44708b808003) (w 0x4a410c80df1a9a 0x1df437289990122 0x1943f580010efe 0x2c2402288d51236))) (q (q (w 0x618d834314ba 0x86406f825b0eb9 0x2d54032c9990122 0x1bcc4a7867b164e) (w 0x24b400086eb0dde 0xc6c02288d51612 0x86c09780411236 0x18c04780350296)) (q (w 0x4040444001996e 0x19e4508403581e2 0x22aa020c62708aa 0x22bc5e5406f827e) (w 0x474044821f0ffe 0x1bc02081050246 0x421181ef04e2 0x2a8401784e88083)))))) (q (q (q (q (q (w 0x14343b38a831332 0x7bc1b08b2b0082 0xbe000842303fa 0xfdc18d82e50035) (w 0x6e40288090a82 0x86c00d81030df1 0x4940e0401b926a 0x31e42a6875f12ea)) (q (w 0x4017821b0036 0xbe0f787c88037 0x344407812116c1 0x11543e48011005e) (w 0x5ec1fd81b68023 0x1dfc37286ad0592 0x165c59e86c50ef6 0x241448d89110376))) (q (q (w 0x17ec03f40418636 0x10417d807516b6 0x86c48288d51082 0x297413688770f42) (w 0x12ec60386eb1266 0x2f2020c80f0216 0xc6c4078041084a 0x67449d81288083)) (q (w 0x2c9c032406f8b12 0x1bbc379894f0cf6 0x43c13140658dd6 0x994094806f0e5a) (w 0xc6c0328a5d0b12 0x19418387ea80cb 0x44020804511aa 0x4bc00d891b120a)))) (q (q (q (w 0x18c65b808f0002 0x462fb82448003 0x4200dc1e70001 0x6c000833b0436) (w 0x86c00d4041996a 0x95c02088f70f92 0x6e00e80018002 0x2bd2020c6df030d)) (q (w 0xa32022c455001e 0x1ecc3d489ad149e 0x12ac00181b90436 0x6c0ba827d18da) (w 0x3c628849702c2 0x115414c8c47020a 0x6e43dc40638002 0x18c037c21b00cb))) (q (q (w 0x1e9a031c0010036 0x1ecc11587c10262 0xc0dc821b00eb 0x1f1a03fc0010036) (w 0x1fc0dc8c1d0436 0x445f80630036 0x18e00d800100de 0xc6c0ea81090f01)) (q (w 0x1f043e388350a66 0x86c00487b30f7e 0x6c00080030372 0x3340168033188e) (w 0x3c25380450c32 0xb603183a308aa 0x253c4cc86eb0315 0x311c08282ab0dc6))))) (q (q (q (q (w 0x1e9c18d81d50092 0x4bc3d987c30f82 0x6e422a80030436 0x400d802d00fe) (w 0xb600081b500c6 0x122019c1b90001 0x254c0828455188e 0x23e460e88c900e6)) (q (w 0x23b418d81d50bf6 0x400188ef11ea 0xb444780330f7a 0xb600081b50036) (w 0x1ecc3df820b0f81 0xb400180338372 0x6c10d80010036 0x18e2fd822a808b))) (q (q (w 0x11600081b50089 0x23b4016820b0035 0x4001804511de 0xb6000804501aa) (w 0xb446d81110035 0x10c07340018002 0x40f785028037 0x11a440c811e805b)) (q (w 0x12d45df889a808b 0x1bc2fa804480df 0x244a022c001005a 0x112037c89d182e) (w 0x6e43e34045803a 0x72c10481cc80ff 0x1b646a9823b03c6 0xe2c2d484310bde)))) (q (q (q (w 0x34cc047c04906a2 0x2461d18c631222 0x26b43bf818f0ef9 0x24446a84a70fd6) (w 0x3f4493891b096a 0x226c3e480010086 0x11438e822b0086 0xbac62a40918002)) (q (w 0x1b3205ec4b504ce 0x90a066c31d062a 0x12d45e486cd0626 0x51405e80cd017a) (w 0x10c5aa891b096a 0x227205ec00117c6 0x2f4066c89b0086 0x3a402280010122))) (q (q (w 0x2f60dc87be8123 0x6e43e3865d0025 0x1f02068c3a30027 0x34403281b91a6a) (w 0xc02280010456 0x307403740d18122 0x305c487406f8006 0x74a037c00300de)) (q (w 0x1bc0008113015a 0xc022800101a2 0x89c44e406f8122 0x1be048806f1132) (w 0x3c0ef81511691 0x1d43c084e30a66 0x15840dc87bf0f82 0x1cec03f81050006))))))) (q (q (q (q (q (q (w 0x26b418d8779042e 0x11400084b50d9e 0x1d603786150122 0x11403a81350001) (w 0x206400040758122 0x1bc440807500ff 0x1d606087c880df 0x1bc048c257018e)) (q (w 0x256c49340ad8002 0x6d407480ac8183 0x1554016406f80de 0x425a80cd00fe) (w 0x268c483402d80de 0x3a401640ad920a 0xc019806e805b 0x224a019c045005a))) (q (q (w 0x114019807f038a 0xb4001806f0002 0x6d40008091005b 0xb40da80e9005a) (w 0x7641a98cec805b 0x1a2462d869d0d36 0x44c1bc853117aa 0xcc44388c88067)) (q (w 0x22a400a88ed0636 0xc477846911e2 0x23dc32e84a70fbe 0xb447c800101ea) (w 0x223c0cf88be8067 0x11a400a88f50066 0x3d447b800311de 0x72019c02d0002)))) (q (q (q (w 0xc47788ed0416 0x407a88f70066 0xfc4474033805a 0x407a88f70066) (w 0xb447685fb005a 0xb6483849d0003 0x127c3f040338bea 0x23f400e88910262)) (q (w 0xcc4828003036a 0x17dc016c02d0002 0x11541098b628067 0x95c0dc889a807f) (w 0x1274127404584a2 0x17ec00084e70066 0xcec1454001805a 0x226c12b87c8805b))) (q (q (w 0x1be30a88aa8067 0xaba03fc6910339 0x17dc05640918bee 0xba068c469018f) (w 0x21bc0a4402f803a 0x1f32072c001120a 0x7bc01787bb000a 0x41c49740e78002)) (q (w 0x3c60008051124e 0x39207ac1ef00e9 0x3d407340fd8bee 0x34114845e81cf) (w 0x192c2e484a30c7a 0x122005c0a70016 0x1263258205058e 0x3d62cd8db30339))))) (q (q (q (q (w 0x1b9435285bf00fd 0x16243a980f50e86 0x129c3f589dd03b6 0x249c12f88d50a5a) (w 0x4bc083849d16ba 0x24b448d80e701ca 0x407e892f11ce 0x2e107800a80ff)) (q (w 0x23da07ac31905a5 0x203c07a8101893a 0x40e000892f0092 0x41e07e8b551259) (w 0x1b2c3a98421038d 0x36c39f41098b12 0x266409c866f1076 0x42437786f30cf6))) (q (q (w 0x340434e81071826 0x14b4089891b025e 0x3f449681030182 0x404072807f01ce) (w 0x1fe2fd80fd125a 0x36a206dc2ed18b5 0x1fc07240e7862e 0x3960008b3480ff)) (q (w 0x40600085f70291 0x4ec05480c302ad 0x21bc080408d811a 0xa62017c02f0153) (w 0x29c58f40c38256 0x244449788e70b4e 0x29e000807f0152 0x40e05483071209)))) (q (q (q (w 0x29c47382f5125d 0x1d4a083c0010152 0x1860ff813d00c2 0x1a94030810f00a9) (w 0x4bc2c48a730e6a 0xbc08187eb1236 0x235424e825f084a 0x29c493892d020e)) (q (w 0x97c4ee80010152 0x23540538927093a 0x4054892d020e 0x182a02ac0a91612) (w 0x241407a880f0092 0xbc054892f00c3 0xa62053c00100aa 0x24b401d830f031a))) (q (q (w 0x3d4407892f1236 0x2343d084a70002 0x3d4407892f092e 0xbec0978055005e) (w 0x403f80a91222 0x1b9435287c48077 0x23608987350dea 0x1ca40468317193d)) (q (w 0x994046410789da 0x1b2a085c4f31462 0x304c085842102e2 0x43e08384b30226) (w 0x184c4a580df0665 0xd7c6a686eb0cca 0x20ec27986fd0d96 0x43c18b8311011a)))))) (q (q (q (q (q (w 0x1fac60981070966 0x1fc48d88d50076 0xbc05389270226 0xee054812f00aa) (w 0x29cc08583170119 0xec21281030fd6 0x246c09780a7124e 0xbe02a802f0152)) (q (w 0x2a401782b711ed 0xee0008b7c805f 0x24ba017c01d005d 0x226a02ac001166a) (w 0xbc581407f83ce 0xbc03f40a783ce 0x2dc200ec01d014e 0x448487cd0372))) (q (q (w 0x241400280ac805f 0x14078407f817a 0x80c37140a788d2 0x334024880f1516) (w 0x7542ba80430182 0x8ac05381c90146 0x23a051c001003a 0x231c047c0f90aae)) (q (w 0x7447287bb11be 0x6fc0478910817b 0x2f402180c100ea 0x1fc11580a70146) (w 0x8aa03ac01d005e 0x19fa009c0750026 0x3a4009405d80ba 0x30c402f81ea80eb)))) (q (q (q (w 0x7422a80c3043e 0x7418c816e80bf 0x19462488ac80ff 0x4e017801300ea) (w 0x104a032c00503d9 0x164c1da85e103ca 0x18ac4b284eb03f6 0x68c13b82930b5a)) (q (w 0x133400c82570cae 0x74248849b001a 0xbc43780648033 0x249c24e801880cb) (w 0x4c032824b0372 0x31245ec4013805e 0x4c3dc87bf0f8e 0x9bc1204013805e))) (q (q (w 0x16c3f94019803a 0x643d28449078a 0x14cc0ea8a5306ea 0x22fc2b08915113e) (w 0x44c072892f0006 0x236448480130436 0x19600e80011256 0x24ac0728173125d)) (q (w 0x86a032c00100ca 0x32d400e801310de 0x23e10d801c80eb 0x39c13583631375) (w 0x44c60980f7070e 0x1a9439a86a30de6 0x23c62480608147 0x1aa030c01300ca))))) (q (q (q (q (w 0x124488880f03aa 0x7444d892d0536 0x1840328c491612 0x222030c013011e) (w 0x137c0768047010e 0x3d4622880d0322 0x125c252813b001a 0x7540a38b68808f)) (q (w 0x7cc4ec406b803a 0x1bf40a083dd061e 0x304c406806b0ea6 0x1e7c02387e901ea) (w 0x1a741bf801906ea 0x243c29981d514a6 0x240c0aa80030226 0x23c0308927122e))) (q (q (w 0x1d409780650026 0x312447a4019803a 0x19403a801911ee 0x12407a87fe8033) (w 0x322023c01d0436 0x6441118163185e 0x11c5904061892e 0x232400980291196)) (q (w 0x234c032807511aa 0xbbc0c040198032 0x4cc624828a8053 0x7419d80650026) (w 0x1ae03682d8808f 0x1d600e87630f3e 0x203469289511189 0x14ac0ea807504f6)))) (q (q (q (w 0xc63080d9121e 0x2c453d892700b2 0x4c099833b008e 0x4e00e801900ca) (w 0x3124418834b0525 0x21bc44d865706b6 0x4c0aa80771892 0x400c815d00ca)) (q (w 0x11e24e88aa8027 0x28200bc005002d 0x19400b88d5093a 0x72009c0130032) (w 0xc5b8401799de 0xe8c017821b0286 0x7400088fb1212 0x145a940198026))) (q (q (w 0x2bd4026849880b3 0x56c10e404d81c6 0x172c062808904fe 0x2b44006844307de) (w 0x272032c11b0b4e 0x61203ac2870886 0x135c245821d014a 0x1941508075001a)) (q (w 0x10e402940658236 0x3e402680650796 0x25c01b404d8b4e 0x173c293403786e2) (w 0xa8413f81e3012a 0x2b442468caf185a 0xe7400684d70c1e 0x14e00e80070b4e))))))))) (q (q (q (q (q (q (q (w 0x137c055848d004d 0x20c01b80530872 0x9e2d380f9009a 0x78c0b383350a4d) (w 0x14c221869f018a 0xa8400385a7073a 0xc404c8721003a 0x9e013804d0056)) (q (w 0xae00c886f00b1 0x203c28480f100c5 0x40dc81c9120a 0x14400580628063) (w 0x14043e081d5034e 0x1ef43d487c90006 0x7419d80310f7e 0x28c40e7833c8017))) (q (q (w 0x109c03881e9148e 0xa6426f801d04de 0x152c04289110b4e 0x1e840e4890500a2) (w 0x7403c81b91862 0x19f463640318002 0x1aa426e80fb000e 0x194402881990196)) (q (w 0xd040fc40078f92 0x1b1c012867f00b6 0x46408a80610dca 0x238c3c0874313aa) (w 0x1c042872306f2 0x152c00187c103aa 0x1efc3e187bd0f92 0x7438e83a30062)))) (q (q (q (w 0x1e840ca8026800f 0xbbc049851d1222 0x30c40e487eb00a2 0x12411583a30372) (w 0x102012c001003a 0x94509402789ba 0x2c024822b000e 0x1e00c80130056)) (q (w 0x1a3a005c0631209 0x14343b486a5007a 0x1244554025803a 0x203a012c005004a) (w 0xae00e821b01ea 0x86c07a8c69100d 0x4c0158003003a 0x2ec0018b968057))) (q (q (w 0x4c039802b11ee 0xa2c00e402b803a 0x86400b89ba8063 0x1b0c3798735042a) (w 0x1a8435186a50a96 0x3dc60981d711fa 0x44c634868f0e6e 0x5e00e821b00e6)) (q (w 0x86c0188003049a 0xc609781330676 0xde00e84a7004a 0x129c01b833711ed) (w 0x4c00c8007004a 0x64012802a806f 0x72015c0070026 0x31a446d40318062))))) (q (q (q (q (w 0x23dc001802711de 0xdc01580490062 0x6400983a3004a 0x112003c01d000e) (w 0x9600380118022 0x741d1877307d1 0x9e000800500ee 0x327c0e7830f1451)) (q (w 0x4f41ba869b04b2 0x244432c89450b4e 0xf4124889b101e 0x2dea015c01d08d2) (w 0xac001801d18d2 0xc600e83a300e6 0xc412681b5044d 0x1cc1d1802b0006))) (q (q (w 0x3334412402b803a 0x17a45d580d91286 0x1a4479850f0bce 0x1964197809f0b4e) (w 0x92444d81131222 0x74024808f08d2 0x7463488928063 0xc400181b5006f)) (q (w 0x1cc1d1808f0056 0x23da015c01d004e 0x94013802b01aa 0x1e00380190026) (w 0x6600e8c690435 0x5fc012c1b9124d 0x1c36e80010f8e 0x9600387c7004a)))) (q (q (q (w 0x6448780030e2d 0x23d400980250436 0x2d3a003c01d000e 0x11ac31580090372) (w 0x38c1a4800d02fa 0x213424d8491006a 0x11540a9818306ae 0x7432b810100a2)) (q (w 0x6e1d1801b0013 0xc643f582ef1981 0x203c0d0826f022e 0x12740c4892d0f42) (w 0x740dc81a3032e 0x1e0442485dc804b 0x2a2c3d4814f0336 0x1c8c1bc87430dca))) (q (q (w 0x1f2400187c103aa 0x2400d80250f7e 0x4c1d1802f0cae 0x1912004c01d000e) (w 0xca00dc5a701e6 0x2400840258bee 0x4cc27b8b628013 0xdd42ee401188aa)) (q (w 0x132c0cd8c6d0f4a 0x84c47583570022 0xc33389150286 0x1cc1d180e5125e) (w 0x4c000801d1212 0xd22008c009000e 0xd5c01f849b02fa 0x9e32b81530992)))))) (q (q (q (q (q (w 0x740ea80730545 0x114c1b2833e8057 0x1af436189d50de2 0x66c3c9826f05fe) (w 0x200424f814f009e 0x2bc29881d50056 0x195c19d825511ba 0x741d18133004e)) (q (w 0x7443d880e8057 0xbe00e8c69035a 0x4f461d80f30d35 0x44c32b89110b4e) (w 0xc3c24d809a8063 0x1a8c13786f3067e 0x2b3c0cd813d0f32 0x127c0188003029e))) (q (q (w 0x31a424e824f005e 0x195c03984e70226 0x4c054802b003a 0x4600380110012) (w 0xae003800103e9 0xdc0da82491221 0x1a6a017c01d0746 0x163c25f8a350036)) (q (w 0x81c40785e1024e 0x2d411780ef0226 0xc2d383231136 0x9c03b886f005e) (w 0x195c03981330746 0x4c0158001003a 0x260088009000e 0x740018653047d)))) (q (q (q (w 0x249c437817e8023 0x241d1892b0022 0x1e00080070026 0x2600081b90f99) (w 0x2604580807b0ddd 0x41c27981091076 0x129c3f78c13011a 0x1a7468089231262)) (q (w 0xcac18b89090a8a 0x86c0898003122a 0x242fd8001003a 0x242447d80e5125e) (w 0x4e000812f000e 0x1e9a00dc0ff0235 0x17c11587bf035e 0x742e080c305ea))) (q (q (w 0x7c02e40278496 0x16245cd80eb03f2 0x9c437a86e50d8e 0x282200fc01d03aa) (w 0x6e07c808b0036 0x1e84215801f16bd 0x203c25387eb0036 0x170448882fd00fe)) (q (w 0x7448d8b2b04e2 0x45c5e18c748037 0xc3c50d8d1a803f 0x137c3d086470856) (w 0x16cc00f880f0c62 0x9c43048b5b0036 0xfd4119401b803a 0x94c3aa81d11406))))) (q (q (q (q (w 0xc6407b86f101b6 0x15ec138811718ea 0x2a00fc01d0002 0x2e02880150036) (w 0x74138807f0561 0x201c00f88fc802b 0x6e40054015802a 0x3b403e81688017)) (q (w 0x3426f819101ae 0x6e0078497094a 0x137c15081f700ad 0x19243048cbb0c82) (w 0x1d0c1238744803f 0x16544de84530af2 0x1ea4509822b003e 0xc3e081d500fe))) (q (q (w 0x2c3df87c90a8a 0x7402882710b82 0x2a41258027025e 0x70a005c013000e) (w 0x7e00e833b0266 0x9e00e81330059 0x19dc07680870259 0x4ec00684df02d6)) (q (w 0x3c0ac8191094a 0x1bac41d81bc801b 0x1fb46098109011a 0x247c40887a3001a) (w 0x7542348133025e 0x2e418b830f1a02 0x7410d811304e2 0xac32480208057)))) (q (q (q (w 0x2a5c187805b00ce 0x1a2434e80b90482 0x44c13885c103aa 0x43a010c01d0436) (w 0x129c3f181070096 0xc01081d71226 0x7410d812f004e 0xae00f8b088043)) (q (w 0x7410d80030029 0x7741428aaa802b 0x9c43cb879b005b 0x52017c01d19c6) (w 0xc3c2348133001a 0x86c08982710172 0xb43f0400d803a 0x16ec017800d046e))) (q (q (w 0x2a5c18b805b19c6 0x75468080b90482 0x185409782710b82 0x86c0898c1301ee) (w 0x28c696400d803a 0x1e6200ac01d0436 0x16ec3f180150036 0x75c40388fd0af6)) (q (w 0x840158003001a 0x86c07a8013003e 0x74097800b000e 0x1f6c2558106801b) (w 0x44c46b84a702f2 0x233446788cb0436 0x17ec00ac01d0006 0x4bc00688cb11aa))))))) (q (q (q (q (q (q (w 0x2c0038013003e 0x151429c815e801b 0x2a00dc01d1656 0x1274115401f808e) (w 0x284c0dc8b088043 0x2e005801f0042 0x400e821b01c1 0x23e200fc00b10de)) (q (w 0x86c46488db05ea 0x6c0064021803a 0xae47c800d800e 0x7cc02d836b1039) (w 0xc3c54b83751006 0x2e40ea8a5300fe 0x23dc001811311de 0x7c138801b001a))) (q (q (w 0x2c00980210056 0x8600e80070b82 0x2352015c57f1555 0x8445088c9002a) (w 0x7c009800b000e 0x4c00689ec8027 0x424e80ce801b 0xad40ae80c68027)) (q (w 0x127446b4015939e 0x3a400ac00d002a 0x860ae8996803f 0x1b43e7827b0f05) (w 0xc3f182d900fe 0x9ec3cb402d803a 0x4dc03685fb100a 0x1bbc33d81130052)))) (q (q (q (w 0x364007802d016e 0x7c010803b059e 0x4cc138801b0b82 0x1c00a800d0016) (w 0x2e00a89e9003a 0x3600081491209 0x1600e80050101 0xc6448881050655)) (q (w 0x2cc4078c59188e 0x1f2447384551862 0x742e0822b000a 0x1c8c5eb8740800b) (w 0x19fa007c01d084a 0x1cb45658a4306ce 0x45408c84f31462 0x5600e842504e2))) (q (q (w 0x1acc12981d10465 0x400e82710036 0x7c18b802a803f 0xbac00a83771826) (w 0x1094138801b05c2 0x2c52007c01d001e 0x246c212800f1436 0x2b425387eb003a)) (q (w 0x15400284690086 0x2c1d180070392 0x16000822b025e 0xc162898d0011) (w 0x1c2e0822b000a 0x1600e800b0746 0x447d80191229 0x86c4c688f88013))))) (q (q (q (q (w 0x3c3f14015803a 0x44c47788fd0d16 0x6c13889b718d2 0x5412684a7003a) (w 0x9c00182c50012 0x1c2e0812f000a 0x1600e800b0746 0x74000821b04bd)) (q (w 0x3e07480048013 0x5a00ac00507c6 0x180400189ed025e 0x2c0028015001e) (w 0x362fd800c800b 0x140068013055d 0x11a404880ac801b 0x1400685f5001f))) (q (q (w 0x127c2dd87ea8027 0x3c00989050af6 0x740028007001a 0x139c3f889ae801b) (w 0x3c0088b7c801f 0x42e08003058a 0x2c1d18007003a 0x912002c00d000a)) (q (w 0x22005c005004a 0x5b2006c00b01a2 0x2fc062840f0822 0xe43d0813b00fa) (w 0xfc4118822d02ee 0x34c3048b57165e 0x264c496849503e2 0x3449788f711aa)))) (q (q (q (w 0x1c2e08009019a 0x400e800b000a 0x34584806f001b 0x2c4378008801b) (w 0x24b40f88022801f 0x4497889b1326 0x434407832f0bf6 0x24bc47b8905084a)) (q (w 0x14004800f1136 0x74003800d0016 0x2607e82b70002 0x2e00480050c51) (w 0x23c44780dd0021 0x1c2e0889f111a 0x40058009000a 0x22005c009036a))) (q (q (w 0x754112400d8372 0x5e45a1400f803a 0x1ecc089800f0956 0x224c448889f001a) (w 0x24002888f0006 0x36000801d0016 0x17043b1806b0f19 0x224c00580070036)) (q (w 0x7400280090006 0xd40c982008007 0xb3c3d980d90006 0x227c00481b90022) (w 0x1c2e0800d000a 0x4416784650002 0x170444f800d0372 0x40048005000e)))))) (w 0x40da80088003 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h16 h27 h28 h44 h58 h59 h64 h92 h106 h108 h110 h114 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742999 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3971,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u92 Z1033 92),(R u101 Z1986 101),Z3052⟩,⟨⟨Z177,Z4047,Z177,Z177⟩,Z1220,(R Z2222 u123 123),Z3327⟩,⟨⟨(R u106 Z505 106),(R Z4143 u114 114),(R u106 Z505 106),(R u106 Z505 106)⟩,Z1539,(R Z2537 u114 114),Z3652⟩,⟨Z767,Z1785,Z2767,Z3895⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3991,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1078 21),Z2025,(R u110 Z3200 110)⟩,⟨⟨Z300,Z4079,Z300,Z300⟩,(R u27 Z1358 27),(R u110 Z2369 110),Z3436⟩,⟨⟨Z545,Z4159,Z545,Z545⟩,(R u27 Z1566 27),(R Z2641 u123 123),Z3722⟩,⟨Z816,Z1817,Z2829,Z3915⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4011,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1140 21),Z2051,(R Z3259 u123 123)⟩,⟨⟨Z403,Z4100,Z403,Z403⟩,(R u92 Z1440 92),Z2401,Z3510⟩,⟨(R u92 Z594 92),(R (R Z1628 u28 28) u64 64),Z2658,Z3791⟩,⟨Z897,(R Z1866 u108 108),Z2859,Z3933⟩⟩,⟨⟨⟨Z150,Z4029,Z150,Z150⟩,Z1189,(R u110 (R u106 Z2148 106) 110),Z3303⟩,⟨⟨Z471,Z4127,Z471,Z471⟩,Z1503,Z2429,Z3577⟩,⟨Z671,Z1712,Z2690,Z3860⟩,⟨Z981,(R Z1931 u46 46),Z2909,(R Z3953 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3975,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1060 85),(R u101 Z1996 101),(R u121 Z3132 121)⟩,⟨⟨Z182,Z4066,Z182,Z182⟩,Z1228,(R u110 (R u101 Z2310 101) 110),Z3335⟩,⟨⟨Z516,(R Z4147 u114 114),Z516,Z516⟩,Z1545,Z2613,Z3660⟩,⟨Z774,Z1796,Z2778,Z3900⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3997,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1104 85),Z2030,Z3231⟩,⟨⟨Z334,Z4085,Z334,Z334⟩,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),(R u110 Z2379 110),Z3460⟩,⟨⟨(R Z559 u91 91),Z4163,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1583,(R Z2646 u123 123),Z3758⟩,⟨Z826,(R Z1839 u44 44),Z2838,Z3919⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4015,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1156 85),Z2056,Z3291⟩,⟨⟨(R u1 Z408 1),Z4105,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1449 21),Z2414,Z3517⟩,⟨(R u92 Z605 92),(R u92 Z1633 92),Z2662,Z3821⟩,⟨Z908,(R u37 (R Z1888 u5 5) 37),(R Z2881 u64 64),Z3937⟩⟩,⟨⟨⟨Z156,Z4033,Z156,Z156⟩,Z1195,Z2170,Z3308⟩,⟨⟨Z488,Z4131,Z488,Z488⟩,Z1513,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3613⟩,⟨(R u110 Z706 110),(R Z1737 u42 42),(R Z2696 u114 114),Z3864⟩,⟨Z989,(R u110 (R u101 Z1936 101) 110),(R u121 Z2940 121),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3979,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1065 85),(R u101 Z2000 101),(R u121 Z3144 121)⟩,⟨⟨Z191,(R Z4071 u114 114),Z191,Z191⟩,(R u121 Z1271 121),(R u110 (R u106 Z2356 106) 110),Z3351⟩,⟨⟨Z521,Z4151,Z521,Z521⟩,(R u27 Z1554 27),(R Z2619 u59 59),Z3668⟩,⟨Z805,Z1800,(R Z2802 u114 114),Z3906⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4001 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1109 85),Z2043,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z346,Z4089,Z346,Z346⟩,(R u92 Z1432 92),Z2386,Z3491⟩,⟨⟨(R Z564 u91 91),Z4167,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1595,Z2650,Z3762⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1844 u44 44),Z2842,Z3923⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4020,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1166 85),Z2062,Z3295⟩,⟨⟨(R u65 Z446 65),Z4109,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1481 85),Z2418,Z3524⟩,⟨Z622,Z1656,Z2666,Z3826⟩,⟨(R u27 Z941 27),(R u101 Z1894 101),Z2892,Z3942⟩⟩,⟨⟨⟨Z160,Z4038,Z160,Z160⟩,Z1200,(R (R Z2195 u44 44) u59 59),Z3316⟩,⟨⟨(R u106 Z495 106),Z4135,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1519,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3617⟩,⟨(R u110 Z717 110),(R u106 Z1756 106),(R u101 (R u85 Z2736 85) 101),Z3874⟩,⟨Z1001,(R u101 Z1941 101),(R u121 Z2944 121),Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3983,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1073 85),Z2017,(R u110 Z3187 110)⟩,⟨⟨Z287,Z4075,Z287,Z287⟩,(R u92 Z1315 92),(R u110 Z2365 110),Z3417⟩,⟨⟨(R u27 Z532 27),Z4155,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u27 Z1559 27),Z2632,Z3691⟩,⟨Z811,Z1810,Z2812,Z3911⟩⟩,⟨⟨⟨Z88,Z4007,Z88,Z88⟩,(R u21 Z1130 21),Z2047,Z3245⟩,⟨⟨Z396,Z4096,Z396,Z396⟩,(R u92 Z1436 92),Z2390,Z3505⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1603,Z2654,Z3783⟩,⟨(R u85 (R u65 Z875 65) 85),Z1851,Z2852,Z3928⟩⟩,⟨⟨⟨Z139,Z4025,Z139,Z139⟩,(R u85 Z1171 85),(R u121 (R u106 Z2100 106) 121),Z3299⟩,⟨⟨Z459,Z4113,Z459,Z459⟩,(R u85 Z1490 85),Z2425,Z3564⟩,⟨Z648,(R u101 (R u65 Z1692 65) 101),Z2680,Z3831⟩,⟨(R u27 Z954 27),(R u101 Z1901 101),Z2903,Z3948⟩⟩,⟨⟨⟨Z172,Z4043,Z172,Z172⟩,Z1214,(R (R Z2217 u108 108) u123 123),Z3321⟩,⟨⟨(R u106 Z501 106),Z4139,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1530,(R u110 Z2475 110),Z3632⟩,⟨(R Z747 u16 16),Z1773,Z2753,Z3883⟩,⟨(R Z1014 u28 28),(R u37 Z1970 37),(R u58 (R u57 Z2950 57) 58),Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3972,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1038,(R u101 Z1987 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z178,Z4048,Z178,Z178⟩,Z1222,Z2276,Z3328⟩,⟨⟨Z506,(R Z4144 u114 114),Z506,Z506⟩,Z1541,Z2560,Z3654⟩,⟨Z771,Z1787,Z2768,Z3896⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3992,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1080 21),Z2026,(R u110 Z3204 110)⟩,⟨⟨(R Z323 u5 5),Z4080,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R u27 (R Z1362 u25 25) 27) u28 28),(R u110 (R u106 Z2372 106) 110),Z3437⟩,⟨⟨Z547,Z4160,Z547,Z547⟩,(R u27 Z1571 27),(R Z2642 u123 123),Z3724⟩,⟨Z821,Z1818,Z2830,Z3916⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4012,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1142 21),Z2053,(R Z3260 u123 123)⟩,⟨⟨Z404,Z4101,Z404,Z404⟩,(R u92 (R Z1441 u91 91) 92),Z2409,Z3512⟩,⟨(R u92 Z597 92),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2659,Z3792⟩,⟨Z898,(R Z1868 u108 108),Z2869,Z3934⟩⟩,⟨⟨⟨Z151,Z4030,Z151,Z151⟩,Z1190,(R u110 (R u106 Z2150 106) 110),Z3305⟩,⟨⟨Z473,Z4128,Z473,Z473⟩,Z1504,Z2430,Z3578⟩,⟨Z676,Z1724,Z2691,Z3861⟩,⟨(R Z983 u91 91),(R u101 Z1932 101),Z2910,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3976,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1061 85),(R u101 Z1997 101),(R u121 Z3137 121)⟩,⟨⟨Z185,Z4067,Z185,Z185⟩,Z1229,(R u110 (R u101 Z2311 101) 110),Z3337⟩,⟨⟨(R u27 Z518 27),Z4148,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1547,(R (R Z2615 u49 49) u59 59),Z3661⟩,⟨Z775,Z1797,Z2793,Z3901⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3998,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1105 85),Z2031,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z335,Z4086,Z335,Z335⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2382,Z3465⟩,⟨⟨(R Z561 u91 91),Z4164,(R Z561 u91 91),(R Z561 u91 91)⟩,Z1587,Z2647,Z3759⟩,⟨Z827,(R Z1840 u44 44),Z2839,Z3920⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4016,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1157 85),Z2057,Z3292⟩,⟨⟨(R u1 Z417 1),(R Z4106 u114 114),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1455 21),Z2415,Z3519⟩,⟨(R Z613 u108 108),(R u92 Z1638 92),Z2663,Z3823⟩,⟨Z926,(R u101 Z1889 101),(R Z2884 u64 64),Z3938⟩⟩,⟨⟨⟨Z157,Z4035,Z157,Z157⟩,Z1196,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3309⟩,⟨⟨(R u106 Z489 106),Z4132,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1514,(R (R (R Z2457 u16 16) u44 44) u46 46),Z3614⟩,⟨(R u110 Z707 110),(R u106 Z1749 106),(R Z2697 u114 114),Z3866⟩,⟨Z995,(R u101 Z1938 101),(R u121 Z2941 121),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3980,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1066 85),Z2009,Z3155⟩,⟨⟨Z284,Z4072,Z284,Z284⟩,(R Z1282 u91 91),(R u110 Z2358 110),Z3352⟩,⟨⟨(R u27 Z522 27),Z4152,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1556,Z2623,Z3670⟩,⟨Z806,Z1801,(R Z2804 u114 114),Z3908⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4002 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1112 85),Z2044,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z349 u69 69),Z4090,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u92 Z1433 92),Z2387,Z3495⟩,⟨Z565,Z1599,Z2651,Z3763⟩,⟨(R u85 (R u65 Z862 65) 85),Z1845,Z2849,Z3925⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4021,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1167 85),Z2063,Z3296⟩,⟨⟨(R u65 Z449 65),Z4110,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1484 85),Z2420,Z3525⟩,⟨Z625,Z1659,Z2667,Z3828⟩,⟨(R u27 Z944 27),(R u101 Z1895 101),Z2893,Z3943⟩⟩,⟨⟨⟨Z161,Z4040,Z161,Z161⟩,Z1201,(R (R Z2196 u41 41) u59 59),Z3317⟩,⟨⟨Z496,Z4136,Z496,Z496⟩,Z1520,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3618⟩,⟨Z718,(R Z1761 u114 114),(R u101 (R u85 Z2742 85) 101),Z3875⟩,⟨(R Z1010 u28 28),Z1958,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3962⟩⟩⟩,⟨⟨⟨⟨Z35,Z3984,Z35,Z35⟩,(R u85 (R Z1075 u69 69) 85),Z2019,(R u110 Z3192 110)⟩,⟨⟨Z288,Z4076,Z288,Z288⟩,(R u92 Z1317 92),(R u110 (R u106 Z2366 106) 110),Z3432⟩,⟨⟨Z539,Z4156,Z539,Z539⟩,(R u27 Z1560 27),Z2633,Z3716⟩,⟨Z812,Z1811,Z2813,Z3912⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4008,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1131 21),Z2048,Z3246⟩,⟨⟨Z400,Z4097,Z400,Z400⟩,(R u92 Z1437 92),Z2392,Z3506⟩,⟨(R (R Z589 u28 28) u44 44),Z1606,Z2655,Z3784⟩,⟨Z883,Z1857,Z2854,Z3930⟩⟩,⟨⟨⟨Z141,(R Z4026 u114 114),Z141,Z141⟩,Z1180,(R u121 Z2102 121),Z3300⟩,⟨⟨Z460,Z4124,Z460,Z460⟩,Z1496,Z2426,Z3570⟩,⟨Z656,(R u101 (R u65 Z1698 65) 101),Z2681,Z3832⟩,⟨(R u27 Z956 27),(R u101 (R Z1904 u69 69) 101),Z2906,Z3949⟩⟩,⟨⟨⟨Z173,Z4044,Z173,Z173⟩,Z1216,(R (R Z2219 u108 108) u123 123),Z3322⟩,⟨⟨Z502,Z4140,Z502,Z502⟩,Z1532,(R u110 Z2476 110),Z3645⟩,⟨(R Z749 u16 16),Z1774,Z2764,Z3884⟩,⟨(R Z1015 u28 28),(R u37 Z1971 37),(R u58 (R u57 Z2951 57) 58),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3973 u114 114),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1044 21),(R u101 Z1988 101),(R u92 Z3096 92)⟩,⟨⟨Z179,Z4049,Z179,Z179⟩,Z1223,(R (R (R Z2299 u41 41) u46 46) u61 61),Z3331⟩,⟨⟨Z512,(R Z4145 u114 114),Z512,Z512⟩,Z1543,(R Z2564 u49 49),Z3656⟩,⟨Z772,Z1788,Z2771,Z3897⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3993,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1085 21),Z2028,(R Z3206 u122 122)⟩,⟨⟨Z331,Z4083,Z331,Z331⟩,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R u110 (R u106 Z2373 106) 110),Z3439⟩,⟨⟨Z551,Z4161,Z551,Z551⟩,(R u27 Z1572 27),(R Z2644 u123 123),Z3733⟩,⟨Z823,Z1822,Z2832,Z3917⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4013,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1144 21),Z2054,(R Z3262 u123 123)⟩,⟨⟨Z405,Z4102,Z405,Z405⟩,(R u92 (R Z1445 u91 91) 92),Z2411,Z3514⟩,⟨(R u92 Z599 92),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2660,Z3816⟩,⟨Z899,(R Z1869 u108 108),Z2878,Z3935⟩⟩,⟨⟨⟨Z152,Z4031,Z152,Z152⟩,Z1191,(R u110 (R u106 Z2161 106) 110),Z3306⟩,⟨⟨(R Z484 u42 42),Z4129,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1511,Z2432,Z3579⟩,⟨Z677,Z1725,Z2693,Z3862⟩,⟨(R Z984 u91 91),(R u110 (R u101 Z1933 101) 110),Z2911,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3977,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1062 85),(R u101 Z1998 101),(R u121 Z3138 121)⟩,⟨⟨Z186,Z4069,Z186,Z186⟩,Z1230,(R u101 Z2316 101),Z3339⟩,⟨⟨Z519,Z4149,Z519,Z519⟩,Z1550,(R (R Z2616 u49 49) u59 59),Z3663⟩,⟨Z776,Z1798,Z2794,Z3903⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3999,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1106 85),Z2033,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z336,(R Z4087 u114 114),Z336,Z336⟩,(R (R u27 (R Z1367 u25 25) 27) u59 59),Z2383,Z3467⟩,⟨⟨(R Z562 u91 91),Z4165,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1588,Z2648,Z3760⟩,⟨Z829,(R Z1842 u44 44),Z2840,Z3921⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4017,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1158 85),Z2058,Z3293⟩,⟨⟨(R u65 Z434 65),Z4107,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1461 21),Z2416,Z3521⟩,⟨Z618,Z1642,Z2664,Z3824⟩,⟨(R Z932 u114 114),(R u101 Z1890 101),(R Z2885 u64 64),Z3939⟩⟩,⟨⟨⟨Z158,Z4036,Z158,Z158⟩,Z1197,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3314⟩,⟨⟨Z491,(R Z4133 u114 114),Z491,Z491⟩,Z1515,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3615⟩,⟨(R u110 Z713 110),Z1751,(R u37 (R u21 Z2710 21) 37),Z3868⟩,⟨Z996,(R u110 (R u101 Z1939 101) 110),(R u121 Z2942 121),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3981,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1068 85),Z2011,Z3158⟩,⟨⟨Z285,Z4073,Z285,Z285⟩,Z1288,(R u110 (R u106 Z2361 106) 110),Z3359⟩,⟨⟨(R u27 Z528 27),Z4153,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1557,Z2626,Z3672⟩,⟨Z808,Z1808,Z2806,Z3909⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4003,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1128,Z2045,Z3239⟩,⟨⟨Z353,Z4092,Z353,Z353⟩,(R u92 Z1434 92),Z2388,Z3500⟩,⟨Z567,(R Z1600 u91 91),Z2652,Z3764⟩,⟨(R u85 (R u65 Z868 65) 85),Z1847,Z2850,Z3926⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4022,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1168 85),(R u121 (R u106 Z2093 106) 121),Z3297⟩,⟨⟨(R u65 Z450 65),Z4111,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1487 85),Z2421,Z3545⟩,⟨Z645,(R u37 (R u1 Z1666 1) 37),Z2678,Z3829⟩,⟨(R u27 Z945 27),(R u101 Z1896 101),Z2898,Z3944⟩⟩,⟨⟨⟨Z162,Z4041,Z162,Z162⟩,Z1202,Z2211,Z3318⟩,⟨⟨(R u106 Z498 106),Z4137,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1525,(R u110 Z2464 110),Z3619⟩,⟨Z724,Z1765,(R u101 (R u85 Z2745 85) 101),Z3880⟩,⟨(R Z1011 u28 28),(R u37 Z1961 37),(R u58 (R u57 Z2947 57) 58),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3987,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1076,Z2020,(R u110 Z3194 110)⟩,⟨⟨Z289,Z4077,Z289,Z289⟩,(R u92 Z1326 92),(R u110 (R u106 Z2367 106) 110),Z3433⟩,⟨⟨Z542,Z4157,Z542,Z542⟩,Z1562,Z2636,Z3719⟩,⟨Z813,Z1813,Z2814,Z3913⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4009,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1132 21),Z2049,Z3257⟩,⟨⟨Z401,Z4098,Z401,Z401⟩,(R u92 Z1438 92),Z2394,Z3508⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1608,Z2656,Z3787⟩,⟨Z894,Z1860,Z2855,Z3931⟩⟩,⟨⟨⟨Z147,Z4027,Z147,Z147⟩,Z1182,(R u121 Z2106 121),Z3301⟩,⟨⟨Z462,(R Z4125 u114 114),Z462,Z462⟩,Z1500,Z2427,Z3572⟩,⟨(R Z668 u69 69),(R u101 (R u65 Z1703 65) 101),Z2682,Z3854⟩,⟨Z959,Z1905,Z2907,Z3951⟩⟩,⟨⟨⟨Z174,Z4045,Z174,Z174⟩,Z1217,(R (R Z2220 u108 108) u123 123),Z3323⟩,⟨⟨(R u106 Z503 106),(R Z4141 u114 114),(R u106 Z503 106),(R u106 Z503 106)⟩,Z1533,(R u110 Z2477 110),Z3649⟩,⟨Z756,Z1775,Z2765,Z3885⟩,⟨(R u92 Z1020 92),Z1983,(R u58 (R u57 Z2953 57) 58),Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3974,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z180,Z4065,Z180,Z180⟩,Z1224,(R u110 (R u101 Z2304 101) 110),Z3333⟩,⟨⟨(R u27 Z515 27),(R Z4146 u114 114),(R u27 Z515 27),(R u27 Z515 27)⟩,Z1544,Z2594,Z3658⟩,⟨Z773,Z1791,Z2777,Z3899⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3994,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1103 85),Z2029,Z3211⟩,⟨⟨Z333,Z4084,Z333,Z333⟩,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R u110 (R u106 Z2374 106) 110),Z3458⟩,⟨⟨Z556,Z4162,Z556,Z556⟩,Z1582,(R Z2645 u123 123),Z3756⟩,⟨Z824,Z1825,Z2837,Z3918⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4014,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1145 21),Z2055,(R Z3263 u123 123)⟩,⟨⟨Z406,Z4104,Z406,Z406⟩,Z1447,Z2413,Z3515⟩,⟨(R u92 Z603 92),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2661,Z3820⟩,⟨Z906,(R Z1870 u108 108),(R Z2880 u64 64),Z3936⟩⟩,⟨⟨⟨Z155,Z4032,Z155,Z155⟩,Z1193,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3307⟩,⟨⟨Z486,Z4130,Z486,Z486⟩,Z1512,Z2435,Z3602⟩,⟨(R (R Z694 u16 16) u46 46),Z1728,(R Z2695 u114 114),Z3863⟩,⟨(R Z986 u91 91),(R u101 Z1935 101),(R u121 Z2939 121),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3978,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1064 85),(R u101 Z1999 101),(R u121 Z3143 121)⟩,⟨⟨Z188,Z4070,Z188,Z188⟩,(R u121 Z1268 121),(R u101 Z2317 101),Z3341⟩,⟨⟨(R u27 Z520 27),Z4150,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1553,(R (R Z2618 u49 49) u59 59),Z3665⟩,⟨Z804,Z1799,Z2795,Z3905⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4000,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1108 85),Z2042,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z344,(R Z4088 u114 114),Z344,Z344⟩,(R u92 Z1431 92),Z2385,Z3488⟩,⟨⟨(R Z563 u91 91),Z4166,(R Z563 u91 91),(R Z563 u91 91)⟩,Z1589,Z2649,Z3761⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1843 u44 44),Z2841,Z3922⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4019,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1159 85),Z2061,Z3294⟩,⟨⟨(R u65 Z443 65),Z4108,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1475 85),Z2417,Z3522⟩,⟨Z621,(R u92 Z1643 92),Z2665,Z3825⟩,⟨Z936,(R u101 Z1892 101),Z2886,Z3940⟩⟩,⟨⟨⟨Z159,Z4037,Z159,Z159⟩,Z1199,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3315⟩,⟨⟨(R u106 Z492 106),Z4134,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1516,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3616⟩,⟨(R u110 Z715 110),(R u106 Z1753 106),(R u37 (R u21 Z2716 21) 37),Z3873⟩,⟨Z999,(R u110 (R u101 Z1940 101) 110),(R u121 Z2943 121),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3982,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1069 85),Z2016,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z286,Z4074,Z286,Z286⟩,(R (R Z1309 u25 25) u28 28),(R u110 (R u106 Z2362 106) 110),Z3388⟩,⟨⟨(R u27 Z531 27),Z4154,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u27 Z1558 27),Z2630,Z3680⟩,⟨Z810,Z1809,Z2811,(R Z3910 u114 114)⟩⟩,⟨⟨⟨Z87,Z4004,Z87,Z87⟩,Z1129,Z2046,Z3240⟩,⟨⟨Z372,Z4095,Z372,Z372⟩,(R u92 Z1435 92),Z2389,Z3501⟩,⟨(R (R Z586 u16 16) u28 28),(R Z1601 u91 91),Z2653,Z3776⟩,⟨(R u85 (R u65 Z873 65) 85),Z1848,Z2851,Z3927⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4024,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),(R u121 (R u106 Z2096 106) 121),Z3298⟩,⟨⟨Z455,Z4112,Z455,Z455⟩,(R u85 Z1488 85),Z2424,Z3546⟩,⟨Z647,(R u37 (R u1 Z1672 1) 37),Z2679,Z3830⟩,⟨(R u27 Z953 27),(R u101 Z1898 101),Z2902,Z3946⟩⟩,⟨⟨⟨Z164,(R Z4042 u114 114),Z164,Z164⟩,Z1205,Z2214,Z3319⟩,⟨⟨(R u106 Z500 106),Z4138,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1527,(R u110 Z2465 110),Z3620⟩,⟨(R Z745 u16 16),Z1770,(R u101 (R u85 Z2746 85) 101),Z3881⟩,⟨(R Z1013 u28 28),(R u37 Z1969 37),(R u58 (R u57 Z2948 57) 58),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3988,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1077 21),Z2022,(R u110 Z3198 110)⟩,⟨⟨(R Z298 u69 69),Z4078,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1339 u122 122),(R u110 (R u106 Z2368 106) 110),Z3434⟩,⟨⟨Z543,Z4158,Z543,Z543⟩,Z1563,Z2639,Z3721⟩,⟨Z814,Z1814,Z2815,Z3914⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4010,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1133 21),Z2050,(R Z3258 u123 123)⟩,⟨⟨Z402,Z4099,Z402,Z402⟩,(R u92 Z1439 92),Z2399,Z3509⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R Z1627 u16 16) u28 28),Z2657,Z3789⟩,⟨Z896,(R Z1865 u108 108),Z2856,(R Z3932 u114 114)⟩⟩,⟨⟨⟨Z149,Z4028,Z149,Z149⟩,Z1187,(R u121 Z2109 121),Z3302⟩,⟨⟨Z470,Z4126,Z470,Z470⟩,Z1501,Z2428,Z3575⟩,⟨(R Z669 u69 69),(R u101 (R u65 Z1704 65) 101),Z2683,Z3858⟩,⟨Z969,(R u37 Z1911 37),Z2908,Z3952⟩⟩,⟨⟨⟨Z176,Z4046,Z176,Z176⟩,Z1218,(R (R Z2221 u108 108) u123 123),Z3325⟩,⟨⟨(R u106 Z504 106),(R Z4142 u114 114),(R u106 Z504 106),(R u106 Z504 106)⟩,Z1537,(R Z2486 u108 108),Z3651⟩,⟨Z758,Z1782,Z2766,Z3886⟩,⟨(R u92 Z1023 92),(R u101 Z1985 101),(R u58 (R u57 Z2955 57) 58),Z3969⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
