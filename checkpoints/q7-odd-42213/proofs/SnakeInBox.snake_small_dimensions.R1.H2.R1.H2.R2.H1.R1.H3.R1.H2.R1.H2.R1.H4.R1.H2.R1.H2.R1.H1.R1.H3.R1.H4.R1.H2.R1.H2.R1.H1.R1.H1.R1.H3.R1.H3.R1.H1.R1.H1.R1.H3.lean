import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s2676430 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1107989974220161174) (lf 2056419) (lf 15772467302)) (node (lf 15944596496389) (lf 1695949) (lf 3391773) (lf 15944596496389)) (node (lf 86321998758028) (lf 9076798001593970114710) (lf 13087473688) (lf 86321998758028)) (node (lf 128104984289445) (lf 130307766132933) (lf 13087703092) (lf 128104984289445))) (node (node (lf 2617368583) (lf 4228309023) (lf 16712130791) (lf 2617368583)) (node (lf 7822122132367603810436) (lf 15906611405) (lf 3375433) (lf 7822122132367603810436)) (node (lf 18143888220177) (lf 14967070875) (lf 116558702215196) (lf 18143888220177)) (node (lf 11611185293) (lf 9076870067985174806694) (lf 126456051843126) (lf 11611185293))) (node (node (lf 84122371432583) (lf 12953567408) (lf 2072701) (lf 84122371432583)) (node (lf 100615985504407) (lf 123709085556881) (lf 3539297) (lf 100615985504407)) (node (lf 99517413531813) (lf 139103322218701) (lf 125354929586206) (lf 99517413531813)) (node (lf 106114751783057) (lf 15638241449) (lf 14362894422) (lf 106114751783057))) (node (node (lf 96217938927759) (lf 1026932878448541828) (lf 8389599297) (lf 96217938927759)) (node (lf 1261021641035644936) (lf 990910679573217476) (lf 100065222246416) (lf 1261021641035644936)) (node (lf 96218610196615) (lf 123710025097375) (lf 16912449571) (lf 96218610196615)) (node (lf 1482805) (lf 1957999) (lf 125358687682646) (lf 1482805)))) (node (node (node (lf 1597575) (lf 12819325083) (lf 1728691) (lf 16644923512)) (node (lf 46732801187861) (lf 1695939) (lf 3424553) (lf 46732801187861)) (node (lf 87421577519247) (lf 136904298930391) (lf 125354526933016) (lf 87421577519247)) (node (lf 1044928033423917192) (lf 1044961022799544484) (lf 125356405981236) (lf 1044928033423917192))) (node (node (lf 11208351879) (lf 106115691372703) (lf 16577781943) (lf 11208351879)) (node (lf 47830433718291) (lf 14966989007) (lf 3293515) (lf 47830433718291)) (node (lf 53328528777233) (lf 53332555816989) (lf 126454307012636) (lf 53328528777233)) (node (lf 1433647) (lf 8121032807) (lf 138550679928886) (lf 1433647))) (node (node (lf 92918464454789) (lf 1728707) (lf 16980590812) (lf 92918464454789)) (node (lf 118209782161559) (lf 14430150867) (lf 3506535) (lf 118209782161559)) (node (lf 99517413499013) (lf 139103053652125) (lf 11274616867) (lf 99517413499013)) (node (lf 11879686313) (lf 1958123) (lf 1925315) (lf 11879686313))) (node (node (lf 792713258540826760) (lf 5839052807) (lf 3252619) (lf 792713258540826760)) (node (lf 118757524684948) (lf 990910679573102740) (lf 123154966773776) (lf 118757524684948)) (node (lf 127005338427527) (lf 1843297) (lf 13087604776) (lf 127005338427527)) (node (lf 99517749035156) (lf 1076488969238724782) (lf 136353804124246) (lf 99517749035156)))) (node (node (node (lf 10000343173) (lf 1126004372998078618) (lf 991317) (lf 10000343173)) (node (lf 117110136283283) (lf 1925339) (lf 3309867) (lf 117110136283283)) (node (lf 18144022470681) (lf 123709622493337) (lf 138548666662936) (lf 18144022470681)) (node (lf 1433773) (lf 1612345848116068390) (lf 136351522422836) (lf 1433773))) (node (node (lf 13356032135) (lf 864796144299262110) (lf 16712122600) (lf 13356032135)) (node (lf 47830433718279) (lf 16040845519) (lf 3359063) (lf 47830433718279)) (node (lf 53330676293657) (lf 123709890978005) (lf 92369580261406) (lf 53330676293657)) (node (lf 16040452263) (lf 7047258153) (lf 123158187999296) (lf 16040452263))) (node (node (lf 86321394720901) (lf 6778626117) (lf 909375) (lf 86321394720901)) (node (lf 100615985488007) (lf 14430134419) (lf 3416479) (lf 100615985488007)) (node (lf 810742502202318980) (lf 6510338079) (lf 1597475) (lf 810742502202318980)) (node (lf 12953460905) (lf 16980484325) (lf 117661971955796) (lf 12953460905))) (node (node (lf 936845489248239752) (lf 963883583311200390) (lf 3482023) (lf 936845489248239752)) (node (lf 50029859676187) (lf 188022327394326) (lf 138548129792016) (lf 50029859676187)) (node (lf 1035923583082487942) (lf 123709958095064) (lf 125355600674856) (lf 1035923583082487942)) (node (lf 170428463505446) (lf 1071986469257216176) (lf 15033262176) (lf 170428463505446)))) (node (node (node (lf 13221601413) (lf 4362592311) (lf 1024053) (lf 13221601413)) (node (lf 117110136316053) (lf 15906513101) (lf 3473719) (lf 117110136316053)) (node (lf 35736342749209) (lf 1117012018962530456) (lf 98966515908636) (lf 35736342749209)) (node (lf 1925307) (lf 9076870068535266394278) (lf 116560447045686) (lf 1925307))) (node (node (lf 22541666230281) (lf 12953567408) (lf 16980599003) (lf 22541666230281)) (node (lf 87421443301523) (lf 15101206735) (lf 3539287) (lf 87421443301523)) (node (lf 1351717) (lf 139103053766813) (lf 13087522846) (lf 1351717)) (node (lf 35737416622121) (lf 16712016103) (lf 15772155968) (lf 35737416622121))) (node (node (lf 918828891648401540) (lf 125908377247941) (lf 1024065) (lf 918828891648401540)) (node (lf 6715326495144419672198) (lf 121510599237829) (lf 86871082516496) (lf 6715326495144419672198)) (node (lf 30239724216359) (lf 123710025195735) (lf 15301640227) (lf 30239724216359)) (node (lf 12282405043) (lf 16980484269) (lf 15772319828) (lf 12282405043))) (node (node (lf 14161240211) (lf 1477237857080344584) (lf 3408153) (lf 14161240211)) (node (lf 120409073901723) (lf 8191327264458147414166) (lf 92369177608216) (lf 120409073901723)) (node (lf 10920940892388331929608) (lf 15504023779) (lf 138549740404776) (lf 10920940892388331929608)) (node (lf 1396149973036613654) (lf 2056439) (lf 126459138850916) (lf 1396149973036613654))))) (node (node (node (node (lf 1106053) (lf 1107986125593821334) (lf 2056403) (lf 136354877866086)) (node (lf 29139004497941) (lf 1679555) (lf 3522847) (lf 29139004497941)) (node (lf 120956816408724) (lf 123709622509781) (lf 116558433779736) (lf 120956816408724)) (node (lf 128104984289417) (lf 130307766132901) (lf 116560312827956) (lf 128104984289417))) (node (node (lf 10134560903) (lf 106115691405495) (lf 16712130775) (lf 10134560903)) (node (lf 7822230220957683957892) (lf 15906480269) (lf 3457353) (lf 7822230220957683957892)) (node (lf 35736342732825) (lf 14698569883) (lf 117658213859356) (lf 35736342732825)) (node (lf 15906218149) (lf 1908841) (lf 12214689846) (lf 15906218149))) (node (node (lf 92918464454791) (lf 1581232) (lf 139105067180253) (lf 92918464454791)) (node (lf 118208171548823) (lf 14027432081) (lf 3391845) (lf 118208171548823)) (node (lf 99517145063557) (lf 139103322218653) (lf 126454441230366) (lf 99517145063557)) (node (lf 12953460911) (lf 136904835899561) (lf 15033983072) (lf 12953460911))) (node (node (lf 113810124972175) (lf 1630279) (lf 8389402689) (lf 113810124972175)) (node (lf 1261025489527685128) (lf 990910679573217428) (lf 105562780467216) (lf 1261025489527685128)) (node (lf 100616656707719) (lf 122610245099679) (lf 98967321215016) (lf 100616656707719)) (node (lf 1387141674136010772) (lf 16040911055) (lf 126458199326806) (lf 1387141674136010772)))) (node (node (node (lf 1597587) (lf 16845889723) (lf 1126035161941164210) (lf 16913358972)) (node (lf 99516071190675) (lf 1794255) (lf 3457321) (lf 99516071190675)) (node (lf 999886538786652302) (lf 123709622509721) (lf 126454038577176) (lf 999886538786652302)) (node (lf 1044931881915957384) (lf 1062975421309026468) (lf 126455917625396) (lf 1044931881915957384))) (node (node (lf 13355835527) (lf 106115691307167) (lf 16577650871) (lf 13355835527)) (node (lf 30238650343447) (lf 16040730831) (lf 3342667) (lf 30238650343447)) (node (lf 53330676293661) (lf 68725987057749) (lf 136349911810076) (lf 53330676293661)) (node (lf 11879702695) (lf 66527500754985) (lf 13087801408) (lf 11879702695))) (node (node (lf 92919001325701) (lf 1859779) (lf 139105000063196) (lf 92919001325701)) (node (lf 100615985488019) (lf 14698586323) (lf 3539303) (lf 100615985488019)) (node (lf 125906229502117) (lf 1826911) (lf 12080021539) (lf 125906229502117)) (node (lf 106114751766673) (lf 1925347) (lf 16643981379) (lf 106114751766673))) (node (node (lf 936828446616682632) (lf 127008023109831) (lf 3293443) (lf 936828446616682632)) (node (lf 118757524684936) (lf 1761367) (lf 125353990062096) (lf 118757524684936)) (node (lf 127005875298439) (lf 12986944728738600452128) (lf 116559507521576) (lf 127005875298439)) (node (lf 99517749035156) (lf 15906709681) (lf 138552827412566) (lf 99517749035156)))) (node (node (node (lf 11074084997) (lf 35738221977629) (lf 991285) (lf 11074084997)) (node (lf 99516339658901) (lf 1053962173398220994) (lf 3391797) (lf 99516339658901)) (node (lf 35736342749213) (lf 136903762026649) (lf 86871887822876) (lf 35736342749213)) (node (lf 1532077) (lf 128108608413863) (lf 138550545711156) (lf 1532077))) (node (node (lf 1122313) (lf 860289795624386718) (lf 16712122584) (lf 1122313)) (node (lf 47832447000599) (lf 8781650092566125265038) (lf 3408215) (lf 47832447000599)) (node (lf 53330676293649) (lf 139103322218715) (lf 98966650126366) (lf 53330676293649)) (node (lf 16040583343) (lf 8121032745) (lf 125357211287616) (lf 16040583343))) (node (node (lf 95117487743109) (lf 6778691653) (lf 778303) (lf 95117487743109)) (node (lf 118208171532423) (lf 8043744303020015894674) (lf 3383707) (lf 118208171532423)) (node (lf 1026915284316102788) (lf 6376087639) (lf 14227767331) (lf 1026915284316102788)) (node (lf 11879653521) (lf 15906676941) (lf 123159530176596) (lf 11879653521))) (node (node (lf 10134659219) (lf 1035941177349128326) (lf 3547567) (lf 10134659219)) (node (lf 102815008792731) (lf 1540282755446259734) (lf 85772107743256) (lf 102815008792731)) (node (lf 1384489) (lf 123709958095056) (lf 126455112319016) (lf 1384489)) (node (lf 170428463505430) (lf 130857723101360) (lf 15772418144) (lf 170428463505430)))) (node (node (node (lf 11074183301) (lf 4362592287) (lf 827477) (lf 11074183301)) (node (lf 99516339626117) (lf 14832738501) (lf 3506487) (lf 99516339626117)) (node (lf 53328528793625) (lf 1117015867454570648) (lf 100066027552796) (lf 53328528793625)) (node (lf 128655344124076) (lf 8781695141208057757862) (lf 117659958689846) (lf 128655344124076))) (node (node (lf 1677860873) (lf 12953567408) (lf 16980598971) (lf 1677860873)) (node (lf 100615582834835) (lf 123709085573265) (lf 3318163) (lf 100615582834835)) (node (lf 29140078370853) (lf 123709890928845) (lf 116558836432926) (lf 29140078370853)) (node (lf 35737416605737) (lf 15638257833) (lf 136352327729216) (lf 35737416605737))) (node (node (lf 918828892453707908) (lf 125907840311429) (lf 991329) (lf 918828892453707908)) (node (lf 1253401) (lf 121510599237781) (lf 9663963152) (lf 1253401)) (node (lf 56628540153895) (lf 123710025195679) (lf 15435874339) (lf 56628540153895)) (node (lf 12550840499) (lf 139104127590573) (lf 136353669906516) (lf 12550840499))) (node (node (lf 1220629) (lf 1477237857751449608) (lf 3473689) (lf 1220629)) (node (lf 981886983818403986) (lf 9076798002144061571222) (lf 98966247473176) (lf 981886983818403986)) (node (lf 10920940892388331913224) (lf 1053968771944571074) (lf 100067638165556) (lf 10920940892388331913224)) (node (lf 135802505322647) (lf 2023651) (lf 15772450916) (lf 135802505322647))))) (node (node (node (node (lf 1597573) (lf 1107989974220062870) (lf 2056371) (lf 138553901154406)) (node (lf 46731190542357) (lf 1794253) (lf 3309863) (lf 46731190542357)) (node (lf 120956816359564) (lf 136903762043093) (lf 117657945423896) (lf 120956816359564)) (node (lf 792726454291169416) (lf 1062977070778040516) (lf 117659824472116) (lf 792726454291169416))) (node (node (lf 11208302727) (lf 106115691405471) (lf 16712130743) (lf 11208302727)) (node (lf 1237015) (lf 1695823) (lf 3490121) (lf 1237015)) (node (lf 53328528777241) (lf 9224371956933029675162) (lf 123155772080156) (lf 53328528777241)) (node (lf 15906218125) (lf 7047274597) (lf 15772074038) (lf 15906218125))) (node (node (lf 92919001325703) (lf 1614019) (lf 139105000063196) (lf 92919001325703)) (node (lf 100615582834823) (lf 15101206673) (lf 3359079) (lf 100615582834823)) (node (lf 125906229469349) (lf 139103053717709) (lf 136350046027806) (lf 125906229469349)) (node (lf 11879702673) (lf 16712016041) (lf 15302418532) (lf 11879702673))) (node (node (lf 113811198713999) (lf 5839118407) (lf 8120967233) (lf 113811198713999)) (node (lf 1261025489527668744) (lf 972894631594852500) (lf 13087408144) (lf 1261025489527668744)) (node (lf 127005875314855) (lf 122609976598687) (lf 100066832859176) (lf 127005875314855)) (node (lf 12148162724) (lf 16040911023) (lf 14362173526) (lf 12148162724)))) (node (node (node (lf 106662426886276) (lf 12550824091) (lf 1024121) (lf 138555109113976)) (node (lf 117108257235091) (lf 1925327) (lf 3522857) (lf 117108257235091)) (node (lf 999903581552459926) (lf 136903762043033) (lf 15771828248) (lf 999903581552459926)) (node (lf 1044931881915941000) (lf 1062977070777794724) (lf 12080472116) (lf 1044931881915941000))) (node (node (lf 11208417415) (lf 105015911309471) (lf 2039929) (lf 11208417415)) (node (lf 47830836387863) (lf 14966972615) (lf 3391829) (lf 47830836387863)) (node (lf 35736342700049) (lf 53332555767837) (lf 138548935098396) (lf 35736342700049)) (node (lf 12819243183) (lf 7047274537) (lf 116561118134336) (lf 12819243183))) (node (node (lf 756683911430455428) (lf 1613893) (lf 16980476124) (lf 756683911430455428)) (node (lf 118208171532435) (lf 14295916691) (lf 3482023) (lf 118208171532435)) (node (lf 125905692565637) (lf 6510338135) (lf 12214255651) (lf 125905692565637)) (node (lf 12953460909) (lf 2056427) (lf 16644595832) (lf 12953460909))) (node (node (lf 936845489248256140) (lf 118211393151111) (lf 3326211) (lf 936845489248256140)) (node (lf 118757524668552) (lf 188022797295686) (lf 15771762704) (lf 118757524668552)) (node (lf 819750800968704134) (lf 123710025212121) (lf 117659019165736) (lf 819750800968704134)) (node (lf 12148048020) (lf 130857723298000) (lf 125359358771296) (lf 12148048020)))) (node (node (node (lf 13221568645) (lf 1564735) (lf 1024101) (lf 13221568645)) (node (lf 99516071190661) (lf 14027432133) (lf 3359031) (lf 99516071190661)) (node (lf 53328528793629) (lf 136904298930329) (lf 10469269532) (lf 53328528793629)) (node (lf 1925293) (lf 131407143297191) (lf 105565330604086) (lf 1925293))) (node (node (lf 1677795335) (lf 1581121) (lf 136905708339416) (lf 1677795335)) (node (lf 47832446984211) (lf 1712209) (lf 3473751) (lf 47832446984211)) (node (lf 303139) (lf 123709890977949) (lf 100066161770526) (lf 303139)) (node (lf 8781505959783715618958) (lf 15638257893) (lf 126456722931776) (lf 8781505959783715618958))) (node (node (lf 95118293082253) (lf 5704818693) (lf 1024121) (lf 95118293082253)) (node (lf 118209782210711) (lf 1744981) (lf 83572547584016) (lf 118209782210711)) (node (lf 1026919682631049348) (lf 6376054863) (lf 14362001443) (lf 1026919682631049348)) (node (lf 12953460881) (lf 15906676909) (lf 125358553464916) (lf 12953460881))) (node (node (lf 14161191059) (lf 1035945575395639430) (lf 3383707) (lf 14161191059)) (node (lf 120407194837147) (lf 1540282755446259734) (lf 86871619387416) (lf 120407194837147)) (node (lf 10920940892388331929636) (lf 123709958062288) (lf 15771959336) (lf 10920940892388331929636)) (node (lf 170427993604118) (lf 130857454665904) (lf 136354475212896) (lf 170427993604118)))) (node (node (node (lf 13221666949) (lf 4228341815) (lf 827445) (lf 13221666949)) (node (lf 117110136348821) (lf 15906480325) (lf 3522871) (lf 117110136348821)) (node (lf 35736342749201) (lf 1117015867454554264) (lf 105563585773596) (lf 35736342749201)) (node (lf 11879686309) (lf 9076843046387410583718) (lf 123157516910646) (lf 11879686309))) (node (node (lf 2751602697) (lf 1581246) (lf 16846119099) (lf 2751602697)) (node (lf 118207768879251) (lf 14027448465) (lf 3440993) (lf 118207768879251)) (node (lf 29139809902597) (lf 139103322218709) (lf 117658348077086) (lf 29139809902597)) (node (lf 35737416572945) (lf 136904835915945) (lf 138551351017536) (lf 35737416572945))) (node (node (lf 1171471) (lf 125908377182341) (lf 991297) (lf 1171471)) (node (lf 10330320810210796666888) (lf 119311307415701) (lf 92368640737296) (lf 10330320810210796666888)) (node (lf 88858040197222780681601030) (lf 123710025162959) (lf 1925155) (lf 88858040197222780681601030)) (node (lf 12148170899) (lf 130307497500845) (lf 138552693194836) (lf 12148170899))) (node (node (lf 15944596496403) (lf 1477237857751433224) (lf 3490073) (lf 15944596496403)) (node (lf 1286173) (lf 9076770979996205891734) (lf 100065759117336) (lf 1286173)) (node (lf 128104447402149) (lf 1876069) (lf 105565196386356) (lf 128104447402149)) (node (lf 855784546461073558) (lf 2023635) (lf 136354743648356) (lf 855784546461073558))))) (node (node (node (node (lf 1204359) (lf 9076653868811560468630) (lf 1859763) (lf 16643981419)) (node (lf 46732801155093) (lf 1925325) (lf 3375401) (lf 46732801155093)) (node (lf 86441664369572614550765582) (lf 119311441764505) (lf 123155503644696) (lf 86441664369572614550765582)) (node (lf 1044931881915957412) (lf 1062977070778040484) (lf 123157382692916) (lf 1044931881915957412))) (node (node (lf 13355786375) (lf 106115691372719) (lf 16577781975) (lf 13355786375)) (node (lf 30238247673875) (lf 14027448519) (lf 3539273) (lf 30238247673875)) (node (lf 35736342732817) (lf 1810525) (lf 125354795368476) (lf 35736342732817)) (node (lf 1062946280693858444) (lf 57731273498665) (lf 136351656640566) (lf 1062946280693858444))) (node (node (lf 84122371432581) (lf 1630403) (lf 16980590828) (lf 84122371432581)) (node (lf 118207768879239) (lf 1008921229322190992) (lf 3457383) (lf 118207768879239)) (node (lf 125905424130181) (lf 139103053717661) (lf 138549069316126) (lf 125905424130181)) (node (lf 97318390276241) (lf 1941739) (lf 15436636262) (lf 97318390276241))) (node (node (lf 113810124955783) (lf 6912925767) (lf 3227907) (lf 113810124955783)) (node (lf 84122707067016) (lf 990909030104334484) (lf 116557896908816) (lf 84122707067016)) (node (lf 127005875364007) (lf 1008928926708908190) (lf 105564391079976) (lf 127005875364007)) (node (lf 12148162708) (lf 16040714415) (lf 15772336214) (lf 12148162708)))) (node (node (node (lf 9463472261) (lf 16845856923) (lf 991333) (lf 9463472261)) (node (lf 99516339626131) (lf 1794243) (lf 3244331) (lf 99516339626131)) (node (lf 999903581552427150) (lf 136904298930389) (lf 136349643374616) (lf 999903581552427150)) (node (lf 10994736881380318609442) (lf 1612349146718330950) (lf 15772057652) (lf 10994736881380318609442))) (node (node (lf 13355901063) (lf 105015642808479) (lf 136905708339416) (lf 13355901063)) (node (lf 30238247673863) (lf 16040714439) (lf 3539285) (lf 30238247673863)) (node (lf 53328528744465) (lf 68725987057693) (lf 10603487262) (lf 53328528744465)) (node (lf 12819226791) (lf 8121032805) (lf 117660629778496) (lf 12819226791))) (node (node (lf 756688309476966532) (lf 5704884293) (lf 909407) (lf 756688309476966532)) (node (lf 118209782145171) (lf 14698602707) (lf 3449251) (lf 118209782145171)) (node (lf 125906229436549) (lf 53332690001951) (lf 12885426211) (lf 125906229436549)) (node (lf 11879686289) (lf 1941613) (lf 16913031292) (lf 11879686289))) (node (node (lf 936845489248256136) (lf 127008023044231) (lf 3350935) (lf 936845489248256136)) (node (lf 32437673631771) (lf 188022797295638) (lf 136349106503696) (lf 32437673631771)) (node (lf 1035927981531660455) (lf 1013431976714764496) (lf 123156577386536) (lf 1035927981531660455)) (node (lf 1499191) (lf 130857723297968) (lf 126458870415456) (lf 1499191)))) (node (node (node (lf 11074117765) (lf 35738356211743) (lf 1024085) (lf 11074117765)) (node (lf 117108257235077) (lf 14832771277) (lf 3408183) (lf 117108257235077)) (node (lf 18144022437905) (lf 1008925627905638552) (lf 92369446043676) (lf 18144022437905)) (node (lf 1925295) (lf 9076870068535266394310) (lf 13087719478) (lf 1925295))) (node (node (lf 1677795333) (lf 4362575921) (lf 16712007896) (lf 1677795333)) (node (lf 47832447049751) (lf 6510223377) (lf 3490135) (lf 47832447049751)) (node (lf 319523) (lf 139103053766869) (lf 105563719991326) (lf 319523)) (node (lf 1450033) (lf 136904835916005) (lf 12885778496) (lf 1450033))) (node (node (lf 112710479126669) (lf 6778560517) (lf 1024097) (lf 112710479126669)) (node (lf 118209782145159) (lf 1531274456545656852) (lf 85771570872336) (lf 118209782145159)) (node (lf 1368103) (lf 6376054815) (lf 15033172003) (lf 1368103)) (node (lf 7084346957107568115856) (lf 16980484301) (lf 126458065109076) (lf 7084346957107568115856))) (node (node (lf 14161207443) (lf 1477237857751449668) (lf 3375385) (lf 14161207443)) (node (lf 120407194820755) (lf 9076798002144061571270) (lf 10200834072) (lf 120407194820755)) (node (lf 10920940888539839889416) (lf 123709823844560) (lf 136350717116456) (lf 10920940888539839889416)) (node (lf 1396149973036613654) (lf 129757943038128) (lf 138553498501216) (lf 1396149973036613654)))) (node (node (node (lf 13221798021) (lf 4228309039) (lf 696373) (lf 13221798021)) (node (lf 117110136283269) (lf 13758931085) (lf 3547567) (lf 117110136283269)) (node (lf 53330676293663) (lf 14967087323) (lf 13087506460) (lf 53330676293663)) (node (lf 15906250925) (lf 9076870068535266164902) (lf 125356540198966) (lf 15906250925))) (node (node (lf 2751668233) (lf 12953567408) (lf 1135045110511911098) (lf 2751668233)) (node (lf 87421443301511) (lf 15101206733) (lf 3514795) (lf 87421443301511)) (node (lf 55528894308389) (lf 123709890928797) (lf 123155906297886) (lf 55528894308389)) (node (lf 11879702697) (lf 16712016101) (lf 14228676692) (lf 11879702697))) (node (node (lf 87420906365063) (lf 954875284410613892) (lf 794689) (lf 87420906365063)) (node (lf 1261025489527685140) (lf 121510330671253) (lf 98965710602256) (lf 1261025489527685140)) (node (lf 100617059377319) (lf 123710025162911) (lf 16643981347) (lf 100617059377319)) (node (lf 12550856883) (lf 9298226494919463764140) (lf 123159664394326) (lf 12550856883))) (node (node (lf 29138736029715) (lf 12175328519692063703106) (lf 3522841) (lf 29138736029715)) (node (lf 85837127663781805736280084) (lf 9076798002144061472918) (lf 105563317338136) (lf 85837127663781805736280084)) (node (lf 128104984289447) (lf 13134568226422339960868) (lf 12080144436) (lf 128104984289447)) (node (lf 1107989974220161190) (lf 2023603) (lf 138553766936676) (lf 1107989974220161190))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x812307c26705d9 0x12f20fec1fd07fe 0x5240f64205899e 0x76410041498136) (w 0x130e26884c2897b 0x11dc23a84b105e5 0xd3c308c0e3099f 0x12c626984b0869f)) (q (w 0x12d423884c70721 0xeb40ad82f308e3 0x134c24a461384ce 0x7cc30bc4770c2b) (w 0x21c30dc0df0c33 0x87c0ac81f08c3b 0x87e05980de82b3 0xb8c1e8801d04c1))) (q (q (w 0xb2c21c844505c2 0x188625884768c3f 0xec071862385de 0x111420182e28c4b) (w 0x18a605b81f28c4f 0xbe617c83fd05fd 0xbfe2c983d10b11 0x66a315c3f90889)) (q (w 0x1202112c2250456 0x264171448189a2 0x131c26684b48c5b 0x12b626884ac8c5f) (w 0x79a318c3d10709 0x744121463387fe 0x18de21284348c6b 0x18e62c880990bb5)))) (q (q (q (w 0x111a31dc3d10899 0x2642c9463d880a 0x12ec254463f8bba 0x12460c7827f0922) (w 0x10ca254c4230865 0x115c3064641884a 0x19160ee81e68c87 0x74411d46478122)) (q (w 0x192e16482e28c93 0x66a326c43b0335 0x1734006464f833a 0x19461eb844c8b9b) (w 0xd7c17c46538692 0x195e26984c48cab 0x80a32cc3d107d9 0xdba32dc3fd0812))) (q (q (w 0x11742d8465d8682 0x19861a184488cbf 0x79a29cc5390019 0x8640f8466383b2) (w 0x199e0d582388ccb 0x10f42054669835e 0x19b61a682ec8cd7 0x1352337c11f09e9)) (q (w 0x10842184671807a 0x11b21c9c3930ce7 0x77c205446d88de 0x12de25f84b688df) (w 0x23c32246758936 0x19de111823c8c8b 0xbca33cc305085d 0x19d40fa467b8cea))))) (q (q (q (q (w 0x19fe05982f30cfb 0x12921a7c0ad069d 0x11cc23f44a5897e 0x1462340c0e508ff) (w 0x119c0004683810a 0xa641ef446788d2 0xfd21efc3ef07ea 0x3cc0864469856a)) (q (w 0x43601c80e281e7 0x1a161a683510a79 0x1622335c2cf0cd5 0x7640f2468784a6) (w 0x81610284888d13 0x1272244c4730919 0x52c344447388e6 0x63e247818e891b))) (q (q (w 0x11e2247c0f50649 0x79a249c49309a2 0x88430e449d8036 0x117c2be44d18156) (w 0x128e26684a28c3b 0x21c341468b88f6 0x1a361ed83868d07 0x159a347c0ab03ed)) (q (w 0x49428e469188be 0x88434746938262 0x122e266848a8d1f 0x1884178469588f6) (w 0x1a66059821f0d2f 0xd3a33ec67d05e1 0x2b429a434f8236 0x1a7622f85ac8d37)))) (q (q (q (w 0x177234fc25d0711 0xec40bb46a188ae 0x12540fa46a3827e 0x1a2c071447588ea) (w 0x73e0e7806c8d17 0x121a352c34d0ad9 0x125624a84d389a6 0xbea353c30d085d)) (q (w 0x83420546a98592 0x19d4178420d841e 0x1dc169420f83f2 0x214091869880ef) (w 0x1aae16482e48d33 0x5e234ac69501c9 0x6740a946ad807e 0x794121809b0d5f))) (q (q (w 0x67412146b183ce 0x1ac635880a08d67 0xf2c2e480770815 0xbca03bc3cd0522) (w 0x79235ac26706ae 0xfe41ff84470706 0x10c21c1c4370866 0xc2425446b7877e)) (q (w 0x10140ce81e48d73 0x90235dc19f088e 0x127434446bd83aa 0x734121449d83b2) (w 0x3bc07884908d7f 0x3c6187843281df 0x1084248c3b90861 0x6440c982308d83)))))) (q (q (q (q (q (w 0x1b161ae82f68d87 0x1ace0cd86b30d11 0x1732363c3030d55 0x1ec0f346c9819e) (w 0x1b3620d85b28d97 0x64c0ed815303c9 0xbc01882028327 0x1b4600f81528d9f)) (q (w 0x10ca369c02501d5 0x4c0f446d5862a 0x7e236bc09501da 0xc5421b41f98932) (w 0x70c33b819a8db3 0x89233bc243039a 0x2dc0fc46db8d7e 0x1b6c11e41f98442))) (q (q (w 0x131e26684c68db7 0xdd2266c2b906e9 0x131236ec2b906ba 0xd5c2a344c589a6) (w 0x29410144d38bd6 0x108421946df82ae 0x3a2371c3150dc3 0x892372c0eb0022)) (q (w 0x1b9e11e82430396 0x1ba6224840503cd 0x66a375c16703fd 0xc0c35446ed8446) (w 0x4400981ec8d53 0x10a403984bc8ddf 0x1bce20885dc8de3 0xf4422346f5881a)))) (q (q (q (w 0x88c11386b28def 0x193e0d6864e8d67 0x79c0f681db0486 0x1bee04c82e48df3) (w 0x7a237ec40703c9 0xb2437d46ff880e 0x1c0e14c83768e03 0xe72236c46d0001)) (q (w 0x1c161bc83b5084e 0x7fa383c03d04f9 0x182a333c2270cce 0x99c107470988aa) (w 0x1c2e030810e841f 0x7fa386c14f03d1 0x6bc101470f8362 0x66c0d7c1d9097a))) (q (q (w 0x1c4e1fc843b0e23 0x1baa38ac4550b79 0x10a425e46eb8852 0x1c6600b81048e2f) (w 0x90238dc2670721 0xa4034471d836e 0x1d4205471f804a 0x90611282408e43)) (q (w 0x282391c41b0a11 0x7fa392c0070006 0xc543204727805a 0x1cae19e82e28e53) (w 0x19da396c4550b25 0xe5a397c5bb0c12 0x54172473186f2 0xff404b80ed0e67))))) (q (q (q (q (w 0x120e24f84828e6b 0x7a224fc0c101d1 0x10241ec83d10da2 0xcf431682e90c4e) (w 0x16a2368c0990622 0xe2a39bc547016e 0xf1c22347398802 0x8f40f386f9080a)) (q (w 0x5c0d081528df3 0x10fe1e6843e802f 0x9ca1f4c3c907d1 0x92c1bd4273848e) (w 0x9c6123827086f7 0x97a169c24905a5 0x914130425f848a 0x9d6123827484c3))) (q (q (w 0x19e239dc4250979 0x109421846798846 0x1c0618387008e7b 0x1c6a0aec13702b9) (w 0x2b435a473f874a 0x187e147861e8d6b 0x9fa000c46b0001 0x12fc23e427f8956)) (q (w 0x625d800088d7 0x3223ec5c90019 0x92400642898512 0x916122800c8493) (w 0x32255c5510019 0x92c0064247848e 0xa0e141800c8497 0x32147c28f0019)))) (q (q (q (w 0x171400644bb8ad2 0x15462df800c897f 0x322b4c5ab0019 0x170400645ab8b9e) (w 0x165e2cb800c8b7f 0x322e0c5c70019 0x170c00645018a02 0x16062c0800c8b87)) (q (w 0x32272c4e50019 0x2c149400d8a3e 0x1600282928017 0x187a004c0090525) (w 0x2c2e64293850a 0x147e30480050012 0x171606280bb0b99 0xe722e3c2170c51))) (q (q (w 0x11cc0f945c98852 0x5140ee81e88b9f 0x104420785d48c3f 0x1d0e133858a8e83) (w 0x17fa0a1c14303d1 0x10362068745881e 0x16223a3c2b906dd 0x1bb23a4c40f0826)) (q (w 0x90c11e81c10396 0x1d2e00d81e48ddb 0x66c0c9c19303b6 0x90c11e86bb035a) (w 0x5c082474d8df2 0x11240cf864c8e9f 0xc14219419f889a 0x54a3a8c4230c9b))))))) (q (q (q (q (q (q (w 0x7940f3801b0346 0x6e2268449080a 0x64e0ed819303cd 0x7060e581c10335) (w 0xbf2053c0a708cd 0x4d40ba41cb8806 0x8a41004467826e 0x1d5621d84488ea7)) (q (w 0x1d5e1b283630a3d 0x15a203ec07d0001 0x1d6600280090016 0x1a602f805500d1) (w 0x29a11cc2290471 0xfc07140a7815e 0x1d6e05581f2815f 0xb9c14f801904c1))) (q (q (w 0x1732173c09d020a 0x1b22066c0cd01a6 0x33c2d546c981ae 0x4d40bb40cf81ae) (w 0x1014224475d826e 0xfc13d475f83d6 0x1d8e00f82448ec3 0x54a3b2c03f01c9)) (q (w 0x10ac25e476787b2 0x1dae04f85aa8ed3 0x1d623b6c0d5040d 0x64c0cd47598b72) (w 0xf940b383988edf 0x1400485be8ee3 0x8ea3b9c5e70016 0xce428f4775844e)))) (q (q (q (w 0x117c2dd43498692 0x13140bc477788b6 0x1dee0e1823e8ef3 0x18323bec15b02ed) (w 0x18240b984570e9a 0x1a3a3bfc77708b6 0x66a3c0c0e30c2e 0x10ec1ce83970362)) (q (w 0x113422483d90802 0x1e0e1f1851e8363 0x147a3c0c0ab0f01 0xa6c13047858ca6) (w 0x111a3c3c2e305ca 0x12740a947898876 0xf64223478b8d12 0x1b0c3c5478d8336))) (q (q (w 0x117c2ca46c38e76 0x1e4623984ca8f1f 0x1e4e071861703ed 0xb8a3cac45f0d99) (w 0x16b23cbc2c9060a 0x1e543bf845f0ea2 0x56c3bc83908f2b 0x176433b4779874e)) (q (w 0x70c0cd47998b32 0x1e76121879b839a 0x17ec3ce479f8bb2 0x5cc0c9879f0836) (w 0x1e563bf87950ea2 0x16a23cec79b0475 0x106c2d6479f8656 0xf2c1bd47a18b66))))) (q (q (q (q (w 0x1e8e22b85bc86f7 0x7da3a5c74b03cd 0xb4412447a5814a 0x714030806c85a3) (w 0x1e9e04e81e6838b 0x1ea63ca845f0b5d 0x14f216fc2df03d5 0x64c3ce47ab8156)) (q (w 0x10cc16d83168f3b 0x7923d6c4250cc6 0xffc223874b0ece 0x12540bb476787f2) (w 0x7b409c81f10f5f 0x178c01f82db02b6 0x10cc1d183b9062e 0x1eb42cd87670862))) (q (q (w 0x17ac00d879d042a 0x5cc1b480db08ae 0x1dfc3d487950bce 0x2ac10b81f28eff) (w 0x10c0248568842f 0x1bc007806c8093 0x10fe105843e8f2b 0x108c3cec30d0865)) (q (w 0x1bc007805a8f53 0xb4c205400f80da 0x1b619e82e880b7 0x1323d6c3d10889) (w 0x3a407580a3000e 0x11642bc47b18dca 0x24002804c8f67 0x111a3dac2c5057e)))) (q (q (q (w 0x1ede1fc824307d6 0x15ba3dcc04701d9 0x196c17e47bb88b6 0x1edc21b465b8192) (w 0x10405f80ea8f6f 0x3a401180ec8f7b 0xf540a583868f7f 0xe5c1c9839887ab)) (q (w 0x1f061bc83868727 0x1f0e1db83790709 0xbf20d9c1b30e1d 0x1c9c39d470f8592) (w 0x5c2393c1d9084a 0xedc21847c5805a 0xfac11d43b78842 0xbcc317838e8f8f))) (q (q (w 0xf4431586b68f93 0x1f36181864a8f97 0xfe421d81a30e21 0x1c463448449089a) (w 0x1f3e34482230c9d 0x11323e8c30f0c81 0xc2421947d3867a 0x1f5e09b81f08fab)) (q (w 0x7ca3ecc0b305e1 0x7417147db8432 0x7743b142e385c2 0x37a3eec1ed03ce) (w 0xe8c21847df8106 0x21419682d68fc3 0x173e2e784b88fc7 0x18b23f2c0b30fb2)))))) (q (q (q (q (q (w 0xb141b9462d8622 0x1fa60d181508fcf 0xdd2325c3070c95 0xab417e47eb8576) (w 0xc1417d42ad85f6 0xc4c21947ed8846 0x1fc605982f48fdf 0x10da3adc2210eb5)) (q (w 0xcec17447f3861e 0xbdc01782fa85d3 0x9b613682f88feb 0x1fd23fbc4230861) (w 0x1fe621182c9060a 0x10ba353c4230d4d 0xe1a3fdc4230612 0xb417e47fd87a2))) (q (q (w 0x20061df84368fff 0x200e1e883d704c1 0x19b2402c03b01c5 0x1fd2336c4c9096e) (w 0x1132403c3f90806 0xf443c447038e06 0x9b6063826c8f13 0x10c2404c3c5086d)) (q (w 0xc5c21b480b878a 0xe2416e81e8901b 0x1c2407c14505bb 0x202a038c2c300ae) (w 0xaac1f748118846 0x4e41c6481387ee 0x205e13982f6902b 0xbea325c0990c95)))) (q (q (q (w 0x1fa41c24819859e 0x109435b47e98712 0x207619e82e09037 0x196a40fc09903d1) (w 0x196e2158025004e 0x7a2410c4250fdd 0x1542411c1450116 0x176400480050016)) (q (w 0x22c04a8550904b 0xbec13782d0904f 0x792168c42705f2 0x11ba17dc14503b6) (w 0xc3c217446f8852 0x97c14d863a9053 0x20ae1c28387003e 0x1084414837907a2))) (q (q (w 0x7c0a8482d8772 0x16540598804905f 0x47c26c4831825e 0x4c433748338266) (w 0x2400585008cdf 0x3ea41ac50d000a 0x2cc0f940fb8412 0x1f7a41bc6150413)) (q (w 0x3ec08548398222 0x42e1ee838a81f7 0x1f621eec401088d 0x126c27b883b896e) (w 0x155c3328267062a 0x4dc210845f0ab6 0x20fe0a28558907b 0xbca420c6b90aad))))) (q (q (q (q (w 0x18be133873f0c5e 0x1ec3314843869a 0x1cc255484581ca 0x1c9c423c49d03ce) (w 0x156a424c1d90e76 0xd5c2ac884b8c5e 0x62c2aa83c3077a 0x29409b802301ae)) (q (w 0x4dc1de884a909b 0xd5c21284311097 0x214604a870c909f 0xc3c429c41b0aa5) (w 0x117c2ab48558866 0x206c2ac885510af 0x215621282270a9e 0x8d4118884f0325))) (q (q (w 0x34429780a50ab2 0x1cc25580d70aaa 0x215424e81d903ce 0x1ace359854e8463) (w 0x1c82118c55d0462 0x66c255837b0416 0x15740a0816302ca 0x5c20b2c42503b2)) (q (w 0x8c410181650922 0x79c24e81e5084a 0x155a1bdc1d910aa 0x1094050845f01e2) (w 0x12460ec81e7093a 0x153c248872910ad 0x6741bd80070486 0x8c410181650ede)))) (q (q (q (w 0x79c24e81e5084a 0xdee0ec855d10aa 0x117c2ab83430e21 0x674121854f06f6) (w 0x8c410181650ede 0x7940f3849d084a 0x1adc0ec855d10aa 0x21320b2c849084a)) (q (w 0x344297802d0302 0x8c620b85528303 0x5942b0842501e2 0x99c1a7437b90ae) (w 0x115c2ab434f807e 0x76401688468923 0x155c3e886b08e23 0x794039814b08ae))) (q (q (w 0x88c0cd849d03ce 0x5cc38881ff044e 0x158421281d90aba 0xdec2a780db02ca) (w 0x6043e7818a8d63 0x12ac3938023005a 0x12740f381e500e6 0x1ac42a481d90aba)) (q (w 0x1d720c0c37b0a9e 0xe8c03d803f0d2a 0x12ac0d0871e86f7 0x8b4047819b0c9e) (w 0x4b4297851509b6 0x136e2ae81190246 0x10c40be837b0a91 0x12740f2820309b6)))))))) (q (q (q (q (q (q (q (w 0x10940d781d903ce 0x1cec35981810e76 0x12420bec55d0302 0x10942198181862a) (w 0x5f427b81650ac2 0x5f609b871a82cb 0x19da0a1c09f0285 0x11742af437b8aba)) (q (w 0x5961bd854f02ca 0x15821bdc45b0aad 0x254255449188aa 0xe407244ab8116) (w 0x145632d80ea89b7 0x1f02297c33d0c95 0x15642ad814507a2 0xea61d183af0752))) (q (q (w 0x15621d7c1370cc9 0xf141df86d110a6 0x294075455d886e 0x196e019875c8c97) (w 0x157c36884110aa5 0x12ac07446b18aba 0x12ae052864b008a 0xf3c40f837f107d)) (q (w 0x1b43138409049a 0x154c04c833d0e56 0x7d424b84c30822 0x5942a68135026e) (w 0x1ac4255855d0abe 0x15741d4855e86ff 0xecc2a443a986fe 0x15742af837f0752)))) (q (q (q (w 0xc54208855e86ff 0xdfe1bf83110aa6 0x154c2ac83d10fa5 0x83a1d4c411081e) (w 0x156c059823d042a 0x10c421184210aaa 0x13dc0b2854d026e 0x83e1d4855f06fe)) (q (w 0x10dc218883d0aa9 0x83e107854f0d72 0x157c0b2854d0746 0x83c2a643cf8752) (w 0x83e1d4855f02ca 0x1ae42aa80b303e9 0xfc0bb84870c2a 0x5942a68135026e))) (q (q (w 0xea42af837f09ee 0x20ec2644135879e 0x156c2aa873f04ce 0xf0c1de86b90ab2) (w 0x157c10781350a92 0x4dc1bf84f70752 0x156a09ac1650a9a 0x83e09b84211086)) (q (w 0x83c218834d1095 0xffc16e831686ff 0x514218843707f6 0x2cc1bf85590786) (w 0x36c0b2854d05d6 0x155216ec1350aae 0x1ff216ec2dd1022 0x1cfc2ac837f828a))))) (q (q (q (q (w 0x99c17684b5098e 0xfec210855b069a 0x1ea42aa83c50862 0x155c09b82dd09ee) (w 0x19b40be42dd826a 0x15542ad83ad04ce 0xea621884230842 0x155a1e7c14b0d19)) (q (w 0xb742a481350752 0xee40be855a892f 0x125c1d18499098e 0xebc11e854e8957) (w 0x153425587d7042a 0xefc3bf43af82ca 0x4d42ab87a909ee 0x155424b82dd0a92))) (q (q (w 0x4d41bd42dd875e 0x97a09ac2dd0abe 0x115c2b042dd853a 0x8c21bdc841026a) (w 0x4d42b08437061e 0x119c10a871c8463 0x132c23984890fae 0xe8c1e2817d0a92)) (q (w 0x1534360855b0462 0x8c61bd855502ca 0x158411884590a9d 0x6040754231826a) (w 0x13dc05281350ac2 0x153409b81f50166 0x196c1bd855502ca 0x5f426584730912)))) (q (q (q (w 0xdec2aa83b90ab6 0xf142a4417d8746 0x203c2ac417d82fa 0x36c0598317041e) (w 0xfec21b837b0aaa 0xea42a4843107fe 0x15340be82310aae 0x60427b416582ca)) (q (w 0x4d42b0843702ca 0x4d4248416582fa 0x156209ac1650abe 0x107c2a54165877e) (w 0x1fcc2a9417d826a 0x99c33f418182fa 0x156c27b834d041f 0x109421083130a9a))) (q (q (w 0x154c09b8431086e 0x4de0c0855702fa 0x59409a841d0a95 0x104c2af4137826e) (w 0x4d42a5813702cb 0xdc41548376826f 0x5f43a885528303 0xfa209bc1370aaa)) (q (w 0x5f61f783f70556 0x592118c01f04bd 0x4d609a854b026e 0xdda09bc3410e05) (w 0xb243f64165857e 0xea604c882686f7 0xa4a1c9c4210725 0xae43da4293866e)))))) (q (q (q (q (q (w 0xe6c1fd839e875f 0xe7e0ee88228737 0x1f609a808100f9 0x1ba2040c3430c75) (w 0x19c2233c347013a 0x56c0fa4491807e 0xe342da81450ace 0x9342d983d10f86)) (q (w 0x12e423982d70836 0x2cc17784b3095a 0x10c224bc59509fe 0x18cc21944ab87f2) (w 0x1122261c3150967 0x6a19cc4390672 0x112431d83f91016 0x15261df86cc89ef))) (q (q (w 0x1ec049834d092d 0x10c421186330b5e 0xe1a24bc5490e7a 0x16b22a4c6f70802) (w 0xd0c1a385b1092e 0x1e8224bc4f7064e 0xa7422644f7877e 0x15363a885ae8a97)) (q (w 0x12941b782b504f5 0x1cfc30984c90696 0xfc133815b0166 0x12943208594894b) (w 0x6a252c30f067a 0x1094331843305b6 0xd3430880b30b2a 0x125c25285b10d26)))) (q (q (q (w 0x153413385b30746 0xee42da83bf09ee 0x12961e28567007e 0x13fa264c2db03cd) (w 0x26425944a5894a 0x13dc25284b38626 0xd1419b8758894b 0x55c1cd83e30362)) (q (w 0x11dc210861503ea 0x184407185b504c6 0x1a4c2dc803f0c26 0x1fcc2d8834d092e) (w 0x165433c85af0166 0x13fc2b384a50e7a 0x51439f85b28363 0x13de0c5818d02ae))) (q (q (w 0x1f2413d83e108d1 0x24430f85b3074a 0x74c27b80330092 0x128c263883109c6) (w 0xbcc25c84b508fe 0x10c421085b504ce 0x16bc1a680b30362 0x16543f986790b62)) (q (w 0x12627f84a50e7a 0x10c41fd837f0d99 0x6c602485ad094a 0x99c07086210fb1) (w 0x147404280b3007e 0x16540d88567092e 0x1242d684a50e7a 0x20b436641b189fe))))) (q (q (q (q (w 0x16d4210842f062e 0x1242d682eb0362 0x1fdc2d74049894a 0x8c2024c4a50092) (w 0x1f2c1c283870536 0x16b420d85b307a2 0x10c421b83fb0626 0xbc2024c4a50092)) (q (w 0x1cf20d8c2670152 0xc641b8437f878a 0x11a631180de8633 0x3821c7c267071d) (w 0xf6422644978166 0x12d619f8376894b 0x1ee2271c26705e1 0x22c07444f7812a))) (q (q (w 0x115c2f5454d817a 0x154e22a85f68a9f 0x24002800b09c9 0xc0c40e455589da) (w 0x8c01382f88aaf 0x88405b81f68ab3 0xb0415d80048ab7 0x3be09a80ee8abb)) (q (w 0x2236c13508d9 0x4d40c74001826a 0x29e09a80a6831f 0x4d628783070bd1) (w 0x4d418283130a09 0x10d421085a0826b 0xc34281455f8c6e 0x12140ae45618ba2)))) (q (q (q (w 0x4d42b040018002 0x4fc2b64561885a 0x242e1461f8bc2 0x18862f9800b000a) (w 0x152a13fc46d04fd 0x4c0c3446d8536 0xc2c1bb418b8316 0xb4413982f88a97)) (q (w 0x464056846885a3 0x18de127827e8c47 0x15d2325c16d0741 0x111c384465b83a2) (w 0x1824336c3c7079a 0x111a33fc6c10ce3 0xe1a358c3c7079a 0xf1c14383850462))) (q (q (w 0x102437d42318796 0x2643df81e70fba 0xc5422b86208d67 0xa4414682870ce2) (w 0x1762366c6b10c16 0x182c36686b3082e 0x1cc07646d18d62 0x12540bc46e981d6)) (q (w 0x56c37dc1f1092b 0xcc0c187038aea 0x7ca0c1c3a3036e 0x8ca24ac15b092a) (w 0x3ac374847d017e 0x6640cb81ef0306 0x10dc33f8601042a 0x16920ccc66d0c12))))))) (q (q (q (q (q (q (w 0x19b430481990c82 0x7ec21986708333 0x17620fdc1990dca 0x60c0768097083e) (w 0x17ec00e838c8307 0xcc09c813f01da 0x18241d5849502ea 0x12642458183086e)) (q (w 0x7442ba815b03e6 0x1b9405281fb0b4a 0x8541e381b70332 0x1b442c7867f0c02) (w 0x56c3c941758d9a 0x66630a81f08307 0x10742c741fb890e 0x1c0c2d2878b0757))) (q (q (w 0xe41be8215032a 0x7540e885550aea 0xa440ba8835036e 0x19fc3008287051a) (w 0x5d41d3865a82eb 0x17ca0bac67f0c02 0xc3c118447d8d72 0xefc1f68437058e)) (q (w 0x18240ba85fb03aa 0xa3414383c90cda 0x21c0704175878e 0xa1e23f80e08463) (w 0x8020bac1750479 0x182a146c1ff0f8a 0xfc07042c788ae 0x155601f817a892b)))) (q (q (q (w 0x97a305c0b308e9 0x20bc1c2465b803a 0x2d4177466d870e 0xb601686d2816b) (w 0x19fe0ba845d0b71 0xe4a366c2c507d9 0x1b32368c3cb0792 0x6540eb83c70792)) (q (w 0x17ca366c175032e 0x1b4430486cd08ca 0x1822366c1750b72 0x1b341dc86d188ba) (w 0x16e2366c1750b72 0x17cc369c17508be 0xef61de86728dd3 0x19ce366867f0c12))) (q (q (w 0xb8a2abc2c90aad 0x3aa366c33d0592 0x1dc10147038182 0x182203bc42503b2) (w 0x822384c67f0e7a 0x8643f2471188e6 0x179c13387090b4a 0x16e418a83090a1a)) (q (w 0x180433f860902ea 0x117c2f947098ce6 0x5d42dc87090e37 0x1c2633f8609086e) (w 0x1c6e1f682c50e35 0xeaa38ec47303e1 0x18421d5c0f100ee 0xeaa390c119015a))))) (q (q (q (q (w 0x3aa1d5c2eb084a 0x143423983150f4a 0x1cfc019803f0996 0x16940ad82190ef2) (w 0x15d42dc81b70756 0x5d413383bf0bf6 0x1ba433986010e12 0x1b4c3ea85f28757)) (q (w 0xf141d585e70846 0xffc0f243ab8e12 0x16e41d586d08da7 0xc43ff43ab82ea) (w 0x1ba6258860e8da3 0x5fe1d5817f0e11 0x18241df841d0bf5 0x1ea402d47098cfe))) (q (q (w 0x1fbc384858f03b2 0x1c1e58291079a 0x5fc0b7842502e2 0x182433983ab032e) (w 0x1dfc23e405b8cfe 0x1cfc2f387090b1e 0x143435684870cae 0xe8c1df85fb00b6)) (q (w 0x18240ab8601036e 0x19cc1d585750cfe 0x5fc0eb871b02fe 0xf240ca81750b72) (w 0x1a6202dc3c7032e 0xf241f7416f84ce 0xf140bac05b078e 0x65635882c682ff)))) (q (q (q (w 0x15d20cbc05b0485 0x1dc2c7417f82fe 0x12240bc841d02ae 0x17641298277094e) (w 0x1de42d2842501e2 0xb14276803d037a 0x179c13381950be6 0x5fc0cb85b90746)) (q (w 0xefc2fd83b90c02 0xf241f982b502ea 0x11f202dc05b078e 0x16e338805b032a) (w 0x1fc203bc0a7031d 0xd0c22640a7869a 0x5e6193863a82eb 0x9fa0bfc0930cc5))) (q (q (w 0x1c4a0c7c25504ca 0x5ac1ce419580b6 0x75e22e8714832f 0xe2a129c3e50741) (w 0x19dc2ce427787b6 0x9a40c7429180b6 0xf741c5418f849e 0xe862008384858f)) (q (w 0xeae1bc83b50709 0x8920cdc05b0335 0x16c1ef422580b6 0xf2602d86da878f) (w 0x193a1e5c05b0ced 0x16c37343cd80b6 0x90602d824087bb 0x1d32002c05b0009)))))) (q (q (q (q (q (w 0x16c37643df80b6 0x67e02d819e88fb 0x220e0c05b0381 0x16c005400980b6) (w 0x129e02d878c8017 0x1e6a1d7c05b075d 0x16c3e744ed80b6 0x16e02d855c8a1b)) (q (w 0x7f22aec0050b01 0x242e0457581a2 0x9022c0c0050016 0x1572120c1d10d7e) (w 0x12ea2aec00b0012 0x43a25dc0050016 0x19e05f806701f6 0x3ee1e083d10719))) (q (q (w 0x1a0c279808909f5 0x6fc0e4819a8113 0xe360a286888393 0x163e117822d0335) (w 0x13cc047809b0a01 0x12ee00484ba8b4b 0x1dd4111c2230335 0x58c2ba45b98476)) (q (w 0x88e11382228aeb 0x15f22ecc45b0b0d 0x95431b45e78c6a 0x32c06885c284ab) (w 0xd6c1b0855c8be7 0x180615c83728bf7 0x3ce2c780f30335 0x1eb41e083d10741)))) (q (q (q (w 0x16de1e585b68743 0x32c2e6460988ba 0x214287463781a2 0x1164306464f8a56) (w 0xc06280a08ce3 0x11c43ec467380e6 0x10e41b087848cef 0x1a0e1b0851e8cff)) (q (w 0x1834330867f0631 0x10e41eb851e8633 0x173233fc449089a 0x10c0344699804a) (w 0xf441e0838680d3 0x1a36346819a8d63 0x1a3236dc29b04bd 0x6340d582fb0dfa))) (q (q (w 0x1142d541898312 0x24c0f642fb8096 0x6260a281888127 0x202a143c2870971) (w 0x1a360a281e907fe 0xe241c3801d05b9 0xfec1ff81e9003b 0x1a60e3806885bb)) (q (w 0x20220e3c4ab0891 0x51c36d44ab862a 0x1adc1fd86b1070a 0xdf422082ff0f96) (w 0xd0c18c41478786 0xc661cd860285ff 0x9ea12ac35504a9 0x116439743558946))))) (q (q (q (q (w 0x1b9e20d85fc86fb 0x1bb620885a7071a 0xf0c0a282dd0861 0xdfc20d859f0e13) (w 0x16ea376c2d50dda 0x104422c87138c6a 0x12c022824a8e2b 0xe7c1e081890d62)) (q (w 0xd043d6404b828a 0x1ac400a825f0802 0x5141e0818901f6 0x183416a841b0bfa) (w 0x1c5420885f50822 0x56208871308be 0x1a3207dc41b0bfd 0xfec07d8145003a))) (q (q (w 0x11640c4c80b078a 0x106c2f6439f85aa 0x202402583150d1b 0x1c4e00a839f002a) (w 0x14242fc816f0a4d 0xb5418b86610836 0xfe440483bd05d6 0x514358416f9016)) (q (w 0x1c4c40583fb02de 0x5be3768015073e 0x1c2420d86350b65 0x5be00a816f05aa) (w 0x6221cfc6350091 0x540b7845705aa 0x62422f839e8313 0x162200ac01502de)))) (q (q (q (w 0x11642f3416f8836 0x5ba0c4c0150b26 0x62416a8147002a 0x5620880150b22) (w 0x51e19983410ab9 0x8220c4c26904fd 0x1b3c123427f8432 0x10d61e184348bcf)) (q (w 0x52330c22f040d 0x1a042574015883e 0x116422b85b0895f 0x1ac622f85f68d03) (w 0x147a2e7c5cf05dd 0x204a376c3330682 0xf041e887890392 0x188e1ab86228393))) (q (q (w 0x16e60e883d90b71 0xdd2389c4390891 0xfe437b4715862a 0x67a395c6b70e37) (w 0x1d36121823d035a 0xd0c3a64759864e 0x1dbe36085ee8ebb 0x17e2383c2b70e0d)) (q (w 0x8923bcc3b9077e 0x1e16121823d0d76 0x1e3635b83df02dd 0xfe437b876702dd) (w 0x1e3620f80150f1a 0x1e343cdc0490af9 0x4bc086478d883e 0x136e09784da821b))))))))) (q (q (q (q (q (q (q (q (w 0x80a3d0c0b30c25 0x1ed60b887a580e6 0x67a143c28705dd 0x67e12184050cce) (w 0x173e1ab82210b9d 0x199e0ff86690519 0x18d41c1c38307bd 0xf641124669862a)) (q (w 0x173a3dcc4470476 0x11b412f45cf816e 0xf441da882a88db 0xf242a247c386f2) (w 0x10443c685cf0f8b 0x1f561e585a68f9f 0x1f3e3c684110f9e 0x6b435d87890335))) (q (q (w 0xf7c0d6c23d0486 0x11b23f2c6350faf 0x1512236c385029e 0x1fc62d387ed8b9e) (w 0x78a3f9c41f0b21 0x1e2427641e38926 0x16ea3ffc23b0927 0x1e363c687cf0822)) (q (w 0x1e323e7c3d707ed 0xf940cd480f88be 0x100421d8393103f 0xf640cd439387b2) (w 0x209e22f85ec9047 0xe1a416c1230a49 0x149a1c3c66d033a 0x55c1cd466d8836)))) (q (q (q (w 0x20c63b8819a905f 0x95241ac4010876 0x63c17882ed0162 0x63e20f816e8163) (w 0xf4437b84011055 0x1cac0c74255877e 0xbb640785f4831f 0x1f020c7c18f0fe5)) (q (w 0x19d417742f1876a 0x19860b386608ceb 0x11da3e0c3db0899 0x10a433047f3906e) (w 0x1e419182d28cc3 0x1e60ef846f0422 0x1b32169c1d910a1 0x10a43b843238606))) (q (q (w 0xe4e1dc839288df 0x982033c00700cd 0xa7421b838105c6 0x111418783fd05c2) (w 0xa7607883f9067a 0x19a1c7c3a5071d 0xfc24b40678516 0x11161a1801a8517)) (q (w 0x2840c880070f69 0x109424e81e70f16 0x1de42af400783b2 0x11dc258841b0c1e) (w 0x2861a6813101ca 0xc5c05086410b39 0x36c3c682eb05aa 0x95422280068143))))) (q (q (q (q (w 0x125e06d82d50d82 0x125c12a841b0b3d 0x28601f82d50142 0xa2e05986190515) (w 0x2863c680a10432 0x9543c6841b104d 0x1d9c36a449785aa 0x95405084970e46)) (q (w 0x9542b840a185aa 0xb540c780a10836 0x113421d88228143 0x1b042c5455f8892) (w 0x28600a80a08d9b 0xbb23b8c71b0865 0xd6c34147798142 0x1e2e22f85f48d07))) (q (q (w 0x20d42c780790335 0xde42148661079e 0x180c1da807983b2 0x14ac22082fe8cc3) (w 0x143c08c81230a8a 0xbfc3b2857685ff 0x29433047b58a1e 0xb5417582ef0c1e)) (q (w 0x6c405882788cc3 0x2c601f8267075a 0x53c1da863700f1 0xd4c058860305e2) (w 0x151425884a30cc2 0x1ed4311847708f6 0x181c16a82eb0aee 0x169c0c7878d0b96)))) (q (q (q (w 0x106c2fe83d10ef2 0x65203cc0a10a1e 0x76437b81e50296 0xe3403c82d30b8a) (w 0x169c0c7841b0bfa 0x1c2c07940798142 0x186410f40b18b1e 0xbac28782ff0166)) (q (w 0x1e3403c821905aa 0xbc2079c7790142 0xf441da837908da 0x6c63c88390832b) (w 0x99c1d6815b03e2 0x12c0ca85770c06 0xb54079841b0bfa 0x1e3403c8219031e))) (q (q (w 0x48c06f404b8142 0x28623a847680f3 0x3ce095813109e5 0xbb210fc3e70335) (w 0x1d3c3af4279892e 0x21433642ed8686 0x1ec26182ed0e46 0x2dc33a855a810b)) (q (w 0x21402542ed86ae 0x7da042c18f04f2 0xaec1b941f78f5e 0x21416a825484f3) (w 0x12e217fc6e7010b 0x6c433243538e3a 0x99c33185a702b6 0x63c0ca8603075a)))))) (q (q (q (q (q (w 0x15dc025807b05aa 0x54042878d05fe 0x12c22e878c8097 0x21614a825e8097) (w 0x66a0c7c5a50cc5 0x100422441958eaa 0x2a605484688363 0x12ea17fc4cf01bd)) (q (w 0x11321c6c337068a 0x9643c14391868e 0xe141c383ef0526 0xde41da83d10636) (w 0xe1e3bd855e8637 0x3d4084805b00d5 0xd84031810e80b7 0xccc1a088248213))) (q (q (w 0x62c0d18154821f 0xd1428f4155830e 0xe4c224418b866e 0xd561aa847a8727) (w 0xbba02dc05100b5 0x2cc23b84b1069a 0x24005824488db 0x62224bc25d04b2)) (q (w 0x62613e827b04a2 0xd601a82690c21 0xd1c21c82cb091d 0xd1c1c9839084a3) (w 0x9f6096880484d3 0xe1a1c9c0b30d35 0x1aa1c3c55f0456 0x91440e406b80be)))) (q (q (q (w 0x24002800b0492 0xddc0c08293057e 0x2072247c311067a 0x28406f44c384c2) (w 0xfca050c0b302b6 0x184c2bb44cf8552 0xd342a28635016e 0x20c23445c58c06)) (q (w 0x1712234c0b3024a 0x1ba425045c58792 0x17162e287d48943 0x95c13283290311) (w 0xadc383827b06d6 0x18a20c4c3b1007a 0x95e11080b70cea 0x9961a685450faa))) (q (q (w 0x37a194c347070d 0x62206fc0b308da 0x11ec23f84a30982 0x8a435e84ef09b6) (w 0x17f405480df0b4e 0x143c18d8083024a 0x172c0f0836905d6 0x15dc194852b0c0e)) (q (w 0xa9c033864a8153 0xfcc1fc84010552 0x89411583d9088e 0x37e1f183cb047e) (w 0xf40bd820506d5 0x4a409f83b1056e 0x75424984ef0bfa 0xc9c0c580df036e))))) (q (q (q (q (w 0x9042bb80a9070e 0x171413283290a56 0x2a63bb845b069a 0x28604181250141) (w 0x88405b867b0c51 0x4a61a6825681bf 0x81605b867b0b8d 0x6c40ca83f904a5)) (q (w 0x7920d8c449094a 0xb7c1c541418282 0x89420281408457 0x5060e886490f72) (w 0x94e35d849302a5 0xbb212bc0990df1 0x11dc057426582b6 0x14ac08a8221106e))) (q (q (w 0x143c3ea80ad08ce 0x4562a2857704ae 0x45216fc18b0cfd 0x116c2c887770c6a) (w 0x1d2c12941158152 0x50434481d90472 0xdac19381b08473 0x11fc23a84c102ae)) (q (w 0xa9c24880e308ee 0x6c605982b5057a 0x89435e862509dd 0x94e09283f307b2) (w 0xfac131882f08e9 0x434223861108ee 0x13b4277843b0072 0xf8c0d8825303aa)))) (q (q (q (w 0x169c05987a10c06 0x95c28781250472 0x50416f834d0aee 0x119c29581150eee) (w 0xe6054845b0b22 0x2a628b846909f1 0x43605b80b309e9 0x150a06fc26701bd)) (q (w 0x37c2a041158252 0x5063e3844681bf 0x6c618987b70fdd 0x1a1408a841d01bd) (w 0x167a06fc42105d6 0x37e21280df083a 0x150208ac41d0a11 0x15ca094c41d0252))) (q (q (w 0x11dc36084b10d6a 0x145c27c80ad1072 0x29431742398a62 0x8060ff820102ae) (w 0x1502129c3cb09f9 0x8e4129841d069e 0x1b042fc42398252 0x8e611c8253883a)) (q (w 0x159412bc2230ccd 0xbb612b84fc85bf 0x95c2d0834f0a69 0xf6420282df05da) (w 0xd1c134844d0892 0x1cac06f81290472 0x1a9405440df8362 0x107429340a985d6))))))) (q (q (q (q (q (q (w 0x45412980a10253 0x392050c3290152 0xec15b826706aa 0x10c426e85730746) (w 0x494212847d0d82 0x145c2b284f90106 0x80420281408153 0xd3421282290862)) (q (w 0xd5208ac50909fa 0xe8c15b84db04ce 0x11f421884eb007e 0x149c2cf8083084a) (w 0x2840548115083a 0x6c406f832904a6 0xf2429940a18e56 0x15ec0ad862f016e))) (q (q (w 0xe418986410d9a 0x137a054c34d0b12 0x2d410a81890d7a 0x12c441b84a30982) (w 0x38c23b847b08fe 0x9a428c803f024a 0x163405987a10b16 0x12843b040b58afe)) (q (w 0x1d0c1d384df056e 0x15ec36086cd08fa 0xd3405484fb016a 0x1cac05085630b12) (w 0x117c2d940a18072 0x2d622f85b48153 0xc4c20e87710151 0x13fa06fc0a10072)))) (q (q (q (w 0x56c22f834d041e 0x1a4401c86c1016a 0x1a8a06fc0df0142 0x1bda08ac73f098a) (w 0x10bc16c83850802 0x2a431d83d1077e 0x37c3c78425083a 0x39206fc0a10072)) (q (w 0x506109808303c6 0x28605080df0c39 0xe1206fc155088d 0x5561e887cb05b2) (w 0x9ea0c4c3131011 0x114438841b18d16 0x99c05387c90972 0x13fc059834d074a))) (q (q (w 0x18d43c780a908be 0xe4050818906fe 0x147434987de8153 0xe8421c849683c7) (w 0xd1c0e4c1c90f5a 0x29c25c847f03c6 0x117c27f80b304ce 0xdfc31a878f0152)) (q (w 0x29e01c80a10312 0x18d405386c10169 0x18d430e80390142 0x1fc00040a18142) (w 0xd430882ff006e 0x1adc1fd81548003 0x1241c183df077e 0x28401c845f006b))))) (q (q (q (q (w 0x12626481c6806f 0xf14404880b07fe 0xde01c80370142 0xe601b87490be9) (w 0xe601c833d0e99 0xfca03fc4930485 0x1fc01c40a18562 0xdc32f85f48073)) (q (w 0x10742fe40398072 0x18ec3a4859100ff 0x1cfa01cc039067a 0x89435e40a782b6) (w 0x444090853f09d2 0x17d420785ec8153 0x2640f340b5806e 0x17bc13381b082ab))) (q (q (w 0xfcc05983b5056a 0x1dd41f3859d07de 0x8ac0a580a90336 0x18840aa8507007e) (w 0x10042028439068a 0x124c3c4863b0766 0xf4423385250dee 0x17d42b780b50cbe)) (q (w 0x6a054c039006e 0x18ec0548039067a 0x1cfa00dc0a9067a 0x12c432b82f30dbe) (w 0x18d400d403984ce 0xdc2fa865f0153 0x55619e8712816b 0x20120c4c3d70fa5)))) (q (q (q (w 0x103c2d941b18242 0x50c13041e388ba 0x18b404c806d0812 0xaca036c33d0622) (w 0xb8c261414384ea 0x62428f4201867a 0x1f406e415582aa 0x57427784850076)) (q (w 0x1740108217001e 0x11cc23f8483020e 0x180c35a862f0972 0x48c2e581730776) (w 0x86056821b0a56 0x2d405481e302a9 0x18bc102800080bb 0xfd41dd860304ce))) (q (q (w 0x4642af81a9037e 0x1514247850f015a 0x5cc1a583610562 0x16ec2fe85cb067a) (w 0xcf430085910572 0x2d405481e300ba 0x842a240018036 0xae4140834b06c2)) (q (w 0x38a010c50f0b76 0x84300407d8d2e 0x6a40df83e707ea 0x119c252806d032a) (w 0x78c2fe833d0002 0xae414080a90036 0xcf40e480b500ba 0x19da000c01b016a)))))) (q (q (q (q (q (w 0x161a00dc15b04ce 0x17b41ef8021883a 0x1b61e281c680bb 0x17601b800100ba) (w 0x4054c4b30041 0x56c2f740b5806e 0x161c09f86c103ee 0x186407141078ade)) (q (w 0x41c23385250246 0x2d428380b3007e 0x17b4000856f0432 0xbca083c0370b62) (w 0x131c133838f089e 0x55624d84b70932 0x2cc00082090ede 0x57610c80370a0e))) (q (q (w 0x402e806d020d 0xdc01085ec80db 0x294133807c820f 0xee40d781230bde) (w 0x129439e81950a4a 0x141c01f810708ce 0xdfc212856f1042 0x16c4000806d0b3a)) (q (w 0x8202ec03700ba 0x55c33e4021806a 0xffc133804901be 0x202440585ef07f2) (w 0x841de83c503a2 0x17b405485070166 0x42d882910b62 0x98c3ec4021806e)))) (q (q (q (w 0x12605a815c806b 0x1b6091813f0281 0x161c32081d90991 0x15bc283803f00da) (w 0x1242ce837f1042 0x14942f680010042 0x1cac02e8037068e 0xe943b740218002)) (q (w 0x860108001006e 0xdc010872b0bd9 0x20842ca40218002 0x131c0fc403789fe) (w 0x414e80208093 0x1d9c20e85828003 0x86000804b0baa 0x131c0fc83c90a75))) (q (q (w 0x15ac2eb80a702b6 0x1e64000804b0baa 0x174c22d85db0d82 0x174c34e804b0002) (w 0x18ba02ec04b0002 0x37c29d8157016e 0xfe41a6839f0482 0x7441de880b0bae)) (q (w 0xdfc2cc83c5046a 0x174c22d85db00ba 0x1a74000804b0baa 0x17602580010ba6) (w 0x402587410bb5 0x2a622e85ac80fb 0x6c05ac6c10bad 0x402583b10a06))))) (q (q (q (q (w 0x15ac2ea80210daa 0xd2010c0010096 0x55c23b839b0962 0xd6059879301c6) (w 0x8602e802100f9 0x175206fc3570e41 0x12c0008107883a 0x11143608006827f)) (q (w 0x1664394813f0b06 0x17402580010042 0x1f6c2d6400780fa 0x140c05981550c6a) (w 0x175c1bf84ab0b32 0x1754000804b077a 0x1f4003804b0002 0xeb400d400780ba))) (q (q (w 0x8612a80068037 0x1c20981ad0b05 0x42ed80010096 0x42ed80a90096) (w 0x401040078096 0xe12003c0070003 0x38a010c299052a 0x9741c5405d8222)) (q (w 0x4cc26b407d829e 0x27c38640a98256 0x17c422f85b681c7 0x1824303413f8d72) (w 0xf8c398413f827e 0x168c09f85e48283 0x177422b85d2827f 0xe5c018816c82ab)))) (q (q (q (w 0xccc1b840318732 0x5b600385d082bb 0x62621c83330891 0x656096811909b1) (w 0x6a62c1804b0b09 0x20920d6c2af07e5 0x3b20dfc7730096 0x12026c0a3009a)) (q (w 0x31c05e804d0dba 0xd0c1a0830b0f62 0x24139404d8666 0x104c0a340a3854e) (w 0xafc41241c98dda 0xdc41ac81810a96 0xafc28f41e38616 0x6042a587a90826))) (q (q (w 0x7de185837106b2 0x7dc0fcc2bf0ab9 0x152c1b8818106b2 0xb04026c30b009a) (w 0xd640c0854b0aba 0xb540fb830b06e2 0x72615d81c883ef 0xdd41ae84130dd9)) (q (w 0x132102c7a90616 0x7dc16a87a90392 0x8141ae81468393 0xc2c0fb81c906ea) (w 0xd743f5804c828f 0x51c185833d021e 0x13424781e2809b 0x572026c7d7028e)))))))) (q (q (q (q (q (q (q (w 0x18d4026410f86b2 0x51e1af80d8809b 0x190a0aec3f90395 0xcec17041c9800e) (w 0x1bfc34f41cb892e 0x2743e641e3829e 0x91c12482f683ef 0x82622e8568840b)) (q (w 0x83e2cd804b0b31 0x158422b80070bb9 0x190418a85d301b6 0x77e0ef84ec8427) (w 0x34406581490aa1 0x7640ff82030b1e 0x5dc09c8688842f 0x55c1098503007e))) (q (q (w 0x132c2448425042e 0x109410b81570e7e 0x113c1c741778762 0x211423b86570072) (w 0x7640bb85210246 0x37c29d841d0b06 0x175c13383cb0b5a 0x1754212803f0d82)) (q (w 0x15aa01cc2130a06 0x138a01cc03906fe 0x1e423b80df8962 0x1c2c240798106) (w 0x85e1df87e882ef 0x1732053c791014d 0xcc41b8421b88b6 0x7da11cc3590453)))) (q (q (q (w 0x30c32a41f7867e 0xfc11842418616 0x8f41e682428463 0x95e18182e084a7) (w 0x1fd2033c36100cd 0xd643fa426186ba 0x9ce20b860c84d3 0x183213ac0070ce1)) (q (w 0x2542df427b800e 0x3142df42998116 0x9ac0a042b38176 0x6740d1817c8283) (w 0xf4c1c2417d8322 0xb061b18818833b 0xb660ad82670cf9 0xabe15782b105f1))) (q (q (w 0x1b1216fc03f0ef9 0x592176c42704d6 0xd7c16841658676 0x56c1a982f485a3) (w 0x99c05b83570af2 0xbd632085a8816f 0x56c08a88010bfd 0x15e421984210c0a)) (q (w 0xcc046863f05f6 0xa7418a80eb01d2 0x88405b411585aa 0x2fc2a384ab016f) (w 0x17ac21081150c0a 0x16ac18a87a90866 0x2fe14e8097011a 0x2e41e180b70a8d))))) (q (q (q (q (w 0x18143df82450f0e 0x108405f811505ca 0x17ac2d4873507fa 0x1ea432086d90866) (w 0xba205bc315053a 0xcc42ae40b984b2 0x17ec38a83710572 0x5ba05fc31502ca)) (q (w 0xc5405f85831002 0x45622c857c817f 0x164a0b7c3bf0db1 0x29c2ad42e5800e) (w 0x1614320857b02b6 0xc54371858b0f52 0x12ac2b1816f0b12 0x1f3a053c0bf0a66))) (q (q (w 0x20442c240bf8586 0xfc25742e985ca 0x1a1a174c2e90ac6 0x164c17487e304aa) (w 0x36c04482d5024a 0x19342c140898a32 0xb942c284230112 0x2243ce84fa8113)) (q (w 0x22617285850846 0xe42174c2550b25 0xd1c17086790702 0x164c17483050592) (w 0x22604482e50b0a 0x1614182841b0b05 0x10cc044858905ca 0x22617285850846)))) (q (q (q (w 0x6a20fcc2b903f1 0x161c2c982d50d72 0xa742c141a98112 0x164c04485870352) (w 0x6c1e5857a8113 0x29c27d83c50ac6 0x6a635c85850b16 0x158c00d873d0af5)) (q (w 0x1ae42c281a90c6a 0x29e2c580a709f6 0xfa20bbc1770e59 0x29a0d4c3ed0386) (w 0x115c04440a78d82 0x29e2c880a70b0e 0x10ba0efc1df0475 0x6a41fb42e5877e))) (q (q (w 0x72e0e5855c8353 0xeaa0a0c4270281 0xc02174c49707a6 0x45217dc0d50856) (w 0xb2417b40a7814e 0x164208ac423060a 0xed40a042ff88b6 0x7e60fc836e8283)) (q (w 0x29a18dc0970e65 0x91a053c089085a 0x4543fc837b00e6 0x45605382fe80e7) (w 0x29c17fc5d90b21 0xca40e587488653 0x164414282c90502 0xd742ae41cb814e)))))) (q (q (q (q (q (w 0xcf40fc432986b2 0x164a0fcc4550b26 0xca422a81f90312 0x16440e581150b0e) (w 0xc0c17f4115814e 0x1e5a08ac115060a 0xb2418282e300e6 0x6414f825e80e7)) (q (w 0x1d603a86628033 0x102c10586f10cc5 0x7641bc842900ea 0x59c246819a80eb) (w 0x7643d2418980ea 0x7aa0e5c4290312 0x6cc0cd41f98296 0x6241cc81cb03f2))) (q (q (w 0x7641bc842900ea 0x53c00e870c80eb 0x112436d83848313 0xf3c21483d1106a) (w 0x11542e641b386f2 0x6ca14fc5ab0397 0x6ce0ec83790312 0xde40a5801d03f1)) (q (w 0x1b3c2e442e383b2 0x7641bc842902d6 0x16ac39e81ca85ff 0x6cc03a82ff0397) (w 0x6260ec83790312 0xb2c24b819d0011 0xbc103820b0816 0x66c0ec839504e2)))) (q (q (q (w 0x6241bc846f07aa 0xa7a017c3e30852 0x9120cec16b029e 0x6720d9c3890d3e) (w 0x5ac0d983d10e7a 0xde403a802f073a 0x1d8c1c284290312 0xbc1ce816b0366)) (q (w 0x10a40c4807506f2 0x91c0a781b2805f 0xde41cc839702d6 0xbc214818900ea) (w 0x52c41a81ca805f 0x102c03a81b3029e 0xde40ec802f0592 0x9bc0cb41898852))) (q (q (w 0xf8c00241978852 0x72a0cec24504b6 0xe241c2814f07a2 0xb8c0cd866b033a) (w 0x10a41ce839702ce 0x65c0c4807503b2 0x20c20b3c379005e 0xe2412d80050cd6)) (q (w 0x10a41718247029e 0x65c0c4807503b2 0xbc0b3826b06f2 0x52c085402f876a) (w 0x42e246822280eb 0x14120b3c1190a25 0x9da0c4c5030096 0x47429f41978296))))) (q (q (q (q (w 0x12c2f4419d89d2 0x25c14441b38bb6 0xc54381408d811a 0xcc419d851e8397) (w 0x82e06482b2840f 0x78a12dc3430fcd 0x10943a941e3813e 0x9a6167826884df)) (q (w 0x1452138c42b0ed9 0xeb416f4277818a 0x14440438592853f 0xe640d58030810f) (w 0x12c2ea403187e2 0xd0c08242b38bc2 0x16ec20885ac859f 0xb8e1e882c685bf))) (q (q (w 0x53c0a280850061 0xeac1788379084e 0xefc3fd4031876a 0x3ac01382d0810b) (w 0x30c120830b0dca 0x90600385e28187 0xfe41408807102d 0xd743a342d18806)) (q (w 0xafc300858085e3 0xd0c1b983390686 0xd64329858085ff 0xbfe12082ff06ba) (w 0x8a2194c3110de5 0xc3c404422986b6 0xd3e37086048663 0x1772137c26f0a8d)))) (q (q (q (w 0xcc42f58579002a 0x3ea00ac6b90af2 0x1772198c3151002 0x17aa05bc331016e) (w 0x2dc288801b0d72 0xd3e1a78331802a 0xc3c2ee83b701f5 0xcc61988605069e)) (q (w 0x3ee18780fb0bb9 0x12f42a3848d0b1d 0xd3e28880a5015a 0x12c423b86cb01c1) (w 0xbc302834f09c6 0x109404481d901f6 0x5401f83310b52 0xc242f580b70a22))) (q (q (w 0xcc440d85a8802b 0x2de20e85fe8113 0xbd200ac0150112 0x12d200ac0150662) (w 0x2b41374089858a 0xcd419240ad814a 0x4bc27840f581ea 0x4be208860c81f7)) (q (w 0x116c2fb426f802a 0xcc622d860c85eb 0x1f8219ac26f0d61 0x15e41d386050842) (w 0xeb4302434f825e 0xd3c1db85fe86a7 0xd3e2bc8353025e 0x4be30286c1025d))))))) (q (q (q (q (q (q (w 0xd3c13384710c1d 0xd342bc812f02b6 0x16a2097c26f0bee 0xcd42de812f0796) (w 0x117c31a85bc825f 0x4be13785f7025e 0x5a41cd802b0369 0x12cc306402b876a)) (q (w 0x4bc35985dc82d3 0xc6c20486d6836b 0x6d419482f484df 0x5a609785dd02d2) (w 0x6d606380bd0b55 0x9bc0da81690bd5 0xc4404c80e901da 0x12cc19841698bee))) (q (q (w 0x1ea4306416982d2 0x6d40b486f2836b 0x5a42ee812f0bd6 0x1d612c807482d3) (w 0x14f20dac4590b5d 0x1540e7426f8792 0x6600c81a6839f 0x164408a84110b05)) (q (w 0x29c2c88177014e 0x45621e8210814f 0x104c0bbc7e5014d 0x11542d785eb0423) (w 0xd043b9431b88ba 0x106c2e843298666 0xcd6323876a8663 0x16a4206810b0479)))) (q (q (q (w 0xd3431785fe869f 0x1c9c0b5810b0c0a 0x2b40ab8663066a 0x183400a85f703b2) (w 0x90a056c1690a22 0x109405681ff0a1a 0x16a40ec834f0c1a 0x7c36385f6815b)) (q (w 0xcd407181e90efe 0x5a428880d7019e 0x17da067c5eb03b2 0xcd43bf86d10606) (w 0x1da410186630216 0x17ac164842b019e 0x15e42d481d9015a 0xbd2056c1690a22))) (q (q (w 0xa2c2f540cf8606 0x1ec0b48511019e 0x38e10a828a819f 0x8940f2814b0e89) (w 0x2ac088861a8217 0x144410a810b0a8e 0x1ec04e852d02d2 0x5ae30c84948217)) (q (w 0x42e056810b03cd 0x17dc00480750efd 0x151c112835f0582 0x5ac05280ab055a) (w 0x144403d80cf0fea 0x1d6175821502d2 0x1dfc2fb835f0d51 0x144411281ed0296))))) (q (q (q (q (w 0x2ba067c2eb02d2 0x2be05581110c32 0x2bc2a380d3019d 0x8540b4851100ea) (w 0x14b40fb82f480eb 0x52c0f6407580ea 0x38a057c4d3044a 0x103417780af00f6)) (q (w 0x2cc0f9849b096e 0x5a428880750bd6 0x53c0f64075842a 0x1d419a85ab081a) (w 0xffc203840903ba 0x8f405685790216 0x9a4130800880eb 0xde41da83d4815b))) (q (q (w 0x33e1818238815f 0x1772069c32d0bb9 0xb92071c5eb025e 0x115c2ef410b8846) (w 0x3d61ad80f482d7 0x38a0efc1df0ccd 0x104429041f388aa 0x9401181fc83ef)) (q (w 0x38c31a80748473 0x9860b4851080eb 0x9a6195832f0a41 0xc6a145c45b0aa5) (w 0x1c2ef42ad800e 0xb9600385e08583 0x43a109c2130a05 0x542fb42ef8612)))) (q (q (q (w 0xcbe02585de85eb 0x148a1a7c6c3014d 0x16ca1a9c5210096 0x89c3754355883a) (w 0xdc63bf80a6844f 0xbd21bac0070bed 0xe06003837b88b2 0x175201cc0390ba1)) (q (w 0x521c4c417082a 0x2440f5438f88b2 0xcbc2e9409183ba 0x10e419b844a83d7) (w 0xe4605987aa865f 0x15b21cac0050491 0xe042ef43978efe 0xe5c2ef43818b62))) (q (q (w 0xe6619885e0872f 0xe5208ac20d0229 0x46c268420d8012 0x1d6c30b8230872b) (w 0x117c17a439b8156 0xe7e22c85ea873b 0x14c21d0c6810b79 0x1d442b643a78792)) (q (w 0x15aa1d9c579000e 0x9521d9c3b30836 0xfdc1f782ab071a 0xefc3e583d10926) (w 0x115c2bc83b30ae2 0x10542b842ab8ade 0xa742bc830f1002 0x106c2b8438d8556)))))) (q (q (q (q (q (w 0xe361c6856b1002 0x15b41e585cf0ac9 0xe9c155838d0612 0xe3624b82e08557) (w 0x13a1d3c74b014d 0x29a027c06f0f2a 0x4dc25d409d813a 0xbbc18481378dba)) (q (w 0xbbe15585670f66 0x159c2b680070f65 0x1972177c2ef0556 0x125c1d54309857e) (w 0x43c09b43ab87a2 0xbbc2bb84550af2 0xece1a08650826f 0x4dc18184110ad5))) (q (q (w 0x1c2b682ef0aee 0xbbc2bb84550af2 0x1a42177c7bb026f 0x15bc17785770556) (w 0x1cec0534137826e 0x7760ee80a68557 0x29a177c49d014d 0x7a405341e583ca)) (q (w 0x5260a480a683d3 0x29a1dbc4bd014d 0x26405341e783ce 0x7b60f680a68133) (w 0x29a04dc09b014d 0x22c053408f811e 0x25604a80a68117 0x29a04fc09f014d)))) (q (q (q (w 0x76c05341d983b2 0x5160a280a683b7 0x29a0a5c14b014d 0x7840a8414f829e) (w 0xee633180a682a3 0x29a1ddc689014d 0x1c0405343bd8dde 0x6be0d780a6879f)) (q (w 0x29a1eac70d014d 0x64c05343d98dfa 0xfae37c80a68327 0x29a173c2e7014d) (w 0x1e9c05343f18ebe 0x101e3b380a687f7 0x29a206c48d014d 0x14bc053440f8fba))) (q (q (w 0xea61d480a6882b 0x29a210c633014d 0x13dc05344278a9a 0x10be23380a68853) (w 0x29a21ec6d3014d 0x5fc05342d385a6 0x111638b80a682ff 0x29a225c5a5014d)) (q (w 0xf7c053444f8c8a 0x24e04980a687bf 0x29a16ec2dd014d 0x19a405344518e12) (w 0xe0e1c180a688cf 0x29a115c22b014d 0x1f4053418f831e 0x78e0f180a680fb))))) (q (q (q (q (w 0x29a10bc1e1042d 0x78404344698f0a 0x7860fc80a6810f 0x29a0cbc197014d) (w 0xc4053402f805e 0x5a60b480a68063 0x29a0fcc261014d 0x1d405342618532)) (q (w 0x24604880a680eb 0x29a14cc335014d 0xe5c05340af815e 0xcd618d85e8814f) (w 0x17a205ac0b50bb5 0x56403b43978fe2 0x4ec0f8821d03ea 0xc3c2ef4077827a))) (q (q (w 0x14f41cd84570ba2 0x1c6c21b85eb0792 0x5cc30f86b7077e 0x4f639585e08277) (w 0x121c30a868f04dd 0x178c0ad8159853e 0x15b209dc13b0d82 0x14f20f8c13b0c6a)) (q (w 0xe320fac53b0096 0x147a10ec3030592 0x1812137c31f052e 0x1ea40b6429788b2) (w 0x11842ee431f8bb6 0x196c0f4438d800e 0x1bdc171829b080a 0x200c2ab429b8c76)))) (q (q (q (w 0x4ba191c7d30646 0xffc0f4412f8096 0x7de0fb852a88c3 0xdda027c2c5009d) (w 0x10ca236c6dd0dda 0x5bc2ef446188c2 0x11c618a80ec88df 0x5bc239c41d0bc1)) (q (w 0x986001847104c2 0x4418a841d08c1 0x98423785e10026 0x101c1cf401186d2) (w 0x11cc18a84ab0866 0x54c0f242618bd2 0x10cc1ff86350d7e 0x178420e8011062a))) (q (q (w 0x5bc2f482610b5e 0x117c2ef40118bd2 0x4f21cfc01104c3 0x4f62f48177083a) (w 0x17aa129c1db04a5 0x442ef8457027a 0xc6c09ec39f0b5e 0x101e0ee81e6873f)) (q (w 0x166c2b6813b0669 0x118607883988867 0x10cc19a86b7014e 0x11be00385e8814f) (w 0x1c09e4471855a 0x17d223ec2ad08eb 0x166a241c28b0c86 0x17a21c8c3930722)))))))))) (q (q (q (q (w 0x3ec28844858392 0xb34165820c81f7 0xb2e160828a841b 0xb360ab815b0631) (w 0x28a18cc14f07e1 0x100c17b836f05a2 0xb4622c812e8147 0x8941ed814b058d)) (q (w 0xc6a11fc493047e 0x12c00882c78096 0x60619e818086df 0x604187830308dd) (w 0x6060c08303055a 0x6040c486b90a1d 0x13423a43f18826 0x7c21f8c41307e2))) (q (q (w 0x6040d983f1000e 0x13bc1a1827888df 0x134408881170a56 0xd7435c85db0f8a) (w 0x6061f8818108de 0x17f213cc39b0a81 0x104c0c0439b8d72 0xfc6376863a8303)) (q (w 0x17a400881f10a09 0xd6428f4011800e 0x14ac277865304b6 0x6042688111022e) (w 0x44026850f0bb6 0x1ae400883230f8a 0x5b2008c4130022 0x1341b783eb0132)))) (q (q (q (w 0x1ec1f541818022 0x140c09b803f01c2 0x1ffc3a0425b8c6a 0x60412d8619042a) (w 0x440b686b90bb6 0x8fc0a7825e82db 0x11a429d423f8536 0x604281816d0156)) (q (w 0xc3c238416d8022 0xc8c1eb863b0402 0xcf422484030fa6 0xbb4051416d82da) (w 0x28e20183f906ba 0x91c102814702b9 0xf5c05680050016 0x11341fc84030146))) (w 0x43c0c081ef0892 0x147 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16980582487),(2,119860593524869),(3,2072663),(4,119860593524871),(5,119860593524883),(6,702641815212294172),(7,62871669684270893469147278),(8,1139534413735321653),(10,138555177050236),(11,125355601207437),(12,8707818074225618821284),(13,463918594066292761),(14,8560320698774942154901),(16,1044961022799651021),(21,71939609694261269792940167),(22,118758464233607),(23,127008962437172),(24,589330793846625478553500041268),(26,4827787959666002072814074915397640),(27,9187437920985398296600),(28,9187505487084369928276),(36,1616840098673115167),(37,16979255381),(38,1139534415212847257),(39,68008571363925146853294214),(45,557121078272726585324201902213),(46,10330316308810393894920),(51,8301967165713808564359),(52,6383334645262242160775),(53,7674561686727914750087),(54,30527775260712291088408584),(56,923334691171475592),(57,1121518367771648213),(58,9298122889581065871412),(59,6287809440369651736244738735775769),(60,31133049881308641494245398),(62,8707894651364685422644),(63,136354743648309),(64,139103590686877),(66,136904567431383),(67,9297843628468399939605),(68,1013428677709635729),(69,84122639949876),(70,959380530352267398),(71,86321663205428),(72,117108995416116),(73,90170490822708),(74,84122639835188),(76,117108257234996),(77,86321663090740),(78,117108525670452),(79,117107988668468),(80,1062972121566273712),(81,76472860116369144305688631),(83,74356833982058036848148505),(84,702640713217089569),(87,127008962355252),(88,67102135271649454511538321),(90,116556286443604),(91,138553766936629),(92,8449622214436684669076),(95,1139538262832316561),(97,1013428127484076185),(102,9150553421901131186296),(103,123709756727509),(105,9298113844446847803421),(111,227056064061462),(113,138552828133500),(119,2150128559605231334346751075393563),(120,136905708282069),(121,702645111263600673),(122,9224385467181551575197),(125,9297843639466133823521),(131,125358553333813),(132,8301967182756440096913),(133,136904567357655),(134,711652309847171095),(135,1139534415481471191),(138,74357276821024790829031602),(148,125354794983452),(151,8322211925),(154,977398225181523992),(155,1376296),(157,616558824216299311820578299929),(158,117658012811350),(159,7181353014),(160,127008962699471),(161,589328980125787105439928926342),(162,125905424130100),(164,95118292983860),(165,125905692565556),(167,125905155432500),(168,774711505958502453),(170,138553499222100),(172,4340913531169634570288724172898329),(174,1130522268155822230),(178,123709555384525),(179,5829873724570430832665),(180,138548733771828),(181,123159664631894),(182,1139534413735559223),(183,136904567431321),(186,139104060448925),(187,16980123700),(188,16980418653),(190,127558785278117),(191,100615851286580),(192,1139534413736124471),(193,255034388472318876668064350216),(196,1139528367697231896),(197,9335169515514951745656),(199,6752192951791825158168),(201,125356876300340),(202,711647910324084761),(203,9335083949869669654580),(204,227053312335910),(205,12483674284),(206,8264852992934283845665),(207,9335183040058198859959),(212,8707908164362255843521),(214,1062963875161890992),(215,1107986125392363572),(216,1261023840260243473),(217,1139547059529613432),(218,117660630098006),(223,9335034403677772824780),(224,106115355779217),(226,936844940431990924),(227,139104932921564),(228,136347495702615),(229,9187491959239500570760),(231,936843840786145422),(235,16913006713),(236,12282388532),(237,12550823988),(238,12013690932),(239,9076834018295018873000),(240,1031422182813761588),(241,1044961021926613044),(242,11946721332),(243,11946590260),(244,97867541938228),(245,1139533865390080096),(246,11007066164),(248,75263528346716224587472921),(249,138552828133497),(250,1139528367697281054),(251,136353670201372),(252,138546787024920),(253,163281637924902),(254,104465886920854),(259,9150598491986426708088),(260,864771401797632121),(261,824242854582845526),(262,117112150016204),(263,1139528367697477686),(264,16980123769),(265,1121512867729408024),(267,75264081897717704300724277),(269,1116972980930379873),(270,69219305198682468769243342),(271,131405532577964),(273,106115691372716),(274,106115691282591),(275,1040437629077045423),(276,1013430327178862751),(277,584376917884796161216939851828),(280,10330559516385485201430),(284,104465886683271),(287,76473007654286338416697396),(288,139103657705574),(290,108311694327940),(291,109411205955716),(292,116008275722372),(293,124804368744580),(296,9335052420825128099997),(297,106114885918772),(298,139104932896980),(299,8302025743299115630788),(304,123159664312385),(306,463918594066292767),(308,954848891298914397),(310,8191327264457945718919),(311,9150589484786903531640),(312,7932955736241568268447),(313,138555109081173),(314,136347495620673),(315,972895729294188679),(316,564548414173739834156765224985),(317,136347764326487),(318,1261043631469543441),(319,1396163717603188761),(321,112709740839044),(323,3468379712770348843016),(324,113809252466820),(325,16913268857),(326,74357424264358147099312296),(327,120406322233476),(328,123158255108150),(329,139102919524565),(331,138553900974145),(332,9298118361792853803060),(333,1139536614034538548),(334,139104932864213),(335,10920936392636995239961),(341,1121500773102043188),(342,16980295801),(343,1076479072627450006),(345,1139536064413335652),(352,139103255052384),(355,139102583201877),(357,123159664599136),(358,614090199131996715687700930599),(359,1139534411320164492),(360,5839167553),(361,1031424930250530868),(364,463918594066292758),(366,9113736533434378256436),(367,136353670496320),(369,139103590449316),(370,139103523487844),(371,8412706206641659551796),(372,8523427206229543993549),(375,12282011700),(376,1013430876934693071),(378,138555176222816),(380,999917878962077846),(381,8191322758108935544991),(383,1139537164662710374),(388,1139534415682797773),(396,9335083946567913218100),(397,14362288214),(399,1139527264225919060),(401,139103322169557),(404,9335065932723589333078),(407,139104060399829),(408,117661972078678),(410,16644751446),(412,16980336797),(420,9335169515514481582200),(423,616563055420211386168579899444),(425,1139528367697264668),(426,125357210992693),(440,8412152194057900466201),(442,123153624596567),(445,138555175993409),(446,136351723790456),(447,16711606441),(448,1121519466880434272),(449,9335174016364457558068),(451,139102986444959),(452,15302557821),(454,954829647295184961),(455,138555177050177),(456,963870386418819095),(457,819741999438700567),(458,3579051186508106293273),(459,1117010367547162744),(460,125358688600150),(461,1026944424527986788),(462,138555176222785),(463,14362550358),(464,138553499058240),(467,11946467380),(468,689132665597231156),(469,9335092958719668560078),(471,1013429776952918153),(473,16980385997),(475,1107989974219931700),(476,12282134580),(477,12282265652),(478,9195003956),(483,9298230997419579277484),(484,1581215),(485,1581239),(486,105015844151461),(487,968391031027605556),(490,1031422181135917108),(492,15235055668),(494,12953313425),(495,1139536063003689012),(500,131407076245678),(504,9335169519913803563128),(509,117109935022132),(515,9933316148),(518,125906363719732),(519,108311828545588),(522,9335065929424986906676),(528,16577101876),(531,972895727280873524),(532,972861641883426868),(535,139102516387892),(537,64684652612342609663664153),(538,1121531562515169449),(542,16577232948),(543,138555311210687),(546,1040435979809374260),(549,5608481308422950846488),(551,10537295924),(552,1121522215525097524),(560,9187586559575116660822),(563,9335174021312259760180),(564,139101174226996),(565,3514649),(566,76473708689114533082038392),(568,16980574422),(569,125358687567925),(570,139102583464056),(574,16980295833),(575,3547417),(576,3416349),(577,16913465568),(578,136353804124257),(581,3481897),(585,139103590424753),(591,972878135497531540),(594,16980345005),(595,139104999653550),(596,16711876823),(598,3416405),(603,3514711),(607,1026900988382969956),(614,123709958062287),(615,1071986468653228208),(626,657604719426961424),(630,12953534641),(640,684627416702812184),(655,1117012568181407864),(668,711649014467035166),(676,1139540463667945636),(679,138552827191382),(680,954843394345042004),(682,10920940892388331913241),(683,1139534415213011140),(684,999917878961578119),(687,16980345006),(692,864771401797632064),(698,855784545857036423),(711,105015642783903),(715,819735405523927094),(725,1134987379439861884),(732,1139541010806137001),(735,963850593599782998),(736,1035908187637710950),(737,1008886589873487968),(742,1116972980930379896),(755,9076694401208206639236),(761,8264965591174996852832),(773,1860034478551121945),(776,28412966809682178847457288),(778,3383607),(780,154485544902678),(781,2287643980713353723924),(787,9335115471769868869780),(789,139104798736604),(791,3800484194429417340950),(792,1139538264443338948),(794,1581225),(795,9150409306713055330424),(796,9150274193224595308596),(797,16980418780),(798,16980476083),(800,16711876791),(801,138555109081185),(807,9150287705672744869909),(809,16980222109),(812,1139541563179573456),(813,116561924366485),(815,123158188204128),(823,711652310518341665),(824,138555109081153),(825,7822243731756700311687),(828,136904768676053),(832,15033958525),(833,9150598493085333971064),(838,125359358738517),(842,1337586683192967176),(844,9150337241971252297848),(847,8560320698775009263749),(848,138552692973652),(851,136904768675993),(853,972895731307806868),(854,10920940892388331929625),(855,1026918033095172228),(858,1540287703248265241),(859,16712122597),(860,16711950551),(862,12953567377),(863,1581229),(864,2040039),(868,9150553435095270719608),(876,136904768757913),(878,123709555400911),(883,136354743648341),(886,9335169517714511872120),(890,16913170553),(891,16980590821),(893,31434358953969869062979592),(898,1040457422433992870),(903,9076770979996407218326),(908,990882638268104837),(911,792725353370058887),(913,125354526810136),(914,954848893111279751),(916,136904298651801),(919,136351723749440),(923,9297978755151536250903),(924,1130533264211607716),(926,16712007863),(927,1612345298226176038),(936,16711868629),(939,9150589481488032718968),(940,16980123741),(942,139103321989277),(946,1261030437799796756),(954,106115154444463),(955,16644571233),(960,2029313002488157380616),(964,16980418747),(965,136354475212865),(972,116561185243190),(973,1139547607807819828),(975,9297978721614351212598),(977,138551350796352),(980,16711868569),(982,139105000005852),(990,972864940955279495),(991,118757524668551),(992,139103590645933),(993,139103724937428),(994,136352394838046),(996,33249297426092078395867158),(997,139104932896988),(1000,136904298897591),(1002,136352394838070),(1011,123709958094993),(1014,1116979577060253751),(1017,1265559328208117785),(1018,9076798002144061571207),(1019,16712007895),(1022,1139538264443338916),(1024,16711983320),(1028,16711876777),(1029,16712122537),(1030,9187523506980572004504),(1033,129757943029936),(1034,1062977070777794597),(1037,16711983287),(1039,131407143190700),(1040,136903493345433),(1044,1121531562716569813),(1046,8264843959344669401113),(1049,711647912471830561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676430,get4 s2676430 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676430 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1ae436e84110dd9 0x6c2051c0a302da 0x151427782210c32 0x1b9a056c50f0a56) (w 0x33405641478d72 0xc041c580a5029e 0xfe420084030886 0x4e417140a58dee)) (q (w 0x2941358603053e 0xdb437682d7049a 0x12b4245863b064e 0x484072847908f6) (w 0xfc05180810a56 0x13bc0a381370a1e 0x6040b686350d72 0xc6402c40a38022))) (q (q (w 0xd0c0ba82a3034a 0x28c03d864f059e 0x6040b686b9028e 0x1940cd40a38022) (w 0x65a007c281001e 0x704007814b0032 0x3e22384010876 0x1514055861901c1)) (q (w 0xf6c11e8215044a 0xdcc1a1864f001e 0x5b416a835d0576 0x4dc0c0850f007e) (w 0x4435c86350146 0x441ef86b907e2 0x3e0b684110c6a 0x4dc110803f0305)))) (q (q (q (w 0xe4436085e308a2 0x1d741a9811103de 0x11a40fa81810312 0x12c00882c70366) (w 0x66007816d05aa 0xe62032c635026d 0xb54025800f0032 0x1c198400f82da)) (q (w 0x11c414e82b3053a 0x28e15681b28033 0x46c05582210c35 0x113c1d385cc814b) (w 0x1662056c57503b2 0x34c29640e18f3e 0x10442cc40d384d2 0xf441df85488237))) (q (q (w 0xefc00c41478032 0x19643c4821e82db 0xca40a382b902fa 0x1b040b680190f96) (w 0xa7a0b6c261028f 0x11220bac03f0d2a 0x5f61fc842105b6 0xfe4111880b014d)) (q (w 0x4f428284490476 0x157c0e184a5085a 0x79a0c1c16d0b5e 0xffc18b82db03e2) (w 0xdfc40588090b36 0x10b409e8505028e 0x6960c1816d0b5e 0x1414219881b08e5))))) (q (q (q (q (w 0x29a0e0c42d027a 0xc5c16d817d0772 0x5b42d781c10706 0x10b409e8505028e) (w 0xcd4053c1a50306 0x26420783ce828f 0xc1c04c87be82db 0x17d20b6c39f02da)) (q (w 0x5f62e987a90822 0xe7a0c1c18d026d 0x3b20b6c16d02fa 0x2540b6830b077a) (w 0x11540b4417d873e 0x1734026c04d031b 0x69618584270d72 0x6942e1808b080d))) (q (q (w 0x4da0bec39f02fa 0x70c1214145828a 0x6a438285fc834b 0x5ea0e0c3a30762) (w 0x180c09c815b03f6 0x7040c9870503ca 0x66c0db82a103b6 0x69435f824306ee)) (q (w 0x169c2a28221075e 0x9c019802d0d72 0xd641ae8009026e 0x9dc022855906be) (w 0x13418580c701d6 0xce1cf817d02da 0x5a2022c1dd03d1 0xcc026c45702ee)))) (q (q (q (w 0x5b606481ae8067 0x2f605e80c70b99 0x79a063c435026d 0xe5a0bdc1ed04a6) (w 0x176a0bec2eb0822 0x6040c641938426 0x26420883cb0b32 0x20041c4418182f6)) (q (w 0x2642338315002a 0xf2c0be41c182f6 0xcc0e086390792 0x174a0bec18102f6) (w 0x5ec04c817d009a 0x5ee20b812e809b 0x4da019c033009a 0xf2439b404d85b2))) (q (q (w 0x20842d48809009a 0x1b0407186050626 0x13621687a9027a 0x13421687a908e9) (w 0x1cfa026c0330832 0xcdc00440498092 0x7340d3417d868a 0x88c11381de8303)) (q (w 0x69e252855f0b72 0x706093811309b1 0x70e29d84110a89 0x736091811309e9) (w 0x59e0e6816709e5 0x19bc29f81190a0d 0x170c095800c839b 0x3cc41685068257)))))) (q (q (q (q (q (w 0x34089853881e7 0x70a0eec0950116 0xc4418a81f70226 0x49c02384d88387) (w 0x135a0efc5130a72 0x44c08e800d008e 0x1efc07680bb03be 0x7040fb400d81d2)) (q (w 0x3ac1018041084a 0x2640ee8673005a 0x360ec81c3001a 0x49c277841109cd) (w 0x10940f3809903ee 0x76402080250406 0x19c2016c00d0182 0x3a620880418366))) (q (q (w 0x3a42e8838d0c71 0xb407381cb0132 0x3406080670186 0x1ca4208851e805b) (w 0xea41418289051e 0x102033c0950116 0xc54185831108ba 0x340168067093e)) (q (w 0xb622c8168801b 0x1492006c17f0019 0x106089811f02fe 0x106c2a04067801a) (w 0x14e418982d30426 0x30406d80670a8a 0x14e2033c0bb018a 0x672061c5c3023e)))) (q (q (q (w 0xb040c640e99066 0x10a403380c9023e 0x31405d80c301d2 0x14fa033c00d0182) (w 0x34060806708be 0x13a4093852480cf 0x11c00980930152 0x19c006809501ce)) (q (w 0xb60f5802c8027 0xb4186845d0be9 0x264045812b0f7a 0x149409384e90772) (w 0x4c006853f02fe 0x36006804108be 0x1441de805b0201 0xb6012806a8027))) (q (q (w 0x10626a813109d1 0x11e09681330a0d 0x170c1dd83cd0e3d 0x8b404d808f00aa) (w 0xaac1dc82030b1e 0x1460ec85f5084a 0x1a438f86af0775 0x26c225840d00aa)) (q (w 0xaac1dc82030b1e 0x144098850f084a 0x73422e80fd03b2 0x10600680470082) (w 0x63a023c44b03cd 0x26c0f3405181fa 0x14409885f300ab 0x7640e6804101a2))))) (q (q (q (q (w 0x6ac0274041801a 0x13e03080d102be 0x7fc21280550c6d 0x13e0ec822f009e) (w 0xa32009c09b0025 0xdfc20581bf087e 0xa2412586c1084a 0x18dc14782490506)) (q (w 0x3540ec83fb0026 0x4e02780cb01a2 0x14e406b82d10a79 0xfec08c853b089e) (w 0xb44282404f83b2 0x64c0f3844b01ae 0x7641fd80fd009e 0x3422e80410026))) (q (q (w 0x4c177804e80ab 0x4e006845d0082 0x4c028800300a9 0x3440234003801a) (w 0x76426a811d09ea 0x4e00180fd001a 0x13ac078841b0071 0x1094272809b07aa)) (q (w 0x13bc06a80d10196 0xc009812d032a 0xe020845d03b2 0x1034273841b09d5) (w 0xaac1dc858f013a 0x1174096819509de 0x103439140138006 0x27427a82130b1e)))) (q (q (q (w 0x135415583b9023a 0x117400680130a1e 0x1adc35740138006 0x58c1dd82c500de) (w 0x26c22580250052 0x143c21283b90406 0x117407e800d03b2 0xa600980030082)) (q (w 0x5c41a780170059 0xeec162837f0d6e 0x1b042128203035e 0xc020823503b2) (w 0x15c03540178026 0x163c05882390d06 0xb6162805f039e 0x3d40e280570a3d))) (q (q (w 0x2b41fc83fd02e2 0xedc22281fd0212 0x1732023c02d058a 0x11c2c78149089e) (w 0x46400b8545005a 0x10400180130052 0x48c287400388ba 0x3c439240138a56)) (q (w 0x117400984250772 0x5e006800301e6 0x80c0d7837f02e1 0xa6360842503b2) (w 0xa406583a70a01 0x4c00b816703b2 0x5e006800308ba 0x1ae41c7829d06a5))))))) (q (q (q (q (q (q (w 0x117400980170246 0xe006800301e6 0x170a006c3c10c61 0xcc104401788b6) (w 0xf2c00785968053 0x10622e85cc805b 0x16fa023c3e907d9 0xb400b404f800e)) (q (w 0x1d4402740178b56 0xa3c14480170a3e 0x173200bc5ab0506 0x1c2d5404f88ca) (w 0x170c3a8804e80a3 0x91400b85690aae 0x5e02885bf0b56 0x116c2e1802d0411))) (q (q (w 0x3410b404f8b56 0x1464058136801b 0x147c006841d097d 0xa3c122824b009e) (w 0x3614482830b56 0x13e35c83710b85 0x1ea42808551025e 0x6fc211880b026e)) (q (w 0xa24141828f002e 0x29a02ac5ab001a 0x116c0e4405b800e 0x19e154826e80bf) (w 0xaa034c28105d1 0x1154006402b87ca 0x23e1e2813680d7 0x4da049c1d1026d)))) (q (q (q (w 0xf0409b40958786 0x2a60e981368133 0x4da021c043026d 0x61c09b40ad82c2) (w 0x2ee0c281368163 0x542060c17302a5 0x15410d40c382e6 0x170c0078208818b)) (q (w 0x1542e685ab018a 0x10602a8040818b 0x165c02083cb0ad1 0x8fc06c4041818a) (w 0x66c1fc82fd0eea 0x124c3c486f7063a 0x9241238033005a 0x5c144828f037e))) (q (q (w 0xe141df81970506 0x16ac125824507a2 0xefc2e68209001a 0x92c12283d1070a) (w 0x1154006c0410b56 0xb61df85cd002f 0x1732020c4570019 0xb601680170fee)) (q (w 0x1b62014c06b0051 0x11640064055811e 0xa42e6804d0ad2 0x1ae02085c28053) (w 0x2c2006c4190019 0x55c1f783c70346 0x23c21b40c587c2 0x170c187801b0193))))) (q (q (q (q (w 0x170401485010082 0x1060bd85510d82 0x165c21280f100d5 0x17340bd85510082) (w 0x1ae21180508083 0x32e2e680410b7e 0xb6020802d0b7d 0x1404016804f0195)) (q (w 0x173402085bf0052 0x1d2006c017001a 0x16d200bc1d70826 0xa6360850b009a) (w 0x95a016c2350eed 0xa1403440418592 0x24c04c83f6809f 0x1f5203ac2bf07a6))) (q (q (w 0x1042f480750036 0xc44287833b04b2 0x17a203ac30f0c06 0xcec12c804104ea) (w 0x13c18780750b76 0x13e04a86a68083 0x18aa03ac25d0d55 0xb243fa826d02fa)) (q (w 0x34615884ce8197 0xf4424980cb06ce 0x35e3a885d28197 0x8e01180270e1d) (w 0x9e175804d0701 0x9c2fa82eb0595 0x36615381ac804f 0xc02073c41d0bd9)))) (q (q (q (w 0x84414540a18142 0x8c05d40e98cbe 0x112425380ad05b6 0x27c20281db001a) (w 0x24421e81ed03ca 0x36405040238126 0x28622d80e8813f 0x14004800b0019)) (q (w 0x261a08333000b 0x2e2d6800f0f31 0x2640a283d90ff9 0x1174208800a815b) (w 0x7c06140bb8142 0xc6c19180ba803f 0x5d205dc0a1000e 0x177428885a9010e))) (q (q (w 0x6c2d440878c0a 0x2ec0f940c38c0a 0x33c0b2800481d3 0x12067c3030dba) (w 0x5a075c22906c2 0x33c37a40178176 0x115405d80a1002e 0x22e04583b8802f)) (q (w 0x12013c0270bbd 0x9c283406380c6 0x2860ed81e4804f 0x26e04d871903d1) (w 0x2ee2ca803309f9 0x3b62d980330a11 0x172079c3370009 0x18c037405d8156)))))) (q (q (q (q (q (w 0xaf4002406380e2 0x18e054807100c6 0x10041f380210009 0x10c2010c3f707de) (w 0x1a428f406f812a 0x7c1c240718282 0x7e3d684010ffa 0x7a07ac3bf0cf1)) (q (w 0x42a00fc3bf07a2 0xbfc2f740fd861a 0xc1421180c68203 0x42e00f80e68213) (w 0x157c0c8842300a2 0x44e22f83270d72 0x15c1e981c5008d 0x44c1bd40478586))) (q (q (w 0x1f042f6405788be 0x176a085c10b083a 0x117c02b85f5019e 0x107431d85fc80af) (w 0x15e20f80568227 0x1208cc41f0bb5 0x43e184810f05e2 0x47628482790b3d)) (q (w 0x47e2d8832b0b79 0x39e05b832b01cd 0x644028801f06a9 0x48e21183270abe) (w 0x41c08ec41d0239 0x142028365034e 0x113432983390892 0x129400f83050846)))) (q (q (q (w 0x41c1968128824f 0x1294182801f024e 0x48c028810b064e 0x12a42118057064e) (w 0x47e08f85ac8217 0x21a093c3050d41 0x6a407d8295102a 0xd9400283d3008e)) (q (w 0x3841ca854706c6 0x144405b83bf1036 0x1b0406981270656 0x107c2e94047860a) (w 0xc14085811f008e 0x108c02880570952 0x1eb41e88020808f 0x21e0cf84488043))) (q (q (w 0x7c04383870239 0x7c0838051094a 0x15c09184a500a2 0xc9c02380730846) (w 0x55435b80e6803f 0xc9c0238073003e 0x1d642dd401f8846 0x82023c01f00ae)) (q (w 0x24c3d680990872 0x11c32140218abe 0x1f5200fc01f0bea 0xd7410e4047801e) (w 0x1942dd407386b2 0x11c20c860c810f 0x15e02b85bb016f 0x7e00f86b9003e))))) (q (q (q (q (w 0x115c306817900fd 0x7c3d480570bea 0x15e35e84ee803f 0x2641e888130315) (w 0x46403f80930042 0x17d43bb85f50c86 0x56c03b81748043 0x36430182fb0b4e)) (q (w 0xd140c580710eae 0xf44249863b066e 0x11dc30a85cb0c0e 0x1fc164803f01ca) (w 0x534029818080e3 0x27c1f386c90336 0xfcc31d87890316 0x75421582c907a2))) (q (q (w 0xad415b84ef00fe 0xd44052836b0b4e 0x130400f80710a8a 0x49401f80e508fe) (w 0x16ec32181190106 0x143c2fa80210a56 0x44a00fc5f5005a 0x17d4321801f068e)) (q (w 0x36406882f68043 0x1bdc1a483f90806 0x14e1e884930c76 0xc7420e85fd0c86) (w 0x17d400f85bb0042 0x186200fc5f5005a 0x2ac11e8231042a 0x7a010c50f0b4e)))) (q (q (q (w 0x843e24071819e 0x21c2dd80710bb6 0x43a010c5bb0796 0x1c6181833d00e6) (w 0x84338801f0232 0x33c08c401f80fe 0x1ce04b80748043 0x107417082590bf9)) (q (w 0x19c1f94075868a 0x36431382af05f2 0x124c1e8808d017a 0x10742fe80cb00e6) (w 0xa4c03a851f0792 0x176c09a82c90b76 0x190c175801f01b6 0x117c010841f0bea))) (q (q (w 0x7c01085f4803f 0x1ada010c751003f 0x107c2ea40738846 0xefc0108075883a) (w 0x1adc03a4021803e 0x7c21180210cf2 0x4040368528803f 0x7c24240218bf2)) (q (w 0x1d613d85e880db 0x10405c4077803e 0x1b405b85f480ff 0x116403b406d8b76) (w 0xdf4306406d80da 0x7c02d4077800e 0x29c2a7408380da 0x16f2043c06d003e)))))))) (q (q (q (q (q (q (q (w 0x16b2046c511009a 0xbd204bc503009a 0x1b4052c01f00b6 0x1b41b480a48157) (w 0x2de09e8504814b 0x17aa05cc425018d 0x16c2de40bd814e 0x6c320820e818f)) (q (w 0x17743608241062e 0x32e02680bd025e 0x2e618b80b90071 0x16ba04ac095086d) (w 0x346036801f0276 0x14da069c7d10b35 0xb64132810d009a 0x14dc02684f481c3))) (q (q (w 0x1343e884fc81cb 0x2e605c8598809b 0x324073c30f02d5 0x3ee036801f017a) (w 0x1742080c4590179 0x34a07dc01f01f6 0x174404385df01a2 0x40407d806d003e)) (q (w 0x16ba043c01f00da 0x2f422c801f00ca 0x166a068c06d003e 0x16bc1cc881b0276) (w 0x21c16a801f00da 0x7c05e845901a2 0x16c2d4408780da 0x31a068c06d003e)))) (q (q (q (w 0x106400f806d00ca 0xf9c15e8142818f 0x18c00280610086 0x2a405f82510abe) (w 0x13a41a582f5068e 0xbcc22c85250a7e 0x99c03c86b504fa 0x11ac059808f003e)) (q (w 0x12dc22f86c10bde 0x31c043827f0936 0x31c22f85d300da 0x31a030c0d10087) (w 0x10c2ce806108c6 0x18622c80c68087 0x10e03080a50085 0x10a030c08306f5))) (q (q (w 0x10e036808f0e7a 0x10c04382d1018d 0x7c02d80c28087 0x21c021806d0d82) (w 0x442d0406388ae 0x1b436085ef0b6a 0x167414e820e8023 0x1b400f80110036)) (q (w 0x12008c043010e 0x59411480eb099a 0x2242704079861e 0x14d408881170a36) (w 0x30a044c30f00f2 0x21c02180110832 0x46031806d0d82 0xa5c010829d04a9))))) (q (q (q (q (w 0x4422f803f0bde 0x8603686c10086 0x4bc17a829d0b31 0x8400d84590b3a) (w 0x44043806d08be 0x861e580118086 0x1842021c0830f46 0xefc1aa406386ae)) (q (w 0x10c01085b11052 0x860368011084a 0x8422f806100d9 0x44320806c8043) (w 0x7c01080db062e 0x2c0f5401186d2 0x1064071400b8096 0x7c04380110016))) (q (q (w 0x1164071400b8042 0x2c010801f0106 0x115c02d808c8017 0x117c00f800b00da) (w 0x9c18780c88023 0x86036801f0016 0x2dc014807901c1 0x1164036801f0016)) (q (w 0x13422c80368087 0x2ac021806d0016 0x2c00880270042 0xc7c1bd401f803e) (w 0x4400f80970a06 0x2e20f800b00da 0x2a008c07901c9 0x1a4002400b802e)))) (q (q (q (w 0x860a083aa803f 0x9c201bc34501e5 0x1ea43bb40438b1e 0x10542fa800b0066) (w 0x5a400b800b0f52 0x11f40b4404b8016 0x32025c00b0096 0x60c0128299008a)) (q (w 0x26404981e30162 0x82022c00b028a 0x8a010c3d1065e 0x1d4430640238016) (w 0x4243bb404d802e 0x2c0a2802280c3 0x17d2011c04d00c2 0x424011806180e2))) (q (q (w 0x182011c04d002e 0x3d402680170eee 0xc04066854480c3 0xfcc0ad80670f02) (w 0x66c3ba83e70b4e 0x49403e822b0296 0x14ac1fc840101b2 0x111c31e8603006e)) (q (w 0x124c31d842f0f12 0xfc16483d10042 0x143c00580470bea 0x13403080230096) (w 0x1d2010c751002e 0x16f2011c021002e 0xde011839d008a 0xdc360881b0185)))))) (q (q (q (q (q (w 0x8c05e804b0a22 0x8402d40378042 0x1164010c0370046 0xde22b80208047) (w 0x16ea022c0170a1d 0x12e0118047802e 0x7e1b0835b003d 0x2c02580330089)) (q (w 0x2c0a7869e8097 0x1860058090809b 0x78c0c186990161 0x51403080990126) (w 0x5c01185bb0016 0xdc06785f480cf 0x12034c0170bd2 0x1f9c1fa832107c6))) (q (q (w 0x41402c81d5058a 0x13401185bb0206 0x180c1bc80af076a 0x19c02580690036) (w 0xdc2fa807f067e 0x16005809d002e 0x17340cd84ed0055 0x147c19280f701f2)) (q (w 0xde41da804d040e 0xfe40578225003e 0x59200fc00b07fa 0x1fcc02e402b8082) (w 0x98c16640418442 0xd422986110c16 0x76c08a40358166 0x66c106851f003e)))) (q (q (q (w 0x8941bc83e507c6 0x11da00fc00b015e 0xfc09081b1006a 0x15c00d86030166) (w 0x89422b85f5003e 0x16ec05780410a8a 0x1429583b508b2 0xfc034801b0c06)) (q (w 0x5c010804b00ce 0x115c2fa802b0016 0x32002c0170042 0x60c05881e3004a) (w 0x51403080990126 0x8c397400d8016 0x1600280170b4e 0x3d4002401f812a))) (q (q (w 0x940738436804b 0x860028021077e 0x3400f830f0b61 0xc3c400400d800a) (w 0x960028027003f 0x9400d801f0bdd 0xbac00286c1001a 0x360118021006e)) (q (w 0x3401b801f0b39 0x206c002400d800a 0xcc2dd4005801a 0x2c01680170a1e) (w 0x7e00580ac801b 0x140f683d90039 0x760058099028a 0x140d9831d00a5))))) (q (q (q (q (w 0xda401685bb0c86 0x8600b800d01b6 0x4e40a281750c05 0x2c002829b0f86) (w 0x14ac32781250c86 0x176c00680db0042 0x3600b85a7000a 0x8600282550bb9)) (q (w 0x2f2011c00b0141 0xefc010812f0fee 0x2032006c457001a 0x2f2010c4310846) (w 0x5bc2814025825e 0x5c2ed402b800a 0x342e9802b005b 0x2c0f4402b800a))) (q (q (w 0xde00581e6806b 0x762025c00b0139 0x2c0ed404d8016 0x15e00582e680a7) (w 0x1e6a02cc00b074d 0x2c169405d8016 0x19e00582dc80c3 0xba034c00b03c1)) (q (w 0x2c018402f8016 0x1b600583708063 0x5da038c00b03f1 0x2c05740758016) (w 0x1f6005814480f3 0xa019c00b0065 0x2c0b640038016 0x20e005808a80ff)))) (q (q (q (w 0x2ea043c00b01d9 0x2c04d408b8016 0x23600f80708017 0x11b2048c0170be9) (w 0x25618587a9058a 0x13bc0de803d0df5 0x24400b83ad012a 0xe7c3d4815b0432)) (q (w 0x1c4006802b025e 0xe7c3d48047011a 0xf6015812f0066 0x624023c0850089) (w 0x34002803d0a0e 0x13c048403d80e2 0x116416f404f804e 0x14019804f00aa))) (q (q (w 0x19c037404f801a 0x13c208850f00df 0xac002807d0132 0x3f42fa404f807a) (w 0x2360068027002e 0xf204ac15b0331 0x5bc16f409b88b2 0x14019808d0136)) (q (w 0x2340238506811b 0xf2427f4047801a 0x141416c810d08b2 0xf4027808d008e) (w 0x17bc3608090807b 0xc2023c03d001a 0xc60028079103e 0x21401880170c05))))))) (q (q (q (q (q (q (w 0x4bc1e881470f12 0xf4015845900e2 0x5c0b785bb008e 0x112015c0470066) (w 0xf4015850b0d82 0x17d41df80208057 0x36c0068005002e 0x5c30640218056)) (q (w 0x11640108085003e 0x1d9404a8476803f 0x1834040864f0026 0x21400280170bb6) (w 0xc2009c21901b6 0x180c30683d10f12 0x11640428013002e 0x4e0158021003e))) (q (q (w 0x4c00fc00501d1 0x38c02d81b28063 0x14037403d800a 0xf2022c09900fa) (w 0x4e009803108b2 0x4c2dd800f04e5 0x21400280170bb6 0x6c02240318042)) (q (w 0xf600282df0b5e 0x562023c01b0bd1 0x10c4033801b0272 0x1940ad8047077e) (w 0xc400f8005007a 0xb7a015c02b0026 0x38a01ec5b50d82 0x1405a800f082e)))) (q (q (q (w 0x11e03d8036801f 0xf2027c357050e 0x7c002802b001e 0x3e01080130062) (w 0x167404280170b4d 0x13a009c00d001e 0xfc1ff85350722 0x11642ca84310792)) (q (w 0xefc0b7804509fa 0x166c08d85a90b4e 0x16740028013041e 0x1832006c00d001e) (w 0x574253400f85ea 0x20c185807f0bce 0xbac02680610416 0x4e3c4800d0856))) (q (q (w 0x1ada00fc0050059 0x7e006801f0856 0x27a010c0170f15 0x1bdc00484030572) (w 0xf44006842b0c76 0xa9412780ee8057 0xc9c00482d701fe 0x6e40dd82370c76)) (q (w 0x172c0f782eb027e 0x11e425684810a56 0x143c040864f0eca 0x34001801f0026) (w 0x196c39c4009803a 0xecc37b8035005b 0x1400485550272 0x180c1d683d1009a))))) (q (q (q (q (w 0x1d9423d848b005e 0x4c28780810c9e 0x740068003003e 0x3540db802a8013) (w 0xecc016402b801a 0x10c0c88069094e 0x1ab42aa81570272 0x122c00485450056)) (q (w 0x143c3b283ad08f6 0xf44009864f0f12 0x5c301860d0102 0xc017804d000a) (w 0x74010801f001a 0x38a001c07308b2 0x116400180050146 0xb7a001c00d1036))) (q (q (w 0xc00680050796 0x1c2001c00d1036 0x1ddc048400588ae 0x8c02c80c08013) (w 0xda006c00300a6 0x1d424140138096 0x7603580098012 0x7400fc16b0179)) (q (w 0x1d44004401d8012 0x117c02e83a08043 0x1c8c28140238012 0xc03680030066) (w 0x7600e80210046 0x2406b80030d19 0x76004801f003a 0x4002401f80be)))) (q (q (q (w 0x71c16d80368003 0x8606287c8800b 0xe943178093011e 0x17fc30280c304ce) (w 0x7bc36082eb00b6 0x41a680030166 0xae011801f003a 0x99c1d280210c5d)) (q (w 0x115c01540218006 0x109400285a88057 0x144064808f07fe 0x16c1e580c2800b) (w 0x400286c105d6 0x1406580b8800b 0x401982eb004a 0xac00e8023003e))) (q (q (w 0xb942ff400188ae 0xdd400e40058006 0x8e340801f8002 0x37c23b804701b9) (w 0xf7427481210076 0x4c1ab85250a7e 0x24c04783ff0042 0x9c059801b00a2)) (q (w 0x7400f844105d6 0x42f686c10bde 0xa4400180230012 0x174a004c0010046) (w 0x74000800902f6 0x178400b839a8003 0x12004c0030002 0x21a002c00905d6)))))) (q (q (q (q (w 0x12009c00308b2 0x6c049401d88b2 0x16cc1e5859f0486 0x240028013003a) (w 0x5c2fe86c10bf2 0x106c2ed40058006 0x5c00286b9019e 0x29c2f440098002)) (q (w 0x41b4800f0012 0x7622c8013802e 0x69435f800d0465 0x742d78065047a) (w 0x1094230400d8012 0xf240da401d8006 0x17a400e8013001a 0x260008009002e))) (q (q (w 0x41b48007001d 0x1e004801708b2 0x2c01a81a10181 0x2e001804b020a) (w 0x36004801704e9 0xcfc02b84090015 0x1fb4004400b8006 0x16ec1e480170b4e)) (q (w 0x22006c017001a 0x36006801700ee 0x154004817b0a05 0x3400080c9061e) (w 0xbac00c8014801f 0x24c01040138006 0x560bd80b50b5a 0x5200bc17b0a75)))) (q (q (q (w 0xe4c22c801706ae 0x324187842d000a 0x1104007808f0e7a 0x4004800d0026) (w 0x1c0bd85ac801f 0x324187800f0792 0x3e000800d0012 0x2400280490021)) (q (w 0x34014815b0002 0x5ec04b4011801e 0x24003808b0022 0x1042a14011801a) (w 0x16d400583c90a52 0xfc36080010036 0xe4c03185348017 0x2242d082670792))) (q (q (w 0x2401f800b0b2a 0x3c000800d0d82 0x2d2003c0070022 0x3c216801b0836) (w 0x240068007000a 0x5ec2cc400b8022 0x1e00480070016 0x3c401c841b0009)) (w 0x40068007084a 0x1800905d6 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h36 h44 h58 h59 h63 h64 h80 h81 h92 h94 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2676430 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1390 u92 92),(R u121 Z2939 121),Z4149⟩,⟨Z470,(R u101 Z1889 101),Z3452,Z470⟩,⟨(R (R Z718 u80 80) u94 94),Z2222,Z3927,(R (R Z718 u80 80) u94 94)⟩,⟨Z1028,Z2579,Z4037,Z1028⟩⟩,⟨⟨(R u1 Z100 1),(R u63 Z1572 63),(R u121 Z3027 121),(R u1 Z100 1)⟩,⟨Z507,(R u101 Z1939 101),Z3652,Z507⟩,⟨Z788,(R u101 Z2317 101),Z3950,Z788⟩,⟨(R u85 Z1108 85),Z2646,Z4058,(R u85 Z1108 85)⟩⟩,⟨⟨Z172,(R (R (R Z1657 u80 80) u92 92) u128 128),Z3158,Z172⟩,⟨Z544,Z2052,Z3764,Z544⟩,⟨Z920,Z2369,Z3973,Z920⟩,⟨Z1216,(R u120 Z2686 120),Z4084,Z1216⟩⟩,⟨⟨Z334,(R Z1761 u100 100),(R u64 Z3277 64),Z334⟩,⟨(R (R Z589 u28 28) u44 44),(R Z2164 u122 122),Z3902,(R (R Z589 u28 28) u44 44)⟩,⟨Z968,Z2417,Z4013,Z968⟩,⟨Z1288,Z2806,Z4125,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1487 85),(R u121 Z2944 121),Z4157⟩,⟨Z478,(R u101 Z1894 101),Z3510,Z478⟩,⟨Z761,Z2255,Z3932,Z761⟩,⟨(R Z1039 u92 92),(R Z2591 u122 122),Z4042,(R Z1039 u92 92)⟩⟩,⟨⟨(R u65 Z126 65),Z1585,(R u121 Z3040 121),(R u65 Z126 65)⟩,⟨Z516,(R u101 Z1986 101),Z3668,Z516⟩,⟨Z792,Z2333,Z3954,Z792⟩,⟨Z1129,(R u36 Z2655 36),Z4063,Z1129⟩⟩,⟨⟨Z179,(R u101 (R u65 Z1703 65) 101),(R (R (R Z3207 u94 94) u122 122) u128 128),Z179⟩,⟨Z548,(R u121 Z2093 121),Z3791,Z548⟩,⟨Z926,Z2375,Z3981,Z926⟩,⟨(R u120 Z1221 120),(R u101 (R u85 Z2742 85) 101),Z4094,(R u120 Z1221 120)⟩⟩,⟨⟨(R Z400 u80 80),(R u36 Z1774 36),Z3322,(R Z400 u80 80)⟩,⟨(R (R Z614 u80 80) u92 92),(R Z2169 u122 122),Z3909,(R (R Z614 u80 80) u92 92)⟩,⟨Z981,Z2435,Z4021,Z981⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z2858 u127 127),Z4130,(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1496 u94 94),(R u58 (R u57 Z2949 57) 58),(R u65 Z63 65)⟩,⟨Z495,(R u101 Z1901 101),Z3524,Z495⟩,⟨Z778,Z2262,Z3938,Z778⟩,⟨(R u85 Z1060 85),(R (R Z2618 u49 49) u59 59),Z4047,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1603 u127 127),(R (R (R Z3100 u92 92) u122 122) u128 128),(R u65 Z130 65)⟩,⟨Z521,(R u101 Z1998 101),Z3716,Z521⟩,⟨Z796,Z2356,Z3963,Z796⟩,⟨(R u85 Z1168 85),(R u36 Z2663 36),Z4070,(R u85 Z1168 85)⟩⟩,⟨⟨Z284,(R u36 Z1724 36),(R u64 (R u63 Z3220 63) 64),Z284⟩,⟨Z555,(R u121 Z2106 121),Z3875,Z555⟩,⟨(R Z930 u81 81),(R u63 Z2392 63),Z3990,(R Z930 u81 81)⟩,⟨(R u120 Z1226 120),(R u120 Z2790 120),Z4114,(R u120 Z1226 120)⟩⟩,⟨⟨(R Z405 u80 80),(R Z1813 u100 100),Z3335,(R Z405 u80 80)⟩,⟨Z622,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3916,Z622⟩,⟨(R Z985 u81 81),(R (R Z2484 u80 80) u128 128),Z4026,(R Z985 u81 81)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R u120 Z2908 120),Z4135,(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u63 Z1560 63),(R u58 (R u57 Z2953 57) 58),(R u65 Z68 65)⟩,⟨Z501,(R u101 Z1934 101),Z3577,Z501⟩,⟨Z783,(R Z2273 u100 100),Z3944,Z783⟩,⟨(R u85 Z1073 85),Z2642,Z4054,(R u85 Z1073 85)⟩⟩,⟨⟨Z158,(R (R (R Z1653 u80 80) u92 92) u94 94),(R u121 Z3137 121),Z158⟩,⟨Z539,(R u120 Z2045 120),Z3724,Z539⟩,⟨Z883,Z2365,Z3968,Z883⟩,⟨Z1187,(R u120 Z2678 120),Z4074,Z1187⟩⟩,⟨⟨(R Z296 u69 69),Z1755,(R u64 (R u63 Z3268 63) 64),(R Z296 u69 69)⟩,⟨Z559,Z2154,Z3897,Z559⟩,⟨Z941,Z2409,Z4001,Z941⟩,⟨(R u121 Z1265 121),(R u120 Z2794 120),Z4119,(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z450 65),(R (R u36 Z1842 36) u44 44),Z3433,(R u65 Z450 65)⟩,⟨Z660,Z2218,Z3922,Z660⟩,⟨(R Z1014 u28 28),(R u121 Z2516 121),Z4032,(R Z1014 u28 28)⟩,⟨(R (R Z1367 u25 25) u59 59),(R u121 Z2935 121),Z4141,(R (R Z1367 u25 25) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1391 u92 92),(R u121 Z2940 121),Z4151⟩,⟨Z471,(R u101 Z1890 101),Z3467,Z471⟩,⟨(R (R Z720 u80 80) u94 94),Z2250,Z3929,(R (R Z720 u80 80) u94 94)⟩,⟨Z1034,Z2580,Z4039,Z1034⟩⟩,⟨⟨(R u65 Z116 65),Z1580,(R u121 Z3028 121),(R u65 Z116 65)⟩,⟨Z510,(R u101 Z1941 101),Z3656,Z510⟩,⟨Z789,(R u101 Z2320 101),Z3951,Z789⟩,⟨(R u85 Z1109 85),Z2647,Z4059,(R u85 Z1109 85)⟩⟩,⟨⟨Z173,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z3192,Z173⟩,⟨Z545,(R u120 Z2053 120),Z3776,Z545⟩,⟨Z923,Z2371,Z3974,Z923⟩,⟨(R u120 Z1217 120),Z2688,Z4086,(R u120 Z1217 120)⟩⟩,⟨⟨Z335,Z1765,(R u64 Z3280 64),Z335⟩,⟨(R (R Z590 u28 28) u44 44),(R Z2166 u122 122),Z3903,(R (R Z590 u28 28) u44 44)⟩,⟨Z970,Z2421,Z4017,Z970⟩,⟨(R (R Z1309 u25 25) u28 28),(R u120 Z2838 120),Z4126,(R (R Z1309 u25 25) u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1488 85),(R (R u121 Z2945 121) u122 122),Z4159⟩,⟨Z488,(R u101 Z1895 101),Z3512,Z488⟩,⟨(R Z772 u80 80),Z2256,Z3933,(R Z772 u80 80)⟩,⟨(R Z1040 u92 92),(R Z2592 u122 122),Z4043,(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z127 65),Z1587,(R u121 Z3041 121),(R u65 Z127 65)⟩,⟨Z518,(R u101 Z1987 101),Z3670,Z518⟩,⟨Z793,Z2341,Z3958,Z793⟩,⟨(R u85 Z1156 85),Z2656,Z4066,(R u85 Z1156 85)⟩⟩,⟨⟨Z181,(R u101 (R u65 Z1704 65) 101),(R (R Z3209 u94 94) u122 122),Z181⟩,⟨Z550,(R u121 Z2096 121),Z3792,Z550⟩,⟨Z927,Z2382,Z3983,Z927⟩,⟨Z1222,(R u101 (R u85 Z2745 85) 101),Z4097,Z1222⟩⟩,⟨⟨(R Z401 u80 80),Z1808,Z3325,(R Z401 u80 80)⟩,⟨(R (R Z616 u80 80) u92 92),Z2170,Z3910,(R (R Z616 u80 80) u92 92)⟩,⟨Z982,(R Z2457 u44 44),Z4023,Z982⟩,⟨(R (R Z1339 u94 94) u122 122),(R u120 Z2898 120),Z4131,(R (R Z1339 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1512,(R u58 (R u57 Z2950 57) 58),(R u65 Z64 65)⟩,⟨Z497,(R u101 (R Z1904 u69 69) 101),Z3564,Z497⟩,⟨Z780,Z2265,Z3940,Z780⟩,⟨(R u85 Z1062 85),Z2630,Z4048,(R u85 Z1062 85)⟩⟩,⟨⟨Z141,(R Z1605 u127 127),(R (R (R Z3101 u92 92) u122 122) u128 128),Z141⟩,⟨Z522,Z2009,Z3718,Z522⟩,⟨Z797,Z2358,Z3964,Z797⟩,⟨(R u85 Z1170 85),(R u36 Z2667 36),Z4071,(R u85 Z1170 85)⟩⟩,⟨⟨Z285,(R u36 Z1726 36),(R u64 (R u63 Z3221 63) 64),Z285⟩,⟨Z556,Z2112,Z3881,Z556⟩,⟨(R Z932 u81 81),(R u63 Z2394 63),Z3995,(R Z932 u81 81)⟩,⟨(R u120 Z1227 120),(R u120 Z2791 120),Z4115,(R u120 Z1227 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z1814 u100 100),Z3339,(R u65 Z434 65)⟩,⟨Z647,(R (R Z2195 u44 44) u59 59),Z3918,Z647⟩,⟨Z989,(R (R Z2485 u80 80) u128 128),Z4027,Z989⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R u120 Z2909 120) u128 128),Z4136,(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z1563 63),(R u58 (R u57 Z2954 57) 58),(R u65 Z69 65)⟩,⟨Z502,(R u101 Z1936 101),Z3578,Z502⟩,⟨Z784,(R Z2274 u100 100),Z3945,Z784⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2643,Z4055,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R u36 Z159 36),(R (R (R Z1654 u92 92) u94 94) u128 128),(R u121 Z3138 121),(R u36 Z159 36)⟩,⟨Z541,Z2046,Z3756,Z541⟩,⟨Z894,Z2366,Z3970,Z894⟩,⟨Z1193,(R u120 Z2680 120),Z4076,Z1193⟩⟩,⟨⟨(R Z298 u69 69),Z1757,(R u64 (R u63 Z3270 63) 64),(R Z298 u69 69)⟩,⟨Z565,Z2156,Z3898,Z565⟩,⟨Z945,Z2412,Z4003,Z945⟩,⟨(R u121 Z1268 121),Z2797,Z4121,(R u121 Z1268 121)⟩⟩,⟨⟨Z459,(R (R u36 Z1843 36) u44 44),Z3436,Z459⟩,⟨(R Z669 u69 69),Z2219,Z3923,(R Z669 u69 69)⟩,⟨(R Z1015 u28 28),(R Z2537 u81 81),Z4034,(R Z1015 u28 28)⟩,⟨Z1386,(R u121 Z2936 121),Z4143,Z1386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z1392 u92 92),(R u121 Z2941 121),Z4152⟩,⟨Z472,(R u101 Z1891 101),Z3505,Z472⟩,⟨(R (R Z723 u80 80) u94 94),Z2252,Z3930,(R (R Z723 u80 80) u94 94)⟩,⟨(R Z1036 u92 92),(R Z2588 u122 122),Z4040,(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z117 65),Z1582,(R u121 Z3029 121),(R u65 Z117 65)⟩,⟨Z512,Z1958,Z3658,Z512⟩,⟨Z790,Z2325,Z3952,Z790⟩,⟨(R u85 Z1112 85),(R u36 Z2650 36),Z4060,(R u85 Z1112 85)⟩⟩,⟨⟨Z175,(R u101 (R u65 Z1692 65) 101),(R (R Z3205 u122 122) u128 128),Z175⟩,⟨Z546,(R u120 Z2057 120),Z3784,Z546⟩,⟨Z924,Z2372,Z3978,Z924⟩,⟨(R u120 Z1218 120),(R u120 Z2691 120),Z4088,(R u120 Z1218 120)⟩⟩,⟨⟨Z336,(R u36 Z1770 36),(R u64 Z3283 64),Z336⟩,⟨(R (R Z591 u28 28) u44 44),(R Z2167 u122 122),Z3905,(R (R Z591 u28 28) u44 44)⟩,⟨Z971,Z2426,Z4018,Z971⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R u120 Z2839 120),Z4127,(R (R (R Z1336 u92 92) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1490 85),(R u58 (R u57 Z2947 57) 58),Z4165⟩,⟨Z489,(R u101 Z1896 101),Z3515,Z489⟩,⟨(R Z773 u80 80),Z2259,Z3935,(R Z773 u80 80)⟩,⟨(R Z1041 u92 92),(R Z2593 u122 122),Z4044,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z128 65),Z1591,Z3052,(R u65 Z128 65)⟩,⟨Z519,(R u101 Z1995 101),Z3708,Z519⟩,⟨Z794,Z2342,Z3959,Z794⟩,⟨(R u85 Z1157 85),(R u36 Z2657 36),Z4068,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z190 u100 100),Z1712,(R (R (R Z3210 u94 94) u122 122) u128 128),(R Z190 u100 100)⟩,⟨Z551,(R u121 Z2100 121),Z3830,Z551⟩,⟨Z928,(R u63 Z2388 63),Z3985,Z928⟩,⟨(R u120 Z1223 120),(R u101 (R u85 Z2746 85) 101),Z4098,(R u120 Z1223 120)⟩⟩,⟨⟨(R Z403 u80 80),Z1809,Z3327,(R Z403 u80 80)⟩,⟨(R (R Z617 u80 80) u92 92),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3913,(R (R Z617 u80 80) u92 92)⟩,⟨(R Z983 u81 81),Z2462,Z4024,(R Z983 u81 81)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R u120 Z2906 120) u128 128),Z4133,(R (R (R Z1340 u92 92) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1553,(R u58 (R u57 Z2951 57) 58),(R u65 Z65 65)⟩,⟨Z499,(R u101 Z1932 101),Z3572,Z499⟩,⟨Z781,Z2268,Z3941,Z781⟩,⟨(R u85 Z1064 85),Z2639,Z4050,(R u85 Z1064 85)⟩⟩,⟨⟨(R u36 Z150 36),Z1606,(R (R Z3102 u92 92) u122 122),(R u36 Z150 36)⟩,⟨Z528,Z2011,Z3721,Z528⟩,⟨(R u21 (R u1 Z836 1) 21),Z2359,Z3965,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1180,(R u120 Z2674 120),Z4072,Z1180⟩⟩,⟨⟨Z287,(R u36 Z1727 36),(R u64 (R u63 Z3265 63) 64),Z287⟩,⟨Z557,Z2117,Z3895,Z557⟩,⟨(R Z934 u81 81),(R u63 Z2399 63),Z3997,(R Z934 u81 81)⟩,⟨(R u120 Z1228 120),(R u120 Z2792 120),Z4116,(R u120 Z1228 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z1815 u100 100),Z3341,(R u65 Z441 65)⟩,⟨Z648,(R (R Z2196 u41 41) u59 59),Z3919,Z648⟩,⟨(R Z1011 u28 28),(R (R Z2486 u80 80) u128 128),Z4029,(R Z1011 u28 28)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R u120 Z2910 120) u128 128),Z4138,(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z1566 63),(R u58 (R u57 Z2955 57) 58),(R u65 Z70 65)⟩,⟨Z504,(R u101 Z1937 101),Z3579,Z504⟩,⟨Z785,(R Z2275 u100 100),Z3946,Z785⟩,⟨(R u85 Z1103 85),Z2644,Z4056,(R u85 Z1103 85)⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R u121 Z3150 121),(R u36 Z160 36)⟩,⟨Z542,(R u120 Z2047 120),Z3760,Z542⟩,⟨Z897,Z2367,Z3971,Z897⟩,⟨Z1199,Z2682,Z4077,Z1199⟩⟩,⟨⟨Z300,Z1758,(R u64 (R u63 Z3271 63) 64),Z300⟩,⟨(R Z587 u44 44),Z2158,Z3900,(R Z587 u44 44)⟩,⟨Z957,Z2413,Z4006,Z957⟩,⟨(R u121 Z1271 121),Z2798,Z4122,(R u121 Z1271 121)⟩⟩,⟨⟨Z460,(R (R u36 Z1844 36) u44 44),Z3437,Z460⟩,⟨Z671,Z2220,Z3924,Z671⟩,⟨Z1019,Z2541,Z4035,Z1019⟩,⟨(R Z1388 u92 92),(R u121 Z2937 121),Z4145,(R Z1388 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1393,(R u121 Z2943 121),Z4156⟩,⟨Z475,(R u101 Z1892 101),Z3508,Z475⟩,⟨Z749,Z2253,Z3931,Z749⟩,⟨(R Z1037 u92 92),(R Z2589 u122 122),Z4041,(R Z1037 u92 92)⟩⟩,⟨⟨(R u65 Z118 65),Z1584,(R u121 Z3039 121),(R u65 Z118 65)⟩,⟨Z515,(R u101 Z1985 101),Z3660,Z515⟩,⟨Z791,Z2329,Z3953,Z791⟩,⟨(R Z1128 u94 94),Z2651,Z4062,(R Z1128 u94 94)⟩⟩,⟨⟨Z178,(R u101 (R u65 Z1698 65) 101),(R (R (R Z3206 u94 94) u122 122) u128 128),Z178⟩,⟨Z547,(R Z2059 u100 100),Z3789,Z547⟩,⟨Z925,Z2374,Z3979,Z925⟩,⟨Z1220,(R u101 (R u85 Z2736 85) 101),Z4090,Z1220⟩⟩,⟨⟨Z344,(R u36 Z1773 36),Z3321,Z344⟩,⟨(R (R Z612 u80 80) u92 92),(R Z2168 u122 122),Z3907,(R (R Z612 u80 80) u92 92)⟩,⟨Z980,(R Z2432 u127 127),Z4019,Z980⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R u120 Z2842 120),Z4128,(R (R (R Z1337 u92 92) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1493 85),(R u58 (R u57 Z2948 57) 58),(R u65 Z62 65)⟩,⟨Z491,(R u101 Z1898 101),Z3521,Z491⟩,⟨(R Z775 u80 80),Z2261,Z3937,(R Z775 u80 80)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2615 u49 49) u59 59),Z4045,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1596,(R (R Z3099 u122 122) u128 128),(R u65 Z129 65)⟩,⟨Z520,(R u101 Z1996 101),Z3715,Z520⟩,⟨Z795,Z2345,Z3961,Z795⟩,⟨(R u85 Z1166 85),(R u36 Z2661 36),Z4069,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z191 u100 100),(R u36 Z1723 36),(R u64 (R u63 Z3219 63) 64),(R Z191 u100 100)⟩,⟨Z554,(R u121 Z2102 121),Z3861,Z554⟩,⟨Z929,Z2389,Z3987,Z929⟩,⟨(R u120 Z1224 120),Z2753,Z4100,(R u120 Z1224 120)⟩⟩,⟨⟨(R Z404 u80 80),Z1811,Z3328,(R Z404 u80 80)⟩,⟨Z621,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3915,Z621⟩,⟨(R Z984 u81 81),(R Z2482 u128 128),Z4025,(R Z984 u81 81)⟩,⟨Z1341,(R (R u120 Z2907 120) u128 128),Z4134,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1559,(R u58 (R u57 Z2952 57) 58),(R u65 Z67 65)⟩,⟨Z500,(R u101 Z1933 101),Z3574,Z500⟩,⟨Z782,(R Z2271 u100 100),Z3943,Z782⟩,⟨(R u85 Z1068 85),Z2641,Z4052,(R u85 Z1068 85)⟩⟩,⟨⟨(R u36 Z156 36),(R u64 Z1621 64),(R (R (R Z3104 u92 92) u122 122) u128 128),(R u36 Z156 36)⟩,⟨Z531,(R u36 Z2029 36),Z3722,Z531⟩,⟨(R u21 (R u1 Z842 1) 21),Z2361,Z3966,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1182,Z2675,Z4073,Z1182⟩⟩,⟨⟨Z288,(R u36 Z1728 36),(R u64 (R u63 Z3267 63) 64),Z288⟩,⟨Z558,(R (R Z2139 u41 41) u44 44),Z3896,Z558⟩,⟨Z936,(R u63 Z2401 63),Z3999,Z936⟩,⟨Z1229,(R u120 Z2793 120),Z4117,Z1229⟩⟩,⟨⟨(R u65 Z447 65),(R (R u36 Z1839 36) u44 44),Z3432,(R u65 Z447 65)⟩,⟨Z657,Z2217,Z3920,Z657⟩,⟨(R Z1013 u28 28),(R (R Z2487 u80 80) u128 128),Z4031,(R Z1013 u28 28)⟩,⟨(R (R Z1366 u28 28) u59 59),(R (R u120 Z2911 120) u128 128),Z4139,(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u63 Z1571 63),(R u58 (R u57 Z2956 57) 58),(R u65 Z71 65)⟩,⟨Z505,(R u101 Z1938 101),Z3620,Z505⟩,⟨Z787,(R u101 Z2304 101),Z3948,Z787⟩,⟨(R u85 Z1106 85),Z2645,Z4057,(R u85 Z1106 85)⟩⟩,⟨⟨(R u36 Z161 36),(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z3155 u127 127),(R u36 Z161 36)⟩,⟨Z543,(R u120 Z2051 120),Z3763,Z543⟩,⟨Z898,Z2368,Z3972,Z898⟩,⟨(R u120 Z1215 120),(R u120 Z2684 120),Z4082,(R u120 Z1215 120)⟩⟩,⟨⟨Z331,(R Z1760 u100 100),(R u64 (R u63 Z3274 63) 64),Z331⟩,⟨(R (R Z588 u28 28) u44 44),Z2161,Z3901,(R (R Z588 u28 28) u44 44)⟩,⟨Z967,Z2415,Z4011,Z967⟩,⟨(R u121 Z1274 121),Z2804,Z4124,(R u121 Z1274 121)⟩⟩,⟨⟨Z462,(R u37 (R Z1888 u5 5) 37),Z3439,Z462⟩,⟨Z694,Z2221,Z3925,Z694⟩,⟨Z1022,(R Z2564 u49 49),Z4036,Z1022⟩,⟨(R Z1389 u92 92),(R u121 Z2938 121),Z4146,(R Z1389 u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
