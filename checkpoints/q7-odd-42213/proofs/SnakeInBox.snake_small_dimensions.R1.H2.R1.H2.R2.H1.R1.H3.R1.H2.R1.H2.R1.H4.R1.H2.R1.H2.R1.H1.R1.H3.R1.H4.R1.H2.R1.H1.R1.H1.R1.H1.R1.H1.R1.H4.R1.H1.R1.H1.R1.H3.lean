import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2695798 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92369177608216) (lf 57349) (lf 57349)) (lf 8412490009117514285188) (lf 1794255) (lf 7584210993)) (node (node (lf 92919001391241) (lf 15302156388) (lf 92919001391241) (lf 92919001391241)) (lf 11611185293) (lf 14698602707) (lf 16980599003)) (node (node (lf 117110136316053) (lf 123159530176596) (lf 117110136316053) (lf 117110136316053)) (lf 1098981675319459988) (lf 139103322218709) (lf 3490079)) (node (lf 1286173) (lf 4228243487) (lf 1892455) (lf 3277149))) (node (node (node (lf 873787397950718084) (lf 10940022812) (lf 873787397950718084) (lf 873787397950718084)) (lf 127004935774343) (lf 13758931085) (lf 1007667)) (node (node (lf 44533509398537) (lf 125355600674856) (lf 44533509398537) (lf 44533509398537)) (lf 16040468655) (lf 1098999269653250196) (lf 9335178535360133824700)) (node (node (lf 47830433718279) (lf 15033262176) (lf 47830433718279) (lf 47830433718279)) (lf 4228358203) (lf 6510338135) (lf 3211569)) (node (lf 86441664369572614550798350) (lf 811075) (lf 7584145509) (lf 3211631))) (node (node (node (lf 7231862348606289805445) (lf 1335326) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 792726454291169416) (lf 16040845519) (lf 1859763)) (node (node (lf 14161240211) (lf 131953475846196) (lf 14161240211) (lf 14161240211)) (lf 132503030849705) (lf 6376087579) (lf 3293443)) (node (node (lf 118209782145159) (lf 16913358972) (lf 118209782145159) (lf 118209782145159)) (lf 68723570860085) (lf 12986944728738600452128) (lf 3408193)) (node (lf 6509830169) (lf 8412670172895966150788) (lf 68727060930637) (lf 3441021))) (node (node (node (lf 13356032135) (lf 11275624488) (lf 13356032135) (lf 13356032135)) (lf 1925295) (lf 132506252353741) (lf 16577781975)) (node (node (lf 46732801187861) (lf 14362894422) (lf 46732801187861) (lf 46732801187861)) (lf 12148170899) (lf 68725987057749) (lf 3277077)) (node (lf 87971199107220) (lf 139100905971869) (lf 6913040483) (lf 3342667)) (node (lf 1859747) (lf 14027382921) (lf 1957999) (lf 98965710602256)))) (node (node (node (node (lf 548871) (lf 13087473688) (lf 548871) (lf 548871)) (lf 30239724216359) (lf 1053962173398220994) (lf 141303419363565)) (node (node (lf 1155085) (lf 1925283) (lf 1155085) (lf 1155085)) (lf 1433647) (lf 51132995624981) (lf 1711436586065690684)) (node (node (lf 117110136283269) (lf 15772319828) (lf 117110136283269) (lf 117110136283269)) (lf 11437260579116744491030) (lf 139103322218653) (lf 3211559)) (node (lf 85837127663781805736280084) (lf 4228358193) (lf 6912794663) (lf 3440993))) (node (node (node (lf 4630585349) (lf 10469531676) (lf 4630585349) (lf 4630585349)) (lf 6715398561535624495238) (lf 5436465223) (lf 2023669)) (node (node (lf 1204243) (lf 131952670539816) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 1540278906820018198) (lf 210014908956734)) (node (node (lf 30238650327047) (lf 126459138850916) (lf 30238650327047) (lf 30238650327047)) (lf 4228341787) (lf 6376087639) (lf 3424565)) (node (lf 53328528793629) (lf 1859779) (lf 1621357445350457384) (lf 3482023))) (node (node (node (lf 2617319431) (lf 548894) (lf 2617319431) (lf 2617319431)) (lf 96768366002312) (lf 62128917192781) (lf 2007269)) (node (node (lf 29138736029715) (lf 116560447045686) (lf 29138736029715) (lf 29138736029715)) (lf 797232803100295312) (lf 14967070931) (lf 3449251)) (node (lf 963870385950048390) (lf 4094009373) (lf 1585320401323032608) (lf 3547567)) (node (lf 123705863938193) (lf 12027736546106338197510) (lf 110016382146554406048989228) (lf 3383707))) (node (node (node (lf 13745036271621) (lf 12215148598) (lf 13745036271621) (lf 13745036271621)) (lf 1417261) (lf 16174948497) (lf 17181884660)) (node (node (lf 83418980840616371454885892) (lf 15302418532) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1482805) (lf 68725987057693) (lf 3408153)) (node (lf 1269787) (lf 4228341791) (lf 1876069) (lf 3391829)) (node (lf 55528894308389) (lf 13289160840) (lf 7449927759) (lf 116557896908816)))) (node (node (node (node (lf 1204357) (lf 125354526933016) (lf 1204357) (lf 1204357)) (lf 56628540137479) (lf 6241755205) (lf 141303419347121)) (node (node (lf 112710479093893) (lf 16912769148) (lf 112710479093893) (lf 112710479093893)) (lf 7449485359) (lf 1531270608053633044) (lf 1711436585126035516)) (node (node (lf 1237015) (lf 125358687682646) (lf 1237015) (lf 1237015)) (lf 1396149973036613654) (lf 139103053652125) (lf 3506473)) (node (lf 121508719763613) (lf 175926021685280) (lf 127008828350631) (lf 3539297))) (node (node (node (lf 9463472261) (lf 123155772080156) (lf 9463472261) (lf 9463472261)) (lf 26940786663461) (lf 7449731143) (lf 2007219)) (node (node (lf 82814444134824463330082835) (lf 13087703092) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3288703017) (lf 1108007568553951430) (lf 17248952545)) (node (node (lf 84022336846697872777953286) (lf 138553766936676) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12819325083) (lf 6375989279) (lf 3408183)) (node (lf 6509830175) (lf 11953940561512599404548) (lf 876643) (lf 3539315))) (node (node (node (lf 4764917767) (lf 15033171998) (lf 4764917767) (lf 4764917767)) (lf 876591) (lf 15101206735) (lf 16980549845)) (node (node (lf 15944596496389) (lf 126456051843126) (lf 15944596496389) (lf 15944596496389)) (lf 3691421747) (lf 9224371956933029675162) (lf 3178761)) (node (lf 10330320810210796666888) (lf 68723570810925) (lf 141302345474257) (lf 3211591)) (node (lf 1335331) (lf 15503909063) (lf 132507057823917) (lf 3506559))) (node (node (node (lf 9731907719) (lf 1597603) (lf 9731907719) (lf 9731907719)) (lf 4094009381) (lf 5839167571) (lf 2097396)) (node (node (lf 99516339626131) (lf 1925187) (lf 99516339626131) (lf 99516339626131)) (lf 1387137825643986964) (lf 105181121531399715726917660) (lf 3162395)) (node (lf 10404369013426366930962) (lf 516151) (lf 6778560549) (lf 3359063)) (node (lf 88255274378863047984037892) (lf 647235) (lf 132507191861423) (lf 126453501706256)))) (node (node (node (node (lf 1335431) (lf 131951596797976) (lf 1335431) (lf 1335431)) (lf 96218610196615) (lf 14832771277) (lf 1085498367919390896)) (node (node (lf 25840603766799) (lf 13087604776) (lf 25840603766799) (lf 25840603766799)) (lf 7449600047) (lf 1098999269653364932) (lf 9445872513900345131228)) (node (node (lf 17044108140551) (lf 131955757547606) (lf 17044108140551) (lf 17044108140551)) (lf 1107989974220161190) (lf 1826911) (lf 3260715)) (node (lf 8117414155484147122316) (lf 1597507) (lf 1071983720075411622) (lf 3211625))) (node (node (node (lf 13221601413) (lf 15771861020) (lf 13221601413) (lf 13221601413)) (lf 10920688686960707141640) (lf 16040730831) (lf 2023603)) (node (node (lf 14161191059) (lf 125356405981236) (lf 14161191059) (lf 14161191059)) (lf 7583703081) (lf 1108007568553853078) (lf 3195139)) (node (node (lf 100615582834823) (lf 138553901154406) (lf 100615582834823) (lf 100615582834823)) (lf 4094124085) (lf 122610177982670) (lf 3391803)) (node (lf 53328528777233) (lf 14295801989) (lf 1925347) (lf 3219847))) (node (node (node (lf 13355786375) (lf 1925150) (lf 13355786375) (lf 13355786375)) (lf 1532077) (lf 123709085573265) (lf 16443416757)) (node (node (lf 46730922074117) (lf 138550679928886) (lf 46730922074117) (lf 46730922074117)) (lf 3691405331) (lf 53332555816989) (lf 3211535)) (node (lf 1261025489527668744) (lf 139100906021045) (lf 1013431976714698912) (lf 3195211)) (node (lf 811043) (lf 118211393151111) (lf 139104127590573) (lf 9663922192))) (node (node (node (lf 84122371432581) (lf 14362632278) (lf 84122371432581) (lf 84122371432581)) (lf 11879686309) (lf 5839151123) (lf 8389615675)) (node (node (lf 99516339658901) (lf 16107724912) (lf 99516339658901) (lf 99516339658901)) (lf 1098981675319574692) (lf 139103053766869) (lf 3326235)) (node (lf 119857237680274) (lf 4228341815) (lf 1099008066820260004) (lf 3539287)) (node (lf 125906229469349) (lf 1695949) (lf 1974385) (lf 85772107743256))))) (node (node (node (node (node (lf 155653) (lf 98966247473176) (lf 155653) (lf 155653)) (lf 8412526037914533249156) (lf 1925327) (lf 62129856716849)) (node (node (lf 10268844169) (lf 15435874339) (lf 10268844169) (lf 10268844169)) (lf 15906218149) (lf 14430134419) (lf 16980598971)) (node (node (lf 99516339626117) (lf 125358553464916) (lf 99516339626117) (lf 99516339626117)) (lf 1499191) (lf 123709890928797) (lf 3522847)) (node (lf 51129237069845) (lf 12819316918) (lf 6913024039) (lf 3318163))) (node (node (node (lf 1089541) (lf 92369446043676) (lf 1089541) (lf 1089541)) (lf 127005875364007) (lf 15906611405) (lf 811059)) (node (node (lf 7674566190327676371080) (lf 126455112319016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819226791) (lf 1761367) (lf 9445872510601273245884)) (node (node (lf 47832447000599) (lf 15772418144) (lf 47832447000599) (lf 47832447000599)) (lf 4094124083) (lf 53332690001951) (lf 3227955)) (node (lf 86441664369572614550765582) (lf 1614019) (lf 6913040425) (lf 3285391))) (node (node (node (lf 1105927) (lf 11274616862) (lf 1105927) (lf 1105927)) (lf 96768366002340) (lf 1712209) (lf 1728691)) (node (node (lf 7748434236364146507923) (lf 138550545711156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318390276241) (lf 104576584825608357357961242) (lf 3326211)) (node (node (lf 819738705199775878) (lf 138554572243056) (lf 819738705199775878) (lf 819738705199775878)) (lf 4094074925) (lf 1585320401457348640) (lf 3440961)) (node (lf 6509830161) (lf 1630279) (lf 68727060930605) (lf 3506557))) (node (node (node (lf 1122313) (lf 12080021539) (lf 1122313) (lf 1122313)) (lf 1532067) (lf 123709085556881) (lf 16577781943)) (node (node (lf 46732801122309) (lf 15033172035) (lf 46732801122309) (lf 46732801122309)) (lf 12550856883) (lf 53332555767837) (lf 3211543)) (node (lf 84122707067016) (lf 139100905906333) (lf 106993846205060452603936802) (lf 3178833)) (node (lf 1351717) (lf 13960265924) (lf 7584211047) (lf 100065222246416)))) (node (node (node (node (lf 548883) (lf 116558433779736) (lf 548883) (lf 548883)) (lf 30239321546759) (lf 1679437) (lf 141303419363537)) (node (node (lf 9887797121270329483268) (lf 16107044899) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719399) (lf 51132995510293) (lf 1711436586065559612)) (node (node (lf 6641530511650192507012) (lf 131955623329876) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1396149973036711974) (lf 139103053717709) (lf 3227943)) (node (lf 85837127663781805736280076) (lf 4228358177) (lf 61029808365639) (lf 3473761))) (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (lf 8486285992611741450374) (lf 7449747535) (lf 2056437)) (node (node (lf 1543675923) (lf 138549740404776) (lf 1543675923) (lf 1543675923)) (lf 3288719401) (lf 1540282755446259734) (lf 210014103650366)) (node (node (lf 47830836371463) (lf 15301697636) (lf 47830836371463) (lf 47830836371463)) (lf 94905178124558541550665754) (lf 6376087583) (lf 3506485)) (node (lf 2214846489) (lf 1613893) (lf 1925227) (lf 3359091))) (node (node (node (lf 4764803079) (lf 1597470) (lf 4764803079) (lf 4764803079)) (lf 96768365985928) (lf 53331750395921) (lf 2007253)) (node (node (lf 46730922074131) (lf 117659958689846) (lf 46730922074131) (lf 46730922074131)) (lf 1080961229026328744) (lf 16846151899) (lf 3514795)) (node (lf 1253401) (lf 8389107757) (lf 141302345490653) (lf 3178821)) (node (lf 123705863905425) (lf 14430101703) (lf 110016824868412175078228012) (lf 3408255))) (node (node (node (lf 22541666164741) (lf 548899) (lf 22541666164741) (lf 22541666164741)) (lf 3288703013) (lf 132506252353681) (lf 17181884660)) (node (node (lf 86321931657363) (lf 15435874371) (lf 86321931657363) (lf 86321931657363)) (lf 33538661834773) (lf 68725718556749) (lf 3424537)) (node (lf 10404224882845128286226) (lf 516155) (lf 7315693667) (lf 3424597)) (node (lf 29140078338053) (lf 13960265864) (lf 7449927727) (lf 117657408552976)))) (node (node (node (node (lf 1335429) (lf 126454038577176) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 7315497029) (lf 141303419117745)) (node (node (lf 918828891648401540) (lf 98967321215016) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243495) (lf 12544200348022960848916) (lf 141304224768221)) (node (node (lf 17044108140563) (lf 126458199326806) (lf 17044108140563) (lf 17044108140563)) (lf 11437260579116744491030) (lf 9298167940976811344028) (lf 3162411)) (node (lf 6936696433977169445004) (lf 1441185969645944864) (lf 131407143297191) (lf 3195235))) (node (node (node (lf 10000343173) (lf 125354795368476) (lf 10000343173) (lf 10000343173)) (lf 22542605918217) (lf 7449862223) (lf 2056439)) (node (node (lf 10134659219) (lf 116560312827956) (lf 10134659219) (lf 10134659219)) (lf 3288702993) (lf 999917328870719638) (lf 141304157569248)) (node (node (lf 84023517438318590189256710) (lf 15435915366) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550824091) (lf 123710025195735) (lf 3424567)) (node (lf 2214830105) (lf 14295867589) (lf 1007723) (lf 3252619))) (node (node (node (lf 4765048839) (lf 15301640222) (lf 4765048839) (lf 4765048839)) (lf 10994736881380318609442) (lf 16174948559) (lf 16980549813)) (node (node (lf 29139004497941) (lf 12214689846) (lf 29139004497941) (lf 29139004497941)) (lf 3959857203) (lf 1810525) (lf 3227913)) (node (lf 1261025489527685140) (lf 68723570810909) (lf 141302345474209) (lf 3227975)) (node (lf 303139) (lf 14430036103) (lf 139104396091597) (lf 3539327))) (node (node (node (lf 92919001325703) (lf 14227767331) (lf 92919001325703) (lf 92919001325703)) (lf 3020201997) (lf 6107603027) (lf 2056315)) (node (node (lf 117108525670547) (lf 1597547) (lf 117108525670547) (lf 117108525670547)) (lf 11363464594523139899412) (lf 105181121517887267174711324) (lf 3195163)) (node (lf 10404369013426501148690) (lf 4228243487) (lf 59930162274341) (lf 3408215)) (node (lf 99517413531813) (lf 745551) (lf 1080995317913796814) (lf 9664552976)))) (node (node (node (node (lf 1597575) (lf 138548666662936) (lf 1597575) (lf 1597575)) (lf 127005338443943) (lf 15906513101) (lf 1153054011731607728)) (node (node (lf 9961593105863934074886) (lf 116559507521576) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7449468943) (lf 990909030104334484) (lf 9445872513900345131196)) (node (node (lf 30238650343447) (lf 138552827412566) (lf 30238650343447) (lf 30238650343447)) (lf 1107989974220161174) (lf 53332690034775) (lf 3309867)) (node (lf 8117414157133615890572) (lf 565315) (lf 1108012517094375590) (lf 3228009))) (node (node (node (lf 11074183301) (lf 131951865233436) (lf 11074183301) (lf 11074183301)) (lf 97318121824421) (lf 14966972615) (lf 2056419)) (node (node (lf 10403111059) (lf 126455917625396) (lf 10403111059) (lf 10403111059)) (lf 7583703057) (lf 1794139) (lf 3227907)) (node (node (lf 118207768879239) (lf 16107044971) (lf 118207768879239) (lf 118207768879239)) (lf 4094124061) (lf 1843297) (lf 3277117)) (node (lf 6509830173) (lf 15369543813) (lf 2056427) (lf 3375485))) (node (node (node (lf 13355835527) (lf 16107044894) (lf 13355835527) (lf 13355835527)) (lf 1925293) (lf 15101206733) (lf 2023655)) (node (node (lf 46732801155093) (lf 14227767363) (lf 46732801155093) (lf 46732801155093)) (lf 92484965266054652776169490) (lf 68725718605909) (lf 3391763)) (node (lf 84122774184073) (lf 139100906021021) (lf 1153045214564941984) (lf 3244363)) (node (lf 1351843) (lf 127008023044231) (lf 8855504637150434525356) (lf 9663963152))) (node (node (node (lf 92919001325701) (lf 15033172003) (lf 92919001325701) (lf 92919001325701)) (lf 11879686285) (lf 14430150867) (lf 1007707)) (node (node (lf 117108525703317) (lf 16912449603) (lf 117108525703317) (lf 117108525703317)) (lf 1098981675319574676) (lf 121510733455517) (lf 3440925)) (node (lf 119859250954395) (lf 4228341791) (lf 1062975421309026468) (lf 3359067)) (node (lf 125905424130181) (lf 1679555) (lf 62129856946257) (lf 10200793112))))) (node (node (node (node (node (lf 548869) (lf 100065759117336) (lf 548869) (lf 548869)) (lf 8412526040113556504708) (lf 1794243) (lf 7583965233)) (node (node (lf 11342585993) (lf 15436374118) (lf 11342585993) (lf 11342585993)) (lf 15906349229) (lf 8043744303020015894674) (lf 2072701)) (node (node (lf 117108525670533) (lf 126458065109076) (lf 117108525670533) (lf 117108525670533)) (lf 34638307680295) (lf 139103322218701) (lf 3178789)) (node (lf 51131384569883) (lf 12819316910) (lf 7449927751) (lf 3375457))) (node (node (node (lf 1409359877) (lf 98966515908636) (lf 1409359877) (lf 1409359877)) (lf 127005338427527) (lf 15906480269) (lf 679987)) (node (node (lf 7674638247921714299016) (lf 11275165736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452263) (lf 1540282755446358086) (lf 210014909087838)) (node (node (lf 30238650327059) (lf 131956428636256) (lf 30238650327059) (lf 30238650327059)) (lf 8254890043) (lf 6510338127) (lf 3375413)) (node (lf 1318945) (lf 1630403) (lf 7584145449) (lf 3342703))) (node (node (node (lf 1006706695) (lf 12080021534) (lf 1006706695) (lf 1006706695)) (lf 792726454291169416) (lf 62128917192783) (lf 9224480056518695862450)) (node (node (lf 1220629) (lf 12214362166) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 14967087323) (lf 3350935)) (node (lf 963853893275631750) (lf 4094074909) (lf 12986944728738600452128) (lf 3506497)) (node (lf 88521223381137) (lf 56630687948871) (lf 68726792429645) (lf 3539325))) (node (node (node (lf 13745036271623) (lf 12080930868) (lf 13745036271623) (lf 13745036271623)) (lf 1925307) (lf 16175079633) (lf 16577650871)) (node (node (lf 83417800140907063963435012) (lf 15033983072) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12282388627) (lf 68725987057741) (lf 3277079)) (node (lf 87971199107208) (lf 1135011022429847708) (lf 15504023779) (lf 3244369)) (node (lf 29140078370853) (lf 114362498449544) (lf 7584211023) (lf 9664225296)))) (node (node (node (node (lf 9518817198302440767492) (lf 117657945423896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540153895) (lf 6241787981) (lf 141303419363505)) (node (node (lf 86321394720901) (lf 16107462768) (lf 86321394720901) (lf 86321394720901)) (lf 4228259887) (lf 1531274456545771588) (lf 14020088513050138345532)) (node (node (lf 7822230218758660702340) (lf 138552693194836) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1396149973036711958) (lf 121510330736797) (lf 3309863)) (node (lf 85837127663781805736230924) (lf 1441185969645944864) (lf 61029808136231) (lf 3490145))) (node (node (node (lf 4630683653) (lf 116558702215196) (lf 4630683653) (lf 4630683653)) (lf 8486322024707295297670) (lf 5436465167) (lf 2007267)) (node (node (lf 1812111379) (lf 100067638165556) (lf 1812111379) (lf 1812111379)) (lf 3288719377) (lf 12617996332616565440534) (lf 17249050865)) (node (node (lf 47832447049751) (lf 15772450916) (lf 47832447049751) (lf 47832447049751)) (lf 12819341499) (lf 6376054863) (lf 3522869)) (node (lf 53328528793625) (lf 55531042086981) (lf 893035) (lf 3391859))) (node (node (node (lf 1543626759) (lf 14227767326) (lf 1543626759) (lf 1543626759)) (lf 385069) (lf 62128917192721) (lf 2007221)) (node (node (lf 29139004465171) (lf 123157516910646) (lf 29139004465171) (lf 29139004465171)) (lf 1080961229026328720) (lf 14967070875) (lf 3547567)) (node (lf 18143619768341) (lf 8389107741) (lf 141302345490641) (lf 3227973)) (node (lf 123156108116112) (lf 15503843527) (lf 139104396091621) (lf 3441023))) (node (node (node (lf 22541666230281) (lf 1597475) (lf 22541666230281) (lf 22541666230281)) (lf 4094042157) (lf 8855446076609906966672) (lf 2015476)) (node (node (lf 99516071190675) (lf 15436636262) (lf 99516071190675) (lf 99516071190675)) (lf 1387141674136125476) (lf 68725718556701) (lf 3490073)) (node (lf 10404368998033204142098) (lf 4228309039) (lf 6778806309) (lf 3490133)) (node (lf 55528894341157) (lf 13960249480) (lf 110620845065368920025317422) (lf 123154966773776)))) (node (node (node (node (lf 1597573) (lf 10201423896) (lf 1597573) (lf 1597573)) (lf 88859811120685952352403462) (lf 7315628109) (lf 1153054011731837136)) (node (node (lf 918828892453707908) (lf 100066832859176) (lf 918828892453707908) (lf 918828892453707908)) (lf 3154436111) (lf 1531274456545656852) (lf 141304224653501)) (node (node (lf 30238247673875) (lf 14362173526) (lf 30238247673875) (lf 30238247673875)) (lf 105015642841255) (lf 9298167940976811278492) (lf 3195179)) (node (lf 8117288054694580748428) (lf 175926021586976) (lf 1108016365720846534) (lf 3342691))) (node (node (node (lf 11074084997) (lf 126454307012636) (lf 11074084997) (lf 11074084997)) (lf 2751782921) (lf 14027448519) (lf 2023651)) (node (node (lf 10403094675) (lf 117659824472116) (lf 10403094675) (lf 10403094675)) (lf 7583703085) (lf 1108007568553951382) (lf 3162371)) (node (node (lf 100615582834835) (lf 15772467302) (lf 100615582834835) (lf 100615582834835)) (lf 9224227824150620029082) (lf 123710025162959) (lf 3506487)) (node (lf 53328528777241) (lf 15369609413) (lf 1941739) (lf 3449251))) (node (node (node (lf 10134560903) (lf 15435874334) (lf 10134560903) (lf 10134560903)) (lf 1433773) (lf 14027448465) (lf 16443547861)) (node (node (lf 46731190542357) (lf 15772074038) (lf 46731190542357) (lf 46731190542357)) (lf 3557187603) (lf 53332555817045) (lf 3293449)) (node (lf 1261021641035644936) (lf 95509714816837451367415836) (lf 141302345375905) (lf 3342663)) (node (lf 319523) (lf 15503777927) (lf 139104396091565) (lf 83572547584016))) (node (node (node (lf 10268778631) (lf 14228414548) (lf 10268778631) (lf 10268778631)) (lf 7315234853) (lf 5704933395) (lf 1024123)) (node (node (lf 117110136283283) (lf 1925315) (lf 117110136283283) (lf 117110136283283)) (lf 1387141674136010772) (lf 123709890978005) (lf 3277083)) (node (lf 120407060603027) (lf 516143) (lf 130307497435301) (lf 3424599)) (node (lf 125905692598437) (lf 745539) (lf 1080995317913600174) (lf 131951059927056)))) (node (node (node (node (lf 1335443) (lf 10469228572) (lf 1335443) (lf 1335443)) (lf 100616656707719) (lf 14832738501) (lf 1153054011597390000)) (node (node (lf 113261375774854) (lf 117659019165736) (lf 113261375774854) (lf 113261375774854)) (lf 11879702695) (lf 1098999269653364884) (lf 9445872513900345000124)) (node (node (lf 47830836387863) (lf 125359358771296) (lf 47830836387863) (lf 47830836387863)) (lf 1107986125593821334) (lf 6510338139) (lf 3326251)) (node (lf 86440483642843358226989070) (lf 581699) (lf 1108016365720617126) (lf 3178861))) (node (node (node (lf 13221666949) (lf 138548935098396) (lf 13221666949) (lf 13221666949)) (lf 97318121824393) (lf 16040714439) (lf 2056403)) (node (node (lf 14161207443) (lf 12080472116) (lf 14161207443) (lf 14161207443)) (lf 91882494582086001678942224) (lf 6376104027) (lf 3252619)) (node (node (lf 118209782161559) (lf 16108052592) (lf 118209782161559) (lf 118209782161559)) (lf 8389107771) (lf 53332690051105) (lf 3350935)) (node (lf 2214797329) (lf 125908377247941) (lf 1941613) (lf 3391869))) (node (node (node (lf 11208417415) (lf 16912449566) (lf 11208417415) (lf 11208417415)) (lf 1433763) (lf 16174948557) (lf 2023639)) (node (node (lf 29139004465157) (lf 14228676692) (lf 29139004465157) (lf 29139004465157)) (lf 12282405043) (lf 68725718605853) (lf 3490067)) (node (lf 88520954929289) (lf 103915996946589) (lf 1153045214564843680) (lf 3260747)) (node (lf 1368227) (lf 8486466157489704943750) (lf 9298240007368015970476) (lf 10939924496))) (node (node (node (lf 10268778629) (lf 15033720928) (lf 10268778629) (lf 10268778629)) (lf 15906250925) (lf 14698586323) (lf 1007675)) (node (node (lf 99516071190661) (lf 16913031292) (lf 99516071190661) (lf 99516071190661)) (lf 1098977826827436180) (lf 139103053766813) (lf 3522845)) (node (lf 981886983818403986) (lf 4228309039) (lf 1099004218327990436) (lf 3391835)) (node (lf 125906229436549) (lf 1794253) (lf 62129856946225) (lf 10200834072))))) (node (node (node (node (node (lf 155655) (lf 10201096216) (lf 155655) (lf 155655)) (lf 1368103) (lf 1925339) (lf 13577312605488510795824)) (node (node (lf 11342651529) (lf 1335403) (lf 11342651529) (lf 11342651529)) (lf 15906218125) (lf 1744981) (lf 1711436586065690716)) (node (node (lf 117110136348821) (lf 14227955796) (lf 117110136348821) (lf 117110136348821)) (lf 30239992635415) (lf 123709890863261) (lf 3309861)) (node (lf 51129505521685) (lf 12819284142) (lf 7449927719) (lf 3408225))) (node (node (node (lf 2483101701) (lf 100066027552796) (lf 2483101701) (lf 2483101701)) (lf 127005875298439) (lf 1695823) (lf 1666398938913718322)) (node (node (lf 7674638256168252850312) (lf 15771959336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040583343) (lf 1540282755446358038) (lf 210014909087806)) (node (node (lf 47832446984211) (lf 138553498501216) (lf 47832446984211) (lf 47832446984211)) (lf 4228341811) (lf 6510338079) (lf 3391797)) (node (lf 2214846493) (lf 1728707) (lf 7584129065) (lf 3457393))) (node (node (node (lf 1543577607) (lf 12214255646) (lf 1543577607) (lf 1543577607)) (lf 92919873962120) (lf 53331750412305) (lf 2072821)) (node (node (lf 15944596496403) (lf 13087719478) (lf 15944596496403) (lf 15944596496403)) (lf 132503030800529) (lf 14832853147) (lf 3416479)) (node (lf 7896026202252887867526) (lf 8389107765) (lf 1585320401457250336) (lf 3522881)) (node (lf 123705863938201) (lf 56630687883271) (lf 68726792429613) (lf 3359103))) (node (node (node (lf 22541666164743) (lf 12214255651) (lf 22541666164743) (lf 22541666164743)) (lf 1053944579064430754) (lf 15101206673) (lf 17181884660)) (node (node (lf 83418980732527781374738436) (lf 15301640259) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12550824083) (lf 53332555702301) (lf 3375385)) (node (lf 87971199090824) (lf 1564735) (lf 8634112179769926238370) (lf 3375445)) (node (lf 29139809902597) (lf 114362498449544) (lf 7584210991) (lf 13087408144)))) (node (node (node (node (lf 1106053) (lf 123155503644696) (lf 1106053) (lf 1106053)) (lf 56628540203047) (lf 7315529805) (lf 141303419347153)) (node (node (lf 112710479126669) (lf 16912449571) (lf 112710479126669) (lf 112710479126669)) (lf 3288719375) (lf 1531274456545771540) (lf 14020088513050138345532)) (node (node (lf 7822230220957683957892) (lf 123159664394326) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1396146124410372118) (lf 139103053717661) (lf 3424553)) (node (lf 121506840682651) (lf 175926021685296) (lf 13208364209366475784230) (lf 3514795))) (node (node (node (lf 4630814725) (lf 117658213859356) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 6375989319) (lf 2007251)) (node (node (lf 1812127763) (lf 12080144436) (lf 1812127763) (lf 1812127763)) (lf 7583703087) (lf 135804653068487) (lf 17249050849)) (node (node (lf 47832446984199) (lf 131956697071716) (lf 47832446984199) (lf 47832446984199)) (lf 12685107355) (lf 6376054815) (lf 3359031)) (node (lf 2214846481) (lf 55531042021381) (lf 909419) (lf 3506547))) (node (node (node (lf 2617434119) (lf 14362001438) (lf 2617434119) (lf 2617434119)) (lf 483373) (lf 12396716465226540220432) (lf 16980549861)) (node (node (lf 46732801122323) (lf 125356540198966) (lf 46732801122323) (lf 46732801122323)) (lf 1466419) (lf 14698569883) (lf 3383707)) (node (lf 13745439023113) (lf 33538661785629) (lf 141302345490593) (lf 3260741)) (node (lf 123156108083344) (lf 13893165191) (lf 132507057823949) (lf 3473791))) (node (node (node (lf 9740061023700435124228) (lf 1335363) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7315267629) (lf 1728595) (lf 2097398)) (node (node (lf 117108257235091) (lf 876611) (lf 117108257235091) (lf 117108257235091)) (lf 1387141674136125460) (lf 68725718491165) (lf 3522841)) (node (lf 10404369013426501156891) (lf 4228309023) (lf 7315693637) (lf 3539285)) (node (lf 55528894275589) (lf 647245) (lf 132507192058031) (lf 125353990062096)))) (node (node (node (node (lf 1204359) (lf 15771828248) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 14027432133) (lf 1153054011731837104)) (node (node (lf 1171471) (lf 11274838056) (lf 1171471) (lf 1171471)) (lf 7449468967) (lf 121510330785989) (lf 141304224522429)) (node (node (lf 47830433718291) (lf 15772336214) (lf 47830433718291) (lf 47830433718291)) (lf 855784546461073558) (lf 9298167940976408625308) (lf 3244331)) (node (lf 8117414157133615939724) (lf 175925887369248) (lf 1108016365720846502) (lf 3424615))) (node (node (node (lf 13221568645) (lf 10469859356) (lf 13221568645) (lf 13221568645)) (lf 26940786647049) (lf 14966989007) (lf 2023635)) (node (node (lf 12013707411) (lf 123157382692916) (lf 12013707411) (lf 12013707411)) (lf 3288670225) (lf 1108003719927611542) (lf 3187075)) (node (node (lf 118207768879251) (lf 131956831289446) (lf 118207768879251) (lf 118207768879251)) (lf 1548349) (lf 123160269373646) (lf 3522871)) (node (lf 2214830097) (lf 15369674949) (lf 1958123) (lf 3187075))) (node (node (node (lf 11208302727) (lf 876574) (lf 11208302727) (lf 11208302727)) (lf 1417379) (lf 132506252353743) (lf 16443547829)) (node (node (lf 29138736029701) (lf 131953610063926) (lf 29138736029701) (lf 29138736029701)) (lf 3959873587) (lf 68725987057755) (lf 3326221)) (node (lf 1261025489527685128) (lf 103916399665309) (lf 1153045214564942032) (lf 3162443)) (node (lf 417827) (lf 127008023109831) (lf 139104127590605) (lf 85771570872336))) (node (node (node (lf 11342520455) (lf 14362001443) (lf 11342520455) (lf 11342520455)) (lf 7315365933) (lf 6107619411) (lf 8389615707)) (node (node (lf 86321931657349) (lf 16107044931) (lf 86321931657349) (lf 86321931657349)) (lf 846776247694688404) (lf 123709890977949) (lf 3293467)) (node (lf 120409073885339) (lf 516127) (lf 1099008066820260036) (lf 3490135)) (node (lf 99517145063557) (lf 12175328519692063703106) (lf 1076488969238724782) (lf 138548129792016)))) (node (node (node (node (lf 1597587) (lf 10469269532) (lf 1597587) (lf 1597587)) (lf 127005875314855) (lf 15906480325) (lf 1007699)) (node (node (lf 1187857) (lf 123156577386536) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 1098995421161226388) (lf 9445872513899808129212)) (node (node (lf 30238247673863) (lf 126458870415456) (lf 30238247673863) (lf 30238247673863)) (lf 1107989974220062870) (lf 53332690001999) (lf 3178801)) (node (lf 86441664369572614550798358) (lf 680003) (lf 9076870067985174806694) (lf 3309933))) (node (node (node (lf 13221798021) (lf 286750) (lf 13221798021) (lf 13221798021)) (lf 97318121808009) (lf 13893165199) (lf 1859795)) (node (node (lf 12013756563) (lf 15772057652) (lf 12013756563) (lf 12013756563)) (lf 97318524493969) (lf 6376087635) (lf 3260675)) (node (node (lf 118209782145171) (lf 16912449643) (lf 118209782145171) (lf 118209782145171)) (lf 33539064504349) (lf 1585320401457348688) (lf 3375425)) (node (lf 53328528744465) (lf 125908377182341) (lf 68727060930661) (lf 3416479))) (node (node (node (lf 13355901063) (lf 11274616867) (lf 13355901063) (lf 13355901063)) (lf 1532079) (lf 14027432081) (lf 2023607)) (node (node (lf 46731190509573) (lf 14362001475) (lf 46731190509573) (lf 46731190509573)) (lf 12550840499) (lf 53332555767885) (lf 3178773)) (node (lf 720660063086346376) (lf 139100905971885) (lf 1153045214430625952) (lf 3293515)) (node (lf 1466531) (lf 13356277897) (lf 9298226494919463764140) (lf 92368640737296))) (node (node (node (lf 11342520453) (lf 15301640227) (lf 11342520453) (lf 11342520453)) (lf 12684992677) (lf 14295916691) (lf 8255135803)) (node (node (lf 117108257235077) (lf 117661971955796) (lf 117108257235077) (lf 117108257235077)) (lf 9002857884217955877012) (lf 123709890928845) (lf 3359007)) (node (lf 119859250946194) (lf 4228309023) (lf 1099008066820014244) (lf 3178845)) (node (lf 6641602578041397330052) (lf 1695939) (lf 7584211025) (lf 10939990040))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25160d3836f0721 0x251e1e2851f0949 0xc5e18b8639063d 0x1bac18fc7b50f11) (w 0xbdc31883009293 0xc0616e831a85ef 0x252e08181f705ed 0xdfc4a6c6750d51)) (q (w 0x254623884a6929f 0x824a9c61f0d51 0x12aa4aac07500fa 0x55c37386cf0ee2) (w 0x24e210809292af 0x18ae351862b0d3d 0xb4434fc0db05dd 0x25663e487708d47))) (q (q (w 0x1b9c4adc7c90e5d 0xb440a9830d12bb 0x253a4b0c0db12bf 0x1efc3de49638a4e) (w 0x1a1c4b3c78712cb 0x171427289698a86 0x19c035800c92d7 0x15ec316857e92db)) (q (w 0xdf4104830a8af7 0x1c1438b81f104a6 0x1ad435d86b70d7a 0x19042cb457f801a) (w 0x48c0a9496f8c72 0x25ce2f186a692e3 0x66c4bac32f02fd 0x25643734195832a)))) (q (q (q (w 0xc324bcc4a712ef 0x1cd44bdc6a90c42 0x1ddc36486cb0f9a 0x1894253497d8eea) (w 0x1284317849a92ff 0x1a6431e849c8937 0xb4418644a18ca2 0x123a4c1c12d1303)) (q (w 0x1f243e3498588e2 0x1aa44c4c7bb130f 0x19d4297898b8d16 0x263e09684a8931b) (w 0x25f4253499188e2 0x264e238812d0a5e 0x12ce25986370971 0x127a25cc5350796))) (q (q (w 0x265e08489958772 0xd144ccc0d305dd 0x1aaa4cec6251337 0x1a624cfc6cf0f8e) (w 0x40424e49a18c66 0x1abc32386709347 0x22dc4d3c8c3134b 0x26ae4cf873e9353)) (q (w 0x1f243b349ad871a 0x1ed437d49af8ee2 0x1efc3a046fb8e52 0x19c4314866e9363) (w 0x19c63dc87588cdf 0x1e123acc4650aad 0x26d63e389b38f92 0x1eac31349b78a8e))))) (q (q (q (q (w 0x191c33347ab8d9e 0x26ee32586669373 0x1cfc36787c70d51 0x26fe3da8728937b) (w 0x1da24e0c95b0e49 0x27163c389c38f7e 0x12944d9c9b30ee1 0x267e4cf8784938f)) (q (w 0xf44330821f0b35 0x2014409880d1002 0x272e3c7878c9393 0x273e2a389cd8e8a) (w 0xbc24e8c9b10e4d 0x12da4e9c6c70e4e 0x19d435249d587a2 0x27663da876a93af))) (q (q (w 0x1db4365872b05e1 0x277630f86a493b7 0x1aa24efc6cb0fa1 0x1efc3c349e1936e) (w 0x27961d9849893c7 0xe5a4f3c6750d4d 0x19644d149e9939e 0x7e449682669347)) (q (w 0x19b24f5c1db03e6 0xdc435449ed8cba 0x1cfa4f8c67513df 0x1ee437949f38f92) (w 0x1b3c39f83948de7 0x1b8c09849f58f8e 0x1b8e4ad873e8263 0xbd24fbc3950616)))) (q (q (q (w 0xe344fcc743137e 0x2094080882c871b 0x27f631c82fa93f7 0xecc24d49ff8cda) (w 0x280e1b883949403 0xbc2502c4650abd 0x18c43364a0785a2 0x4044494a098636)) (q (w 0x191c4614a0b9136 0x197c3364a0d8c9a 0x18aa508ca0d141f 0x1b8c1ca4a138b9a) (w 0x243408088c2942b 0x2304080890a942f 0x1c6c3c1875e9433 0x19aa50dc25307ee))) (q (q (w 0x87418e4a1d8cba 0x288632f866a943f 0x3d4511c2e105f5 0x289e1e98020944b) (w 0x1c7612986c50e39 0x19b4514c62f096d 0x1272515c65d07a6 0x254c2524a2d88f6)) (q (w 0xd84329869c945f 0x28ce4e783949463 0x28d62a289b5129d 0x27ec07c80fb1165) (w 0x28de2f186aa93f7 0x28e633686310639 0x28ee28786510939 0x1e3436587450729)))))) (q (q (q (q (q (w 0xfa420b83ea8f1b 0x28f613c8266882f 0x18aa51fc7bf0e4d 0x1caa520c5110ba6) (w 0x1242521c76d0f1e 0x291e1688a4593b6 0x1f1a524c36105f5 0x27d435549f393e6)) (q (w 0xbcc31284929497 0x293e3c7876c949b 0x2142513c3a5144d 0x7741234a51838e) (w 0x19ec3544a5383b6 0x18dc321831c94ab 0x296631086a894af 0x94a52dc6250921))) (q (q (w 0x884124471b8e36 0x297e21e85f694bb 0x25ca530c5e10d55 0x18cc34e4a6393ea) (w 0x299e4a984a694cb 0x29a636787710f8e 0x2106420884b0041 0x212e427813b026e)) (q (w 0xc720c6c4e90319 0x7740ef88690cca 0xb743298a4894d7 0x4e409a80209493) (w 0x29be371839094db 0x1a2c4dfc9bf0f81 0x29ce1b8839094e3 0xbbc39386c70e82)))) (q (q (q (w 0x13a43454a7585a2 0x29e6325866c94ef 0x14345004a7b8cb6 0x29f64e882ee9403) (w 0x1b2433a87c10d15 0x19d43454a7f8e52 0xaa40d283969503 0x2a1633a86889507)) (q (w 0x1a22543c5791205 0x1b8c1844a899312 0x1eea184c36f128a 0x1f1c4b14a8b92b6) (w 0x2a2c1854a8d8d9e 0x2a3e33a83710d16 0xc2a349c6930c89 0x1b3c3978a9186e2))) (q (q (w 0x2a5639f83909527 0x2a5e07b80eb0041 0x29be1b88a6f0615 0xe4454cc9b10f79) (w 0x2a7607b81669537 0x29b609a8a6d12aa 0x5940b080eb12a9 0x107c2ee495594da)) (q (w 0x2a4e549873e94db 0xedc2be4a9f9406 0x2a8e36687c49543 0xd4c2748a7105d9) (w 0x2a9e29084a4954b 0x2aae3678aa98ee2 0x2a02556c65b0cd9 0x2aa655486cf0f76))))) (q (q (q (q (w 0x1e82557c1b10ff5 0x19c62f683f70ce2 0x1b2c3e68777145d 0xc2c39987350d92) (w 0x1dd23d0c3710a42 0x2ac63e68a2f8f6a 0x18944f78ab3894a 0x1e8629087a10c42)) (q (w 0x6c455ac3770729 0x1cdc5518688956f 0x1f343da87329547 0x2ae6354830b0e67) (w 0x1c5c55dc7b30d75 0xa0c2ee4abd801a 0x92a55fc5770afa 0x2b062ee827d0506))) (q (q (w 0xd661ac835f04cd 0xfdc0068abb0eb5 0x1b1c3de868a86bf 0x259e4b3868a9577) (w 0x1a22561c2d105d9 0x1ecc3ad4ac58f7a 0x2b2616e82fc958f 0x15da555caab0ecd)) (q (w 0xb441854acb8bae 0xd6c1b18266959b 0x2b464da86a8959f 0x27861bb852713c1) (w 0x29b2361c6c50d85 0x92c2be827d0c22 0x14fa362c1f90af2 0x25643dd4a6d9396)))) (q (q (q (w 0x2aa61a38aa895a7 0x2aa256ac53b0d65 0x193440d880309c2 0x1dda554c4710c8e) (w 0x2b6639a8ad78f1e 0x2922511c0f11445 0x2aa43364adb8206 0x29ec40583d1101a)) (q (w 0x2532554c3c30cb6 0x1f342a1868b0716 0x1b3c36487850f76 0x11c425287710eea) (w 0x5aa56ec4e10cea 0xdc45664adf815a 0x2b8e1b88ab895c3 0x123a572c6470cd9))) (q (q (w 0x199a573c4e301c2 0x19343344ae98cb6 0x149c1bf8ab895d7 0x278c3934aed8cea) (w 0x2bbe0f182f093c7 0xe42578c7bb0d15 0x150a579c543139a 0x27142a149c7938e)) (q (w 0x2bde324866695eb 0x12924f1c9e305dd 0x2a6c3454af988e2 0x2bf64e8839095f7) (w 0x259c2a14aff85de 0x186c13e86149603 0x2c0e4d9854284fb 0x9f630a827d0bbd))))))) (q (q (q (q (q (q (w 0xe5c582ca990d11 0x2b641874b07868e 0x48c16884ab1613 0x170c3444b0b8a42) (w 0x2b163638ac4961b 0x2a1a587c5fd0d11 0x1c9c17681e303d2 0xe5c2de87410d8e)) (q (w 0x1bba543c347160e 0x11342a346ef8d9a 0x2c4e2d3889a9623 0x1f0258ac0d51049) (w 0x1a1c24a8b1793b2 0x15e42be85bd0756 0x1a2c30f848e9633 0x1b2436587c10eda))) (q (q (w 0x32365c7290e56 0x123a394c6bd0d76 0x1f0431286c90ed6 0x1dae365868b05de) (w 0x123a3b6c6490aed 0x1a1a58dc4711556 0x1d9c3dd848d0ade 0x11c455387710d9e)) (q (w 0x22e41e88675116a 0x13841e1864d0c92 0x2c7e0368156963b 0x2c862908527109d) (w 0x2c8e06d83470ed5 0x1862592c71d0f49 0x2ca62218b278b7a 0x1252595c4130d0d)))) (q (q (q (w 0xb7417c4b2d818a 0xc7e18f870e965f 0x99a387c6cd0e6d 0x36c50347378436) (w 0x1b36366872c940f 0x1a1a396cabd04a5 0x1b2c1774abd8b7a 0x36c599c6211663)) (q (w 0x94a591cb23068e 0x2c5c2474b358e2e 0x1d6c1fb4b378d0e 0xd741ab82668eb7) (w 0x123430f868a86bb 0x2ce636387690f7a 0x1ba23d3c7a90f4d 0x20ea3d4c7270f7e))) (q (q (w 0xec17d4b3b81aa 0x2cfe13f82fa967b 0x25825a0c0db05e1 0x2d0e08d896186fe) (w 0x27da58ac0db1629 0x27ba4fbc3710552 0x1cbc3e38a910c42 0x6b45a1472f8d9e)) (q (w 0x2d1619b8a6e9687 0x15e25a3c7430729 0x25740ab4b498bb2 0x270c374495d8622) (w 0x1adc35a800c9697 0x28340f489308d6b 0x169c49846b78c92 0x2d3e4ac8724969b))))) (q (q (q (q (w 0x48c4b889770951 0x277c3524b5188e2 0x11c455349df8eee 0x150a5aac3c316a7) (w 0x2c242544b5789c6 0x2d6e09182d116b3 0x1aa25aec1ad10b9 0x44418d83670a42)) (q (w 0x2d043108b5d02a6 0x1b2437387250f9a 0x36c3b887750d9e 0x87c45586b7154e) (w 0x18c45068b5b11b2 0xf0c48d8471155a 0xf4455482070cb6 0x138406d8b1a96b7))) (q (q (w 0x2b762908adc96bb 0x2c761e18b5d1639 0x138458e8b231169 0x2d2c0a94b1d8c9a) (w 0x75c5a04b5d891e 0x2c745564b5f83a6 0x2c7655483d116b6 0x1d0436387bd1501)) (q (w 0x55a5b0ca7316b7 0x1ed43754b63823e 0x54c5b3c74316cb 0x2dae1b7831096d3) (w 0x2b925b6c521138d 0x2c7658e8b6f8cb6 0x211a3b4c9b10ed1 0xdac59249b1823a)))) (q (q (q (w 0x1a9435482990bda 0x2dce1e888fe96e3 0x2dd606284d30939 0x2ab2301c6030a8d) (w 0xefc2be4b778c9a 0x2dee31284a896f3 0x15e25bec64d0cd9 0x19243364b7f8c92)) (q (w 0x240a5c1c65b1703 0x87c44d8b830b4e 0x2ddc4598b0b1192 0x2c741e182071552) (w 0x2e1e318831a970b 0x25b437580d702b1 0x1e2435d86c9001a 0x10ac38b85470d7a))) (q (q (w 0x2a1c1588b7104a6 0xd9c1b58375170e 0x196c2c0894d0d4a 0x70448388db10e6) (w 0xaa459446bb8cea 0x1eec1cb85470d12 0x1aea35ec73f0f0a 0x189423c81110242)) (q (w 0x1dc43e384a50956 0x19d429086bd0d9e 0x2e1448581c1068e 0x2c2c464821f1136) (w 0x16442c982070786 0x24345bb88b31552 0x2c745b98b6f163a 0x1aee310868a8b23)))))) (q (q (q (q (q (w 0x1c9c3de86bd85de 0x1d041c846c78d8e 0x1b3e3db86f08d93 0x1bae25589b30a8d) (w 0x126a2c8ca7b0b21 0xc401046f1877e 0x1c9e290889c8e2f 0xbba346c6750d19)) (q (w 0x1cac35e47898c42 0x27342a446bd8f86 0x1f1e5068aac8f7b 0x1fdc42e82b71569) (w 0x20f44aa81a5038a 0x1f2439f876715ce 0x11c40ee8b530ee2 0x191c486891b1156))) (q (q (w 0xe941e183d10cda 0x164453c821f0f8e 0x143c24e49558cb6 0x264e1bf899292db) (w 0x1ddc3c7873515c1 0x24341e8891b16a6 0x2ab4323864b11b2 0xf0c10387c712aa)) (q (w 0xd4c0708b308f8f 0x3140d2816092ab 0x44458d8b6d150f 0xb441e1820716b2) (w 0x213a554c47109c2 0x16441038aa915da 0x2132554c2d10f8e 0x192c168820715da)))) (q (q (q (w 0x2b32554c7c71552 0xf445544ab586de 0xd1c0d88b009553 0x19d427085271617) (w 0x1f1c55488c9108e 0x2bf41764aa98c96 0x2ca636582f2963b 0x2cc629386751615)) (q (w 0x1f345b9c3770d51 0x23fc25587750f6a 0x44409e8b3109c2 0x2cc629386750786) (w 0xcb406187170331 0x2a5c0b183850662 0x134c27084e9105a 0xe9432d8b871616))) (q (q (w 0x19d432586310c5e 0x1c5e3258b310a4e 0x213a54bc5bf0d0d 0x1daa585c13d15ba) (w 0x19d41a38b01150e 0x12d44274a8789c2 0x2c2c54385190a42 0x2aa41118717109a)) (q (w 0x196c0ee862f0c96 0x1f1c2c880610786 0x7645924591955a 0x10ac14c86270bda) (w 0x9dc2fd834105d6 0x14fc352894d0b5a 0x1f343d786870d16 0x1ed43c787bb0f0a))))) (q (q (q (q (w 0x1dc43ba87770f92 0x19d42388b531636 0x1a2213bc52109c2 0x59a38bc5c306a2) (w 0xadc1cb4771810e 0x1dde56c84a88eeb 0x22cc3e383c315b9 0xf4445a865b14f2)) (q (w 0x9fc1b245918b22 0x2a1e05e84848f8f 0x164632d8b7d0b21 0xc42554c9c105dd) (w 0x15e256cc3950dc6 0x1232585c57d083e 0x2da41cb4b1b962e 0xd340d98396964b))) (q (q (w 0x255627689549663 0x1daa5b4c52f16e5 0x1a2a5b9c35309da 0x2e264c28b85962e) (w 0x16e447a8a870c89 0x209a47ac5bb080e 0x14bc4234a8781aa 0x2e165c2848e9717)) (q (w 0x1a925c6c67509da 0x13b42474b8f8bc6 0x2e4e35886689723 0x9641c24b958cb6) (w 0x15942cd425984aa 0x3c0a24b978cb6 0x2cf45974b998022 0x14cc2584b3d85ba)))) (q (q (q (w 0x120c25b4b9b8902 0x21325cec665027e 0x18418e4b9f823a 0x10f42fa4ba180be) (w 0x17a42f58a1a9747 0x2e9e151822a974b 0x2e9a5d4c05702c9 0x12dc18e831b1742)) (q (w 0x14bc4a74ba7827a 0xd4c2768a4c9757 0x2c5c3474a4d81c2 0x1a3e1d685c50926) (w 0x2e9c535c13d14d5 0x2eb603e8a9c974f 0x25325d7c5bf0d11 0x21725d8c51906ce))) (q (q (w 0x124a5d9c91b0a5e 0xcc0b04bb59486 0x1ac43374bb782ca 0xbec19687c69773) (w 0x2ac44a847c785fa 0xcc01a82f69777 0x2efe2f08594977b 0x244a5e0c5cd0d35)) (q (w 0x28f25e1c90508e2 0x2eec5d54a3d853e 0x166a5e2c12d0a5e 0x40424f4bc780b2) (w 0x18b432082f89793 0x18b432082fc9797 0x196423d8bc8979b 0x2f46232861a979f)))))))) (q (q (q (q (q (q (q (w 0x12ca361c6c30019 0x19842cd4bd38a66 0xc725ebc56517ab 0x4b442d4bd9844e) (w 0xcb41c24bdb91ae 0x26361bb898c865b 0xd925eec4ed0d15 0xa9418c4bdf84be)) (q (w 0xc04151831c97c3 0x178c4d64be385ba 0xc045f1832c935b 0x2cfe59f82fc865b) (w 0x526008800f0291 0x2f8e3e88ad70959 0x1fd25f2c367062d 0x26325f3c2b9056e))) (q (q (w 0x1d1a4c6c34d09da 0x1f4c1c987478e92 0x2fae1bb839297d3 0x129a5f6c3670631) (w 0x14bc5b48bef9562 0xbea5f9c67517e3 0x802196c2dd065a 0x2fd617e849f076e)) (q (w 0x2e3606a84711719 0x1e5a5fbc05d0631 0xc0c53547978f6a 0x173c1da85768f6b) (w 0x29ae28c855a8b9f 0x2da25fcc0e11721 0x2fee1bb867517d2 0x2532381c7490e05)))) (q (q (q (w 0x19d45b44a899512 0x24e41a6883497fb 0xfdc563874c97ff 0xddc4fa474d8762) (w 0x4b446c49f597fa 0x2e444a14ac790ba 0x14bc4a64b919076 0x24e01c80929803)) (q (w 0x17ca2fbc5b70bed 0xe941ee45f38b6e 0x159e1d4856687bb 0xf02242c3a70909) (w 0x77411443c18746 0x8b60ee822c8453 0x17d2115c1dd0455 0x16d42ed45f58b6e))) (q (q (w 0x17762da85dc8bb7 0x8022efc5b50bbd 0x76c0ff420183b6 0x80e0ed820283ff) (w 0x297a102c1db0409 0x197c1804a5f8b6e 0x301632e89ba9807 0x2b2235bc6470d6d)) (q (w 0x197c5754ac98c9a 0x301e32e8a7895d7 0x2e8a51ec1db1479 0x16b42e54ba38b6e) (w 0x17262d685c88b97 0x84a10ac1d50429 0x75c16d421383aa 0xec61cd83b085b7))))) (q (q (q (q (w 0x17b21e4c39d0791 0x16c42b145ed8b5e 0x7c60e981f08ac7 0x2a8252ec07714b9) (w 0x193c5a44aa18caa 0x2de632a8b789693 0x2f225c3c65f170d 0x4b45b54bc98cb2)) (q (w 0x2b062da8ac09813 0x1a3a5b9c0e116e5 0x16bc5d2468f89d6 0x1b1632686c4974b) (w 0x15fa5d3c303174d 0x1b04006457f83a6 0x1ae635c800c8d83 0x2c2006c6bf0019))) (q (q (w 0x1b7405846bf8db6 0x1b6e38982528163 0x94a36ec71504a5 0x1c8c16d42538e32) (w 0xcae39c832a85b7 0xfda389c75707ed 0x1d7c1fb47158eba 0xfde3b083f68e33)) (q (w 0x130a391c77b0985 0x1e542b144c38efa 0x158e3c985628e73 0x189a3abc7ad0c4d) (w 0x1ebc313475d8f62 0x1bfe3e486fe8c4f 0x1afa391c7c90e45 0x1efc19546bf8f7e)))) (q (q (q (w 0x130e3df84c28657 0x1bb23abc7bf0ead 0x1e3c38046ed8f1e 0x2c63c780b08e03) (w 0x1b6a37ec7490df9 0x1edc38946db8f6e 0x1ae63dc86b88e27 0x158a36ec7b90db9)) (q (w 0x1ecc36945638f72 0x1c2e3d9870a8da7 0x1e6a3a4c7b30ea5 0x1ecc16d47538f66) (w 0x1d3e3d1874e85b7 0x94a006c7a30019 0x1e8c38a42538f46 0x1b563c186d48e2b))) (q (q (w 0x1b0237bc7830ded 0x1e0c38c46c18f06 0x1be639e86f88e33 0x8236bc73d0dad) (w 0xe9c01043ff87fe 0xe8e1d18020874f 0x8239ec86d0041 0xe64010475f91e6)) (q (w 0xe961d280208733 0x821d4c3a90041 0x101401043fb87f6 0x1d8644c8020880b) (w 0x823bdc8e90041 0x23f4010477d91ba 0x1e3e47c80208f07 0x823c9c8e10041)))))) (q (q (q (q (q (w 0x23b40104795918e 0x1e8e40480208f37 0x823d6c8e50041 0x1f9c01047af9162) (w 0x8641580208f63 0x102200fc01f0811 0x5420447b390e2 0x6e00d8408802b)) (q (w 0x159a204c8890f65 0x74439e456783c2 0x1cf6443875e83a3 0xea21ccc86f0731) (w 0x193459e43a983c2 0x1ce60ec87388ebf 0x1d822b1c1d90ac5 0x22043bd476190c2))) (q (q (w 0x1df643a877c8ef7 0x1e3a3c1c8910f05 0x21e43c9478f911a 0x1e5643487948f27) (w 0x1e8a3cdc8850f35 0x21f43d647a38ffe 0x1ebe43287ae8f5b 0x823d8c7dd0f61)) (q (w 0x6c44f040219042 0x1ede3328ba68f67 0x126c23f83b9074d 0x1ee63288501093a) (w 0x1efe1a283471079 0x1cb616a82d30e59 0x11943e4c3b707d9 0x2cfc01a82008fbb)))) (q (q (q (w 0x4d41d147e785fa 0x1b1c3a048098272 0x3841a284ed072e 0xdbc096830c9043) (w 0x87c331859a9057 0x21c6387830c90db 0x17441b248758fa6 0xbdc17e857905be)) (q (w 0x17460fc8657179a 0x18f42ed82850d39 0x194424e849b083e 0x1a1a250c5010942) (w 0x25940cf8baf030a 0x2eac3e987cb0e06 0x16fc33a852f06fe 0x91c13c8204910f))) (q (q (w 0xbf2444c22114ba 0x22c60fc889985c2 0x231e46085e31175 0x235c46ec2d11055) (w 0x20241d283e891c3 0xbf2404c1350272 0x23a616e88e583ee 0x23b61a3834d1049)) (q (w 0x268c479c47f0745 0x2aa44c148f98936 0x27861b788fd85a2 0x1eba59ec97d12a1) (w 0x25125d3c139026a 0x87c2cb4c0b868a 0x303e01d82f8981b 0x11d623a847306bd))))) (q (q (q (q (w 0x30460ac8b4b0929 0xbba609c2830bb5 0x305651f89c314b6 0x1ca23b5cb330ed5) (w 0x147452a4b33822a 0x111422483f694ab 0x3066078877c982f 0xe5a60dc0d102b1)) (q (w 0x26d42a14c1d8572 0x135428e8a55183f 0x308e16c830c9843 0x14742a14115822a) (w 0x44c0a94c2589aa 0x254c2474c278196 0x1e1c3c289c3130e 0x18941864c298a86))) (q (q (w 0x1b9c4e1895b091e 0x30ae08d81530dd2 0xd561aa82530e75 0x127239dc00d0dc1) (w 0x194c2878c2d820e 0xdfc29386aa985f 0x3d408483989863 0x30d61e783e49867)) (q (w 0x127261bc50b13c9 0x31c3604c398212 0x30f6310830a9877 0x1aa261fc4490a91) (w 0x47c599437b86f6 0x2cce08d830c823f 0x1c3c4bdc98712f5 0x1514620c7910f0a)))) (q (q (q (w 0x311627085489887 0x16b42d98689127d 0x312633a8bae988f 0x1a1a625c90d1206) (w 0x19e43454c4d8b66 0x265e32c8996989f 0x314614682910d4d 0x314e1cf839b0919)) (q (w 0xa341458c3d18a1 0x113c3898762987b 0x315649d88f70ec7 0x2cd262bc2dd05f5) (w 0xd6216dc32705b6 0xc9e0ee85b7054a 0x313a626c5ad1899 0x1cec0744c4f867a))) (q (q (w 0x1ac06c81588e77 0x2f561e88bd498b3 0x1e0406580c709e5 0x316e3ad87150e52) (w 0x31762d985af0d49 0xdac62fc67d0d51 0x318e32c890c98c3 0xf9a632c3d10b29)) (q (w 0xcdc1c84c6788d2 0x151c21586a498d3 0xdac1c84c6b8a4a 0x31be01f83a298db) (w 0xda619e83690721 0x1dea5b1c06716c5 0x31c600a801f0036 0x318a639c47b13a9))))))) (q (q (q (q (q (q (w 0x1bb40a94c638ca6 0x31be0ed8c6e98eb 0xe52227c765089d 0x107428a437386e6) (w 0x7c1d24765893e 0x1c643cf85c898ef 0x17b63d285ec98f3 0x1c6a3d2c33d18d9)) (q (w 0x165a636c2ab0562 0x1e4a111c5ef0446 0x245c00f80150036 0x31f63a387a498f7) (w 0xb8407a8b3f17e9 0x12da5fac9970cb2 0x31fe33283d30282 0xe42640c7470721))) (q (q (w 0x321619d8c83937a 0xe42630cc611435 0x562643cb650e86 0x1a0c3504b6796ce) (w 0x25ee4ad897a9913 0x99a645c3950e7e 0x1a0c2cd8595054a 0x18ac34e85d50c76)) (q (w 0x15062218540991b 0x253254dca9b1501 0x149c42e4c1f983e 0x32462f7859c991f) (w 0x2c02649cb670729 0x325e2938c958cea 0x2bee274834d15f5 0x1c62582cb050721)))) (q (q (q (w 0x1d6a64cc5250a3a 0x1aaa64dc5250a3a 0x27342a14c9d8fa6 0x1ab41b08a40939b) (w 0x32862708542993f 0x564651c9490a8d 0x329e27088d8994b 0x32a608381090041)) (q (w 0x31de1e583d318ed 0x24f400f801b0f1d 0x1cfc4ad830c9957 0xe92657c621195b) (w 0x11ec4cb4cb181ea 0x32d62d189369967 0xfaa54cca99072d 0xf041f44cb780e2))) (q (q (w 0x3d46544cb9882e 0x25ee1b8897a9953 0x166c2ca82a50451 0x2d1e5b28b468453) (w 0x32ee038846907d5 0x159a65ec43707d5 0xdc1f145678b72 0xf041f14cbf87d6)) (q (w 0x330e2d188d09983 0x24da645c3711915 0x149c5254cc58b4e 0x3d424f4cc786ee) (w 0x332e4e2848e9993 0x303c17d4ccd8a86 0x333e32e8b7c981f 0x209a531c67514c5))))) (q (q (q (q (w 0x334626984e31462 0x334e1e981410965 0x1a9266ac483074d 0xbea66bc543136a) (w 0x19aa66cc10706ba 0x169c48c4cdb8d66 0x337e2d1891299bb 0x213a4dac9b51299)) (q (w 0x18dc24e4ce18236 0x17d2671ca79020e 0xab41b94ce58872 0x46c1b7830c86e7) (w 0x46c1b781a299cf 0xdb4107830a99d3 0x81c154824886db 0x33b6159839699d7))) (q (q (w 0x1a225b5c11b16d5 0x2f42424cef868e 0x145c1fe8512817b 0x145e0dd8b568a27) (w 0x26e25abc7570f95 0x25945d74cf18d5e 0x59a67ac7cb19e7 0x97c1c34cf78106)) (q (w 0x4b444343838706 0x221e325849e870f 0x33e603e80fd02cd 0x33c267dc5190949) (w 0x173434c4cfd8cbe 0x34063e886aa99ff 0x210a681c7e702cd 0x198c5ec4d0597fa)))) (q (q (q (w 0x341e09e816097b3 0x342656b87d10d4d 0x129a5e3c057178d 0x34363c28d0b92b2) (w 0x343e18e805702c5 0x129a688c5271085 0x34342a34d138c3e 0x345e28788229a2b)) (q (w 0x12d2686cd0d0a85 0x2aec3e54d19827a 0x1ab43354abb8cea 0x2faa68dc6470cd7) (w 0x295c25b4beb8576 0x1643b04a57827a 0x347e03a83a69a3b 0x34861bb8527146d))) (q (q (w 0x59a691c13b02c9 0x15f2692c16100aa 0x1d2c1d84d27979a 0x2cfc100474b8d6a) (w 0x286a695c2fd1a53 0x1aa421885e70cfa 0x25644c384a50d56 0x34be32c82fa9a5b)) (q (w 0x34c607580f70ec1 0x34ce2ca85910b2d 0x178c680cad71a01 0x6c429185469a6b) (w 0x2f861538be09a6f 0x1d8269cc47b096d 0x300a69dc10901ea 0x2fde16e865f17ee)))))) (q (q (q (q (q (w 0x1ecc3c2861f1a15 0x17411547b38a8e 0x2b4656885429a17 0x34f632d85651a65) (w 0x19242e689a10cd5 0x268623d84988cd7 0x187269fc3b70931 0xd4c4c54d4188ca)) (q (w 0x34e24c5c67509da 0x12fc2474d438282 0x48c25444bf897a 0x1c6c37b81709a8b) (w 0x19242b286449a8f 0x1c04293819e9a93 0xb441774d4b8e6a 0x353e1b8830c9a9b))) (q (q (w 0x31d61778c750e55 0x354624c803d0939 0x52c0a14d538c96 0x197426684b50176) (w 0xd3454d4d55899e 0x212427681a706de 0x20a40e38bac9aaf 0x236c67888fb1aae)) (q (w 0x355e26784c71aa6 0xe543a089c30919 0x2eb40e287e5056e 0x35661cd839f09c2) (w 0x23dc15c85271915 0x25126adc1b11a36 0x20a41a68afb195e 0x6c46ad88fb1ab2)))) (q (q (q (w 0x67a57dc65d06de 0x149c3e9870306fe 0x2bec4714caf92c6 0x355440388491aae) (w 0x2ec1cc8d5311b6 0x133c46284b50222 0x2bee32e84c7099a 0x20a454ec07b1539)) (q (w 0x6941cc81a90286 0x15226acc0bb1092 0x2b9447d4d5b836a 0x35644248caf1abb) (w 0x133c0b484b50222 0x2bec44b865d099a 0x355c4034afb918a 0x12d405d83991aaa))) (q (q (w 0x133c4628afb11c6 0x54a267c65d099a 0x13846294afb8dde 0xbec1708c6e98a7) (w 0x34c0a94d5585ee 0x35660e081529aaf 0x357e297897d0959 0xe626b0c0d516a1)) (q (w 0xdc44be4d63816a 0x2c3c3534d658a42 0x1d043e587bb071e 0xb441a387570f56) (w 0xdc433a83a1073e 0x359e2f08d3c961f 0x4b45fe852f17c5 0x21245f1c39f073a))))) (q (q (q (q (w 0xe7c1ce8d449ad3 0x145e29085169ad7 0x6c447186af0ab5 0x1de4381819f034a) (w 0x2124096852f095a 0xe7c1ce8d6911f6 0xdc426384cd02d2 0x131e46284cf11be)) (q (w 0x126a267c0ff1ac5 0x35a60828d638772 0x29ce1a281bb14e5 0x15626b6c1b11091) (w 0x1eac54a4d6f88ce 0x15640d2867506e2 0xd1c16883a1073e 0xe7c1ce898e952b))) (q (q (w 0xd342768a9a931f 0x35c60d281c71052 0x5f26b9c34d1501 0xbda6bac2df05c2) (w 0x1eac5784d7783f2 0xe841cf82d1068e 0xe40e3819495e3 0x65201cc39902f2)) (q (w 0x11442ac40918122 0x198463241958a6a 0xe746af4c658aca 0xe626afc12d073e) (w 0x35e622b801f002a 0x127a5dacbb505dd 0x19d43d54d7b876e 0x35fe07082ee9afb)))) (q (q (q (w 0x12da458c6571161 0xa0c0ff4d818cc2 0x361604381629b07 0x35e24eac66113a9) (w 0x143c3504d7988c2 0x32fc6604d878ca2 0x2d408283989983 0x21c643887789b13)) (q (w 0x48c553852112f9 0x5e26c5c39f073a 0x237c23d8d510a1e 0xdc41cc86471b16) (w 0x5f46c487b89b17 0x354c31e869d065e 0x191c43786af0a02 0x143c6b147b98732))) (q (q (w 0xee41cc4d6381fe 0x134c5b688de9b1b 0x3634443849b08f6 0x3fc6b188290376) (w 0x1ee44718d8b100e 0x1ee61cc839f073a 0xd1424987690721 0x1da61cd839f01c2)) (q (w 0xdc43b48c0f115d 0x5f427181bb065e 0x303a0bec6471052 0x1ba3b4c64706c2) (w 0x281c60882330142 0x1b9436a813301b6 0x30f429382530e36 0x19f42a185490686))))))))) (q (q (q (q (q (q (q (q (w 0xe441ca8acd061a 0x1b344c387ab0f0e 0x1d9c4e187470e1e 0xe745b6848d0ede) (w 0x14477886b073e 0xe841cd800b0012 0x22bc6b682d106e2 0x225a002c17d0ed2)) (q (w 0x81c11982a9048a 0x18c1b88ae1072a 0x1d1c38786ef02b2 0x1244523876f03c6) (w 0xe6c1cf81c101b6 0x66c018815e8143 0x149c519403181ee 0x1f94424844d0576))) (q (q (w 0x201c1cc8031038a 0xdc435688f70142 0x352c4244233918a 0x5a41198111061a) (w 0x8ce462837105a2 0x70c0cd808d0fc9 0x287446f408d834a 0x1d5c3b98b530337)) (q (w 0x234119869d0ce6 0x191c1d0839f073a 0x28440380f705a2 0x22bc4ba8399118a) (w 0x5f400284d30ed2 0x131c3dc88db0732 0x1a0c0bf4005918a 0x1abc32385090d3a)))) (q (q (q (w 0x14471817912ea 0xccc0bf4005898e 0x19a2002c4c7000a 0x35ac0cd408d8c66) (w 0x12da050c76712b2 0x12d20bec4b50876 0x5f400f419b8cba 0x197405d80c111e2)) (q (w 0x175c4ea85668467 0x191c05f86450d42 0x2fe05d80c10cba 0x12d405f85050a6d) (w 0xfe432e80bb0182 0x1bec0c440bf8466 0x357c424423385de 0x2fe05f88df06e2))) (q (q (w 0x19a63d5872505dd 0x12d425b843b0a6d 0x33c44248d5f11be 0x18cc05d80c106e2) (w 0x1b561688b328ce7 0x2fa37dc6471439 0x3845da40bf8ce6 0x263a339c39b073e)) (q (w 0xb44415873515ae 0x21240bd8361115e 0x1abc29b4769865e 0x12dc21d86470cce) (w 0x2ec060865d096a 0x1405f876911be 0x8ca002c4c7118a 0x2fe168835301a6))))) (q (q (q (q (w 0x28b2119c41d093d 0x1da6325847b0eca 0x1272119c2330939 0x8d444b47658eca) (w 0xe9c1dc804103ee 0x192c43787650182 0x48c377815700c6 0x1de437e818b0112)) (q (w 0x237c1ce839f1a8a 0x2fc4578c330ed2 0x6d447d84e902d2 0x2d62020c82911c6) (w 0x259409180410d76 0xe741cf8d450ee6 0x22bc619876911be 0x238c27481b5017e))) (q (q (w 0x1060b488fb1052 0x10419b8d7505f5 0x5a405f88af1866 0x6d447d84e90c96) (w 0x2bc2020c82911c6 0x18dc53c40898cea 0x201c2678765017f 0x2652020c64b0082)) (q (w 0xe646c4864b017e 0x8d63e28a808317 0x131c002818b0081 0x6b4657418b918a) (w 0x58440341ad8236 0x63c05d8169035a 0x62c0608849093a 0x231432580411b12)))) (q (q (q (w 0x238c00288fb098e 0x5a665683908083 0x62e3268337181d 0x62c1cc80b505f5) (w 0xb4419b88af0c9a 0x19d43d5868b059e 0x1d9c47d83a1073e 0x314c2708a4f0f86)) (q (w 0x62e46d88fb11c6 0xe520d6c1b10a85 0x193417d4765856e 0x1040c588c48ed3) (w 0x23c46bc4041800a 0x2d405d81608317 0x134c08880308f73 0x1d9c398848d061a))) (q (q (w 0x22bc16887ab0eae 0x3dc199832f0ed2 0xe7c3dc839902fe 0xdfc33a83a10736) (w 0xe2018c1c71092 0x140c24e849b0182 0xc446d864b099e 0x1eac39f89448063)) (q (w 0x1da445782d106a6 0x5e4199832f016a 0x2124018882902f6 0xc633a83a1073e) (w 0x23dc269818b1529 0xe633a8b0f15e2 0x27c2018c03111f5 0x1464060c67516ae)))))) (q (q (q (q (q (w 0x5e616883a1073e 0x22bc0bdc347175d 0x196c5c18b7d11ce 0x131c01888c482ff) (w 0x1d5a018c041000a 0x48c256418b85a2 0x19746b588de865f 0x193451783338cda)) (q (w 0x5e44f888af0f9a 0x196c57b44cf8a32 0xe7c1ce832e8f73 0x21241bf86d4865f) (w 0xe7c168875d0e1e 0x189a36ac6750742 0x19d41d0839f05a2 0x23ac1b8897292eb))) (q (q (w 0x19b4358865b11ee 0x19343e886750cde 0x263e56b8975115e 0x23ec4c7864d0665) (w 0x1040188807000a 0xe44574333918a 0x131c46284cf0666 0x201c020800511f6)) (q (w 0x17c25a40058062 0xf6425940318962 0x10632389ec8073 0xcce32e847b0061) (w 0x19b21ecca4f12e9 0x131e32e80310c5e 0x19745be8179115d 0x1c063808734899f)))) (q (q (q (w 0x46c673836f033e 0x26565be88ae931f 0x239a263c4cf098d 0x131c6ae44cf8b46) (w 0x131e32e8005118a 0x165411284410be9 0x120400d42258b36 0x105c25b84b3086e)) (q (w 0x15c02e865d07d6 0x2a5632e8b929467 0x12dc259862f044a 0x19741ed859b00ba) (w 0x2cce2e68578844b 0x314a5c9c05d096d 0x236c47d8af9135e 0x26be1ce864b0c8e))) (q (q (w 0x2be6290865b0cda 0x23dc5878b77115d 0x238c35786b111f6 0x26444244af995f2) (w 0x236c47d897515ae 0x19343258647115e 0x23141ce8af90cce 0x25d632d84c711be)) (q (w 0xe6c1cf80db0921 0x2be628c85569323 0x1b125dac6370ccd 0x1dc473866d0c6a) (w 0x169432688970b42 0x23ec47b8b0f115e 0x19bc47886af0d62 0x144ba88eb11c6))))) (q (q (q (q (w 0x83455c4005918a 0x30ce10687a09823 0x2ac4657c52113e1 0xe7435688fb154e) (w 0xdc43554d4b873e 0x2ac46aec5210bc6 0xe746a588f7154e 0x4b44244d4b873e)) (q (w 0x35743e68a2f095a 0x3576290839f073a 0x19ba6afc0c505dd 0x25d447580051a96) (w 0x1646284c711be 0x30da263c6551af5 0x3ec4b649758ca2 0xd4c177496d8ca2))) (q (q (w 0x352e22983ec986f 0x2a826b1c4430a7d 0x193c67f4d6d8c6a 0x35d60d9839099ff) (w 0x35e61ed822117ad 0xe4261bc2d1186d 0x36261b78d7b8356 0x12726c5c3b70935)) (q (w 0x4ec01c4d8d88fe 0x363e23f84c68073 0x2f026c8c5650af9 0xd4c3394bc18c9e) (w 0x141428388fb1052 0x21c1f5467389a6 0x22bc1d98bce9b27 0x35c458788df11b6)))) (q (q (q (w 0x23dc424836f17c6 0x156435786b111f6 0x1d41ee4be38aae 0x2df41f683e30cba) (w 0x19ca6b8c64d155a 0x236c6b888af05a2 0xfe45f184ff083a 0xfe450e85388ce7)) (q (w 0x35c25f1c64d07fa 0x23ac2d088e7076a 0x27c43e5896502fe 0x14641fc88fb0cea) (w 0x19cc5f186b111ee 0x5fe3398be30d5e 0x1ac447d8b0f11ed 0x1bec29c4be38d5e))) (q (q (w 0x22bc5f1817911f6 0xff41fc867302fe 0x5fe5f18a1c82f3 0xb44197812310e1) (w 0xcbc0bf88de865f 0x155c424837f0a32 0x5e440386470a0a 0x23120bfc8c517c6)) (q (w 0x201c0bf88fb0daa 0x351a0bfc8c502f2 0x67c1a6834b052a 0x36241b48b6b19d2) (w 0x1c0c424811b0356 0x27c43e987470e1e 0x19bc35788fb06e2 0x2c477886b0a32))))))) (q (q (q (q (q (q (w 0xa560bc880707ea 0x141c0e4808f032d 0xd3415d88290fca 0x146c48395066e) (w 0x1ac447b86af11f6 0x160d588c506e2 0xd3454d818302a5 0x1bd404d819d02e2)) (q (w 0xfc436e82530db2 0x2c00488ef10d6 0x2c32005c1ab07ea 0x2c7c109408f8696) (w 0x23c59a800b0e16 0x25cc35382d7052e 0x25945b28ce716d6 0x1d0c37f895b130e))) (q (q (w 0x6ac002873f0e82 0x24477886b0236 0x19d41b886b111ee 0x212446286af11f6) (w 0x164628179100e 0x20a406a80a10925 0x134c27f850711b6 0x193414a80050aae)) (q (w 0x5e4403817f115e 0x16462839b073e 0x48c004c2d11a9d 0x26e14285dc8017) (w 0x18d431c857905f2 0x225c47381f90cda 0x193447b85a50b42 0x2845bb88ea8143)))) (q (q (q (w 0x143588be3115e 0x1633786af118a 0x23143378be31329 0x5fe33a8b7282f3) (w 0x1ac45f180a1115d 0x23ac462866f0d5e 0x1422d81790cb6 0x196c6ae88ea800b)) (q (w 0x238c29089af0cda 0x181a050c8c5000a 0xd1c17641798f4e 0x314c1ec88ae833b) (w 0x301c33688db0c9a 0x197400288e3118a 0x3272142c0a111be 0x27b446f42958e1e))) (q (q (w 0xa1447d86470142 0xa1624189d48143 0x19741148a330b35 0x26dc355432f87a2) (w 0xf662b2832e86d3 0x23ec33a84e115e1 0x231433386ad07e3 0x28447b800511c6)) (q (w 0xfd432383f087eb 0x22bc32e800511c6 0x28b21f8c8c5199e 0x1d7426986cd1abe) (w 0x23ec33a83470112 0x236c3258c050d5a 0x333c45782d107e2 0x23dc46283a1073e))))) (q (q (q (q (w 0x148406040898142 0x1447183a1073e 0x22446f88c505a2 0xfc604387e68183) (w 0x58c31b8639098e 0x201c0888b7d0202 0x1f345178d6b095a 0x148456e89f111b6)) (q (w 0xe7406088af0c9a 0x237c00288e3073e 0x19ba002c8c50112 0x28447b80898d5a) (w 0x28b2002c00511f6 0x186a050c64b01f6 0xf8a060c5f108a6 0x78c2bd43f5876e))) (q (q (w 0x186e0dd83908a0b 0x12cc03a843707c9 0xedc4d046738276 0x275404387b68dab) (w 0x120425a46d9827a 0x1f9e31f85768fcb 0x21ae2be8d830aed 0x2bba462c62f0c7e)) (q (w 0x87c12348ef818a 0x26be0778d8e932b 0x4e4519c07502c9 0x2c3632f8b8095e3) (w 0x4e46874b6b800a 0x2f8e0e3816096e7 0x2e8a64ecadd11f5 0x18c4699886d17c2)))) (q (q (q (w 0x19b447588970c5a 0x17e447385a10b4e 0x339e5b580050cbe 0x29e446d8d1b1939) (w 0x3276002865f073a 0x2822673cce711ee 0x14504c13d0cca 0x1e1c6b183ec9a1f)) (q (w 0x138411589c3010e 0x14645d0859118a6 0x191c25a84b711f6 0xc5409e86650c5e) (w 0x237c68782a3000a 0x14332866d19ce 0x28e467388df11b6 0x237c002813d0cca))) (q (q (w 0x199453c431599ce 0xc5467388df000a 0x153c36c8164862b 0x238c31784b50cde) (w 0x4f432f8631062a 0x1432f866d000a 0x1b6650780048b23 0x1eec4c38bfd1091)) (q (w 0x23dc1a38675175e 0x1934457866f0d62 0x23ec2c888df0db2 0x2dac473800519fa) (w 0xfb218ac31511c6 0x194424c4591810e 0x87c18e46d98a02 0x40432c82fc9473)))))) (q (q (q (q (q (w 0x314e31789d496d7 0x339e01b803d02c5 0x199402b805914ad 0x343e1fe853694af) (w 0xf2c5c08c070782 0x197c2418b9d096a 0x29e26a3c13d19ce 0x148c2524d5d8cbe)) (q (w 0xe626afc39f073a 0x4f46738d471456 0x238a18ac315000a 0x2e8a6a3cc9d0d62) (w 0x21b42cb8319053e 0x225c043821f0492 0x18c431685f90b4e 0x197c5c088e70cda))) (q (q (w 0x351c47b4d63800a 0x351e475866f1ac6 0x351c46f813d13a9 0x197c336862f11d6) (w 0x327446f4d47800a 0x23dc35888e3062a 0x2e044738d470b42 0xc56002865f0cde)) (q (w 0x195c0fc80ed05f9 0x3276043816491cf 0x30a1f8c3f102c5 0xd1c1c8417582ea) (w 0x32fc20f83c09a8f 0x36c4b84d6387c6 0x35c64bf830e9ad7 0x6c00a801f0ef9)))) (q (q (q (w 0x3f43be4d839212 0xf6c66a4d9581da 0x335633084b3096a 0x2ae26cbc6651701) (w 0x19d45378a8f0a7a 0xa842fa4d9986e2 0x7e416f82f89b37 0x17bc16086169b3b)) (q (w 0x9226cfc62b159e 0xc626d0c21b0582 0x6a457a4da38cc6 0xfda57ac4e315ce) (w 0x31ca6d2c415097a 0x19d44b44c738cc2 0xfc0ff496989c2 0x138433a8cd69b4f))) (q (q (w 0x2abe0e08aae9b53 0x32261338acf1911 0x36ae06780e30d85 0x1e8a59cc4e11671) (w 0x205c00a801b003e 0x114422d801a9b5b 0x48c4bf830c9b5f 0x242a6d8c95912b6)) (q (w 0x34c06d883b0a1e 0x24f400a8caa9b67 0xac3618da49957 0xbb434582ef0d12) (w 0x1cb639682ee9b6b 0x29da36ac6550da9 0x12ca53bc67506a6 0x13fc4f24db7827a))))) (q (q (q (q (w 0x36e621483c893cb 0x36ee1b8852114cd 0x6760e981d70339 0x36f639a8ad712a1) (w 0x219a6dfc983025a 0x75409e883f15da 0x19341964dc183ae 0x2bf40ce4dc38cbe)) (q (w 0x219c6e18863068e 0x7540d8837715da 0x2c4257ec83f03ae 0x1f6c1bb82bb0f1a) (w 0x1e360d281c5107e 0xd9c4338c0310c5 0xe5c1ca8a91068a 0x75c0ea87470e1e))) (q (q (w 0x2c4404187da9b87 0x1e3440f8dc30f22 0x14840b18161034a 0x1f6c040885e8f1b) (w 0x1e346e2c2bb0572 0x10443b80c502c6 0x2bf444786ad1116 0x2e0c441478d818a)) (q (w 0x1f4c5d7897310fe 0xd346e183770f8a 0x6940e3881f107e 0x19d40b181611b8a) (w 0x1ac4357888b111e 0x1e36062878d10f6 0xdc44ad873f071d 0x2bf60eb81d51522)))) (q (q (q (w 0xdc438787d312e5 0x220c58688671522 0x370e0eb81d51706 0x2bf41a38b7d10c5) (w 0x222c2d088830cb6 0x1e43ed4afd8d62 0x20fc0e889f5035e 0x219c09e813510ee)) (q (w 0x19d46e1887f15fa 0x2bf602a86b11116 0x21dc41f81b113e9 0xdbc50a4dc39b82) (w 0xc7c69b4a159812 0x1f6c42f844d0472 0x4d40e8807900f6 0x74c0ea8a1510ce))) (q (q (w 0x20fc0d8805500c6 0x2bf46e1887a80f3 0x21dc09e8866863f 0x6c403c8c8b10bf) (w 0x1ab443d888b0a4e 0x20fc18f888f0d5e 0x2b2443140798222 0x7441c88035068e)) (q (w 0x219c3e981350e8e 0x6c41bb8aed16d2 0x19d402a81d703aa 0x21ec41f8dc110ee) (w 0x222c35686b1111e 0x1f6a03cc0791b8a 0x207c44581c50576 0xe4444783450d5a)))))))) (q (q (q (q (q (q (q (w 0x28fc39f819d072a 0xdbc188873112b6 0x2ff218fc1a503aa 0x223c0ce8725130e) (w 0x197c09e887715ca 0x1e40b3831f10ce 0x219a18fc111107e 0x18e432f8769168a)) (q (w 0x6c457281d703aa 0x218c41f86af10f6 0x37044474a15863e 0x31a43b44afd942a) (w 0x219c3e982dd0e8e 0x21dc1bb8aed17fa 0x20fc0eb81d515fa 0x2854447831f10c6))) (q (q (w 0x27d442f431f834a 0x1f6c1a682bb0612 0x71c0e5888b103e 0x69418f887b0d62) (w 0x20fc08881d703aa 0x1e40b38a15111e 0x2df203cc0c50f1a 0xd3458043098cbe)) (q (w 0xf0c255431f89d2 0x1f6e64381528f1b 0x324a42fcaad1105 0x12da50ac06d056e) (w 0x4244724aed827a 0x50450f48e58cb2 0x87409c831c943f 0x2d161e88bd695fb)))) (q (q (q (w 0x138c29381a91851 0x27764ee84a68353 0x5925b4c06d02b1 0x7545484bd794ae) (w 0x190c17e4c6983ae 0x2c2658484a6990f 0x131a50eca1d10ed 0x18fc5504c9388f6)) (q (w 0x14844f688769b83 0x21ec32985e30d56 0x19bc356888b134a 0x196c329866c9b87) (w 0x1c3c3e98dc31106 0xdc40eb81d51522 0x1a9a441c30910ce 0x37161b88dc38e66))) (q (q (w 0x219a6e3c0c51631 0x217a634c30918d2 0x19bc358888b0bc6 0x1f4c33a83710d4e) (w 0xc244338c690e1e 0x217e3268883111e 0x31a653c863916d5 0x372633a85210d49)) (q (w 0x75433a852115c5 0x21dc184886703ae 0x223c42f887b199e 0x13844c2485f9106) (w 0x2b8e10d8c909107 0x2fd2648c1010ee1 0x6744314bf588fe 0x373651f8dcb90be))))) (q (q (q (q (w 0x15da6e7c62d0b2d 0x35744334dd18836 0x197c57088669ba7 0x21cc6e6873114f2) (w 0x373642f886303aa 0x20fe6e68bc5107d 0x218c0e981d71651 0x1eec5d74b2990be)) (q (w 0x1ac444586750f56 0x2ca26eac1d903ae 0x375443d84e100f2 0x217c431834708e2) (w 0x21fa594c66f1b9a 0x219c32f8b291702 0x1c945af483f907e 0x75c6be885f10c6))) (q (q (w 0x20fc3fe847103b2 0xa1c2ed41d99b9a 0x137c61f4287884a 0x20fe290853e884b) (w 0x2d7c17880790ff9 0x217c43181d303ae 0x2d7e50788669653 0x1c944ad8c3f95c2)) (q (w 0x217c43181d51652 0x76444786470cde 0x3736284869c9afb 0xbd4392895b15c1) (w 0x12744338337018a 0x18cc31b865f0d3a 0x75435785011376 0x194442f886303a6)))) (q (q (q (w 0x7644478d7d10e6 0x1a74287881e9bab 0x28fc1768337068a 0x197c4338a910e62) (w 0x74c0eb81d50c66 0x21cc328885f10c6 0x199c0ec888f1afa 0x223c6be88730ca2)) (q (w 0x1c3c61f4dd783b2 0x217c43181d50f22 0x223c6be88730ca2 0x2a7c5af4dd983b2) (w 0x7546ec85470c0a 0x35f4439865103ae 0x375c29086ad1116 0x21ec0e081d9111e))) (q (q (w 0x274c39841d99baa 0x74c0eb81d51522 0x1e46e9885f10c6 0x21cc6eb81d90ffa) (w 0xddc1c840799afa 0x1ff620684f283b3 0x31ac214861f154d 0x2a46521848e93a7)) (q (w 0x2a0e6a08a830abd 0x13842de887b08ca 0x1f14540868909a6 0x67451f86cd0e82) (w 0x218c1a3864b10e6 0x191c447867510be 0x1f143668dca96bf 0x1ac443d84e10d16)))))) (q (q (q (q (q (w 0x223c1a3867516be 0x218c325864710e6 0x1e450e4b5f90be 0x138411a4a1d96be) (w 0x223c43d86cd068e 0x287435686b11652 0x74250ec85f10c6 0x28b46a880f318fe)) (q (w 0x1f1440f8a8109a6 0x36643668aa510ce 0x21ec1a3819d0cea 0x75435686b1111e) (w 0x11ec5af81d303ae 0x1e443b8a1d10e6 0x21cc602885f10c6 0x74603c8877143a))) (q (q (w 0x74e03c8c0710ed 0x217c43181d5187d 0x75e1a38a8483ab 0x21fc447881f8b7e) (w 0x222c0ea86490c8e 0x256c42f886303a2 0x74636687c50e4a 0x7440e98b2910e5)) (q (w 0x191c0ce888e83a7 0x19740e881d30cce 0x1e443b885f10c6 0xeec03e83e880f3) (w 0x74609b8284833b 0x185c30e84390bed 0x75618a880683a7 0x158a142c3a10e71)))) (q (q (q (w 0x192c51643158742 0x66e23d819a8743 0x36522b1c99103a9 0x196c69946178202) (w 0x1ce632a8d3e8c3b 0x350a403c65b1a91 0x1ab4335485f8cca 0x218e32c8c388cd7)) (q (w 0x3692433c665143d 0x195c6ce48738b5a 0x21ee00e8bf490ef 0xdca43fc1ab19d1) (w 0x3c4444373835e 0x222e08088f89113 0x331a447c65919b1 0x6ac4c748f98362))) (q (q (w 0x26460de8a14931f 0x16723d9c5210f65 0x239a2ccc5990c6a 0x1dc444459d85c2) (w 0xfa401e8cb89113 0x1074210819691cf 0x135426f83f6942b 0x1e40688c3a943b)) (q (w 0x287e0f782f081a3 0xbd23a5c0790e95 0x13f45184a2d9486 0x25646b84a318d02) (w 0x25dc4a84a8592b6 0x24b4638497782a6 0x2ca608b84a6954b 0x2d7e039821d048d))))) (q (q (q (q (w 0x2fd600b800f021d 0x129408b83c506bd 0x32c21afc07912a2 0x136c2464c398212) (w 0x1e4361874b07ee 0x13ac595848c9877 0x392595c9651386 0x39603c86b50dbe)) (q (w 0x40432c8d2916d5 0x23943218996987f 0x18c43148a3898e3 0xb441a38d989963) (w 0x49c09780e4998f 0x26dc5c74cd98246 0x33a60de8cec936f 0xdc41688cad071d))) (q (q (w 0xc2c0278132995b 0xf445cd4133861a 0x14a43524b9b8cc2 0x1d541e44ced8cf6) (w 0x14a42968a1a8eab 0x1d1c1c74d2980f2 0xb4c34f4d338f8a 0x151c20685428d3f)) (q (w 0x350e32e8d1a9a7f 0x2e925b8c07916e1 0x1e435a4ba580f2 0x3603c800c8d6b) (w 0x11d235cc0790d71 0x1e4361447580f2 0x1ca603c87288d87 0x1c6a360c0790d81)))) (q (q (q (w 0x1e438e471b80f2 0x2cd603c8b348e3b 0x1b7236dc0790db5 0x1e412946dd80f2) (w 0x318603c8c6084a7 0xb6a50dc0791435 0x1e463642db80f2 0xd5603c835498db)) (q (w 0x1cea62dc07918b5 0x1e408f473b80f2 0x34b603c8d2c823f 0x36d2396c0790e59) (w 0x1e46d54d4980f2 0x35c61bb8d7a80f3 0x23426bdc0f30ec1 0x283c3368d7d8cb6))) (q (q (w 0x2434356890a9b2b 0x17942f489369b33 0x29640d88afe9b3b 0x84a6d2c3770a4e) (w 0x1e026d5c6c10e1a 0x1343614db58e2a 0x60c066819f0342 0x1340d0418381ba)) (q (w 0x33c03c8171033e 0x1be43bf81830ffa 0x34fc21583f70e26 0x1bfc2d785430a8e) (w 0x1363a289cb0e7e 0x286a0c1c6c10e35 0x346a0cfc7630566 0x134c1d047138cbe))))))) (q (q (q (q (q (q (w 0x158c2a188df11b6 0x25644e189cb1abe 0x1cfc3a08745009a 0x19f46d280c50722) (w 0x6c44a68a550d52 0x13629383770d56 0x4f43bfccb1141d 0x32c6043824a8ffb)) (q (w 0x134640cc810fa5 0x1b42026c1b106ee 0x7a4368c06f0d6a 0x1c1a6afc2f1143e) (w 0x9c383c1f10d82 0x36c5a08d5f046e 0x357e2908c28846f 0x369628d84d51999))) (q (q (w 0x25da6e5c5210d55 0x6c3d64dd38246 0x3756491801f002a 0x10a46ebc6c307ed) (w 0xb41d680ab00a2 0x123425289510a7e 0x270c51789cb091e 0x11c43e587cd0fa2)) (q (w 0xb843d14dd98a42 0x2b325dec2f9177a 0x83c2f5837d1b86 0x199409f84b486fb) (w 0x7a41784dc38906 0x92401a82429bb7 0x1cde0ee87369bbb 0xac3834ddf8b32)))) (q (q (q (w 0x4c2383c2ed05de 0x4744bb41318d72 0x166a6f1c1ab1bc3 0x3796330822107b6) (w 0x35fa072c0ab01c9 0x198c51c4d7f868a 0x6b627081ac9473 0x379e1dc80ff0935)) (q (w 0x37a616881230619 0x37ae297811d094d 0x205a606c6631819 0x1d241e44ded81f2) (w 0x2cc0b343c98eb6 0x834566474982ca 0x37c633a89729bdf 0x14ac5d24df3930e))) (q (q (w 0x2e02295c6a7129a 0x170c50d4df58cba 0x37e609b81609bef 0x342e18c8d0b0635) (w 0x30fa6fdc5a11279 0x48c2554c3f932e 0x1d5636187549bfb 0x37fe4a08d871071)) (q (w 0x3512700c1e30af1 0x15da701c30f0c4a 0x2ea26d3c5791b4e 0x33cc3984ba980ba) (w 0x19d445f8acd068e 0x2504496864d127a 0x1ac4235861499e7 0x16d42db861d1246))))) (q (q (q (q (w 0xb466c446b8b72 0x6c46454e05891a 0xe92703c521025a 0x322a05ac03d016a) (w 0x322e29081c10246 0x38262908d650955 0x96c164846b0595 0x3ac1d2446b84c2)) (q (w 0x57e0e2815f01ee 0x382e41c83611281 0x98449689eb0af1 0x27ae2dc85b504ca) (w 0x30362dc85b71819 0x248c2dc85b70c39 0x37b66f688389c1b 0x33c45c18cf30cd9))) (q (q (w 0x196c2cb82071772 0x38342dc85b706e2 0x33cc60688d499e7 0xd1c6ff446b88d6) (w 0x16d42dd8337068a 0x37fe02f83dc99e7 0x3836496865713d5 0x193416e88f50639)) (q (w 0xd0c38e48f58cbe 0xe1418c4e0f8672 0x98432f8a0f0c62 0x27441c74e1184ca) (w 0x22fc1a386a31c27 0xaa4323864d1282 0xcf41078d289c2b 0xe3c188808f094e)))) (q (q (q (w 0x1d1c3878965145e 0x1f4c3e587cd1656 0x24f44a08df10cea 0x48c49186b10d5e) (w 0x197448b84711916 0x23c42d5866f0cda 0x385423589350552 0x32b408d88589c2b)) (q (w 0x235415488bf19e6 0x38663588dfa9c2f 0x245c6458e1b9246 0x385c706866f180e) (w 0x23541b88e151212 0x11ac49a82a91c22 0x1a5c0c883649c3b 0x268c11f816705f6))) (q (q (w 0x99412d8c690202 0x18e431b864b0cde 0x14b46a4423f94f2 0x23c42d5867513e2) (w 0x178c6e545ab85a2 0x1ab4357893d1246 0x28fc4b285ab1282 0x1d04093812f130e)) (q (w 0x33cc1c78cad0e7e 0x23541b8823f117e 0x192c6038a0f122e 0x19bc23589350552) (w 0x178c47c8858847f 0x1ab4357893d1246 0x19bc23589350552 0x17a403c88728b57)))))) (q (q (q (q (q (w 0xbbc3448a810422 0x259456686a713de 0x1d044ad8987147e 0xdc4168838f0e7e) (w 0x22fc439c3470cea 0x23c4323864d1282 0x387e23589350552 0x23c42d588731281)) (q (w 0x242423589350552 0x205c70888d5047e 0x3e41b245ab9c3a 0x21621b2c2f905fa) (w 0x37ea710c941178a 0x22fc7068e210d5a 0x19b432e89170b56 0x242470888d51c3e))) (q (q (w 0x387440b866f047e 0xc6211fc46b126a 0x20c1f545ab8c62 0x322c1e188171bf7) (w 0x197449189170f42 0x19bc33686b10c26 0x168c49647a18552 0x3846453846b126a)) (q (w 0x83470886490f41 0xb24453846b126a 0x96e130825b0596 0x342a164c4e11645) (w 0x9943368631070a 0x235432f826108d6 0x8fe11f825b84b6 0x20e2165c1c10729)))) (q (q (q (w 0x6ec6f647a181f2 0x18a431c82f89bdb 0x2ea409e822c9c23 0x1841ee4e1d82ca) (w 0x15c11e822a9c3f 0x2e4e0308b92847b 0x16e42da823b0af1 0x283c1164e21847e)) (q (w 0x8fc326846b04c2 0xdc40d488589c47 0x87446a83611072 0x6a611f80c51c46) (w 0x23540d48b611281 0xcdc11f8e23043a 0x138c2708e0a8353 0x48c59241a98352))) (q (q (w 0x301c6348917102e 0x8ec15481a91212 0x8fc711821d11aa 0x37b20d4c337018a) (w 0x6a60d48ded8382 0x24d47068e190cdd 0x81c4fb4e0b88d6 0x37b4711821d11aa)) (q (w 0x6a432682f9059e 0x8fc11d8e0b1246 0xbf431c866c8353 0x8fc11d864d0352) (w 0x8ee1548a028353 0xb4411f82071525 0x2ea24fbc1a9117e 0x8b44fb823b034a))))) (q (q (q (q (w 0x8fc23582610606 0x2c3447381668477 0x11ac11e840307ba 0x197c53c821d04c2) (w 0x69411f823b11aa 0x11ac11e81a51c3a 0x2e1a11ec23f04c2 0x99409e8a0f070a)) (q (w 0x8fe11d88d504c2 0x25041a38bfb10b1 0x22fc1548a0f0c8e 0x8f411d88d50352) (w 0x388211dc23f122e 0x3854484423d8c92 0x283c46a83711c2e 0x8fe11d88170352))) (q (q (w 0x250448482c91c35 0x24b411f86470c96 0x8ec40b866f047a 0x11ac49a81a9117e) (w 0x8ee02688588353 0x2dfa0d4c1a904b5 0x24d211ec5b90b6a 0x197c46a423f8b42)) (q (w 0x22fc08082fa84b7 0x1d1c1c8833719e6 0x1aac41c87d30376 0x18dc31c837112da) (w 0x178c6ae8a7911aa 0x16e42db861d126a 0x245c29086ad127a 0x1abc491864713da)))) (q (q (q (w 0x4b442c42658cde 0x1aac3e68a2f12a2 0x19b432f88d506e2 0x187449a85e31212) (w 0x1ab449e85b90b6e 0x191c4f689170a42 0x99433786af1246 0x25fc43a86aa84cb)) (q (w 0x148409183711aca 0x8ac2d089ea8807 0x23d43228485002e 0x101c13085bb05ba) (w 0x24d4356893d0c8e 0x19bc35789230c3a 0x98632f85b90b6e 0x261c5a08621171d))) (q (q (w 0x12443b787670d9a 0x1db411e83ab03c6 0x22fc06d85a1125a 0x29e4484847104c2) (w 0x148420188d50cbe 0x24d42f185b50946 0x24f42dc85b70c3a 0x248c13288170d5a)) (q (w 0x245a130c66f0d5e 0x986323826113da 0x29b2132c2b9114d 0x27c424e87d109a6) (w 0x29e408088d50c6e 0x186422189411aba 0x19bc29d82610d66 0x14842da85b70352)))))))))) (q (q (q (q (w 0x101e32689ed122e 0x261c33689f104b5 0x2424270853f0f0a 0x18642218941080e) (w 0x19bc29d82610d66 0x14842da85b70352 0x6a632689ed122e 0x9844a083470475)) (q (w 0x331a0d4c1a9117e 0x2ac383423b841a 0xb446f782ef061a 0x2b840478baf0422) (w 0x1b343878675068e 0x37c43e589650fa6 0x3834132408f86e2 0x1da212dcbaf071e))) (q (q (w 0x18e419b834d0f42 0x197c46a808f117e 0x1ac449e865b126a 0x9844a081a91246) (w 0x22fc12d88f10cde 0x1f2c3a38965011e 0x23541b88df10fa6 0x23c432d865f126a)) (q (w 0x248c33a86b1127a 0x9844a0866f0352 0x9961038ae084b7 0x16dc606859711aa) (w 0x1f14387823f0b72 0xd1c33a8baf047f 0x24f412d8b7d117e 0x25040d489230d62)))) (w 0x203c66f04c2 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,170427993726998),(5,1396163716932083737),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(24,1108007568553951367),(28,999917328669024391),(32,2072791),(38,53330340913183),(60,15089819494550180372486),(68,2072817),(70,17181925620),(71,4612194981814559236149),(72,544759511306622050728527675525),(73,108313439240333),(77,1135039063399170237),(80,990910129816969369),(88,129660319644891343849947155),(90,7342691439533838475398),(94,981902380739747991),(95,1745107),(96,1153054009650970799),(104,14942159953224739758086),(114,163423802254450953630540414980),(138,1396149973036507155),(143,14647012062339038109700),(152,163424406791147737239764647940),(153,6288235297788053268561628361850898),(164,117659959222405),(175,492749102924242514252317917318),(180,2287666511357552099350),(186,66196437058138960729112723),(188,15680241429891399680048),(189,14020088513050473963573),(190,1108003719927685270),(191,68725181423645),(193,262463237744553761983627837444),(197,15385134050509878386741),(198,703187724824897537175839735820),(202,1013430876867518624),(205,122060220833942),(206,125907370188933),(207,18611342099260499994968268333337944110),(212,15771836513),(214,12987070831177568526367),(232,127008022667411),(233,9445818463007295275182),(234,548888),(235,208915598770229),(236,175925887238175),(248,10773348923201055662084),(255,810742502202318980),(256,1026915284316102788),(257,1026919682362613892),(258,1026919682631049348),(265,10847144907794660253702),(266,10847144912193109417990),(273,9076883578784056795311),(274,1040455773837779079),(276,74357461319984127709347974),(277,1035923583082487942),(278,1035927981531652230),(281,1098995421161300116),(282,237502900961340),(283,3434430467545675139617442544597636995849723910),(285,4612149942519012433961),(286,15772459172),(287,115159261174816522738901045),(297,1806001728584532012),(300,1564845),(301,16577814681),(304,2072811),(306,170435509936181),(315,37782695435645196773670965),(318,633901471333153051283839123660),(322,224307217989731),(323,131957302001805),(330,170981440864318),(356,563003285439946777),(357,1441205211233648665),(365,262462330902642123870004674578),(379,103366241058964),(384,1107989974220185750),(388,1499317),(394,216060880781411),(395,104465886920854),(399,4612235510914549547037),(403,1139542110049312935),(405,126035017979635242799349786),(406,9076897063191639670932),(407,8634116682269236576424),(409,122060220833927),(426,307041168527758110209454997532),(428,9335106447525834768546),(430,8633927506343123763357),(431,31240779577655527425639675988981227375052806209540),(434,623995531137832195749401886873),(436,4058720597062372016160),(438,1396172513025081391),(441,175925014814737),(445,1720442134173540383),(446,549495783079452719),(449,1564854),(451,309519165702383328294594666525),(454,18740564052032768300023828),(460,80273342496835),(464,120960709206164),(465,887298196832829572),(466,896305396087570564),(467,950348591616016516),(468,124804368744580),(472,1459221259950268420),(480,1026937276964839556),(484,262474119257666047147430658054),(492,8634116683918504018088),(494,1035945575865442438),(504,73752887527039390570430612),(506,125908377272518),(507,15053020595190753755202),(509,923326993851793540),(511,932334193106534532),(513,495449291163623449),(514,986377388634980484),(515,129203958915173),(516,119860593524899),(523,13758939272),(530,12987016787981436035104),(551,14610325754071686414352),(570,262468981064678267941168398340),(589,120960574849172),(592,77380587588826834210037908),(601,122060220711062),(604,123709488226454),(607,1531276106215890964),(609,126035018123768025208995866),(611,125908377288852),(615,125351238328361),(642,129757741613093),(649,1135030266232471708),(651,1585320400987529245),(661,63473172402018691619650015179443634207),(672,12987449133546267705376),(689,186922681524277),(691,15436906723),(701,129757741613220),(703,3456759802112509794809503356636015011421011972),(712,114362364010649),(716,130857387475110),(718,1031423831812808851),(725,1108020211259728038),(740,13429734148748914294828),(741,13429788191944442740780),(743,1099010815599329485),(744,76171218997788997823201428),(749,1080994217999302828),(750,1135039063399170220),(751,1135037413527748780),(758,15053047628335000698926),(761,131957436235982),(762,131957436039342),(763,131407076245678),(769,106389641590200916993515552),(779,815235655193903188),(781,1441205211233746973),(782,130857387704417),(787,1927607717301207090),(789,1153060608667254972),(820,36875853429412795251048468),(821,139104396026076),(823,256),(824,2271904730338006202848682145497134),(825,7933032305682778628231),(838,1711436585126035516),(839,309521885785468468857410125844),(841,636377653827673173427274530994),(847,11363577188362718978073),(849,11363577188362450542617),(858,1751936540138848260),(859,134698496237605),(860,1769950938648330244),(861,1711436584052031539),(862,15790975927630359339028),(863,126033542186047456325828627),(864,1823994134176776196),(865,1842008532686258180),(866,636377351153428858003856367752),(867,15385147558008749203476),(868,228702579818528),(869,11400650838089163833364),(870,3547445),(871,3186971),(872,19948751844240868136501252),(873,3252489),(874,125908847091925),(875,3350797),(876,1139534415078768836),(877,1751958533056086060),(878,1769972931565568044),(881,2629943),(885,29319919505397767626555414),(886,3514649),(887,3547417),(888,1031445275242299525),(889,3219739),(891,3318043),(892,3350811),(893,17181941975),(894,3547421),(895,3383583),(896,2547999),(897,3547423),(899,51177306242105847302383458256748167174),(901,3252519),(903,3547447),(905,16980517047),(906,14794766178158820032578),(907,14020088513050473570349),(908,14942340130748496445506),(909,1819512527466643500),(910,1842030525603495980),(913,124826092304153396034289690),(915,963862685744357416),(916,1787965337157812228),(918,51177427936563469212387987540404125700),(919,227055459819558),(921,3137847),(923,8634116660276118233255),(924,125908847075538),(925,207993875794555023565875363844),(926,80273342496875),(931,3547457),(932,87971199082632),(933,30225949706249592599789572),(934,262473514794756239832709087236),(935,3285317),(937,3252585),(938,30830486412040401280090116),(939,1878068121400131634),(940,1153054010859307228),(941,14610298737421724516418),(942,1945622115810689074),(943,103366375415941),(944,756685010740740136),(945,277330608654923736974124138512),(946,1441185968370745361),(949,4612100396326377136148),(950,129757741859012),(952,92919471218836),(954,1441184868859117585),(955,1400667318371532822),(957,1026900988382969956),(958,954843394345042004),(959,127005875314838),(961,1134987379439861884),(964,1387176309222187028),(966,1540340480276619286),(967,1080944183911415920),(969,963850593599782998),(970,819735405523927094),(971,3449191),(973,1035908187637710950),(977,684627416702812184),(978,175930249535520),(979,3481969),(980,2531609),(981,1860053722890649650),(982,1008886589873487968),(983,810728206269186100),(984,657604719426961424),(985,3579060207449847095318),(986,118209782243481),(987,69521167673649411661299865),(988,17181761765),(990,1445708812874547232),(991,138548934582325),(995,76171329507116654844412052),(996,125908377272456),(1005,2287666498711490576404),(1006,1085493419378909320),(1010,1108007568822427798),(1011,1099008066820137156),(1022,1040449723704877209),(1027,1126026915805282482),(1028,6752237998240103989380),(1039,1711436585461653557),(1040,4612068853535994019869),(1045,1396163716932059167),(1055,1585320401323090000),(1056,80273342496798),(1061,689133764974657566),(1071,968391031162069127),(1073,990909030104211589),(1075,968374537145360519),(1077,73752924623199418637942916),(1078,1040455772025577641),(1080,1544768760739938326),(1081,37782732275078601778831408),(1082,1724912745834758166),(1083,1031427681311695017),(1085,117110136438931),(1087,10551960978765486694414),(1089,12544348973408069525524),(1091,117112082825364),(1092,1040456870329131143),(1093,66498779207020608142491780),(1095,70730019575680607756501149),(1100,1098977825887781011),(1112,1031423831812767891),(1122,8449559153044570308740),(1123,1080990366486618164),(1134,1396163716932083743),(1136,93700606277005852295995423),(1138,959366238378991749),(1139,1026937276561793160),(1140,9002835366219214913669),(1142,98966516506685),(1143,1387199404939059250),(1145,7859263343234412232836),(1148,60479649480735),(1150,26296424243129542303277076),(1186,1441184869798633501),(1187,12618036870511105556559),(1188,2892057),(1189,846776247090651269),(1190,210015110283326),(1191,1720443783440949279),(1192,1540282755446382614),(1193,210013029818430),(1194,562996686222671901),(1195,28412966809682178847457288),(1196,3383639),(1197,3383607),(1198,18740379517029239962648584),(1199,18740379584583234373206036),(1200,25691703047367352530444310),(1201,1720443783642275871),(1202,3416445),(1203,1589839396126556220),(1204,4612172460519766794272),(1205,37783433323428041827393568),(1206,1139527817807241369),(1207,130857387319462),(1208,10330568524683647590420),(1209,1720442135448969278),(1210,139102516822221),(1211,28412966877236173258014740),(1212,1265563178176757782),(1213,227055459819542),(1214,1544786353395785750),(1215,1540282755446104086),(1216,1396149973036736534),(1217,11437373172956055117855),(1218,1531274456680013844),(1219,3383679),(1220,3137917),(1221,4612109403525766094877),(1222,562997787881627677),(1223,3468235611326772363289),(1224,279245718563225617),(1225,47834460512287),(1226,1040432130579267720),(1227,117112082702469),(1228,11363464594523139842073),(1229,1387137825643929625),(1230,1387154318519672857),(1231,194071185047614),(1232,1098999269787607236),(1233,990909030104211609),(1234,2072801),(1235,123707138736180),(1236,98964368785460),(1237,176478999003198),(1238,34155954856764912213295136),(1239,125908376821907),(1240,819702964561322007),(1241,2892119),(1242,194072191680574),(1243,36876406926330942429200416),(1244,17181942006),(1245,17181884629),(1246,176479804309566),(1247,3121461),(1248,2548021),(1249,3416405),(1250,2892117),(1251,29319919527919614859722784),(1252,68309917077839400690581528),(1253,3514721),(1254,1445708813008863264),(1255,1445708813008764960),(1256,2629941),(1257,945892588104166460805685567520),(1258,127008023134358),(1259,210015110414430),(1260,3449173),(1261,1535756613347213332),(1262,14094852763866106617878),(1263,188574432346206),(1264,3210003715043230998548),(1265,1589803657367797780),(1266,1099002018432434381),(1267,210015110414398),(1268,3579091732649117876256),(1270,1999063),(1271,210014908956727),(1272,210015110283319),(1273,3137857),(1274,562997785398607903),(1276,1445688469291827220),(1277,689132662241525788),(1278,1112523260997050516),(1279,134153036538004),(1280,117111746961556),(1281,175925551824928),(1282,1153054010859290784),(1283,11363577185613537116185),(1284,118210252169369),(1285,6198795141428650868776),(1286,16442687540),(1287,1999031),(1288,12281937972),(1289,9445872508951536042172),(1290,7564052382712339865754),(1291,9297848145814540156980),(1292,8855126288044705611828),(1293,262470492037476332793191841836),(1294,123314344747336099095494722),(1295,11363649242107861958661),(1296,17181868215),(1297,1098981675319402643),(1298,1098995419684708499),(1299,968383332164452484),(1300,1108020212937572502),(1301,14429634695),(1302,1535760461839237140),(1303,3449175),(1304,1153060607526084765),(1305,87971199107207),(1306,309514329740872984489537830943),(1307,1720437186975481918),(1308,1040432131183288470),(1309,1139527817807241364),(1310,1053947328648847525),(1311,3416373),(1312,9445872508949925167261),(1313,2793781),(1314,25692699239112873404039188),(1315,25692699239113973116993556),(1316,1139511323186667668),(1317,495447640218402848),(1318,841892318614237775160523653149),(1319,3514709),(1320,725165861937872926),(1321,11342733448),(1322,210013231210558),(1323,968374535467376775),(1324,210013029646387),(1325,1531270607113969684),(1326,127005405552775),(1327,131407076188334),(1328,210022760693822),(1329,4612194981814290743328),(1330,9445872512251077558460),(1331,14094852755069543628822),(1332,1860038328989499414),(1333,1153045214430232671),(1335,270246217567748128),(1336,1391681012522254396),(1337,1441205210763927581),(1338,270246217769025556),(1339,1711436584387518493),(1340,2015445),(1341,1892565),(1342,1445688469291941908),(1343,169882935853116),(1344,208915598639164),(1345,792359005287492328952507793468),(1346,15237433991081509568534),(1347,6715317451105014849557),(1348,4612235516961863745596),(1349,3121463),(1350,1860055372090761247),(1351,4612100382582146220070),(1352,1391662868097286164),(1354,134156593668311),(1355,14020088513050473963612),(1356,209460992016416),(1357,563000535117430816),(1358,761196308493181061),(1359,247725470517608480),(1360,125909249728676),(1361,1400688211777126460),(1362,1026940575633997924),(1363,1540284404713799750),(1364,1400652473018236948),(1365,1535780805086429254),(1366,1999079),(1367,10201341985),(1368,3137879),(1369,1724930340168548422),(1370,1396146124611698719),(1371,175928370397215),(1372,4501428926438655279142),(1373,210564866080828),(1374,1711498158918287452),(1375,623995533130319274531454812356),(1376,9298240007366002417800),(1377,1387141674270367780),(1378,1878069772278399036),(1379,1135007169977704471),(1380,100617461989524),(1381,9335151505515361181892),(1382,1396149973036736550),(1383,9335106447525364908189),(1384,4501442454832206561312),(1385,3121495),(1386,141304157569121),(1387,3514711),(1388,2287643989510319243286),(1389,1139511323186667653),(1390,563003285574426694),(1391,10404224882845128286229),(1392,170427993727014),(1393,9076883578782177681577),(1394,2072822),(1395,12544222866021097578525),(1396,17181868263),(1397,17181368501),(1398,9076766473646994022553),(1399,1387199398496583700),(1400,100616052613255),(1401,3579091739246321958944),(1402,29319919496391666742583325),(1403,17181884645),(1404,1153045214430625887),(1405,1950076232515371028),(1406,9076622340864785719431),(1407,2287666510258040471572),(1408,37783433305411993916112928),(1409,1544788004811014176),(1410,4612235516959716245536),(1411,4612235516959112167456),(1412,28412966863738020437475350),(1413,1099004218328064164),(1414,1876151),(1415,563012080325025845),(1416,12987016787982039646225),(1417,954855487563407444),(1418,810733700538114069),(1419,3121493),(1420,4949474988139360190908788021829652),(1421,1715922041267961924),(1422,2287666510258040504352),(1423,10330361346455935041553),(1424,14362091615),(1425,563000536660877337),(1426,2213825479221123923988),(1427,1085498366040080493),(1428,12617996332616565071891),(1429,15385147574503101579341),(1430,1531305793096949828),(1431,1098981675453816996),(1432,1441220603456757785),(1433,9335151512112632447140),(1434,1783483730447679532),(1435,37783433354950489835978772),(1436,15385147560759206117436),(1437,8855139778500810186773),(1438,3468379745758382317590),(1439,1098977826827509908),(1440,11363577184513824161817),(1441,3579051186508106293273),(1442,127008962699430),(1443,154485544845344),(1444,1139536614974136484),(1445,2793753),(1446,1135032458745356329),(1447,2810165),(1448,26297272838392927807021076),(1449,1540284404713824326),(1450,1540340480477945941),(1451,1724945734069534770),(1452,26297162157928486757777430),(1453,176480005619772),(1454,27808430166941764950343700),(1455,824251651548455047),(1456,563000534983172128),(1457,10330424401798990340103),(1458,3449113),(1459,1445673074249859080),(1460,10330361346455935025169),(1461,959366238378950809),(1462,3579082729299630407712),(1463,2072807),(1464,945823066384076886365602168876),(1465,9076622340863711936647),(1466,1098995421160382485),(1467,1892533),(1468,1031448573777313925),(1469,1540278906014556182),(1470,2015413),(1472,2015461),(1473,1892581),(1474,37783433282889047305846804),(1475,134702926586006),(1476,37783433282890147018801172),(1477,100061934182454),(1478,4612077878328240087065),(1479,1720442135448969310),(1480,841875397895834087070221615124),(1481,1108003719927357575),(1482,134156593717473),(1483,127008962560166),(1484,117657945956485),(1485,127008694296791),(1486,118210789040275),(1487,954810955395702807),(1488,1107994922022486151),(1489,131957435981998),(1490,33551491928950896100589612),(1491,6752319063033396625460),(1492,91819959591047),(1493,1720443782971187231),(1494,87971467567237),(1495,14020088513050473963580),(1496,210021687746685),(1497,138552827412575),(1498,17181868243),(1499,87971199107205),(1500,1974497),(1501,1724930340168572950),(1502,604171565363247490315808981016),(1503,1108012517094375535),(1504,9445872513900143747260),(1505,1035945576267300947),(1506,562997787881824287),(1507,1108012517093875847),(1508,959382182505652377),(1509,124807187701924),(1510,124806717800596),(1511,968391031027835033),(1512,1153054011731746992),(1513,1013430327111630998),(1514,127008761372838),(1515,7932924198398115102855),(1516,1040432131183132807),(1517,1080963973643952151),(1518,14020088513048594579485),(1519,1135011021691650204),(1520,1108016912255041711),(1521,1013396238090027156),(1522,100616455241791),(1523,131951059410985),(1524,1724912746170286112),(1525,11806425146919502471185),(1526,1107986125593821247),(1527,1724930340168548374),(1528,549486988798189590),(1529,562997787680301078),(1530,954862087519248519),(1531,104465887043719),(1532,12544348966810663952413),(1533,4612077864583539458079),(1534,210015110225951),(1535,1135033560404377661),(1536,1720443782971244575),(1537,104465887043734),(1538,17181630677),(1539,1761493),(1540,1396163716931960863),(1541,1441182120885346333),(1543,1098981675319574661),(1544,36876037950897827520856105),(1545,1080994217999302821),(1546,15384967400829514850324),(1547,123314603042287727034376258),(1548,64079746868077093224218708),(1549,10330320812410021150725),(1550,1441214007192395808),(1551,4612122919274463871008),(1552,436899197338763296),(1553,1396149973036482579),(1554,1585320401255964704),(1555,10330559504839942021139),(1556,29319919527918514005606420),(1557,227806659189820762165157765140),(1558,9003002017000365400221),(1559,1139527817807437981),(1560,1720435537305067551),(1561,3800466176181476450345),(1562,936862535100989575),(1563,11363757329598631878676),(1564,7859209291242790887558),(1565,3791296842547965798877896812522907600360095748),(1566,1720545485649223727),(1567,68916630976864702724112537),(1568,1589822349669490710),(1569,240188780772685948737334542358),(1570,12987070831176964505632),(1571,208924121587772),(1572,1711436585461653564),(1573,114857251049340192068108348),(1574,208915598762076),(1575,208915598639163),(1576,210014908588079),(1577,134705678311574),(1578,72539681652918763341316112),(1579,1098981675453816980),(1580,10330559509787811454981),(1581,168797668150216573936684183442075429158916),(1582,25636462686),(1583,210013029646395),(1584,7748142940296344128765738736795692),(1585,134702322122836),(1586,130857387729111),(1587,1085476375001964680),(1588,117110136406169),(1589,14094897806459651350560),(1590,1819512527466668073),(1591,108312969494662),(1592,117110136447109),(1593,127008023158934),(1594,18135842874288826065534996),(1595,70730204196258027511496836),(1596,2271899778577775274351287710793772),(1597,981902380337037398),(1598,238052656504864),(1599,118211594346631),(1600,210560637960224),(1601,549490835746947104),(1602,4501428926438923567133),(1603,1098994319703179412),(1604,5132053815798301307210009802981533),(1605,436896996302127129),(1606,348491185552484634634873119233963940348066),(1607,138546787393631),(1608,959366237774938265),(1609,125908511531156),(1610,4612122919274463854624),(1611,4612122918172804513823),(1612,14942340134597927993410),(1613,14610298741271156064322),(1614,92919471218838),(1615,1139543210634682525),(1616,12987070831177568526368),(1617,1265564827913945120),(1618,29319919473846178935898120),(1619,9297978721614351212598),(1620,959366236432547868),(1621,1080983771162443888),(1622,270246217769156630),(1623,1720443783642538039),(1624,96768365985945),(1625,118211795656837),(1626,1080990361923133481),(1627,114362498031751),(1628,1026937276561686660),(1629,132504439890055),(1630,122609439654024),(1631,13960265861),(1632,1026937277233332422),(1633,1035927976631779369),(1634,1080990361252044841),(1635,563003283426680870),(1636,9002970490152766840979),(1637,1589821251701587988),(1638,29319919527918515347783700),(1639,1761461),(1640,5192923331759285186911614091829302),(1641,122060220588167),(1642,8523395679379461947524),(1643,4501501003276764282912),(1644,215421516141055859897210675204),(1645,1135042362404110560),(1646,1080981565091790889),(1647,1035945568818085929),(1648,963817602948472855),(1649,1098999269653127325),(1650,131957436063918),(1651,108312164221061),(1652,1441184869127495697),(1653,92917859754023),(1654,210014103625815),(1655,1711436586065690677),(1656,16980558049),(1658,14130768977492731273276),(1659,87971199090833),(1660,99516540985477),(1661,1540353673946349638),(1662,16980385975),(1663,9445872513900143747292),(1664,188573626908734),(1665,604183654621506695799975911572),(1666,1720467425021583400),(1667,968374535937269908),(1668,188574432346174),(1669,74357424264358147099312296),(1670,29319919527919614859411478),(1671,123160269275341),(1672,92365487071272),(1673,1540298698834763798),(1674,29319919505398867809271830),(1675,9335047913923944972316),(1676,9076798001593969991833),(1677,16980558065),(1678,7342560826347343609896),(1679,7785255666367503343748),(1680,1720437186975506463),(1681,968361891083649159),(1682,87971199090823),(1683,9003042540049216602260),(1684,262472003526792244406432153644),(1685,73752887527039391577047172),(1686,562165247648998981496703378317034425663532),(1687,959370086871089300),(1688,6198813158030546354216),(1689,209461126332464),(1690,1544796801508032574),(1691,1585320400987488287),(1692,1108003720128938134),(1693,7859128219301800099880),(1694,130857387728993),(1695,1585320401457225760),(1696,1153054011597529264),(1697,16980517079),(1698,12617964804669589348377),(1699,1441220604396478496),(1700,34714098371530974360876913147404806476809793323014),(1701,132505044287624),(1702,1387141674270367764),(1703,170427993702422),(1704,1098999269653364869),(1705,120960574963845),(1706,9002898420463094104198),(1707,10330415389651731947542),(1708,1261061223655587860),(1709,12986944727638283100185),(1710,1745079),(1711,29319845718424221030547476),(1712,26297272838392927807053849),(1713,1067478470241157318),(1714,1544788004340949014),(1715,127008961847393),(1716,120960574529669),(1717,84628017489329076144701465),(1718,135805055705252),(1719,1013431976714305681),(1720,175925887229977),(1721,208915598639133),(1722,1441185969645789209),(1723,1031427680908943508),(1724,1040457422433755271),(1725,64381498707634834069553192),(1726,135801900679222),(1727,1387155418031472669),(1728,1040449725517054102),(1729,981901280825409620),(1730,92919001432212),(1731,9335178530960543547549),(1732,1441184869798633497),(1733,125908847075476),(1734,1098999269652856979),(1735,125908376780947),(1736,1099005318040944804),(1737,114362498228377),(1738,16375398454),(1739,15369691319),(1740,1157541660789178452),(1741,131957436039345),(1742,131956831281231),(1743,42540427911505465998566319173846450333),(1744,1085494515534733448),(1745,1040435979809603750),(1746,29319808824936074953621524),(1747,73753182891143742128226472),(1748,4612181467719021535264),(1749,252559716987521837668862312452),(1750,981897982155882520),(1751,1053966022494265479),(1752,15237433991081979469849),(1753,76473413523137769741950997),(1754,12876304794493026664514),(1755,999917328065290393),(1756,1468229559052197894),(1757,14094852756718811013142),(1758,1400671166997897238),(1759,28412966877252667945951263),(1760,125908377297060),(1761,122060220588179),(1762,170982246301751),(1763,4949474988139360298996830359486549),(1764,1720443784515035223),(1765,1720435537305329726),(1766,77380587633871626576560285),(1767,1108020214481346726),(1768,9003042556543770403012),(1769,28412966877248818111520788),(1770,1008926177124515936),(1771,262470492037476332790507159556),(1772,7768425352015874300990411751727170),(1773,11363649242107862130708),(1774,96768366002309),(1775,71939720383737310022566057),(1776,28412966877236173660692500),(1777,3468379745756301697044),(1778,1040455773166313607),(1779,120960574496901),(1780,11437373172956055117849),(1781,1540278906819698713),(1783,11437445230550093045801),(1784,1720443784716410942),(1785,1860055373164896318),(1786,1876183),(1787,20771479616327491572077834781940203566),(1788,968361891083747475),(1789,114362498097297),(1790,12617996332615760011289),(1791,1035945575865442455),(1792,1099008066820259877),(1793,846844681832268992830538719254),(1794,462799306899207946952516221462738133770261),(1795,436896996302127135),(1796,436896997308817430),(1799,1842030525804879918),(1800,135802303979684),(1801,169878707732528),(1807,1035945575865442471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695798,get4 s2695798 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695798 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24f420385a7114d 0x6a4491866f0d62 0x6a45c0892c8353 0x163455c41a984b6) (w 0x14846b28e0912fe 0x96e09183710806 0x22fc45381f90479 0x1684047820d125a)) (q (w 0x25cc3e9870f0622 0x96c49186b1127a 0x235448b83710246 0x196c32f865d126a) (w 0x19bc47886750cda 0x6a440b82611282 0x1a2411f88a6847b 0x24f42df85a70cea))) (q (q (w 0xd1c16489230d62 0x192c45f892d1212 0x8f4314864d0c92 0x205c13089410cde) (w 0x135c5d241a98352 0x8fe1688b1c847b 0x126444380fb0a29 0x101e4e6839684c3)) (q (w 0x21d2235cb67072d 0x27c44be848592fe 0x2e3a2dac3710246 0x7a417645b79566) (w 0x16ee6998bae8b73 0x1da66f889f3071d 0x1a923d0c5211bf9 0x1e7240bc5250bd2)))) (q (q (q (w 0x82c39448398db6 0x4843614859966a 0xd043444875822e 0x19d45c748a78cf2) (w 0xd2c15a838e917f 0x23c660b854691ab 0x1be03786d31669 0x380a369c1c11a8d)) (q (w 0x23d6091804b0092 0x242610986dd0e11 0x245e1ba836b0e35 0x1bc2491c4711655) (w 0x25fc41546f1820a 0xbb2496c523025a 0x1b341c78acd0462 0x1b92118c7470e1e))) (q (q (w 0x286a099c133001a 0xf92372c373088e 0x1d921f2c3ab0886 0x38c39447658386) (w 0x24f61a68bdc926b 0x21d436183c70951 0x129421889d69283 0x1e0427849cd8a5a)) (q (w 0x36e425247158e2a 0x171e2e3868893d7 0x1a9a4fbc8751439 0xa43a54a6d86e2) (w 0x10bc014874c9527 0x254425f84a902aa 0x11c424784910822 0x16b42d98cee897f))))) (q (q (q (q (w 0x30364c38c5c96ff 0x33ce1a181ed05e9 0xf8a2e3c34b0b8d 0x1d43c14d3388ca) (w 0x36e607c8a489a8f 0x166a192c3250f55 0xd0c17a4227844e 0x19f41bd4ded83ca)) (q (w 0x10c433d83f686f7 0x317a218c6ab0d52 0x7942bf437986f2 0x1aa22bfc1e905a2) (w 0xec262fc67d0642 0x104427887810e9e 0x13c60e38a048763 0x1d6a2e5c4150b95))) (q (q (w 0x20ca3a7c4eb09b6 0x1eaa3c0c91d0a12 0x1d2a33fcb350cfe 0x1d2e24784910822) (w 0xe3a278c50909e1 0x77418c47ab8686 0x49c0584dfd83be 0x380e09c87828163)) (q (w 0x308a704c63b0aed 0x17640ff4c23824e 0x99e0d482668bb3 0x2b3a362c1a90d89) (w 0x6a41ae4acf8352 0x2afe0d48abe86bb 0x28f213ec1a904f9 0x6a41ac4a3d8352)))) (q (q (q (w 0x560d4801486b3 0x7a00dc1a90035 0x6a4646401f8352 0x223e0d4888e991b) (w 0xcba63bc1a918ed 0x6a46cf432f8352 0xf660d483d89b3f 0x32226d7c1a91b5d)) (q (w 0x6a46ef4c898352 0x6a60d487369bbf 0x4c2192c2d70649 0x1eba39bc1d50156) (w 0x7c3ca4e0b802a 0x7c3c14e0d802a 0x7e432b8d269c2b 0x7c00d8e0a9c2f))) (q (q (w 0x5400f87609c17 0x27f631489fc9c33 0x386e45680db1009 0x38763fd80db1089) (w 0xbb2348c3470d21 0x6c70a4e218c42 0x9ac1c74e15802a 0x1c6a383c2ed0e0e)) (q (w 0x208a711c3390686 0x71c3b84e25869a 0x203c06d88b69c4f 0x3886710868a9c53) (w 0xbf2715c1bd0fad 0x1572716c1df03b6 0x36c460455d88ce 0x3844014e2f9032)))))) (q (q (q (q (q (w 0x204258acb150ff2 0x294440e4e3181b6 0x20740e287d894a3 0x38d604081669c67) (w 0x55a71bc2c70491 0x3dc3d6406580ca 0xb141334e3981d6 0x7e45974e3b8582)) (q (w 0x38c39b4e3d8cae 0x208c6dc88928e6f 0x11343f14db9912a 0x2a1e54388049c7f) (w 0x1e8a693c1f91a4d 0x39063fc80f10206 0x2362261c6770985 0x21c1f44e039c06))) (q (q (w 0x3916017874a9c87 0x391e1a181ed05d9 0x1f5a724c2e51471 0x3862725c1c70396) (w 0x6c7064e198036 0x28e4320886c9c9b 0x21d421483f69c9f 0x3642a38c251a7e)) (q (w 0x39461ce8521029a 0x22ea6d1c21f1b45 0xa5c1094e53946e 0x395e2f386a69cab) (w 0xe3a72cc27505d9 0x8141214e5b98a2 0x2e943554e5d9bba 0x2b3472a86aa9cbf)))) (q (q (q (w 0x398607c8e269cab 0xf9a731cba30b2d 0x33f43c14e658756 0x203a733c139026a) (w 0x2e8a734c83101aa 0x25bc18b8e6b854e 0x25be10f8e4f1472 0x272c4a88e510949)) (q (w 0x2fca727c47115ae 0x104438a4e51823a 0x145c2718cca8823 0x26cc5884ccb88e2) (w 0x1abc6e649b392a2 0x39b60fa8b489b9b 0x165a737c0851c6d 0x2d2c4b845ef8bde))) (q (q (w 0x92a5a5c4710922 0x6c46864e718582 0x8641244e738a46 0x4b47394e758582) (w 0xf961e183e49cef 0x254238ac3ad0e29 0x48c73cc5211aca 0x1bb456b84be9cf7)) (q (w 0x12fe39887351386 0x12b25a4cb4904cd 0xf544734e7d8786 0x21dc5e58b489cff) (w 0x91c125829d06b2 0x2d260fc808710ef 0x3a060d983710fb5 0x3a0e03d80730f05))))) (q (q (q (q (w 0x8b2742c3c107d9 0xbf414e88e700c2 0x18e40438cb1048e 0x3a1e326866d0cb6) (w 0x32e41fc84351d09 0x14e629c85569d0b 0x21da744c6950af1 0x25ca43bc1f914a6)) (q (w 0x1cc41864e8b930e 0x3540d98b4a9d1b 0xc9c15082429697 0x2f3417b861d06b2) (w 0xfe41e083e6864f 0x16641508d9b19ca 0x1dc1108a5d07aa 0xb7c0f982668443))) (q (q (w 0x29761ae82fb05ee 0x147c22283c50dd5 0x40c07887828a3f 0x288c11087ac99cb) (w 0x882747c3611296 0x26a748c65b1a36 0x15f404dc579076a 0x19b45dc86351c22)) (q (w 0x37da749c1f90c9a 0x138c5794df78b82 0xdc40db880f0a42 0x1f5445883371c82) (w 0x7e440287a3177a 0xcdc7408830836f 0x22c417c80c501e2 0x23343d6812305c2)))) (q (q (q (w 0x22c41d14bbd83f2 0x209a693ce2d1a4e 0x390673d879501e2 0x3a0627b8507003d) (w 0x1eba74ace7b1159 0x3a5e0e38bad0e92 0xc4274cc8f502a9 0x2d1c0ab4e9b80a6)) (q (w 0x3a760f78a46968f 0x1cb472dc3751cb5 0x1b3417a8cf303de 0x3a7e3a087cb0ede) (w 0xdc41e187770619 0x305474f4ea185a2 0x10d41ee4e9f8922 0x1662751c3e907da))) (q (q (w 0x17f46774ea58bc2 0x7ec1dd857a9d4f 0x1e4142875c9d53 0x18a431a857c9d57) (w 0x3abe0fd83bb1d5b 0xe92758cbf310a1 0x3846654eb39742 0x2b9c5218d7e9d6b)) (q (w 0xa741164a4385a2 0x2b9e1258247053b 0x286a6dfc36f1b7d 0x20e42e44eb78bca) (w 0x3ae62f287549073 0x19d46e485fb166d 0x1e1c29f84e108e2 0x123c3b389c3130e))))))) (q (q (q (q (q (q (w 0x17ee29084e108e2 0x2cde5408989195d 0x11aa4f5c9eb0a7d 0xacc694446b8576) (w 0x2c944bb836b06ea 0x2d9c1c84ebb8fb6 0x33ee1e18cfa9d7b 0x2d7275fc1ab02a5)) (q (w 0x4e43bd4ec18246 0x2582761c1650e92 0x77412149618356 0xf146eb4ec583b6) (w 0xf0c7524dd7878e 0x10b414d8c609d4b 0x1c0c3e881a30d56 0x2544206877915ae))) (q (q (w 0x148423887b31ce6 0x10361bb81b11842 0xbc43a5802f0921 0x20aa216ca3f1386) (w 0x3b1e2918dbd9b7a 0x3b260e182bb0729 0x1c12763c12d1d8d 0x7c426a816f0d9e)) (q (w 0x49c35f83430672 0xbbc178848f0006 0xb4451f89c3085a 0x123a0b7c4711486) (w 0x270c6bf84910e2a 0xbc1d841f1947e 0x35fc1788491091e 0xc343988a3f1386)))) (q (q (q (w 0x3a721d8c2d108e2 0x21c44a846bf875e 0x70c4e78ec88d9f 0x1584107867e8e0b) (w 0x1e1c1858e4713d6 0x270c38786cd12b2 0x19fe168876f0ece 0x3952382c44d0e09)) (q (w 0x261c5a986ab0b1a 0x1ae4570870912b2 0x1dbc3b381ef0e1e 0xdc42388491148e) (w 0x1c5673c8127025e 0x23c233fc67f091d 0xd0c1c5871d1b4a 0x1044247487188e2))) (q (q (w 0xebc4fb44118922 0x273e2388491091e 0x1e1c50f89f70a85 0x273c3b789c30d9a) (w 0x2a4a4f5c1c101b6 0x3a324fbc121022e 0x14b4294837103e2 0x2d620f8c2d108e2)) (q (w 0x1032521c211078e 0x682206c04d0686 0x1bfe0b8873f0dfe 0xec629483710761) (w 0x26b2523c377146d 0x14bc6f149ad8576 0x305472282f49527 0x1d046f1ca3f1386))))) (q (q (q (q (w 0x382434c4e45872e 0x175e32785d7076a 0x1a8a34cc4d31999 0x1b3c1c587790d9a) (w 0xb4406d8dd312a2 0x1ea46b546cf8246 0x35ae16881b31afe 0x2c420f8c1f10761)) (q (w 0xabc47c4b118386 0xce4360871b0bce 0x3826026812b0686 0x10b469e87cb14c1) (w 0x21c2530c1d51022 0x2b3c6464e5586ea 0x18e40614ae395c6 0x323651088d08187))) (q (q (w 0x283a142c6c30509 0xcdc3c44e9d8c8e 0x1f4434e89cf18d6 0x1a0436689c30f0a) (w 0x1de43b9895915ae 0xf541e68aa71c1a 0x174c4678ae30786 0x191c32d8d9f0b9a)) (q (w 0x148466684d312ee 0x1e26389886908e2 0x1d4450e867f07ed 0x1ae43618729075a) (w 0x148423886bf0e2a 0x39e4093812f06e2 0x1ae637381528cff 0x3afa3a8cdd90861)))) (q (q (q (w 0x2fbc61849cf823a 0x15fa571c521025a 0x4bc521457f83ce 0x2fbe574891e9487) (w 0x1d9c38783250afd 0x276c24743258ede 0x79c14283248aff 0x1dbc36682ef05e2)) (q (w 0xf0c5ac428585a2 0xc962cb8595040e 0x2c7a4edc0511d71 0x7a45034b1f837e) (w 0x281e39884bf147e 0x36f26cfc4670fc5 0x281c1874dbd8a5e 0x1872503c12305a2))) (q (q (w 0x111462d4dd98bc2 0x151c2128c2500ce 0x36423881571a1a 0x25643c287790dde) (w 0x281a612c52112a2 0x2ee44604a0781b6 0x287a706c8b718b7 0x36f2548c0e31522)) (q (w 0x82c5844dbd825a 0xb446de4b09825e 0x3afe2f38a1a9d73 0x1d541f783f30ea1) (w 0x15f203cc0e300f2 0xfce32785770bb2 0x17661dd81fd0af9 0x2bd23a8c64f1665)))))) (q (q (q (q (q (w 0x21c5294af58a46 0x2c2599c7ff14a7 0x123c21682ef030a 0x270c168847101c2) (w 0x616731859a8163 0x26c2503c20d140d 0x14bc42149b18246 0x3b2e2718ccc9cc7)) (q (w 0xbd2766c7a905e9 0x1b3460a8ecf8ae2 0x2b2a768c7790ee6 0x1dc73f43b5876a) (w 0x10c62188aa69597 0x1c6a73fc5d504cd 0xbb4723820918be 0x1c3c36687d115c2))) (q (q (w 0x1e4553877915ae 0x7a454886c10afe 0xb442908b0906e2 0x1e673c812708e2) (w 0x23e455b829b0dfd 0x34636871b0dea 0xce4610812b0d82 0x1340d8840d0686)) (q (w 0x38c75a852106ee 0x261c218400d819e 0xbc4361872512b2 0x49c16884710d7e) (w 0x4ae2908371167a 0x191c14dc6ad15d1 0x36c0e08ccc881b 0x204c2d188108863)))) (q (q (q (w 0x24742d1891e8d7f 0x15fc1688cc28deb 0x1e4468457f83d2 0x1e62d180051266) (w 0x2a941e184531ac5 0x20cc46784fd1866 0x174c26980791252 0x191c243869b0d3a)) (q (w 0x191c0468eb50d5a 0x373441a40798d5a 0x3842d18647123e 0x191c34e84d30afe) (w 0x27046f7408d8d5a 0x15fe16883711afe 0x23449488cf0f02 0x1e433386330d3a))) (q (q (w 0x191c20684710e26 0x168c45d40798d5a 0x103403c808d9172 0x174e026885480f3) (w 0x13442983370b46 0x3ae442a46ff866e 0x2c23c0c5a311a2 0x1cc439a8833147e)) (q (w 0x20445218def09e2 0x247450382d106e2 0x1e04494892b119e 0x11c438980050dfe) (w 0x1e603c86ad081a 0xe44058c9f314b1 0x232278c37114de 0x15e203cc40d00f2))))) (q (q (q (q (w 0x18d45e08da704fe 0x1ab42e6864f0c66 0x1bfe0d98830811b 0x193c356808d0ccd) (w 0x81c752407980f2 0xbbc5a78946811b 0x193e06d847113d6 0x3a7c1d78ed106bd)) (q (w 0xd7e6d2864f0c42 0x22541688ec71085 0x227c44987130c9f 0x2e9203cc0791772) (w 0x1e0635486a506d6 0x24a24e0c5a71239 0x169448f49eb8b4a 0x288446b4a07924a))) (q (q (w 0x2a462d388329487 0x228255bc5a11145 0x330e4548c5f8b42 0x2dbc6d3ccb5125d) (w 0x27aa752c5a71d3f 0x3a7e74f8ea516de 0x388a752c6cd19e5 0x1e474f4ec78d82)) (q (w 0x1e4475289169d3f 0x305c2f285471496 0x10c443a86c1143a 0x45c09084711b4a) (w 0x3952752c1c112ee 0x1e1c165839706d6 0x12443b789c30e8e 0x7042388ea5075e)))) (q (q (q (w 0x22a45b78ab68597 0x15c4095476f9142 0x3a7c3b7412b87de 0x30543a043ef80f2) (w 0x45c72283970736 0x1dbe2388b250242 0x11c41ce8aab0ac5 0x178c69e88129557)) (q (w 0x16944094b258bc2 0x129c48b8d009c8b 0x38c23887370d82 0x148406d81d5019e) (w 0x1ccc570473791f2 0x388c2f382090d56 0x193e586864e9a03 0x28da72ac377108d))) (q (q (w 0x3a966f78e9f8e66 0x37bc3558d67126d 0x49c21687310f96 0xb441b88e791612) (w 0x15a42388b0d11ae 0x5e26b3caab0a42 0x1e7460b878b0b96 0x1c744388da5199a)) (q (w 0x11c41ba838b0db6 0xd0c55585210d0a 0x23e442341798672 0x172e4688d3d0bc2) (w 0x359c58682b90b4a 0x1c7450e848e8f17 0xce410482850bca 0x2b8462e86ab0686)))))))) (q (q (q (q (q (q (q (w 0x1d0439887cb071e 0x2c247528127085a 0x1e2c16883711cf2 0x15a42388d670572) (w 0x12423c5caab0a42 0x1b9c3b3815913ee 0x2bfa3cec97708e2 0x261c6968a590686)) (q (w 0xe2475b817890e3 0xdd41b58aab0686 0x1e1c38e88f082f3 0x5e43b78de3056a) (w 0x1e74438836b06ea 0x25dc26f8121022e 0x11c40e084311b4a 0x193a0bccaab0a42))) (q (q (w 0x8c1f943898f16 0x1594248874b0756 0x3a94093891f050a 0xb441b88b3d1612) (w 0x15a42388b0d119a 0x1d2e49088e3113e 0x37bc1a282850821 0x10b43a08731071e)) (q (w 0xdc41d88127025e 0x14a458688cd05a2 0x248415c874b0a5a 0xe24492889f11c6) (w 0x1abc2b4868508e2 0x24ec006885a850b 0x3606d81d51152 0x1b0471185e70e6d)))) (q (q (q (w 0x36c0ea80cf01c6 0x38c3608d010686 0x148406d81d5019e 0x2c242e543898572) (w 0xec615c85210b4a 0x16cc2d88b5718b9 0x11c417583b10712 0x28dc4ed42eb8a42)) (q (w 0x261c55389510d56 0xbac1c7873f12b2 0x75406780e308e2 0x2c3415c852101b6) (w 0xddc1b8884685d7 0x343278b0d05d6 0x3ae4428400d850a 0x1abc0068b0d119a))) (q (q (w 0x3603c83ef0cde 0x22ea142c06702ad 0x169410a42eb8b4a 0x1c3448b82710472) (w 0xe541cb86c106ea 0x1d143888121029e 0x322c06580d9184a 0xae434281c11c9e)) (q (w 0x2dbc175414f8a42 0x283c45642159182 0x3410a88928473 0xb4c50d400d80f2) (w 0x8560e3855e80f3 0x1eca138c2af1c45 0x1b9a175c1b11c12 0x70c4f443899b62))))) (q (q (q (q (w 0x7960f282ec8763 0xbba058c0b115fd 0xfbe16883711c26 0x35ba208c65d19e1) (w 0x191c6e6442d8396 0x176632b85d88b97 0x11d2111c6630445 0x7540984475873e)) (q (w 0x3960ea80e48263 0x3a4a327c39d0ea9 0x38b452e470d934a 0x1cde0d887b28e23) (w 0xf221cdc39b0e99 0x195c69343c9873a 0x1d362d68df68e97 0x25823aac39d1bad))) (q (q (w 0x31745b8476f8236 0x1e7623a8c3a8f17 0x1ece32983611445 0x143c17d86430939) (w 0x194e1b081070ca6 0x21c632386af15d1 0x23c61b080f913f9 0x24924b0c5a51031)) (q (w 0x1a6450949db8b4a 0x235a34cc3610d5a 0x11c434c89e98b4a 0x14840e085a3119e) (w 0x1a6476588268d33 0x2dbc46884710382 0x7140b346998a42 0x209c0dd8eca93ef)))) (q (q (q (w 0x1a644028b7d11e2 0x233a34cc4710a42 0x26944664a138b46 0x3a6c1e446998d32) (w 0xeb4373852912b6 0x2d2c4b88dd3085e 0x48c1b881b31ac2 0x2a4c438885094b3)) (q (w 0x297634c81231cf2 0x1bd2584c5a31239 0x20d259ec1231cf2 0x2d2e499892914b2) (w 0x2544535c1a514d5 0x1cd43768ad712e2 0x142442a820d0622 0x2dc6549812306e2))) (q (q (w 0x6cc28c855d0fad 0x25c44a881a5037a 0xc4439a86ed15ae 0x1abc5b88b4b041a) (w 0x15760918371167a 0x248410684bf0621 0x48c73c8371123e 0x29742ae89a50ad2)) (q (w 0x20622aec699000a 0x332c41a47d78b4e 0x332c41d4971923e 0x23c44ed85a514bb) (w 0x264c42a896116fa 0x2dbc044866f0d5e 0x3474e855d0d32 0x1a665dc889e8abb)))))) (q (q (q (q (q (w 0x227a4b0ca931085 0x22546dc8cfd1996 0x2cf64c9884293b7 0x15744b0880113b6) (w 0x38622aec00d05d2 0x188411b496188b2 0x1b344c381590d4a 0x151c3c887850dde)) (q (w 0xaec15a86050c02 0x48408b81790596 0x5e629081c112ee 0x1a7431586831cfd) (w 0x1a047264237959e 0x18ae34e8a410597 0x11c421884df06bd 0x14840e089770242))) (q (q (w 0x33fc2eb82ca86bf 0x18ac19b835f119e 0x323411b82c10182 0x5e446b86ad0f12) (w 0x704218882709a6 0x191c23885211d6a 0x3064698869000a 0x2aac549817910b5)) (q (w 0x21473241798e26 0xf0c4e187f30922 0x16dc3e58443089a 0x24cc62e893b136e) (w 0x5e429084710b66 0x25dc389811112de 0x30629081c10182 0x3060608e9d1199)))) (q (q (q (w 0x99c35582e317d9 0x151c16182bf0bfe 0x2143c287d10492 0x25443f0895915ae) (w 0x87c4b781111366 0x5e6460852110ca 0x1484690811d1775 0x23040bc88bb108a)) (q (w 0x22b40e087130cbe 0x3064d280c1116e 0xf0c3e68a2f16a5 0x2a9c1f28d36857f) (w 0x270c51789cb0922 0x34843e587cd0fa2 0x1ab446888d7108e 0x20143378b6f010e))) (q (q (w 0x30606084711d3a 0x304161ca0f1199 0x3062ae8647134a 0x1c3c2d985b10eb9) (w 0xb443678de903e2 0xc0c002837108e2 0x2a4c42281231cf2 0x4ac38a41f18d0a)) (q (w 0x148418180050cfe 0x204a095ce79025e 0x29845668aa70b12 0x4ac0b787310ee6) (w 0xdc41178471102a 0xb446de8303000a 0x39e4093812f0a42 0x38cc382885a8257))))) (q (q (q (q (w 0x4ac3378c9d0d5a 0x148473c8eb50222 0x4ae1688dbd06e2 0x4ac33786af10a1) (w 0x3040f882d11b7a 0x38cc64e412b8aba 0x129c28b8b110222 0x1f343e88a2f1396)) (q (w 0x230446386ab15c6 0x26a45b780890a42 0xdc40f8812b1006 0x157423886850182) (w 0x1ecc11081448183 0xd8471e896f15b6 0x44468684e31076 0x121c20688d712de))) (q (q (w 0x3332095c4710946 0x1c4c68d863319a2 0x5be29084710d5a 0x19142ed83fd0179) (w 0xa7c26986831912 0x92418e8ccd147a 0x159c03b821d17ee 0x2cbc71e878f03e6)) (q (w 0x121c56d83610f66 0x223432384710946 0x20ea05ec2dd0cbe 0x4ac46b80bd1d96) (w 0x2f60b7852108e2 0x1f442a385ff0d55 0x25444ac8ad70f0a 0x25bc18c811106ce)))) (q (q (q (w 0x4ae29082dd043e 0x1e5403b88770441 0x7c61b087b31296 0x4ac0f88ccb104d) (w 0x5be0b784870cb6 0x1dc03f8e410e95 0x333446784e310ee 0x5bc74e88d10b42)) (q (w 0x14840a58471017a 0x269432382c30382 0x5be5078804817b 0x168446b42c38c8e) (w 0x2d2432f8d95119e 0xb0c0448a530cda 0x157406080bd0c8e 0x29647478830817b))) (q (q (w 0x121c48e85a1123e 0x48c73c89251242 0x1dc03f8bbc8587 0x269404482c310ee) (w 0x48c73c83030c8e 0x19b44788a5c8587 0xb2e32380891032 0x6de03b807f036d)) (q (w 0x1ecc4a582210f45 0x332c40987f906c2 0x17e424388110b42 0x32e415f8a368443) (w 0x3a1c47881f712e2 0x8845b7866d010e 0x148429d8647090e 0x21404381b68443))))))) (q (q (q (q (q (q (w 0x191c165822110ee 0x168448e41b78a76 0x247c4928b490443 0x19bc357887d101e) (w 0xb0c0db8aad0112 0x30405e830306e2 0x291a05ec55d0c8e 0x260c39980c18a5e)) (q (w 0x99412441b786e2 0x17942f1864e84cb 0x2c60588390857f 0x20a441b8c251045) (w 0x292434280d51076 0x138c68642c3818a 0x11c416187f90a42 0x1fe2161c0c51492))) (q (q (w 0xb0c165c1bb0382 0x346c52481111cd2 0x2f4062865f065a 0x39e2161c00d0c8e) (w 0x14726835f99b2 0x209a1f2c0d501b2 0x35406c800506be 0x22540a788d686bf)) (q (w 0x53e73d800511a6 0x10c640289930ff5 0xfb22aec9c1113d 0x17541008035007e) (w 0x114c5e0869b05fe 0x199c1f286330c72 0x3143568c9f1462 0xba41af83610c8e)))) (q (q (q (w 0x2d1a0a7c431029e 0x21421afc06d037a 0xb0c0a788cd1326 0x3452006c0bd001a) (w 0x53e23884a31642 0xb0e44a89e911a1 0x6945f385851495 0x58c0b08c330106)) (q (w 0x39e44c9811110aa 0xb0c59e83710a42 0xb0e0448b6f018a 0x2dbc1618a07113d) (w 0x3a7400680bd0112 0x11343de8ec8801b 0x1ccc18842c38386 0x364d2800c87cb))) (q (q (w 0x10c645680e1104d 0x175645d80e11069 0x2fc22ebc5e71495 0x23d40ab411d823a) (w 0x1d0c4ad895916ca 0xa541b645db8e7e 0x22ea14ac3710bd6 0x1684409436d8b42)) (q (w 0x193e06d8e948c57 0x292a098c3c70261 0xbac1bb86050bfe 0x36fc70d87131c5e) (w 0x205440180cf01c6 0x38742918aaf03aa 0x394a175c0bd1c52 0xddc0bc8e2f0fa2))))) (q (q (q (q (w 0x193c32f87131c9e 0x38a470e8523155e 0xbac06d88bd001a 0x264c4224179817a) (w 0x2f406d8a211c36 0xbae32381790d5e 0x386c4018eb91c39 0x5e435782eb1442)) (q (w 0x29420bcc0bd0c8e 0x53a175ceb91cf2 0x10c446b81c51c7e 0x1ab407082eb119a) (w 0x191c336865f0cde 0x58c0888771034a 0x2f4062800d010e 0x34d4253414f82f2))) (q (q (w 0x2304456852106e2 0x4440a788b71176 0x2dbc356865f02c6 0x11c4337866d010e) (w 0x5e432380bd018a 0x2d5c353414f801a 0x5e62d985af0b62 0x2cea0a7c9a5029d)) (q (w 0x31446b88191492 0x4ac04287f085d7 0x2abc1248b11146e 0xd9c14f87850fa2) (w 0x129c18c895915ae 0x39a408882170a42 0xb74524832d06b2 0x38b4238865f18ae)))) (q (q (q (w 0x53c05e80c50c8e 0x1684467412b801a 0xbdc46881f906b3 0x4ac543836103e2) (w 0x314243808905d6 0x4ae006814f017a 0x7c640c8e7b1249 0x261c09782bf0d55)) (q (w 0x138c3c28d0d16da 0x1fe406f85170376 0xdc423880a90f66 0x1e8a06fce7b0a42) (w 0x7dc06f81f91d22 0x121c73d8813064e 0x2f406286471c5a 0x3a3a06fc00d029e))) (q (q (w 0x39a448f83611aee 0x2f4062848701be 0x340a781f10c8e 0x204206fc12b0112) (w 0xe8a15fc91d1cf6 0x22c443b83bb00ee 0x168415f42eb9c2e 0x2240f880df05d6)) (q (w 0x2f406286471c5a 0x37e095800d029e 0x7dc7428dff1971 0x2d2450881631d0e) (w 0xba43428b6f010e 0x121c25186471c5a 0x53c05e80c5001a 0x1c72006c9a501be)))))) (q (q (q (q (q (w 0x3b1a05ec2b5055e 0x3e438840df81c6 0x7c00a83a88257 0x18b434e414f8036) (w 0x4b442241f18c76 0xbae0888008857f 0x2d22193c0871031 0x1ab44dd443194a6)) (q (w 0x17fe4bc81528a2f 0x1c6a327cc6b0f15 0x17fa2ebc9170bae 0x1cb22ffc479022e) (w 0x19fe67982f503de 0xe42340c5a71171 0x21c4480469d922e 0x1b3e35789ba8d4b))) (q (q (w 0x1c1627c850b1c31 0x1c56079847f1475 0x126a396c94902a5 0xefc5bc874b8076) (w 0x1ece4e985468f13 0x245c1c882710729 0x1ef64ef84a484e3 0x232214fc29f04cd)) (q (w 0x1fce74e800d14f6 0x245a414c3770161 0xe944364877856a 0xd2438d48b18752) (w 0x21dc1cb48f18676 0x93471148778722 0xfb2138c27110ee 0x2344ee48f588ce)))) (q (q (q (w 0x2142046c7a1150a 0x1e860918d59139e 0xd0c17a826b072d 0x1fcc43887a084d7) (w 0x1b9c4ad80088f43 0x1e863f981230f42 0x48c4ac89870119 0x3564373808d8a42)) (q (w 0x22cc32d86cf116e 0x343f981230f42 0x3453c89008f43 0x20ae41587fa9293) (w 0xad61a182b507dd 0x196c00686cf1015 0x287c5a78aa68d9f 0xa5c2cc8dab0786))) (q (q (w 0x2b84611812f040e 0xc0c00285810012 0x16662f0837105a2 0x34405865115d1) (w 0x49c360494b8f42 0x2b5c50f8dbb025e 0x16643988735147e 0x2c9415a871b1022)) (q (w 0x254c355867d0bce 0x2054181800513de 0x8bc1b8852105a2 0x1f4c387882a824f) (w 0x206440782d1024e 0xae470387fa824f 0x1ab440c81271002 0x1b3c40788031296))))) (q (q (q (q (w 0xe8a093c7a10fe6 0xef4204801b003e 0xe7c25242b5877e 0x11bc51d439d873a) (w 0xa160908284873f 0x12821dfc52f1089 0x180a250c6af0f72 0x14842018c8b0382)) (q (w 0x35943998a668b33 0x179e29083710012 0x179c53d800d0d49 0x1282352c7f30246) (w 0x2842250c6470536 0x1e142cc46cf8d0a 0x22dc36788ad011a 0x31400688b30942))) (q (q (w 0xe441b58c6c811b 0xa6c46044a1872e 0x1a940938647011a 0x1ad436f80e6811b) (w 0x29ec40540e783aa 0x236046800d024f 0xa6e15c82bb0fbd 0x17b22ccc1351c91)) (q (w 0x384c2dc45ed8e3a 0x18dc31c8c3e8d4b 0xedc3f384c68d6b 0x1262367c6510b9a) (w 0x1b7e32884f908fa 0x353239ac0ef0f1d 0xe7a3d0c1530f52 0x34c63a439f818a)))) (q (q (q (w 0x1ea61688123036a 0x28fc4ac897f05dd 0x1fce0a986e90dce 0x20ae4ad89591259) (w 0x263a496c345104d 0x35f2056c2d9015a 0x3b340ac494b8cbe 0x1ae654286b892a7)) (q (w 0x37a24b7c0b30215 0x10241d349719552 0xdbc1c489ce92ef 0x25e627385488713) (w 0x299a4c1c2ab0729 0xdfc096897d090a 0x25f61ba8982890b 0x20760d881bb1039))) (q (q (w 0x25e2242c52f0909 0x36d427944498892 0x25e60358c1a89e7 0x1ece4c389590f65) (w 0x260e1a482b1072d 0x129425380510791 0x150c26c8c16931f 0xe0435549a98a8e)) (q (w 0x1cd607f87348703 0xed24d9c3b70b21 0x48c6ab43b58c7e 0x35c06486c2936f) (w 0x273e1db83e69383 0x25d2046c08d1025 0x10d41ee801b076a 0x21c4d986df07d2))))))))) (q (q (q (q (q (q (q (q (w 0x12721dac3b70ca2 0xe9a4bac47f01ea 0x78455049b3802a 0x1641f149d383b6) (w 0x3242ff49db87da 0x114c22e801493bf 0x11e623c8b28943f 0xbfa518c1c91add)) (q (w 0x91251dc6a11826 0x6ec58e42458542 0x48c2f34a41868a 0xaf436d871e9493) (w 0x19c1e389568db7 0x1a5c24e40678242 0x4045be863713fa 0x3594689471f8ca2))) (q (q (w 0x96e290812304b6 0xd141cb89d10b71 0xdc411f49578376 0x27461b88894847f) (w 0x190c6c3841f1475 0xd84617849b0c7a 0xd86328850f020e 0x7bc36e833905d9)) (q (w 0x391c1098dab0e12 0x2b34611830d025e 0x18f6168870f0d9a 0x283a328c3471609) (w 0x12c2384c6651452 0x33bc45e4a2988f6 0x1aac3e5896516fa 0x19942d785b30b5a)))) (q (q (q (w 0x3a7449f8a0906ce 0x28ee3178a0e9413 0x19945048519096a 0x12c2504c8d3027a) (w 0xd1c45e4a518c5e 0x2c1252cc3370ebe 0x16b452c83770356 0x297642b893f0b66)) (q (w 0x297439e8a3b0061 0x282440a8dc30cca 0x199467888d3122a 0x26e251dc91511a6) (w 0x19424dcc6af0cca 0x1cf2328c1ab06ee 0xb743268a2310ce 0xd3452c88bd106e))) (q (q (w 0x25946b88cef066e 0x1f4c3e588a50e8e 0xddc52586ab0572 0x16b4358893b0356) (w 0x24fc33785af0b66 0x146442b88151372 0x234c48a8a091476 0x219e60687ba906f)) (q (w 0x26e61648c07120d 0x19944dc8ae5127d 0x28ee06d81529373 0x248418489b91179) (w 0x24545048815106e 0x18d4336483791a6 0xb5c3a686889373 0x6ec2748b609413))))) (q (q (q (q (w 0x82442c4a59869a 0x1d3c26e80e68413 0x39e0ea87290eb6 0x137649386b11285) (w 0x261c3e28ea70d4d 0xbbc1f787250d9a 0x255a42cc67505a2 0x14f454049578572)) (q (w 0x1b344c387c513e2 0x18c45074a5d8e4a 0x2ff44c48c4a94c3 0x18d455f4a678d0a) (w 0xb546f14a858c52 0x3445a4a878c4a 0x18a42d54a939166 0x14d41e584b08b57))) (q (q (w 0x370c65f83a6954f 0x11441e58aa719a6 0x34ca554c5350cca 0x5465583a318ee) (w 0x2bb2555c01b003e 0x346c14acd8cca 0x18a45284adb98f6 0x2b8e0a189d494a3)) (q (w 0x14da576c00f0285 0x132625984b70992 0x2c460a0813f0745 0x960ab802502a5) (w 0x2c961a5833d1a51 0x2d9408a80250d85 0x1b0e39f874312b6 0x12443f87011811)))) (q (q (q (w 0x55c0d6873b008a 0x1b9c3c280ad004a 0x48c291882b0712 0x2b604187e0808b) (w 0xe260b380830fb1 0x2de20f2c35103c9 0xfda380c1fd179a 0xa423a482b89ae)) (q (w 0x56424a848f008e 0xabc3b1447582a6 0xe9c25842ad855a 0x19d42dd4763874a) (w 0x3446445bb86e2 0x27ec17d487f9196 0x2ca61748337069a 0x2c4a59dc3450099))) (q (q (w 0x240c5f08ba310da 0x18b431886490c3a 0x2c4e2fc865f141e 0x299c44d87fd11fd) (w 0x213448183470b4e 0x240467e890d1706 0x1ff618488b31626 0x299e1a3804d1099)) (q (w 0x24341848b139166 0x242c5dc8901081a 0xd1c02647fd8ffa 0x2c4c389890c967b) (w 0x2c4e1848bb91202 0x240a5a3c347071d 0x2d2e5868b498b42 0x1ff44828b131216)))))) (q (q (q (q (q (w 0x2c4e15c87688ffb 0x36520a2c0b30289 0x6f43ba4b578606 0x2dc62d089048eeb) (w 0x22c24b8c2d112e1 0x87c1238b5f00f6 0x7842cd4b5f8b32 0x21e433083d103ba)) (q (w 0x21ae324886a977b 0xd1c2dc8a5d1639 0x29761b882d103d2 0x2fb644685e30f35) (w 0x77c12b864d06c9 0x22121b2c26303b6 0x1d825f8c5e3177a 0x2ee4529887d14ba))) (q (q (w 0x1e543bd8bf10f1e 0x4c00e87b51bea 0x2fb25f8c4a30032 0x4c00e8b6f1a36) (w 0x2fc43d74bed8032 0x745f6889106ca 0x2fb632e80190026 0x16e41548ec510c1)) (q (w 0x1f4c3a386cd071e 0xdc416883470d4e 0xd943ca877b0f5e 0x1a145f687b51bea) (w 0x64009801d0cea 0x1ed457288908f6b 0x20416647b58cba 0x6412b824315ce)))) (q (q (q (w 0x2fb612e81dd03b6 0x37f25f8c5a30ef5 0x743ca865f070a 0x98c12e80190026) (w 0x1d8452e889084c7 0x2ee452986ad10fa 0x64009801d0cde 0xd94006861694a7)) (q (w 0x640ef864d05fa 0xd963da887903b6 0xd943d78a5304c5 0x185e00e80130032) (w 0x196c2cb860915d1 0x19240ed857903ba 0x844383460983c2 0x1b345708c231bde))) (q (q (w 0x1a243e287470e1e 0x98c1b8867505a2 0x22441a386090f36 0x19242bc85bd0b9a) (w 0x7840ed86171102 0x1ebc3da887910de 0x74009801906ca 0xc0c2c08bec86cb)) (q (w 0x1d82131c36504c6 0x4c00c82630b4a 0x1ffc1b2888d003a 0x7840ee818484c7) (w 0x98c442865b04ba 0x2a02131c7ff06ca 0x38c099436591da 0x24d2304c2d1019e))))) (q (q (q (q (w 0x16843bd4617819e 0x7840ed8b0a8e0f 0x1cfa2eec5790bba 0x95c2ee47b59be6) (w 0x78632481e103b6 0x91c76280850599 0x1ffe12d87948bbb 0x7740ed82570bb9)) (q (w 0x7820edc5f904ba 0x169c442888116de 0x740ed87610b4a 0x76e2fc80190026) (w 0x126a0eecb4f1a89 0x6f41cb41e18a06 0x6f45b442578576 0x21be32e84b08bbb))) (q (q (w 0x167e103859f0f35 0xe8c1d2846707c5 0x21040d787b103b6 0xe9c1d284b690f3) (w 0x36b4425865d03b6 0x21e46ea81c10362 0x76c1fd83ff080a 0x2141f448798946)) (q (w 0xb441a381689103 0x14ec29b8762910b 0x19740ed83ff080a 0x292c5df879a926b) (w 0xe941d482b914c6 0x5ec3d74a5383b6 0x19b4324864d0ef6 0x1e6c52387cb12ca)))) (q (q (q (w 0x19d452987611162 0x21bc28c84110f06 0x21041bb89351baa 0xfec1ff83a5080a) (w 0x197443c81db074e 0x28dc2f0859e82f7 0xe941d48a4b0e5e 0xe5439f898703b6)) (q (w 0x14643b1459f86e2 0x76c15c859f0e5f 0x5ec3ca865d10f2 0x19740ed872e90df) (w 0xaec44087b08e5f 0x21bc3b0872f0b3e 0xe8c32e817b0f2a 0x5ee43c81db074a))) (q (q (w 0x166c2ca82a50be9 0x1cbe32c84988b3f 0x2a94437c649157d 0x10141d485f90b4e) (w 0x76c1fd83ff0746 0x140c24c48798d0a 0x169c3bd48818c96 0x1e0c36c8ada9163)) (q (w 0x5ec1d383a310f2 0x76c20283fb07fe 0x2b6c43788b08db3 0x5ec1d183a90bf2) (w 0x76c20283fb07fe 0x197c3498a209163 0xea416782d10f2a 0x255c1f98aa4859f))))))) (q (q (q (q (q (q (w 0x1e0c2878021059e 0x22c4325849910f2 0xba41d383a30752 0xffc36c8dd5045e) (w 0x860ed840507f6 0xe8c167c64b0931 0x11b21f9c1db074e 0x1a4e1f183e9010a)) (q (w 0xffc1d283a30bf2 0x843b081db07f6 0x140c721810a8db3 0xe941d1849f0db2) (w 0x843b082e9074e 0xfce0ed864b07e6 0xd1c12b81bd16cd 0x2143d187b101b6))) (q (q (w 0x1e0c1f48063010e 0x1d841f9877d15b6 0x5ec1d283a30042 0x76c1fd83ff080a) (w 0x1e6c38687068043 0xe8c2fc8aad0d26 0x76c1fd83ff074a 0x8601087af0c9a)) (q (w 0x16943cd865b0b3d 0xea42fc80210ec2 0x860ed83ff074a 0x2bf2130c64b04c1) (w 0xc21f9c6310c52 0x14cc01846938a6a 0x1c1e0d789f48db3 0x2afa43cc1ab13e9)))) (q (q (q (w 0x3fc24f48b19ba2 0x3b407e879281ff 0x4d409c879281db 0x24d60808d2e81fb) (w 0x255e039807b0f25 0x28fc6bf80e114b5 0x37a439d4a479386 0x294e18180051846)) (q (w 0x77623881dd0d45 0x2e1252ec3cd1981 0x1b2c17986210c4a 0x259435d85b88d97) (w 0x259471045b9947e 0x1c7c33746bb947e 0x9e414181d28e3f 0x192c4ff41d384aa))) (q (q (w 0x35441db820284f3 0xfc3a549ff8932 0x298e1db88c48e97 0x1d2c101864b13fe) (w 0x27fe53184c68407 0x2d1a531c3471639 0x11ec4434abf8572 0x165422084b095b7)) (q (w 0x177c6a04afd8cc2 0x2c7632c8cc89617 0x2ee05980bb0325 0xf220c9c47f1639) (w 0x19415e4b1d885e 0x1b7436087210242 0xe5c1c8828d0e36 0x2d3e2818d8a80cb))))) (q (q (q (q (w 0x155a5b3c5330fc9 0x364222bc4570d62 0x2e4c5734b698c92 0xee407f4b85848e) (w 0x2efe27d849c81ff 0xedc263863f0af9 0x78607d81e097db 0x2b02606c5030ab1)) (q (w 0xeec75483ed08b6 0x25d632c89749827 0xb440d980d315fd 0x27c421986a69837) (w 0x334027898701ce 0x5a4277873f0056 0x2d841c88a6315fe 0x306c33a82d114de))) (q (q (w 0x24c2015c34d06e2 0x2ee44a14c258b42 0x6dc42e4c2f934a 0x26945568939185e) (w 0x30bc4f6891a985f 0xdc4794c2f934a 0x7846928167093a 0x2362479c1c70a06)) (q (w 0x26946178c33941e 0x30ee2a9866e985f 0x19b431b849d0ee2 0x121c4d28c2f142e) (w 0x30be2d28938942f 0x14ec33784dd0cb6 0x29e44d28a171156 0x30fe09b84b6942f)))) (q (q (q (w 0x10061fc84010a29 0x5263ac5211929 0x297263bcc770796 0x16542cf83f90872) (w 0xda43028a4a98f7 0x32360208a929913 0x131421b84191c15 0x32562d088b8898b)) (q (w 0x134c27489fb0939 0x2ff44224c9f890e 0x33261b887689957 0x2a4a668c7331811) (w 0x1bee46186fb142e 0x19244f283b710dd 0x12b2549c6370c6a 0x160c3ab8307077e))) (q (q (w 0x1f3451787cb0cea 0x1abc46183711be2 0x1d32183c6b11182 0x7d430382670512) (w 0x15e408782bb02ee 0x1d243f084bb09a2 0x119c7058ac10ee2 0x15342aa855108a2)) (q (w 0xf141f584170886 0x188c16b858f0786 0x178c45788650626 0x21c15f87cf0f4e) (w 0x1f343cb85a51126 0xdc46f887d30e1e 0xc1a0bbc8c11186 0x22cc23881770b12)))))) (q (q (q (q (q (w 0x197445a8eaf1526 0x19b431986350c6e 0x230432485a51126 0x8e433786af0d62) (w 0x141c04841778c92 0x2e0c45d409187fa 0x7d6340817782ee 0x6940d38a9d1049)) (q (w 0x2114456836f0726 0x8e665588b5027a 0x1f8401d81cb02cd 0x1ec15482bb0496) (w 0x1d1c4c38238857f 0x16fc34487c50f76 0x2a7211cc2bf0cea 0x224c11c88ed038e))) (q (q (w 0x28340bb88b903ea 0x2fea11ccc5b155a 0x23b445a82bf8576 0x71c25a87e1108a) (w 0x2edc0d2854f0396 0x2834317865b0cde 0x2ee44608239155a 0x1ac42d088c08473)) (q (w 0x22ec0bb88b90cde 0x2a6a11cc239060f 0x2a6a189c8ed034e 0x262454b43bf86ee) (w 0x19ba2c1c675129e 0xddc18946078a96 0x2812189c825108a 0x71c30386238d62)))) (q (q (q (w 0x261c28c89ee8c0f 0x181c4608a970f76 0x5dc45c86750626 0x295c4c288b48d03) (w 0x31407589fb0f5e 0x22b45d38be302ca 0x2a5c3e089d90d02 0x6040e386071182)) (q (w 0x5dc45c82390626 0x2bc43d743138cea 0x2e9c0e38be301d6 0x2532303c239115a) (w 0x1ebc4c38ba917ca 0x5845d780ef0f76 0x22cc4dd854f11da 0x2e9c303882509da))) (q (q (w 0x146411c88ad0cbe 0x5dc45c83130cea 0x27c44768cf48627 0x5dc45c86078cea) (w 0x3a5a189c3130a32 0x168445d80871112 0x22e418981f51126 0xadc38341f582ee)) (q (w 0x7d60fa8c5a8627 0x230c50686af0df5 0x4dc3d741f583ea 0x33541b646818276) (w 0x39f21b6c8650d02 0x18b4459859f08e2 0x196c5568a7b08a2 0x28bc0e384d30ab2))))) (q (q (q (q (w 0x14bc3e686070b06 0x2e9c45688451756 0x230c1b688b50222 0x19bc35888c10d5e) (w 0x5dc45c823903ea 0x3ac5f14583860e 0x20944c688448d03 0x31ec1ea87af0d02)) (q (w 0x2ab453d862d1166 0x230c1b688b50b06 0x19bc35888c10d5e 0x5dc45c823903ea) (w 0x32320bbc3070cb6 0x224a0fac8c3090e 0x22cc53d88bb0b4a 0x230c04488c103ea))) (q (q (w 0xc1e60388b28473 0x224461436d83ea 0x200c1da8c948b07 0x160c46088c70806) (w 0x29ec45d89a7116e 0x2844456836d116a 0x230c0fa88b30472 0x8e6007810a83eb)) (q (w 0x382a1b6c3711159 0x192c23d89e5154e 0xcdc05d43b58cba 0x1cfc6b884210042) (w 0x21141f18cbf00ee 0x153c20b897b0c0e 0x382c08885190a9a 0x2a9c4ea84b1115a)))) (q (q (q (w 0x18b431f866716ae 0x200c2fc856918f6 0x160432e81f502ee 0x2ee5cd83b507a2) (w 0x2ee05d8df51171 0xf642b28aa90b3d 0x2ab21ecc3d10cba 0xf6463d84178c5a)) (q (w 0x2e6c1e883b50176 0x2ee32e85f910ca 0x33321dacc531559 0x14fa1ecc4e108e2) (w 0x328a210c4e112ce 0x6fe0df8b1f089a 0x82229fca970f39 0x18b4336458385ae))) (q (q (w 0x1bee32d861d0c0f 0x169c45d8b831171 0x95472e474d8b4a 0x2ba4316832e8eaf) (w 0x1ebe5f4894c8f4f 0x2dc25a84cb0c89 0x1cb42a440b78166 0x19163328d188997)) (q (w 0x382a072c05101c9 0x149c51a472d88a2 0x1cb620c872c8f9f 0x22cc4768b151711) (w 0x134c39684f509ee 0x1cb60fa867502ee 0x6cc3458afb0f89 0x20944768b150222)))))))) (q (q (q (q (q (q (q (w 0x13d427b87e51166 0x19d40bb880309a6 0x199a463c65d03ea 0x231c705843514a2) (w 0x131439688b50cba 0x131645b85510832 0x149c1bb89b50a89 0x28a2396c8450aa3)) (q (w 0x32bc45648c78cba 0x286a4a7c1f50cbe 0x3141c44967928e 0x27c3e589c3091e) (w 0x18fc437409f88e2 0x2112437c4c7076e 0x189459549858362 0xdc4536830d174a))) (q (q (w 0x261439649a78cea 0x110c26981f5098a 0x149c1bb86aa898b 0xb6016839a8e5b) (w 0xf442b282a50b35 0xa962f985f50cc2 0x343a2cdc07d1a3d 0x27ec3b845f387f2)) (q (w 0xf6e1ed8d80930b 0x26d603b83cf139d 0xccc0cd80b30749 0xa5c38d419b918e) (w 0x8e600b8238852f 0x2d624c80b509a1 0x11ec6a9819b0741 0x13461b887648667)))) (q (q (q (w 0x17d214fc331053d 0x3dc04842a7854e 0x39b22fac1c70022 0x105438c471b8aca) (w 0x1a24345852d122e 0x1f1467689d70d4e 0x19d439286cd130e 0x1ece29087b2939f)) (q (w 0x281640680d3105d 0x38da18fc1bb063d 0x4643944a118102 0xf5411341138226) (w 0xa9c2cb42278cc6 0x15f45bc83a2854f 0x1e3e010878e8cc7 0x198e32b866303fa))) (q (q (w 0x292a0edc1db1119 0x40c3c7488d8a5e 0x344064a2981e2 0x3444e4a359016) (w 0xad42bb4a9b9136 0x2c545c84ac18caa 0x13ec11c4ae99216 0x2bee23e849f0932)) (q (w 0x130a300c60114d9 0x28f2261c47309b6 0xe8c1f44a3d85c6 0x11741f64b1f874a) (w 0xa143944b578766 0xb840104b7992f2 0xbdc32b81fd05f6 0xe3c137868883fb))))) (q (q (q (q (w 0xa644eb426f8696 0x28b424842e1929a 0xd345ad838e945b 0x1ddc1884b8986e2) (w 0x28823bbc4710246 0x4f407e4a218c96 0x289632c8a2481fb 0x1c22380c1090e01)) (q (w 0x196c2ca4709827a 0x285e3258a168b2b 0x30fa240c4810db1 0x192c5f646d98906) (w 0x23e587808e9723 0x2bf2048c0110121 0x4e45eb4afd87ae 0x17b62d785ec961f))) (q (q (w 0x2972555c4091555 0xadc1af4a5d87f2 0x1ae609186b886bf 0x304a128c2510559) (w 0x9440cf42ad80fe 0x94632d8c7a833f 0x18222a8c1b10aa1 0x36c461460983aa)) (q (w 0x16f428248c39036 0xeac24586910d76 0xb2245c34712ca 0xb6246848f189a) (w 0x263a282c99310b9 0x121442e4ba798ba 0xd2c6744bd791b2 0xb6491802c97cb)))) (q (q (q (w 0x2f7a5f4c0150f1d 0x2b343ca4bdf84aa 0x1a2a566c3a5074e 0x240a5f6c677097a) (w 0x35c2609c911001a 0x129a61fcbfd13e6 0x335c3e6814d145e 0x31ee29085e3171e)) (q (w 0x192c6ca896310a9 0x32366e485e10df6 0x22ea651c37f10a9 0x1dc408881010012) (w 0x2aec6464cd3993a 0x1c7c19b84d31272 0x18e431b89351346 0x192c336865d1226))) (q (q (w 0x20d44b689388e3f 0xe3249ac345068e 0x91c06282a903c6 0x4441038d850492) (w 0xb4449a816909e2 0x18dc290871f1176 0x21c50788d11946 0x192c336865d1226)) (q (w 0x24dc1c38928871b 0x2ee439c883510aa 0x247c2a981c7142e 0x283c46881a5071a) (w 0x19b432e89130c6e 0x302c42a43878c96 0x256c41a88bb0e7e 0x1dc466980fb0202)))))) (q (q (q (q (q (w 0x192c50788d1070e 0x26621c3c8130cde 0x4ec3d6438d86a6 0xc84186471f826e) (w 0x320453643218646 0x3632191c1b306e2 0x2c74253493581e6 0x35124ccc1231a8a)) (q (w 0x161e2c485871a12 0x285e03580d902a9 0x1884182826f0411 0x762104c2d905ae) (w 0xc420ecc377137a 0x141b8830d0412 0xddc44642098606 0x11ec32589e4860b))) (q (q (w 0x22343b7890c911b 0x14cc29a885d1c2a 0x155c74081428edf 0x16844a184dd08ca) (w 0x2a9c49883d11272 0x192452884b50062 0x1efc29d865d0c5e 0x243988a3f0d46)) (q (w 0x192c25a890d0222 0xc0c3b789ed0c5e 0x2bfa018c65d0296 0x71c41e80e10f7e) (w 0x2c23b7c2d1034a 0x22361bf81a70f7e 0x246c42e8bb31b7d 0x3a0c733813711b2)))) (q (q (q (w 0x20f40e38167153a 0x193406280e11186 0x22ac325890d141a 0x2aee2d084dc937b) (w 0x24c429d8b1d8cde 0x51a646c6491817 0xec1f4899507a2 0x2b2c086803d0066)) (q (w 0x1ac4153410d8166 0x51e337821f1b46 0x1de41c5870f1301 0x23646a28b5103ba) (w 0x32e474283c3028e 0x1924318862d0c52 0x192c4868471141a 0xa9e48d814b1732))) (q (q (w 0x15c41788bb312fd 0x28fc4e189590922 0x18c0aa86e90dce 0x24c448d8471054e) (w 0x2834325890d0c92 0xc40a388d8854f 0x18b431482a7154e 0xc650686310c5e)) (q (w 0x21c44487490f05 0x28fc17787bf153a 0xbac1b887310ede 0x1924506864d05a2) (w 0x51a153c64b121a 0xa9c46c886d079a 0x206c318862d0c52 0x26f464689390062))))) (q (q (q (q (w 0xa9e62980319156 0xa9c1c5cb1d1271 0xa9e32489310a76 0x9422b8ce8507b9) (w 0x19243168bb91d42 0x192c4868471141a 0x24e448d877f11b2 0x22ac01882a7191a)) (q (w 0x1a04446883c8063 0x5845db80c502f6 0x28e446c811b1036 0x250c55d8939044a) (w 0x19bc28c854f10ba 0x44429d84b51772 0x2b1c3bf838a82f7 0x5ec48d81110a76))) (q (q (w 0x18c450686491262 0xc4314862d0c5e 0x283c56340319156 0x3020bdc91b0062) (w 0x24e442e8bb31776 0xc45dc8aad1286 0x5ee486817b1236 0x24e43368a931815)) (q (w 0xc40bd8bb9155a 0xa9e0e58e3482f7 0x5ee01889ed02f5 0xe2e0de82bb1405) (w 0x1dbe2cb85e114d9 0x22363fb83c31bf5 0x896112863f07b5 0x19bc26e8b4d02f5)))) (q (q (q (w 0x30bc32d8b810a76 0x19bc29d84dd02f6 0xf6e5498b8082f7 0x10761f1841d1981) (w 0x35a226ec5a31261 0x13d439c49958a06 0x1d1c26849bd88fa 0x28e61bb885c93db)) (q (w 0x1eca55dcb0d1261 0x2b2e37386ef0f22 0x2c7645585a31575 0x18844c38a390d51) (w 0x29162488a450ece 0x2d5255dcabb11b1 0xeac3e683e3145e 0x178451c8a450d56))) (q (q (w 0x1bec50686b70c16 0x14842388a0f0cde 0x1ade0bd89271272 0x28bc3b2888d16a5) (w 0x1aac3e987cd0e8e 0x1bec30585e11472 0x5ec49385210cde 0xcb45cc8d2a8ecb)) (q (w 0x1d94461864d05ba 0x22ac25186b7018a 0x250c58e89390cbe 0x22ac55d85690b4e) (w 0x24e2282c50511b2 0x169c2d289311706 0x1f603e8d468d6f 0x3e43b2cccb1079))))))) (q (q (q (q (q (w 0x22360bd8927018a 0x3272522c0db1bc1 0x2bd442e4abb8222 0x249c23881c5107a) (w 0x3ac3b24af582f6 0x1d960bd8927018a 0x5ec4938abb0bcd 0x32742824abb8a0a)) (q (w 0x138c54e883c963b 0x44409a8e031a1a 0x148455d88d9163a 0x206c0bd892708e2) (w 0xfcc5074abb8a0a 0x20f407b8ac70f06 0x58c06287651996 0x206c0bd89270222))) (q (q (w 0x26471143f38a0a 0x28e438c804d0346 0x1e142a3844710ba 0x256426a84df0e06) (w 0xfcc4a88d0d0ef2 0x14840438af50fee 0x11c447d893f1576 0x206c282817b124e)) (q (w 0xfce0d8885c8133 0x2660bd89270132 0x7042908a4510b9 0x26604c817b124e) (w 0x5ec3b2c6b30cdd 0x39ec043881a9473 0x30cc0bd89270a0a 0x20f2522c099141a)))) (q (q (q (w 0x8746af84e319ca 0x249c180831d06ce 0xb7432f850502f6 0xc06062809903ea) (w 0xcc404981cf032d 0xe141f38e6f06ba 0x2fdc10e8e7504b2 0x151c3c18eb30886)) (q (w 0x256441e87850206 0x34344a884d309c6 0x224418081110166 0x291451c852108e2) (w 0x7040fa82dd0cbe 0x2640bd814b124e 0x10ac0cf40938a0a 0xddc396837b0726))) (q (q (w 0x137c3a387d10e6e 0x1de456b885d09aa 0x44419b89511a1a 0x704049832d18ae) (w 0x14842fc847111f6 0x197c0bd89271472 0x264506893f03ea 0x65e09a8e028127)) (q (w 0xc0c196825991d2 0x197c049881b111a 0x264506850503ea 0x39ec446881a8127) (w 0x2640fa809311b2 0x32e2180c17b124e 0x7e40fb83318ae2 0xdee73a8e711b42))))) (q (q (w 0x6ec686811102c5 0xdec388883d09c6 0x236473d881b0602 0x28e42908a450126) (w 0x141404c81f5141a 0x121c238817b124e 0xb1c30c40938946 0x10042fb81cd08d2)) (q (w 0x8cc4d187710bbe 0x31a45ef863703e6 0x5ec2e8827914f2 0x24340bd8765155a) (w 0x236204cc09318c6 0x65c46c41cd84b2 0x32f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(4,170427993726998),(5,1396163716932083737),(6,16979255381),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,80273342496881),(18,1261025489527685125),(21,4612163430228015972381),(22,4650222659586080175621638772194707298239266894),(24,1135041811372277800),(28,999917328669024391),(32,2072791),(34,20771155043292380867208970297025986585),(38,53330340913183),(50,239478005787934450217542903076453929195698756178296836),(51,31133308234798268361678855),(55,2150079032935904588249800676261892),(60,2150158270771006118239079124811820),(62,1134991228535906428),(68,2072817),(70,9334863232799689334808),(71,563012082740944949),(72,8301958159064376705157),(73,138546787311701),(76,623976489928871363097584959575),(77,623995533130296754882104238244),(79,948310432770742634824182964254),(80,990910129816969369),(86,810732054760554512),(88,3468267142023198539796),(90,340322912878049595222002457726033773895814),(91,609140252142318315476731732115),(93,8523409190179551715380),(94,1842034377115516977),(95,1745107),(96,1720437186975424543),(97,9113637413006729183379),(104,14942159953224739758086),(111,2150145887743282344719585862893574),(114,21460351885657318893985796),(115,20771337599837721755763337266649415684),(118,7896021699202881994838),(126,824242854582845526),(127,1098995421160874117),(134,571997214743793948971064549525),(137,14647012049144898576388),(138,1396149973036507155),(142,549486988798189593),(143,14647012062339038109700),(147,127003794243608),(149,9002826355171669549209),(152,2089303612203383391475212316983300),(153,421964425521710937570674693505602948218884),(162,963853893275656326),(163,609136323133431584580064133289),(164,117659959222405),(167,124809201172684),(175,492749102924242514252317917318),(180,2287666511357552099350),(183,134150619578392),(186,66196437058138960729112723),(187,123707138973748),(188,58829375520818),(189,16913277052),(190,1108003719927685270),(191,68725181423645),(193,262463237744553761983627837444),(194,9076879075184429351078),(197,15385134050509878386741),(198,703187724824897537175839735820),(201,117111143178387),(202,1013430876867518624),(203,9297848146914588983350),(205,8191322759755786788996),(206,125907370188933),(207,2271892346101135253292024943034417),(212,1040433780048076967),(214,12987070831177568526367),(219,4169428079252425056287),(223,34155733495824480477560849),(230,5111771389569521238601508129308726),(232,127008022667411),(233,1153054011194450085),(234,548888),(235,208915598770229),(236,549490835612499999),(237,1966243),(238,26297272838395678129823769),(240,1013427027301343385),(242,11363757328498919055401),(248,1153060608063275196),(250,12080611380),(254,8449455562004655816817),(255,810742502202318980),(256,1026915284316102788),(257,990909028090839205),(258,1026919682631049348),(260,7708108024709140588039879178502148),(265,10847144907794660253702),(266,9445746396615687774361),(272,1026943867926929504),(273,1085494518957400239),(274,1040455223410344071),(275,127008761110663),(276,74357461319984127709347974),(277,1035923583082487942),(278,1035927981531652230),(280,130868507639794965915516969),(282,237502900961340),(283,633901773675301922482066571421),(284,810733705035423879),(285,4612149942519012433961),(286,2535576054278599099717986134999084),(287,270246217769058336),(290,8818331890087829471368),(296,8855477612254001266886),(297,1806001728584532012),(299,1441214007192264721),(301,463924093772029977),(304,623989487689469876103349305497),(305,1335320),(306,11437774052152199012405),(307,102266259734690),(309,11807303344999421444116),(311,14020966716627682312237),(312,14906410425567597207584),(315,37782695435645196773670965),(316,117110606307476),(318,77380550699847784177729740),(322,10330568516987066195975),(323,131957302001805),(330,463922442357063727),(331,14905469169393964777511),(333,92368641335345),(334,1035927981732978822),(335,860284847150874779),(338,1080995317578129614),(339,1013402835159777425),(342,9298240002969365192837),(346,1031444175731146949),(351,37783101218963975146037265),(353,508960090381336593),(356,563003285439946777),(357,85772108308513),(359,120960574963908),(365,262462330902642123870004674578),(368,210015110283311),(373,170434436194357),(379,103366241058964),(386,495443790988050463),(387,118209580269620),(388,1499317),(393,562997784928837649),(394,216060880781411),(395,104465886920854),(399,563017030140936221),(400,1396149423549374486),(401,4501500982933181407257),(402,4990062091780815168226278605471766),(403,1080956828496298008),(405,126035017979635242799349786),(406,9076897063191639670932),(407,1040455773166420136),(408,69521647307025666718875780),(409,999920077985456290),(426,307041168527758110209454997532),(428,1026920778182746166),(430,851279847053607069),(431,279245718563242001),(432,9335133490566223274141),(434,1711466824917295196),(436,4058720597062372016160),(438,100067638239284),(441,175925014814737),(444,210013029621815),(446,549495783079452719),(448,1720435537103675423),(449,1564854),(451,1035945023625805848),(452,720660062951161872),(453,1441214006856720401),(454,11363757328498918924313),(460,80273342496835),(461,32040223973969267557703684),(462,188022797295683),(463,1139527814249865237),(464,120960709206164),(465,887298196832829572),(466,896305396087570564),(467,950348591616016516),(468,124804368744580),(472,3579091732649117876241),(474,15503909014),(479,563000534982983711),(480,1026937276964839556),(484,32040297760945562395926534),(492,37782510954693660795731988),(493,1135039062862471381),(494,1035945575865442438),(498,1724912745834659862),(503,270246217769156628),(504,73752887527039390570430612),(505,138546787393569),(506,125908377272518),(507,15053020595190753755202),(509,923326993851793540),(511,932334193106534532),(512,1135030266232430748),(513,495449291163623449),(514,986377388634980484),(515,3579091739246187642912),(516,119860593524899),(518,16980517095),(520,16980386007),(523,1892579),(526,1026942225304125638),(528,37783433305411993446514748),(530,12987016787981436035104),(534,1013431976714248337),(536,1139536611954204825),(548,12987016787980898795549),(551,14610325754071686414352),(555,1085491220154384591),(565,34154368157531052645163016),(570,56497869158019043824780075127055523860),(572,1540282755445891091),(576,1108009218089869447),(578,5838921759),(581,126038965866607537734197269),(589,120960574849172),(592,14906410421716219404320),(601,122060220711062),(604,123709488226454),(607,6308091860250353609142682482032660),(609,15385147559110341468186),(610,121510062096436),(611,125908377288852),(612,9076807008792956420246),(613,29319845686869884097708052),(615,125351238328361),(616,1441205210763829265),(622,1135032458745274409),(632,423371354012958752),(633,2515281262251981731506388558430236),(642,1134999473396310101),(649,1135030266232471708),(651,139104731668693),(655,34155954870289456265691158),(661,63473172402018691619650015179443634207),(668,77379554481081215631360206),(671,284380816862856404933437717358711326209755163098398724),(672,12987449133546267705376),(680,563003285909930015),(686,1026943871617998944),(689,186922681524277),(691,15436906723),(701,129757741613220),(703,3800412115392620994589),(705,2150098842696874520912291057254404),(707,302088502635590661860093124633),(712,114362364010649),(714,130857387704518),(716,1040432130579177619),(717,950348592085876873),(718,1031423831812808851),(719,9076879075184429613254),(725,134702926586022),(730,563001636306739225),(731,36876406926329292692013126),(732,126035128835757662777286697),(733,4612194980714644955184),(739,1711436586065633325),(740,13429734148748914294828),(741,1139548159779242141),(743,1099010815599329485),(745,1035883995898282037),(746,8486313007608073199637),(747,1000289707808124489273134383136),(748,125909249466501),(749,97019507005258390101475335),(750,1261030437329993745),(751,1135037413527748780),(755,436896996302168086),(758,33854018585804027250196524),(759,9076883578784056729766),(761,15034212557),(762,1013422626637553797),(763,131407076245678),(765,4612194978517433884692),(767,3468379716618840866835),(768,1720442135448576049),(769,106389641590200916993515552),(771,2015459),(772,51509329334359951176778211917119528966),(779,14647097636781151133702),(781,1441205211233746973),(782,130857387704417),(785,132506252443808),(787,1927607717301207090),(789,1035911484763054104),(798,589386673847065438610858651662851745628200),(802,999917328870596761),(807,7748752015258965038000574357143584),(808,4612235516959112028185),(809,139102516584605),(817,594280438199043157025853948038),(820,36875853429412795251048468),(821,139104396026076),(823,256),(824,2271904730338006202848682145497134),(825,7933032305682778628231),(831,6247244631740855176926266120110086),(832,1013396238090027155),(838,1711436585126035516),(839,309521885785468468857410125844),(840,1711436585126035509),(841,9076811512392852299911),(844,132502426222632),(846,14906410421716219428896),(847,11363577188362718978073),(849,11363577188362450542617),(850,30527664611779644701933609),(858,9113718510237695410329),(859,138546787524649),(860,28412966742131483441569812),(861,15385147558008749203492),(862,15790975927630359339028),(863,1035953268821663768),(864,1823994134176776196),(865,8296300305348318085153005750108166),(866,77682782100701645718757512),(867,15385147558008749203476),(868,228702579818528),(869,37782326446705681499455508),(870,3547445),(871,1139543212245557396),(872,19948751844240868136501252),(873,11806479210458009477145),(874,125908847091925),(875,3350797),(876,1108003719121936531),(877,277330607474187983474303238160),(878,1769972931565568044),(879,139102919499972),(881,2629943),(882,435579043897361968613270922093486078681105),(885,29319919505397767626555414),(886,3514649),(887,3547417),(888,1031445275242373253),(889,3219739),(890,1035953273653952553),(891,3318043),(892,3350811),(893,15973802081),(894,3547421),(895,1008892084880678937),(896,125908377051269),(897,3547423),(898,9335047913926496157736),(899,562997785398599697),(900,118210789040281),(901,3252519),(902,125909182357673),(903,3547447),(904,9002826355171669549204),(905,16980517047),(906,139102516387987),(907,14020088513050473570349),(908,14942340130748496445506),(909,1139537714687090857),(910,1842030525603495980),(911,8265109703064537825376),(913,124826092304153396034289690),(915,963862685744357416),(916,1787965337157812228),(918,210014103674911),(919,990909030104334517),(921,3137847),(922,8855396506223854534768),(924,125908847075538),(925,207993875794555023565875363844),(926,80273342496875),(931,3547457),(932,87971199082632),(933,120960574595205),(934,98963630227497),(935,119688268305299409180672066),(936,1139543212245663908),(937,3252585),(938,262474421489161483201370275844),(939,8412526042313250906278),(940,1153054010859307228),(941,14610298737421724516418),(942,1945622115810689074),(943,103366375415941),(944,756685010740740136),(945,74357129229031411410845828),(946,16913400032),(948,4612194981814290841648),(949,4612100396326377136148),(950,129757741859012),(951,115461492611737121161429047),(952,92919471218836),(954,1441184868859060241),(955,26297272838396777641328665),(957,1026900988382969956),(958,954843394345042004),(959,127005875314838),(960,945823066051981443245023969324),(961,1134987379439861884),(964,1031448574247477381),(965,115456917283210310982418476),(966,1540340480276619286),(967,131951194325124),(969,963850593599782998),(970,819735405523927094),(971,3449191),(973,1035908187637710950),(974,462804790350093481308189430282135533568004),(976,18135916674775919785852948),(977,684627416702812184),(978,175930249535520),(979,1153048512629751976),(980,29319661129369800717606937),(981,1441185969176182829),(982,1008886589873487968),(983,4612109390881248116768),(984,657604719426961424),(985,15238595925285077114912),(986,1445724207446810686),(987,69521167673649411661299865),(988,17181761765),(990,4501501001627026997318),(991,138548934582325),(995,76171329507116654844412052),(996,125908377272456),(999,37782510945682611237027871),(1003,1080947480230961176),(1005,2287666498711490576404),(1006,1085493419378909320),(1010,1108007568822427798),(1011,1099008066820137156),(1017,232759023736076107084845989908),(1022,116560514719828),(1023,450654305036616297564489834521),(1027,1126026915805282482),(1028,6752237998240103989380),(1035,1720442134777831503),(1038,10469777441),(1039,1711436585461653557),(1040,4612068853535994019869),(1044,3468258130974243807252),(1045,1010196854899879905402200621122),(1051,7181353014),(1052,277331515939669825596911108140),(1055,1585320401323090000),(1056,80273342496798),(1061,689133764974657566),(1068,37783101106373986005458964),(1071,968391031162069127),(1073,990909030104211589),(1075,25569353822),(1077,8449626707038980866180),(1078,1040455772025577641),(1079,9298240002968560173204),(1080,16980435169),(1081,37782732275078601778831408),(1082,15089828501747556081668),(1083,14906410425567597264928),(1084,562997785398599705),(1085,117110136438931),(1087,1139528367697477686),(1088,1013427028241186973),(1089,12544348973408069525524),(1090,4611965271844411670550),(1091,117112082825364),(1092,1040456870329131143),(1093,66498779207020608142491780),(1095,7859128224801036189853),(1100,1098977825887781011),(1107,1711436585125765173),(1112,76171329727819428086292676),(1119,1720443784716410974),(1121,9297969744653746610197),(1122,8449559153044570308740),(1123,122060220833990),(1130,1441220607819104301),(1134,1396163716932083743),(1136,93700606277005852295995423),(1138,959366238378991749),(1139,1026937276561793160),(1142,98966516506685),(1143,1387199404939059250),(1144,1819512527667970077),(1145,73752776990681340564414612),(1146,123708212650120),(1148,60479649480735),(1150,26296424243129542303277076),(1156,262474118076930293647676858374),(1163,222108462866476),(1169,15385147574503235821645),(1174,819740898182479925),(1178,1098999269652930707),(1182,1711436586065502237),(1184,8296352310013454361379438493581316),(1186,1441184869798633501),(1187,12618036870511105556559),(1188,1139545960688123991),(1189,16576725046),(1190,210015110283326),(1191,14094424960384614719540),(1192,1540282755446382614),(1193,18135842811238431282331656),(1194,562996686222671901),(1195,7895967656007152246870),(1196,3383639),(1197,3383607),(1198,18740379517029239962648584),(1199,18740379584583234373206036),(1200,68010121075103512023670824),(1201,1720443783642275871),(1202,3416445),(1203,3813571725788089097428966604677465285943738412),(1204,4612172460519766794272),(1205,37783433323428041827393568),(1206,1139527817807241369),(1207,6641530511650326749316),(1208,26296424243129542303227924),(1209,1720442135448969278),(1210,120960574726291),(1211,65894242622850078675615876),(1212,10330361346456203501573),(1213,227055459819542),(1214,175925014896672),(1215,1540282755446104086),(1216,1396149973036736534),(1217,1441176622521909277),(1218,6235720156972484821020),(1219,3383679),(1220,3137917),(1221,4612109403525766094877),(1222,562997787881627677),(1223,6936846558568276579038940627583052),(1224,279245718563225617),(1225,47834460512287),(1226,123709353599109),(1227,117112082702469),(1228,56826647007790112698964401251512688646),(1229,1387137825643929625),(1230,1387154318519672857),(1231,194071185047614),(1232,1098999269787607236),(1233,990909030104211609),(1234,2072801),(1235,4650225376860410511891167890046283889307385878),(1236,8276094662233603991441753449431069),(1237,176478999003198),(1238,34155954856764912213164049),(1239,125908376821907),(1240,100061396803607),(1241,65894242622850079749456006),(1242,8449568166842706763911),(1243,84628017354219986402648089),(1244,1999075),(1245,17181884629),(1246,125909182669013),(1247,3121461),(1248,15089733919008555704326),(1249,3416405),(1250,2892117),(1251,29319919527919614859722784),(1252,68309917077839400690581528),(1253,3514721),(1254,14094852772111974023247),(1255,765084727268989092659156451372),(1256,100066832932904),(1257,15369674915),(1258,127008023134358),(1259,210015110414430),(1260,3449173),(1261,13960249479),(1262,14094852763866106617878),(1263,3468379728164182761491),(1264,3210003715043230998548),(1265,1589803657367797780),(1266,1099002018432434381),(1267,210015110414398),(1268,1080963973039702057),(1269,1035953266204901417),(1270,1950111968656695313),(1271,210014908956727),(1272,210015110283319),(1273,3137857),(1274,562997785398607903),(1275,707149264069992584),(1276,1445688469291827220),(1277,689132662241525788),(1278,135802303979668),(1279,8449568151446926557316),(1280,117111746961556),(1281,175925551824928),(1282,7895909108658213396501),(1283,1080990369439285289),(1284,517249969381994377072934743620515988398126),(1285,6198795141428650868776),(1287,1999031),(1288,1085460430070161553),(1289,1026920777511256105),(1290,7564052382712339865754),(1291,10330559509787341668357),(1292,8855126288044705611828),(1293,262470492037476332793191841836),(1294,123314344747336099095494722),(1295,132505782591621),(1296,17181614263),(1297,1098981675319402643),(1298,117110606307475),(1299,968383332164452484),(1300,1080963426908545158),(1301,14429634695),(1302,25692699239116721896062996),(1303,3449175),(1304,1013431976714281105),(1305,87971199107207),(1306,1139528367697231896),(1307,1720437186975481918),(1309,10330559516384881221654),(1310,860288146155643045),(1311,3416373),(1312,3578947602616963858461),(1313,1153055661132480566),(1315,1878047778421514269),(1316,436896996302168089),(1317,495447640218402848),(1318,841892318614237775160523653149),(1319,3514709),(1320,134705074331846),(1321,51509349614293674749765282574907785220),(1322,210013231210558),(1323,968374535467376775),(1324,68725986746397),(1325,1531270607113969684),(1326,1040456872476934351),(1327,131407076188334),(1328,1499315),(1329,4611965270744698748960),(1330,9445872512251077558460),(1331,954831846989529141),(1332,1860038328989499414),(1333,1153045214429700129),(1334,210014909087799),(1335,270246217567748128),(1336,1391681012522254396),(1337,1441205210763927581),(1338,270246217769025556),(1339,1711436584387518493),(1340,2015445),(1341,1892565),(1342,1445688469291941908),(1343,169882935853116),(1344,208915598639164),(1345,792359005287492328952507793468),(1346,9298271534214339461316),(1347,8458012418422712550114701357514758),(1348,4612235516961863745596),(1349,3121463),(1350,1860055372090761247),(1351,4612100382582146220070),(1352,1026906484531077148),(1353,9298271534214339633365),(1354,134156593668311),(1355,14020088513050473963612),(1356,209460992016416),(1357,1139528367697362984),(1358,761196308493181061),(1359,247725470517608480),(1360,125909249728676),(1361,1400688211777126460),(1362,1026940575633997924),(1363,1108009217821393103),(1364,1013428127551381666),(1365,8302016736099391078512),(1366,1999079),(1367,10201341985),(1368,3137879),(1369,1724930340168548422),(1370,1396146124611698719),(1371,1035920280856076328),(1372,4501428926438655279142),(1374,1711498158918287452),(1375,11806479219254102499369),(1376,8707894651365021622478),(1377,1387141674270367780),(1378,1878069772278399036),(1380,100617461989524),(1381,1265564827444174880),(1382,64985740238497216365363254),(1383,1139514621251829917),(1384,4501442454832206561312),(1385,3121495),(1386,141304157569121),(1387,3514711),(1388,2287643989510319243286),(1389,118211795779732),(1390,563003285574426694),(1391,10404224882845128286229),(1392,170427993727014),(1393,69823399128552517454151814),(1394,2072822),(1395,8486322021958314688646),(1396,6896643259564739182899322963230802),(1397,17181368501),(1398,819738705199775877),(1399,1387199398496583700),(1400,100616052613255),(1401,3579091739246321958944),(1403,17181884645),(1404,1153045214430625887),(1405,73752555629771149290963079),(1406,1040455773166649551),(1407,2287666510258040471572),(1408,37783433305411993916112928),(1409,1544788004811014176),(1410,4612235516959716245536),(1411,4612235516959112167456),(1412,1026943867255783465),(1413,633901471333108010338152218796),(1414,1876151),(1415,968374535937269895),(1416,7932987261437885997188),(1417,4612194981814290841641),(1418,810733705034899477),(1419,3121493),(1420,4949474988139360190908788021829652),(1421,1715922041267961924),(1423,729663413110751364),(1424,14362091615),(1425,563000536660877337),(1426,309517049860838085356178350126),(1427,1085498366040080493),(1428,73751153519571917215531069),(1429,15385147574503101579341),(1430,1531305793096949828),(1431,1098981675453816996),(1432,1441220603456757785),(1433,11342733336),(1434,1783483730447679532),(1435,4612122918174616682551),(1436,15385147560759206117436),(1437,53329870970909),(1438,68725986730015),(1439,1098977826827509908),(1440,11363577184513824161817),(1441,3579051186508106293273),(1442,127008962699430),(1443,1441220604396478512),(1444,1026937270857162836),(1445,954863733900632148),(1447,1031448024021442708),(1451,132505447014536),(1452,26297162157928486757777430),(1453,176480005619772),(1454,27808430166941764950343700),(1455,8523220013705361375385),(1456,563000534983172128),(1457,10330424401798990340103),(1458,3449113),(1459,1108009218089869462),(1460,127008962543780),(1461,959366238378950809),(1462,3579082729299630407712),(1463,2072807),(1464,1035944470111887444),(1465,9076622340863711936647),(1466,1098995421160382485),(1467,1892533),(1468,8052809885368284702762095335383058),(1469,1540278906014556182),(1470,2015413),(1471,208915598762037),(1472,2015461),(1473,1892581),(1474,609136020496080744111670591624),(1475,134702926586006),(1476,563000534647570461),(1477,100061934182454),(1478,4612077878328240087065),(1479,1720442135448969310),(1480,125908376912020),(1481,1108003719927357575),(1482,134156593717473),(1483,127008962560166),(1485,127008694296791),(1486,118210789040275),(1487,954810955395702807),(1488,1107994922022486151),(1489,131957435981998),(1490,33551491928950896100589612),(1491,7748727250412886095486583065657420),(1492,91819959591047),(1493,1720443782971187231),(1494,87971467567237),(1495,14020088513050473963580),(1496,210021687746685),(1498,17181868243),(1499,87971199107205),(1500,1974497),(1502,15503482966),(1503,9002997513400737833108),(1504,9445872513900143747260),(1505,1035945576267300947),(1506,562997787881824287),(1507,1108012517093875847),(1508,959382182505652377),(1509,124807187701924),(1510,124806717800596),(1511,968391031027835033),(1512,1153054011731746992),(1513,1013430327111630998),(1514,127008761372838),(1515,138550679928919),(1516,1040432131183132807),(1517,1080963973643952151),(1518,14020088513048594579485),(1519,138551150108828),(1520,1108016912255041711),(1521,1013396238090027156),(1522,1441220603255398417),(1523,131951059410985),(1524,8855419053362740609158),(1525,11806425146919502471185),(1526,1711436584253612092),(1527,1153055660058656864),(1528,8412372896833289904169),(1529,562997787680301078),(1530,954862087519248519),(1531,104465887043719),(1532,12544348966810663952413),(1533,4612077864583539458079),(1534,210015110225951),(1535,1135033560404377661),(1536,1720443782971244575),(1537,104465887043734),(1538,17181630677),(1539,1761493),(1540,1396163716931960863),(1542,8302034749398522790045),(1543,1098981675319574661),(1544,36876037950897827520856105),(1545,1139536064413335652),(1546,15384967400829514850324),(1547,123314603042287727034376258),(1548,64079746868077093224218708),(1549,2287666511357753401369),(1550,1441214007192395808),(1551,4612122919274463871008),(1552,436899197338763296),(1553,1396163717401862163),(1554,1135032458745356391),(1555,10330559504839942021139),(1556,29319919527918514005606420),(1557,227806659189820762165157765140),(1558,9003002017000365400221),(1560,1720435537305067551),(1562,936862535100989575),(1563,11363757329598631878676),(1564,7859209291242790887558),(1565,15101304993),(1566,1720545485649223727),(1567,562997786203906073),(1568,1589822349669490710),(1569,240188780772685948737334542358),(1570,12987070831176964505632),(1571,208924121587772),(1572,1711436585461653564),(1573,114857251049340192068108348),(1574,208915598762076),(1575,208915598639163),(1576,210014908588079),(1578,72539681652918763341316112),(1580,10330559509787811454981),(1581,123707138637876),(1582,25636462686),(1583,1026913081601351720),(1584,7748142940296344128765738736795692),(1586,130857387729111),(1587,1085476375001964680),(1588,117110136406169),(1589,14094897806459651350560),(1590,1819512527466668073),(1591,108312969494662),(1592,117110136447109),(1593,127008023158934),(1594,4612122918174616682528),(1595,981902929958592674),(1596,2271899778577775274351287710793772),(1597,2474733777227801225469692737691669),(1598,238052656504864),(1599,118211594346631),(1600,210560637960224),(1601,549490835746947104),(1602,4501428926438923567133),(1603,1098994319703179412),(1604,4169459609949992108064),(1605,436896996302127129),(1607,138546787393631),(1608,959366237774938265),(1609,125908511531156),(1610,1026919678671118388),(1611,4612122918172804513823),(1612,14942340134597927993410),(1613,14610298741271156064322),(1614,92919471218838),(1615,604179122219481683581312147508),(1616,12987070831177568526368),(1618,29319919473846178935898120),(1619,9297978721614351212598),(1620,959366236432547868),(1621,1720474022091350068),(1622,270246217769156630),(1623,1720443783642538039),(1624,96768365985945),(1625,118211795656837),(1626,1080990361923133481),(1627,114362498031751),(1628,1026937276561686660),(1629,132504439890055),(1630,122609439654024),(1631,13960265861),(1632,1026937277233332422),(1633,1080989266169618472),(1634,1080990361252044841),(1635,563003283426680870),(1636,4612194981814156582960),(1638,29319919527918515347783700),(1639,1761461),(1640,1724926489730007071),(1642,8523395679379461947524),(1643,4501501003276764282912),(1645,1135042362404110560),(1646,1080981565091790889),(1647,1035945568818085929),(1648,963817602948472855),(1649,1098999269653127325),(1651,108312164221061),(1653,92917859754023),(1654,210014103625815),(1655,1711436586065690677),(1656,16980558049),(1657,1387164214124453908),(1659,87971199090833),(1660,99516540985477),(1661,1540353681462583378),(1662,16980385975),(1663,9445872513900143747292),(1665,604183654621506695799975911572),(1666,1720467425021583400),(1667,968374535937269908),(1669,74357424264358147099312296),(1670,29319919527919614859411478),(1672,92365487071272),(1675,9335047913923944972316),(1678,7342560826347343609896),(1681,968361891083649159),(1682,87971199090823),(1684,262472003526792244406432153644),(1688,6198813158030546354216),(1692,1108003720128938134),(1693,7859128219301800099880),(1694,130857387728993),(1695,1585320401457225760),(1697,16980517079),(1698,12617964804669589348377),(1700,34714098371530974360876913147404806476809793323014),(1701,132505044287624),(1702,1387141674270367764),(1703,170427993702422),(1704,1098999269653364869),(1705,120960574963845),(1706,9002898420463094104198),(1709,12986944727638283100185),(1710,1745079),(1713,1067478470241157318),(1714,1544788004340949014),(1716,120960574529669),(1717,3210116305033915244569),(1718,135805055705252),(1719,1013431976714305681),(1720,175925887229977),(1721,208915598639133),(1722,1441185969645789209),(1724,1040457422433755271),(1725,64381498707634834069553192),(1727,1387155418031472669),(1730,92919001432212),(1732,1441184869798633497),(1733,125908847075476),(1735,125908376780947),(1737,114362498228377),(1738,16375398454),(1739,15369691319),(1740,1157541660789178452),(1741,131957436039345),(1742,131956831281231),(1743,1013424827337719824),(1747,1080990369707851817),(1748,4612181467719021535264),(1750,981897982155882520),(1751,123709689569415),(1752,15237433991081979469849),(1753,76473413523137769741950997),(1755,999917328065290393),(1760,125908377297060),(1762,170982246301751),(1763,4949474988139360298996830359486549),(1764,1720443784515035223),(1765,1720435537305329726),(1767,1108020214481346726),(1772,127008760520801),(1773,11363649242107862130708),(1774,96768366002309),(1775,8781690619463803961513),(1778,1040455773166313607),(1779,120960574496901),(1780,11437373172956055117849),(1781,1540278906819698713),(1782,1387137825308483604),(1784,1720443784716410942),(1786,1876183),(1788,968361891083747475),(1789,114362498097297),(1791,1035945575865442455),(1792,1099008066820259877),(1794,462799306899207946952516221462738133770261),(1797,981897982156111924),(1798,98963563479092),(1799,1842030525804879918),(1800,135802303979684),(1804,981897982156013608),(1807,1035945575865442471),(1809,1819512527668027438),(1810,756690507694317608),(1811,1013402835428253844),(1812,8264952076524132671509),(1813,702640708921819161),(1815,8855247886883912065045),(1816,8412399899736201928725),(1817,725163654659670032),(1820,8264848494286016135264),(1821,1085469776657326242),(1826,1035911484762562584),(1829,1013398437112283152),(1830,981897982156128310),(1831,1062184593820167800035664404501),(1832,562997787680301081),(1834,12214329398),(1835,1720442135448633391),(1836,11363685274753373192237),(1837,1720550987703746607),(1839,7748135512656108407471392260833324),(1840,1013409433303359641),(1841,92365352788008),(1845,131957435982015),(1847,132502493905041),(1849,3579082729299630088214),(1850,1085463728806232199),(1851,3579082729299630284831),(1852,436896998315450390),(1853,436896998315450393),(1858,1026937277165666436),(1860,77682819061745439835922596),(1861,1860053723897454654),(1862,1873531533537984534),(1868,6937351691901245574964989965533191),(1871,1400681613432176702),(1873,1035945575193837702),(1875,114852565098909483380678705),(1877,588028202835370778104799794103038349844486),(1878,135805055565988),(1880,8264704347757697712150),(1881,74356280534697629862477956),(1885,144294180653125072614441803349311273205777),(1886,2287666498711490560008),(1887,2292187139941215097370564656316460),(1888,227807264501402406704774324244),(1889,68915523947024902800834660),(1892,1441214009675595793),(1895,11363649250904626339860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695798 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ec67c8d250f05 0x4ec09b87828467 0x251419b827884b3 0xdbc188895b0e7e) (w 0x24e2180c093121a 0x444180820d14f6 0x22ac049890d10ba 0x60412c891b0132)) (q (w 0x13d44d14301832e 0x5ec493437b88fa 0x32440808232870b 0x361443d807c8467) (w 0x342a03ec10102c6 0x18dc3e38bdf14f6 0x31bc3a5849f0322 0x4d409c8c0f16d6))) (q (q (w 0x23640e6819705ba 0x8cc03e86590202 0x2f3c1dc8258832f 0xadc56c41cd80fa) (w 0x24e40e2820d0fee 0x5241808a7b107a 0x694080836f039a 0x8cc03e811110ba)) (q (w 0xade45581970606 0x9e473a81911115 0x196408087110eca 0x73448d81490132) (w 0x5740cb8303056e 0x14ec080889100fa 0x28ca03ec233070a 0x333c48d40998276)))) (q (q (q (w 0x1f603e890d0126 0xb820a4cb210a85 0xf5465b415d8a42 0x7360e08c44832f) (w 0x2eb43a4805f0f1d 0x1384183405f82ca 0x9e629085b48467 0x22b413c874d1c19)) (q (w 0x9e40fa42b783ea 0xb5c0b44301915a 0x48c2ed4307867a 0x12c3bb80e88857) (w 0x48c0ab81530092 0x2dea000c001000e 0x2564188830d00a6 0x1b8400086e712b6))) (q (q (w 0xe44157834d04a6 0xc1c21588d5072a 0x25cc10940018246 0x18841578b350e16) (w 0xc4418688d5072a 0x1bb44ad89870e8a 0x7d418388bd0dce 0xaec157806e800f)) (q (w 0x248c3a7853e8097 0x294c21787290c42 0x270c4b28c23061a 0x1cfc3a0895b1b62) (w 0xc1c457804b072a 0x1c012815302ae 0x48c15b88bd0002 0x7d41a5834d115a))))) (q (q (q (q (w 0x25645bd830c80a7 0x12c1ca406f92b6 0xc1c029806f0e7e 0x4003802502ae) (w 0x22b409182b7117a 0xfda003c1f50696 0x25942e0842f17da 0x1b0c5828db100de)) (q (w 0xe44310873f0e82 0x22f4000800702d2 0x22b409181f5115e 0x40d588448003) (w 0x1e5c088b88003 0x200c000865f0b4e 0x10f40a3404b82ee 0x18b4318886d0b2e))) (q (q (w 0x14e32f821f141e 0x22ec003c5a1000d 0x197c025889300a6 0x60bb88030002) (w 0x32543248a0f06d9 0xdb2025c0011176 0x6025800100a6 0x169c45c8b830095)) (q (w 0x29b2000c0011126 0x1ddc38785850fa6 0x48c23885870622 0x462d404b86e2) (w 0x14e3248a948003 0x2d82074c4ed1711 0x87c6e7414789da 0x19740034177941e)))) (q (q (q (w 0x2ee446080bb1176 0xfb2000c001116a 0x261c4d3400780fe 0x6c42938ad08177) (w 0x22dc11981f48427 0xddc10942338002 0x94e33a88450427 0x8cc0fa8001116e)) (q (w 0x130c56f8ccc8467 0x245c5d286f708e6 0x36a43c3833d0696 0x150c580831f15a2) (w 0x20c0af42b78cea 0x27b43e9415f87a6 0x10ae528866c86db 0x3702217c6750425))) (q (q (w 0x2a82101c2cf0406 0xd631f88c5006a 0x283c261c2791159 0x8cc45a81f50c96) (w 0x25a229fc001116e 0x2c3445c856f0a42 0x445b81c103ea 0x8cc45a853f1166)) (q (w 0x445b81f50986 0x22da261c233116a 0x8cc45a80010602 0x12344e28ca08603) (w 0x22cc27084710a42 0x7d41808a0f0c96 0x22d400088b70382 0x1f4a180c4c30466)))))) (q (q (q (q (q (w 0x130e6308a1b18fa 0xd2c1588a990b8d 0x15c64f9897c8a7f 0x1cfc3a289cb0f65) (w 0x7d427082528b0b 0x94e00088b71166 0x161e41289fb13ed 0x170627084710919)) (q (w 0x3921b6c36d195d 0x12342478951075e 0x11c456e89c3145e 0x22cc3e587cd09c2) (w 0x1484180864b1956 0x8cc45a8001116e 0x138404f40e583ea 0x1c3c2c381c51812))) (q (q (w 0xdb43e987e1015a 0x22ec456894f041a 0x2ab4507809f8cda 0x445b81f501ca) (w 0x22d441283011006 0x2e0c04f40ad8466 0x2b445c8649161a 0x22d40fa8001116e)) (q (w 0x209418088030466 0x10f471d8b26813f 0xfac70583350d0e 0x6440c789650cea) (w 0x1f2c1c184c509f6 0x253c4c28c9f093a 0x357431986370c72 0x192c07d8a010eca)))) (q (q (q (w 0x21c1298a79090e 0x1a14432809f1126 0x22d40fa8001116e 0x209418088030466) (w 0x8cc63a88b4813f 0x27c274834d0376 0x600088b703ea 0x36da04fc5c70f15)) (q (w 0x356a056c3d70a6a 0x134c1b240e589d2 0x3a8a0c8cc0d0ab2 0x19c20fac00f0772) (w 0x102463b423389ae 0xc060708c3684a7 0xcd624086930035 0xc0618084ed14fd))) (q (q (w 0x3594290897f02d1 0x395c63c43658382 0x253435384331436 0x10cc2fe8c788707) (w 0x2534353838f19de 0x1b344c387410f8a 0x2e9a1d7c725147e 0xb642c143b9939a)) (q (w 0x10264e6898e85b3 0x2432184c3090001 0x24ba240c91b0126 0x29e448544c58b46) (w 0x414079878e8b07 0x174633a8a888b0f 0x17b208fc11f1935 0x14841ec45db974a))))) (q (q (q (q (w 0xa64028818287b3 0x38c56883510682 0x31d46d48d0d019e 0x14841ec8b6d0cea) (w 0x2b42028c4e108e2 0xa662908d0d0c3e 0xcbe32e8607065d 0x17b61a984ed14e1)) (q (w 0x1eda303c3cf07c5 0x1e3c17281d10906 0x4f404c8c9d176e 0x1b0e1e88cbe8d27) (w 0xf8a211c4230bbd 0x50409f8b11074a 0x2e745b38c768283 0x1d6209fc665027e))) (q (q (w 0x9d417a45df8a66 0x1f603e881a84eb 0x8f2370cd3f09e5 0x2acc4eb423d89ca) (w 0x1a7e19c869e8e17 0x12864be8e230941 0x1e1a388c7fd1015 0x242a35dc5430d76)) (q (w 0x2c1a39bc9430592 0x1cdc40c474d8cea 0x1dde006890e8e6f 0x33ba3c5c6750ca1) (w 0x267c2a147b7937e 0x21b473585968f8f 0x196c507862d0b56 0x11c472845ab843e)))) (q (q (q (w 0x2c0c25547e190a6 0x209664c82709007 0x211a422cb6f0ec9 0x31243dd898717fa) (w 0x41e883471196 0x29e45be862d04a2 0x196c43888d9155a 0x16ac46b8b83119e)) (q (w 0x169c44a45ab908a 0x2e0c46788d70b56 0x35a449a8020908b 0x21b623c8b7890cb) (w 0x208a43dc4630abd 0x1a0433a8b05034e 0x2edc18d8acd06ce 0x196c09e8843044a))) (q (q (w 0x18c442285ab03b6 0x1eec4c38d04844b 0x72c112889d1892 0x210a445c5bf0b56) (w 0x19ba383c5a70e0e 0x227432282250a9e 0x222c3ef829b0e0e 0x16fc2d58a0f0c5e)) (q (w 0x200442283470b4e 0x1c72112c5ab0b4e 0x2df400047078696 0x89632d82251117) (w 0x2f645db86810041 0x69c410488d838e 0x59452b877a9123 0x20cc0e386810bea))))))) (q (q (q (q (q (q (w 0x214c5b38aa51122 0x2b632d80ad027a 0x2bc401081351119 0x2ab431881c7175a) (w 0x20cc4c688528beb 0xae405689110bea 0x71c07c8d02815b 0x30740d388528beb)) (q (w 0xd3454087c50e8e 0xb742fa883309da 0x1c4405680010c9a 0x89440888a114f6) (w 0x2b62d588451706 0x189430f87b705dd 0x14641dc4225868e 0x2c8c26984db0ab2))) (q (q (w 0x2e741d482508773 0xee444e83d1197e 0x72423381970d1e 0x95c17787df0c42) (w 0x1d1c3668959130e 0x89440f87c50f76 0xd1c2c0848701b6 0x65a112c5a70b7e)) (q (w 0x95c3ef886508ce 0x140c62487c50e8e 0x169c112889b0c96 0x30fc4294225868e) (w 0x21941ea885f1222 0xee61a385030c96 0x65c65f8b9d0041 0x1f84488846707a2)))) (q (q (q (w 0x11aa010c3b91206 0x1fba036c1bd00da 0x36c1a3806d0042 0x89445083b91206) (w 0x2b45c185ab108a 0x1b65bb80008043 0x5fc44d40218042 0xae44108902832f)) (q (w 0x65e0d981970b4e 0x29ec0cb8a911045 0x2b40108b770002 0x5ea010c5ab1706) (w 0x20ba010c02110e2 0x17a056c82d001a 0x20ec3fa8e4b0106 0x94442d898d0626))) (q (q (w 0x5ec4858aad0c5a 0x33ec1f1419790e2 0x134c0e484670ab2 0x1774574848f0fea) (w 0xeac4ac86ed149e 0xbd451687250e56 0x11c40cb88191c5e 0xd1c485892f03d2)) (q (w 0x65e438817b0002 0x116c4ea8cbf0281 0x2aa41288aab0c7e 0x65c48c83d11736) (w 0x2ddc6ae88a903b6 0x21142d58b830042 0x187c18f873a8043 0x3434012815312a2))))) (q (q (q (q (w 0x256423c87910dde 0x960e085430f0a 0x65e0068a7b1215 0x1cda112c337187d) (w 0x4492814b14f6 0xee60cb802116ee 0x13840d685b90f0d 0x1ff20d6c523068e)) (q (w 0x206442d81ad14f6 0x22a4492892f0772 0x21140108b770002 0x2e0c2d581971286) (w 0xf443848736832f 0x2ddc000892514f6 0x65c48c88450042 0x143c1d0419796de))) (q (q (w 0xee61e88250835b 0x18c45f08ba304a1 0x29ec55686fb0c5a 0x15744228b830cb6) (w 0x2e0c2d58021032e 0x11a465f87ac8043 0x1d043ba87ed1976 0x2e741a382f5147e)) (q (w 0x36c6a183d1070a 0x4f41da419783d2 0x24020cbc197101e 0x2334010819714f6) (w 0x1dd20cbcb83123a 0x2142128c0db13f2 0x3411785050626 0x1fb46ae8901076b)))) (q (q (q (w 0x6944fa446b88d2 0x157601e816710a2 0x1d240d28bfb10a1 0x20c43e855d163e) (w 0x29c0e288308abb 0xaa4428809d131a 0x1fb404183ed0aba 0x18b41da82270446)) (q (w 0x11ac4078aad14ba 0x14141a388cd1706 0x2404006822f0042 0x75a04ec197121e) (w 0x28b436687c50ade 0xd1c04e80db05ea 0x2404006850508e2 0x7a40cb890f045e))) (q (q (w 0x23346ae8b83123a 0x2ab43168bd4813b 0x1a3c75d4197843e 0x238c4078e29037a) (w 0xd1c33a82e91242 0x182c2c841d788e2 0x16643378c6f02ee 0x24043f681d716be)) (q (w 0x196c53d8e6f1112 0x1c4c1c2821f05d2 0x65c3bf8111121e 0x23340108b83123a) (w 0x1b404e889f10fa 0x5de5dc8020813b 0x2720cbc1ab0fb5 0x16f4541409d82ee)))))) (q (q (q (q (q (w 0x1f145408cef09a6 0x119451f86cd0e82 0x20a20bbc3470cea 0x25ac11941d78356) (w 0x37240ae87b30a86 0x1eec4c386750a42 0x209a0aec7c31396 0x88e079821f863e)) (q (w 0x89e229845d1c99 0x330442384430aa1 0x232427083d107fa 0x89c52e85368467) (w 0x27429d8b830466 0x10ac53d80211196 0x8ce32d88cb07a2 0x2b7472683b31191))) (q (q (w 0xfb41f583c3079a 0x1f0c4e6809e876b 0x1d9c5278959130e 0x19d42708471091a) (w 0x29e4464409f8a42 0x16041f183ab013e 0x89c5c188cf0cb6 0x8404e85f90466)) (q (w 0x134c16589c68857 0x2804237847f0b36 0x1484434849f0936 0xcc11183a488d7) (w 0x3934464864b08d6 0x1641e683df15ba 0x21a41da842b0786 0x27411985210cea)))) (q (q (q (w 0x1022111c021044e 0x20fc3c28959130e 0xf0c1d68cc10886 0x13842388add013e) (w 0x148446788d31192 0x88c25d83fd14f6 0x842fc8b830b02 0x236204fc233013a)) (q (w 0x27e010809f081a 0x193a111c04d0ff5 0x210a113c7870f96 0x40c60c4233992e) (w 0x27cc4a643b5905a 0x1484204c6d3079b 0x1b041428064881b 0x19fa032c0d70192))) (q (q (w 0x1940ac87f3008e 0x245c26185851596 0x28fc206837506d6 0x2c042e384d7044e) (w 0x14840e0896b02ba 0x1c4448388db1206 0x11e1a3867511fe 0x2752032ca0f013d)) (q (w 0x3724427415d8282 0x138434587bb130e 0x433a8b3d068e 0x192c38885e10c9a) (w 0x1874305826302ba 0x18bc337809d0c5a 0x1204010809f00ca 0x18bc356809f02ba))))) (q (q (q (q (w 0x18b430e860b0c96 0x19bc131809d00ca 0x9dc427415d8042 0x32fc24083c3167a) (w 0x1604388815d0d86 0x432586ad013e 0x18b430e860b0c9a 0x19bc010809d00ca)) (q (w 0x1204164804682bb 0x1b0c5de8140808f 0x57402384a313aa 0x192c30e80010c16) (w 0x194316862f0c9a 0x2742fc8b830b02 0x8433786ad013e 0x1bb474c89988043))) (q (q (w 0x13ac26d895b12b2 0x1a8c59187250e56 0xd1c238812301b6 0x17ba023c00d0126) (w 0x192c4d040658436 0x27e15d83b0813b 0x18f20a0cb831021 0x1dba0aec38f0516)) (q (w 0x2a3c3dd8207130e 0x1fa2113c6751502 0x16ec06282bb054e 0x1a142c186b310b2) (w 0x2e0c481802106e2 0x196c1a3812714f2 0x1ac45338900824f 0x19bc32d8a79024e)))) (q (q (q (w 0x2dbc486412780da 0x2462093c12714f6 0x2f1442d42779772 0x18f21d8c0211772) (w 0x1d743a087cb1cb6 0xb4418180050316 0xdc433a834708e2 0x15ac3db8ac2881b)) (q (w 0xd1c33a840d0ada 0x14b43e589f0881b 0x89c18a874f0316 0x16a42b287990ea6) (w 0x9dc1d881268317 0x10340c5891c84ef 0x196c2c082d1068e 0x24841178303000a))) (q (q (w 0x222c33a84710042 0x49c32d8277121e 0x9de0d281688317 0x17e418ac6850ec9) (w 0x18b411343b18316 0x84168865b155a 0x5e4206442b868e 0x8bc2c0847106e2)) (q (w 0x401082d1024e 0x31415387ea82f3 0xdc42dd88590576 0x5e41a38021101a) (w 0x5e6000818b0762 0x214a153cb831065 0x2f8c5c1811117e6 0xa9c0a08471018a)))))))) (q (q (q (q (q (q (q (w 0x506093800101c2 0x2162153cb831221 0x840a0840d86e2 0x5e41538001068e) (w 0x5065bb818b0762 0x5040bccb6f0709 0x196c1a382268283 0x2ddc00082d10c5a)) (q (w 0x191c24084e10042 0x19ba0c5c487155a 0x62c09343b195aa 0x33ac57041418282) (w 0x1e443a3870f072a 0x18220c5c3710a92 0x2b841788395809e 0xdc438786cd0012))) (q (q (w 0x3814441446b85a2 0x1f2c1a389c31cf2 0xc0c0028caf166e 0x2cda24fc4e108e2) (w 0x333c0a044bb869a 0x1aac39980088987 0x12c425b85190222 0x14f4355450586e2)) (q (w 0x18fc2f085048aa3 0xd8c10d8bd51bbe 0x86e1e88acf06b6 0x106c0cc84cd1b59) (w 0x358c143810d086e 0x18fc35089d50962 0xf4410d83b90c76 0x121c010865b0bf2)))) (q (q (q (w 0x1fe432384c30002 0x49c270881b09c6 0x15a40a0826309a6 0x7c419b8222821b) (w 0x196c356823700ca 0x9c2032c2630c8e 0x1c3c39f87d30aa2 0x2e5c1038ae112b6)) (q (w 0xa9421383d70e32 0x4344088d3d0bc2 0x1fe41b880651032 0x138c26f84d51036) (w 0x49c181800509c2 0x8426180010282 0x2062032c4d3102a 0x25942ad8c490d62))) (q (q (w 0x2ae439881a50a32 0x2f541038ae114de 0x2ab431686491022 0xd1c269867506e2) (w 0x203c0a08871070a 0x130c00082d100ca 0x18041c740658042 0x2e543a389871032)) (q (w 0x2a0431687c50f76 0x196c33a8371044e 0x130c000834705a2 0x22086c0650042) (w 0x2a043e2870f072a 0xd1c1b88cc7009a 0xc341ca830a8333 0x66440741f185a2))))) (q (q (q (q (w 0x128c1a3876b021a 0x130c00081270282 0x201a086c0650042 0x37a10dc68305ce) (w 0x2417682f10252 0x1438786cd08d6 0x1fea06fc2d10606 0x2694355880f0a4e)) (q (w 0xa242f080df0fa6 0x86c0d482670b2e 0x7ec3d180a90906 0x128c093865b03c6) (w 0x35e42b288150002 0x98c1b8871b0282 0x6a45a240a98042 0x37e38d84830436))) (q (q (w 0x6a413382450b2d 0x178469e880e8353 0x187c5678a6d0b96 0x291c3e9848d0ff2) (w 0x2b84398870f1386 0x97c3418185040e 0x37c3d180370352 0x1c6c0548b690756)) (q (w 0x50432d85651af2 0x130c000812704c6 0x43440d80650042 0x12dc0088aec806f) (w 0xee4042863f1972 0xdc416187d507a2 0xc0c32d85f9006e 0x1940108127090e)))) (q (q (q (w 0x43440d8871101e 0x350c40c40378282 0x504086881b006e 0x366c2c98756806f) (w 0x10cc33840659746 0xe3c72d8a6d0bfa 0x1cfc3e98c4719de 0x1cc44ad870f12ca)) (q (w 0x165c1038ae11572 0x19d427584db00ca 0x1acc01883470856 0x1432d85810b3e) (w 0x4168822f0606 0x19bc323862d1706 0x12d2032c02106e2 0x69428c8a9d0e3e))) (q (q (w 0x19d45378ab91062 0xe14103834712aa 0xb4432d861d0b2e 0x2ab4323862f0c5a) (w 0x14da054c02106e2 0xbc43df80c502ea 0x1aac3e986cd05da 0xe9409b8cd50a32)) (q (w 0x164c1218ddd03c6 0x2a42f0860d0a0a 0x2bf41b880650d62 0x18bc31886471bca) (w 0xdc556866f0c5a 0x196c261800105a2 0x98c0a081270042 0x1963bb8900806f)))))) (q (q (q (q (q (w 0x2002054cbb9101d 0x204405480370fae 0xb6418840df9706 0x4361818005061a) (w 0x2fba093c3710041 0x16041a380010c9a 0x50634285f90d66 0x5042dd87b91239)) (q (w 0x227c2fc82b90d66 0x5063428021006e 0x17220bac2d10461 0x1e7c12682ab0d4a) (w 0x105421987190ce2 0x1a244f886a7097a 0x1f143e98a81030b 0x2df400082d102ea))) (q (q (w 0xc0c002865b0b02 0xdc44f8921024e 0x5060a086750042 0x196c0a083471115) (w 0x311c0c2414182f2 0x5d43e287d31502 0xb4418180050cea 0x6162c08179868e)) (q (w 0x50443883850042 0x2ee445441a9824e 0xdc0a081a903f7 0x5820d4c65b1116) (w 0x1f140d2870f05d6 0x19d42df8baf160a 0x86e1a38859018a 0x2b842f2820b1a91)))) (q (q (q (w 0x256c51f89f114da 0x1d043e287d30156 0x2afc0ba8cad0e7e 0x86c49588a10572) (w 0x4168834710b2 0xc0c0028b8316ee 0xe1433a80210352 0x37c093814110e2)) (q (w 0xc0c3d340ab806e 0x11f45df40df8042 0x6a61b881788283 0x845c1848510a5) (w 0x1a140c2421b854e 0x842fc8037113a 0x337432d81271116 0x61610d8037113a))) (q (q (w 0x2212111c0fb1045 0x216c5ed836f0362 0x4b40b442278606 0x169c421836f0362) (w 0x1b41688347044e 0x8401b80ab030a 0x572113c5f90436 0x5e43e988a50e8e)) (q (w 0xc0c0028caf198e 0x842c083470d0a 0x61410d80ab006e 0x5760368127044e) (w 0x14ec01b86b301bd 0x37e0ae86850156 0x210a0aec6850351 0x41a3804d02f2))))) (q (q (q (q (w 0x8401b858116ee 0x49c2fc80ab0d0a 0xcbc24040ab81be 0x2ac01080370606) (w 0xde32d8ae514f6 0x2822055cc410c05 0x261c4b2830d1cae 0xe3c39f874112b6)) (q (w 0xdc433a8303000a 0x5e61a68b8c81bf 0x1b9c3878a170411 0x1bc3bc873f0f76) (w 0x11c41b881231a8a 0x43650b810c830b 0xc8a0d4c12319c1 0x36bc4d94209869a))) (q (q (w 0xfa210dc45b08a2 0x25da113c3d5178e 0xdc414c4231802a 0x91671288aa846f) (w 0x20ba11bc1c1046d 0x321a104c6750412 0x97e43181090e96 0x20ba06fc2b901bd)) (q (w 0x9ec04a4287869a 0x2fa204ac0a70146 0x48c11b40a38036 0x28e00f80a2846f) (w 0xc320e4c1c910f5 0xdc4312861f1b8a 0x2d8c62c818284f7 0x1bbc3d2897d022a)))) (q (q (q (w 0xc0c00287470e1e 0x2c6c54b411586e2 0x34a20c1c4eb075a 0x6c118428989de) (w 0xa9613c88fe8463 0xa9e06580d90f39 0x28a155c3451835 0x2bfa161c4fd0a22)) (q (w 0x142c05142d98672 0x26fc34642e789f2 0x20bc47685bf071a 0xba448d89191222) (w 0x243c490804685db 0x100c47f42f19202 0x120401b80210592 0x23fa185c06d16de))) (q (q (w 0x3764185430d8592 0xc2c178432385e2 0x1b401b80210b02 0x16543058cc085e3) (w 0x3c1e08226865f 0x19bc197846c844f 0x16546608439010a 0x2ab432582270452)) (q (w 0x196c01083031706 0x4457182f08453 0x16542f082291972 0xdc0a580210606) (w 0x2ab432582270c5e 0xc8a008c65b1706 0x1b401b80210b02 0x48c2388324844f))))))) (q (q (q (q (q (q (w 0x196c30e890f1202 0xdc010806d05a2 0xa4c02489088453 0x1b344c081551bb6) (w 0xd043bc870f0dde 0x7742548b5906a2 0x240409180db08e2 0xb444878921123a)) (q (w 0x8a42f0830a8093 0xf445b784810092 0xdc0368b830786 0x192c00885810042) (w 0x2942008c417155a 0x18b411383d10a6e 0xfe432d8aad14f2 0x22008c01107fa))) (q (q (w 0x2f42024c6751b8a 0x1784154890b0d62 0x25c40248cad01b6 0xdc41a380370246) (w 0x840368b6f02f6 0x89e358817682ab 0x55447f89190d46 0x1b41a380370042)) (q (w 0x5565b7801102f6 0x11c42d985b10cd1 0x11e16880db008e 0x2d1c33a8ea70091) (w 0x1cc44ad89650e7e 0x8409181271bd2 0x440bd806d006e 0x49c42c422996de)))) (q (q (q (w 0x55411488ff01b6 0xdc010806d068e 0x29ec5b7801102f6 0x2bf45dc859e8043) (w 0xf44556862d0c5e 0x46008865b0042 0x2d82010c45b0145 0xd1c206403789a6)) (q (w 0x1d043e2826e80db 0x136c51f86cd075e 0xc0c00286a309d6 0x49e1b88675068e) (w 0x2c1453185bd1c01 0x17f45514155868e 0xd1c656800b0092 0x1a22114c6750246))) (q (q (w 0xc3a137c3511cb2 0x1c944ad80470b12 0xb441a386a303ba 0x11e00680930246) (w 0x23241db87e70e71 0x1a2c2de84d309da 0x2e3c3e5896519de 0x235c413892d0cea)) (q (w 0x1c34586800111a2 0x31220eec0110c92 0x312a178c8cf069a 0x29e4000835317ba) (w 0x19d4178865f16fa 0x204c12b87f085e3 0x2722185c087010a 0xf74238899d0d26))))) (q (q (q (q (w 0xeac5d0843b0926 0x38418583ed07d6 0x18c4000890509da 0x2df453c854d0a9e) (w 0x2ffc4a5866f141e 0x261c4ec88bf11a2 0x1eec3e087470d9a 0x159c11782f10f8a)) (q (w 0x4428c817b03ba 0x262c1bb885a85e3 0x2df453c80011216 0x146417888d70cbe) (w 0x262462442f182f6 0x23b4187c8bf0617 0x20d4419865f16fa 0x77417888271076))) (q (q (w 0xbc60bd85190022 0x262c60d83871209 0x23c1b888ed106a 0xc8e0bd80010022) (w 0x364c64e8e851bfd 0x440438cf91346 0x19b431b8ccf0e1a 0x168440843258c9a)) (q (w 0x1fa44ba87b0865f 0xfac65f808500ee 0x9ec4a884ad0786 0xcbc1c582090246) (w 0x28bc3e987470bc6 0x82633a89ef0f9a 0x8245ff8c491251 0x27bc3e58965064a)))) (q (q (q (w 0x333c2a6854b0a9e 0x19d4191866f0e1a 0xbc40bd85190022 0x2a040c382ee8413) (w 0x9ee1a682d10056 0x35d42a683251031 0x4337854b0a9e 0x1d1c366896504f6)) (q (w 0x27c41a687d30f96 0x82449d883b06e2 0x8260bd851905e2 0x364a13dcd8910b5) (w 0x19bc0e3805f0a9a 0x242a178c819064e 0x27f4091810712a2 0x1934667866d1232))) (q (q (w 0x9ec19b83470002 0x1f4c3e68747145e 0x216a13dc51913e2 0xd1c06d832383ae) (w 0x2df453c80011216 0xbc413d88d70cbe 0x9ee104817b0a32 0x25441ce8121150d)) (q (w 0x37d446542f181b6 0xbba192c853161a 0x312a178c0db05e2 0x233a193c8c9161a) (w 0x192c53c8a0f1526 0x312419282f1064e 0x1b344b28a2f1ae2 0x1f4c3e587cd0e8e)))))) (q (q (q (q (q (w 0xbc60bd827b0a32 0x24a42df865110a9 0xbc45c788d1161a 0x19d413d85190022) (w 0xc3c46742f182f6 0x19343868a0f1b2a 0x5ec28c82f10002 0x17c6c942f184f6)) (q (w 0xc3c4084325810e 0xc944028813161a 0xbc4337854d0a9e 0x8240bd85190022) (w 0x398400042f184f6 0x283c1ac8d94864f 0xd1c000864d0e1a 0xbc613d817b05e2))) (q (q (w 0xd0640885b51221 0x168440985b51225 0xc9c3868ccf0682 0xd0628c80110002) (w 0xd461a3830b13e1 0x19bc0e3854d0649 0x36c5a7890486b7 0x21644948813018a)) (q (w 0xd441ad808f06e2 0x14640088341068e 0xbc413d820902f6 0x9ee31b866c8413) (w 0xbc61b88e9f0015 0x2c2a104c9a50411 0x9f452f82a104aa 0x82212ac4651982)))) (q (q (q (w 0x154c64842099772 0x431b827d9346 0x2044337808f0cda 0x16843258a0f119e) (w 0x1a141ed8011070e 0x26941c242a18bf2 0xa8629d82a10683 0x23c000870d065d)) (q (w 0xcba1a8c0111026 0x204c1a8816f0c92 0x5be4d2817b0022 0x20cc0e38bad1d85) (w 0x214c3228911131a 0x233c4818a0f0c5e 0x6bc4d6432f810e 0x119c1bb852f0fc6))) (q (q (w 0x1d240878325108e 0xc9604385f90ee2 0xc940e38b8b03b9 0x2c341568df51196) (w 0xba41a385a1065e 0xcba0eec17b0bf2 0x774000870d0b42 0x24f441941dd82f6)) (q (w 0x1c344b285a11206 0x29b400083270f96 0x8242f181dd011e 0x21520eec17b0cea) (w 0x333c41a8913131a 0xab60088001064e 0xc960628e270ba9 0x215446889e11225))))) (q (q (q (q (w 0x327447388091bea 0x71c02f8771175a 0x24141748325010e 0x1a4c75143258022) (w 0x43c004803d11a2 0x32743a48bf50222 0xba404380110ee2 0x1fc45f58854807b)) (q (w 0x1c3c01e81a50396 0x13b454087c50e8e 0xab41a38325106a 0x5ec0b781dd120a) (w 0x2ccc00882a1134a 0x9f4000403d8bf2 0x2eac3e9870f11ba 0x235c31b891910b6))) (q (q (w 0x2ee46ae8a79180e 0x43e4d2817b0cde 0x18bc0f186451709 0x27643368001149a) (w 0x1f0432e8ccf0d9a 0xeac54089190f8a 0xfb41a684ed131a 0x71c2aa883b10b6)) (q (w 0x242c33780870022 0x26940bd8bb9021e 0x2b9c01d876282df 0x4432e86930132) (w 0x77604387490ee2 0x2eb4387880911c1 0x2ff441d87d3064e 0x26940bd8087131a)))) (q (q (q (w 0x246464e810f1216 0x2ee4104816f03ba 0x2062087cbb910b6 0x2ccc01e810f1772) (w 0xccc27a8c76807b 0x192c07a8898821f 0x35c42d0885482df 0x216a0eec3470e82)) (q (w 0xd1c13ec7411ae2 0x296a150c01103ba 0xbd417786890ae6 0xa8451f89c312ca) (w 0xa861a3867501b6 0xab61bb87b51ae1 0x24a4192c92f10a6 0x443248bb90542))) (q (q (w 0x233a150c17b068e 0x24a44978327811e 0x23c1568846865f 0x10344684351868e) (w 0xd1c06d801106a2 0x35340938a7086a3 0x36c1a8893b11ae 0x12d21a8c3470cea)) (q (w 0x11bc32e895b05d6 0x353433489190e4a 0x235c2b082d1008e 0x19d406d8011126e) (w 0x82401e8351068e 0x2ebc4b281dc808f 0xf40088351008e 0x283c5dc83470cea))))))))) (q (q (q (q (q (q (q (q (w 0x11e01e817b0542 0x156c0d4833704ed 0xaac05685090b96 0x197443f837105a2) (w 0x1abc50786670c66 0xf410480470c8e 0x2b60888980808f 0x235a0d4c04b119d)) (q (w 0x19d40d485a10096 0x12e2388e5110aa 0x244448985a11231 0x2ee44d2817b0096) (w 0x19343868ccf141e 0xf400880470002 0x240c2d0890a808f 0x44482870d1772))) (q (q (w 0x6a60088b708097 0x2c3446481b71099 0x241448581a91206 0x12e02580010022) (w 0x12a0eec3711109 0x2d2c464404b9772 0x1ac44858277811e 0x4678817b0cde)) (q (w 0x12c47f865d199e 0x11e0088047120a 0x2a544f281db021d 0x12e325847b118e) (w 0x43e3258a0f108d 0xdc400582ab105d 0x1d1c3878d71021e 0x12c1a381910f8a)))) (q (q (q (w 0x13d405184510a06 0x82401e800109fe 0xb341244191808e 0x2f7c13f8095045a) (w 0x221c6aa816f07be 0x6446388c3907fe 0x1a143258a0f0022 0xf3c228850303b6)) (q (w 0x13fc27a80a3087e 0x1f8a04acc3b008e 0xbb20b7c8d704ae 0x1c3c0b782d10016) (w 0xd1c54087c50e8e 0x6cc71541918d0a 0xa861ac88d0845b 0x8b45b042ab91ae))) (q (q (w 0x451283370556 0x21403b83ff0322 0x441f583f5197e 0x134c0ed864b141e) (w 0x125c003878e8323 0x6441e7809508fe 0x13fc27a80a308a2 0x11c025803d0a06)) (q (w 0x168446840078412 0x29d40c8c8d7012b 0x3141a3832f045a 0x11fc000849d0e72) (w 0x21403b878f12ea 0x11fc10d42cd80fe 0xedc4de873907da 0xc1c1448b6085d7))))) (q (q (q (q (w 0x20ec49781230b8e 0x25944b985eb1232 0x29b42d7894d0e82 0xdc41c8873f130e) (w 0x2ebc49442898cea 0x1d044b28289126e 0xa261b886750722 0x8b60d28d6f0459)) (q (w 0x20ec176c5a11065 0x8b41448bff069a 0x1a1400280110556 0x283c00882cd05d6) (w 0x8b60ed804b0c96 0x16d2144c64b19c5 0x367451f89651a92 0x25c402487310192))) (q (q (w 0x24ec48c81230016 0xb441b883470cea 0x23c11489128557 0x419781910556) (w 0x10c03b82eb0512 0x8b44ca89350f1e 0xf400881db000e 0x12c3258a0f000a)) (q (w 0xd045dc8209008e 0x4442a40078a76 0x12e2d08912808f 0x13842388c7b0bf5) (w 0x88448f41918cea 0x6a448141db8022 0x82631089e28353 0x7dc7428e1f1971)))) (q (q (q (w 0x21c0088cb10492 0x3a8c00789fe8443 0x221c31b859b16fa 0x8a64d783b70022) (w 0x282c1a389e11085 0x2c3444a8229018a 0x8a6251889b10c2 0x35a20e4c5070391)) (q (w 0x11ec553422d8a1e 0x6945d642898cba 0xb3630f8cd68557 0x35ea197c3cb0ce5) (w 0x1e2468e4351820a 0x11fc31f83e307da 0xd6632a83b70932 0x15641adc14112c1))) (q (q (w 0x78428180fb077a 0x6ac3ef88231002 0x227c0d281af034e 0x51a0f0c89b0caa) (w 0x51e3428823048a 0xbbc4548227113d 0x228c1a3808f167a 0x89e16880c50022)) (q (w 0x51a0cbc11b032d 0x2ea0a3c823034e 0x1ba437384db12b6 0xc1c0a98c2b0696) (w 0x1f6a05dc1ab032e 0x7740008107048a 0xdfc06286850236 0x282c1a38a74832f)))))) (q (q (q (q (q (w 0x226c06281971002 0x69c1118800832f 0x65e44d81970356 0x228c08d837f0175) (w 0x65c06288970022 0x3e411380008177 0x65c0a380bb1002 0x41e08380008177)) (q (w 0x46e3428245068e 0x178c0a3c0111145 0x14d422b41979152 0x89e59e88428447) (w 0x333c00043079156 0xcb2183c30706c7 0x48c1c3c8950cbe 0xa344b3438d8222))) (q (q (w 0x1b4c1cb862505a6 0x1d14177826b09ae 0x1bb451f86c712b2 0x7041a386e90dce) (w 0xe762458b38872b 0x39cc73b8111070d 0x3e400043878c9a 0xee61a3876a875f)) (q (w 0x8ca113c2271415 0x91441181bb09c2 0x13841dc800101f2 0x3e606288ab044e) (w 0x138433a82131085 0x149c1e642279156 0x46c4218d7106ee 0x200445582271136)))) (q (q (q (w 0x300c00040f981f2 0xe5427286c6844f 0x9ec4d142338dd2 0x5621dec0010c96) (w 0xbba1cac1c1072a 0xe5c146826b00f2 0x135c58040798722 0x13841c343cb8cee)) (q (w 0x29e21c3c00108e2 0x226c00082290d6a 0xf1c0124229870e 0x9629181b11006) (w 0x225416e822505f5 0xe3401284e9008a 0x432682291002 0x6c400888a3112e))) (q (q (w 0xc1c44e8843167a 0x2d82012c8ab01f2 0x1d7c0004045868e 0x89635889ba81f3) (w 0x2114c13b18e5 0xbe400041f383e6 0xbf617e800085f3 0x217dc2fb0001)) (q (w 0xbfc00041018202 0xbde17b800085ff 0x2085c2e90215 0x3c400041038206) (w 0x3d607a800081e3 0x2084c1090001 0x196400043878c9a 0xf5632b8000879b))))) (q (q (q (q (w 0x20fbc1f70001 0xb7c00042dd85ba 0xd5e1ab800085bf 0x7fa0fcc1f90001) (w 0xba410241ff85d2 0xf5e4d18000840b 0x21edcb2f0001 0xd7400043df8d8a)) (q (w 0xfd6564800086bb 0x2206caeb0001 0x2cfc00044159792 0x10ae5e58000882f) (w 0x2219cbcd0001 0x34ec0004437932e 0x10ee44780008873 0x221fcca90001))) (q (q (w 0x33e4000445797ee 0x119e472800088b7 0x23121f8c3f10001 0x32cc000446b85d2) (w 0x11be2ce800088db 0x2245cc690001 0x3844000448d9872 0xcb61968000892f)) (q (w 0x2c52254c2e91c51 0xba471744ad85d2 0x12f64fe80008963 0x2218c4310001) (w 0x194c00044c39446 0x138e2ec8000899b 0x2046c2e90119 0x1c0400044ef9652)))) (q (q (q (w 0x1416174886a89f3 0x2284c2e912dd 0x25d4000436186c2 0x14de39780008a17) (w 0x20c9c1930001 0xba44614551944a 0x155633180008aa7 0x22aec2e915f5)) (q (w 0xba411c456b9452 0x7f60fe80008473 0x80a1bdc37b0001 0xba401a420385d2) (w 0x1f603e8000806b 0x2076c0ed0001 0xed4000412b8256 0xba617489fe876b))) (q (q (w 0x212fc25f0001 0x884000456d985a 0x61c680008443 0x9c24886251681) (w 0x44482438d8052 0x59403a80ec8923 0x143405140ed82c2 0x169448c456f89f6)) (q (w 0x173431d876c8ae7 0x23bc26345819782 0x168448845839542 0x83c1578a9e8b13) (w 0x2134006884e841f 0x124400689128b23 0x8622880208b27 0xaee1bb82bb0f5d))))))) (q (q (q (q (q (q (w 0x12342aa863f098d 0x64c1f183ed00b2 0x1236219857c80b3 0x21b22aac33d0e0d) (w 0x1cfc3a1895916ca 0x186c4c189168b2b 0x6ec38c875b0b2a 0x165627384d90a42)) (q (w 0xa1439480d10bfd 0x25e41b58917166a 0x2b2c30d898312fa 0x14840dd85950b0a) (w 0x31e06385fe81a3 0xf8c11c80330749 0xbac6c5847f0436 0x86e4de8739076e))) (q (q (w 0xa1623d83b3059d 0x354a09fc01d027e 0x192c54a42eb88f6 0x31fc175878f0b2b) (w 0xe9209fc13f08f6 0x52c6f380ef04c6 0x7405a801e85d7 0x142408584b90966)) (q (w 0x11ec31486331aa2 0x94c25b40b5850a 0x2a9c19a814316ce 0x12e45e9801a8287) (w 0x19740a1425387a6 0xa1409f847b0287 0x14cc05a87e48967 0x142c05984b9003e)))) (q (q (q (w 0x5e2598285002e 0xe8c69c815b07d1 0xa1423d833505d6 0x52c13180ef1bce) (w 0xe8c09d82528167 0x98c05986290932 0x11ec0a58de701de 0x3cc0a140b3850a)) (q (w 0x4fc23d80b3002e 0x14aa00bc3a1050a 0xa2405140b38cea 0x165400b84ff09ea) (w 0x2d61c38a94802f 0x1d6a01bc337006d 0x35c0a687291a7e 0x24e0068092827f))) (q (q (w 0x50e314863905f9 0xd52073c5e501cd 0x1c3c1c880090642 0x5a2004c3710e8e) (w 0x213a0adc2d1068a 0x1c4878253809a 0xec14181fe850b 0x18dc756876d110e)) (q (w 0x4466f42898c6a 0x283c46542eb913a 0xcd659e884e8643 0x15ca1aaca1f07d9) (w 0xbac48844b38d62 0x37c2175c14b007a 0x12cc337430b8616 0x12ce0088913113a))))) (q (q (q (q (w 0xf7e237895707bd 0x1abc31a891b011e 0x2464337866d1196 0x19242598bb9161a) (w 0xbae008891305d6 0x81c0e18a110fd5 0x243c1688cc702aa 0x192433a837105d6)) (q (w 0xee20aac68507be 0x26e40aa41998332 0x13840cc41558c92 0x29e447f888b0333) (w 0xf7e175890f0296 0x70c1438b5b0725 0xb1c16087eb0256 0x121c110412b8552))) (q (q (w 0x5541ef86290256 0x243c1b886850d66 0x2a34425412b85d6 0x119c54083f10f76) (w 0x4ac47f84ef0202 0xf7c31c8629121e 0x1a1417586b302aa 0x327c27088fe8257)) (q (w 0x18dc314890f0256 0x243c19a82eb07be 0x2442095c66f05d6 0x4448985a10862) (w 0x16220aac0891232 0x1c3c132422183f2 0x30c447c87d30552 0x244c04385e3109e)))) (q (q (q (w 0x554175890f0022 0x4ac48d80891232 0x191c19a891a8257 0xbac487866d1116) (w 0x4ac46581558cbe 0x12e008804a8257 0x22448c42659232 0x227400889130b4a)) (q (w 0xf7e48d812b0727 0xcd6175890f066a 0x13c43f581c5050d 0x258c3e9874709a2) (w 0x2c840aa88cb041a 0x243c008891307be 0x694095889d05d6 0xd1c1ce4155909e))) (q (q (w 0x246a1cec4e10772 0xf921efc9190112 0x232c1bb8963041a 0x116c08880fd1096) (w 0x4448983df01da 0x4ac44e82eb121e 0x22742d2833502aa 0x3b609580111226)) (q (w 0x1f2207ec3af02cd 0x4ae4d789d30b36 0xfa420d84350461 0x18fc1db86550aee) (w 0x26bc4e9859b08fa 0x30d4051412b8256 0xedc4de84ff1b5e 0x26bc3c780750e72)))))) (q (q (q (q (q (w 0x28e32a812b01fe 0x2e020aac4551869 0xedc21a82e7150a 0xfa409587390832) (w 0x3fc4d7878f00ea 0xb9e1db812b0caa 0x6e622681b90a91 0x1e3c03a82e707d9)) (q (w 0x195407f83b7135e 0x1d41d242e78256 0x1412175c3ed07c6 0xe941d483e9010e) (w 0xedc20a89af13a6 0xcd632a812b01fe 0xf7e33786130491 0x10541ef82890cd9))) (q (q (w 0x26bc32a80ff05d6 0xfa4030812b13a6 0xcd41db82e700ea 0x53c2e68ac081ff) (w 0xd4c63a412b8a2a 0x15dc307866e829f 0xbae1db865505cf 0xcd631a86550cd9)) (q (w 0xbae1db83e305d6 0x1fc0198035098d 0x183c6024035876e 0xcc01d83ed0af6) (w 0x274c0cd8c93076e 0x12bc33640339926 0xce17586550066 0x1c35882891375)))) (q (q (q (w 0x1ab430a403b876e 0x10f401d84010b9a 0x4475183dd07c2 0xce1db82eb0066) (w 0x1dc2e787dd0a29 0x131c36782e90c7e 0xcc00782390aba 0xce07f83b70caa)) (q (w 0x18fc23f87890215 0x195401984990936 0x6a019c0ff076e 0xe9c2e780771a96) (w 0x24d431f847d08d6 0x19544e984990de2 0x26d201dc033076e 0x8c423583a708a6))) (q (q (w 0x66e1db89d308fe 0x8e600d84530c0d 0xe941d482e707c5 0x274c0cd84c701e6) (w 0x143427d82390caa 0x66e1db80330076 0x13ec0cd803506a9 0xce1db80330076)) (q (w 0x8c411c84e307fd 0x280426381410c7e 0x64c32a89d3020e 0x4aa01ac3b70066) (w 0xe9c1f1853708ca 0x274c1d283fb07fe 0xd41db80330326 0x8e422e89da806b))))) (q (q (q (q (w 0xcc27c83b7006a 0x276c19a82e6806b 0x64c27c8035080a 0xedc32a89d30066) (w 0x11fc23e82308067 0xee09187a0806b 0xea095c5f10c31 0xee0da835301a6)) (q (w 0x363a0a7c4e9029d 0x1c40aa419381e6 0x25644c389dc80e3 0x11b407a878e82ab) (w 0x16207ac0331926 0x1c744d4419b8042 0x14842f189dc8463 0x1b9c11cc959130e))) (q (q (w 0x33b4279428982a6 0x1e1456b8d3f0fa2 0x178c0aa84a71a1a 0x227a173c51f0a42) (w 0x266c11342e9804a 0x188436682390222 0x335c3c8878506ce 0x178c0dd85430f8e)) (q (w 0x272c19d823085d7 0x1f441c8826d055e 0x178c0608377060a 0x444518897114a) (w 0x30642185230376 0x208a09fc13f05dd 0x9b61a884391676 0x9b42d084c71141)))) (q (q (q (w 0x145c00b88a9113e 0x197423d80111146 0x1c4382426d9086 0x228414d86d5076e) (w 0x227c2f185a111f2 0x228c28b80171152 0x197413688430022 0xc1c00b889e80e3)) (q (w 0x1f1438b407180e2 0x9b633a86cd139e 0xab2183c6b10eb1 0x444518a31048a) (w 0xa6c4fa43359156 0x22a44d288ab066a 0x6944218071113a 0x4b40ad4307860e))) (q (q (w 0xafc454433586de 0x33f451088ab0d62 0x208c1a28335112a 0x72c1de81c70fbe) (w 0x22740d283071002 0xd6a15fc84300e2 0xa6c08d824508c6 0xddc32583050722)) (q (w 0x22745fe87d30e8e 0x317a08dc8ab00e2 0x65c454811b03c2 0x15642ad86af0d62) (w 0x444518487057e 0x320208dc8430a76 0x65e0d38bfd06ee 0x140c4558823048a)))))))) (q (q (q (q (q (q (w 0x2274421811b0a02 0xabc2eb411b80e2 0x21dc1a4833b11e2 0x1e142a384450e32) (w 0x9c20f0c1bb0e7e 0x1c64069834514fa 0x187c1b38947044e 0x2e3c35581110c42)) (q (w 0x7844ac898702aa 0x178c17584e709b2 0x225432f85171152 0x228c44b88a504b6) (w 0x94038889d0022 0x1d1c06041558376 0x444518a370fa6 0x227c0388727113a))) (q (q (w 0x3066ae89d10236 0x3040f0c0891151 0x30608d889f004a 0x228c1de81b71085) (w 0x22a444a850f0022 0x9406088230112 0x1c444e811b113e 0x9c412d880084e3)) (q (w 0x227400888a3112a 0x9c608d889f00e2 0x197c4dd86ad1985 0x9400888a304e2) (w 0xb3a157c11b113e 0xabc1db888b08d6 0x143c138865f045a 0x227c01280c11046)))) (q (q (q (w 0x55468b40c18236 0x33c4445889f0406 0xedc06085190cbe 0x227a08dc0ff1002) (w 0x225412d82f10336 0x3fc36f88010236 0x444518861076e 0x30428c8071113a)) (q (w 0x444518c5f0bf2 0x15341ac407183c2 0x9444f866f0a96 0x22a2060c0c100e2) (w 0x19bc358811b8b42 0x228c0388025113e 0x30445040718022 0xab4421407180e2))) (q (q (w 0xebc67b829a8183 0x71c44a808f1992 0x227c0608801161a 0x2a04276882309c2) (w 0x226c45f87cb12ca 0x34940fe40c180e2 0x2e020aac1c7075e 0x2ec421419b897a)) (q (w 0x2ec18488948177 0x30419b83470336 0x3066fa889c8177 0x1c444d80bb0126) (w 0x66e01286988177 0x2ee05d88a90cd6 0x51a0f0c3771085 0x36c0f840bb8176))))) (q (q (q (q (w 0x37d4731889c828f 0x263404940bb8176 0x5e60bc809283e3 0x3840fec34514e9) (w 0x34443e34203912a 0x178c05d81c109a6 0x1c454d8d431152 0x78400888a3004a)) (q (w 0x9c624f809283c3 0xa6e0ce8df90ec1 0x120c36c81370185 0x1d465e80388187) (w 0x1d840c780c28073 0x30e05d80390536 0x67406180391a61 0x13f428882c318ee))) (q (q (w 0x9c444e80251a86 0x21840c08b0d112a 0x200405d80711136 0x80c1b1403983c2) (w 0x2a6c038889b161a 0xe441185130376 0xe629d80bb00e2 0x2061cb2d05fd)) (q (w 0x20044a8848f018a 0xcdc122834702aa 0x270c4b28a2f1502 0x134c5c787cb0f9a) (w 0x228c238800d0176 0x227c32486750022 0x1c444d80930072 0x270c4b2802c8003)))) (q (q (q (w 0x2742016c09308e2 0xb43e58973161a 0x19d405d84d30ad2 0x14a400888a30126) (w 0x1c444d80010a5a 0x30401c889f03f6 0x31dc228841c8003 0x218428384f71c32)) (q (w 0x46a01cc00100e2 0x228c299855908ca 0x386400088a11736 0x65409b87610122) (w 0x58469881c70072 0x32e201cc1c71a62 0xe400783d300ea 0x2ada01cc00100e2))) (q (q (w 0x22a400088a10022 0x227c0128d4300eb 0x350c01240398072 0x75c2838af8804b) (w 0x1ac406d834704aa 0x226c0008011016a 0x119401c880100e2 0x350c4558025113e)) (q (w 0x24619b82fa8073 0xe603a80391085 0x2ee00886b104a9 0x2ea060c3fd04a9) (w 0x14e205dc00100e2 0x30405d83f90a0e 0x4454d800108ca 0x1d401c80710d62)))))) (q (q (q (q (w 0x1c401c8a9b05d2 0x3540d98ec08073 0x2ee04984ed08e2 0x1c444d800d0335) (w 0x3841b140c180ea 0xe441180711136 0x35fa06ac0c1113a 0x124c312861f0bda)) (q (w 0x3b3a08dc6bd149e 0x1ac4276811b02ee 0x3544558245016a 0x1d40128d43113e) (w 0x1c444d80011142 0x30444e80391046 0x962d184908003 0x2ff201cc1a70669))) (q (q (w 0x1a2a038cc491312 0x329c464407596ea 0x15e431d869a816b 0x254a060c5cd0d5a) (w 0x333206ac0d700d6 0x2d9423a411b859a 0x20943a087431386 0x46e0e080db0236)) (q (w 0x4de22b8145044d 0x24440fc84971701 0x5161c9808904ca 0x55600882211225) (w 0x15e40b0c6351701 0x4448985a11222 0x19bc0a2869502aa 0x191c04489190726)))) (w 0x5141428392828b 0x2ab 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1376296),(2,1491011),(3,1843369),(4,8782590399549479636702890232610838),(5,1396163716932083737),(6,16979255381),(8,231),(10,119860593524869),(11,15101255893),(13,119860593524871),(15,119860593524883),(16,131956496613585),(18,116555011227689),(21,4612163430228015972381),(22,1032478868691268590847188967502),(24,1135041811372277800),(25,16175112405),(26,117112150016204),(27,995399429886763040),(28,391843407708020765),(29,37782510923150869070585881),(30,15100878872),(32,2072791),(34,563000534647611424),(35,835614),(36,563010430252261398),(37,117655328301142),(38,53330340913183),(40,309517049934625066598818816032),(41,132506520920279),(44,72543998745044592450879540),(47,8855333459677899071624),(50,1139533865390080096),(51,31133308234798268361678855),(54,563012079519703060),(55,15237402456538739040278),(56,4612194980716456935455),(58,940908182191144301352672788501),(60,435612607086797223265232412327411653541908),(62,138546787024920),(68,2072817),(70,9334737104521325355032),(71,563012082740944949),(72,1098976175545884724),(73,8322211925),(74,1035927977437470774),(76,118208238657671),(77,623995533130296754882104238244),(78,120960709206212),(79,4169401061504629309457),(80,990910129816969369),(81,1080989819751538841),(84,132501352480792),(85,2292187137221279505121098638557206),(86,1396198901773951029),(88,3468267142023198539796),(89,7748189984737403504464144032432159),(90,9298113876332685008950),(91,609140252142318315476731732115),(93,391859900516638745),(94,1842034377115516977),(95,1745107),(96,9335151512112632135844),(97,6896623436806820511134950149881908),(99,3468379716619109343251),(104,2150175606465433765491256347303961),(106,18135842833758628912242693),(111,309519165296514429026660851734),(114,12987070831176628543513),(115,170159961057519631072385306904303373434884),(116,562996686356873245),(118,14362550358),(120,86321663205428),(122,1031442526463115316),(124,103366375022644),(126,720662262310830132),(127,15369674905),(128,117108257234996),(129,86321663090740),(131,117108525670452),(132,117107988668468),(133,5756068780064155664437),(134,51513264173823492832552645276297535510),(135,14294630430),(137,14647012049144898576388),(138,8782592875430665052640259854303257),(141,153825908883381834241826327569535601123353),(142,549486988798189593),(143,2150175607069490846926199471661060),(147,309517050045332552638102151193),(149,8892393607403165581487),(152,2089303612203383391475212316983300),(153,421964425521710937570674693505602948218884),(155,7896062248092404195380),(159,2157984204184902108055627590249609728241708569649328832518),(160,1098998719897116820),(161,135800693096500),(162,139102582915124),(163,767548819398283230912360726549),(164,1585384723088900128),(167,4612122915423555682333),(170,139102582915132),(173,2287643992258695634966),(174,4612190477664437837865),(175,64987105338097116107686033),(176,1876195),(180,2287666511357552099350),(183,96722920826060015606874137),(186,15975159623998408925225),(188,47834460299289),(189,16913277052),(190,1108003719927685270),(191,68725181423645),(193,37783433377473435775156301),(194,309517049565681169678297538585),(197,418464840335408155757371629600),(198,703187724824897537175839735820),(200,37783101291041913840508953),(201,125908376854675),(203,562997786203906077),(204,37782510918663762252046360),(207,2271892346101135253292024943034417),(212,125358553571412),(214,1139528917520195732),(219,4169428079252425056287),(220,12987016787981905403921),(223,34155733495824480477560849),(228,1153045213423575185),(230,12987070831176964505625),(232,127008022667411),(233,1153054011194450085),(234,548888),(235,3468258130974176649236),(236,549490835612499999),(237,125359358877792),(238,562980193548107798),(242,11363757328498919055401),(248,47834460315677),(249,95119098552372),(250,1035945576334688389),(251,92919806599220),(252,125905424130100),(254,247727118711234580),(255,774711505958502453),(256,1026915284316102788),(258,1026915284114505781),(260,1589838292453859348),(263,4169428061659903418400),(265,67076719607839),(266,9445746396615687774361),(269,567044548187584237018620821557),(271,55011880739633654970171446),(273,1085491220020125903),(274,135256105296085),(276,1040449725718012039),(277,1035923583082487942),(278,139102516387973),(280,479136350120297425260026634645980542402589),(281,382498151756759435198178190407809466834964),(282,237502900961340),(283,436899747228737561),(284,15237519568273341603862),(285,4612149942519012433961),(286,309518561313305554164122075180),(287,270246217769058336),(296,25691887514813037763829777),(297,963823652343087157),(299,1441214007192264721),(300,9298127371192272715900),(301,463924093772029977),(303,1098999269652734004),(304,623989487689469876103349305497),(305,1335320),(307,102266259734690),(309,11807303344999421444116),(310,6267574086694400671307309401997365),(311,114859316620756203868667949),(312,436896998315450396),(314,11363685274753373151252),(315,7821982499335591067701),(316,563003285574180889),(317,1999059),(318,1873629393898143769),(323,963856090553565245),(324,279805582297411199889548951572),(330,463922442357063727),(331,14905469169393964777511),(332,3579082729298287919126),(334,1035927981732978822),(335,860284847150874779),(336,1035953270835519542),(338,64685353331873199069519897),(339,462804790350093481308189430282136003452934),(341,86321931526177),(342,4612194981814156386329),(346,1031444175731146949),(347,170158797820741759823898041300432493740062),(349,37783101250489172537630737),(356,563003285439946777),(357,85772108308513),(359,120960574963908),(364,2287662006658413101076),(365,262462330902642123870004674578),(366,12282388532),(367,12550823988),(368,210015110283311),(371,1382800027553107171486676273618595041859829782),(374,1026906484531585052),(379,103365100077108),(380,1098981675118133300),(381,1098981675118002228),(382,1098976176620339252),(384,4612068857384754651165),(388,1499188),(389,4612194981816908103740),(390,64685353331873199203721241),(391,4612194981816908365884),(393,562997784928837649),(394,16107962493),(395,104465886920854),(399,563017030140936221),(400,134154780590134),(401,72539681670921615300567060),(402,72543961455181947019427865),(403,68915486895888775976353845),(405,126035017979635242799349786),(406,9076897063189559279668),(407,968387732492722311),(408,69521647307025666718875780),(409,999920077985456290),(416,15100510304),(427,103916399468596),(430,851275997957562420),(431,279245718563242001),(432,9335133490566223077428),(433,1761332),(434,29319661138379748885602326),(436,4058720597062372016160),(438,4612122915423689973777),(441,175925014814737),(444,210013029621815),(445,1013430326977044532),(446,549495783079452719),(448,1720435537103675423),(449,4259612494375747470105333765986047986839797804),(450,16912449632),(451,2007092),(452,720660062951161872),(453,1441214006856720401),(454,841892317138354110433968857093),(457,139102583586902),(458,170158797820741757707687475583432677031944),(460,80273342496835),(461,32040223973969267557703684),(462,15385615950514420883509),(463,1139527814249865237),(464,120960709206164),(465,887298196832829572),(466,896305396087570564),(467,950348591616016516),(468,124804368744580),(471,86321931657268),(472,16913399905),(474,7822090597270244720668),(476,563000536660877332),(479,563000534982983711),(480,1026937276964839556),(484,32040297760945562395926534),(485,4612122919274396745760),(486,16443416628),(490,16443547700),(491,990909030103982132),(492,4612122915425703165972),(493,1098981675453677620),(503,270246217769156628),(504,73752887513514847591628852),(505,138546787393569),(506,100616321007668),(507,15053020595190753755202),(509,923326993851793540),(512,1135030266232430748),(513,495449291163623449),(514,986377388634980484),(515,3579091739246187642912),(516,4612122919272450531353),(518,17181368372),(520,16980386007),(523,1098976177224319028),(528,37783433305411993446514748),(529,1135037413527888044),(530,12987016787981436035104),(533,124807187562548),(534,1013431976714248337),(535,68725987049503),(537,124805576818740),(539,117112082309172),(541,7859114711802325475380),(543,959348643239198748),(548,12987016787980898795549),(551,14610325754071686414352),(555,104465886666804),(572,1540282755445891091),(576,138552828133500),(578,5838921759),(581,117108995465268),(582,9003042540048075620404),(584,14227914836),(587,135802303840308),(592,14906410421715749642272),(596,8264825944947502260245),(598,702645110458195989),(600,8855121764102300934165),(605,4612122918174616641565),(606,135802303709236),(607,6308091860250353609142682482032660),(609,1098981673708707892),(610,1080989262411522089),(612,9076807008792956420246),(613,29319845686869884097708052),(614,139102516387892),(615,125351238328361),(616,1441205210763829265),(622,1135032458745274409),(625,125909249073204),(632,423371354012958752),(644,5756068781163868618805),(651,139104731668693),(655,34155954870289456265691158),(671,4612235513110284541984),(672,12987449133546267705376),(680,117110606028852),(681,9297843628468399939605),(682,1842040974185308206),(689,186922681524277),(691,15436906723),(693,1080950232232017972),(694,9003002017000365203508),(695,1080985420899664029),(696,210559631171616),(701,129757741613220),(703,3800412115392620994589),(704,9445872508951535845564),(705,93095737737042833294401586),(706,1445708812538994720),(707,1080981019094589574),(708,1026938370368790614),(712,139102583947294),(713,1139537163924963430),(730,563001636306739225),(731,36876406926329292692013126),(733,4612194980714644955184),(736,12544348973408069525572),(744,563009333357953084),(745,1035883995898282037),(749,2271904725501417417617634327117868),(751,9445818456959310586071),(755,436896996302168086),(761,15034212557),(763,131407076245678),(767,3468379716618840866835),(779,14647097636781151133702),(785,132506252443808),(787,1927607717301207090),(789,1035911484763054104),(802,999917328870596761),(823,256),(832,1013396238090027155),(840,1711436585126035509),(846,14906410421716219428896),(847,1387155418434150425),(859,138546787524649),(860,28412966742131483441569812),(861,309514329740872973494287368224),(862,15790975927630359339028),(863,1035953268821663768),(864,1823994134176776196),(867,15385147558008749203476),(868,228702579818528),(869,37782326446705681499455508),(870,3547445),(872,19948751844240868136501252),(874,125908847091925),(875,3350797),(877,277330607474187983474303238160),(878,1769972931565568044),(879,139102919499972),(880,3925099952609621029030692009547774545323360284),(881,2629943),(882,435579043897361968613270922093486078681105),(885,29319919505397767626555414),(886,3514649),(887,3547417),(889,3219739),(890,1035953273653952553),(891,3318043),(892,3350811),(894,3547421),(895,1008892084880678937),(897,3547423),(900,118210789040281),(901,4612181466069284307014),(903,3547447),(904,116560514154520),(905,16980517047),(906,139102516387987),(908,14942340130748496445506),(910,1842030525603495980),(911,8265109703064537825376),(913,124826092304153396034289690),(916,1787965337157812228),(918,210014103674911),(921,3137847),(922,8855396506223854534768),(926,80273342496875),(931,3547457),(932,87971199082632),(934,563009330606374944),(936,1139543212245663908),(938,262474421489161483201370275844),(941,14610298737421724516418),(946,16913400032),(948,4612194981814290841648),(949,4612100396326377136148),(950,129757741859012),(958,954843394345042004),(960,945823066051981443245023969324),(961,1134987379439861884),(965,563009330606235673),(966,1540340480276619286),(967,131951194325124),(969,963850593599782998),(970,819735405523927094),(971,3449191),(973,1035908187637710950),(977,684627416702812184),(980,29319661129369800717606937),(981,1441185969176182829),(982,1008886589873487968),(990,4501501001627026997318),(991,138548934582325),(999,37782510945682611237027871),(1022,116560514719828),(1023,450654305036616297564489834521),(1028,6752237998240103989380),(1035,1720442134777831503),(1038,10469777441),(1042,6490650879657526347626970867998752),(1045,1010196854899879905402200621122),(1051,7181353014),(1052,277331515939669825596911108140),(1056,80273342496798),(1074,9003002016996808245361),(1075,25569353822),(1079,9298240002968560173204),(1081,37782732275078601778831408),(1082,15089828501747556081668),(1084,562997785398599705),(1087,1139528367697477686),(1088,1013427028241186973),(1091,117112082825364),(1093,2015284),(1107,1711436585125765173),(1112,76171329727819428086292676),(1119,1720443784716410974),(1145,73752776990681340564414612),(1146,123708212650120),(1148,60479649480735),(1150,26296424243129542303277076),(1163,222108462866476),(1178,1098999269652930707),(1182,1711436586065502237),(1184,8296352310013454361379438493581316),(1188,1139545960688123991),(1190,210015110283326),(1196,3383639),(1197,3383607),(1198,18740379517029239962648584),(1199,18740379584583234373206036),(1201,1720443783642275871),(1202,3416445),(1205,37783433323428041827393568),(1206,1139527817807241369),(1208,26296424243129542303227924),(1213,227055459819542),(1214,175925014896672),(1219,3383679),(1220,3137917),(1224,279245718563225617),(1225,47834460512287),(1234,2072801),(1237,176478999003198),(1240,100061396803607),(1243,84628017354219986402648089),(1245,17181884629),(1246,125909182669013),(1248,15089733919008555704326),(1249,3416405),(1253,3514721),(1257,15369674915),(1260,3449173),(1261,13960249479),(1263,3468379728164182761491),(1267,210015110414398),(1268,1080963973039702057),(1269,1035953266204901417),(1271,210014908956727),(1272,210015110283319),(1273,3137857),(1277,689132662241525788),(1280,117111746961556),(1281,175925551824928),(1282,7895909108658213396501),(1283,1080990369439285289),(1287,1999031),(1289,1026920777511256105),(1290,7564052382712339865754),(1292,8855126288044705611828),(1293,262470492037476332793191841836),(1294,123314344747336099095494722),(1296,17181614263),(1299,968383332164452484),(1301,14429634695),(1302,25692699239116721896062996),(1303,3449175),(1304,1013431976714281105),(1306,1139528367697231896),(1309,10330559516384881221654),(1310,860288146155643045),(1311,3416373),(1312,3578947602616963858461),(1313,1153055661132480566),(1316,436896996302168089),(1317,495447640218402848),(1322,210013231210558),(1324,68725986746397),(1328,1499315),(1330,9445872512251077558460),(1331,954831846989529141),(1332,1860038328989499414),(1333,1153045214429700129),(1334,210014909087799),(1336,1391681012522254396),(1337,1441205210763927581),(1338,270246217769025556),(1339,1711436584387518493),(1340,2015445),(1344,208915598639164),(1349,3121463),(1351,4612100382582146220070),(1353,9298271534214339633365),(1367,10201341985),(1368,3137879),(1370,1396146124611698719),(1372,4501428926438655279142),(1374,1711498158918287452),(1375,11806479219254102499369),(1378,1878069772278399036),(1381,1265564827444174880),(1385,3121495),(1387,3514711),(1389,118211795779732),(1390,563003285574426694),(1392,170427993727014),(1394,2072822),(1399,1387199398496583700),(1400,100616052613255),(1401,3579091739246321958944),(1403,17181884645),(1412,1026943867255783465),(1414,1876151),(1415,968374535937269895),(1417,4612194981814290841641),(1419,3121493),(1420,4949474988139360190908788021829652),(1425,563000536660877337),(1426,309517049860838085356178350126),(1427,1085498366040080493),(1429,15385147574503101579341),(1432,1441220603456757785),(1434,1783483730447679532),(1435,4612122918174616682551),(1436,15385147560759206117436),(1437,53329870970909),(1438,68725986730015),(1441,3579051186508106293273),(1444,1026937270857162836),(1451,132505447014536),(1454,27808430166941764950343700),(1456,563000534983172128),(1458,3449113),(1465,9076622340863711936647),(1468,8052809885368284702762095335383058),(1471,208915598762037),(1472,2015461),(1475,134702926586006),(1478,4612077878328240087065),(1480,125908376912020),(1481,1108003719927357575),(1487,954810955395702807),(1490,33551491928950896100589612),(1492,91819959591047),(1494,87971467567237),(1496,210021687746685),(1498,17181868243),(1499,87971199107205),(1500,1974497),(1505,1035945576267300947),(1515,138550679928919),(1520,1108016912255041711),(1522,1441220603255398417),(1523,131951059410985),(1525,11806425146919502471185),(1528,8412372896833289904169),(1529,562997787680301078),(1532,12544348966810663952413),(1533,4612077864583539458079),(1535,1135033560404377661),(1536,1720443782971244575),(1538,17181630677),(1539,1761493),(1540,1396163716931960863),(1544,36876037950897827520856105),(1545,1139536064413335652),(1546,15384967400829514850324),(1547,123314603042287727034376258),(1551,4612122919274463871008),(1552,436899197338763296),(1554,1135032458745356391),(1555,10330559504839942021139),(1556,29319919527918514005606420),(1566,1720545485649223727),(1567,562997786203906073),(1568,1589822349669490710),(1569,240188780772685948737334542358),(1572,1711436585461653564),(1574,208915598762076),(1575,208915598639163),(1576,210014908588079),(1578,72539681652918763341316112),(1582,25636462686),(1586,130857387729111),(1587,1085476375001964680),(1589,14094897806459651350560),(1590,1819512527466668073),(1591,108312969494662),(1594,4612122918174616682528),(1596,2271899778577775274351287710793772),(1601,549490835746947104),(1602,4501428926438923567133),(1604,4169459609949992108064),(1605,436896996302127129),(1607,138546787393631),(1615,604179122219481683581312147508),(1616,12987070831177568526368),(1618,29319919473846178935898120),(1622,270246217769156630),(1623,1720443783642538039),(1626,1080990361923133481),(1628,1026937276561686660),(1629,132504439890055),(1634,1080990361252044841),(1636,4612194981814156582960),(1640,1724926489730007071),(1642,8523395679379461947524),(1643,4501501003276764282912),(1645,1135042362404110560),(1651,108312164221061),(1656,16980558049),(1657,1387164214124453908),(1663,9445872513900143747292),(1667,968374535937269908),(1670,29319919527919614859411478),(1681,968361891083649159),(1692,1108003720128938134),(1695,1585320401457225760),(1697,16980517079),(1698,12617964804669589348377),(1702,1387141674270367764),(1703,170427993702422),(1705,120960574963845),(1710,1745079),(1716,120960574529669),(1717,3210116305033915244569),(1718,135805055705252),(1720,175925887229977),(1721,208915598639133),(1739,15369691319),(1740,1157541660789178452),(1742,131956831281231),(1743,1013424827337719824),(1747,1080990369707851817),(1748,4612181467719021535264),(1753,76473413523137769741950997),(1763,4949474988139360298996830359486549),(1765,1720435537305329726),(1781,1540278906819698713),(1782,1387137825308483604),(1784,1720443784716410942),(1786,1876183),(1789,114362498097297),(1791,1035945575865442455),(1799,1842030525804879918),(1816,8412399899736201928725),(1817,725163654659670032),(1820,8264848494286016135264),(1826,1035911484762562584),(1831,1062184593820167800035664404501),(1834,12214329398),(1835,1720442135448633391),(1837,1720550987703746607),(1839,7748135512656108407471392260833324),(1853,436896998315450393),(1860,77682819061745439835922596),(1861,1860053723897454654),(1862,1873531533537984534),(1873,1035945575193837702),(1877,588028202835370778104799794103038349844486),(1878,135805055565988),(1880,8264704347757697712150),(1881,74356280534697629862477956),(1886,2287666498711490560008),(1887,2292187139941215097370564656316460),(1892,1441214009675595793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695798 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5de19b82530289 0xe4c0bb8007121d 0x109450e811a82ef 0x160c0aa88ff1c1e) (w 0x1d043a28a3f1396 0x83c2f188df122a 0x1c48781c105a2 0x4448980ed101a)) (q (w 0xe4c0a286370c6a 0xb3a08dc0891232 0x137c35088ff0aea 0x214125818b09a6) (w 0x209415486050fd6 0x149408d8a031d92 0x191c46f89151912 0xdc40e081770bc6))) (q (q (w 0x1c48785a11222 0x3b44068393028a 0x22448c80111226 0x24445c086370c66) (w 0x244c04489190b42 0x1e32383210022 0x208dc0ed1019 0x261c05941458496)) (q (w 0x5de0fc800082ab 0x2b120c5c5c10125 0xe440b487410c42 0x214424288cc82d3) (w 0x1ce0398000831f 0xc020cac5a71251 0x1d46a6419b86a6 0x233a03aca3f12ca)))) (q (q (q (w 0x169c000419d81fe 0x3ec479403d807a 0x7e6123800083c3 0xe5c1b582b10e39) (w 0x7ee4be8e0f0722 0x203a101c0111225 0x83e55788510356 0x88616586ff101d)) (q (w 0x89e3ea81c10fd9 0x9160de81c3101d 0x1852123cbb90f1d 0x274c1d1424b8bee) (w 0x1e3c12e824a84a7 0x1e4a125c3a30022 0x10bc15b852106c6 0x1ab43c184e10592))) (q (q (w 0x98c3cd81c10496 0xe8c1cc873d0022 0x11743be82470f5a 0x107c20583f90f1e) (w 0x1e4c603824b8782 0x97613183a284ab 0x192c3cd8a0f0ffd 0x95412387ad0022)) (q (w 0x94c125c24b04ba 0x31406d82fc84a7 0x77c32482631632 0x1df427086750746) (w 0x1d443c182470f5a 0x1e3c1d48c6f0496 0x2243c741df84a6 0x1194010424b8f06))))) (q (q (q (q (w 0xc632380308043 0x89a129c43f0769 0x2b740494227848a 0x9561ec8092848b) (w 0x97a12ec3cd0ad9 0x1ab42c0425f879a 0xa165c6809284cb 0x2a4a14dcca10125)) (q (w 0xcc43742af8066 0xafe32f8b72856f 0x1232161c5ad1071 0xf3464f42cd87aa) (w 0x2de05c80b685d3 0xd9205cc5ad18f1 0x6bc5f542eb86e2 0xbf62908e4e85e3))) (q (q (w 0x396a028c0510125 0x113404f42ff8cea 0x6be0d782ba813f 0x206cc0d90719) (w 0x7cc00042bb858a 0xb16163800083e7 0x2160c2c10001 0x21400040818102)) (q (w 0x21e0438000810b 0x203dc07b0001 0x7dc000407780ee 0x85e10b800083ef) (w 0x210cc2190001 0x874000407f80fe 0x90e1218000843b 0x2120c2410001)))) (q (q (q (w 0x8bc11540018492 0x80611782008457 0x8ca0ffc22f03fd 0x16b41c1422f868e) (w 0x92604982e68467 0x1db42be828303fd 0xfa2163c6490507 0x21463342e7810e)) (q (w 0x9e46ae87948603 0x1e4c33786b10f5a 0xc163c7824b180e 0xb9a183c14b04c5) (w 0xb9e0ef8307074a 0xb9c1d482c717e1 0xb1e00881df0f36 0x1e4c138c4bb04e1))) (q (q (w 0xb1c18483630f2a 0x1eb4130877d09c2 0x77c3c7866f0d62 0xfec1d3824b0d0a) (w 0x9860a58263080a 0x9843d182c90495 0xb1e5dc87ac84c7 0x2102131c78f04c6)) (q (w 0x7041a3824b077e 0x1eb404e84d30496 0x77c56d810b1102 0x1e8c131877d08f6) (w 0x1ac45da426384c2 0x1e3c085864b110e 0x2202173c26103be 0x1e3c32586b1176a)))))) (q (q (q (q (q (w 0x1a720efc1df05ce 0x1ffa173c1bd17ca 0x9843d18a790cbe 0x77c3d680110f36) (w 0xb1a0efc2630f26 0x1df43c7824b0592 0x77e13087a303be 0x95463a80c50121)) (q (w 0x13840ef838705ba 0x91c3d681c10496 0x1eb43ff82610f46 0x1e6c13087a3048e) (w 0xc143be40918022 0x24613087a30122 0x1e4c32e81df1115 0x314436d40918122))) (q (q (w 0x92e3e98a54848f 0x24ca130c03309b9 0xb0413342c78022 0x138434842bb8576) (w 0xc161a38d4c85bb 0x242183c08707d5 0x5963a481650272 0x2c3c190c0eb0121)) (q (w 0x2afa19acd07176e 0xcee1b78ab50dc6 0xd460b18a2b1c71 0x1fe03f80770121) (w 0x190c23f82bf0121 0xf4c02a8d38857f 0x16431a88b080ab 0xd561e683b71702)))) (q (q (q (w 0xd660a286110af1 0xf0c65c803f07d1 0x40a282070b1e 0xa0e31f828286b7) (w 0x90405282810409 0x32ec162805b00c2 0x24202dc00f08d2 0x2960d68715020a)) (q (w 0x20c2082c2a30455 0xa740fc41ad83fa 0x28f40004205828a 0x99a115c317063a) (w 0x4447584281842e 0x2404673809308e2 0x128c00781f51d46 0xcc20fac0870022))) (q (q (w 0x44586821d1aba 0x3ec0d6429d810e 0x3140438cb90916 0xedc03286b2835b) (w 0xfac1f48613035a 0x2ea40308163034a 0xa74466820500ba 0x21c00881f9028a)) (q (w 0xa74115405d8cde 0x1740c7865f1012 0x128c43e808703ea 0x247c5c08b0880bb) (w 0x63a02ec05d0022 0x24202ec05d0cbe 0x9b2030c139026a 0x197c4a441358bc6))))) (q (q (q (q (w 0x1dc11581f88273 0xa0c167418f843a 0x5120d6c64b076e 0x86402b826703e6) (w 0xfe01f81fe80af 0x7c00d80150121 0x1cc03d81de802b 0x7e02e890e8037)) (q (w 0x24fa039c0bd07ed 0xb5c195407b96fe 0x1bcc36e816d0cf2 0x24205ec2bd0e42) (w 0x4e00e80130032 0x44c36883731669 0x158c06c8c270232 0x6606d826b0d3e))) (q (q (w 0x760438bad02c9 0x190406140d9838e 0xf542bd85790756 0x3f60e380fc8187) (w 0x7c4074113810e 0x59623080148233 0xb0a0b6c2df05f1 0x13ac16141df8826)) (q (w 0x7920fac68b0d12 0x313c0ef41e585a2 0x259427082dd1672 0xd1c0ba41df868e) (w 0x93c05c88a683f3 0x6840578170840b 0x29b441b40af8346 0x28720b8c5b30b5e)))) (q (q (q (w 0x686292853d03f6 0x7ee5d283811435 0xa0210cc2d305b1 0xc6c18b826905c6) (w 0x93e3328ae48457 0x1b344e180191475 0x1e443c387470dde 0x70406d8547194a)) (q (w 0xbe017839a8033 0x1bb451f874500f1 0x1b8c0a340798dd2 0x51e1b8804d0722) (w 0x1f4c1478703015d 0x9342f581fb1496 0xbd4679802e815f 0x1b24017ca3f182a))) (q (q (w 0x135450e8a1b1c1e 0x29d20fdc21909be 0xd0c36d4147828e 0xda40588a4b088e) (w 0x8640fd85250bd2 0x542b380b68163 0x7ee53a88d6816f 0x77420480d7023d)) (q (w 0x7041a3837114ea 0x93602083b0823f 0x27bc133c0750f95 0xd9c115891684d7) (w 0x9ac423422b8026 0xccc3258d5d0a32 0x4c33a834708f6 0x134c2708b3d109a))))))) (q (q (q (q (q (q (w 0x1c94577824084d7 0x4441f5897b0c26 0x98c69c80551726 0x7f441e80f3144e) (w 0x146406288d905a2 0xe846a98c051aba 0x70432e847b0666 0x1e5c2c740f38026)) (q (w 0xa2c3e685610852 0x23e43968931033e 0xce40588ba51bea 0x1341bb80190686) (w 0x24fc47d885d191e 0x36c26f84d50382 0x3cc48680111272 0x23e200cc5f909a6))) (q (q (w 0x1f343cb835b0552 0xd0c19c8ba50e5a 0x137c2b0885d009a 0x21c486893109aa) (w 0x6440d8a791bea 0x93413588fb1272 0x6602080110cba 0x4449b86d50329)) (q (w 0xce46ce8ebe8163 0x24cc02688f90686 0x137c42a893711d6 0xae4058849109aa) (w 0x4400c84d3126e 0x1d4401f876c8163 0xfe2e68cff0c76 0x9ac49c8d430161)))) (q (q (q (w 0x169448540b18022 0x169436a84c481e7 0x233a079c0f309a6 0x3cc00c42419aba) (w 0x4f419a40f38162 0x2e9415887aa849b 0x1f4c0d083790d56 0x2b844ad870f0e7e)) (q (w 0x2c3446b820d06e2 0x169449d85a3125e 0x36c0ea84df09aa 0x6841bc8e5e84c7) (w 0x28fc39f87d31bda 0x2b84398895b0e1e 0x2c3446b820d06e2 0x23dc49d85a3125e))) (q (q (w 0x98c26f84d50b4a 0x3ce058801901e6 0x24c201fc6ad007d 0x3cc2d18d431bea) (w 0x6600c826b0162 0x19746038cf11201 0x75c42840b18032 0x3ce28c8347101e)) (q (w 0x68642981d71021 0x594131c6b10bbd 0x59611186b1042a 0x301c10acbb91201) (w 0x3ce079838484d7 0x68628c83470341 0x2152136c3231031 0x9b4187881303ae))))) (q (q (q (q (w 0x9b628c83470342 0x3cc29a8533056a 0xccc04e83a1018a 0x3ce00983850022) (w 0x202c1a382ad1099 0x9ac07984911216 0x23c46440f3870a 0x1ff4248890b0503)) (q (w 0xe1413580f30142 0x28600c84d30162 0x552058c5a3024d 0x14c439f8741005e) (w 0xddc0eb8d710432 0x136c1a38851041e 0x238c490838509d6 0x203c2548011123e))) (q (q (w 0x3ce00c80a10082 0x49e0088d970de9 0x19d4298820503e9 0x1f4c0f289f105fe) (w 0x168c51f89650e7e 0x2ad4398895b0e1e 0x49c466820d0676 0x247c471834710a2)) (q (w 0x21c1a841278022 0xaac0ee4155827a 0x21c1a881110e3e 0x49c0aac155119a) (w 0xe1427584db01e6 0x3ce05080190082 0x1f62093ce310341 0x7a40ec87fb04a2)))) (q (q (q (w 0x14641a38675024e 0x7242ab855f034a 0x1ac4131801508c2 0x49e26980530446) (w 0x68622c84630029 0x20641288a310fe9 0x7261a381e90b4e 0x20643fd83771625)) (q (w 0x170c4c3823283af 0x72419241e58e7e 0xd1c0eb80db04da 0x75e66289288393) (w 0x49c0088df50392 0x64020838509a6 0x3042093c0f30142 0x235c42d82d106de))) (q (q (w 0x2c4c6648e548393 0x168c10241f58572 0x14c415887c51436 0xdbc439837d02ea) (w 0x24ec46b885b0392 0x72633a834703ea 0xfbc10584891d55 0xddc168833b02ea)) (q (w 0x215446885a70572 0x4433a81c9126e 0x75427584db068e 0x5940e3824d0296) (w 0xe14050812709a6 0x49e07980190082 0x261c51f82750165 0x35c410c873f0e82)))))) (q (q (q (q (q (w 0x216c0d583770f16 0xd1c47b84b11032 0xab42d088528167 0xddc1854165868e) (w 0x2e040b287fb1022 0x792059c3470166 0x1e2c6b882190b7e 0x215406d81ab06ee)) (q (w 0x2cc4758813126e 0xd1c32e80110cea 0x1d2404840b39772 0x2660438bad0132) (w 0x3cc09380b3038e 0x1041c284db09d6 0x2da050c0190142 0x42c0be86d50766))) (q (q (w 0xe846a9864b0a12 0x1974008847b013a 0x2de5c08b488167 0x12444808bb91216) (w 0x2332059c0b30cba 0xd141c28a75049e 0x12b4418822109da 0x3cc208838481e7)) (q (w 0x49e5c082ec8217 0x13b441a8bb91076 0x134c05980f30216 0x28432e80110032) (w 0x3ce60389008167 0x211a085c5a50921 0xdc41bb884d1442 0x157c28c81a51906)))) (q (q (q (w 0x98c00a84610aae 0x13120b2c2230d62 0x27429a8533056a 0x1694009890b0666) (w 0x24a20bac67502ca 0x169c29a8533056a 0x241449b8333013a 0x1efc33a816502ea)) (q (w 0x3cc00889a5070a 0x6c691409d8026 0x3bc39a801b8a9e 0x242c19983a11376) (w 0x5960098bb90cba 0x26ec077801b0121 0x11ec19983a11aa6 0xa0200dc0130cba))) (q (q (w 0x59400d84910ffa 0x3cc04e8411070a 0x13b457283848037 0x20ca04ec65d1062) (w 0xe14276883b007a 0x2745dc8df50822 0x284059814b0036 0x216a00cc01909a6)) (q (w 0x2bda00dc8d71686 0x16940ca409d8cba 0x2ce5388d4c8143 0x3be28684fb0029) (w 0xd72079c3771851 0x4c21d41658026 0x5f60098cd482eb 0x3aca0d5c013053d))))) (q (q (q (q (w 0x4c0af41c98026 0x796009821a82bf 0x78202cc01300b1 0x4c51341e18026) (w 0x816009835483eb 0x15a105c0130575 0x37409940138026 0x1b3418282d1019a)) (q (w 0x69c3e282110e1e 0xdc40158a81151e 0x1ca202bc2d1068a 0x1b9206ec129024a) (w 0x25ec2a2873f0896 0x149c1b881b11882 0x4a62938c42824b 0xe82099c37112bd))) (q (q (w 0x3a320d8c0c51b66 0xdc40598075029a 0xd1c1688675008a 0x53604788048167) (w 0x2322094c37f0251 0x7e411a42118ffa 0x4a20fcc371068e 0x1d92094c1110886)) (q (w 0x21447a40418082 0x4405b89048433 0x16845c087ee816f 0x124c1d582190fe2) (w 0x95c06d82ef0c4a 0x1f1436687470022 0xd1c54087c113b2 0x86e678853b070a)))) (q (q (q (w 0x88e01e8b811021 0x5c111821b016d 0x10632e80190082 0x34e41f5812910b5) (w 0x20ec05283d300ee 0x19740d881fb068a 0x70402289430606 0x6c48540a58032)) (q (w 0x20644928303014a 0x93c3b2401b8082 0x6e020801b11ae 0xd1c25886c704f9) (w 0x5c67883851216 0x10440c801b0a76 0x28200bc65d0032 0x446fa8da70022))) (q (q (w 0x447224017802e 0xddc74587ba8037 0x24a442986751502 0x1061a38011007a) (w 0x191425a80ad11ad 0x1c3c4c386a90a32 0x2a041bb87c50f76 0xd1c020885b0cea)) (q (w 0x37d40a586b30062 0x19b4323862f0cde 0x440eb40318cba 0xc42d280a58062) (w 0x131400c80171bea 0x6400b8031014a 0x2c8c10a40179bea 0x241416489388063)))))))) (q (q (q (q (q (q (q (w 0x323c079885c814b 0x2b60e0890d0aa6 0x2b605682c914cd 0xc61c28c070061) (w 0x2b66a18c070159 0xc205bcb231201 0x5c6a18019015a 0x206c59e87fa8063)) (q (w 0x5c01880a91a86 0x21340cc88468063 0x57449c40a9967a 0x3dc0fa40ad91a2) (w 0x66449c40eb81d6 0x2a448640f3920a 0x3de181814b0946 0x20f43df81bb028d))) (q (q (w 0x2412581248253 0x8c190400986e2 0x44406e8a2b02c6 0xce414a8b350012) (w 0x323c42e87f70686 0xfcc04c81c5028e 0x75449f81290302 0x52c07980f705a2)) (q (w 0x197453c84a30022 0x128c07b8199010e 0x197453c8d430296 0x2cec075883c8013) (w 0x4f4384816310ba 0x2660438d4311b2 0x29e40a584a30151 0x2ec432240a98cba)))) (q (q (q (w 0x261c054813d170e 0x19b43178a810f76 0x2404c83470cba 0x2e1c082831c8013) (w 0x4f45078a2b0c62 0x96204cc65d0022 0x37ec1f6815f0776 0x1fdc41e808308d2)) (q (w 0x168c2688a731262 0x834570895b0e7e 0x350c00881f91272 0x2cf442340a98012) (w 0x2404c80a911b2 0x14643c040099a86 0x11cc1d6864503da 0x2fe424a88cd0d96))) (q (q (w 0x261c4ec805701c2 0x5543dd87c11062 0x240431786751502 0x19b448f8921123a) (w 0x128c6fa8bb914f2 0x52c0ea865d0022 0x350c0048385068e 0x350c0fc838480af)) (q (w 0x284a054c0570012 0x2a446688d100a6 0x4400480570132 0x2600c80170062) (w 0x5e1e2852d0b6d 0x14bc6f58ab1117d 0x1dcc4a0401988e2 0x1da448b802f03d6))))) (q (q (q (q (w 0xbbc17a807305aa 0x36c1a381350d3e 0xc61fb871908e2 0x15e0e0822f02a5) (w 0x2f204cc12303b9 0x28fc4b280c904de 0x12439889710522 0x48c0058371195a)) (q (w 0x2e33a834705a2 0x3af4374802f122d 0x1e2017c0db02b2 0xa45164049868e) (w 0x1240a98875004e 0x11c406d8347005e 0x2c8c27583f70e32 0x1d3451f8274804f))) (q (q (w 0x2cd417382b30e82 0xd1c03487290d82 0x1b0414b86aa8053 0x334027867d130e) (w 0x320c39f81ef03da 0x29040fe84f102b6 0xb440dd834514e6 0x7a40ef402f86e2)) (q (w 0x1aec3c3828d0562 0x138414d8af3080e 0x1b2024c093068e 0x2a2c6a7404f818a) (w 0x27cc4f340699892 0x35744684079871e 0x204c01d89388153 0x22c13982f28077)))) (q (q (q (w 0x1b5c0b9800305aa 0x6e42248c170df2 0x13a41a981b501ca 0x37c419484c10a4e) (w 0x272c0c68189117e 0x1f0c36686fd130e 0x246453b87c50f76 0x44489891511be)) (q (w 0xd4c076880d036a 0x24003891b09d2 0xe00480ed140a 0x261c3c88c5d0461) (w 0x257c37386ef0526 0x26dc19f834f0d72 0x22e06987a90246 0x335a05ec1e701a9))) (q (q (w 0xd2066c5430412 0xfb4167845f08aa 0x134c2d088cf076e 0x16943f18085019a) (w 0x23242f18345013e 0x24c069808b11a2 0x24a2045c011000a 0x164c04680ff005e)) (q (w 0x4400280091266 0xdc44d58a72811b 0x14843b2808d0bc6 0x20142d0819c811b) (w 0x4404688d11192 0xc290808b0126 0x3145c8892e8117 0x8fc0fe802f03c6)))))) (q (q (q (q (q (w 0x24ec46b890b068a 0x1404985210116 0x1642017c1bb0006 0x246ae890d1676) (w 0x3fc494408b8126 0x22c017408d9026 0x6ec001814f0006 0x20d412d88268007)) (q (w 0x3574416402f8022 0xbc04fc0930117 0x334164808a819b 0x3fc176402f805e) (w 0x244178093105a 0x22e00888350ff2 0x22c008808f1069 0x209c18a809e8117))) (q (q (w 0x24417802f0116 0x4ca001c0031076 0x4e41c2402f8246 0x243c069802f119a) (w 0x2402045c0090232 0x2334045817f1aba 0x20c40698221005e 0xc00f8119121e)) (q (w 0x61c01540038012 0x7e46881f900da 0x216a017c07110a9 0xd02038c345032e) (w 0x27e001808b8a76 0x3b4502806d1195 0xac46840cd8012 0x48c0b7402b9266)))) (q (q (q (w 0x18c376874102a2 0x8641f686bd0d8e 0x7941db802109a6 0xc9a010c14b137a) (w 0x6cc01580210b42 0x532010c35301a6 0xf404683270146 0xc00880cd0042)) (q (w 0x33404f4021813e 0x23440cd89048147 0x7c442340cd8022 0x28c066808f1192) (w 0x216a010c09f0042 0x8448c88d70072 0x162448940218012 0x28e0bc89048073))) (q (q (w 0x28c1a982851691 0x1c4427680408147 0x4400480390146 0x216a01ccb0d1aba) (w 0xe448c890b03e2 0xc00480211aba 0x16940154021813e 0x29e2015c0110366)) (q (w 0xc9c0464039855e 0x369c00885a70056 0x1a1400180110072 0x7a001c021013e) (w 0x5fc464401f9266 0x7e008801f011e 0x24dc46b857f1215 0x27c0088003003e))))) (q (q (q (q (w 0x2c3449440038042 0x842d385a50022 0x1c448c40038006 0xe004809f0006) (w 0x4441a808f1075 0x209c32f8126803f 0x27c0088835003e 0x246a001c0031076)) (q (w 0x18dc4b64007800e 0x2924468401f94f2 0x204a010c0111aba 0x247c49c8021003e) (w 0xe7c12440218022 0x234c4d881810512 0x357400281c104b6 0xe622a80148057))) (q (q (w 0xac46681b710a1 0xae6ae8009000e 0xfb4167863f1161 0x3094020c64b076e) (w 0x1c6325886500ee 0x161c265844313b5 0x30941db82b7018a 0x48c03884d30a1a)) (q (w 0xac1c288d90382 0x2400380211aba 0x1ccc6e5402b8006 0x1c616883711a9e) (w 0x1c203bc01f1009 0x6dc3fd40718bc6 0x846ae8077003e 0x240158003000e)))) (q (q (q (w 0x6b40ca40218eca 0x16942878011045a 0x6b2015c0210006 0xac35b40779ad2) (w 0x35a415f40218042 0xae07d864b093a 0x11dc04fc6e10a85 0x148411c82490f0a)) (q (w 0x241c00181810a3e 0x2434008859311b6 0x70400480070126 0x24c0108901173e) (w 0x164a051c009000e 0x844486801100e2 0x1c600480070126 0x1c4066c12d1099))) (q (q (w 0x24c4868a350422 0x24040518009000e 0x2400380930042 0x1c612d89368043) (w 0x357446b40a38022 0x24c48580a301a7 0x840048007124a 0x35603b84c48147)) (q (w 0x242c051801f1031 0x24c00180211286 0x7e0458009000e 0xfa475183cf0add) (w 0xedc0c9807f0082 0xc5400f40218022 0x2404789128083 0x1622051c01f0022))))))) (q (q (q (q (q (q (w 0x78206ec8cb161a 0x1a449440e18c96 0xb440518123011e 0x1a1401083470022) (w 0xa8400f80030012 0x440048d5d0042 0x28e00f86850006 0x4405180770141)) (q (w 0x28600180410a06 0x246ae8021064d 0xf404686850006 0x44050801f0082) (w 0x204401583268043 0xf4046802100ee 0x140c00f80110142 0x2a010c0030082))) (q (q (w 0x16d40ee8529037a 0x2e0918347187e 0x357407088d71032 0x246406a893b0302) (w 0x1042818021126e 0x7c00180110012 0xae186890e8043 0xc201ec0a5123d)) (q (w 0x13ac2388675002e 0x129200bcb2309b6 0x372018c4a70262 0x440048913011e) (w 0x1c441404077803e 0x2412046c011120a 0x5a050c01104ee 0xd1c61f88571092)))) (q (q (q (w 0x2841a38c3f008e 0x23440278166802f 0x204c0e380d9010e 0x367c1f5404f8022) (w 0x21c297805f035e 0xd1c4028847038e 0x88a027c04f011e 0x5c027865f01b2)) (q (w 0x104010800300ee 0x8444054017803e 0x1dc43c8046809f 0x169400f80170572) (w 0x4bc073405f802e 0x13ac06780e300f2 0x7e40368371195a 0x24cc4948b0d11a2))) (q (q (w 0x169c15c83470022 0x1de58688d280db 0x46c04685a500d9 0x7c004801700be) (w 0x30fc42d40178042 0x5c0048919068e 0x23f442d405f803e 0x235c0b38371018a)) (q (w 0x71c40c801d010e 0x184340401d9032 0x71c5788bad0122 0x2f9c28c842c80c3) (w 0xdc443984d31572 0x235c16881f9041a 0x4449b867500c2 0xd1c00e881911ee))))) (q (q (q (q (w 0x2464010890b00be 0xc00f80170012 0x139402240038082 0x232a00bc1c1023e) (w 0x245446f80171aba 0x5e00488ff000e 0x1f2c1c88a6b13e1 0x2cc03a84d30e82)) (q (w 0x18dc32f88cb06e2 0x5c48786b11376 0xd1c001864b0cea 0x5e00488ff000e) (w 0x1c0018bb90055 0x5e00b84870012 0x2a00ec5ff0051 0x17e446689211ad6))) (q (q (w 0x5c04982c90006 0x23645248384803f 0x234401d800a8043 0x52c2fc8933123e) (w 0x1ab435880210022 0xa600b80030cde 0x31d4272801d0729 0x10241b58375068e)) (q (w 0x109c01a401d8a42 0x3144e0849d07ee 0x10c02d87e3003a 0x24d403f809116ae) (w 0x134c27280331ad2 0x148463a88270796 0x234c466864b029e 0x7c00280991192)))) (q (q (q (w 0x1ab43588021068e 0xa400b80030cde 0x248400588cc803b 0x8400e81c10366) (w 0x19bc35886ad0bf2 0x1202005c0170006 0x19bc35680091aba 0xf200ec00b0006)) (q (w 0x67a00fc0111aba 0x1d1c3e88397102e 0x1bac255877915ae 0x15c06b80c90eaa) (w 0x31d427283cb0cea 0x1484204836b068e 0xa66ae800a8043 0x1b0417280230121))) (q (q (w 0x4840c7822b0636 0x236c0108111022e 0x10241b38029120e 0x197c2fc82c90a42) (w 0x2c00f801d002e 0xc33786ad0d62 0x17a41e2870a8047 0x11c426d80270a5a)) (q (w 0x24846ae8901016e 0x1ab400f802311c6 0x2c001866f0d62 0x52c107801d002e) (w 0x2e001866f0d62 0x17e400880890159 0xcc509401d8006 0x148412d80491192)))))) (q (q (q (q (q (w 0x5c00185f90382 0xe1200fc00b003a 0xcc48e40238112 0x7c00e8bb90b46) (w 0x2da014c0030016 0x248446689010162 0x7c01180291772 0x760058003003a)) (q (w 0xfdc36085850941 0xd1c61f8854803f 0xc00885171272 0xa600b801d0cbe) (w 0x7432f85170005 0x139443a801e8057 0xf2c05e81170242 0x7041a3802118ea))) (q (q (w 0xac130401f8a42 0x2c00185f9003e 0x133a010c0170052 0x259403d402b8066) (w 0x8462e85170f96 0x197c00585210056 0xc0148017003a 0xcc112891c8043)) (q (w 0xc01480210b46 0x8600e865f0016 0x9a420384d3007d 0x7c486891718da) (w 0x44482890711b6 0x17e40e080490042 0x5c00585210006 0x19ec09f402986d6)))) (q (q (q (w 0x29a451f89cb0c42 0x1d043a285851906 0x1b0425080290e7e 0x277c46d8907017a) (w 0x17e4024890500ce 0x70401080110006 0xa600b800b0a42 0x3041dd81d303fd)) (q (w 0x3664014833704ca 0x236c00f890d0c8e 0x840088905120e 0xc2fc81c10092) (w 0xa600b800b0a42 0x243401485a31825 0x241448388db003e 0x2429081c10092))) (q (q (w 0x2c00185f90022 0x2132005c021002e 0x33c42408347187e 0x197c00b80091202) (w 0x760058021003a 0x19d4238811d008d 0x7e00b801d0126 0x14b42f483c50f79)) (q (w 0x19d408e88508043 0x188c04984710053 0x2c0018027034a 0xd1c3b584db09a6) (w 0x19d400f802101b6 0x5c00e84710126 0x11c408e88571092 0x5c00e80930cea))))) (q (q (q (q (w 0xd1c33a82668017 0x148408d401793e2 0x204200ec0090016 0x224001401f8066) (w 0x2408d830317ae 0x22446c40278016 0x9c01acd5d0057 0x18dc00b40278006)) (q (w 0x74013864b0cda 0x5c59e810e802f 0x3342f34017804e 0x2c08d8017009e) (w 0x8ec40940178012 0x2a200ec00b0022 0x2ee408c40278022 0xee00480030016))) (q (q (w 0xea01ecbb90005 0xeac0c54017802e 0x89c3e0830113b2 0x9140288a810786) (w 0x20540ea811909c2 0x5c0498003068e 0x2ee4004800b0236 0x38c018403b8006)) (q (w 0xe741dc8773019e 0x138400e804d0a42 0xd1c008881308e2 0x5c049803b1022) (w 0x46400580090236 0x76004800b007a 0x17140c58b1705b9 0xea01fc093075a)))) (q (q (q (w 0x44409801d0b46 0x694028401d8016 0x740ea808702ce 0x24c27083b9018a) (w 0x5c004800b0236 0x24ac59b80768077 0x24c1a384e10076 0x24005811b002e)) (q (w 0x24a458680ac8077 0x3400185f90022 0x24005811b002e 0x2a045698030801b) (w 0xd1c238804d0a42 0x13841dc80e3019e 0x24005811b0126 0x7e401d800d002e))) (q (q (w 0x46c04984e10076 0x17400b80090016 0x24005811b003a 0x17400885d2801b) (w 0x5c0498347003a 0xc6004800b0236 0xee40e18617089d 0x8402883c70842)) (q (w 0x17e433a82450a42 0xd1c270847103aa 0xc02e803f0126 0x46c00b800d003a) (w 0x2a0443380090016 0xd1c27080310a42 0x5c049801d00ba 0xf4004800b0236))))))))) (q (q (q (q (q (q (q (w 0x2622f80388007 0x5aa005c4e51055 0x11dc33b872308f2 0x29b2006c9590a36) (w 0x31941e040178b1a 0x13242f98441065e 0x3c09d822902fa 0xe22007c3d10cc2)) (q (w 0x1541f4401d9c66 0x19741db80f507a6 0x96c49c40318006 0x197c0198cda8073) (w 0x1c1ea825b11b2 0xe1407f881b0062 0xc008893902f6 0x5dc6b68b808077))) (q (q (w 0x15a400f403d8006 0x7c00d8818803f 0x27a200dc0ff007a 0x1fc200fc25b1aba) (w 0x23440048123037e 0xedc02c83090dbe 0x44290801f126e 0x26940088a070006)) (q (w 0x1c00d803d0066 0x2a004c03b0062 0x103c05c401b8aaa 0xc620782c2803f) (w 0x155201dc52703b1 0x2c19e86f9015e 0x84c01d84e509ae 0xee33a852706ee)))) (q (q (q (w 0xf6001850304b9 0xc00486850409 0x3c04840098066 0xc2b281d109c6) (w 0x24c2708270801f 0x152428e801e8067 0x30a00fcc6b0a86 0xc4e18965157a)) (q (w 0x91c22585da807f 0x280c0e68a6d187a 0x1d0439887870f96 0x307c6108525007e) (w 0xdc419b833d0696 0x19d40bb81c116c2 0x10ac6e3403f8006 0x7c343404185ee))) (q (q (w 0x4543c887c50fa6 0x70433a8b610696 0xc1ea8040803f 0x1166cc866e8083) (w 0x11404983630235 0xd62023c0030012 0xc1ea8177010e 0x30244fd801c8093)) (q (w 0x124106836d14b2 0x18d465787d30e1e 0x19bc1b18b8101da 0x1244027880b1216) (w 0x122026c0030012 0x2012024c66f02c2 0x37d408d80490066 0x14621788468093))))) (q (q (q (q (w 0x13841b180ed0066 0x1560018047009a 0x25944be80310d0d 0x1f3c3e987cb0e8e) (w 0x13843fd8aaf12c6 0x15a41a5833d0cea 0xc41078b608063 0xc602684e10a76)) (q (w 0x201202bc0330235 0x13402480550062 0x1a1429d8765008e 0x96c0034031808e) (w 0x242488d99013a 0x24c6fa8006808f 0x21fa023c0470093 0x2402388d91a86))) (q (q (w 0xd5c0b640478062 0x37d4152404d8006 0x245401f40558012 0x1546fa84e11cf6) (w 0x31344c48170807f 0x7e2708e7b003e 0xfe2b48055007e 0x142020c3370081)) (q (w 0xfc0048685016a 0xfe0188005008e 0x162c1ba82db0c4d 0x36a406582fd0696) (w 0x95463a8245183e 0x11c40e086750a42 0x1045b040478006 0x12448540418cea)))) (q (q (q (w 0x26c16640498012 0x2d7406282f70866 0x37d448c812308e2 0x2448583d502ee) (w 0x1a14270801f0006 0x242c2b481c10092 0xc401f88d70012 0x3a2424b401f800a)) (q (w 0x222c31a85a502ee 0x124400183d50cde 0xc6001807d0012 0xc434285f90761) (w 0x37d408d4031803e 0x15a01fc0310126 0x17e429d86b3013a 0x7c018803f0d0a))) (q (q (w 0xfe00183628063 0x241b1887f0ec9 0xc400f85f90a76 0x2408540318006) (w 0x2412d88fe8093 0x102028c0311bea 0x70473d800709c2 0xc46fa817700a2)) (q (w 0x24c00340418006 0x7c2d2804080a3 0x241473d89128083 0x440048df50082) (w 0x64402840418062 0x234400f8df51196 0x2402088c90022 0x854485401f8062)))))) (q (q (q (q (q (w 0xbea018c01f0012 0xc17b40418006 0x15e001810680ab 0xe1a02cc0030211) (w 0xc1e6405b8006 0x18600183d480bf 0xd5a036c00305bd 0xc1eb40758006)) (q (w 0x1e60018a1880ef 0x59203dc00307b5 0xc1fa408d8006 0x266001888a811f) (w 0x103204ec00301f1 0xc20b40a18006 0x29600184368147 0x115a054c00302e9))) (q (q (w 0xc1f840ad8006 0x2c6001848a815f 0xcb2059c003092d 0xc25e40b78006) (w 0x2f600184c28173 0xba2060c00306c1 0xc2a840c38006 0x32e00183088193)) (q (w 0x94a03ec00300f9 0xc12e40cd8006 0x35600184cc819f 0x3c206bc00306f5) (w 0xc1d740d98006 0x376001810081b7 0x15aa071c00304bd 0xc08140e58006)))) (q (q (q (w 0x3ae001814281cf 0x4da078c00302ed 0xc0fb40f38006 0x3de00181f281eb) (w 0x3f207cc0030225 0xc00940fb8006 0x24c6a180ec8007 0x28d2009c07d0062)) (q (w 0x24009880f00a6 0x2462009c07d003e 0x7c00989250822 0x4e018809300fa) (w 0x7c5dc8df50231 0x14e6688c008063 0x18d4059809b1d59 0x1a1407880610132))) (q (q (w 0x216a04cc0310026 0xdc401f891900a6 0x4c0188099041a 0x203c00781188027) (w 0x2ee4009801f123e 0x3c0088936801f 0x214113400f8026 0x90c031820712ba)) (q (w 0x1341058371028a 0x48c0a5806101e2 0x270c59582a68027 0x841e38731097e) (w 0xdc433a81850622 0x4c10684710246 0x142b480bb1062 0x2404008891f1242))))) (q (q (q (q (w 0x1444878009003e 0x2448089251bea 0x242009c00f003e 0x2ee4009402181ce) (w 0x48c5f9885a8027 0x24485809308e2 0x3c0098df51232 0x23345dc88d6801f)) (q (w 0x1d92007c01f001e 0x7c032800f0bf2 0x26a004c0091bea 0x18d475680b30d5e) (w 0x3c40308b810cde 0x4e004800f0bf2 0xb439886e90219 0x7e06f84d30696))) (q (q (w 0x215404183130fe1 0x28c2016c01101f6 0x14a429687f1003e 0x48c2da835f0a32) (w 0x4441a802d1026 0xae407483710ad2 0x19d42d28203058e 0x24009804900a2)) (q (w 0x3a004cdf5001e 0x4c00888d10b4a 0x1acc05040098012 0x10bc274803a801f) (w 0x7e27080468027 0x152004cb0d0011 0xc6048802d81ea 0xb604880590059)))) (q (q (q (w 0xb2018c0e50061 0x44405b402d8192 0x364010403b818a 0x2e401b80ce8043) (w 0x15c02d866d0c6e 0x3b440680070382 0x1384217884e806f 0xde003803711fe)) (q (w 0xfc01b80cb1195 0x1f0c4e58148806f 0xb2c14384e91502 0xfc00380ed105e) (w 0xfc4874007806e 0x1a5c03b4007800e 0x29e433786370172 0x12605f8076806f))) (q (q (w 0xa64088808702c5 0xdc40dd804909a6 0x22440c80791076 0x128c028807d01aa) (w 0x2240384049800e 0x4400380490072 0x1204044890a8093 0x1c25180510092)) (q (w 0x12401a80d28093 0x242c38988c8806b 0x14402480350902 0x4aa01ac0070946) (w 0xb04077842308a6 0x15c05480cf0146 0x30c3fc40498012 0x10046ff404d89d2))))))) (q (q (q (q (q (q (w 0x37403b80af060e 0x35cc3fc40538012 0x14c40e854080ab 0x1f444b289cb00aa) (w 0x148425189f10f96 0x1240268011000e 0x19b431b86850c72 0xd4342876500b6)) (q (w 0x18dc31c8048809b 0x132024c05b14f2 0x13601a800704f2 0x3d4088878d1971) (w 0x21c06d80eb015e 0x202a029c0090c72 0xcc41640558066 0x16c029866c8067))) (q (q (w 0x1f3451780550066 0x19d429089f1063e 0x9e40034053800e 0x13601a804d00a6) (w 0x1a146ae8049043d 0x14e00386750a42 0x1a14029800f11ad 0x211a007c04d006a)) (q (w 0x138433a82130196 0x2d4023404f809e 0x1a1446988c911a2 0x24a400f8902808f) (w 0x2c9a00fc0091256 0x2342e8820b17c2 0x14e530833700ea 0xb140d581cf1429)))) (q (q (q (w 0x8741f380010782 0x33403f81c9015a 0x1ec02080bd01ee 0x151c2218053013a) (w 0x14844a687d11396 0x197c530805b000e 0x102029c009105a 0xc640108217011a)) (q (w 0x20b40298367015a 0x8632f8a6100b6 0x138412a803b1a19 0x8401dc52108e2) (w 0xc7c0e080470cbe 0x19d402d80110a42 0x86003804f0296 0x3c01086b31485))) (q (q (w 0x16c01a8685009a 0x27c5bc875a801f 0x860e08d3f0126 0xac41a480d1080d) (w 0x321201ac1c10a42 0x2954010404d8cfa 0x16144c38b651396 0x25f439f87430e8a)) (q (w 0x1484063804d166a 0x1e12010c0350382 0x2e9411e8543001a 0x15c4170400d8a42) (w 0x24044892e806b 0x440448cb4809b 0x136007807d009a 0x1ab428b833714c9))))) (q (q (q (q (w 0x8dc01c82eb09a6 0xac02d80110246 0x1a5c071402b8196 0x23c05180410402) (w 0x240508a6100b6 0x295469f8c548073 0x1ac4c38791194a 0x1ca437386ef1596)) (q (w 0xd9c010899116f2 0x235c01c80c501e6 0x20ec12d8067018e 0x24ec49b89430182) (w 0x1484251802b11ee 0x240e0814b0022 0x860078007009a 0x802015c0b914f1))) (q (q (w 0xac31b827f014a 0x2406e8a790162 0x3c00480110d7e 0x307c00d8c828057) (w 0x3466b401b8cea 0x245c38e86f70016 0x109c009801b06d6 0x5044b5853f002a)) (q (w 0x23440c080571402 0x1410f88cf11a6 0x70401a82790cea 0x4406580090a42) (w 0x3c015800700b6 0x144022400b8042 0x36c00e400d8946 0xdb402a8033090a)))) (q (q (q (w 0x13c33a8521063e 0x1c007800b001a 0x197c01d80248027 0x9e40e08047003e) (w 0x4c02d8011000e 0x2c0078007001a 0x322c05584028017 0x1c29081c10246)) (q (w 0xda006c3710016 0x24408800f81ba 0x562d0800a8027 0x4400a800f1025) (w 0x36006807d0026 0x9a007c0090481 0x2c006800f0b42 0x3600585f9062a))) (q (q (w 0x1c25180510351 0xc54004800d0016 0x8c005c00b0bf2 0x247c2d0800b124a) (w 0x24005891d0022 0x1bc00b8310801b 0x464091895b130e 0xdc400384a30016)) (q (w 0x40368002801f 0x314031802d0082 0x54c0ab82a9066e 0x48c02f8a030722) (w 0xdc400384a30232 0x12411040038016 0x1c342805d0006 0x247c00786e70e7e)))))) (q (q (q (q (q (w 0x3433a800b0022 0x4448f891d0b46 0x2332001c0090016 0x2c49280031aba) (w 0xc00581da8007 0xa408c40038012 0x240404984710946 0xe00580070006)) (q (w 0xfc48c40079772 0x1c42d8485000e 0x2c06588d68017 0x2e2d08007800e) (w 0xdc46f889891279 0x233c41989291206 0x360048675000e 0x1a007c9eb000d))) (q (q (w 0x2401f89110096 0x24008800e8027 0x68404080a6801f 0xaa43f780970396) (w 0x4b45fd82f10346 0x214c1a6852f034e 0x4c07080d71066 0x37c43e987030e8e)) (q (w 0x24a400189a502f6 0x2400383710022 0xaa45988832802b 0x21431b8001007a) (w 0xc443f7820714f2 0x5440881230716 0x37c43e987470e1e 0x24a400789a502f6)))) (q (q (q (w 0xc467801106e2 0x60048013000e 0xba00ac9a50005 0x4440980e117fe) (w 0x14ec1c28013000e 0x400385a10006 0x9ec01e4017802a 0x5a200dc00300be)) (q (w 0x168441a8bff0366 0x16fc00983710246 0x1c001853b070a 0x4400d8095003b) (w 0x40038015002e 0x5604580028003 0x214a001c0f90005 0x2400989031326))) (q (q (w 0x5c001862a802f 0x201200bc011000e 0xe00080170006 0x241441a81f110a9) (w 0x3400880130016 0x400a80110006 0x24a400c88528007 0x4c00880071206)) (q (w 0xf246a240178012 0x395c02187cd145e 0xcdc59280bd0062 0xdc433a80070bf2) (w 0x14a4296800b058e 0x1ca00cc0130b6a 0x642dd806905ae 0x16d40c1852d0a52))))) (q (q (w 0x2c16389051786 0x4c2518123002e 0x19d402d8011000e 0xc00280070542) (w 0x2400080150022 0x23240bc8826800b 0x1a14002800d003a 0x4c0018011002a)) (w 0x169c00740018002 0x6580070002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h32 h44 h52 h58 h59 h60 h63 h64 h79 h92 h100 h108 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695798 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3922,(R u1 Z3 1),(R u1 Z3 1)⟩,Z932,(R u101 Z1895 101),(R u52 Z2866 52)⟩,⟨⟨Z184,Z4002,Z184,Z184⟩,(R u85 Z1108 85),(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨⟨Z501,Z4115,Z501,Z501⟩,(R Z1340 u92 92),Z2367,Z3465⟩,⟨Z671,(R u63 Z1573 63),Z2594,Z3746⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3942,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z972,(R u101 Z1938 101),(R u57 Z2925 57)⟩,⟨⟨Z372,Z4026,Z372,Z372⟩,(R u85 Z1159 85),(R Z2169 u108 108),Z3209⟩,⟨⟨Z521,Z4135,Z521,Z521⟩,(R u21 Z1449 21),(R u63 Z2388 63),Z3546⟩,⟨Z748,(R u37 (R u1 Z1678 1) 37),(R u52 Z2648 52),Z3820⟩⟩,⟨⟨⟨Z87,(R Z3962 u79 79),Z87,Z87⟩,(R Z1036 u92 92),(R u101 Z1998 101),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z450 65),Z4046,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1215,(R u37 Z2291 37),Z3325⟩,⟨⟨Z558,Z4159,Z558,Z558⟩,Z1507,(R Z2457 u44 44),Z3615⟩,⟨(R u32 Z796 32),Z1763,Z2767,Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3982,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1068 85),Z2051,(R u121 Z3039 121)⟩,⟨⟨Z478,Z4084,Z478,Z478⟩,(R u121 Z1271 121),Z2341,Z3417⟩,⟨(R (R Z614 u92 92) u108 108),Z1545,(R u57 Z2490 57),Z3670⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1851 100),Z2806,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3927,(R u1 Z11 1),(R u1 Z11 1)⟩,Z941,(R u101 (R Z1904 u69 69) 101),Z2887⟩,⟨⟨Z247,Z4008,Z247,Z247⟩,Z1129,Z2124,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z505,Z4119,Z505,Z505⟩,(R Z1362 u28 28),Z2371,Z3500⟩,⟨Z694,(R u32 Z1608 32),(R u52 Z2604 52),Z3760⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3947,(R u1 Z39 1),(R u1 Z39 1)⟩,Z983,(R u37 Z1959 37),(R u121 Z2930 121)⟩,⟨⟨Z406,Z4030,Z406,Z406⟩,Z1182,(R (R Z2194 u44 44) u59 59),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z529,Z4141,Z529,Z529⟩,(R u21 Z1461 21),(R u63 Z2394 63),Z3566⟩,⟨Z781,(R u101 (R u65 Z1704 65) 101),(R (R u52 Z2669 52) u60 60),Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3967 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1040 u92 92) u116 116),Z2025,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨Z462,Z4054,Z462,Z462⟩,(R Z1229 u96 96),(R u101 Z2313 101),Z3333⟩,⟨(R Z564 u79 79),(R u32 Z1514 32),(R (R Z2461 u44 44) u64 64),Z3620⟩,⟨Z818,(R Z1788 u36 36),Z2776,Z3881⟩⟩,⟨⟨⟨Z152,Z3986,Z152,Z152⟩,Z1076,(R u100 Z2056 100),(R u124 (R (R Z3100 u92 92) u116 116) 124)⟩,⟨⟨Z484,Z4088,Z484,Z484⟩,Z1288,Z2345,Z3433⟩,⟨Z618,(R u32 Z1556 32),Z2541,Z3708⟩,⟨Z898,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u63 Z2823 63),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3932,(R u65 Z21 65),(R u65 Z21 65)⟩,Z956,(R u37 Z1910 37),Z2900⟩,⟨⟨Z291,Z4014,Z291,Z291⟩,(R u21 Z1133 21),(R (R Z2141 u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z512,Z4125,Z512,Z512⟩,(R (R Z1366 u28 28) u59 59),Z2375,Z3514⟩,⟨Z713,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2636,Z3764⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3952,(R u65 Z62 65),(R u65 Z62 65)⟩,Z990,(R u37 Z1970 37),(R u121 Z2934 121)⟩,⟨⟨Z429,Z4037,Z429,Z429⟩,(R u32 Z1193 32),(R Z2217 u108 108),(R u124 Z3307 124)⟩,⟨⟨Z533,Z4146,Z533,Z533⟩,(R u85 Z1487 85),(R u63 Z2402 63),Z3574⟩,⟨(R u32 Z787 32),(R Z1735 u36 36),(R u37 (R u21 Z2719 21) 37),Z3841⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3972 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1052 21),(R u100 Z2042 100),(R u121 Z2978 121)⟩,⟨⟨Z470,Z4058,Z470,Z470⟩,(R u57 Z1239 57),Z2325,Z3351⟩,⟨(R Z586 u28 28),Z1518,Z2475,Z3644⟩,⟨Z830,(R u100 Z1799 100),Z2792,Z3885⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3992,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1081 21),(R u57 Z2067 57),(R u124 (R (R (R Z3104 u92 92) u108 108) u116 116) 124)⟩,⟨⟨Z491,Z4092,Z491,Z491⟩,(R (R Z1312 u28 28) u58 58),Z2353,Z3441⟩,⟨(R Z643 u5 5),(R u63 (R u32 Z1560 32) 63),(R u52 Z2557 52),Z3716⟩,⟨Z906,(R u37 Z1878 37),Z2842,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3936,(R u65 Z26 65),(R u65 Z26 65)⟩,Z968,(R u101 Z1933 101),(R Z2908 u116 116)⟩,⟨⟨Z308,Z4021,Z308,Z308⟩,(R u21 Z1144 21),(R Z2164 u108 108),Z3205⟩,⟨⟨Z517,Z4129,Z517,Z517⟩,(R Z1389 u92 92),Z2382,Z3522⟩,⟨Z722,Z1659,(R Z2643 u116 116),Z3794⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3956,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1010 u28 28),(R u101 Z1987 101),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z441 65),Z4042,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1200 32),(R Z2221 u108 108),Z3319⟩,⟨⟨Z546,Z4152,Z546,Z546⟩,(R u32 Z1501 32),(R (R Z2434 u79 79) u127 127),Z3591⟩,⟨Z792,(R u100 Z1753 100),(R u101 (R u85 Z2745 85) 101),Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3976 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1062 85),Z2046,(R u121 Z2982 121)⟩,⟨⟨Z474,Z4063,Z474,Z474⟩,(R u57 Z1251 57),Z2333,Z3384⟩,⟨(R (R Z591 u28 28) u44 44),Z1533,(R Z2483 u108 108),Z3663⟩,⟨(R u21 (R u1 Z849 1) 21),Z1809,Z2797,(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z178,Z3998,Z178,Z178⟩,(R u85 Z1103 85),(R u57 Z2080 57),(R u57 Z3112 57)⟩,⟨⟨Z497,Z4096,Z497,Z497⟩,(R Z1336 u92 92),Z2361,Z3449⟩,⟨(R (R Z666 u69 69) u79 79),(R u63 Z1566 63),(R Z2589 u116 116),Z3724⟩,⟨Z924,(R u101 Z1889 101),Z2859,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3923,(R u1 Z5 1),(R u1 Z5 1)⟩,Z933,(R u101 Z1896 101),Z2869⟩,⟨⟨(R u100 Z185 100),Z4003,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1109 85),(R u121 Z2106 121),(R u121 Z3138 121)⟩,⟨⟨Z502,Z4116,Z502,Z502⟩,Z1341,Z2368,Z3467⟩,⟨Z678,(R (R (R Z1602 u79 79) u96 96) u127 127),(R u52 Z2598 52),Z3756⟩⟩,⟨⟨⟨Z35,Z3943,Z35,Z35⟩,Z980,(R u101 Z1939 101),(R u57 Z2927 57)⟩,⟨⟨Z401,Z4027,Z401,Z401⟩,(R u85 Z1166 85),Z2170,Z3210⟩,⟨⟨Z522,Z4136,Z522,Z522⟩,(R u21 Z1452 21),Z2389,Z3557⟩,⟨Z749,(R u101 (R u65 Z1692 65) 101),(R u52 Z2651 52),Z3823⟩⟩,⟨⟨⟨Z88,(R Z3963 u79 79),Z88,Z88⟩,(R (R Z1037 u92 92) u116 116),Z2011,(R u121 Z2944 121)⟩,⟨⟨Z455,Z4048,Z455,Z455⟩,Z1220,Z2299,Z3327⟩,⟨⟨(R Z559 u79 79),Z4163,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u32 Z1511 32),(R (R Z2458 u44 44) u64 64),Z3616⟩,⟨(R u32 Z797 32),Z1765,Z2768,Z3878⟩⟩,⟨⟨⟨Z141,Z3983,Z141,Z141⟩,(R u85 Z1069 85),Z2052,(R u121 Z3040 121)⟩,⟨⟨Z479,Z4085,Z479,Z479⟩,(R u121 Z1274 121),Z2342,Z3424⟩,⟨(R (R Z615 u92 92) u108 108),Z1546,Z2511,Z3689⟩,⟨Z883,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u63 Z2811 63),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3929,(R u1 Z16 1),(R u1 Z16 1)⟩,Z944,Z1905,Z2893⟩,⟨⟨(R Z270 u5 5),Z4009,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1130 21),Z2135,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z506,Z4120,Z506,Z506⟩,(R (R Z1363 u28 28) u59 59),Z2372,Z3501⟩,⟨Z695,(R u32 Z1609 32),Z2606,Z3761⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3948,(R u1 Z43 1),(R u1 Z43 1)⟩,Z985,(R u37 Z1961 37),(R u121 Z2931 121)⟩,⟨⟨(R u1 Z408 1),Z4032,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1187 32),(R (R Z2195 u44 44) u59 59),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z530,Z4142,Z530,Z530⟩,Z1470,(R u63 Z2398 63),Z3569⟩,⟨(R u32 Z783 32),Z1712,Z2700,Z3833⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3968 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1041 u92 92) u116 116),Z2026,(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨Z463,Z4055,Z463,Z463⟩,(R Z1230 u96 96),(R u101 Z2316 101),Z3337⟩,⟨Z565,(R u32 Z1515 32),Z2464,Z3632⟩,⟨Z821,(R u100 Z1796 100),Z2778,Z3882⟩⟩,⟨⟨⟨Z155,Z3989,Z155,Z155⟩,(R u21 Z1077 21),Z2057,(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,⟨⟨Z486,Z4089,Z486,Z486⟩,Z1294,Z2346,Z3434⟩,⟨(R Z639 u5 5),(R u63 (R u32 Z1557 32) 63),(R u52 Z2542 52),Z3710⟩,⟨Z900,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u63 Z2824 63),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3933,(R u65 Z22 65),(R u65 Z22 65)⟩,Z959,(R u37 Z1911 37),Z2905⟩,⟨⟨(R Z296 u69 69),Z4017,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1140 21),(R Z2142 u58 58),Z3187⟩,⟨⟨Z513,Z4126,Z513,Z513⟩,(R Z1367 u59 59),Z2378,Z3517⟩,⟨Z718,(R (R u32 Z1630 32) u64 64),Z2639,Z3767⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3953,(R u65 Z63 65),(R u65 Z63 65)⟩,Z992,(R u37 Z1972 37),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z434 65),Z4039,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1196 32),(R Z2218 u108 108),(R (R Z3314 u96 96) u127 127)⟩,⟨⟨Z534,Z4148,Z534,Z534⟩,(R u85 Z1490 85),Z2409,Z3575⟩,⟨(R u32 Z789 32),(R u100 Z1749 100),(R u37 (R u21 Z2720 21) 37),Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3973 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u100 Z2043 100),(R u121 Z2979 121)⟩,⟨⟨Z471,Z4059,Z471,Z471⟩,(R u57 Z1242 57),Z2329,Z3353⟩,⟨(R (R Z588 u28 28) u44 44),Z1519,Z2477,Z3645⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1800 100),Z2793,Z3886⟩⟩,⟨⟨⟨Z175,Z3995,Z175,Z175⟩,(R u21 Z1082 21),(R u57 Z2070 57),Z3105⟩,⟨⟨Z492,Z4093,Z492,Z492⟩,(R Z1313 u58 58),Z2354,Z3443⟩,⟨(R Z644 u5 5),(R u32 Z1561 32),Z2560,Z3718⟩,⟨Z920,(R u37 Z1879 37),(R Z2853 u127 127),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3938,(R u65 Z27 65),(R u65 Z27 65)⟩,Z969,(R u101 Z1934 101),(R Z2910 u116 116)⟩,⟨⟨(R Z323 u5 5),Z4023,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1145 21),(R Z2165 u108 108),Z3206⟩,⟨⟨Z518,Z4131,Z518,Z518⟩,(R Z1390 u92 92),Z2383,Z3524⟩,⟨Z723,(R u37 (R u1 Z1666 1) 37),(R Z2644 u116 116),Z3795⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3957,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1016,(R u101 Z1995 101),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z443 65),Z4043,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1202 32),Z2276,Z3321⟩,⟨⟨Z547,Z4154,Z547,Z547⟩,(R u32 Z1503 32),Z2435,Z3602⟩,⟨(R u32 Z793 32),(R u100 Z1754 100),(R u101 (R u85 Z2746 85) 101),Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3977 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1064 85),(R u100 Z2048 100),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z475,Z4081,Z475,Z475⟩,Z1256,Z2335,Z3403⟩,⟨Z593,Z1536,(R Z2484 u108 108),Z3665⟩,⟨(R u85 (R u65 Z862 65) 85),Z1811,Z2802,Z3898⟩⟩,⟨⟨⟨Z181,Z3999,Z181,Z181⟩,(R u85 Z1105 85),(R u121 Z2093 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z498,Z4099,Z498,Z498⟩,(R Z1337 u92 92),Z2362,Z3454⟩,⟨(R (R Z668 u69 69) u79 79),(R u63 Z1569 63),(R Z2590 u116 116),Z3733⟩,⟨Z925,(R u101 Z1890 101),Z2862,(R Z3919 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3924,(R u1 Z7 1),(R u1 Z7 1)⟩,Z934,(R u101 Z1898 101),(R u52 Z2878 52)⟩,⟨⟨(R u100 Z186 100),Z4004,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1111 85),Z2112,Z3158⟩,⟨⟨Z503,Z4117,Z503,Z503⟩,Z1352,Z2369,Z3488⟩,⟨Z681,(R (R (R Z1603 u79 79) u96 96) u127 127),(R u52 Z2600 52),Z3758⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3944,(R u1 Z37 1),(R u1 Z37 1)⟩,Z981,(R u101 Z1941 101),(R u57 Z2928 57)⟩,⟨⟨Z402,Z4028,Z402,Z402⟩,(R u85 Z1168 85),(R (R Z2191 u44 44) u59 59),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z524,Z4137,Z524,Z524⟩,(R u21 Z1456 21),(R u63 Z2390 63),Z3563⟩,⟨Z777,(R u101 (R u65 Z1698 65) 101),(R u52 Z2654 52),Z3825⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3964 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1038 u116 116),Z2019,(R u121 Z2945 121)⟩,⟨⟨Z459,Z4051,Z459,Z459⟩,Z1221,(R u101 Z2304 101),Z3328⟩,⟨(R Z560 u79 79),(R u32 Z1512 32),(R Z2459 u64 64),Z3618⟩,⟨Z814,Z1782,Z2770,Z3879⟩⟩,⟨⟨⟨Z146,Z3984,Z146,Z146⟩,(R u85 Z1073 85),(R u100 Z2054 100),(R u121 Z3041 121)⟩,⟨⟨Z480,Z4086,Z480,Z480⟩,(R u121 Z1277 121),Z2343,Z3427⟩,⟨(R (R Z616 u92 92) u108 108),(R Z1550 u96 96),(R u121 Z2516 121),Z3691⟩,⟨Z894,(R (R u100 Z1866 100) u108 108),(R u63 Z2814 63),Z3904⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3930,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z945,(R u37 Z1907 37),Z2894⟩,⟨⟨Z284,Z4010,Z284,Z284⟩,(R u21 Z1131 21),(R (R Z2138 u44 44) u58 58),(R Z3182 u64 64)⟩,⟨⟨Z509,Z4122,Z509,Z509⟩,(R (R Z1364 u28 28) u59 59),Z2373,Z3505⟩,⟨Z697,(R u32 (R Z1627 u28 28) 32),Z2613,Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3950,(R u1 Z44 1),(R u1 Z44 1)⟩,Z988,(R u37 Z1962 37),(R u121 Z2932 121)⟩,⟨⟨(R u1 Z411 1),Z4034,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1190 32),(R Z2196 u59 59),(R u124 Z3301 124)⟩,⟨⟨Z531,Z4143,Z531,Z531⟩,(R u85 Z1475 85),(R u63 Z2399 63),Z3570⟩,⟨Z784,Z1729,(R u37 (R u21 Z2710 21) 37),Z3835⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3970 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1044 21),Z2031,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨Z465,Z4056,Z465,Z465⟩,(R Z1232 u96 96),(R u101 Z2317 101),Z3339⟩,⟨Z566,(R u32 Z1516 32),Z2469,Z3635⟩,⟨(R (R Z827 u79 79) u96 96),(R u100 Z1797 100),Z2790,Z3883⟩⟩,⟨⟨⟨Z158,Z3990,Z158,Z158⟩,(R u21 Z1078 21),Z2061,(R u124 (R (R (R Z3102 u92 92) u108 108) u116 116) 124)⟩,⟨⟨Z488,Z4090,Z488,Z488⟩,(R (R Z1310 u28 28) u58 58),Z2348,Z3437⟩,⟨(R Z640 u5 5),(R u32 Z1558 32),(R u52 Z2545 52),Z3713⟩,⟨Z901,(R (R (R u100 Z1870 100) u108 108) u116 116),Z2829,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3934,(R u65 Z23 65),(R u65 Z23 65)⟩,Z962,(R u37 Z1913 37),(R Z2906 u116 116)⟩,⟨⟨(R Z298 u69 69),Z4018,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1141 21),(R (R Z2143 u44 44) u58 58),Z3199⟩,⟨⟨Z515,Z4127,Z515,Z515⟩,Z1378,Z2379,Z3519⟩,⟨Z719,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2641 u116 116),Z3774⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3954,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u52 Z999 52),(R u101 Z1985 101),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z437 65),Z4040,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1197 32),(R Z2219 u108 108),Z3317⟩,⟨⟨Z541,Z4149,Z541,Z541⟩,Z1496,Z2413,Z3578⟩,⟨Z790,(R u100 Z1750 100),(R u101 (R u85 Z2736 85) 101),Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3974 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1060 85),(R u100 Z2044 100),(R u121 Z2980 121)⟩,⟨⟨Z472,Z4060,Z472,Z472⟩,(R u57 Z1245 57),Z2330,Z3357⟩,⟨(R (R Z589 u28 28) u44 44),Z1525,Z2481,Z3651⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1801 100),Z2794,Z3895⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3996,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1083 21),(R u57 Z2074 57),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z495,Z4094,Z495,Z495⟩,(R (R Z1314 u28 28) u58 58),Z2356,Z3446⟩,⟨Z651,(R u63 (R u32 Z1562 32) 63),Z2586,Z3719⟩,⟨Z922,(R u37 Z1882 37),(R Z2856 u127 127),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3940 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,(R u101 Z1936 101),(R Z2911 u116 116)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4024,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1156 85),(R Z2166 u108 108),Z3207⟩,⟨⟨Z519,Z4133,Z519,Z519⟩,(R Z1391 u92 92),(R u63 Z2385 63),Z3525⟩,⟨Z745,(R u37 (R u1 Z1672 1) 37),(R Z2645 u116 116),Z3810⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3959,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1021,(R u101 Z1996 101),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z447 65),Z4044,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1205,(R u37 Z2278 37),Z3322⟩,⟨⟨Z548,Z4155,Z548,Z548⟩,(R u32 Z1504 32),Z2439,Z3613⟩,⟨(R u32 Z794 32),Z1755,Z2753,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3979 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1065 85),(R u100 Z2049 100),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z476,Z4082,Z476,Z476⟩,(R u121 Z1265 121),Z2339,Z3408⟩,⟨Z596,Z1543,(R Z2486 u108 108),Z3666⟩,⟨(R u85 (R u65 Z868 65) 85),Z1817,Z2803,Z3899⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4000,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1106 85),(R u121 Z2096 121),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z499,Z4100,Z499,Z499⟩,(R Z1338 u92 92),Z2365,Z3458⟩,⟨(R Z669 u69 69),(R u63 Z1571 63),(R Z2591 u116 116),Z3735⟩,⟨Z929,(R u101 Z1891 101),Z2863,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3926,(R u1 Z9 1),(R u1 Z9 1)⟩,Z936,(R u101 Z1901 101),(R Z2883 u64 64)⟩,⟨⟨(R u100 Z187 100),Z4007,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1112 85),Z2117,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z504,Z4118,Z504,Z504⟩,Z1355,Z2370,Z3495⟩,⟨Z684,(R (R (R Z1604 u79 79) u96 96) u127 127),(R u52 Z2601 52),Z3759⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3945,(R u1 Z38 1),(R u1 Z38 1)⟩,Z982,Z1958,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z404,Z4029,Z404,Z404⟩,(R u85 Z1170 85),(R (R Z2193 u44 44) u59 59),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z528,Z4139,Z528,Z528⟩,(R u21 Z1458 21),(R u63 Z2392 63),Z3564⟩,⟨(R u32 Z780 32),(R u101 (R u65 Z1703 65) 101),(R u52 Z2660 52),Z3829⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3965 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1039 u92 92) u116 116),Z2020,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨Z460,Z4052,Z460,Z460⟩,Z1227,(R u101 Z2311 101),Z3331⟩,⟨Z562,(R u32 Z1513 32),(R (R Z2460 u44 44) u64 64),Z3619⟩,⟨Z816,Z1785,Z2771,Z3880⟩⟩,⟨⟨⟨Z149,Z3985,Z149,Z149⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z2055 100),(R u124 (R (R Z3099 u108 108) u116 116) 124)⟩,⟨⟨Z481,Z4087,Z481,Z481⟩,(R u121 Z1280 121),Z2344,Z3432⟩,⟨(R (R Z617 u92 92) u108 108),Z1553,Z2537,Z3707⟩,⟨Z897,(R (R u100 Z1867 100) u116 116),(R u63 Z2815 63),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3931,(R u65 Z19 65),(R u65 Z19 65)⟩,Z954,(R u37 Z1908 37),Z2899⟩,⟨⟨Z288,Z4013,Z288,Z288⟩,(R u21 Z1132 21),(R (R Z2140 u44 44) u58 58),(R Z3183 u58 58)⟩,⟨⟨Z510,Z4124,Z510,Z510⟩,(R (R Z1365 u28 28) u59 59),Z2374,Z3510⟩,⟨Z701,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2620 u59 59),Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3951,(R u1 Z45 1),(R u1 Z45 1)⟩,Z989,(R u37 Z1969 37),(R u121 Z2933 121)⟩,⟨⟨(R u1 Z417 1),Z4036,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1191 32),Z2213,(R u124 Z3302 124)⟩,⟨⟨Z532,Z4144,Z532,Z532⟩,(R u85 Z1481 85),(R u63 Z2401 63),Z3572⟩,⟨(R u32 Z785 32),Z1732,(R u37 (R u21 Z2716 21) 37),Z3840⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3971 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1046 21),(R Z2034 u36 36),(R u121 Z2977 121)⟩,⟨⟨Z469,Z4057,Z469,Z469⟩,Z1235,(R u101 Z2320 101),Z3341⟩,⟨Z567,Z1517,Z2471,Z3637⟩,⟨(R (R Z828 u79 79) u96 96),(R u100 Z1798 100),Z2791,Z3884⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3991,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1080 21),Z2064,(R u124 (R (R (R Z3103 u92 92) u108 108) u116 116) 124)⟩,⟨⟨Z489,Z4091,Z489,Z489⟩,(R (R Z1311 u28 28) u58 58),Z2349,Z3439⟩,⟨(R Z642 u5 5),(R u32 Z1559 32),(R u52 Z2553 52),Z3715⟩,⟨Z903,(R u37 Z1873 37),Z2839,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3935,(R u65 Z25 65),(R u65 Z25 65)⟩,Z967,(R u101 Z1932 101),(R Z2907 u116 116)⟩,⟨⟨Z300,Z4020,Z300,Z300⟩,(R u21 Z1142 21),Z2148,Z3200⟩,⟨⟨Z516,Z4128,Z516,Z516⟩,(R Z1388 u92 92),Z2381,Z3521⟩,⟨Z721,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z2642 u116 116),Z3787⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3955,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1001,(R u101 Z1986 101),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z440 65),Z4041,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1199 32),(R Z2220 u108 108),Z3318⟩,⟨⟨Z542,Z4150,Z542,Z542⟩,Z1500,(R (R Z2432 u79 79) u127 127),Z3579⟩,⟨(R u32 Z791 32),(R u100 Z1752 100),(R u101 (R u85 Z2742 85) 101),Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3975 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1061 85),Z2045,(R u121 Z2981 121)⟩,⟨⟨Z473,Z4061,Z473,Z473⟩,(R u57 Z1248 57),Z2332,Z3380⟩,⟨(R (R Z590 u28 28) u44 44),Z1532,(R Z2482 u108 108),Z3661⟩,⟨(R u21 (R u1 Z847 1) 21),Z1808,Z2796,Z3896⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3997,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1085 21),(R u57 Z2076 57),(R u57 Z3111 57)⟩,⟨⟨Z496,Z4095,Z496,Z496⟩,(R Z1335 u92 92),Z2359,Z3447⟩,⟨Z654,(R u63 (R u32 Z1563 32) 63),(R Z2588 u116 116),Z3722⟩,⟨Z923,(R u37 (R Z1888 u5 5) 37),(R Z2858 u127 127),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3941,(R u65 Z32 65),(R u65 Z32 65)⟩,Z971,(R u101 Z1937 101),(R u57 Z2924 57)⟩,⟨⟨Z353,Z4025,Z353,Z353⟩,(R u85 Z1157 85),(R Z2167 u108 108),Z3208⟩,⟨⟨Z520,Z4134,Z520,Z520⟩,(R Z1392 u92 92),Z2387,Z3545⟩,⟨Z747,(R u37 (R u1 Z1677 1) 37),Z2646,Z3816⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3961 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1027,(R u101 Z1997 101),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z449 65),Z4045,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1214,(R u37 Z2287 37),Z3323⟩,⟨⟨Z554,Z4158,Z554,Z554⟩,Z1506,(R (R Z2456 u44 44) u64 64),Z3614⟩,⟨Z795,Z1758,Z2764,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3981,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1066 85),(R u100 Z2050 100),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z477,Z4083,Z477,Z477⟩,(R u121 Z1268 121),Z2340,Z3412⟩,⟨(R Z613 u108 108),Z1544,(R Z2487 u108 108),Z3668⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1848 100),Z2804,Z3900⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4001,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1107 85),(R u121 Z2100 121),(R u57 Z3124 57)⟩,⟨⟨Z500,Z4114,Z500,Z500⟩,Z1339,Z2366,Z3460⟩,⟨(R (R Z670 u69 69) u79 79),(R u63 Z1572 63),(R Z2593 u116 116),Z3742⟩,⟨Z930,(R u101 Z1894 101),(R u52 Z2865 52),Z3921⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
