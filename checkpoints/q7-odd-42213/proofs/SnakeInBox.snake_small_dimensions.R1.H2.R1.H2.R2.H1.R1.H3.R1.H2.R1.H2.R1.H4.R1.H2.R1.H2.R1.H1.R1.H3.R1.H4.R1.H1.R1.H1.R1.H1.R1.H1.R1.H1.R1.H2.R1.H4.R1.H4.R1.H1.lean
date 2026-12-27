import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s2506320 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326221) (lf 57349) (lf 57349)) (lf 1368227) (lf 125908377247941) (lf 69825364418639)) (node (node (lf 92918464454789) (lf 3211615) (lf 92918464454789) (lf 92918464454789)) (lf 15906250925) (lf 1695939) (lf 61029942616135)) (node (node (lf 29139004465171) (lf 14228414548) (lf 29139004465171) (lf 29139004465171)) (lf 32988905898004) (lf 123709085556881) (lf 13503584176538449985582)) (node (node (lf 12550627475) (lf 13423370312) (lf 12550627475) (lf 12550627475)) (lf 864795044787683484) (lf 123709622493385) (lf 2039929))) (node (node (node (lf 873787397950718084) (lf 3326241) (lf 873787397950718084) (lf 873787397950718084)) (lf 6641602578041397330052) (lf 98530627489893313900199942) (lf 140202699579599)) (node (node (lf 112710479126669) (lf 3342703) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 15906513101) (lf 9076870068535266394278)) (node (node (lf 12147990677) (lf 14362673238) (lf 12147990677) (lf 12147990677)) (lf 1499317) (lf 14698602707) (lf 16040730801)) (node (node (lf 6936696433977169445004) (lf 16644595832) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12953575607) (lf 4501428942933745877018) (lf 8255152189))) (node (node (node (lf 13221798021) (lf 3326251) (lf 13221798021) (lf 13221798021)) (lf 8486322021408760414342) (lf 1646665) (lf 141302345474257)) (node (node (lf 1187857) (lf 126453501706256) (lf 1187857) (lf 1187857)) (lf 11879702697) (lf 6375989263) (lf 15638257833)) (node (node (lf 14429642899) (lf 125356405981236) (lf 14429642899) (lf 14429642899)) (lf 4094124059) (lf 9003002018649834406036) (lf 2023669)) (node (node (lf 999903581619536014) (lf 14227955796) (lf 999903581619536014) (lf 999903581619536014)) (lf 35738289143856) (lf 51133398294557) (lf 141304358985951))) (node (node (node (lf 11208417415) (lf 3211591) (lf 11208417415) (lf 11208417415)) (lf 1925295) (lf 7969930299079227113608) (lf 59930162520101)) (node (node (lf 7674638256168252833928) (lf 126454307012636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959873587) (lf 53331750412305) (lf 1941739)) (node (node (lf 1319063) (lf 15772074038) (lf 1319063) (lf 1319063)) (lf 35738221912093) (lf 9076798002144061571270) (lf 16712114405)) (node (node (lf 1843361) (lf 139653010145376) (lf 1843361) (lf 1843361)) (lf 46734412161093) (lf 123709890928845) (lf 1157564758855778496)))) (node (node (node (node (lf 548871) (lf 3326229) (lf 548871) (lf 548871)) (lf 29140078338053) (lf 7822338331541218279556) (lf 123710025195735)) (node (node (lf 110512261111941) (lf 3342687) (lf 110512261111941) (lf 110512261111941)) (lf 12684992653) (lf 1925339) (lf 61029808365607)) (node (node (lf 46731190509573) (lf 15436374118) (lf 46731190509573) (lf 46731190509573)) (lf 34638307680279) (lf 15101206673) (lf 17114718415)) (node (node (lf 1286173) (lf 14362894422) (lf 1286173) (lf 1286173)) (lf 35738356244535) (lf 14564368585) (lf 9445854497302812360920))) (node (node (node (lf 4630585349) (lf 3309861) (lf 4630585349) (lf 4630585349)) (lf 56628540137479) (lf 127007486189767) (lf 9371954918371161194702)) (node (node (lf 112711552966797) (lf 85771570872336) (lf 112711552966797) (lf 112711552966797)) (lf 16040468655) (lf 15906611405) (lf 9076870067985174806694)) (node (node (lf 14295670933) (lf 1376363) (lf 14295670933) (lf 14295670933)) (lf 2039991) (lf 1744981) (lf 1153052362330144944)) (node (node (lf 8117414157133615890572) (lf 117661166649416) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 17114341567) (lf 14832853147) (lf 8188035132))) (node (node (node (lf 2617319431) (lf 3309873) (lf 2617319431) (lf 2617319431)) (lf 128104984289447) (lf 360328107062231048) (lf 9445746397716005191840)) (node (node (lf 2951623176328392572936) (lf 10940022812) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 97318390276241) (lf 14966989007) (lf 15638241449)) (node (node (lf 12282159239) (lf 136351522422836) (lf 12282159239) (lf 12282159239)) (lf 12685107355) (lf 1761367) (lf 2007219)) (node (node (lf 53328528777233) (lf 123159664394326) (lf 53328528777233) (lf 53328528777233)) (lf 17248559295) (lf 53332555767837) (lf 9445881521099733975230))) (node (node (node (lf 1122313) (lf 3162443) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 8560262142083443753096) (lf 59930162274341)) (node (node (lf 3422724115) (lf 139648446742556) (lf 3422724115) (lf 3422724115)) (lf 12148170899) (lf 12396644407632502292552) (lf 1941613)) (node (node (lf 1220745) (lf 13087801408) (lf 1220745) (lf 1220745)) (lf 4094074925) (lf 9076798002144061472918) (lf 16443547829)) (node (node (lf 10805813393) (lf 136354743648356) (lf 10805813393) (lf 10805813393)) (lf 46734143692805) (lf 1008927827197329612) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 3293463) (lf 1204357) (lf 1204357)) (lf 10773348923200854310916) (lf 47834058006599) (lf 140202833862871)) (node (node (lf 13490266249) (lf 3342691) (lf 13490266249) (lf 13490266249)) (lf 1433647) (lf 6241787981) (lf 495453140528414758)) (node (node (lf 10182981046450943836164) (lf 17046986878) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 30239925518358) (lf 6107603027) (lf 140203773255855)) (node (node (lf 51129505521685) (lf 15302418532) (lf 51129505521685) (lf 51129505521685)) (lf 69823350956079) (lf 16711950553) (lf 1007675))) (node (node (node (lf 9463472261) (lf 3260711) (lf 9463472261) (lf 9463472261)) (lf 127005875314855) (lf 127007083520135) (lf 53332689952801)) (node (node (lf 9731956871) (lf 100065222246416) (lf 9731956871) (lf 9731956871)) (lf 12819226767) (lf 1695823) (lf 66527500755017)) (node (node (lf 7822230220957683957892) (lf 100067638165556) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16711590057) (lf 50583239802900) (lf 1153051262549885104)) (node (node (lf 14966546575) (lf 13422649416) (lf 14966546575) (lf 14966546575)) (lf 12819292335) (lf 14698569883) (lf 69827243663455))) (node (node (node (lf 4764917767) (lf 3244351) (lf 4764917767) (lf 4764917767)) (lf 876591) (lf 114912455614661) (lf 1859683)) (node (node (lf 114908697059465) (lf 105563585773596) (lf 114908697059465) (lf 114908697059465)) (lf 11879686289) (lf 16040714439) (lf 16712016041)) (node (node (lf 14429642899) (lf 13087719478) (lf 14429642899) (lf 14429642899)) (lf 35738222026805) (lf 52232641372183) (lf 2023603)) (node (node (lf 1297089471455658000) (lf 15772336214) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 581699) (lf 6241820749) (lf 17249067257))) (node (node (node (lf 1188989884648439812) (lf 3293515) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 7315267629) (lf 647235) (lf 486445941139210276)) (node (node (lf 10403094675) (lf 12080930868) (lf 10403094675) (lf 10403094675)) (lf 6863008549520194945170) (lf 14027448521) (lf 15906676941)) (node (node (lf 1269787) (lf 123158187999296) (lf 1269787) (lf 1269787)) (lf 106115557187765) (lf 136903762043093) (lf 16712130775)) (node (node (lf 123708011454621) (lf 136354877866086) (lf 123708011454621) (lf 123708011454621)) (lf 97926681079912863791333380) (lf 1008927826794610844) (lf 3293443)))) (node (node (node (node (lf 1335431) (lf 3178785) (lf 1335431) (lf 1335431)) (lf 125906229469349) (lf 56629748359175) (lf 17114603743)) (node (node (lf 86321394720901) (lf 3342701) (lf 86321394720901) (lf 86321394720901)) (lf 4228243495) (lf 5167947789) (lf 128108608413863)) (node (node (lf 99516339626131) (lf 1376323) (lf 99516339626131) (lf 99516339626131)) (lf 105015642742935) (lf 102157552558725185994768402) (lf 17248936169)) (node (node (lf 121506572230805) (lf 1925187) (lf 121506572230805) (lf 121506572230805)) (lf 11732696719620923932718) (lf 6376104027) (lf 17114816699))) (node (node (node (lf 11074117765) (lf 3195179) (lf 11074117765) (lf 11074117765)) (lf 127005875298439) (lf 127008023044231) (lf 53332622835744)) (node (node (lf 11745222791) (lf 109960827043856) (lf 11745222791) (lf 11745222791)) (lf 35737416622097) (lf 6375989319) (lf 128108608659657)) (node (node (lf 1252030384766599174) (lf 109963242962996) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 2039977) (lf 119311307415701) (lf 811091)) (node (node (lf 855771900466610318) (lf 117661971955796) (lf 855771900466610318) (lf 855771900466610318)) (lf 9371810785588751548590) (lf 53332555817045) (lf 69827176546398))) (node (node (node (lf 11208302727) (lf 3178821) (lf 11208302727) (lf 11208302727)) (lf 1532077) (lf 128107132035271) (lf 8634112179769926238370)) (node (node (lf 7674566190327676371080) (lf 116558702215196) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 8781650092566125265038) (lf 893035)) (node (node (lf 14429905047) (lf 123157516910646) (lf 14429905047) (lf 14429905047)) (lf 4094124061) (lf 51682885550102) (lf 1859795)) (node (node (lf 12953329821) (lf 126458870415456) (lf 12953329821) (lf 12953329821)) (lf 1630403) (lf 105180088500219139439820828) (lf 141304358772929))) (node (node (node (lf 11342520455) (lf 3342673) (lf 11342520455) (lf 11342520455)) (lf 7315365933) (lf 1695949) (lf 9003056068993060733092)) (node (node (lf 12013756563) (lf 548899) (lf 12013756563) (lf 12013756563)) (lf 33538661720085) (lf 14027448465) (lf 1957999)) (node (node (lf 12550643867) (lf 15772155968) (lf 12550643867) (lf 12550643867)) (lf 106115557138589) (lf 15101272279) (lf 17114783927)) (node (node (lf 319523) (lf 17046683755) (lf 319523) (lf 319523)) (lf 112713432342661) (lf 53332690001999) (lf 3178761))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 155653) (lf 155653)) (lf 1466531) (lf 117111747289221) (lf 12913153249393756520526)) (node (node (lf 110510650499205) (lf 3244383) (lf 110510650499205) (lf 110510650499205)) (lf 12684992677) (lf 1794255) (lf 61029942616103)) (node (node (lf 46731190509587) (lf 14362632278) (lf 46731190509587) (lf 46731190509587)) (lf 9002857884217955877012) (lf 14027432081) (lf 17114718439)) (node (node (lf 14698111123) (lf 14227767363) (lf 14698111123) (lf 14698111123)) (lf 864795044787617948) (lf 136904298930389) (lf 17249018101))) (node (node (node (lf 1089541) (lf 3178789) (lf 1089541) (lf 1089541)) (lf 8412526040113556504708) (lf 98531217785703672605851654) (lf 14967038159)) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (lf 4058562945784431820814) (lf 14832738501) (lf 8781695141208057757862)) (node (node (lf 14295474325) (lf 15033761888) (lf 14295474325) (lf 14295474325)) (lf 12953510057) (lf 14430134419) (lf 17248919761)) (node (node (lf 8117288054694580748428) (lf 17046683715) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 140200686117047) (lf 14967087323) (lf 7315628093))) (node (node (node (lf 7231862348606289805445) (lf 3178801) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486322024707295297670) (lf 44535120453701) (lf 123709890896033)) (node (node (lf 44533509398541) (lf 15771762704) (lf 44533509398541) (lf 44533509398541)) (lf 106114751783057) (lf 7449731087) (lf 128108608430249)) (node (node (lf 1237127) (lf 126455917625396) (lf 1237127) (lf 1237127)) (lf 4228341811) (lf 9002984002601856041108) (lf 2056437)) (node (node (lf 999903581216882830) (lf 15772319828) (lf 999903581216882830) (lf 999903581216882830)) (lf 35738289143840) (lf 6241869853) (lf 141304358887647))) (node (node (node (lf 13355901063) (lf 3227975) (lf 13355901063) (lf 13355901063)) (lf 1532067) (lf 8560226109437932765320) (lf 55531981545509)) (node (node (lf 1204243) (lf 10469859356) (lf 1204243) (lf 1204243)) (lf 3691405331) (lf 53331750395977) (lf 1958123)) (node (node (lf 1237129) (lf 136351656640566) (lf 1237129) (lf 1237129)) (lf 4362575917) (lf 8191327264458147414166) (lf 16712114389)) (node (node (lf 12953329809) (lf 126459138850916) (lf 12953329809) (lf 12953329809)) (lf 55530505183301) (lf 123709890928797) (lf 3162371)))) (node (node (node (node (lf 548883) (lf 3211543) (lf 548883) (lf 548883)) (lf 55528894341157) (lf 8412634141899923931268) (lf 140202833862875)) (node (node (lf 11342585993) (lf 3162467) (lf 11342585993) (lf 11342585993)) (lf 15906349229) (lf 1053962173398220994) (lf 56631493189671)) (node (node (lf 46732801187861) (lf 1335403) (lf 46732801187861) (lf 46732801187861)) (lf 34638307581975) (lf 8265082710607389065360) (lf 17114718383)) (node (node (lf 33537319477275) (lf 15033172035) (lf 33537319477275) (lf 33537319477275)) (lf 69823350956091) (lf 16711885013) (lf 2056315))) (node (node (node (lf 2483200005) (lf 3326245) (lf 2483200005) (lf 2483200005)) (lf 10846928735012479320070) (lf 113812943986823) (lf 1843297)) (node (node (lf 918828891648401540) (lf 10939924496) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226791) (lf 14832738445) (lf 1908841)) (node (node (lf 117108525670533) (lf 1925288) (lf 117108525670533) (lf 117108525670533)) (lf 12953493673) (lf 51132995624981) (lf 1071986469257216176)) (node (node (lf 12819112091) (lf 123158724870216) (lf 12819112091) (lf 12819112091)) (lf 12819325111) (lf 14967070931) (lf 67077457805372))) (node (node (node (lf 4764803079) (lf 3178813) (lf 4764803079) (lf 4764803079)) (lf 11879653541) (lf 468414498119122952) (lf 9445746397716005126304)) (node (node (lf 2951695233922430500872) (lf 11275567132) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 11879686313) (lf 16040730831) (lf 136904835899593)) (node (node (lf 14429642887) (lf 139650057355316) (lf 14429642887) (lf 14429642887)) (lf 12819325083) (lf 52232641470535) (lf 2056439)) (node (node (lf 53330676293661) (lf 125358687682646) (lf 53330676293661) (lf 53330676293661)) (lf 9445602264933595480224) (lf 6510321741) (lf 9445881521099197104318))) (node (node (node (lf 40133315338247) (lf 3195211) (lf 40133315338247) (lf 40133315338247)) (lf 3288703013) (lf 647245) (lf 486445941139456068)) (node (node (lf 5570207763) (lf 1376291) (lf 5570207763) (lf 5570207763)) (lf 12550856883) (lf 12396576851988690042896) (lf 7315693645)) (node (node (lf 1777813) (lf 109964048269376) (lf 1777813) (lf 1777813)) (lf 4094074909) (lf 9076798001593970114710) (lf 16443416757)) (node (node (lf 12953329821) (lf 139653278580836) (lf 12953329821) (lf 12953329821)) (lf 55530236715013) (lf 1008927827197329564) (lf 3227907)))) (node (node (node (node (lf 1335429) (lf 3326231) (lf 1335429) (lf 1335429)) (lf 99517413531813) (lf 56630151028807) (lf 15101321431)) (node (node (lf 1155085) (lf 3342697) (lf 1155085) (lf 1155085)) (lf 3288719399) (lf 7315529805) (lf 468430992672604198)) (node (node (lf 10537312403) (lf 12080971828) (lf 10537312403) (lf 10537312403)) (lf 34088551759894) (lf 5704933395) (lf 9372022478413690945710)) (node (node (lf 51131384602653) (lf 15435874371) (lf 51131384602653) (lf 51131384602653)) (lf 69823216705591) (lf 16711885001) (lf 8523833435))) (node (node (node (lf 10000343173) (lf 3309863) (lf 10000343173) (lf 10000343173)) (lf 127004935774343) (lf 127008023109831) (lf 53332622934096)) (node (node (lf 113809185431687) (lf 105562780467216) (lf 113809185431687) (lf 113809185431687)) (lf 16040452239) (lf 5436465223) (lf 66527500738633)) (node (node (lf 1237015) (lf 105565196386356) (lf 1237015) (lf 1237015)) (lf 2039989) (lf 46734747664404) (lf 1007715)) (node (node (lf 12819030159) (lf 15772221512) (lf 12819030159) (lf 12819030159)) (lf 140200551833775) (lf 16846119067) (lf 69827243663423))) (node (node (node (lf 4765048839) (lf 3277119) (lf 4765048839) (lf 4765048839)) (lf 10994736881380318609442) (lf 119310502125765) (lf 6913040483)) (node (node (lf 114910844559503) (lf 10469531676) (lf 114910844559503) (lf 114910844559503)) (lf 12953460905) (lf 13893165199) (lf 15638012073)) (node (node (lf 118209782145171) (lf 109963377180726) (lf 118209782145171) (lf 118209782145171)) (lf 35738222026781) (lf 51682885648454) (lf 2056419)) (node (node (lf 1297089473536073756) (lf 136353804124246) (lf 1297089473536073756) (lf 1297089473536073756)) (lf 680003) (lf 51132995575837) (lf 141304358969569))) (node (node (node (lf 9731907719) (lf 3342667) (lf 9731907719) (lf 9731907719)) (lf 4094009381) (lf 745551) (lf 9003074085041039229124)) (node (node (lf 12013707411) (lf 12215148598) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 114912858284177) (lf 15906676909)) (node (node (lf 1270046982634954770) (lf 125357211287616) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 106115557187741) (lf 14564384981) (lf 16712130743)) (node (node (lf 15100813457) (lf 139653412798566) (lf 15100813457) (lf 15100813457)) (lf 97926681115943859833552900) (lf 1826911) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3211553) (lf 1597575) (lf 1597575)) (lf 125905424130181) (lf 56630687948871) (lf 140202699612375)) (node (node (lf 95117487743109) (lf 3211631) (lf 95117487743109) (lf 95117487743109)) (lf 3154436111) (lf 7315628109) (lf 127008828350631)) (node (node (lf 117108525670547) (lf 1597608) (lf 117108525670547) (lf 117108525670547)) (lf 9076653868811560468630) (lf 14430150867) (lf 16040927441)) (node (node (lf 103914386186381) (lf 1597547) (lf 103914386186381) (lf 103914386186381)) (lf 11732696719070832541742) (lf 6241869907) (lf 16846119099))) (node (node (node (lf 13221601413) (lf 3244331) (lf 13221601413) (lf 13221601413)) (lf 6715398561535624495238) (lf 7896134315035445444742) (lf 53332488618016)) (node (node (lf 13892706439) (lf 116557896908816) (lf 13892706439) (lf 13892706439)) (lf 35737416605713) (lf 7449731143) (lf 128108608659625)) (node (node (lf 1252047976952643590) (lf 116560312827956) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 1116998272919437480) (lf 121510330671253) (lf 811059)) (node (node (lf 999887088542466190) (lf 123159530176596) (lf 999887088542466190) (lf 999887088542466190)) (lf 1581121) (lf 6510321755) (lf 69827176546366))) (node (node (node (lf 13355786375) (lf 3227973) (lf 13355786375) (lf 13355786375)) (lf 1925293) (lf 114912455614601) (lf 1876069)) (node (node (lf 7674638247921714299016) (lf 117658213859356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691421747) (lf 1712209) (lf 909419)) (node (node (lf 118209782145159) (lf 125356540198966) (lf 118209782145159) (lf 118209782145159)) (lf 35738221977645) (lf 122610110881991) (lf 1859763)) (node (node (lf 15100813469) (lf 15033262176) (lf 15100813469) (lf 15100813469)) (lf 1728707) (lf 123709890978005) (lf 17249018081))) (node (node (node (lf 13490004103) (lf 3162451) (lf 13490004103) (lf 13490004103)) (lf 11879686309) (lf 1679555) (lf 9003074083391570215076)) (node (node (lf 14161240211) (lf 1335363) (lf 14161240211) (lf 14161240211)) (lf 32988906012708) (lf 123709085556937) (lf 69826438291535)) (node (node (lf 14698127515) (lf 136352327729216) (lf 14698127515) (lf 14698127515)) (lf 106115557073053) (lf 136903762043081) (lf 16577781975)) (node (node (lf 417827) (lf 17047576702) (lf 417827) (lf 417827)) (lf 125908377215173) (lf 69825498701911) (lf 3211529))))) (node (node (node (node (node (lf 548869) (lf 3227925) (lf 548869) (lf 548869)) (lf 1859747) (lf 125907840311429) (lf 12913288357932669026382)) (node (node (lf 11342520453) (lf 3293535) (lf 11342520453) (lf 11342520453)) (lf 11611185293) (lf 1925327) (lf 57731273252903)) (node (node (lf 46732801122323) (lf 15033720928) (lf 46732801122323) (lf 46732801122323)) (lf 1499191) (lf 15101206729) (lf 16040911055)) (node (node (lf 14698373275) (lf 14228676692) (lf 14698373275) (lf 14698373275)) (lf 864795044384964764) (lf 15101272277) (lf 17249018089))) (node (node (node (lf 1409359877) (lf 3195173) (lf 1409359877) (lf 1409359877)) (lf 1368103) (lf 98531217821735768159698950) (lf 17114587351)) (node (node (lf 95118293049477) (lf 3187075) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 15906480325) (lf 9076843046387410583718)) (node (node (lf 12147925125) (lf 15302197348) (lf 12147925125) (lf 12147925125)) (lf 1581239) (lf 14698569875) (lf 17248690353)) (node (node (lf 8117414157133615939732) (lf 17047249022) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953575599) (lf 14832853203) (lf 8188166236))) (node (node (node (lf 1105927) (lf 3211569) (lf 1105927) (lf 1105927)) (lf 11342766245) (lf 57729259987013) (lf 9445746397716005191888)) (node (node (lf 44532435656713) (lf 136349106503696) (lf 44532435656713) (lf 44532435656713)) (lf 12953460911) (lf 4058707078566841466894) (lf 16712016101)) (node (node (lf 1499287) (lf 12080472116) (lf 1499287) (lf 1499287)) (lf 4501284810151336230938) (lf 9003002017000365523092) (lf 2007267)) (node (node (lf 1318945) (lf 136353669906516) (lf 1318945) (lf 1318945)) (lf 35738289045536) (lf 53332555767885) (lf 9445881521099734106334))) (node (node (node (lf 13356032135) (lf 3293511) (lf 13356032135) (lf 13356032135)) (lf 1925307) (lf 8560262138234951729288) (lf 59930430971973)) (node (node (lf 1543675923) (lf 15771861020) (lf 1543675923) (lf 1543675923)) (lf 12282405043) (lf 53331750395921) (lf 1925347)) (node (node (lf 14563860617) (lf 139650191573046) (lf 14563860617) (lf 14563860617)) (lf 4362575901) (lf 9076798002144061571222) (lf 16712114357)) (node (node (lf 15100813457) (lf 15301697636) (lf 15100813457) (lf 15100813457)) (lf 42336097181701) (lf 123709890863261) (lf 3187075)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227927) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275589) (lf 8412670172895966150788) (lf 15101321435)) (node (node (lf 13490069641) (lf 3228003) (lf 13490069641) (lf 13490069641)) (lf 15906218125) (lf 1679437) (lf 61029808136231)) (node (node (lf 46732801122309) (lf 1925283) (lf 46732801122309) (lf 46732801122309)) (lf 34088551858214) (lf 1728595) (lf 140203773452495)) (node (node (lf 51129237069845) (lf 15033983072) (lf 51129237069845) (lf 51129237069845)) (lf 35738356211759) (lf 136904298930377) (lf 1040507))) (node (node (node (lf 4630683653) (lf 3211559) (lf 4630683653) (lf 4630683653)) (lf 10847144907794593103878) (lf 127008023060679) (lf 53332690051153)) (node (node (lf 918828892453707908) (lf 11275468816) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745419407) (lf 15906480269) (lf 66527500755045)) (node (node (lf 117110136348821) (lf 16644374648) (lf 117110136348821) (lf 117110136348821)) (lf 1581237) (lf 51132995510293) (lf 1153052362329948336)) (node (node (lf 10805764239) (lf 125357748158536) (lf 10805764239) (lf 10805764239)) (lf 140200551866551) (lf 16846151899) (lf 7248511036))) (node (node (node (lf 4764852231) (lf 3309885) (lf 4764852231) (lf 4764852231)) (lf 15637815465) (lf 468418346611163144) (lf 9445746397715736690848)) (node (node (lf 2951695242168969052172) (lf 98966515908636) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 106114751766673) (lf 14027448463) (lf 128108474212521)) (node (node (lf 14429905047) (lf 105565330604086) (lf 14429905047) (lf 14429905047)) (lf 9224227824150620029082) (lf 52232641470487) (lf 2023651)) (node (node (lf 53330676293649) (lf 126458199326806) (lf 53330676293649) (lf 53330676293649)) (lf 1597507) (lf 53332555702301) (lf 9445881518900173848766))) (node (node (node (lf 40133315338245) (lf 3244363) (lf 40133315338245) (lf 40133315338245)) (lf 4094042157) (lf 630851) (lf 486445941139456036)) (node (node (lf 3422740499) (lf 1376419) (lf 3422740499) (lf 3422740499)) (lf 12282388627) (lf 12396644407632502292496) (lf 7315693613)) (node (node (lf 1777801) (lf 116561118134336) (lf 1777801) (lf 1777801)) (lf 4094009373) (lf 123709622509781) (lf 17114800375)) (node (node (lf 15100813469) (lf 15435915366) (lf 15100813469) (lf 15100813469)) (lf 55531042086981) (lf 1008927827197264028) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 3277083) (lf 1597573) (lf 1597573)) (lf 95119098552453) (lf 56630687899719) (lf 140202833862863)) (node (node (lf 9887797121270329483268) (lf 3178861) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228259887) (lf 6241755205) (lf 495453140528185382)) (node (node (lf 12147925139) (lf 12215189558) (lf 12147925139) (lf 12147925139)) (lf 12819292327) (lf 6107619411) (lf 16040960209)) (node (node (lf 51131384569877) (lf 15436636262) (lf 51131384569877) (lf 51131384569877)) (lf 69823216672815) (lf 9150593986187843240136) (lf 8523833403))) (node (node (node (lf 11074084997) (lf 3326247) (lf 11074084997) (lf 11074084997)) (lf 127005875364007) (lf 118211393151111) (lf 53332622934048)) (node (node (lf 11745239183) (lf 9664225296) (lf 11745239183) (lf 11745239183)) (lf 8781505959783715618958) (lf 6376005711) (lf 1621353597059760200)) (node (node (lf 47832446984211) (lf 12080144436) (lf 47832446984211) (lf 47832446984211)) (lf 1581225) (lf 50583239688212) (lf 1007699)) (node (node (lf 14966513807) (lf 136352864600136) (lf 14966513807) (lf 14966513807)) (lf 17114325175) (lf 9224371956933029675162) (lf 69827243532351))) (node (node (node (lf 9597689991) (lf 3309887) (lf 9597689991) (lf 9597689991)) (lf 1433773) (lf 110514274869385) (lf 106993846205060452603936802)) (node (node (lf 114909770817673) (lf 13087506460) (lf 114909770817673) (lf 114909770817673)) (lf 11879653521) (lf 14966972559) (lf 9150634525732254580904)) (node (node (lf 12282159239) (lf 116560447045686) (lf 12282159239) (lf 12282159239)) (lf 4362575931) (lf 51682885648406) (lf 2056403)) (node (node (lf 1319069) (lf 139652339056726) (lf 1319069) (lf 1319069)) (lf 811075) (lf 6241820701) (lf 17249067233))) (node (node (node (lf 92918464454791) (lf 3178833) (lf 92918464454791) (lf 92918464454791)) (lf 3020201997) (lf 876635) (lf 9003074085041039229092)) (node (node (lf 10403111059) (lf 12885426211) (lf 10403111059) (lf 10403111059)) (lf 33538661834773) (lf 15101206735) (lf 15906480301)) (node (node (lf 1270064576834265106) (lf 126456722931776) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 103916399665309) (lf 123709622509769) (lf 17114783975)) (node (node (lf 15101075617) (lf 16643981419) (lf 15101075617) (lf 15101075617)) (lf 117111747322053) (lf 53332690034775) (lf 3326211)))) (node (node (node (node (lf 1335443) (lf 3244321) (lf 1335443) (lf 1335443)) (lf 125906229502117) (lf 56630151012359) (lf 14967070935)) (node (node (lf 112709673787525) (lf 3285391) (lf 112709673787525) (lf 112709673787525)) (lf 7449468967) (lf 14027432133) (lf 131407143297191)) (node (node (lf 117110136283283) (lf 13423149128) (lf 117110136283283) (lf 117110136283283)) (lf 12953510069) (lf 14698586323) (lf 16040927409)) (node (node (lf 121506572230797) (lf 1925315) (lf 121506572230797) (lf 121506572230797)) (lf 12953575611) (lf 6376087635) (lf 1144052309766652090))) (node (node (node (lf 11074183301) (lf 3260715) (lf 11074183301) (lf 11074183301)) (lf 8486322024707362447522) (lf 8486430125394151096454) (lf 123710025179345)) (node (node (lf 13892968591) (lf 117657408552976) (lf 13892968591) (lf 13892968591)) (lf 1369121227842879504) (lf 5302181903) (lf 16712016103)) (node (node (lf 1237139) (lf 117659824472116) (lf 1237139) (lf 1237139)) (lf 4228358203) (lf 9003002018649834406084) (lf 679987)) (node (node (lf 999903581619568790) (lf 125358553464916) (lf 999903581619568790) (lf 999903581619568790)) (lf 35738356260897) (lf 53332555816989) (lf 69827176415294))) (node (node (node (lf 11208351879) (lf 3293509) (lf 11208351879) (lf 11208351879)) (lf 1433763) (lf 128107668906183) (lf 57731139264581)) (node (node (lf 7674638256168252850316) (lf 123155772080156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3959857203) (lf 53331750412361) (lf 876643)) (node (node (lf 10134659209) (lf 126456051843126) (lf 10134659209) (lf 10134659209)) (lf 35738221977629) (lf 122609976631495) (lf 1728691)) (node (node (lf 1319057) (lf 15772418144) (lf 1319057) (lf 1319057)) (lf 1859779) (lf 123709890977949) (lf 17249018049))) (node (node (node (lf 110512261111943) (lf 3277139) (lf 110512261111943) (lf 110512261111943)) (lf 12685025453) (lf 1794253) (lf 9003074085041038983332)) (node (node (lf 7748434236364146507923) (lf 1597603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 32988906012692) (lf 14027432137) (lf 69826438291503)) (node (node (lf 102814874558611) (lf 139650862661696) (lf 102814874558611) (lf 102814874558611)) (lf 103915996946589) (lf 14564384969) (lf 16577781943)) (node (node (lf 811043) (lf 139654620758136) (lf 811043) (lf 811043)) (lf 117111478853765) (lf 69825498701903) (lf 3293449))))) (node (node (node (node (node (lf 155655) (lf 3293461) (lf 155655) (lf 155655)) (lf 1351717) (lf 125908377182341) (lf 12913288357382577635406)) (node (node (lf 13490004101) (lf 3318163) (lf 13490004101) (lf 13490004101)) (lf 15906218149) (lf 1794243) (lf 61029808365639)) (node (node (lf 29139004465157) (lf 15302156388) (lf 29139004465157) (lf 29139004465157)) (lf 34638307680295) (lf 14027399313) (lf 16040911023)) (node (node (lf 981886983818403986) (lf 14362001475) (lf 981886983818403986) (lf 981886983818403986)) (lf 1564735) (lf 136903762026697) (lf 16712016089))) (node (node (node (lf 2483101701) (lf 3227941) (lf 2483101701) (lf 2483101701)) (lf 56628540203047) (lf 118211393167559) (lf 17114587343)) (node (node (lf 112710479093893) (lf 3219847) (lf 112710479093893) (lf 112710479093893)) (lf 12819243183) (lf 13758931085) (lf 9076870068535266164902)) (node (node (lf 14295408773) (lf 15436415078) (lf 14295408773) (lf 14295408773)) (lf 1499305) (lf 8043744303020015894674) (lf 1153052362330144976)) (node (node (lf 8117414157133615939724) (lf 116561655005256) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 140200686117039) (lf 16846135515) (lf 8188166204))) (node (node (node (lf 1543577607) (lf 3244337) (lf 1543577607) (lf 1543577607)) (lf 11879653543) (lf 468418346611163204) (lf 8302034753247350751392)) (node (node (lf 44533509398537) (lf 139647641436176) (lf 44533509398537) (lf 44533509398537)) (lf 11879702673) (lf 14027448519) (lf 15638241481)) (node (node (lf 1761431) (lf 15772057652) (lf 1761431) (lf 1761431)) (lf 12819341499) (lf 9003002018649834291348) (lf 2007251)) (node (node (lf 35736342732817) (lf 139652204838996) (lf 35736342732817) (lf 35736342732817)) (lf 35738154827808) (lf 6510321749) (lf 9445881521099734106302))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1053944579064430754) (lf 8560262142083443769480) (lf 59930430971941)) (node (node (lf 1812111379) (lf 136349911810076) (lf 1812111379) (lf 1812111379)) (lf 12550840499) (lf 53331750363153) (lf 2056427)) (node (node (lf 1777815) (lf 12885450816) (lf 1777815) (lf 1777815)) (lf 33538661785629) (lf 9076770979996205891734) (lf 16443547861)) (node (node (lf 15101075617) (lf 15772450916) (lf 15101075617) (lf 15101075617)) (lf 55531042054213) (lf 121510330736797) (lf 3195139)))) (node (node (node (node (lf 1106053) (lf 3277079) (lf 1106053) (lf 1106053)) (lf 10773132750418740527108) (lf 1630279) (lf 123710025162959)) (node (node (lf 110512261177481) (lf 3309923) (lf 110512261177481) (lf 110512261177481)) (lf 8707709976289488437388) (lf 5436448837) (lf 495453140528414790)) (node (node (lf 10182836931262867980292) (lf 16644333688) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 34088551858198) (lf 5839167571) (lf 140203773452463)) (node (node (lf 33537319477269) (lf 15301640259) (lf 33537319477269) (lf 33537319477269)) (lf 69823350956087) (lf 15101272265) (lf 1007707))) (node (node (node (lf 4630814725) (lf 3227943) (lf 4630814725) (lf 4630814725)) (lf 127005338443943) (lf 118210990497927) (lf 53332690051105)) (node (node (lf 1171471) (lf 98965710602256) (lf 1171471) (lf 1171471)) (lf 16040452263) (lf 8707854109071898083468) (lf 57731273498697)) (node (node (lf 117110136283269) (lf 17047027838) (lf 117110136283269) (lf 117110136283269)) (lf 1482921) (lf 50583239802948) (lf 1153052362061512880)) (node (node (lf 10403111055) (lf 126457259802696) (lf 10403111055) (lf 10403111055)) (lf 17114325179) (lf 14967070875) (lf 2089087))) (node (node (node (lf 2617434119) (lf 3211583) (lf 2617434119) (lf 2617434119)) (lf 8560081976655523119240) (lf 468418346611146760) (lf 9445746396616225063072)) (node (node (lf 114908697059469) (lf 100066027552796) (lf 114908697059469) (lf 114908697059469)) (lf 12953460909) (lf 14966972615) (lf 16712016073)) (node (node (lf 12282159251) (lf 12214362166) (lf 12282159251) (lf 12282159251)) (lf 1548349) (lf 47834326425623) (lf 2023635)) (node (node (lf 1297071879269613584) (lf 14362173526) (lf 1297071879269613584) (lf 1297071879269613584)) (lf 565315) (lf 6510321693) (lf 9408965512754617893054))) (node (node (node (lf 1188959098322862084) (lf 3260747) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 3288702989) (lf 745549) (lf 468429893160960036)) (node (node (lf 10134659219) (lf 12080021539) (lf 10134659219) (lf 10134659219)) (lf 12550824083) (lf 123709085573321) (lf 13429720636300764741676)) (node (node (lf 972865490509791368) (lf 117660629778496) (lf 972865490509791368) (lf 972865490509791368)) (lf 95507501207548606221221916) (lf 119311441764553) (lf 16712130791)) (node (node (lf 123705863938193) (lf 15772467302) (lf 123705863938193) (lf 123705863938193)) (lf 55531042021381) (lf 995415378645057692) (lf 3260675)))) (node (node (node (node (lf 1204359) (lf 3293467) (lf 1204359) (lf 1204359)) (lf 125905692598437) (lf 47833655336967) (lf 15101321423)) (node (node (lf 9887797121271134789636) (lf 3309933) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7449485359) (lf 7315497029) (lf 495452590436827174)) (node (node (lf 14295408787) (lf 12886278208) (lf 14295408787) (lf 14295408787)) (lf 16577388711) (lf 5839151123) (lf 16040960177)) (node (node (lf 3394471143134332141580) (lf 876611) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 11732417495893935570990) (lf 1794139) (lf 17114816731))) (node (node (node (lf 13221568645) (lf 3162411) (lf 13221568645) (lf 13221568645)) (lf 127005338427527) (lf 127007486173319) (lf 436900847076114464)) (node (node (lf 13892722831) (lf 13087408144) (lf 13892722831) (lf 13892722831)) (lf 1450033) (lf 7449747535) (lf 15638257893)) (node (node (lf 47832446984199) (lf 13087703092) (lf 47832446984199) (lf 47832446984199)) (lf 2040001) (lf 121510599237829) (lf 1007667)) (node (node (lf 14966841495) (lf 139651399532616) (lf 14966841495) (lf 14966841495)) (lf 17114325167) (lf 1810525) (lf 69826438225983))) (node (node (node (lf 10134560903) (lf 3350935) (lf 10134560903) (lf 10134560903)) (lf 1417379) (lf 119311039013063) (lf 15504023779)) (node (node (lf 6493974569610265067656) (lf 109961632350236) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12953460881) (lf 16040714383) (lf 1925227)) (node (node (lf 14429642887) (lf 117659958689846) (lf 14429642887) (lf 14429642887)) (lf 4094124085) (lf 47834259308566) (lf 2056371)) (node (node (lf 10805813393) (lf 125359358771296) (lf 10805813393) (lf 10805813393)) (lf 1614019) (lf 6241755165) (lf 17249067201))) (node (node (node (lf 110510650499207) (lf 3211601) (lf 110510650499207) (lf 110510650499207)) (lf 7315234853) (lf 12175328519692063703106) (lf 8707908163813707907236)) (node (node (lf 12013723795) (lf 12886237248) (lf 12013723795) (lf 12013723795)) (lf 29140480991253) (lf 123709085573265) (lf 1067481769849749676)) (node (node (lf 10537361555) (lf 12885778496) (lf 10537361555) (lf 10537361555)) (lf 106115557138605) (lf 136904298930391) (lf 17114783959)) (node (node (lf 303139) (lf 16644923512) (lf 303139) (lf 303139)) (lf 125907840344261) (lf 69825498701915) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3293473) (lf 1597587) (lf 1597587)) (lf 125906229436549) (lf 56630687883271) (lf 17114587355)) (node (node (lf 95118293082253) (lf 3309935) (lf 95118293082253) (lf 95118293082253)) (lf 4228243471) (lf 14832771277) (lf 9076870068535266394310)) (node (node (lf 10537312389) (lf 14228455508) (lf 10537312389) (lf 10537312389)) (lf 12282405033) (lf 14295916691) (lf 17248936145)) (node (node (lf 121508719730843) (lf 16643981379) (lf 121508719730843) (lf 121508719730843)) (lf 140200686117051) (lf 8255168603) (lf 8255283293))) (node (node (node (lf 13221666949) (lf 3309867) (lf 13221666949) (lf 13221666949)) (lf 8486285992611741450374) (lf 8486466157489704943750) (lf 123709890961617)) (node (node (lf 927837190414786694) (lf 123154966773776) (lf 927837190414786694) (lf 927837190414786694)) (lf 97318524493969) (lf 7449862223) (lf 15638257865)) (node (node (lf 12282159251) (lf 123157382692916) (lf 12282159251) (lf 12282159251)) (lf 4094124083) (lf 8117540287063797563540) (lf 67076786634802)) (node (node (lf 999903581619568782) (lf 126458065109076) (lf 999903581619568782) (lf 999903581619568782)) (lf 35738221944865) (lf 6241869909) (lf 69826371108926))) (node (node (node (lf 13355835527) (lf 3342661) (lf 13355835527) (lf 13355835527)) (lf 1532079) (lf 8560262142083443769540) (lf 59930162520133)) (node (node (lf 7674638256168252850312) (lf 125354795368476) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3557187603) (lf 44535523123217) (lf 1007723)) (node (node (lf 1237141) (lf 12214689846) (lf 1237141) (lf 1237141)) (lf 4362575925) (lf 122609976533143) (lf 9224480056518695862450)) (node (node (lf 1581217) (lf 136354475212896) (lf 1581217) (lf 1581217)) (lf 1613893) (lf 121510733455517) (lf 17248821441))) (node (node (node (lf 9731907717) (lf 3178845) (lf 9731907717) (lf 9731907717)) (lf 11879686285) (lf 1925325) (lf 1892455)) (node (node (lf 1220629) (lf 13423108168) (lf 1220629) (lf 1220629)) (lf 29140413874196) (lf 15101206733) (lf 13503516619794991923246)) (node (node (lf 120407060603027) (lf 13422362691) (lf 120407060603027) (lf 120407060603027)) (lf 864795044787683500) (lf 16711885015) (lf 16577650871)) (node (lf 1351843) (lf 125907571875973) (lf 69825364451415) (lf 3178765))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x154a4ffc4150aa5 0x1ef2500c41b0bf2 0x143c2aa4a038f1a 0xa0c14281a0940b) (w 0x1e9439a852e940f 0xe7c1d382669413 0xe9e39a87bc873f 0x1582505c4a70155)) (q (w 0x1562506c7770c42 0x1d1433e4a0f882a 0xacc05f46778cee 0x1d443ad86a08cfb) (w 0x1d3c3aa87c49423 0x285639b830e9427 0x285e30b860d0915 0x8250cc73d0aa9))) (q (q (w 0x14f42a0803f0236 0x151c3a3853e807f 0x151e3aa85408a7f 0xee250dc2db061d) (w 0x14c250ec2ef05da 0x1ddc2b24a1f8a1e 0x82511c1471443 0x15a2512c13d0286)) (q (w 0x109c2b1c5630e9e 0xff42a14a278c1e 0xaac18a82429453 0x20c644e8830862b) (w 0x25ec515c339122d 0x28be1968916945b 0x194c3474a31865e 0x24e42c4893a9467)))) (q (q (q (w 0x28de0948540946b 0x28b251cc50f0aa5 0x229c4354a3b866e 0x28ec19a892c947b) (w 0x16144914a2d945a 0x1d8c3c44a3b923e 0xcbc199892c947f 0x290e1db82669483)) (q (w 0x29164d585891375 0x29142c78585134d 0x146c3128a20948b 0x291e49e893b1296) (w 0x29264d5857d1391 0x29242bc858f1351 0x292e1d487c89493 0x25b2526c7390cdd))) (q (q (w 0x19ca527c96b0b12 0xc9c4a64a518d9a 0xcd448a4a53922e 0x295e5298a55864a) (w 0x159252cc42d0acd 0x1cd43dc4a5b8c26 0x14f252fc55314bb 0xce44a44a6187ea)) (q (w 0x29065208a639226 0x1ddc312842f0ad1 0x28de3b58a368ad3 0x84c10c89e704cd) (w 0x10bc2b1421383fe 0x299e1c787bc94cb 0x4e2534c6ad13ad 0x7540dc4a6b9016))))) (q (q (q (q (w 0x239c19c88ca94db 0x233409488d894df 0x234419a88ca94e3 0xa7c14d830c94e7) (w 0xa7e1fa853e8537 0x193a53ac1d50375 0xb6c17f4a778a0a 0x247c094891294f3)) (q (w 0x1fce3f9881094f7 0x24cc408c3351225 0x21c253fca3114fb 0x94c23b883f110e) (w 0x12f42618a5e9503 0x297e21780208987 0x210612987f71081 0x154a541c51b0a81))) (q (q (w 0xea40e04a85874e 0x2a2639d866e950f 0x288a545c3870789 0x7540b74a238c4a) (w 0x2036451880c951b 0x29c409081231275 0x177c2f3848a94e3 0x244c1938930951f)) (q (w 0xcbc19089149523 0xc9c4674a939522 0x12742334a959196 0x1fdc4094a9788ca) (w 0x243c4d080209027 0x24a4193895e9343 0x2a6e21785669533 0x24ca1d6c3ad04cd)))) (q (q (q (w 0x297a54ec93f03ea 0x7ac4b84a5f87b2 0x143c2994a9f83da 0x2a8e3048a649543) (w 0x158a552c1ed02dd 0x1e4c3de4aa78c26 0x2aae39e85329553 0x193241fc83f04a5)) (q (w 0x6ea556c1e10c32 0x13443894aaf82f6 0x168c251848a9563 0x193432784cf1567) (w 0x14940bf85b4956b 0x79c30c8a86956f 0x52c0a08020950f 0x240c4c48a249573))) (q (q (w 0x10a44d44a25828e 0xd7417e4abb8866 0x1ea255fc2db157b 0xfa560c5cf06d6) (w 0x18944db403f951e 0x2b0e16d82fc951f 0x82562c5e7053d 0x5ba563c127022e)) (q (w 0x101c2a14ac9811a 0x100c2d385ec9597 0x1d7c2a18541007e 0x57c0a08ab905e2) (w 0x150c5598540807f 0x1f043ce415f958e 0x2ace130825f0b5a 0x159255cc78d0f51)))))) (q (q (q (q (q (w 0x24c2563c51b02be 0x2552566c3290666 0xe3c1864acf8652 0x2b4e1af8ab895a3) (w 0x6e426785af0c51 0x229441b4ad58382 0x444129880315af 0x2b6e1fd867895b3)) (q (w 0x2541298ad70ffd 0x1ffe3cd875e812b 0xfd456bc4fd08d1 0x2b7e39b87a895bb) (w 0x154a570c73d05f9 0x28f444d4ae38bf6 0x2b9e37f8ae588ee 0x1e22574c3df088d))) (q (q (w 0x1cdc5334aeb8fa2 0x2bbe2fd8aed95a2 0x18e2578c35d078d 0x228c3f54af3839a) (w 0x2bde006883b15eb 0x21b257cc5b70a89 0x2bd623b800d15ea 0x29aa57dc6e90f4d)) (q (w 0x1fa600687e70fd2 0x21b257ec2db05f5 0xf9c2974aff9146 0x2c0e2878ae29603) (w 0xc32582c1cd0c75 0xd2c1dc4b0785b6 0x1fd2584c1c10376 0xba407e47f58fee)))) (q (q (q (w 0x2c2e07f85348fef 0x2c3629787390cd5 0x14843cd82eb0ebd 0x14c41f4810e85d7) (w 0xc3439e82e30a5e 0x94c41b87e51006 0x1ea413c835506ca 0xe3c3c685c70f4a)) (q (w 0x2c462d8875e961f 0x2c1a073c0e702e5 0x42c2984b13871e 0x1cdc1864b158b92) (w 0x2c661af87a8962f 0x2c6e4b983e712d5 0x122a58ec6f10ce5 0x1cbc39484c70dea))) (q (q (w 0xa043934b1f87b2 0x1d0c3c442818e5e 0x156e3e687c70ab6 0x2c8639382810ded) (w 0x2c8e15282470475 0xf1a592c79904cd 0x131c3974b2786be 0x2c4c4b64b298876)) (q (w 0x2cb630e85649657 0x1e92597c4db0c75 0x171c58c4b318f1a 0x1fac0064b198f1a) (w 0x1cf429847eb8fda 0x2cce1f385348fdb 0x1bda3f6c7ed05fd 0x2cd6394872f0942))))) (q (q (q (q (w 0x112a59bc1790379 0xd3c3d44b3987ce 0x24e41f389409677 0x2cfe42088a0967b) (w 0x2d064ad83e712a5 0x1caa5a1c4970f49 0x8bc1334b45965e 0x1f763ee8932968f)) (q (w 0x2d261f783e91359 0x18ea57bcaf704a5 0xbbc3af4b4b89ce 0x252a5a7c799169b) (w 0x20ec1294b518fa2 0x2d4e39d830c9077 0x2d5629887350f49 0x254a5abc7370f49))) (q (q (w 0x19aa5acc91d0462 0x21b423b4b5b8e66 0xdc61b8826690db 0xdd61be837504cd) (w 0x14bc5aec7350f51 0x187c0bd85b496bf 0x3e41784b618f2e 0x2d8e04c81a881f3)) (q (w 0x14ba5b2c7370f79 0x1f8c0064b678b8a 0x141c06f47e38fca 0x2da62e486348fcb) (w 0x1f3a5b5c1330ab1 0x2dbe2f98b6d876a 0x2c925a8caef16a1 0x187c3e74b258dce)))) (q (q (q (w 0x2b444ea4b718f2e 0x5ec2454b7392de 0x2c8e1008b2296eb 0x233a5bbc50f0aad) (w 0xe2c59f4b798b92 0x1ee43de82a10dfe 0x2df616d831096f7 0x2dfe07f85b70a81)) (q (w 0x2e062ab873d0621 0x19e25c1c5fb0ab1 0x1cf42ab4b85880e 0x2e262fd8634970f) (w 0x69257dc35f15f5 0x27c06e4b8b82ee 0x2b7e56f82fc971b 0x2bca5c7c78d1581))) (q (q (w 0x16b43144af389ce 0x24ba3e0c4cf0f82 0x3f25c8c9210bf6 0x2e5608d8b9382ee) (w 0x1f3a5cbc51f05da 0x2d444994b99875e 0x2534118891696a3 0x2e7607d85269737)) (q (w 0x1d7a5cfc07f01b1 0x22c06f45278a4e 0x2e8e0bd81a49743 0x2e960c380fb0ebd) (w 0x2cd25d3c3390475 0xc425d4c23b04aa 0x42c17e4bab8266 0x1ea25d7c36b175b))))))) (q (q (q (q (q (q (w 0x2c6c2974bb18b8e 0x1e745ce875e9637 0x2b540dd834b01f2 0x77c5b94b9d87b2) (w 0xb6c24184d3173a 0x164c4ab89d10876 0xf6410082250afe 0x14a4179862b00ca)) (q (w 0x255c16d8b72973b 0x1484291818696e7 0x70c0ea8b730aca 0x97c15682ab0382) (w 0x2e7419c83370476 0x2dce0328201044a 0x1dbc2f985fb0652 0x23425cec7830d36))) (q (q (w 0x2ebc53688cf14ce 0x2acc3af82d901f2 0xab41558b730aba 0xce419b823b04be) (w 0x1e3417980650402 0xcdc533896e8abb 0x15763c6855d12ae 0x1572536c5930875)) (q (w 0x1dbc5ce8b030652 0x15763c1869b081e 0x2c42559c79d1749 0x754559cab30b66) (w 0x70c0e080f981f2 0x97c13082ad0556 0x19410083390476 0x299c4b64b1185e6)))) (q (q (q (w 0x15fc5638955066e 0x2bbc4b64b738402 0x57c4aa89b9066e 0x18a421d85ab0b26) (w 0xf64100822516e6 0x57e267862b00ca 0x2c440af8261174d 0x1943b782010652)) (q (w 0x15743c687830d36 0x2bbe28d856482bf 0x2c464e189d10b16 0x2b1e1ec8433158d) (w 0x2b1c56a80f90385 0x8ec12f82ad0556 0x8042c583290672 0x18ac34d80650ede))) (q (q (w 0xcdc5958ace81f3 0x17cc2fd8b1101f2 0x1dbc112855d02be 0x2e0a07cc78305e6) (w 0x25ba0afc133081e 0x8940af89571626 0x10cc28d803e82bf 0xcdc11d825f02be)) (q (w 0x8042c583290672 0x1a6c03283d90ede 0x3e43c182f30c56 0x5ec3ce8526807f) (w 0x4f40df82f11566 0x97c15682ab028e 0xca419c81610476 0x1dbc01f82f30402))))) (q (q (q (q (w 0x1e0c34d806507b2 0x97c11d403f81f2 0x4f43af82f10672 0x1f0431485ab028a) (w 0x194100855f099e 0x9840a28ba682bf 0x80407c815f007e 0x18ac34d80650ede)) (q (w 0x24ba01fc78305e6 0xfe01f80f98672 0x57e23b8a3d1101 0x2645cf42f18c0e) (w 0x9f41a4837e8a4f 0x1e645cc43498346 0x157e15680be8abb 0x154a2d5c36b11a1))) (q (q (w 0x1f4401f46078e6a 0x8ec1488b0e807f 0x8941948acd0672 0x251447780650402) (w 0x1f7419989391296 0x2b1a314c3330fa2 0x18a449d8763028e 0x10b42bf8333128e)) (q (w 0xfc032876f0402 0xcdc5a8893c8c53 0xfc1128acd0666 0xddc1b8403f8c52) (w 0xdde37487ac86e3 0xe12314c2d51741 0x2e9a12cc38104b2 0x2cd21c0c0650402)))) (q (q (q (w 0x1e221c2c7890ec2 0x1f343a184cf14da 0x156e1ec855b0f8e 0xf642bf85931651) (w 0x9841528065070a 0xfc194838104aa 0xfe3b786990d3a 0xce459187611751)) (q (w 0x27ec2c887890652 0x2e9a1c0c20113c2 0xe042ad82ab0652 0x1a643b780650402) (w 0x2dd21c0c03f0d3a 0x285c0e081bd09a6 0x184c323438587b2 0x1a6626386468ab7))) (q (q (w 0xe0401f87db13c1 0x1a7628d85428d37 0xe061c087d10d35 0xdac34dc5d50f51) (w 0x1f062ea8a1e8f07 0x128439447dd8216 0x1ce43474a3d8e5e 0x2d406f4a6d8aae)) (q (w 0x2b1e2ea85309567 0x2b3e2ba850508c1 0x1582587c09f0351 0x18242b04b118c1e) (w 0x148c2b34b238a42 0x2cae3bf81531653 0xdce1b9837b04cd 0x2a0259ac78d0d35)))))) (q (q (q (q (q (w 0x1a4a5a8c6fb0dfa 0x14142344b738e72 0x2e0e32b86a096eb 0x19325ccc4fb0c9d) (w 0x251c50b4b9d8be6 0x13d43264a17926e 0x2e86309864c973f 0x2e9627a860f0c99)) (q (w 0x13fc5d3c5e50c9d 0x18242ee86489753 0x2ed609385409767 0x14ba5dbc5b70a7d) (w 0x2dcc2ab4bb98baa 0x2ef60bc834c9777 0x8ea5dfc1790349 0xc66155831900c2))) (q (q (w 0x1a925e0c4150aad 0x2e40e04bc380b6 0x2f1e0948542978b 0x1f125e4c7530f8d) (w 0x1dec3544bcb8e06 0x1dac28d8bc6979b 0x1fd63fa800c979f 0x158a5e8c7750d41)) (q (w 0x18442b14bd38c12 0x1adc3bd86a497ab 0xe40704bd78cae 0x2f6e05a81c097b3) (w 0xeb25eec0b101bd 0x1ba439643ad8766 0x2f7e21884668767 0x1a4a5f0c6111441)))) (q (q (q (w 0x2f9620a8be38ca6 0x119a5f3cb250f8d 0x2dda5f4c5050d7e 0x163c49c4beb882a) (w 0x2fbe0858ac697db 0x150a5f8c6570d3d 0x1e343dd4bf3806e 0x2fde2188be897eb)) (q (w 0x2c925fcc365119d 0x2fee3e687c90e16 0x1e2c18783870f91 0x2bfc42d4bfd8e6e) (w 0x2fea57fc3f108ee 0x1dd4381855d1486 0x99c1d787c897ff 0x1d2c3e64c01964a))) (q (q (w 0x135c33e47cb8f96 0x1f3601d8a0a8cfb 0xc622afc05d0abd 0x80412043198402) (w 0x8f6100823c8483 0x1c4a3cec6e70f39 0xf6421f47138dc6 0x10f61ec843c887f)) (q (w 0x10ea32cc3dd0cb1 0xf5c206443b87b2 0x10261eb8408881b 0x289a205c3d70815) (w 0x80411d4a0b8aea 0x90e10082428477 0x1bda11fc201047d 0x7fc11046f78dc2))))) (q (q (q (q (w 0x88e0ff82228443 0x2ac218ac2010629 0x15cc5e74a278dc6 0x1bbe36c86ee9563) (w 0x8b2115c1f90455 0xf4c28c41f983f2 0xfce1e783f2845b 0x10821f8c3cf07e1)) (q (w 0xf44212442187a2 0x108e1e88422884b 0x1c02107c1f7041d 0x1b6c37f45198db6) (w 0x195636e86548dff 0x15a2108c1f70421 0x1d9c56d456982ae 0x149e0f485268e03))) (q (q (w 0x2f1a56dc7671709 0x1abc5f24b858ed6 0x2ad61eb8ab4978f 0xe1258fc25b163d) (w 0x1804261438583b6 0x2d4636d8b508987 0x323f8c7f10019 0x1fbc00647e78fce)) (q (w 0x1fbe41b8252801b 0x94a41bc83904a5 0x21a423b4253907a 0x20f643584769073) (w 0x11da434c86f08ed 0x21cc23b486b90e2 0x21be43e822c88ef 0x1952116c87b0459)))) (q (q (q (w 0x224432a4871911a 0x21ee447865490e7 0x1fba32ac88b0ca9 0x229441c47ef914a) (w 0x8b6452822c9073 0x209232ac8a50ca9 0x229c3f34825914e 0x20de45388368fcf)) (q (w 0x201241ec8a71079 0x228c41348059146 0x20be451882e904f 0x218a42dc8a310b5) (w 0x228c43848639146 0x3644e800c90e3 0x21a2129c89d04a5 0x221c3fe4869913a))) (q (q (w 0x201e44388068ffb 0x207a40bc887102d 0x221c42e481f910e 0x2196443886490bb) (w 0x1fc243ec8871109 0x221c43547f1910e 0x20ae42b882a90d7 0x202241ac8571069)) (q (w 0x215c400480990ae 0x208642b88209003 0x8242bc99d0041 0xf6c01044818902) (w 0xf5e1eb802087b7 0x82442c99b0041 0xf6401043cd879a 0xf761ee802087b3)))))))) (q (q (q (q (q (q (q (w 0x8223dc47b0041 0x246c0104487890e 0x222e4c88020910f 0x82446c9810041) (w 0x25a4010488f930a 0x22764d280209123 0x82451c9890041 0x265401048a592a2)) (q (w 0x246e4c68020914f 0x8249bc9370041 0x235401048b7916e 0x7e00f848a8043) (w 0x122a46ac8fd0915 0x6c2454015802a 0x122e48688d48037 0x196242bc90d10ad))) (q (q (w 0x242c4424659840a 0xf3647d83cc910b 0x21ca1eec20507b9 0x7f443d487383fa) (w 0x19560fe865490f7 0x221a0fec1fd10e1 0x241c445487191da 0x222e47f888c910f)) (q (w 0x2242446c901111d 0x244444e488f91ee 0x227648188a29123 0x229a451c8f31149) (w 0x241448d48a59212 0x23564788936914f 0x82455c8ab116d 0x1ba433d40219192)))) (q (q (q (w 0x150c2db87590f5a 0xbea45bc7670a7e 0x1ec5fb48fd9512 0xb7c16e8af6921b) (w 0x1b1c1fd84689237 0x6c00f89a0926f 0x11a24a8c9f7002a 0x25a6363850507fe)) (q (w 0x2606118877d0d49 0x261637884ff0e4d 0x262630586150035 0x263608b812710e1) (w 0x264628286d308cd 0x26564db86b313d5 0x266e4ad86b312a5 0x26764de86b3134d))) (q (q (w 0x26961af83651199 0x26f630a84f50c89 0x14fc51b851f07ad 0x24e43598940979f) (w 0x52409f887097cb 0x52611886a0827f 0x2bd6289851115e9 0x99a601caab05f9)) (q (w 0x2aa2161c2cd0586 0xb9c5de42cd8bee 0x148c0a880fc85cf 0x4640bb82e91553) (w 0x301624b85348233 0x1cfa603c2e3061d 0x3fc2994c098cbe 0x30362dc852e9817))))) (q (q (q (q (w 0x16e4607c5f70c69 0x304639e830e8b73 0x28322dec5bd181d 0x18744a84c0f884e) (w 0x7c4474c138c46 0x38260ac0150036 0x6c4484c178132 0x38260cc9fb002a)) (q (w 0x14c2041c0990106 0xea41e54c1b8b6e 0x29960ab8a64983b 0x307e36c86df0f4d) (w 0x214a425c84b06dd 0x308619e839904a6 0x308e253803b0815 0x1cfa612c6df0f49))) (q (q (w 0x188c2b14c2785c2 0x30ae3c887a89853 0x1ddc3e74c2d86b2 0x5440ab89a0985f) (w 0x20e28380829863 0x30ce14a82970f75 0x30d61e983cf0a5d 0x30de14a82970f7d)) (q (w 0x30e63eb81d91839 0xa541498b171865 0x30763eb8c1c962f 0x13ac43ac83910e9) (w 0x1dec21685609877 0xa541498312987b 0x309636c8c24987f 0x2c32620c26d0f59)))) (q (q (q (w 0x30aa586c6eb07da 0x1afc3954c4386aa 0x78e0f18c1c988b 0x1bac2478b5b0f49) (w 0x3126330873e988f 0x1a4a625c62512f9 0x12fc3474c4d80a2 0x31360278c4c989f)) (q (w 0x19aa628c7030e5d 0x11bc2754c538ca6 0x3ac1164c5588e6 0xc6a116c52b0b36) (w 0x31663bf8c5782b2 0x316e36f86db0f71 0x31761c587950f79 0x1caa62fc7030f95))) (q (q (w 0x1a7a630c6bf0a0e 0x1c0c35f8c63885a 0x319e3298c4c98cb 0x17f431c84b70f71) (w 0x31ae1c583c298d3 0x1e9a636c79f1891 0x31be6368b5b96b6 0xf5a638c4dd0899)) (q (w 0x1e8c3384c738082 0x31de273844e98eb 0x5400f801b110d 0x31061388c4098f3) (w 0x296263dc7030f9d 0x1cfa63ec51b0ade 0x1c0c3534c7f81da 0xb5c5ee4c818eee)))))) (q (q (q (q (q (w 0x31ce0ff8c7297bb 0x1f2260ac9791829 0x1e2c3e74c838fae 0x321e3ca87ba990b) (w 0x17b20bac175032d 0x372644c5430946 0xf62645c0b709f2 0x124c5044c8d803e)) (q (w 0xb3c1e54c8f891e 0x1f5c1d481d917f6 0x21ac44b86ee9923 0x1bfa64ac2791927) (w 0x1e3c3d44c979142 0x1afc38186a09933 0x31ae1aa8c6a9937 0x1a8264ec3910789))) (q (q (w 0x227264fc707046a 0x274400f80150036 0x328e37587ac9943 0x1a7a652c8530735) (w 0x10b4381856b0eb2 0x138c31d4ca78d7e 0xd541c483c29953 0x32b63a987ce9957)) (q (w 0x3204653869f0632 0x3206216877b0e06 0x14ba653cc5d1501 0x304c2b14caf8a22) (w 0xea43e54cb19862 0xb141cf8be69967 0x19ba5f3c7d7059e 0x1afc6404cb58ca6)))) (q (q (q (w 0x32de24987a49903 0x30f265cc4f109b1 0x36a61ec56f0a36 0xe9a0d6c0e1035a) (w 0x10b42334cbb870e 0x254265fc6bf197b 0x102a660c4f109fa 0x330e2a085430946)) (q (w 0x13e42f681d701b1 0x280a662c483016e 0xf7c2254cc7871e 0x332e2e786349993) (w 0x150c25180150815 0x1d4c3504ccd8a82 0x1af43e887030f8a 0x1f143a9869e999f))) (q (q (w 0x333c381803f19a3 0x1ea2667c7d10d7a 0x21aa669c5cf06ca 0x21b266ac5fd0bee) (w 0x18e266bc5fd0bee 0x16dc31d4cd989ba 0x30362888c0c99b7 0x30622e2c5c51951)) (q (w 0x271a60cc9fb003e 0x15c42a04ca98c4a 0x1e346694cdd8a36 0x338631289a299bf) (w 0x18ea671c5c70c69 0xb141334ce589ca 0x1f144fd4ce7859e 0x82674c6e30dce))))) (q (q (q (q (w 0x3232675c12d025e 0xf0a646c427085e 0x1e3c3d24ced86ca 0x2a5c206846499df) (w 0x33ae08e8cea99e3 0x1a9434f82af0475 0x1dc2838466855f 0x1966372865880ef)) (q (w 0x33ce233803708bd 0x118267ac40d08bd 0x148c1ed4cf780ae 0x33ee3c687b899f3) (w 0x2c9413383af0f8d 0x2c8267ec2d1058e 0x2d406e4cff8e12 0xedc3e34d01858e))) (q (q (w 0x2c406b4d038e16 0x33f667e872e9a0b 0x83a575c76d15d5 0x12d41784d079056) (w 0x342e332852e9a13 0x2cfe1138b3f0a31 0x19aa627c413189d 0x260a686c3e30dd6)) (q (w 0x18943e74d0f986a 0x344e103824e9a23 0x111a68ac653189d 0x14c2104d178826) (w 0xfc442e88968843 0x9e4016885d8dde 0x19946574d198a62 0x1bac1f68a089a37)))) (q (q (q (w 0x3476121824e9413 0x347e1c682270619 0x1a3a690c2290621 0x223a691c4b70966) (w 0x37c07080b10132 0x349e44d85189a4b 0xf441e7844712fd 0x37c01880dc9a53)) (q (w 0x34b615d83c69a57 0x107620e82290d25 0x83a697c61b0ac1 0x1afc34f4d3184ee) (w 0x1ddc6324d338e06 0x1a7c1c086a098cb 0x1e9a1c0c76d0f5e 0x134421e4d3586be))) (q (q (w 0x17c423e85ea9a6f 0x17c644a86ee8bd7 0x37406f80310159 0x2b60e58b688063) (w 0x2fa69cc4ef0c99 0x34ee0de81bb0562 0x10fa69ec4830c1a 0x1d8c2a14d3f899e)) (q (w 0x350e03d88709a83 0x351609e814310e1 0x154a6a3c5f30f79 0x1f543244d498be6) (w 0x35360bb88709a97 0x2f9e3ba870317cd 0x10f26a7c6eb0f55 0x51c52d4d5180b6))))))) (q (q (q (q (q (q (w 0x1645e14a5b8af2 0x2f0e378867680b3 0x15926a9c14110e1 0x2d40dc4d55829a) (w 0x356603d83da9aaf 0x159c2b284cf0879 0x21c26adc7710a46 0x4f40a18d5d80fe)) (q (w 0x247435889269abf 0x1f8c42c83f09ac3 0x35963eb87ca9ac7 0x27fa6b3c09f01c1) (w 0x47c4384b7396e6 0xfc3504d698226 0x195c33a403f8d3e 0x24bc20a8b029ad7))) (q (q (w 0x35b63b7876d124e 0x35a6b7c50f13fd 0x35c611d80b5054a 0x21c26b9c51b0acd) (w 0x1312097c12f023a 0x146c29e44c38986 0x35de1f3866e9aeb 0x1e0a6bcc5050e61)) (q (w 0x56c6b94d7b8f1a 0x35f613e80d682b7 0x35fe2dd85f50c69 0x36061b18c41078d) (w 0x15d46c1c5050c99 0x16642ce85309b0b 0x1f643c689a28b3b 0x36263c6873e9b0f)))) (q (q (q (w 0x234a6c5c7631769 0xd9459a4d8d82f6 0x36462e38c349b1f 0xf326c9c4db0891) (w 0x1b4448c4d9581e2 0x260c2c58bb49b2f 0x60c46983cd175e 0xccc49a82db02f6)) (q (w 0x36664a785a90b62 0x1d8c6cdcd911305 0x362c6ca4d999b32 0x16c42c587630a82) (w 0x7843244d8b8b52 0x16bc6cc898b1b3b 0x2b8c4d14d9f8b52 0x1f6c6c8898a9b43))) (q (q (w 0x362e6c589831b3e 0x362c2c88d991315 0x36661b28ab89b17 0x30d26c7cd8f11a5) (w 0x1c2c3e54d9f8baa 0x1f2c15981c09b47 0x36560938d948567 0x1a3a6d2c3351231)) (q (w 0x1be438189930d5a 0x1cfc3c689a30f8a 0x263c1ea83d307a2 0xcb619689349b4f) (w 0x19126d4c585146d 0x14fa6d5c5050aea 0x234a6d6c12b07fa 0x36be16d82fd06ba))))) (q (q (q (q (w 0x15026d8c1cb1b19 0x36ce2d485b11b2a 0x192a6dac1c71b19 0x21c4b44db78a12) (w 0x260c5d78d8c9b73 0x16bc2d98da70ece 0x1f544a782db0e82 0xb6c39f878d1346)) (q (w 0x267c4a783d507a6 0x367c6c64d8b9b16 0x24d43b58d8d9306 0x14143234d8b9b16) (w 0x36ce2c28db29b77 0x36cc6cfcd9f1305 0x362e6c5817b11a6 0x2526c7c1ed1b1d))) (q (q (w 0xf1c1c680958186 0x65c6218d810786 0x234c2e783650c76 0x362c4c58db102f6) (w 0x265c47c8da512ce 0x5c44a7846d000a 0x360404a83c68187 0x72c1b2863b032e)) (q (w 0x144cb88f90b9e 0x1dd463d409588da 0x146434b899308db 0x268c1ea847107a2) (w 0x360463dc8411142 0xe341c3899711f2 0x12ba6c5c389071e 0x542f384030a06)))) (q (q (q (w 0x1eb404c80b70dd2 0x362c0e683bd116a 0xe1c0ea81c11332 0x99c05a88b49b17) (w 0x266447d82690576 0x18bc3d083c718f6 0x5dc0e083cd1b16 0x254469817903aa)) (q (w 0xc2c2f9873f0f16 0x155c2a981330612 0x265c47c83d307a2 0xe341c3817107aa) (w 0x31ea6c5c389071e 0x31ee4cb88f90576 0x1c346d8c4290d3d 0x362c4c14db38eea))) (q (q (w 0x2f40e04d8b9b22 0x29c1338015076e 0xd3c1e681a9014a 0xf0c0bc81d502ee) (w 0x268c2f9813311a6 0x155c2db85c90c5e 0x3fc6878ae31472 0x23ec1e889831542)) (q (w 0x362c1e783d31332 0x36f61978918814b 0x2b8a5e5c7751795 0x2b626dfc3d307a2) (w 0x72c3178c410526 0xf0c1e082fd0f22 0xb6c1af8b070e7e 0x144cb88f907a6)))))) (q (q (q (q (q (w 0x24d2002c3d50016 0x154c0028ad99b7a 0xf446c580a50a52 0x259c4a780c307a6) (w 0x4ec406883a814b 0x265c47c8a1b06a2 0xc0a005c00b0012 0x2ac408c82d918e6)) (q (w 0x29c4469873f0ed6 0xd943c689351306 0xf4c58b800b1b22 0x9b41a7898707aa) (w 0x288a005c3c3078a 0x260c136c51b0ae6 0x31064d1880d9b22 0x366a005c9870016))) (q (q (w 0x47c03f816f0ae6 0x234c45a8177079a 0x51c0e281cb039a 0x2c1c78c409b17) (w 0x261c4b3898b1b16 0x310616d873e8017 0x2a6c5c3d507a6 0x2e4a7898b014a)) (q (w 0x2962a0874114b5 0x36562bc851b1b2a 0x191a34cc60f0d31 0x1a46c94dc189ea) (w 0x51c309816f0c8e 0x15e41e783d103c2 0xf3c1e98c0b12fe 0x526c9cd951306)))) (q (q (q (w 0x184c505864709f6 0x191a6cac579028e 0xf326e1c60f09de 0x318a6cac9991b2a) (w 0x13ec2ad4dc58ef6 0x26646e18d95003e 0x364e0f08d930af2 0x36561e983d10aad)) (q (w 0x24d44d182db1b11 0xf4c48c832f0faa 0x371e4a78dc387aa 0x192c27f84f50029) (w 0x154c2f989991b8e 0x261c0f083d307a2 0x371e061800b1b26 0x263c4bf86b30895))) (q (q (w 0xcec3b380690122 0x16145e7854102de 0x3ec0bb88d31b3e 0x4cc6e383cd01e2) (w 0xf3c47d83d11b2a 0x7846c989870f02 0x343a07dc0c30016 0x1f2a6c9c5b70b0a)) (q (w 0xf326cfc7090c2a 0x13d46e3c01f002a 0x372e4cc849f1b93 0x234a556c7d51559) (w 0x268c2db85e31b32 0x3ec6c98dcb155a 0x2e4b380c30016 0xb6c061c10b1579))))) (q (q (q (q (w 0x260c2db8c349b33 0x702005c0fb0016 0x1dec2b340fb899a 0x373614382209b97) (w 0x261a005cda50015 0xf4409981470aae 0x1dec52c4dcf87a6 0x372627f8dc894b3)) (q (w 0x1f2a6e8c3fb0a85 0x189c3e54dd38c32 0x33cc67a4dd58e12 0x375e1ae83c299eb) (w 0xf026ecc3331269 0x133c2b34ddb871e 0x15c42b24ddd8aca 0x7745644ddf8ee2))) (q (q (w 0x37863678aea9593 0xf0a5d6cbad1305 0x128c2a14de3871e 0x32242a04de58a82) (w 0x379e19c89189913 0x382005c00b133e 0x211415e4de985aa 0x37b63108dde9bd7)) (q (w 0x1a3a6f7c3f915ad 0x26646e44df18df2 0x37ce2a989869b93 0xf4c1e885f30c26) (w 0x37de3c68d8a9beb 0x268a6fccd95130d 0x17cc30c8dfb998e 0x1dbc35e87889bfb)))) (q (q (q (w 0x38062f0853e9bff 0x1592701c15717c1 0x6a702c56100c6 0x158a703c4ff09ea) (w 0x3812704c157086a 0x382e3b8851b0ae2 0x38362f98cc719c1 0x1dc42bb87db0f11)) (q (w 0x384603085669c1f 0x1922709c4ff0c9d 0x1dbc6674e1583da 0xe063818380999f) (w 0x331a70bc2d50e5d 0x3fc45b4e198bf6 0x22de17d82fd040e 0x37c13f834b1485))) (q (q (w 0x77405880d90382 0x136c2738069116a 0x23ec1e88d290896 0xd2e4bf83cf1332) (w 0x1dd438182331705 0x1acc48c8993131e 0x17cc1a586ab0d62 0xf446ca85530266)) (q (w 0xf446d0897f07a6 0x1f5c4d1434b87a6 0xf1a521c9671b7e 0x30b404a4da186ca) (w 0x234c6d082b90b9e 0x2b240e281d5116a 0x16246ca813302de 0x48c6d78934812b))))))))) (q (q (q (q (q (q (q (q (w 0x25407f8daf8252 0x290c1a581711b36 0x253c6f3899f0016 0x267c005834b00f6) (w 0x1d9c6e840959bce 0x18ac1dd87e09487 0xf4c605816e9b7f 0x362c1964c0b879e)) (q (w 0x36fc4b3832d8f1a 0xdac17e4dbf9346 0x261c4068dbe9ba3 0x2564a78de7012a) (w 0xcb6406832d1345 0x10d46f285a90035 0x158c094876b146e 0x331c6c585f3126a))) (q (q (w 0x146c0a589990f1a 0x9b44d144358ae6 0x366c1968967086a 0x2462196c94f0016) (w 0xb6c6e8443580f2 0x48c49a88d3101b 0x50c0b780ff0252 0x8641ae89349b37)) (q (w 0xc2c4c7824f0786 0x1a5c35586ad044a 0x246438189930d1e 0x234c37c8da1056e) (w 0x6ac0ea89670f96 0xf546cd81c503be 0x268c21a8d951306 0xf442a985f315c6)))) (q (q (q (w 0x16a42a041ab87a6 0x16241a545b18b62 0x261c6c889830356 0x379c4cf800b065a) (w 0x261a04ac095129e 0x10c423241ab99c2 0x1d2c3aa8e04865b 0x22d46da83c28697)) (q (w 0x234c32383650a12 0x16bc1c7817b03c2 0x16bc6a54ce18b52 0x290a2d7c1e10b52) (w 0x16bc4d14d9b81fe 0x16146c645af99c2 0x184c53245af8b5e 0x36bc4c14ce18b1e))) (q (q (w 0x4cc0a58df89b1b 0x302c07f8d8c9b43 0x10d66d0843502de 0x370c3254c0b83c2) (w 0x370c703864a9b1b 0x17cc6c981e11332 0x15e44c383d10aa6 0x253c00585af1816)) (q (w 0x2e1e980951316 0xbf4091836b11a5 0x37dc4d1409585b6 0x302e27d86468b5f) (w 0x368627d83f708c1 0xf2a6d7c6111b09 0x178c68747218e42 0x36944b34db58b6e))))) (q (q (q (q (w 0x4cc0de400b8016 0x136c0f08d8c9b7f 0xf4451c8d290be6 0x260c2c78579130e) (w 0x36364a78d930b0a 0x68c4d1828917fd 0x362c469878d034a 0x266447d8dfd175e)) (q (w 0x1ac44c98d930016 0x36944b38d8d1b86 0x16144c1858f12fe 0x2a826c6c94f05b6) (w 0x260c1e78d8d01fe 0x36362bc89870b0a 0x24646c6832f1269 0x37ec4b34d8d83c2))) (q (q (w 0x193c2f987df0faa 0x6c6e44d938c8e 0x13fc27a860d1b93 0x37464cc864f0c92) (w 0x31cc204811d179d 0x19d43398435043e 0x364c28284ff0e46 0x37443ef896711f6)) (q (w 0xfec29f411d8ed2 0x78408e44358252 0x193a08ecd8d129e 0x36342828bcf83c2) (w 0x268c6c78d929ba3 0x37443ef87d512ce 0x363451b8983129e 0x363e282811d0eb2)))) (q (q (q (w 0x7846c984db1a51 0x363c4bf86b11ba3 0x195c4c98d8d129e 0x1b2448c411d823a) (w 0x7846c9411d823a 0xba429180fc9b1f 0x6a174c141022a 0x1912551ca0b1546)) (q (w 0x14146c74df78c22 0x37e628f85409b1f 0x363e4a78d8d1b1d 0x37ee369809108d1) (w 0x363c4bf86b31ba1 0x36344a7811d131e 0x363e00d8dc6823b 0x37226e3c1c7078d))) (q (q (w 0x343a6e4c4f51332 0x37226e8c5b70bb6 0xd944694e07893e 0x268c3c687a91b6a) (w 0x261a6dac5b70faa 0xf4c1e885531c1a 0x381c6da864d0be6 0x2e946c74db59ba2)) (q (w 0x19342f98553130e 0x343c2ed85e11c0e 0x7846da89670fbe 0x253c1e9899907a2) (w 0x47608e85b71b1a 0x19326c7c9991b1d 0x36845514db58c2e 0x2a8e03d814b085e)))))) (q (q (q (q (q (w 0x290a6d0c0ff02dd 0x195c33c4dd18a3e 0x386e30b86469c1b 0x38761e783d10895) (w 0x387e27f85e51b25 0x370c4b38dfd0c91 0x234c0f68919066a 0x343c29985b70216)) (q (w 0x260c49a83cf07a6 0x343e4a78d8d023a 0x16d42f986091be5 0xf4c1e88d8b0f16) (w 0x364c6e4851d0016 0x24d40ed8e1f0bc6 0x343c4a78d8d023a 0x182c3cb85b49b27))) (q (q (w 0x132426587ca9b87 0x37f63068d8e9be7 0x7843248e1f8c2e 0xbf407f853f093a) (w 0xb6c6d2896706ba 0x34469d4da5979e 0x6ec0b78055099a 0x37d43238dcf00ab)) (q (w 0xd7417e80ff03c2 0x2c6d28d8712ce 0x234c68782db1b1a 0x47449a8d8b1b26) (w 0x1f543264d87929e 0x268c30a81e11c0e 0x176c2f08d8f0f1a 0x36346878d8b1b0e)))) (q (q (q (w 0x47608e8935129e 0x343e1ea83d31b11 0x11826c3cbaf11a5 0x10b43534d89810e) (w 0x7d43264d8d8ef6 0x364e16d8bae9b1f 0x17944c188d31bb2 0x1f6c5e74da58bc2)) (q (w 0x76c3234bcf9b4a 0x253a6e7c5e51b4b 0x2f3e08e899f179e 0x361a6ecc38f061d) (w 0x2bac2d74d878bba 0xd745d645af8ec6 0x7b44b388d30b5e 0xb6c08e899f066e))) (q (q (w 0xccc6cb894f126a 0x267c5e78e1f0c9a 0x4744cf87db023a 0x2eb62908e048b5f) (w 0x24d44c182db1b0d 0x37f25e7c7630b6a 0x1d1c5e74d878992 0x1b443c483310e86)) (q (w 0x267c005894f0fb6 0x372448c860d023a 0x35ec49a46d18b5e 0x1774198898311a6) (w 0x2c6e485b50bb6 0x1d3c3a589190b5e 0x267c368876d1346 0x13fc2d78d87023a))))) (q (q (q (q (w 0x4744cf85910b5e 0xcc61af82fa823b 0xc3a2d7c52314b1 0x28407046d18266) (w 0x2b0a6bdc503179f 0x117a6c3c35f01fe 0x109c27886c707f6 0x37260e583c29b2f)) (q (w 0x37d61c383a912ce 0x37f60a581410799 0x159c07e842f0799 0x2cfa703c00b1bfa) (w 0x1e445f1868f0416 0x1ab4687873f0cde 0x23e41e9847107a2 0x267c1ea83cf132e))) (q (q (w 0x11c64a782db1bce 0xe1c47cc00512cd 0x17cc6d387cf0fae 0x1e2c16d811d1316) (w 0x264c38187750cb6 0x362c3c689a308e2 0x265e4a78de7133e 0x154c59fc26d130d)) (q (w 0xf4c1e889971b4f 0x362c3c689a30a52 0xf446d34e1f929e 0x49c5654da787a6) (w 0x146c3bb85651bfa 0x23e2565c7670ae6 0x4744c583870752 0xc2c34b48f9929e)))) (q (q (q (w 0x1c0c4b38993000a 0x1f243e787d70df2 0x4744c583d507a2 0x366a002c5f3129e) (w 0x25fc3a782fd0b12 0x22d4273800506d6 0x7540ee863b11a6 0x4cc47c81bd038a)) (q (w 0x17cc56589871b2a 0x4744c5800b1b4e 0x1e2c16d85290b6e 0x253c6c5878d1346) (w 0x5ba34bce1f131e 0xc2c63d4acb80f6 0xf0c1e3878b071a 0x30b41b287a91bea))) (q (q (w 0x77c45a88d312ce 0x36540e281dd03aa 0x4744c58ae31346 0x31ee4a783d307a2) (w 0x158234bc69715b1 0x14bc4c14ad9887a 0xf3c1e985b70d2e 0x10d62c484348d2f)) (q (w 0x381a6cdc5c70a5d 0x14fc2a083fd0e92 0x2526d3c51b0d2e 0x24d46c8898301fe) (w 0x4744c5894f1b7a 0x261c4cb8552812b 0x11c44c987751b4e 0xf4c1e883fb131e))))))) (q (q (q (q (q (q (w 0x14fc16d8d0f1346 0x36444c180950d2e 0x262c4a78dbd126a 0x365459f4997823a) (w 0x22d40ee816f0266 0x3874223806909ce 0xf3c1e8899712fe 0x343c4d18d911306)) (q (w 0x24d408e898b05b6 0x25604a894f1b7a 0x17cc0ee88f90379 0x36542a988b50266) (w 0x34a44bf898709ce 0x268c04a85890ae6 0x2c1e983d11a1e 0x24d46c8898305b6))) (q (q (w 0x4744c5894f1b7a 0x1dd447c8004812b 0x268c4c98d950aa6 0x261c3c5878d0d62) (w 0x16242b98d8b12fe 0x36444c183d307a2 0x262c4a78dbd126a 0x2546f3899f023a)) (q (w 0x1f3c2a981aa916b 0x2c1c1888387000a 0x1dd438186a1044a 0x1e2c3c686571346) (w 0x1acc6c58993131e 0xb6c1e983d10d62 0x253c6de89351b22 0x379c4cf811d1316)))) (q (q (q (w 0xf32002c0950d56 0x49c08b8dfd1536 0x144bf88b51b4e 0x262c6c889830a36) (w 0x11c44c74095823a 0x1dec29e899307f6 0x1a5c28d80950e82 0x36f449a8d911306)) (q (w 0x25fc45a811d1316 0x173c4694005800a 0x23e40de8c7b03aa 0x36542a981330be6) (w 0x261c6c5878d1346 0x36f449a8d91000a 0x262c00583d307a2 0x2a0a002c94f023a))) (q (q (w 0x35d2005c1290ae6 0x1484596409587f6 0x6ae2908564823b 0x11c600283271231) (w 0x1d6433c8dcd0ce5 0xd7c3d646978e8e 0x19cc25485ec916b 0x23e608b8dd091a7)) (q (w 0xdfa4a7c6f30ced 0x261e0d481a302f2 0xc6a4cbc35f0781 0xa7428c4a838efe) (w 0x2cb63bc8b6c9537 0x1f12577c77f15dd 0xa141104b3f8c22 0x5fe0bf80fc96db))))) (q (q (q (q (w 0xc6a63dc6f30ce9 0xf0a687c779076a 0x12942064d2986be 0x33fa206c45f19e6) (w 0x33fe3ea847909ea 0x22326baca190621 0x270c00d8015003e 0xb9e1d782e69b17)) (q (w 0xb1c1338b2506ea 0x4944464d9185a2 0x10e467c4d95822a 0x33e63bd85630aca) (w 0x369e089811f1119 0xc441c480e515ed 0x1a7a57bc30d1a3e 0x1dec21d4dbd8eea))) (q (q (w 0x11da6e6c6a10d46 0x31f26e8c49b0b32 0x1dd43534c7d8ef6 0xe545404de78e06) (w 0x160c51f4df58726 0x37f60208220947f 0x1a3c349829d0455 0x387632b89809c0f)) (q (w 0x387e082810d0fe9 0x6a710c5c716bd 0x99a711c4ef09f6 0x1fd46e84e25868e) (w 0x1ea417e87a70056 0x246c17e4e2785f6 0x2563b380949237 0x34be3bb85211a5d)))) (q (q (q (w 0x150a714c1431519 0xda43d44e2b822e 0xb7c01787e89c5b 0x14b417e830105b6) (w 0x387635d8e1c8fd3 0x842530c5e114c1 0x1eb2717c83b104e 0x20fc2e88e3184ee)) (q (w 0x41470f87f108ee 0x12e417e82fb021a 0x2ddc345873f0b3e 0x38ce1af8a050a1e) (w 0x38c61b48e3105f5 0x4dc18880530aad 0x38de25984229c6b 0x2ae271cc3870785))) (q (q (w 0x72c6654e3b8b6e 0x38fe282872a9c7b 0x2f5a11ac2351705 0x7cc06f4b83885a) (w 0x29742aa4bd78a12 0x146c2b78a4294bb 0x318e32b8c629c83 0x18ca721c497088d)) (q (w 0x12942044e458b6e 0x1f3c3aa856a9c8f 0x1e342fd87b89c93 0x39362e7863a9c97) (w 0x23aa727c5c7143d 0x51c52c4e51865e 0x1a8c2638dcc9ca7 0x23d419a88ea9cab)))))) (q (q (q (q (q (w 0xbec72888ef06be 0x394447781f703f6 0x1a84268843a83ef 0x1e22268c98103f7) (w 0x171c29848eb8b1a 0x23d62c78a7691df 0x5ba4c0c2bf1565 0x13243274a778122)) (q (w 0x395e3c9873e9ca3 0x31a4259873515c5 0x8d63be823498d3 0x288a1c0c6bd0701) (w 0x103c2324e598afe 0x16be0a085ae9cb7 0x193252cc57d14b1 0x308a72ec1f30a12))) (q (q (w 0x15040d4853f0ece 0x21ee1ea887a9847 0x21ca0fec3d503f9 0xf5432a487387aa) (w 0x19563b18cdc87ab 0x365266ec51b1bbd 0x15bc04a4d958252 0x23e62c488f8812b)) (q (w 0x16ba005c76b0015 0x163c48645af8afa 0x26f63ea89bc921b 0x319a5f1c6ad17c5) (w 0xb5c0f14c678d5a 0xfe3b7803e83c7 0x56a6efc51b1bd9 0x163c6dc415b8efe)))) (q (q (q (w 0x365e2b78d969b73 0x28226e8c6d91ba1 0x5c6ad4a098ba2 0x2a8e2be8aa29ab7) (w 0x331267fc48519fd 0x75c6924cc588f2 0x1a8c3a686a69a4b 0x1a9e2e88b0c8d47)) (q (w 0x323a586c491188d 0x3bc5944c478ba2 0x1fd4439873e9653 0x105c20a81350612) (w 0x142a985551406 0xf9c1f481f7060a 0xc26287852f0a1e 0x2c02647c20d05fd))) (q (q (w 0x7dc6b14ded8a1e 0x36de3ea8db69ac7 0xc3272fc6590ebd 0x1a42730c33d067e) (w 0x2d4e14b829516a6 0x194c731c4150d1d 0x31e64f38c789ccb 0x399e28285810c89)) (q (w 0x397630885791cb9 0x8aa734c7390a61 0x1afc2324e6b8092 0x52c0a088909cdb) (w 0x5c00781309cdf 0x20f444086048263 0x1ddc290856a9ce3 0x70c0ea81869ce7))))) (q (q (q (q (w 0x16fc29741c38382 0x7dc3fa8d6308ee 0x4d417183109ceb 0x17445a1852e9cef) (w 0x1f8c401810e9cf3 0x12d42264e7b83ee 0x18ea73ec4111472 0x173c2738e7f8392)) (q (w 0x3a0e38787ce9d03 0x6c00a801f1155 0x39443244e859186 0x4d409b8e7a9ca3) (w 0x1ddc308856a9d0f 0x13fc2f2864a9d13 0x3a361b187a89d17 0x69415882891c49))) (q (q (w 0x38960de8a750346 0xc3c186804f0275 0x15c02d85629d1f 0x184c0a88cf89d23) (w 0x2c8a749c01d0022 0x1ee274ac77b085a 0x1eea74bc7930bfe 0x219c2114e99942a)) (q (w 0x306e60d86469d37 0x7dc2ff86011501 0x3a7e35984469d3b 0x140628084f70029) (w 0x3a8631c84910c69 0x2d425bdc1f716f5 0x7dc3f14b5183ee 0x360fb800c8fc7)))) (q (q (q (w 0x2bd23f3c1f70fcd 0x7dc3fa4af583ee 0x1fae0fb87ea8feb 0x20fa3f8c1f70fe1) (w 0x7dc420483f83ee 0x20ee0fb883a9083 0x20da3f7c1f70fdd 0x7dc129483783ee)) (q (w 0x329e0fb8ca684a7 0x3082540c1f71501 0x7dc7194c2183ee 0x2bde0fb8af69c67) (w 0x1fa26fac1f71be9 0x7dc48d47e983ee 0x389e0fb8e269237 0x38ba70fc1f71c3d))) (q (q (w 0x137454041f783ee 0x162c2b989d29c5f 0x2a041f1866a9d47 0x1fc441981f89d4b) (w 0x256c356895c9d4f 0x318e35c8c629d53 0x20fa755c6c70e01 0x20cc1154ead8fe2)) (q (w 0x3abe0728c4d0fe2 0x3ac661d82bb1501 0x195c11886bb0d41 0x3ad670f84769d67) (w 0x3ade143827b0e55 0x3ae610887f11051 0x8ae41d882f0455 0x7c00a801b114d)))))))) (q (q (q (q (q (q (q (w 0x1fd423b4ebb93ba 0x137420884469d7b 0x89c1ca8b069d7f 0x1dfc0a985649d83) (w 0x127c23041538a46 0x37945da80331d87 0x1bac5404ec587ea 0x1ea43d687910f1e)) (q (w 0x7d42bc864e9d8f 0xa3414581a89d93 0x2d1e1008b469d97 0x3a440b74ecd8d46) (w 0x5345774ecf8296 0x20e443f85d895df 0x33e421e85628bb3 0xbf40158eb890ff))) (q (q (w 0xa745834eb985f6 0x16fc6fa8a8117ea 0x3b461b483570ba2 0x1acc29982f90ce1) (w 0x10442a94ed387ce 0x387c4394ed58c02 0x29aa76bc415082e 0x94c6524a6b8fce)) (q (w 0x329610582fa84a7 0x1dec11984390d49 0x3b6e0728e7a9db3 0x3b762fc85f510d9) (w 0x2b7a76fc2970dfd 0x3b8e2ea8ee18216 0x14fa772c3e11d79 0xff40938ee78b12)))) (q (q (q (w 0x3bae11886a89dd3 0x1c9a776c2d31255 0x3bbe37086e30a0a 0x522759c77d1d65) (w 0x1adc35041498efa 0x1a84032869e9de3 0x3bd637286e31de7 0x3bde43688630845)) (q (w 0xc2277cc6890619 0x19ca77dc78d0bf6 0x1b9437083fb0ece 0x382c28d8ad89dfb) (w 0x1b8c6e94e0b8ee2 0x3c0608b88569dff 0x3a6a781c357107d 0x210464b4e9b8fea))) (q (q (w 0xc6c2078b6a9e0b 0x19d46fe867296d7 0x3c1e09a85549bfb 0x2c22784c1c51611) (w 0x2dba785c06300be 0xf625b7c6e30dce 0x7a40b7811f0226 0x166425a8ebc9e1b)) (q (w 0x155c22380e50922 0xf9c299852f0aa6 0x3c3e4cc86d70a1e 0x24aa788c0e918d9) (w 0xcbc4a34f138d82 0x8944b08b071e2b 0x1f3c3508387076a 0x1b9437186e70eea))))) (q (q (q (q (w 0x73416a88c29e2f 0x279c10986749e33 0x1b94370826504c2 0x1b9437181488427) (w 0x2d965b2830c8293 0x24aa78dc2471255 0xadc4cb4f1d865e 0x1f3a78fceed12f2)) (q (w 0xe1c1c789fb0eea 0x251a790c6e30dce 0x25e47908f1d1e3e 0x1b040a44f1f9dda) (w 0x24ac78f8f2192c2 0x27ec1c78a849e3f 0x1a844b08a858eea 0x10e44e88f130292))) (q (q (w 0x25e437286e300ca 0x3c7c2f9892b1dda 0x9cc41b4f23881e 0x189478f4f25905a) (w 0x2bb657689fa9e4f 0x17cc77689791e4e 0x1b9435082251e3e 0x3c84789877b0dc6)) (q (w 0x24ac2428f230876 0x1b8c3be8eea9e43 0x3c4c3514eeb8dca 0x36f45764f138dc6) (w 0x258478982250492 0x25e437286e31dd6 0x3c7c2f9892b1dda 0x2bb60938f008493)))) (q (q (q (w 0x258478d8a850d41 0x1afc216814913a2 0x17cc124840f1e42 0x1b94371892b1e3e) (w 0x251a124ceed12f2 0xadc6ed832f06be 0x2582542ceed12f2 0x2a165428eeb864e)) (q (w 0x167c302862f1d8d 0x155c2aa873f0836 0xc4411487eb0a2e 0x220441d86531332) (w 0x2bda780c6d7106e 0x83478081370616 0xbec17e83890416 0x266436b83c1078e))) (q (q (w 0x27bc16d8d1f056e 0x92677689790492 0x3c06776897906be 0xcc2789c5b70a5d) (w 0x279c33a8331840e 0xcbc4a382db1e02 0x1ddc3bc89d112c2 0x1b843a08a8513f6)) (q (w 0x2a1677689790dca 0x23940d482d50f99 0x300c77185b701fe 0xf7c4e1837f16be) (w 0x92c33a86770ece 0x99412d83c7038a 0x25e415b86e50dc2 0x25e41af82f31dda)))))) (q (q (q (q (q (w 0xd7c4bc4f019dda 0x34444fd4f1b9dda 0xc9c4b08d11871e 0xf041c386e30dce) (w 0x25e454282b71e36 0xe3c7754f1f9dda 0x1f1a790ceed12f2 0x3c844fd8f238faa)) (q (w 0x265c37186e7070e 0x265e7768979056e 0x25e415b8f190789 0x265e4cb89dd1dda) (w 0x3c8478d82491dd5 0x279c78f89d1132e 0x92678a8a851e02 0x84e4f387690425))) (q (q (w 0x1b8c37383871a21 0x9cc13c866c932f 0xe3c3bb89fa950b 0x3bf44d94997932e) (w 0x344635686b113ce 0x1b8c3738777167d 0x3bb60998bc0967f 0x389a77ec3a713fd)) (q (w 0xd7c6ed4e278c02 0x3c063b386749bb7 0x3c5628d877f14b5 0x24aa78cc3631501) (w 0x1f5439342498492 0x2dce20a8b729e37 0x2eee20f81371775 0x926124824d1255)))) (q (q (q (w 0x1e9278fc11310ad 0x374a790c78f0b7e 0x36826e9c6e3070e 0x143c50285310266) (w 0x3c9e0a385629b43 0x3c2e78581c50789 0x35462b38d5102dd 0x2cfa794c10514d5)) (q (w 0x1940ad4b3f8faa 0x38420adc23f047a 0x21044504e1180ca 0x3cb6032843c9e57) (w 0x26ca797c5b70351 0x15e42c789d1082a 0x3bbe3ea8eee9e63 0x24aa799c20705f5))) (q (q (w 0x15c40ad42138426 0x3cd63c687a682b7 0x2d4279bc3391255 0x17ec3194f398b76) (w 0x3cf6287852e9e77 0x10f279fc73d13fd 0xf9c2994f4180be 0x19bc698866a9e87)) (q (w 0x3d1616e82fa9a63 0x3d1e2fe86fb0f71 0x3d26309856d0c8d 0x32ba7a5cc670fe1) (w 0x17fc2a94f4d8b7e 0x22527a7c4150a2a 0x21d42764f518fde 0x3d4e1c38d2890eb))))) (q (q (q (q (w 0x147c176814f1729 0x2e563f38844829f 0x2102643c38b190d 0x15d42ad4f55853a) (w 0x3c8e1da8f228ab7 0x3d5e3c785990f49 0x3d663c883570f4d 0x3c8a7adc0250fd5)) (q (w 0x3c8e3bc86e30dce 0x111a7aec3df1541 0x1de45b74f5f87c6 0x20b25b7c5fb13f6) (w 0x20fa7b0c1f9106e 0xf0a7b1c3910716 0x3d9e4618f65838e 0xc6a7b4c50f1cf1))) (q (q (w 0xdc29f4f6b8efa 0x3dbe193892a9edb 0x13c0c88e1f0bb1 0xf0c25f85991ba2) (w 0x331c561830f0f76 0x258416d838f1626 0x1e9c55c849b1ede 0x1b5c4bc878d06be)) (q (w 0x3dc678e89471332 0x38a27b9c3351255 0x1f3442b8f7580e6 0x6940d481770076) (w 0x96c2f181230a7e 0x3dc67b98f70834b 0x1f54674863d0e59 0x27ec12486e10dc6)))) (q (q (q (w 0x1f1231ec9fb0ef2 0x186437186e70faa 0xec0d446e793ba 0x19ec71884090b6e) (w 0x3cc478789e71d72 0x1b9c3a0877513de 0x3fc082810d040e 0xb6c5618e3505f6)) (q (w 0x2fbc472863d12c2 0x25e40f0837f06be 0x1b8423f826504b6 0x3dc44fd89990dca) (w 0x163c4d98f1d128e 0x27742c289c30a1e 0x1f641d48efe88ff 0x27ec4ee847f0c7b))) (q (q (w 0x2444c8447f9ee2 0x264679b833a8dcf 0x16dc4d98b0113cd 0x1ca432486d30d92) (w 0x1b84371850f0faa 0x78430c89910492 0x27ec78e847f1e46 0x3d9a4c8c9dd1ee2)) (q (w 0x1f5439685091ba6 0x26444e181a511ca 0x25e41bf835f03c2 0x1b8413286e304b6) (w 0x3dc44fd89dd0492 0x18f423f8f1d128e 0x6967b889fb13ba 0x69412dcb3f13a1))))))) (q (q (q (q (q (q (w 0x6964ee8f7113f6 0x3cdc4fb86b30425 0x38fc4d942138d56 0x92437086e30d62) (w 0x1aac4ee8f3713ee 0x4d4713447f834a 0x2c4c1878a03009e 0x1b5c1c7878d06be)) (q (w 0x10ea31ec2db1332 0x277424285491dde 0x27ec3ba8dbd1dea 0x11fc4f786e51ee2) (w 0x96c0d286ab0dc6 0x6964ee8f7113f6 0x141c31c81cd1185 0x1cac12dc1a509b6))) (q (q (w 0x92437086e30da6 0x24ac31e8eea88ff 0x264678e894713f6 0x26444eecf7312f1) (w 0x1a7c77a843a9323 0x1b8c12d8c44967f 0x318212dc2490dc2 0x311612486e10dc6)) (q (w 0x251a630c5cb19c9 0x4dc3f54ce59e3a 0x374e1c4883a99d3 0x2cfa713c2f30675) (w 0x121437186c10eea 0x73415e4b3f8dca 0xf041e1884504d6 0x283c09a830b0fce)))) (q (q (q (w 0x27bc68f8b730452 0xac23f89b3167e 0x15244cc82fd05f6 0x3dbc4b082db1322) (w 0xd7c0d2892b19ca 0xcd44bc484599ca 0x211649588451c7f 0x8425ddc2291775)) (q (w 0x20ec2e588271d8e 0x6944cc86d71502 0x38c431783c69d8f 0xe241c68ec704d6) (w 0xaf2763c1a505b6 0x73409b8135172a 0x2c1c187829304d6 0xac76383c10786))) (q (q (w 0xb6c4cc82fd05f6 0x17e46728f6f12c2 0x6944bc88450bea 0x2e56672897906be) (w 0x3bae14c82a10d21 0x17cc5ca83a91ac9 0x21163718991108a 0x2646747800d101d)) (q (w 0xbec02780e50056 0xb6c5618a1b160e 0x265c4cc832f128e 0x2584495884513a2) (w 0x3322422c9791ede 0x3dcc4224b9580d2 0x21164bc8ce506be 0x25e62be80911519))))) (q (q (q (q (w 0x2932422cf731089 0x3c7a526cb0107ce 0x1cf458a4cc9823e 0x17c0dd4d658186) (w 0x3bfe2be8a769ddf 0x3c3e16d835f05f9 0x3c7607f8121128e 0x3c5c18a8331049d)) (q (w 0x92442b8177037a 0x27ec16d88450d56 0x75449589470c7a 0x20a198cf6f12c2) (w 0x3ab2041c1d50492 0x4d415d829306a2 0x286c18683c50786 0x2fc0e681c3070e))) (q (q (w 0x4401180831186 0x121413282610662 0x38d44cc86d70912 0x6944a3850f05b6) (w 0x24ac0488f6f12c2 0x46495847f0be6 0x10ec3588dbd13dd 0x121437180111366)) (q (w 0x27ec42286ab0dca 0x274419789470c7a 0x3cdc4fb8f6f12c2 0x2c43f240119256) (w 0x24ac03c81d50492 0x1aac3ba8ef48107 0x4347634261908a 0xd7c1e182fd05f6)))) (q (q (q (w 0x17d404188c3039a 0x38a42ca847f0bf2 0x251c16d801100f2 0x14a43158f1d065e) (w 0x3dbc4b089d11256 0x2d12008c1a51e6e 0x1b8437181cb0b92 0x69442286ab0492)) (q (w 0x29e403c8d128107 0x1aac12480ff1992 0x4343f54265908a 0x89413289788663) (w 0xcbc4a38997160e 0x258404188e50022 0x3732132c92b1ede 0x26cc35889ef1db2))) (q (q (w 0x251c583822504ca 0x23940088997065e 0x24ac7b789610106 0x1aac37284850dc6) (w 0x277479b89f7108a 0xe3471989ee8023 0x36f471a83110712 0x25844fd82db1436)) (q (w 0x103c2aa8b6f0bf6 0x1b9436b86e316ee 0x4cc42286ab1332 0x33940d2850f0022) (w 0x2742041c92b1c7e 0x460088083028e 0x16dc2288aed0a7d 0x27ec31d8dbd04c2)))))) (q (q (q (q (q (w 0x136c46185fb039a 0x16243958c4504b6 0x92437286e10dc6 0x444e18d1113de) (w 0x27dc0d288450d56 0x18f44fd40839e6e 0x26cc1098947167e 0x24ac0a489610106)) (q (w 0x444e18d1113de 0x27dc4e888450d56 0x20e4958e3f1e6e 0x279c3b382450ce9) (w 0x37146e689b30d66 0x27bc49580831db2 0x1aac00889c31a22 0x1b9479b89f7108a))) (q (q (w 0x4637184850dc2 0x154c041c0511db5 0x526238850f140a 0x6961e2818f0781) (w 0x8fa109c41f0aad 0xed40e0805d055a 0x8fe30c81db1a1e 0x154c124c4bb19f5)) (q (w 0x2c421f425b8c02 0x98623180df09a6 0x24ba132c6191b6d 0x16fc64c447f8faa) (w 0x122637687a6890b 0x16562ee85e51829 0x1e9a31ec84f0731 0xe3c3dd46d78f22)))) (q (q (q (w 0x1b7c69a89768dc3 0xdec5fd46e38db2 0x3da423b46e59922 0x1f962ff86010f1a) (w 0x21161ad820b0601 0x117a244c3630911 0x1b5a42bc6bf0a0a 0x104475e48c386aa)) (q (w 0x163c56448e587d2 0x251e11c86a49257 0x4242e085d31d79 0x174e0848a6a8b83) (w 0x1cfa132c2651171 0x9924b0c6df0dba 0x9960f687d511ea 0x11da47ac6bf1bcd))) (q (q (w 0x434794497987c2 0xc1419d499788e2 0x26ce3c984769333 0x270e3df87bd0976) (w 0x26624e8c47114d5 0x1b1c22f49998f02 0x20ea4eec58f0a0a 0x279e5018369072a)) (q (w 0x174a033c0b100cd 0x1ef22e9c0e508e2 0x36f24f7c795067a 0x27de35b87030cae) (w 0x10544fdc86b10f5 0x106c1ea4a6b8822 0x29ac1f88aff10b2 0xf5624a87a10e7e))))) (q (q (q (q (w 0x29ae2e885bf10d9 0x22ba576c3571e89 0x3944e84b3f97ae 0x14cc24a8d6293a3) (w 0x25e42974b458a62 0x2dbe24b87ac92f3 0x522622c2c70569 0x14bc31a802d0396)) (q (w 0xb404141498a1e 0x143c502852f0aa6 0x38dc319408388e2 0xf8420b88e49923) (w 0x33962c78d829993 0x2db2054c0a90351 0x4d42ab40398072 0x344624b86ee96db))) (q (q (w 0x25c44b58a9f19c9 0x1c0c7784d1391a2 0x1f226e2c7750cae 0x155a1d1c7790746) (w 0x11dc40784b90272 0x11c42878e1f001a 0x24ca09cc105021a 0x40c2e0480f864a)) (q (w 0x379e35b86728b83 0x250a603c135180d 0x38ce4a0894b1b8a 0xf0a71bc7810675) (w 0x379a0cac1950322 0x441cf4de78cae 0x99e0088266873f 0xdd255ac0111569)))) (q (q (q (w 0x441b843758022 0xdce008837286e3 0x2c821c2c0110709 0x445ff4b218022) (w 0xeb600883ac97ff 0x52600c0111801 0x4416140158022 0x6e008801a8587)) (q (w 0x262200fc011003d 0x4466649898022 0x339e0088ce6999b 0x2f9a67ec01119f9) (w 0x446464be78022 0x2a8e0088aa2991b 0x388a6c8c0111b21 0x442804e238022))) (q (q (w 0x38960088e248a03 0x2d1a71fc0111d99 0x371448440118022 0x2d1e10089071222) (w 0x3af64eb8dc513b1 0x309a763c5d11ce1 0x3940874c278f22 0x11dc57f88091782)) (q (w 0x2352766c02d08e2 0x12e47384ef1802a 0x7441e34ef58aae 0x3c761c6883e9e2f) (w 0x155a78fc7031b79 0x1e7c6044f23808e 0x212e3f7884a8f3f 0x1e9a604cdf51ce1)))))))))) (q (q (q (q (q (w 0x7c4514f298e6e 0x6c4524f31802a 0x3ad279bc015003e 0xb6c71a4eb59c6a) (w 0xb6c3538eb49e8b 0x11c42878a7f14ae 0x1a9e50f85f50bf2 0x1f645808ce51239)) (q (w 0x17cc28783351246 0x295a353c6a703be 0x28c44998e1f1e8a 0x366c72783ed08ee) (w 0x11c428785f90bea 0x12e425a84469d6b 0x37b43ea8d129ecf 0x17cc51889330216))) (q (q (w 0x1a9c75a853112e2 0x3d1470f46a78a1e 0x25f419a892e9bdb 0x2dd2353c6a71d6b) (w 0xdca7b7c0910da6 0xb4c3e58c390e16 0x3bc261cc3a90fae 0x3dce00f8f718036)) (q (w 0x19ca63dc21718f5 0xdcc60e87170e3a 0x1f2c3a0874d0e16 0x1c763eb83a90dca) (w 0x7ac1ef88ed0be6 0x28c4489810b1196 0x24bc49285310a5e 0x3dde19a86a70a1e)))) (q (q (q (w 0x253e3648217129d 0x30fa7bcc0470899 0x32c0bc83af1b7e 0xa4414d81cf04ce) (w 0x126441d863b00e2 0x1fe41ab848f07c2 0x1f8c75c8477103a 0x3d147188e1f0fd6)) (q (w 0x259c2878a5705b6 0x754082802d11ee 0x28c4499810b11a2 0x17d46cd83df129e) (w 0x245c2f9850f0bf2 0x313c7384a3192e6 0x1eaa6cdc7330b3e 0x1eae17d8eb904ee))) (q (q (w 0x5e41d787510699 0xa441338b251802 0xd3c1ab83691076 0x2ffc4ba8d9b0f56) (w 0x234468987eb07c2 0x42c08282db1e8a 0xb44a78a7f14ae 0x17cc287852f07be)) (q (w 0x25cc47b891712ce 0x1a9c51889710faa 0x1812353cf7712fa 0x14c23d5c46b08de) (w 0x21c2353c50f0d4e 0x3002518c015003e 0xedc6d14c019a06 0x366e1db82669a07))))) (q (q (q (q (w 0x37b25f5c13317d5 0x4dc61f4dbf8a1e 0xe3460383c50fd6 0x310c6c0883e9bdb) (w 0x1cdc79986769eef 0x3dda799c7a90dd2 0x3dee48a8ded9bda 0x1eb2703cc4d1c0d)) (q (w 0x7e441f8ecd0dda 0x39dc1c68389077a 0x20bc0878007180e 0x17e476e886b100a) (w 0x3b360e5802d0bea 0x209c7bec6690421 0x1cdc76e82fb1c62 0xd7c3d687a9092e))) (q (q (w 0xa541e14f7f9226 0xd7c7bbcf77078e 0xb461a8ded1262 0x3e0650f850f0a5e) (w 0x24c27c1cdbf1d99 0xef450a4f85916a 0x3a1c7c3cf690f5a 0x14bc24b802d186a)) (q (w 0x3b347bd4f898a1e 0x17d42fc8edd10d6 0x3a1c50a4ecd805a 0x18ec3d681cb077a) (w 0x3b3424784971ed2 0xbcc19783211526 0x143c297802d186a 0xbec33486ee9d9b)))) (q (w 0xd7c3d487371c62 0x3e0c1938a931f0a 0x11dc43588971f02 0xc9c2fa85f91dba) (w 0x287c0168ecd1efe 0x1a9c287852f186a 0x1ef7 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(5,120960709206197),(6,1805979735667294212),(8,1040433780048076967),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(24,515044718053547161499015979150),(28,98967322140813),(31,9187550532977523703905),(42,67103352923392055109140628),(44,9076843046387410083975),(51,7305658333200229924999),(59,8560262138234951311495),(65,28413151353713248478396437),(74,1031445275377049801),(82,68010194893611054587854996),(84,66498484090646673965162644),(86,436900846606229533),(97,382841706011574301),(115,1270046982634954773),(124,17047691390),(125,8191295734861366821014),(140,118209647976595),(142,1108005919353659542),(151,959366237707739270),(152,954862087519248519),(156,17614197995917986568899581996653780998),(159,100616589467780),(164,240188780772717486579781107733),(167,117110270566547),(169,999917878961954963),(173,75264118741675602070536359),(175,12950091770787864870978),(186,5719867316400044381368080398434316),(191,66196437058138960729112723),(202,418870503634346005),(210,292768063861006357),(213,9076798003793396162710),(214,7674638251220450508936),(225,67103426624814250410000526),(241,140200686092433),(251,32040223829836485148057604),(252,1324114368627269638),(253,4990047236500344315685013342699654),(254,218259904036963),(263,1315079681447600132),(264,1315106069726666756),(265,463918595878076423),(272,810742502202318980),(273,1026919682631049348),(277,32038674285319895036256262),(278,1751951388109856789),(282,8781695141208258961583),(285,819750800968704134),(286,1035927981531660455),(287,631418941572030871145016434838),(288,1035927981128999046),(289,1035927981531652230),(292,69825297244231),(297,38085074311363111413989420),(300,105565801316508),(301,69824827506767),(304,38552277361872608571644550915801882760),(306,9408852908464845422608),(307,102266259734690),(310,17114521813),(320,1153052362061512877),(333,30239925592079),(335,8117540287063462060180),(343,609136625549358428175966994566),(345,77380661294717441678770326),(353,869296994543485073),(358,69825498669118),(371,9408965480865357799581),(372,118209647952019),(373,74357940935341591244529847),(376,311992929939422362203222278210),(388,314473645684387100871780540471),(394,126456656355462),(396,105014636109975),(406,70126220906298579530875015),(408,119989023840511190087385094),(420,4462605538906839681176826002178188),(421,1130525566757953671),(440,869298644079460514),(441,869298643609600157),(442,851279847053607069),(443,15905554492),(448,140204444541154),(450,8301953676907440742550),(463,1148524020670759074),(465,9445881521098123124919),(467,69825297276990),(470,1148522920622260386),(473,1153052360450637933),(486,80273342496835),(490,1182075623922992485177106525844959055028043780),(491,887298196832829572),(492,896305396087570564),(493,950348591616016516),(494,124804368744580),(504,11953940561512800755716),(505,11953940565911115702276),(516,954875284611965060),(517,1026932878649892996),(518,586853704731496090487578239174),(526,3837386691974577709063),(528,12027664488512367419431),(529,12027736546106405347334),(530,12027736550504854511622),(538,1031445275242733749),(541,963883583378350214),(542,1035941177416278150),(543,1035945575865442438),(566,1148555359436914878),(568,67),(571,15053020595190753755202),(573,923326993851793540),(575,141302345039998),(576,932334193106534532),(578,6107603004),(579,986377388634980484),(580,67076987822125),(581,119860593524899),(609,38387453479846891496267846),(616,40878466961410820634091620507504132230),(640,1013429776952729733),(652,1648386740299874350),(659,936835043887792261),(671,990910679573102740),(675,9261364524272049627284),(685,8302025743298780012704),(686,1148553160883421371),(687,113260906021007),(689,999917878962077846),(692,1148536666665328775),(714,8302030241949530955840),(718,52232909922324),(725,864776894657568821),(727,127008023060627),(728,9002997515050206584980),(732,572010485097603104),(734,572010485097168925),(736,262471398990104467994314973190),(738,436895898267099168),(745,3136189702854964060166),(748,2150173130585465956269840052797468),(757,123160135106716),(760,1747456585514975276),(771,67626274054214),(788,936841641964216462),(798,14462814842529937571886),(810,1121517267924459668),(812,15436906723),(827,1062977070777794724),(830,131401304367238),(843,70126147096801536703266948),(844,68010194893611054185111712),(845,67075914039325),(846,9002984003701568995476),(849,1071984270166769830),(851,311992930271486276827269996608),(872,83017289097266),(875,7248248891),(880,572024230267854903),(881,12885778485),(882,633902378211913122856238858397),(883,1013428676904665257),(887,1639370194458083372),(891,130307430383788),(895,1648378493358686254),(896,8560320698775009566884),(905,1144045712428351662),(910,631418639229954058086555844765),(912,77380070940361938091606176),(961,67075913981981),(974,139654822838458),(975,4021845122763840856114),(981,1576329145255452749),(992,47834460299284),(997,1153061708313116862),(998,108313439240333),(1006,47834460495901),(1009,1751936540138848260),(1010,123315119551120691188899906),(1011,1769950938648330244),(1012,230282539526695494737429979142),(1013,1787965337157812228),(1014,414377898519330836),(1015,1751958533056086060),(1016,1823994134176776196),(1017,3318039),(1018,1842008532686258180),(1019,7748447747163028619411),(1022,3318025),(1023,74357940935341590908985522),(1024,3350797),(1026,3252501),(1027,3318037),(1028,3350805),(1030,30240126771220),(1031,100617394061364),(1032,12953485364),(1033,3350807),(1035,3318043),(1039,3318049),(1040,3350817),(1042,3219749),(1043,3252517),(1045,3350821),(1047,3252519),(1048,3285287),(1050,3350823),(1051,1769972931565568044),(1052,14352044320389790793794),(1053,1783483730447679532),(1054,14499618272979467206722),(1055,1819512527466643500),(1056,1842030525603495980),(1058,454899300049461268),(1061,262462633392378466706752110620),(1067,8523409190730717511876),(1069,3252549),(1070,32946918275626545650696196),(1073,3252551),(1074,3318087),(1076,14794766178158820032578),(1077,14942340130748496445506),(1078,14610298737421724516418),(1079,14757800630218742456338),(1080,92368775725188),(1081,224307217989731),(1082,262472305868950137102397882384),(1085,222108194734179),(1086,3318111),(1087,4503229787095005882048728666259588),(1090,80273342496875),(1091,1026900988382969956),(1093,900800198816596040),(1094,954843394345042004),(1095,864771401797632064),(1096,1143994578694602878),(1102,963850593599782998),(1105,819735405523927094),(1106,1035908187637710950),(1107,1008886589873487968),(1109,657604719426961424),(1114,59379802447925),(1115,69218973125751839574630450),(1121,7248289851),(1129,4949482416688578110077346673885340),(1130,810728206269186100),(1138,144294679154210597108698960016868626284550),(1141,77380440041904638860730569),(1143,53332018872340),(1146,1148544912062988454),(1148,125908377215123),(1150,3837377668281373466660),(1158,127008694149255),(1165,2150098844208105591415719610859524),(1173,1013420427144495249),(1179,8449581680390435315848),(1187,74357498236005667501957255),(1191,125907236135081),(1192,1117012568181407864),(1200,7181320242),(1204,8449622214435878797445),(1212,8275485589386824681509549414883394),(1216,7674633757517434462344),(1218,9445804950009323200717),(1219,544751652366511396798814388364),(1220,1148541615004549255),(1222,117109263868038),(1224,212945636320753039272520499204),(1226,9371972920119112179817),(1227,3136189716049103593478),(1228,864790095776915511),(1229,8412616117600708796470),(1230,8412670170691841892436),(1232,1116972980930379896),(1234,98966516015165),(1241,123315119627687931564097602),(1246,1148541614803321039),(1249,1010197459362776192571587182654),(1256,243207025671061508),(1262,1031448023216472260),(1267,980486898419927057726798487605),(1271,69825297096763),(1275,140203236565190),(1277,262474119626695511910847709250),(1279,463922444504809545),(1280,463924093772251215),(1281,8523595838),(1282,51682885672982),(1283,6383316631413488566420),(1284,6778691661),(1285,1013428127551529110),(1286,9408812373322977894598),(1287,463922444504735766),(1288,1071984270166614182),(1289,1153061708313116883),(1290,67624126308374),(1291,1013432525396541492),(1292,51682885394454),(1293,34088551882774),(1294,9371810785588281720979),(1295,50583374045204),(1296,9408839395470833500310),(1297,140202229817554),(1298,10134519894),(1299,1144045712428294318),(1300,73752444949314405024301189),(1301,16711680064),(1302,983104),(1303,12148080704),(1304,981897982156013702),(1305,495453140528439366),(1306,977380080823631924),(1307,990910679573217461),(1308,51682885673030),(1309,119308286689364),(1310,1153052362061488304),(1311,9445854497302006997205),(1312,983092),(1313,8449581680390569533588),(1314,119303454752840),(1315,65288635762665729982890036),(1316,119303454769224),(1317,9445881521099733975233),(1318,3837377681477190885412),(1319,977386677893398592),(1320,73753182891143743537709225),(1321,12885426230),(1322,1581110),(1323,524342),(1324,1040449725517078678),(1325,135255031472338),(1326,572017632124526614),(1327,7933005284632488460420),(1328,73752777004220180550230217),(1329,12080578612),(1330,999917878962102407),(1331,572024229194113079),(1332,8412724170455587283040),(1333,14610298739071461736514),(1334,4058752127208035762198),(1335,10469965852),(1336,81919253839900),(1337,10469507100),(1338,999885439275024526),(1339,7969898756287098962068),(1340,30240126828564),(1341,92368976642100),(1342,12080119860),(1343,524340),(1344,262470492037476332793191841836),(1345,7932955736241568268438),(1346,468429893160902701),(1347,1148541612990840974),(1348,468429891147554852),(1349,105007722922016),(1350,972863841242349704),(1351,1004420927826411592),(1352,12080037940),(1353,442420),(1354,10469425180),(1355,8560262140434176327816),(1356,876598),(1357,1648386740299874343),(1358,810736450055700532),(1359,88521222914112),(1360,47834460618772),(1361,1031448024156020871),(1362,8302007697010540576904),(1363,1013428677844189334),(1364,968371786755506323),(1365,46733808001044),(1366,140202833805520),(1367,8191340745016902598798),(1368,118211795779765),(1369,7674638264415596716168),(1370,77379554463061318557016224),(1371,9224371956933029240979),(1372,8523579452),(1373,1040445326731427912),(1374,292763116192899092),(1375,292764215905853460),(1376,67076719288349),(1377,32989040254996),(1378,7969952819276588228756),(1379,46734747344916),(1380,972888030498160785),(1381,7969898751338625532039),(1382,16710549556),(1383,8302003217603390636168),(1384,571992890495352870),(1385,69825162911797),(1386,628941247698974383220416757902),(1387,8560262140434176311432),(1388,4990042282019735149658621567631494),(1389,8560320698775009263749),(1390,8560262144832491298952),(1391,50581561843732),(1392,45633759518740),(1393,572010484829143110),(1394,13540387581146570522690),(1395,274854729019115366590001463342),(1396,887266306565939270),(1397,1148554810553598168),(1398,3959857188),(1399,999917878962200759),(1400,292763116058705949),(1401,436900845800923153),(1402,262468981064678267941168398340),(1403,144296838723723621971026709771024144056324),(1404,9002970490152766570589),(1405,130300315705397),(1406,32989040255012),(1407,2150183033198643116711202311913476),(1408,454914145604223049),(1409,572010484829167686),(1410,436899746759057425),(1411,34088551882790),(1412,628940642424331266672850813070),(1413,81919790981188),(1414,57181383303245),(1415,66497856833787026402869393),(1416,74357239914028594649227462),(1417,571992890495377446),(1418,436895898602479645),(1419,69822679752751),(1420,572010484694786101),(1421,68916151280405058473836608),(1422,9003056068993060806852),(1423,77380034150470326601253037),(1424,9445804950009255952588),(1425,9076811514592278274246),(1426,1148555905367113890),(1427,35737685065760),(1428,9076770979995400183955),(1429,972895730301067411),(1430,1148555359906676919),(1431,114905475416096),(1432,8523710556),(1433,454914145604149268),(1434,69824693108765),(1435,8191210155471317213334),(1436,3837377677628094857224),(1437,12684574812),(1438,8412616116498780954676),(1439,68008718973901035385815056),(1440,8412616117598292582454),(1441,67076383940677),(1442,2028451434957481487536541967368196),(1443,89618654216292),(1444,1026930671908069381),(1445,436899746289025041),(1446,75566940623001156505264275),(1447,77078097897519442973646995),(1448,314470321470415540720478142508),(1449,3837386668333064380454),(1450,59379802611732),(1451,7248511027),(1452,1040441476293132342),(1453,486445941139210300),(1454,6174695484),(1455,50583239688252),(1456,1148538865957093533),(1457,66497856775238581375606917),(1458,572008833883758630),(1459,436895898602676292),(1460,436900846605959197),(1461,609126650398519927660924878935),(1462,391858252256043027),(1463,50582702825532),(1464,1148553160883396798),(1465,3837386689776091471910),(1466,8560302678878136598664),(1467,47834460635158),(1468,6715317457704702353462),(1469,314473646127153998484904353836),(1470,30240126844950),(1471,9002984002601855197205),(1472,391851654179504150),(1473,1040457422434017446),(1474,972894631594852533),(1475,47833453846550),(1476,572010485164728352),(1477,8117414157133615890579),(1478,62870636653085369849487502),(1479,69825498357789),(1480,1144031964371361887),(1481,7748434238013413949587),(1482,887284450118410310),(1483,959367336481177747),(1484,77379554481080115515695264),(1485,1040437078246555702),(1486,9445746394416664543327),(1487,9445746397715736682656),(1488,9445746394417134698656),(1489,8117553784115428565140),(1490,9445746394417134690464),(1491,77379554463061318959366301),(1492,9445746394416463216797),(1493,83016819294246),(1494,9076798003793396162695),(1495,46732801359901),(1496,67076719550524),(1497,77379554476576516559077533),(1498,9003002018649834406021),(1499,972894630654935133),(1500,46734747664413),(1501,468430991934283783),(1502,9224227824150620029085),(1503,8117414171977224265876),(1504,463918595878494230),(1505,1044961021390258340),(1506,8191210148874247389319),(1507,463926292795432998),(1508,9445881518900173889726),(1509,1153061709118496990),(1510,8781690634858913120422),(1511,62871706577752443885592712),(1512,9408911461862038323366),(1513,8302021240249378193558),(1514,9408852906269715513494),(1515,1013406682913554568),(1516,62870636617056572025143429),(1517,8191210148874247389329),(1518,7674714817361918099591),(1519,70126220906302428157116551),(1520,9408852906269715611798),(1521,544992186539229222),(1522,8412616116501197168692),(1523,1148544911525945506),(1524,8523409190730717511816),(1525,680100174420942921),(1526,1013429225250160692),(1527,46734747541533),(1528,9076870068535266418886),(1529,73752444949314401467441285),(1530,8523726910),(1531,8523409190730717003911),(1532,819740898450972726),(1533,77380661402821425928437922),(1534,77380661402821421431185430),(1535,9445881510652762488994),(1536,77380661420849020724936866),(1537,382843355748802580),(1538,490942942623146004),(1539,47832917008403),(1540,17614218290707897049534109230584750124),(1541,68010268698602297154412704),(1542,53332421550148),(1543,9408812373322977894601),(1544,45633893752854),(1545,1117015317564457080),(1546,981897982156210240),(1547,62870636594536924620849285),(1548,1144034165945630846),(1549,557140121031340012155456602132),(1550,1148524020469465248),(1551,876604),(1552,38085074315869460290191404),(1553,4462664967283387205360403575185556),(1554,876636),(1555,53881573171255),(1556,972895730905170070),(1557,6174507067),(1558,6174498845),(1559,9408965508355497582782),(1560,1117010915222388856),(1561,69827176046639),(1562,6174711875),(1563,69825296998447),(1564,9408839382823362379933),(1565,262470492148165809933201719312),(1566,1040453574143418569),(1567,30239858483222),(1568,549493036112338997),(1569,6174548027),(1570,8781505959233355653262),(1571,5704917069),(1572,4501496501875354517541),(1573,1004420927289540672),(1574,468430992672219143),(1575,3837386691975651647561),(1576,9445881511203122577584),(1577,486445941273698372),(1578,1513259508011958288),(1579,9076766462650871070886),(1580,968378385771675814),(1581,8523702366),(1582,69825297129531),(1583,1153061707843354814),(1584,53331481591825),(1585,9076870067985376272585),(1586,1148544913740849353),(1587,544992186538844167),(1588,4685909891720273322016),(1589,69823350923296),(1590,4021845122763840700453),(1591,257522056979768096832522436645),(1592,3837359659931050491912),(1593,108312969494662),(1594,3837377682025805750308),(1595,3837359656632179630088),(1596,1026940575633997924),(1597,9003056068993060544681),(1598,1040449725718405270),(1599,549493036112076819),(1600,9408879931166014644392),(1601,9408965512753543913662),(1602,9408947493956987895931),(1603,69826370871355),(1604,604182447060917304153515196564),(1605,932341890627543180),(1606,65894390187793823386845316),(1607,454892702778163205),(1608,807167736801559851525177139206),(1609,269902968788186869195566759980),(1610,269902968788186869195566759997),(1611,1837529677708247086),(1612,6174761020),(1613,9408947490108965724326),(1614,571992890025566240),(1615,9076843046387410460847),(1616,981902380337037398),(1617,55531511849020),(1618,454896551270432813),(1619,21103644601263457654040081686669410348),(1620,1004420928631717972),(1621,35738087776288),(1622,9408947493957323702462),(1623,50583642480708),(1624,74961370777932934717407352),(1625,1153061708313116865),(1626,468430992873914404),(1627,67076383973453),(1628,8781650092015966797966),(1629,105011884048467),(1630,70126220906306276918108296),(1631,8523368657784785150088),(1632,1117012568382709880),(1633,604183655912936430039030988932),(1634,8265136754348713410696),(1635,69825297129527),(1636,2150158273491421285300415744196626),(1637,53332622442525),(1638,4949472509843348838667799039115412),(1639,1148554809681100897),(1640,633902378211985201893505482950),(1641,67076719386653),(1642,122408425186410819356295234),(1643,119688342092277903713206338),(1644,436900846203641888),(1645,121502545084448),(1646,1121518367436087446),(1647,69825498456093),(1648,123709488177287),(1649,53332622876704),(1650,1153045214564786336),(1651,106115355779234),(1652,119989097627488584571437060),(1653,959366236432547868),(1654,35738288914461),(1655,7248511067),(1656,574473094970082794893887996036),(1657,8560262142083443769477),(1658,574473094970082798742581878982),(1659,65289669010057028514799751),(1660,69823657410009289765077124),(1661,8523726942),(1662,633902378211985201891961487505),(1663,1148545463630962895),(1664,936844940499099788),(1665,140754602934447),(1666,6493974569610130817159),(1667,1842000837849948164),(1668,311992929939422362203423604802),(1669,4021863141561068068946),(1670,468429893161033801),(1671,1148518522240155798),(1672,1639370194458026028),(1673,77379443674448904067743772),(1674,3837386693624919089225),(1675,3837386682078973206596),(1676,2211030262614319319231187575676989),(1677,4021863141561068118101),(1678,4706088535477877643381044008779910),(1679,463906499438460975),(1680,463901001544548359),(1681,468430992672694351),(1682,515041091276020755919761637440),(1683,1765480330611507246),(1684,35738289086496),(1685,7674638256168252850309),(1686,292766964148076561),(1687,1148538315999994054),(1688,88255422209552704338296836),(1689,9408947490108965724358),(1690,67077457584181),(1691,1076486768202145926),(1692,77379554490087314904653984),(1693,67102983767830900373586054),(1694,68010157747887788702957702),(1695,1035950524204638342),(1696,9187451443338951557268),(1697,905315893877219460),(1698,11275526276),(1699,122604070322238),(1700,122601385640006),(1701,9408852909568586088608),(1702,756691059463995524),(1703,549494686051049532),(1704,40878426359450087458638502489129926804),(1705,968366288995926148),(1706,9076798002144061571255),(1707,7010550965915685666961),(1708,7785431311700773118084),(1709,75264118746180302954217619),(1710,756685011478978694),(1711,92369111359625),(1712,1035937876733272169),(1713,247610980104290664207699984388),(1714,436895897461628957),(1715,62870636653085369849487496),(1716,92369514045574),(1717,9003074085041173471396),(1718,75264745719241148195315785),(1719,463922444504834121),(1720,450660955346235410771977764998),(1721,9076770979996407218326),(1722,423386197419933718),(1723,3837377684775725768740),(1724,9445795942809799827632),(1725,7563957791726800871560),(1726,57128128270896396512624776),(1727,53332421566496),(1728,50581897322528),(1729,9445746397715736633504),(1730,9445746397715669524640),(1731,81917978796085),(1732,7969930299079227113605),(1733,981901280825409620),(1734,8781695141207319584934),(1735,9445746397715736690881),(1736,9408654726442077364369),(1737,46732935602205),(1738,99515802632276),(1739,1031442526463713481),(1740,382841706145816605),(1741,1148522920823586978),(1742,1153045214564942040),(1743,1153061707440578750),(1744,65287897829834795034271829),(1745,1153061707239112879),(1746,8302034753247350751389),(1747,954849442665644116),(1748,1013430876733325493),(1749,9445746397716005183689),(1750,8117540287063193264261),(1751,9445881507353758081184),(1752,74357719601440902302261449),(1753,9408884439714182586569),(1754,9445746394416664928416),(1755,9408852909568585629841),(1756,125909182521477),(1757,8302034753247350694048),(1758,9408911461862038323398),(1759,123615875171906914477318165),(1760,8302034753247350743200),(1761,9408852908469007302810),(1762,140203236565158),(1763,292766964349378577),(1764,436884902144081949),(1765,8523368657784919343254),(1766,589329584920792348176835461254),(1767,8302034751047790600349),(1768,15053034108739421585474),(1769,119687567144360528807575596),(1770,140754602811582),(1771,292768064196575261),(1772,571992890495352854),(1773,571992890495377456),(1774,9076770979996205965462),(1775,9408960992110882447510),(1776,1148554810553467081),(1777,571992890830938144),(1778,9002984002601856114836),(1779,1099008066954502340),(1780,7674606730970861240456),(1781,1765437995051483152),(1782,67134066166221998127183060491238113284),(1783,8560262140434175819909),(1784,1076417492459208774),(1785,1153061706366836926),(1786,2576128490155799620174094440783916),(1787,77380661308244735987212496),(1788,9003002018649833898131),(1789,972891882211803305),(1790,604186074354943536044875022504),(1791,1153058410180960472),(1792,8302007727800557535380),(1793,9408852906269715611783),(1794,9076798002144061571207),(1795,88859885128367218314625047),(1796,999917878962151559),(1797,616563660990074482535658275016),(1798,9003056070092773687460),(1799,1121530463204942039),(1800,9076770979996205637767),(1801,9445746396616225038496),(1802,9445746397716005191837),(1803,9445804950007913455761),(1804,572010484829003831),(1805,8302025743848535875744),(1806,1040457421293019305),(1807,15089819494550180372486),(1808,53332018757692),(1809,1013429776953188487),(1810,549711874340253388804092772500),(1811,1116998272919339061),(1812,972863841108033671),(1813,9002984002601856041107),(1814,67076383744045),(1815,17614238560735380151456110419145769004),(1816,50581092057133),(1817,6641575533349660557364),(1818,391858251249369095),(1819,864791196094234745),(1820,105007723020320),(1821,14832099388),(1822,53332622712861),(1823,71939646596761015184359593),(1824,1031442526463664276),(1825,4021858626415561875526),(1826,121502545199184),(1827,1067469673342738564),(1828,631423777755100336306609701014),(1829,69826371133527),(1830,53331682918429),(1831,53332153114644),(1832,9445746396616225054880),(1833,1040450275608510665),(1834,589329584920792349826102902918),(1835,572011034853392434),(1836,140204444410066),(1837,8560262138234817019975),(1838,1153061707440644241),(1839,75566940623003356736667826),(1840,33539064520742),(1841,4058752127208774099017),(1842,4058752127208975425609),(1843,9445746397716005167305),(1844,54432000286740),(1845,1324087980348203017),(1846,8523368650087532626056),(1847,1144032512986611838),(1848,311992929976338370547801489474),(1849,9408839397120100843670),(1850,144296340648633082010574631419854062665732),(1851,47832447107091),(1852,67075914219597),(1853,19949194611137382822494212),(1854,3837314627233714348040),(1855,436899746758762513),(1856,53331213131793),(1857,77078245480481981489201327),(1858,981897982155816976),(1859,215421516141055859897210675204),(1860,9408852905719624155286),(1861,9445746397714998100125),(1862,67076383842349),(1863,10256777048639016419346),(1864,999917878961578119),(1865,1040455223477985427),(1866,8523409192380991725769),(1867,69826371084375),(1868,572017629976780822),(1869,252563344724350999821138575364),(1870,2576128491667288936085707345477676),(1871,4464566973385440542788),(1872,53332622811168),(1873,119311306784854),(1874,1204384537726240838788763832915610642992709676),(1875,30830043577577798159613956),(1876,8486529194685113376822),(1877,1031448573777617060),(1878,262463237744553761983627837444),(1879,17282053276049279438216880597648973828),(1880,144294679032498808326202026140991415001134),(1881,1071983720276615337),(1882,17046683712),(1883,1071984268623061157),(1884,247607957346947703477347958790),(1885,1008926177124515936),(1886,9408848375174713344096),(1887,3837359664329499680836),(1888,572013781216305199),(1889,66801121450496542247518344),(1890,604180029024783608161655898245),(1891,2555846082366163945044986357727298),(1892,9445746396616157954241),(1893,8744747577974843482260),(1894,3671378610869237268760493577216021),(1895,8191327264454791561351),(1896,2576128491062752248309297376059445),(1897,299614134230816775455837233205),(1898,572004986935435337),(1899,2028486098790218399601680219283477),(1900,8560329705974398263431),(1901,19949194611138482535448580),(1902,119687567288493311217205314),(1903,1648378493358686257),(1904,414377898989232157),(1905,46733271146525),(1906,17614096571487847391846150224063021060),(1907,990909029500354708),(1908,120960574890117),(1909,468430992672546863),(1910,680100174420918345),(1911,8191250673024153862279),(1912,65894058146388948185825332),(1913,9076870068535266394247),(1914,20937491106743614927114551351960944662),(1915,2150187984958800258232302042628102),(1916,4095641109555126394930),(1917,38386973855493776128679991),(1918,4685936917166730846270),(1919,7933005268139679858836),(1920,8707908163813708046500),(1921,14905446626656480772140),(1922,33551602663459632861003820),(1923,423386199232012307),(1924,628940642424331266672179658785),(1925,42207492053861260425851385450760486960),(1926,534850247008262334054359171206),(1927,35737819324436),(1928,32946955245681382145564691),(1929,121501739794500),(1930,123709488275639),(1931,87046201079882417162125328),(1932,2150158270771006118245676865765422),(1933,9408911464061128679632),(1934,122105418783589787358388268),(1935,1148545463832297670),(1936,7248502869),(1937,391858252255666183),(1938,10884056418588134064165),(1939,122060287959238),(1940,7248248883),(1941,1652879341253935148),(1942,1035941177416278183),(1943,6936696433976766726237),(1944,8043708269823003770934),(1945,70126147029199707630436405),(1946,8523710524),(1947,1035947774888738918),(1948,2576140873485902440565880637571116),(1949,572010485164728400),(1950,50583374045252),(1951,463922444504735795),(1952,1035941177416278159),(1953,454910297112125460),(1954,391858251249393671),(1955,572024229798355023),(1956,8302025743299115614368),(1957,1002768005627685544232784904196),(1958,6107603012),(1959,572013783632502857),(1960,1643872141999194156),(1961,105007722962976),(1962,15089936610131060293671),(1963,7248535643),(1964,7248240693),(1965,14647012043646870560774),(1966,108307734503444),(1967,3837377674879584247878),(1968,32040297616812779986280454),(1969,14905541226988472623148),(1970,292768064666312721),(1971,468426593351049284),(1972,67076048461901),(1973,8523251546600273920150),(1974,8117540287059636330629),(1975,1013428676904648873),(1976,8043708269822869651508),(1977,981897982156111924),(1978,972863841108107399),(1979,14905446643699716423712),(1980,3837283095438648598535),(1981,2555846084784089380258838445989964),(1982,10773389469341865779204),(1983,245031220121162783997041934618988684779524),(1986,6715425550143005925430),(1987,2190728044458881785680508878069782),(1988,15287886731635131132587349099814289429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506320,get4 s2506320 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506320 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e140e588b51f11 0x3dec24784970c76 0x30d47668f7f064e 0x287c287852f005a) (w 0x125c7c34ecd8d4e 0xbea7bdc50f0a5e 0xe341894f7f8e6e 0x39ec40180530fde)) (q (w 0x21044394f81821e 0x1cfc1c6865f0d16 0x3e040748c071cee 0x3a341b28e870aae) (w 0x39c42cf8f57090a 0x220c43e8dec81d3 0xd9474386051ef6 0x11bc235802d0f5a))) (q (q (w 0x197e287852f092e 0x1bc73e892b1239 0x1fe47bb81c7115a 0x4dc1b287e30fe2) (w 0x155c09980e51d0e 0x14bc01680ff0972 0x248c0748a1f0a1e 0x147668a93065e)) (q (w 0x143c297802d05e6 0x220e3538c43143e 0xd3c181875b0cf1 0x245410c87690d9a) (w 0x197c4ad89530f5a 0x220c1f683e1092e 0xbcc0028ecd0d4e 0x14bc1ef8a1f01fe)))) (q (q (q (w 0x1aec70648838a1e 0x1a3c35d895c9bdb 0x256c25c84bf0cee 0xbec10386691ce2) (w 0x1ea424287370e66 0x24c47c2835f0dd2 0xf7c0028ecd122a 0x143c35388830a5e)) (q (w 0xbec3348eb89c1b 0xb6c45a835f1c62 0x14bc29881051e8a 0x2fb40b74f578a1e) (w 0x22bc037808b1cfa 0x1fc43fc8f77038e 0x4dc0f083650fc6 0x155c09980e51d0e))) (q (q (w 0x244c07f850f0972 0x38347ab893f01d2 0x14bc01680051d9a 0x220c621850f0a62) (w 0x22d432f40e98d4e 0x3b3407484971f0a 0x220c2978531000a 0x29da074c50f0d4e)) (q (w 0x9ac1e0465f8b1e 0x7e2441c2fb1d72 0xd6c41f4a778d16 0xd944654bed86a2) (w 0x39f619080e89c1b 0x1ea27bbc8990ddd 0x3e063348f7b9efe 0xc9c48988b506be))))) (q (q (q (q (w 0x1ae4226891c9f07 0x1a3c33b8047124e 0x12d425f82070aae 0x1ccc73882fb0972) (w 0x1ea424281390e6e 0x22d41af86e9092e 0x30d41828913124a 0x14bc73e8f8307be)) (q (w 0x3b340748a1f0a1e 0x3a607483270d4e 0x2f8a353c58f0dcd 0x155a373ca331536) (w 0x163c7b74a9b882e 0x7cc2848de8986b 0xace1db82b283e7 0x4cc0b38e5b0aad))) (q (q (w 0x1dd41db8e8282cf 0x2a6e09b8a9a9bd3 0x396e0ea81e111b9 0x22a60ea81dd1151) (w 0x232a73ec1d51195 0x171c0744e83865e 0x99c1db8bc49d9b 0x3b1e2cc8ec69edf)) (q (w 0x3e0e766800501d2 0x21c27c2c32f1245 0x5bc7118f87810e 0x21c27c4c58f0c8e) (w 0x1f54745801b002a 0x23b4712817702f6 0x4cc25885b70be6 0x3e1419784b916ee)))) (q (q (q (w 0x3e0c7418e5b0242 0x3a42ea8ecd01d2 0x136c3ea864a9d07 0xd541e14ecd889e) (w 0x1da410c8dec9f07 0x3a0e1908e829bdb 0x166428781331de9 0x3a42e385d1126a)) (q (w 0x253c15982669deb 0x5e41ef8b3d0faa 0x24e47388e251ece 0x16642db85f30cbe) (w 0x17444788913126a 0x24fc2ea88cd03da 0x3a0c77a80e90b8e 0x3e2e0b58d4a9deb))) (q (q (w 0x24fc46681ed1dea 0x16dc2f985c70baa 0x24ca741ce8301d2 0xcd44914ef5866a) (w 0x3b1a7c6c0e90b8e 0x3b1e07485c71316 0x3e3e16082cb04cd 0x276441f82690021)) (q (w 0x2c1c34a838d0712 0x3e3c1274f91844a 0x5e40488f910da6 0x81c71287f11356) (w 0xbec07f810d1ece 0xb6c09a8ac30fd2 0x262c2db85f31e8a 0x23740ea89051246)))))) (q (q (q (q (q (w 0x171c25f835f0baa 0x143c25c85570266 0x3e4e19389589f23 0x3e344b88ec71f22) (w 0x3a0c07485c71246 0x222470f85329d8f 0x16647388605092a 0x222619a89708c0b)) (q (w 0x23427c6c8230421 0x254a7c8c1f503da 0x3fc296865f1ece 0x256c35c86769f2b) (w 0x1ba4334895d12a6 0x11c3d3868f089a 0x1fa439b873b040e 0x14cc17e830107be))) (q (q (w 0x12fc2ab81331f2a 0x143c73884b9096a 0x784238862b0b32 0x3a42e889151d8e) (w 0x3e5652b8e8306be 0x113c223804b0c09 0x3d9c48e46059ece 0x17cc07f852d1f12)) (q (w 0x47c7c44f978b6e 0x343c438844d16b2 0xb640228047047e 0x3e5c29982fd0fd2) (w 0xed40de817702f6 0x12e423885b70be6 0x155c1938133096a 0x16642878e710972)))) (q (q (q (w 0x3b1c0f084710c56 0xd7c07485d11f2a 0x175454a8a571d06 0x1c74492423f81d2) (w 0x17cc30283df07ce 0x163c26d891d11da 0x245c3ec86490c96 0x143c31585b71196)) (q (w 0x8fc18280051f22 0x3b1c2f980e91d06 0x17cc2c78d4a8e3b 0x352e19a896a96b3) (w 0x29e43f183691f19 0x14b41f383e90fd2 0x1473884b50c0a 0x352c2e88599060a))) (q (q (w 0x12e42ab813516b2 0x18ac2cc85b71ce2 0x3e442e8850f1e8a 0x3a0c11f8305000a) (w 0x1c7638e8ec701d2 0x3ae413a826b0195 0x197c46b826518de 0x1fe40388e5b1332)) (q (w 0x3fc0868f670fc6 0xbec3f48133026a 0xeec1af85571586 0x1c7425c84b50982) (w 0x16642db85d11ce2 0x3b1c31582f301d2 0x1416d850f1e8a 0x8fe741823f060a))))) (q (q (q (q (w 0x8fa132ca770e7d 0x99a11fc0e90baa 0x25921d5c3b10756 0x130649783b1864e) (w 0xcd44be471d847e 0x29de11f8eb49333 0x8fc5acc32f125d 0x4cc32f89b69d07)) (q (w 0x3fc29685570c0a 0x39c456184b9096a 0x29dc741894b06be 0x2784474871d03da) (w 0x143c2e385d50ba2 0x268c49780e90b32 0xcbc4a540e9847e 0x18163a48bbc847f))) (q (q (w 0x52628781490a61 0xb6c38ec78f0e7d 0xfc474d865314fe 0x12cc247844310da) (w 0x217c3f585530c66 0x14c4297802d0fea 0x4dc2e384710a1e 0x3a452b8a05026a)) (q (w 0x110c43c84ea87e3 0x73470f848f0966 0x287c319852f0292 0x154c02884710c6a) (w 0x244a0a4ca050a1e 0x82221c9150642 0x13ae00a801f0036 0x3a41f885c70291)))) (q (q (q (w 0xfc60bb8e248293 0x14c243cc78f0b41 0xc322e9c50f0ba6 0x174c1c681a50526) (w 0x23946b186ed1076 0x1ea424b87370f1e 0x4241b287eb0f5a 0x14bc62180e50106)) (q (w 0x154c02884710a62 0x2a2a041ca050a1e 0x9476641a5856e 0x33245358aa10fd6) (w 0x3e2448e85d38822 0x1864712817702f6 0xcbc47688cb0242 0x3e1454981351cb6))) (q (q (w 0x154c028813308e2 0x17542db8a050a1e 0x24e2472c0830b7e 0x16dc238865f0ba6) (w 0x23340f689130b7e 0x18647c586190baa 0x23340f68a93026a 0x16dc2ea88e5127e)) (q (w 0x4cc2a980510106 0x3aea041c50f140a 0x30d22e9c61f0c4e 0x20c53f48e587be) (w 0xf52041c14901d2 0x1e842df873f0cc6 0x14c42998553005e 0x248a1eaca7905fa))))))) (q (q (q (q (q (q (w 0x19a45a246639112 0xb7c0178cc90f4e 0xbf418085330e6e 0x3c5a3d0c4850a1e) (w 0x1c413a826b0196 0x12cc25e84111d72 0xbec3f48a6b18de 0x206c4cb82db1eae)) (q (w 0x4343f387eb0ff6 0x2fbc1af87a101ca 0x1444c582758a1e 0x1e867c98922897b) (w 0x154a444c35b1949 0x143c3318a05097a 0x12f6041814901d2 0x2fc0d485e50035))) (q (q (w 0xf2c13382c304fe 0x135c1b9817902f6 0x2a1c15981bd0f96 0x232c3ec86190752) (w 0x1c7213fc8ed122e 0x14bc5808cc91dae 0x197c6a5841114d6 0x1fac099855304fe)) (q (w 0x295c16d8f45140a 0x3fc23880e90a1e 0x42c7c8810d020a 0xf5213fc4bd0106) (w 0x3a42878a5705b6 0x9fe13f84710106 0x9d6028847104e9 0x3cc2159c01b1461)))) (q (q (q (w 0x9d42a943d58036 0x524041827f140a 0x3ad4041c0e90a1e 0x12f60418b5884ff) (w 0x143c2a9814904e9 0x252c074827f140a 0x7e2041c083097a 0x39dc60380e98532)) (q (w 0x1ed41ca82648293 0x21ea132c30f0622 0xd0c3cf873f0d0e 0x1e343dc89ef0dae) (w 0x17043fa897884eb 0xfc609e83f084ff 0x9fe084810304fd 0x12f60fc8835192d))) (q (q (w 0xc4c346829d00a6 0x180428785571d32 0x232a2e0c083071e 0x287c3e085b707e2) (w 0x16dc1f8468791da 0x42401688cb0a5e 0x1a1e476850f0d0e 0x112a38ec58f1595)) (q (w 0x1e7e1f48533004a 0x1a1c438871d123a 0x143c3f287f50046 0x248c0f085f31232) (w 0x3b92343c0830bf6 0x1754465471d87d2 0x1a1c07f8121143e 0x17040998551026e))))) (q (q (q (q (w 0x29fc549838f180e 0xa7425e46878106 0x1efc5b284bb0d1a 0x143c2a98051071e) (w 0x2a4c25ec083140a 0xf1a343ca7f0d0e 0x741f8468d84d6 0x155c023844a8f83)) (q (w 0x9fc7434979882e 0x143c38e879f0a66 0x29fc041838f180e 0xcbc343427f826e) (w 0x1bfe15086fe8d0f 0x306a4cbc8731cad 0x78432f80ff0a0a 0x154413f89390b1e))) (q (q (w 0x18042e0893f0266 0x12f42f985fb0bfe 0x1a1c49a89131526 0x9fe041850f14fe) (w 0x25e429985d10271 0x20c2ff827f0a1e 0xbea09cc50f0a5e 0x3b7c1e044bd84ee)) (q (w 0x16dc6dd45c18f76 0x25644a9858f0be6 0xc9c4ac81e10a5e 0x20c2fd850f0272) (w 0x1a1e27a864a8273 0x24744bc8e1f0fc9 0xfc4712817b1f12 0x3fc08585b71196)))) (q (q (q (w 0x5140f085330a5e 0x246447689151246 0x17cc13f850f0272 0x99a09cc0830bf6) (w 0xf021f8c3ab166e 0x9dc37749799866 0xd7c3d383010cd2 0x225c13f852d14ae)) (q (w 0x18043c68f6910d6 0x4e41e780830bfe 0x2ae41af8a568273 0x4e6041827f0272) (w 0xc0413b802f1ef9 0x29aa4d1c35f0f4e 0x14bc082810d0fd6 0x268c1cb4a1f8a66))) (q (q (w 0x21ac413884f04ea 0x14b42df8a6b107a 0x287c150878d1ed2 0x154c0288cfb0976) (w 0x3ab213ac50f08e2 0x38b44f78105021a 0xa8413a8ab90a62 0x28142a98cfb00a2)) (q (w 0x143c3c68a0308e2 0x4e609c827f0106 0x329213ac1ed0cbd 0x374439f88731da6) (w 0xa643da8393106e 0xc44187882d106a 0x143c2a8841504ca 0x1804182800505b6)))))) (q (q (q (q (q (w 0x124624884469347 0x4d43fa871d08ee 0x3d144d185570f3e 0x4e418280050a1e) (w 0x20c30085ff04fe 0x1cfc34584228f3f 0xc3c41987b510ca 0x18042a882650622)) (q (w 0xc140028a1e84cb 0x1a2c76887e88d17 0x155c3008305000a 0xb6c7a2879f04ca) (w 0x4e4287827f0106 0x1c743fa899684cb 0x270a345c3e907ce 0x1fd43f5883b072a))) (q (q (w 0x1e7e4f7802f04e6 0x1ed667d84bb143d 0xbfc17e84950f3d 0xc1400282db0a66) (w 0x2ae41c989e68a67 0x36fc3f2479f9406 0x1428782650a62 0x4e413f8083060a)) (q (w 0x14cc29687b484cb 0x4d451c850f1e8a 0xc140028265140a 0x14ce09c827f0106) (w 0x14c408687eb0f3d 0x99450281350a66 0xc14002850f1e8a 0x20e09c827f0106)))) (q (q (q (w 0x20c494832f1289 0x1cfc16d8a988273 0x4e436e850f0dbe 0xb6c4b040838106) (w 0x7ee0fd86a48273 0xa84132c2791095 0x4f40a189a084ff 0x1e7e38386a08a67)) (q (w 0x112a3dac5dd12a1 0x2c9417347e580d2 0x7345a542e784ce 0x265e30b89508fd3) (w 0x25424d1c1831a79 0x124c22349c38c3e 0x287e09e88a293cf 0x19d2518c5c71df5))) (q (q (w 0x71c45f4a779c8e 0x2a2e0298e9a950f 0x3a72565c13d11a9 0x179400f4b458dda) (w 0x18c7774b4b8bba 0x306e2db8b0096b3 0x31be3b687d30f11 0x19da3dac5e50f69)) (q (w 0x270a64bc6f107ee 0x2d2c7b849c38c4e 0x443cf4ca58bba 0xb6c6ec4cc984ce) (w 0x352e3008cc69a7b 0x10fa4bcc39112f1 0x36ee2328469098e 0x10ea6e8c6f90d45))))) (q (q (q (q (w 0xffc33b4e478e1a 0x300a72bc6cd0436 0x1d3433c4e83805e 0x50c50f4e998e82) (w 0x50c09e8890943f 0xc4425c8a8a9d8f 0x2a2e2878557140a 0x324676e8c911471)) (q (w 0x1a4a766c7e91189 0xc42769c44b0092 0x134c2304ed7844a 0x17442df8a809dcb) (w 0xc4414c8c209ddf 0x3c5e7a886ee9df7 0x254259bc3af166d 0x2c644fe4f3189ea))) (q (q (w 0x3d5e2c68d829ea3 0x68a7b8c6191c29 0x20bc76e4f7d82f6 0xe063a283809f0b) (w 0x3742756c2291d59 0x2dc06f4dd1881e 0xb2415f82669f13 0x3c761c48f1c857f)) (q (w 0x223a7c5c4e70899 0x19327c9c13d0286 0x42c4744f958b22 0x3c9679281f89f2f) (w 0x84a7ccc00f0811 0x131c3254213826e 0x17c21d4f9b899e 0x1c761e7871c9f3b)))) (q (q (q (w 0x257a475c6cb11d5 0x1c1435141398272 0x164e2c9891c9f3f 0x99a7d0c40f0895) (w 0x1843524fa38172 0x1c3e38786a09f4b 0x222a7d3c10b1585 0x3ea600f80150036)) (q (w 0x3e7a7d5cc411289 0x443874f9f8852 0x2aca008c77504ce 0x1c146d8470f858e) (w 0x2b361828acc9567 0x37426d8c4f11ee5 0xebc6cd4fad844a 0x35ae35b8d6a875f))) (q (q (w 0xaca6cdc1db0c9d 0x187c1594faf8c1a 0x3ece4358f629f63 0x366a7dac2dd1501) (w 0x47c5b14d9b8b22 0x5bc01e867896c7 0x18d201ec08707fe 0x48c6d34fb7877a)) (q (w 0x3a562ba8e949b4f 0x318a739c61b1ce5 0x15cc5774c638ef6 0x287e0a28a1e95df) (w 0x3e7a64bc6c7192d 0x1f5472e4f9f8d7e 0x7ce04581f29cbb 0x3d5a475c76111d5)))))))) (q (q (q (q (q (q (q (w 0x1df464f4f578fb6 0x2ace35f8ab2993f 0x39ea1e9c3d315e9 0xf3c6b14af588e2) (w 0x382e2b88e0a9ac7 0x3a6a73dc4711db5 0xdd41734e9b87a2 0x268e00b89a285cf)) (q (w 0x3bda57fc3cf15fd 0x1e3418443d187a2 0x38960ea8e248613 0x1b925a9c22716a5) (w 0x1c0a446e58752 0x2dee62d8b7a8293 0x39d20b1c16302cd 0xf3c345416787a6))) (q (q (w 0x2a2e2388a8a8d17 0x3b8a73ac6af1cc9 0x44c3e04edb86d6 0x1b963eb86e48f83) (w 0xc6a77bc4c70d3d 0x265a7dcc74b0eae 0x2f6c1f849978c1a 0xebc3e543ab8756)) (q (w 0x3eee0bd81bc97b7 0x37127dec1cb1bc5 0x1fc0b74fbf8556 0x24c408588ce9f83) (w 0x235c08589389f87 0x3e5e7cb894a9f8b 0x250c7e3c10b11c1 0x262400f8ef09f93)))) (q (q (q (w 0x249a778c6150c16 0x24927e5c9250d5a 0x1efa7e6c91d0d66 0x17ec5718b651f5a) (w 0x114424e840896cb 0x386e2778e1a9f9f 0x3f467c78b1f0021 0x27ca7e9c1850b69)) (q (w 0x250a7eac9eb0d5a 0x27627ebc9410d5a 0xe1c3df4a6994d2 0x1a8c3ad86f90636) (w 0x155420781330d4a 0x2b8e2fd877d15c6 0x24227ecc6810aa5 0x26ba7edc9070d5a))) (q (q (w 0x278a7eec6b30d5a 0x3f7e7ee89ad0d62 0x814488870317a1 0x50c5654bd18402) (w 0x3f862c387889597 0x2114180820d1235 0x3f8e27b8646908b 0xc6a161c2c301b9)) (q (w 0x17cc0de4fe585b2 0x26409581a89fcf 0x3fae05b81c09fd3 0x1c0632b86b90e01) (w 0x1342153c2a704cd 0x2b6a268c2310efa 0x2daa7f6c6570436 0xe1c37c86a31422))))) (q (q (q (q (w 0x2b8c39a83a70f72 0x20fa571c77d0bf6 0x16825b5c35306c2 0x16862ff85150f26) (w 0x83464783eb1511 0x2a2616e82fc8f27 0x235252ecfad14b9 0x46c5c54fad8236)) (q (w 0xd6c34683009717 0x3e260478f888d1b 0xe9e2fd83a716c9 0x4dc18880530ab1) (w 0x6c00f83d696cb 0x3fbe20384010916 0x155255bcab7003d 0x200c0884ff18a2a))) (q (q (w 0x3fd623887e31fe7 0x3fde7fa802b05f5 0x1552783c5171e0d 0x27467fa89d10a2e) (w 0x6a7fcc0b101b1 0x1caa7fdc49d0996 0xcd44764ef79dee 0x3ffe39c85529ffb)) (q (w 0x3f827afc4e31ebd 0x3b5c3524fe18d9e 0x40063058bca9daf 0x119a801c3a91ba9) (w 0x122c1ed500589e2 0x36d627a8db4a00f 0x244a804c393107d 0x173431d4a2f945e)))) (q (q (q (w 0x147c6ac45cd89c6 0x1624774854102de 0xc605b8030a017 0x14fc0a1813d07ad) (w 0x403677485892016 0x99a807c3871b91 0x3c1c7fa42c7858e 0x16240468468a023)) (q (w 0xfec2c4853ca027 0x405e2c48a42a02b 0x301a80cc1290a89 0x31a431c501b870e) (w 0x407662d89f898d3 0x1ee2634c5fb18d1 0x1441e846ff8dfe 0x14fa80fc5530aaa))) (q (q (w 0x381c2ac50218246 0x408e4ff84150e72 0x2b0a773c3fb1dcd 0x1e4a0c9c1930322) (w 0x49c46a4793820e 0x3fde7fb8ac2a04b 0x162404886cd08d1 0x4d4674502787f6)) (q (w 0x1b6c73a89ec99d3 0x20f414e8d26a053 0x40a473a8bc71a4f 0x111c01483f2a053) (w 0xe2441b502b889a 0x40ac42d8edca05b 0x2db628b8b6ca05f 0x40c620a8bbb1fea)))))) (q (q (q (q (q (w 0x1bc3fd8b6d0fcd 0x103c2a88ed68ff7 0x113401487fa96db 0x11c420a8bbb088e) (w 0x20dc2728dea8ff7 0xb6c7fb4deb9d62 0x31e06383c69daf 0x19ca7fbc8651065)) (q (w 0x25ca819c4a1093a 0x25aa81ac9750d5a 0x237a81bc9730d66 0x1ac44b548df8d66) (w 0x541ed503992ea 0x27cc35889b6a077 0x250c3588938a07b 0x40862c49020a07f))) (q (q (w 0x41061c886fd0f75 0x1a5a821c1e7122d 0x14745b04697824e 0x5560aa831aa08b) (w 0x3482608cc111781 0x3c7441d87f119d2 0x13f400a50478712 0xc2c34a504989e2)) (q (w 0x19421d4a6d94da 0x191a825c69f0d42 0x8e40aa504d838a 0x81426888f282ab) (w 0x1acc47f48f38032 0x3947fa504f920e 0xaf43f78842a0a3 0x24bc1c789149087)))) (q (q (q (w 0x1e541c987bca0a7 0x20dc1a882faa0ab 0x7e4753882d041a 0x301c18781371112) (w 0x17a282bc2db160e 0x127c31f90598b52 0x416e07081a90342 0x158282ec14d14b1)) (q (w 0x2baa82fc6110aea 0x41221c0c3810d7a 0x1c145f850619a5e 0x418e3a3856097e3) (w 0x14c2832ccf307ad 0x14744694ae195c2 0xfec521853f0eb2 0x13f43898eb691a7))) (q (q (w 0x3fd2833c25508f2 0x1fac4368a6b0b86 0x176c323506988e2 0x1a5c29e506b8c1a) (w 0x185c7f146978a7e 0x185c07d86469fc7 0x41b601581f681f7 0x3ffe69184b51ffd)) (q (w 0x41be2b386230879 0x8ea302c7430c09 0x41c6350869f00ca 0x41ce1f386af18a5) (w 0x41d610182050ebd 0x15821d1c60b0745 0xf9c6295077884e 0x183c2ba9076a0f3))))) (q (q (q (q (w 0x41ee1b38210a0ef 0x34e62ba860f1a71 0x41f6263801b0879 0x3b2283fc4ff1ee5) (w 0x1d04831508189fe 0x417e3bb905ea0c7 0x361630981e71b09 0x420e3e7871f0f91)) (q (w 0x36f2822c5df2089 0x154a842c70d0866 0x3a726e8ccfb1ba2 0x3712843c36306aa) (w 0x14f2844c9f700ca 0x1592845cfef0bc2 0x1d2c3aa878b1a8e 0x1d243ae8de49a8f))) (q (q (w 0x332e0e48ccaa11b 0x11da4e8d01113a1 0xae461d50118b76 0x2d7c6218f18a11f) (w 0x30fe61f83c49e33 0x42463a8875d0ac1 0x424e1ec83db0ac1 0x9b43af85210bd1)) (q (w 0x1ea4448878b0eee 0xd3c2db83dd1572 0x223284ac4a30c56 0xd3c84a800b1c42) (w 0x25ba84ac3df113a 0x1be472550978106 0x1cdc57d8676a133 0xd7c18082fd040e)))) (q (q (q (w 0x80410286a495f7 0x426e481877b085a 0x4276310861b1ee5 0x15f422f8e1120c9) (w 0x3846216877b0b5e 0x122a6ffc7db1bfd 0x8045e650658bba 0x1d1c5114bcd840a)) (q (w 0x2bae2bf86cf15d6 0x4c00e833910e1 0x313c4ff509f8032 0x428e1af8afca143) (w 0x1932487d09f121d 0xe3c5e8509f8af2 0x741c38c571146 0x1dec00c80130406))) (q (q (w 0x179483250a58402 0x1be45fa8bd0a0cb 0x804102877b0d42 0x3fbc20550a5a14a) (w 0x429685289088817 0x814100801903f5 0x16142f1864683f7 0x120c26981bf030e)) (q (w 0x7846e68e550d46 0xe9c37c85f3120a 0x8141008bf51406 0x61e00e801904c6) (w 0x20c2048e99209d 0x61c6e6890108f2 0xee41c78bf50df2 0x1dd43be89111146))))))) (q (q (q (q (q (q (w 0x7fc852890303f6 0x98c12e82050402 0x640098909111e 0x269455c4187803a) (w 0x29c43b5830283f7 0xd3c1af836511e2 0x4c44681ff0406 0x154a1d3c019003a)) (q (w 0x12426e6c5150b32 0x1b044764491892a 0x5146874e559212 0x80c00e83891146) (w 0x413e10080190026 0xe3c4518a1f1ed5 0x39540c34f6b870e 0x395624d85d8830f))) (q (q (w 0x180a852c26d1121 0xcbc438415f82be 0x2d12854c8f1214f 0xe2c1c887a70936) (w 0x2fd43c68ab919f6 0xe9c380888717a2 0x1afc84d8083111a 0x7fc00c8013003a)) (q (w 0x228a5a2c90b11f6 0x2f441938bf5071e 0x64009801d11da 0x747b550ab8d56) (w 0x80400c80130406 0x24248558b449ed7 0x4c00e888f168b 0x426a855c1870032)))) (q (q (q (w 0x1be4855509b8d7e 0x2f362168bcca157 0x1e9c76f86eb15c9 0x17fc38088870782) (w 0x280c44683a70c02 0x242c47d81ff0106 0x1e344848f6b168a 0x2d16009801d0032)) (q (w 0xcbc15b8ddb11a9 0x8040ff8091049e 0x21c4009801d0032 0x4c00e80190d7e) (w 0x1aac5a24ddb9212 0x1df46ed88a2968b 0x4c00e8b450d42 0x240c10282010032))) (q (q (w 0x1eb2481c909179a 0x1a825a2c53f0b6e 0x240c44887750d7e 0x80448481872156) (w 0x4c00e888f040a 0x1b4c47641878032 0x7400c90a69207 0x24443849098026)) (q (w 0x19fc2c485491b76 0x4c00e8019030e 0x24142f181a8979b 0x7140e381cd1192) (w 0xb541e388ab0f9a 0x23b4048824f056e 0x80412b890906fe 0x2f3429483a704c6))))) (q (q (q (q (w 0x4c00e81ff111e 0xc9c45149098032 0x4c00e82db11da 0x240c4844bcd8032) (w 0x7147978e309213 0x2324082802b208e 0x347c57e83c1078e 0xd7c5f78ac305b6)) (q (w 0x23541bf88a30156 0xcbc19382b705aa 0x23b464b8091049e 0x240428780831fb6) (w 0x8040ff82571212 0x19fc48588fb04c6 0x4c00e888f030e 0x36ea464c9030032))) (q (q (w 0xf7c476809102d6 0x152433f80191542 0x2f3417e416b81fe 0xe9c6ca88d51203) (w 0x240c46480ff02d6 0x4c00e888f030e 0x7fc780416b8032 0x71c15e48c9840a)) (q (w 0x21242ec83c1057b 0x21ac2fd87b71f06 0x1bf437d8ca716a2 0x23244438e750dda) (w 0x1e9c6e6849b0dd2 0x242c47d878d1572 0x20c44683a7082a 0x4c00e80190d62)))) (q (q (q (w 0x1a412788ec9093 0xadc39584db089a 0x283a481c20103fe 0xe6c62789098616) (w 0x20dc450884f0a32 0x240c1e0904f1082 0x105448586e90dda 0x21244488083074e)) (q (w 0x2f1c14e86f90ca6 0x7400c86b11cea 0x33a470349038026 0x12fc435886d1066) (w 0x1cd43c78bc10aa6 0x240c62987a707d6 0x23ec3298e751a1a 0x20c1d384151216))) (q (q (w 0x349c34949038d62 0x1e3c2488d231cc6 0x1e9c3d684470e66 0x232433c86e907be) (w 0x212448189070ece 0x242c47d820503fe 0x20c1d3888d082a 0x4c00e80190d62)) (q (w 0x1a4c36488708d27 0x222c4478187120e 0x64009890f02d6 0x41347c14849803a) (w 0x24145a88f630b0a 0x18b4376886b2052 0x1ea43d385b71b9a 0xe9c33f890b11f6)))))) (q (q (q (q (q (w 0x343473a8083111a 0x1ac47ff84db0ca6 0x1054009801d0032 0x1e3c81448c98be6) (w 0x40a2481c67f0f1a 0x23246e686ed194e 0x3ffc48187a90f4e 0x105433f890b11f6)) (q (w 0x194c6868083074e 0x1ac473a8bc7053a 0x1fc436b883e9193 0x2bf408086690416) (w 0x211422380292062 0x12436a832f11aa 0x1e0432d88c9089a 0x242c20a86930cfe))) (q (q (w 0xa7447d8083074e 0x1ac44248e75178e 0x223c0c3816b1116 0x243c00c8013003a) (w 0x155c28b87e69207 0x240c7358eaf105a 0x12419788d5108a 0x232422684470052)) (q (w 0x39d45e386d5053a 0x1a4c424865b0ca6 0x10543588083074e 0x242c47d816b1116) (w 0x64009801d111e 0x243c0c3867f0f02 0x5348378aee82d7 0x1a4e2b9851b0efe)))) (q (q (q (w 0x1b561ef86691689 0x21bc006841d10d1 0x23ec636859b01d6 0x345a006c6531216) (w 0x2ae4852441d9a46 0x1b545ad86eb001a 0x15cc16d8afd041a 0x227435683a7111a)) (q (w 0x3600c801d0026 0x166e451832710e1 0x6400e8013001a 0x61c1d3890101fe) (w 0x6400e8013111e 0x1e2c3bb9074801b 0x16dc55c87a91122 0xe9c56180ff0a82))) (q (q (w 0x4c44685730a36 0x1a4c4518019003a 0x6400e8013111a 0x3448387671d56) (w 0x61c33f820503fe 0x74447889d111a 0xe0a006c0190026 0xc0c84a89050bc6)) (q (w 0x36543b5800b170a 0x146c2b9800d11e2 0x7fc1018257111a 0x4c00e889d04c6) (w 0x4c854400b8032 0x122a006c01d0032 0x57a1c1c61b0c42 0x2c642e885bf0df6))))) (q (q (q (q (w 0xd7c55c8bf51406 0x242c47d8d0f1222 0x1dfc62b8387029a 0x61c44782030402) (w 0x64009889d0016 0xbcc71b4203803a 0x179460543a78406 0x41408689908d27)) (q (w 0x8a4787884985b6 0x2c0c388fb061a 0x80c1c388a305b6 0x223c487816b001a) (w 0x21be00c8013003a 0x640098f0f1145 0x319c18848c9803a 0x209c3f582110452))) (q (q (w 0x240648588fb1076 0x2c4c481c2291091 0x61c46488fb071e 0x80c451800b111e) (w 0x4c487816b001a 0x2c1a485c01d0032 0x24041c489039206 0xd7c57e88fb04d6)) (q (w 0x347c4648105021a 0x2c447818705b6 0x5ac00682031146 0x7400c8013121e) (w 0xb54045824e9223 0x70c48380bf0d92 0x240451288890c4a 0x224448883c10712)))) (q (q (q (w 0x4341af8afd1216 0x21bc68f88c9020a 0x7fc23c847d074e 0x61c131825d0402) (w 0xb6c005888f113a 0x243c0b582031146 0x3400e80190026 0x134c26b8e4884bb)) (q (w 0x15f421e43a78eee 0x6424581ab1ce6 0x70a26bc3830eee 0xe0c26b8483074e) (w 0x741c3838f1122 0x70e13180190026 0x2b0a131c3a70381 0x70c00588fb1206))) (q (q (w 0x80c451825d144a 0x19fc0b5889d001a 0x74447890f030e 0xcea005c0190026) (w 0x144c747416b9dfe 0x70e0828330830f 0x223c006835f0015 0x2e00c8013003a)) (q (w 0x144c298400d9ffa 0x134c0dd4013820a 0x3aaa00ec5631a76 0x7020ffc20503fe) (w 0x131c21e420389a6 0x9762f08b98840b 0x14c2198c3251145 0x184484f438396ba))))))))) (q (q (q (q (q (q (q (q (w 0x179c81043a78fb2 0x1a44210868e89af 0x21be2dd8cee8843 0x1922464c5e30a7d) (w 0x176c32448fb893e 0x240e0ac8d0e9203 0x122a483cf9b0875 0x2a9a245c5e10bb6)) (q (w 0x15aa485c579028e 0x28942b5490f8c4a 0x24462a483db07b2 0x14f24c8c5711a81) (w 0x1dac29e4aa78ada 0x2e6607f8bb6968b 0x172c2dd85f91501 0x173c6758544976f))) (q (q (w 0x2d6a5e6c76b0b6e 0xf9c7a1867105f2 0x23262c288c88ce3 0x3812605c76b2031) (w 0x18247024c578c1e 0x1e647e88dbc98cf 0x1c0c36087530f2e 0x155a675c7d51796)) (q (w 0x3a643524cef8e6a 0x150a687c6b70cae 0x42c5554d17824e 0x39418740c38186) (w 0x16142f18f709a47 0xe245db4d278faa 0xf0c31d8639052a 0x3e147834bb7878e)))) (q (q (q (w 0x3b7431a4d3b8292 0x36563c58cd29a83 0x36f627185cb0c75 0x3f825f8c43317e1) (w 0x1b1458e4dcd8ec6 0x381e15d8f1c9bb7 0x41f24c8c51b1321 0x192432685db0bc2)) (q (w 0x168c2678fee9c6f 0x1dec28d8cf90ace 0x3aae3ab80fc9cc7 0x52757cfa5055d) (w 0x2c4277fc5e70bbe 0x384a588c77b0866 0x9c41e34e138bc2 0xe1c50d4f0184f2))) (q (q (w 0x3dae2c086469e5f 0x1f0211fd0a3047d 0x8fc4b247c183aa 0x8fe4978207064e) (w 0x266277dcefb061d 0xfca11fc92f047e 0xd946e3448f891e 0x371e30481aa9333)) (q (w 0x345a42bc42d10ad 0x177c2a04d1787fa 0x3e168248cf29f07 0x3daa464c1231191) (w 0xd946f14f6b8bc6 0x281e50382209f37 0x18ea7d2c7d518a1 0x159a7e8c5c7188e))))) (q (q (q (q (w 0x109c00a4fdb8282 0x127c7b94c8d991a 0x15027f0c5a30992 0x14a42db85cf14e2) (w 0x38062008e009ffb 0x296a80cc5db1ee5 0x47c0b7475d8eba 0x52c0a088d4a063)) (q (w 0x13cc7728526a09b 0x1e0452044f3810e 0x413e27c8f729dcb 0x41be05085031a01) (w 0x33e40ab81512125 0x41f627a907ea0eb 0x192283fc6130c91 0x32965d28e8b194a))) (q (q (w 0x4062849c3bb14fd 0x15b483f8ba51c26 0x1db45e4803ea0ff 0xe4c1ca884a807f) (w 0x2f260bd81be9097 0x3f284ac5031ee5 0xfd47b9509f85de 0x146c58888571d2a)) (q (w 0x365c530901890af 0x215c7eb8767012a 0x3dca42bc56d0a36 0x150274ac7672116) (w 0x3a542ed8dc701de 0x244c76c8fed11aa 0x1dec32b8b110ece 0x15b442b903f17ca)))) (q (q (q (w 0x1d7a42bc6ab0a36 0x3bc07985650b5a 0x3ce07b875e81df 0x15042a185a71cc6) (w 0x1dec3b3851b01de 0x1dec5f840ef8cae 0x16b63788de681ef 0x3dc7b98bf19fde)) (q (w 0x3b647f688d501de 0x23c481f86571226 0x252077c7670d56 0x177c46681c919b6) (w 0x141c27e88af1ee6 0x409c04a8d9709b6 0x32fa04ac0ef1226 0x3ba482640ef8122))) (q (q (w 0x336e30e8f72997f 0x30f407784fd0992 0x2545f28fd71226 0x60c75585b4812b) (w 0x14e429b8fef0c3a 0x46c46640ef8a36 0x1e942db85cf0a8a 0x1d9c33986e90f1a)) (q (w 0x54407b851b01de 0x1aac76c8fed11aa 0x2f9481f86571226 0x42077c0950ade) (w 0x3bc4a54011969e 0x3fb446a8c7b0022 0x195c3b389131db2 0x15bc81f8be50ef6)))))) (q (q (q (q (q (w 0x1aac28d88f1012a 0x4442b893e8023 0x25684e8a208023 0x3be6978bad0879) (w 0x14de0ac877f0ad5 0x17b229cc505207d 0x2b2c0dd818302ee 0x1fc06a807311aa)) (q (w 0x34624f8fe101a2 0x158206ac1cd1265 0x3c9a42bc51b0ae6 0x1dfc6aa4b4f8afa) (w 0x141c73f88ae9aab 0x6f26cbc5b709b6 0x39ea731c15903b2 0x154c502802d00a2))) (q (q (w 0x3a561828a929cff 0x44c07e82ef04cd 0x23c420488d5129e 0x47c59d905a9d57) (w 0x1dec48981ab1d56 0x34406780d30162 0x1e34285903f17ca 0x16a40de81bb0562)) (q (w 0x3cec49e81471fc2 0x24fc2db84db03aa 0x127c2f484830b4a 0x141c00e40d38bd6) (w 0x754069857d14ca 0x136c79d893d028e 0x16a449f8fe10b6e 0x34e2f5849f0bd2)))) (q (q (q (w 0x395c39187150f89 0x41342168fd71226 0x1ddc2be85651a5e 0x2641a7905a9677) (w 0x25475587a9023e 0xc4c18681330e6e 0x244c3928225045e 0x2f2c6e29089070e)) (q (w 0x2f94068908303d2 0x1ddc59d850b207e 0x24c42d48fe10b6e 0x120c2d385a51d2a) (w 0x252c2f5849f0bd2 0x422421d472581a6 0x40fc5f28b3b93ee 0x22bc5828a7c9caf))) (q (q (w 0x1c9472b84db0a0e 0x17a424180d31296 0x34e24f85b7127e 0x33ac2ee81fb1295) (w 0x16dc478891320fa 0x29fc06985391fc2 0x14e62ed907c81a7 0xe740df472581a6)) (q (w 0x2354499817703b2 0x38fc4578233160a 0x131c26684f90d46 0x136c7b985ed0996) (w 0x24fc24f8fe10b6e 0x195c3b38c7b0e4a 0x40fc06989131fda 0x252a266c6ab17ca))))) (q (q (q (q (w 0x13342418e571e76 0x1c9449f85b709b6 0x13360698011127a 0x13343928d97127d) (w 0x36c406985df119a 0x29fa069c49f099a 0x2f2c4a58ab9134a 0x190483e85a70bba)) (q (w 0x2f2a266cfe10b6e 0x51c0d547258fae 0x44c08f848698f7 0x6ec21c80cf0342) (w 0x2ae41a781470ad6 0x7a42d4877b11e2 0x142c2db8fe10b4a 0x17ac24f85e90906))) (q (q (w 0x253c6b84d97899a 0xf7c1f38b3d1c66 0x103c21c80cf088e 0x37a473981bb04ce) (w 0x23c40a3855d165a 0x24e42d4877b0cfe 0x34c49d81e901a2 0x17ac241850b09b6)) (q (w 0x169c6cb894b0e06 0x3f8424f84cd0bd2 0x2cb42168b4e965b 0x15cc63d4b2d9fc2) (w 0x131c42b4b3d8ef6 0x215e596877b1fc2 0x2cb442b8b3d1ee5 0x24ca42bc49f1fc2)))) (q (q (q (w 0x169c46687250396 0x3544574b2d8bbe 0x3dcc2f684f90dca 0x17ec4a58775165a) (w 0x20c49d863b0c66 0x136c4788857127a 0x34c24f8fe10b6e 0x24fa06ac4cd127e)) (q (w 0xd5477a44cd8a72 0x28cc3758b511226 0x1ba413c86731282 0x1d043a68ab91662) (w 0x24d404a81ab1296 0x16940a385970afa 0x103c646845108b2 0x127c7f085b711e2))) (q (q (w 0x3c9c06a894301a6 0x6ea04acfe10afa 0x114610280630162 0x116607f83e10a69) (w 0x17f41b9905b107a 0x158c4a582b1019e 0x206c7398a75037a 0x24d40e7814708a2)) (q (w 0x3f842db88f1128a 0x3040e2893901aa 0x165c04a862b01a2 0x24ec0c483bb0b52) (w 0x127c27c8f730bbe 0x11442b140d185ae 0x3f842f58573028e 0x714315809501aa))))))) (q (q (q (q (q (q (w 0x68422c8a8090af 0x17f41a386fd1d1a 0x252c1dc8bf50f1a 0x39cc15880cf070e) (w 0x114453a81bd0a6e 0x24ec4998c43028e 0x169442b85df01a2 0x13e47b985970b52)) (q (w 0x127c7f08945126a 0x71431980951272 0x136c06a89430c76 0x15cc2b140cf8b6e) (w 0x120c26385e9028e 0x3f8431580cf0a16 0x152067c095093e 0x242c0a382050262))) (q (q (w 0x41fc83e85a9012a 0x190c7f0863f194a 0x354067893f0c82 0x33e5098a0c812b) (w 0x413a068c38f1095 0x72c45788cd208a 0x16dc26d863b039a 0x24f4041893b093e)) (q (w 0x24fc53f80d3012a 0x24f4041893b0a72 0x133206ac0d3012a 0x24ec06a894b1e76) (w 0x34c04a893d0106 0x25653185b709b6 0x33e26584c7019d 0x136c2838b05115d)))) (q (q (q (w 0x1dc42bf8c7a81a7 0x14f41fa8cda81ab 0x158c2b384c90e82 0x15bc28d8095197e) (w 0xac66268d208263 0xee630e86231ee5 0x2bfa228c1cd0789 0x51c5644459805a)) (q (w 0x132e0438d588993 0x13360a383b90ac5 0x3dca29cc11711a9 0x1b4c70b4643816e) (w 0xf845b3484b8a0e 0x3de35b80f690af 0x111a37fc6ff0f79 0x17f426e87b90976))) (q (q (w 0x28360398ff88977 0x111c227804b0849 0x2c1626e863294c7 0x9fc67d4b2d8bfa) (w 0x280c55c833d0f4a 0x20460b427f8f1a 0x193404a86488103 0x1cc43eb8712967b)) (q (w 0x10e46e54b4f8e56 0x11841fa83b896cf 0x1ec0a581310ac6 0x4c649c856f085e) (w 0x24ca5f9c12717e5 0x2cf40e083c903f6 0x15040bb81e10b6e 0x2fcc46a811701fa))))) (q (q (q (q (w 0x1d443bd843d09a6 0x146c2b185650e82 0x3db260bc1470ae6 0x184c60b4c7b824e) (w 0x305c03c8912982f 0x305c136894a982f 0xf7c71588d4982f 0x103c3a0844b17e6)) (q (w 0xee42668e910aca 0xee603485730a36 0x3f40c081b10585 0x21fc46a8117211a) (w 0x22bc0ef807300fe 0x23344d28e811266 0xee423c85e70956 0x146c47884411572))) (q (q (w 0x291c04a85b70022 0x15cc2948549028e 0x24e404889128587 0xf7c7d085668773) (w 0x12ae2a0853f0e82 0x7446a80f10a85 0x23404384550e82 0x296c30981e100f6)) (q (w 0x15cc28d8c171216 0x5a428d84aa81e3 0x3c449f83b90586 0x4603485730022) (w 0x37942d184550815 0x235408b86551322 0x2fcc2b38ddd00b6 0x25243b1877119ba)))) (q (q (q (w 0x51c2b9851b0022 0x22bc26d8bdc8023 0x173c0988e810c66 0x5bc5388117204a) (w 0x24fc663893303be 0x15cc29485f30c26 0x252c49881470022 0xadc59f405b84da)) (q (w 0x24fc1e183c1038e 0x38a2078ccd306ca 0x17c07888cd14e2 0x5dc0f085ec81e3) (w 0x5bc6f285410b62 0x1d443a0811701fa 0x16dc0ea81fa8263 0x23540938bb502de))) (q (q (w 0x14a43c680f10262 0x4453f838f0e82 0x158c136894b1262 0x15cc28d805b0aca) (w 0x48c552405b828e 0x23345388a8c81e3 0x442948cdf0263 0x16c2b98147101e)) (q (w 0x24fa008c26d1296 0x16c3bf801114b6 0x4ac7d640118a36 0x55e0ab8b6680b7) (w 0x2aa20b4c5e11ee5 0x1f7c5d041fb8302 0x3bac3dd42c383ce 0x2a041b183968773)))))) (q (q (q (q (q (w 0x1ef467d82a113de 0x102e43588550f1a 0x3dca22ac7df1c25 0x3df2255c6090c1e) (w 0x30dc1e244cd8bbe 0x1f5c62f45679ec6 0x5a62ed8168901f 0x21fe01d84a70811)) (q (w 0xa9a523c4b31ffd 0x326a546c34704fa 0x40a2552c7450e82 0xa847954b3f8cfe) (w 0x3a5c50186ff13de 0x10a5b3c78d0bfe 0x2742574bb582da 0x14943ff4bdd8806))) (q (q (w 0x25b41b288d88fff 0x1df421c894697e7 0x24462f989108873 0xe0a0aac77d02a9) (w 0x3fbc339438386ca 0x24f45d788da928f 0x2ebc4654c179372 0x20c49e4baf923e)) (q (w 0x251a61bc93b1292 0xe425749478ece 0x14442df8878895f 0x2fd425f87bc90f3) (w 0x317e37788951072 0xa5c25f859915cd 0x307c1e087bd0f76 0x2ae43c68d350936)))) (q (q (q (w 0x60c07e4c9b86be 0xf5c159851f022e 0xaca652c3fd07ea 0x94a65fc5db0bc2) (w 0x248c5c487a90f22 0xf0c15c82bb197e 0x16dc45681c71332 0x24a4182853f1592)) (q (w 0x3e1a66dc3650b12 0x39f4465816f172e 0x32925cbc98d0b12 0x336c1fe83d705da) (w 0x24ba652cb97131a 0x243447a892315c6 0x31f449084310d7e 0x31f44908f9f194a))) (q (q (w 0x23d61dd800b123e 0x336e1b2835f0261 0x39b266ec1e120d5 0x234a66fc3d907ae) (w 0x21c4b4803d03aa 0x19cc1438221024e 0x195c35c870107f6 0x24ba01ec5890ece)) (q (w 0x32243ea85b71572 0x1d143ac8b210a82 0x1c1427881890d7e 0x2e5c23c84831566) (w 0x8e41af8ca5131a 0x23d401e89131242 0x1df463e8321064e 0x2c0a285890a52))))) (q (q (q (q (w 0x124c540403d8776 0xf0c3d68239852a 0xa1e6c08c43078e 0x2e02132c33d04c9) (w 0x3a2380c04b0092 0x2b92211c4231fee 0x2ae43d385c10936 0x1e343d485990f1a)) (q (w 0x17065fa8a03097e 0x2d1a469c6bf17a1 0x36da47ac6b30d62 0x2b96308896983de) (w 0x18d431c85bb1c5d 0x3a41884b479d42 0x148c46a40e9861e 0x14066e385009703))) (q (q (w 0x2e5e76f8b171e55 0x1fc459883e513cd 0x1bf45a8883f0922 0xf0413887a687cb) (w 0x3be4613427186c6 0x17fc1f2854d05c2 0x1b6c5018c071822 0x2eec20a8305000a)) (q (w 0x27fc28a83e493cf 0x279c1c987b71e0e 0x1436d84151776 0xfac22343e5860a) (w 0x1b6c43584b70dde 0x2cc42498e4293cf 0x3de43f544938922 0x145c54089e7096e)))) (q (q (q (w 0x33ec2ac85530a2a 0x210441d8e9d1132 0xa8467d49e7907e 0x2542690ca03194b) (w 0x8ea6acc5db0bc2 0x13643be805d055a 0x6fa6b8c69f0d46 0x1f5c8014d9782f2)) (q (w 0x174e30c85d29b63 0x16a06ac61d01a9 0xbbc0fd405b825a 0x2d8e0f48b6283f7) (w 0x29826dbc7672029 0x7d41d34a618b02 0xe8e3cb83a2874f 0x376a633c52118cd))) (q (q (w 0x148c7ed4dcb8ec2 0x33e31080ce9bb7 0x2ce2078c58501e1 0x189c1314b398d66) (w 0x385e3bd907484c7 0x992715c3a11cc5 0x14c21142658db2 0x38be36d8f048847)) (q (w 0x38421d5c1d70755 0x1d9c34b42018402 0x30fe1c68c3e8d2f 0x3542128c251211d) (w 0x9447584d519bba 0x2126238884884a3 0xa1a205cc5b0815 0x1ac44ae4287984a)))))))) (q (q (q (q (q (q (q (w 0x3eac4af4e1192a6 0x2bea36ec6df0dba 0x125c6b14afb9eba 0x4242ea852f0f5a) (w 0x1aac57d4d6386ca 0x3ccc45a4afb8106 0x38ce1af83df0a5a 0xe44c382830351)) (q (w 0x1f363e689868073 0x3fc09981e10cbd 0x103c1ef8aa116ee 0x1cfa32fc6a7186a) (w 0x2ddc1c381331fca 0x38fe287878d17ea 0x12be37884af192d 0x390e3ef81f519c9))) (q (q (w 0x14bc2988c2508b1 0x30963158e5a88b3 0x3096612858f0c8d 0x309272bc5b70baa) (w 0x1ba46f34e638be6 0x185c2148d709cdb 0x16b26b8c5050e0a 0x407480f4e9787ee)) (q (w 0x16dc2ea8e629d43 0x141422084591d42 0x1e347b487af0cfe 0x2d9a731c50f04b6) (w 0x11d42428f2104f2 0x196c287825b1cc6 0x346465744758cfe 0x11bc2df84851e42)))) (q (q (q (w 0xf644fb4caf8a1e 0x306400f801b002a 0x20c3558d711a33 0x11d4469865f0cae) (w 0x1a8415290709ae3 0x2fbc4744e638e56 0x179473187031296 0x3a5c3a08769095e)) (q (w 0x143c6b883f70de2 0x195c28280830d56 0x14c26b8c4750cbe 0x1c0c78d4e979f2e) (w 0x12bc2db85e51d2e 0x2acc68c83f70de2 0x143c6b883210efa 0x195c28280830d56))) (q (q (w 0x12be23a88d30cbe 0x234e3ea87972001 0x3b1c0f0892b1345 0x22445f7894b022a) (w 0x143c4748db9121a 0x11d623a84af11a6 0x24360f6860d0c8d 0x24ae2ee85050b1e)) (q (w 0x23a223ac4af08ea 0x30d449583df1772 0x3092257c50f125e 0x11642db85d50c1a) (w 0x143c3c68f6904b6 0x196c2cb85050882 0x2fbc49944af895e 0x24ae6898917065e))))) (q (q (q (q (w 0x358a559c60b1c85 0x143c56381030426 0x344e0f688ca9773 0x11044938ce51772) (w 0x224c6df8afa9ac7 0x196c04186b51286 0x18ac72d8ce49ae3 0x35c45dc860b0faa)) (q (w 0x2acc4958d63065e 0x196c220850f0c56 0x182c3ea800508ea 0x2fe45af492b895e) (w 0x19140f683df0b6e 0x25342c78ce5186a 0x182c49589151566 0x12be28284af0faa))) (q (q (w 0xf140e28f130c95 0x9ec33b83df122e 0x1bcc6bc82b70596 0x1f240058387075a) (w 0x1de41d187970c16 0x9ee28286ab0faa 0x232a1d1c327095d 0x11642db85d5121a)) (q (w 0x1e342c78f6904b6 0x141422083a3125e 0x143c13d85970cb6 0x3cd213dc083095e) (w 0x3f6467d43a38dd2 0x24361d68bfa895f 0x3e22495cdb10565 0x1de44864ab385aa)))) (q (q (q (w 0xacc2db89bc921b 0x24bc1ef83f70a5e 0x12bc20786a713ba 0x163c13d850f0aa6) (w 0x141472b427b8106 0x2ab44974bb98be6 0x12c422c8e790f1a 0x27745ba807b087e)) (q (w 0x2ee429783df186a 0x143c2a48caf04f6 0x196c28284410d56 0x9ee041858f08ea) (w 0x3fc13a832f1f91 0xf7c5bb8aa10266 0x11d43538c35081e 0x3da422c427584f6))) (q (q (w 0x9ec13a89269773 0x346c657427588ea 0x9ee04185bf1e42 0x14bc2f985b71849) (w 0x30d420783df0aa6 0x3f2c282850f0d4e 0x14ba23ac08304ea 0x3f2c23a85d511ca)) (q (w 0x11d613a850f0106 0x326c69a86ed1ec5 0x342c59846a78f1a 0x191c2db88e588b2) (w 0x3da475085f303c2 0x20c13d878d04b6 0x19fc28284410a1e 0x2fe63d7858f08ea)))))) (q (q (q (q (q (w 0x12a42078d490c89 0x1f545908727081a 0x163c5fc892f0e06 0x1aac28785290cbe) (w 0x11d413a85050106 0x2c9415286a084eb 0x31e2152c7750ea6 0x13fc7d48d190d66)) (q (w 0x1c0c469828109ea 0x95c3ea87af0d56 0xc5418b87c884af 0x1e5c305824f0486) (w 0x10240078015006e 0x85c39884f509fe 0x3f7c16586f3129e 0x1aac12a82571ac2))) (q (q (w 0x23d447f42578faa 0xc5430c890c862b 0x9d412b87d50f5e 0x2c9218bc5290106) (w 0x2f2c3e58fcd1f7e 0x1ebc18a870319d6 0x1ac47d4440d8faa 0xc545ed44759e6e)) (q (w 0x95c30c87d50f5e 0x197e04182750a52 0x1c9e46b86b111c1 0x95c3d78315075d) (w 0x23d604182750a52 0x177453c810b0e4d 0x86481f81851b86 0x38447ef8d61040e)))) (q (q (q (w 0x11d43858267062e 0x1d3c206865f0e12 0x14a412b88f517f6 0x9d43d783150c32) (w 0x347223ac7d50106 0x102401b8717001e 0x1d3423a8e990cea 0x1aac47a8bfb0e82)) (q (w 0xc5c3ea87af062a 0x18642068fdf1ac2 0x9d4041852904ae 0x192a01bc65f0e16) (w 0x1f5427f831583c2 0x29e223ac619006e 0x81c10c903f0216 0x179425187270cee))) (q (q (w 0x384401b86f108ea 0x18642068d611fbe 0x1aac2948257062e 0x2aba01bc2750106) (w 0x95e21d801b00be 0x1cfa0b9c1730b41 0x29da18bc96113f6 0x195c3b48ded0432)) (q (w 0x103c37c8e3e881b 0x11d670e8eb30efa 0x11dc38e8e1f1541 0x17fc23a86dd12a6) (w 0x143c6e88f6904b6 0x1cec39b80830d56 0x8cc022847105be 0x20c355800f081a))))) (q (q (q (q (w 0x17fc435465f8a52 0x21ec76a8dd10e2f 0x257c3c68f690e7e 0x197c193800512a6) (w 0x20c355850f0762 0xec6119865b0cfe 0x21ec6e8825b0e2d 0x1e347b486dd0e7e)) (q (w 0x19fc04186ab0a1e 0x1a2c550465f800a 0xb6c41a8dbf0292 0x143c76a8305000a) (w 0x8cc32d865e8d17 0x20c355800f081a 0xec418282db0a52 0x93a32fc275006e))) (q (q (w 0x25f410382d300f2 0x20c3558afb14f2 0x154c0bc8fe68e2f 0xe1c12784111f1e) (w 0x220c10385d120d2 0xd7c8518e3316be 0x3a4099833512fa 0x76c3f38079105a)) (q (w 0x23a438b810d020a 0x197c4db89f90fba 0xec418282db000a 0xdc04186ab0a1e) (w 0x11400c867f04ea 0x95a1d8c2330cb6 0x1cac35186f1086e 0x5e437c907d1f1e)))) (q (q (q (w 0x24cc71286e102f6 0x23340ed83350286 0x14bc07f81090b6e 0xb8c3fa871d1542) (w 0x11dc43d84751262 0x17cc2ff886b062e 0x1e347b48dd11daa 0x25144a58939126a)) (q (w 0x1524119840d0762 0x20c355850f0a52 0x6433f8275006e 0x6632d8045001e) (w 0x2e5c35182911e15 0x9c437c86db1c5e 0xc1433f838f0dc2 0x17fc18b82e10f1a))) (q (q (w 0x374412d8f690be6 0x20c355850f0f1a 0x245c18280050cfe 0xb8e1dd8a2e84af) (w 0x17fc18b82db04ae 0x19fc01b86ab1ba2 0x96c3c68f690cb6 0x20c00c84710a1e)) (q (w 0xc5c16d82e284af 0x16fc2ff830885c7 0x1e34287891d05c6 0x143c12d878d1ed2) (w 0xf12171c27508e2 0x1b6c1708b971e12 0x1b841388ad10be6 0xb8c48b838f198e))))))) (w 0x894030805d046e 0x196c33f803704ae 0xc14287825b0f1a 0x618032))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(5,1573027),(6,163),(8,118211795648564),(9,50583239565331),(10,119860593524869),(12,571997517454814640255126921301),(13,119860593524871),(14,549710667369788644338594611334),(15,119860593524883),(16,702641815212294172),(24,515045625780947561594479673489),(27,1148541608158486613),(28,544751652366493385149285376148),(30,1040448625401323585),(31,633902378322665666335762530401),(42,67103352923392055109140628),(44,9076843046387410083975),(45,959353042293014580),(48,4685803662988587118344190470823991),(51,7305658333200229924999),(59,8560262138234951311495),(64,62870636635070971340005509),(65,66527433515093),(74,121510062096436),(82,68010194893611054587854996),(84,66498484090646673965162644),(86,436900846606229533),(97,382843356084346909),(99,2988665306904222900233),(103,9445881502405955821775),(104,314468808837270880602240155676),(105,63173790476683271033331764),(106,16711901399),(115,1270046982634954773),(116,10847144912743133528070),(119,5172623584951930333818784113606856),(120,1013427024684040328),(121,75566940623001156504969363),(123,127008962699471),(124,17047691390),(125,68010194893606654997430422),(140,118209647976595),(142,1108005919353659542),(151,959366237707739270),(152,65288635762671227406549020),(156,100062739447861),(159,100616589467780),(164,1324114371378864147),(167,117110270566547),(169,999917878961954963),(170,1040435979809603719),(171,1040450275608510599),(173,75264118741675602070536359),(175,262472306053458114634320543810),(177,8560194581488607092818),(179,17614299395583884019244364937715302404),(180,8302030245798761365556),(181,5030569956678113783770644405731476),(185,698236568946338024480699547666),(186,5719867316400044381368080398434316),(191,66196437058138960729112723),(195,84023517686049007905202226),(201,418865005472260125),(202,418870503634346005),(210,105015239254048),(213,9076798003793396162710),(214,7674638251220450508936),(225,14647097636781151133702),(241,140200686092433),(249,123706400710796),(251,32040223829836485148057604),(252,1324114368627269638),(253,118210050556051),(254,218259904036963),(255,125908377215139),(256,70126220901799928511668391),(257,8191286723264065568918),(258,1035942826683719814),(263,1315079681447600132),(264,1315106069726666756),(265,463918595878346759),(272,810742502202318980),(273,1026919682631049348),(277,32038674285319895036256262),(278,1751951388109856789),(282,8781695141208258961583),(284,18112881600841156542584303040191668268),(285,819750800968704134),(286,1035927981531660455),(287,17047003262),(288,1035927981128999046),(289,1035927981531652230),(292,69825297244231),(296,17614096561584327188257083269163991089),(297,38085074311363111413989420),(300,105565801316508),(301,69824827506767),(302,77379554463064067738771616),(304,38552277361872608571644550915801882760),(305,9408807865323961450646),(306,32945590051500394952376348),(307,102266259734690),(310,17114521813),(312,67074571878445),(314,1013420425197838421),(317,544985588530061384),(319,38387305905897049524961308),(320,1153052362061512877),(323,227808171048175156737998290976),(333,30239925592079),(335,8117540287063462060180),(338,631425288912419899384035377314),(339,860289795288826018),(343,609136625549358428175966994566),(344,3837386691972967055367),(345,119860593524904),(350,91880760588143072981032989),(351,837766848812695697),(353,1013428677844271297),(355,837766849014022289),(358,69825498669118),(371,9408654724793481052317),(372,118209647952019),(373,74357940935341591244529847),(376,311992929939422362203222278210),(394,1153045214564942032),(395,2474706541639984282934696663859250),(396,105014636109975),(406,70126220906298579530875015),(408,869275001425002550),(420,4462605538906839681176826002178188),(421,1130525566757953671),(440,869298644079460514),(441,869298643609600157),(442,851279847053607069),(443,15905554492),(448,140204444541144),(449,414377899324579860),(450,8301953676907440742550),(463,1148524020670759074),(465,15905841212),(467,1148541614467711169),(469,67102135271651103778979985),(470,1148522920622260386),(471,140200551743650),(473,1153052360450637933),(476,38387896273771601955930159),(486,80273342496835),(488,262474119257666047147497807878),(489,32039670540121858879045636),(490,981897982156128310),(491,887298196832829572),(492,896305396087570564),(493,950348591616016516),(494,124804368744580),(498,314470321507367581710836752428),(504,549700692219197857197966205078),(505,11953940565911115702276),(516,954875284611965060),(517,314465183056012789434508877878),(526,3837386691974577856580),(528,807170154911494033511581073480),(529,3763487111394867273767),(530,12027736550504854511622),(538,1031445275242733749),(540,8560329705974398378119),(541,963883583378350214),(542,1035941177416278150),(543,1035945575865442438),(545,11274731572),(552,436884902143983633),(554,8302007727800557510816),(556,247615816471723975772100722760),(566,1148555359436914878),(568,67),(571,15053020595190753755202),(573,923326993851793540),(575,141302345039998),(576,932334193106534532),(578,6107603004),(579,986377388634980484),(580,67076987822125),(581,1013431426489106595),(583,11953940565911451246596),(584,468425493705203782),(585,572014332448677958),(597,8302039254097393516596),(599,4685945929314257789010),(605,38387896246746154290192452),(606,490925348289396781),(608,17046683702),(609,38387453479846891496267846),(612,972895730502107281),(613,950370033166598281),(614,8080633258976881049740),(616,574474002033391393988452622470),(619,959379434062250141),(629,981897982155915292),(633,65289632116567778966773893),(640,609134509375722246812889915525),(652,1648386740299874350),(659,936835043887792261),(665,136349576364152),(667,999917328870719671),(668,7859123705255805616180),(671,990910679573102740),(675,9261364524272049627284),(685,8302025743298780012704),(686,1148553160883421371),(687,113260906021007),(689,999917878962077846),(691,1000293939048493144323469443104),(692,1148536666665328775),(713,136903761657928),(714,8302030241949530955840),(717,80273342496822),(718,52232909922324),(720,572007736318550042),(725,864776894657568821),(726,1099005318041018564),(727,127008023060627),(728,9002997515050206584980),(732,572010485097603104),(734,572010485097168925),(736,38387305941911552959955004),(738,436895898267099168),(742,436891499951816733),(745,140202699489376),(748,2150173130585465956269840052797468),(757,123160135106716),(760,1747456585514975276),(770,1103486374928408733),(771,67626274054214),(788,936841641964216462),(798,14462814842529937571886),(801,8043699249427126542388),(810,1121517267924459668),(812,15436906723),(817,15033172032),(824,32644834507272616415928373),(827,1062977070777794724),(830,131401304367238),(835,9445746397716005118112),(837,67959357412997606911368083509969592326),(838,292763115857379348),(841,68010268680581851062206621),(843,574473397349129672136303476904),(844,68010194893611054185111712),(845,67075914039325),(846,9002984003701568995476),(849,1071984270166769830),(851,1000293939048529192912972947509),(872,83017289097266),(874,65289853238753650522161189),(875,7248248891),(878,100067638599762),(880,572024230267854903),(881,12885778485),(882,9408947485158948487325),(883,906210194384796718875747663942),(887,1639370194458083372),(891,130307430383788),(895,13503588686185123004494),(896,391843405627465735),(903,936844940499099784),(905,1144045712428351662),(910,262470492295739760873408970758),(912,77380070940361938091606176),(914,1148555359436914881),(915,8486403079601895841820),(942,135255031472307),(961,67075913981981),(969,3837377671029682577413),(974,139654822838458),(975,9076843046387410395302),(976,15033172022),(981,1576329145255452749),(986,9150598491985956544632),(992,122060555919507),(997,1153061708313116862),(998,4462617919213926877172548737597584),(1006,47834460495901),(1009,1751936540138848260),(1010,617050328453922884),(1011,1769950938648330244),(1012,436899746289295377),(1013,1787965337157812228),(1014,414377898519330836),(1015,1751958533056086060),(1016,1823994134176776196),(1017,3318039),(1018,1842008532686258180),(1019,7748447747163028619411),(1021,31435871731116695655735312),(1022,3318025),(1023,74357940935341589365407891),(1024,3350797),(1026,3252501),(1027,3318037),(1028,3350805),(1030,30240126771220),(1031,1148544913472233662),(1032,12953485364),(1033,3350807),(1035,3318043),(1039,3318049),(1040,3350817),(1042,3219749),(1043,3252517),(1045,3350821),(1047,3252519),(1048,3285287),(1050,3350823),(1051,1769972931565568044),(1052,14352044320389790793794),(1053,1783483730447679532),(1054,14499618272979467206722),(1055,1819512527466643500),(1056,1842030525603495980),(1057,3910970979345934680080),(1058,2150185501824687082370019671310342),(1060,25995041347460474903633926),(1061,1153052359980818577),(1067,436895898602676297),(1069,3252549),(1070,32946918275626545650696196),(1073,3252551),(1074,3318087),(1076,14794766178158820032578),(1077,14942340130748496445506),(1078,14610298737421724516418),(1079,7248552027),(1080,92368775725188),(1081,224307217989731),(1082,262472305868950137102397882384),(1084,51683154108442),(1086,3318111),(1087,116561655931021),(1089,2028404388097684947838993942331398),(1090,80273342496875),(1091,1026900988382969956),(1092,454899300049502253),(1093,900800198816596040),(1094,954843394345042004),(1095,864771401797632064),(1096,1143994578694602878),(1102,963850593599782998),(1105,819735405523927094),(1106,1035908187637710950),(1107,1008886589873487968),(1108,10804756496),(1109,657604719426961424),(1114,59379802447925),(1115,69218973125751839574630450),(1121,7248289851),(1124,123709353918621),(1129,140203236532443),(1130,810728206269186100),(1135,8412417925680925843484),(1138,2576126014880626721619822005289032),(1141,9445854497301805670601),(1143,53332018872340),(1145,70126220897290828708601910),(1148,125908377215123),(1149,77379554490087315038904480),(1150,3837377668281373466660),(1152,77379554490088964776173728),(1153,1148536114761842854),(1155,633893310308999296356407574662),(1156,31133308234815862628343847),(1157,15101255878),(1159,9408947481311798935702),(1160,74356870735914802328141919),(1165,2150098844208105591415719610859524),(1173,1148537765438693544),(1179,8449581680390435315848),(1187,71335183677961896652873934),(1191,125907236135081),(1192,1117012568181407864),(1204,9408852909568585605265),(1212,572024227247915055),(1216,7674633757517434462344),(1218,9445804950009323200717),(1219,544751652366511396798814388364),(1220,1148541615004549255),(1222,117109263868038),(1224,1121514519011033236),(1226,9371972920119112179817),(1227,1117016417612955768),(1228,35737349365777),(1229,8412616117600708796470),(1230,8412670170691841892436),(1232,1116972980930379896),(1233,8302021209458690121872),(1234,98966516015165),(1241,123315119627687931564097602),(1246,1148541614803321039),(1249,1148554259388268664),(1256,28412966872730374338822148),(1262,1031448023216472260),(1267,1416245700833052628831042351110314079472173100),(1271,69825297096763),(1275,140203236565190),(1279,463922444504809545),(1280,463924093772251215),(1281,8523595838),(1282,51682885672982),(1283,445709195115306919975552450692),(1284,6778691661),(1285,1013428127551529110),(1286,936836693155217543),(1287,463922444504735766),(1288,1071984270166614182),(1289,1153061708313116883),(1290,67624126308374),(1291,1013432525396541492),(1292,51682885394454),(1293,34088551882774),(1294,9371810785588281720979),(1295,10134519862),(1296,9408839395470833500310),(1297,140202229817554),(1298,10134519894),(1299,1144045712428294318),(1300,73752444949314405024301189),(1301,16711680064),(1302,983104),(1303,11274813492),(1304,4685909891720541708343),(1305,495453140528439366),(1306,977380080823631924),(1307,990910679573217461),(1308,51682885673030),(1309,119308286689364),(1310,1153052362061488304),(1311,9445854497302006997205),(1312,983092),(1313,8449581680390569533588),(1314,119303454752840),(1315,468430991934496847),(1316,119303454769224),(1317,9445881521099733975233),(1318,3837377681477190885412),(1319,977386677893398592),(1320,73753182891143743537709225),(1321,12885426230),(1322,1581110),(1323,524342),(1324,1040449725517078678),(1325,135255031472338),(1326,574473998380395573308752715798),(1327,7933005284632488460420),(1328,9003024534998502449353),(1329,807168341448901064183173947460),(1330,999917878962102407),(1331,572024229194113079),(1332,8486529217774857560160),(1333,14610298739071461736514),(1334,33249297426088228964261943),(1335,10469965852),(1336,81919253839900),(1337,10469507100),(1338,999885439275024526),(1340,30240126828564),(1341,92368976642100),(1342,12080119860),(1343,524340),(1344,262470492037476332793191841836),(1345,7932955736241568268438),(1346,468429893160902701),(1347,8264789916149140955165),(1348,32989308690452),(1349,2069021206831636285093404989341700),(1350,105016045478050),(1351,1004420927826411592),(1352,12080037940),(1353,442420),(1354,10469425180),(1355,8560262140434176327816),(1356,876598),(1357,391858252457369607),(1358,810736450055700532),(1359,88521222914112),(1360,47834460618772),(1361,1031448024156020871),(1362,1148552610657673382),(1363,73752777022235678772707524),(1364,968371786755506323),(1365,46733808001044),(1366,140202833805520),(1368,118211795779765),(1369,7674777890298300465297),(1370,77379554463061318557016224),(1371,75566055071188231870718099),(1372,8523579452),(1373,1040445326731427912),(1374,292763116192899092),(1375,292764215905853460),(1376,67076719288349),(1377,32989040254996),(1378,7969952819276588228756),(1379,46734747344916),(1380,972888030498160785),(1381,98966181019700),(1382,16711606324),(1383,8302003217603390636168),(1385,69825162911797),(1386,628941247698974383220416757902),(1387,8560262140434176311432),(1388,4990042282019735149658621567631494),(1389,8560320698775009263749),(1390,8560262144832491298952),(1391,50581561843732),(1392,414377898989232148),(1393,70126220757660545743331415),(1394,9408852908468738433169),(1395,274854729019115366590001463342),(1396,887266306565939270),(1397,140204444410057),(1398,3959857188),(1399,122060220833975),(1400,292763116058705949),(1401,436900845800923153),(1402,1918587496001439842308),(1403,144296838723723621971026709771024144056324),(1404,9002970490152766570589),(1405,69215467676863259151343636),(1406,32989040255012),(1407,262473514794756239832910438404),(1408,454914145604223049),(1409,572010484829167686),(1410,436900847076106313),(1411,34088551882790),(1412,628940642424331266672850813070),(1413,81919790981188),(1414,57181383303245),(1415,66497856833787026402869393),(1416,8523409190731657134287),(1417,571992890495377446),(1418,436895898602479645),(1419,69822679752751),(1420,572010484694786101),(1421,68916151280405058473836608),(1422,9003056068993060806852),(1423,77380034150470326601253037),(1424,9445804950009255952588),(1425,9076811514592278274246),(1426,1148555905367113890),(1427,35737685065760),(1428,9076770979995400183955),(1429,972895730301067411),(1430,572010485164662857),(1431,114905475416096),(1432,8523710556),(1433,454914145604149268),(1434,69824693108765),(1435,9408839379524223475862),(1436,4464566976134219612168),(1437,9408879935014238273736),(1438,77379554490087313092378676),(1439,2555838656236901012812690897838146),(1440,8412616117598292582454),(1441,67076383940677),(1442,8117540287063797563573),(1443,2150175606767148711559750597574688),(1444,1026930671908069381),(1445,1013431426018943123),(1446,75566940623001156505264275),(1447,584377824726676274136057512110),(1448,314470321470415540720478142508),(1449,468430989786751023),(1450,59379802611732),(1451,7248511027),(1452,999908529421893767),(1453,486445941139210300),(1454,6174695484),(1455,50583239688252),(1456,1148538865957093533),(1457,990895282651799685),(1458,423386197420032007),(1459,314468810276252043934337310764),(1460,436900846605959197),(1461,14905446628856040898589),(1462,4990047236500343779694526687797298),(1463,50582702825532),(1464,1148553160883396798),(1465,3837386689776091471910),(1466,8560302678878136598664),(1467,47834460635158),(1468,6715317457704702353462),(1469,38387896237737305700835372),(1470,30240126844950),(1471,9002984002601855197205),(1472,7933050310181522538548),(1473,1040457422434017446),(1474,972894631594852533),(1475,47833453846550),(1476,572010485164728352),(1477,8117526762517664342163),(1478,62870636653085369849487502),(1479,69825498357789),(1480,1144031964371361887),(1481,7748434238013413949587),(1482,887284450118410310),(1484,972894630654484501),(1485,1040437078246555702),(1486,9445746394416664543327),(1487,9445746397715736682656),(1488,9445746394417134698656),(1489,8117553784115428565140),(1490,9445746394417134690464),(1491,77379554463061318959366301),(1492,9445746394416463216797),(1493,83016819294246),(1494,9076798003793396162695),(1495,954855490448695346),(1496,67076719550524),(1497,77379554476576516559077533),(1498,8006769723686796755077),(1499,17614238553307437315318011542511124512),(1500,2474701587461975524706185548251208),(1501,468430991934283783),(1502,9224227824150620029085),(1503,8117414171977224265876),(1504,463918595878494230),(1505,1044961021390258340),(1506,8191210148874247389319),(1507,463926292795432998),(1508,8191340761509778399374),(1509,1153061709118496990),(1510,64383048409795003325096029),(1511,62871706577752443885592712),(1512,127558852305022),(1513,8302021240249378193558),(1514,9408852906269715513494),(1515,1013406682913554568),(1516,62870636617056572025143429),(1518,71334740884036637108084869),(1519,70126220906302428157116551),(1520,9408852906269715611798),(1521,544992186539229222),(1522,8412616116501197168692),(1523,1148544911525945506),(1524,8523409190730717511816),(1525,680100174420942921),(1526,14905446628856040955950),(1527,46734747541533),(1528,73752998423698609201070285),(1529,954868684588482621),(1530,8523726910),(1531,8523409190730717003911),(1533,77380661402821425928437922),(1534,77380661402821421431185430),(1535,9445881510652762488994),(1536,77380661420849020724936866),(1537,382843355748802580),(1538,490942942623146004),(1539,47832917008403),(1540,17614218290707897049534109230584750124),(1541,990909030104334517),(1542,53332421550148),(1543,9408812373322977894601),(1544,3800421132488084480022),(1545,1117015317564457080),(1546,981897982156210240),(1547,7896161325635206823986),(1548,1144034165945630846),(1549,995351048691007561),(1550,1148524020469465248),(1551,876604),(1552,38085074315869460290191404),(1553,4462664967283387205360403575185556),(1555,53881573171255),(1556,972895730905170070),(1557,6174507067),(1558,6174498845),(1559,9408965508355497582782),(1560,1117010915222388856),(1561,69827176046639),(1562,123708548612265),(1563,9150548947440507879476),(1564,9408839382823362379933),(1565,262470492148165809933201719312),(1566,1040453574143418569),(1567,292764215503224854),(1568,549493036112338997),(1569,6174548027),(1570,8781505959233355653262),(1571,5704917069),(1572,4501496501875354517541),(1573,1004420927289540672),(1574,468430992672219143),(1575,3837386691975651647561),(1576,9445881511203122577584),(1577,486445941273698372),(1578,1513259508011958288),(1579,74357239914028594649227399),(1580,968378385771675814),(1581,8523702366),(1582,69825297129531),(1583,21103969156960153774326526741991374892),(1584,53331481591825),(1585,1071983720276877513),(1586,1148544913740849353),(1587,9076811514592278274183),(1588,572010484829118496),(1589,69823350923296),(1590,4021845122763840700453),(1591,9408961008055076266200),(1592,3837359659931050491912),(1593,108312969494662),(1594,3837377682025805750308),(1595,3837359656632179630088),(1597,990910679572619397),(1598,1040449725718405270),(1599,549493036112076819),(1600,9408879931166014644392),(1601,9408965512753543913662),(1602,9408947493956987895931),(1603,69826370871355),(1604,604182447060917304153515196564),(1605,932341890627543180),(1606,8043748802220925706402),(1607,454892702778163205),(1608,4415991295129868275898312370162379153788649478),(1609,269902968788186869195566759980),(1610,269902968788186869195566759997),(1611,125907840344228),(1612,6174761020),(1613,4685932398172464201781),(1614,571992890025566240),(1615,1044962122311065775),(1616,981902380337037398),(1617,55531511849020),(1618,69825297113135),(1619,21103644601263457654040081686669410348),(1620,1004420928631717972),(1621,35738087776288),(1622,9408947493957323702462),(1623,450409996355280968),(1624,74961370777932934717407352),(1625,1153061708313116865),(1626,468430992873914404),(1627,67076383973453),(1628,8781650092015966797966),(1629,105011884048467),(1630,70126220906306276918108296),(1631,1013431426489106600),(1632,1117012568382709880),(1633,604183655912936430039030988932),(1634,8265136754348713410696),(1635,69825297129527),(1636,609136625549358421578226147490),(1637,53332622417937),(1638,4949472509843348838667799039115412),(1639,1148554809681100897),(1640,633902378211985201893505482950),(1641,67076719386653),(1642,122408425186410819356295234),(1643,119688342092277903713206338),(1644,436900846203641888),(1645,65288635762671227406655549),(1646,1013430327178862800),(1647,571993587560425658023180025988),(1648,123709488177287),(1649,53332622876704),(1651,106115355779234),(1652,14647106643980540108804),(1654,35738288914461),(1655,67625804152854),(1656,574473094970082794893887996036),(1657,8560262142083443769477),(1658,574473094970082798742581878982),(1659,65289669010057028514799751),(1660,69823657410009289765077124),(1661,8523726942),(1662,633902378211985201891961487505),(1663,1148545463630962895),(1664,936844940499099788),(1665,140754602934447),(1666,6493974569610130817159),(1667,1842000837849948164),(1668,311992929939422362203423604802),(1670,468429893161033801),(1671,8523427195233286537380),(1672,1639370194458026028),(1673,123706333732892),(1674,3837386693624919089225),(1675,9002984002601856082053),(1679,463906499438460975),(1680,8523595823),(1681,279253416822349843),(1682,515041091276020755919761637440),(1683,140202833780893),(1684,35738289086496),(1685,7674638256168252850309),(1686,292766964148076561),(1687,1148538315999994054),(1688,88255422209552704338296836),(1689,9408947490108965724358),(1690,67077457584181),(1691,1076486768202145926),(1692,9445746393866841956512),(1693,262474119515960996575675080723),(1694,571992890495377430),(1695,1035950524204638342),(1696,980480551227323694692463820832),(1697,905315893877219460),(1698,11275526276),(1699,9261238420729274294334),(1701,572004986733994039),(1702,756691059463995524),(1703,549494686051049532),(1704,4990042280206309504225031604060308),(1705,968366288995926148),(1706,999917878962176183),(1707,7010550965915685666961),(1708,9150598491986426708088),(1709,75264118746180302954217619),(1710,756685011478978694),(1711,92369111359625),(1712,1035937876733272169),(1714,436895897461628957),(1715,62870636653085369849487496),(1716,92369514045574),(1717,1099008066954502308),(1718,75264745719241148195315785),(1719,463922444504834121),(1721,9076770979996407218326),(1722,423386197419933718),(1723,3837377684775725768740),(1724,9445795942809799827632),(1725,7563957791726800871560),(1726,57128128270896396512624776),(1727,53332421566496),(1728,50581897322528),(1729,9445746397715736633504),(1730,1153045214095024321),(1731,81917978796085),(1732,7969930299079227113605),(1733,981901280825409620),(1734,8781695141207319584934),(1735,9445746397715736690881),(1736,9408654726442077364369),(1737,46732935602205),(1738,137995219378205),(1739,8191210155471317213326),(1740,382841706145816605),(1741,9445854485756329459869),(1742,1153045214564942040),(1743,1153061707440578750),(1744,65287897829834795034271829),(1745,1153061707239112879),(1746,8302034753247350751389),(1747,86321663098964),(1748,1013430876733325493),(1749,9445746397716005183689),(1750,8117540287063193264261),(1751,9445881507353758081184),(1752,17114456257),(1753,9408884439714182586569),(1754,1153045214162182304),(1755,1031445275242807497),(1756,125909182521477),(1757,574473699433001609407595872390),(1758,53331481927712),(1759,123615875171906914477318165),(1760,8302034753247350743200),(1762,140203236565158),(1763,9076811514592278274198),(1764,436884902144081949),(1765,1121522216464916676),(1766,1153058410315030729),(1767,8302034751047790600349),(1768,70126220681077909386616914),(1769,119687567144360528807575596),(1770,140754602811582),(1771,292768064196575261),(1772,571992890495352854),(1773,1108004270018969747),(1774,9076770979996205965462),(1775,9408960992110882447510),(1776,1148554810553467081),(1777,571992890830938144),(1778,9002984002601856114836),(1779,1099008066954502340),(1780,1148555359436914863),(1781,1182071540035946371523825441805585645364953132),(1783,8560262140434175819909),(1784,1076417492459208774),(1785,1153061706366836926),(1786,2576128490155799620174094440783916),(1787,77380661308244735987212496),(1788,9003002018649833898131),(1789,972891882211803305),(1790,604186074354943536044875022504),(1791,1121530463137833176),(1792,8449622214436684669076),(1793,9408852906269715611783),(1794,9076798002144061571207),(1795,122105418783589787157012497),(1796,999917878962151559),(1797,75264118773201901591314632),(1798,92369446248509),(1799,1121530463204942039),(1800,8486403093895547002934),(1801,9445746394417000456352),(1802,9445746397716005191837),(1803,8523395679932774629508),(1804,572010484829003831),(1805,8302025743848468717728),(1807,15089819494550180372486),(1808,53332018757692),(1809,1013429776953188487),(1810,67103500285673813031698580),(1811,1116998272919339061),(1812,972863841108033671),(1813,8191322748762079862938),(1814,67076383744045),(1815,4095636594410358423596),(1816,50581092057133),(1817,70126146529278156947759125),(1818,391858251249369095),(1819,5192866378963167584043198968291488),(1820,105007723020320),(1821,14832099388),(1822,53332622712861),(1824,1031442526463664276),(1826,121502545199184),(1827,77077839584549018143350918),(1828,631423777755100336306609701014),(1829,69826371133527),(1830,53331682918429),(1831,53332153114644),(1832,9445746396616225054880),(1833,1040450275608510665),(1834,2211045119104011747347490360803356),(1836,140204444410066),(1837,10805313564),(1838,140202833797265),(1839,75566940623003356736667826),(1840,33539064520742),(1841,4990062093292194452270971035762856),(1842,4058752127208975425609),(1843,9445746397716005167305),(1844,54432000286740),(1845,1324087980348203017),(1846,1099005318040944749),(1847,1144032512986611838),(1848,311992929976338370547801489474),(1849,1148538315932745878),(1850,495452590638293065),(1851,47832447107091),(1852,67075914219597),(1853,1918587497101152796676),(1854,11275608092),(1855,232759024658543935502294417429),(1856,53331213131793),(1857,3136216737647807332357),(1858,981897982155816976),(1859,215421516141055859897210675204),(1860,9408852905719624155286),(1861,9445746397714998100125),(1862,67076383842349),(1863,10256777048639016419346),(1864,999917878961578119),(1865,1040455223477985427),(1866,1499188),(1868,1112516666678870180),(1869,30830486416546749686530052),(1870,2576128491667288936085707345477676),(1871,4464566973385440542788),(1872,5151984607508616071993987365961800),(1873,119311306784854),(1874,1204384537726240838788763832915610642992709676),(1875,30830043577577798159613956),(1876,8486529194685113376822),(1878,17614360195764928077432756408097587204),(1879,609136625549358428175966994583),(1882,17046683712),(1883,1071984268623061157),(1884,247607957346947703477347958790),(1885,1008926177124515936),(1886,9408848375174713344096),(1887,3837359664329499680836),(1888,572013781216305199),(1889,66801121450496542247518344),(1890,604180029024783608161655898245),(1891,139648111247486),(1892,9445746396616157954241),(1893,8744747577974843482260),(1894,74958714018885524955668545),(1895,8191327264454791561351),(1896,2576128491062752248309297376059445),(1897,31435871780652443064893447),(1898,572004986935435337),(1899,25389656068923176257732614),(1901,5704687645),(1902,119687567288493311217205314),(1904,414377898989232157),(1905,46733271146525),(1906,2039860),(1907,1031445275242733716),(1908,120960574890117),(1909,468430992672546863),(1910,680100174420918345),(1911,262471398990104467996261335084),(1912,9408852910117267865652),(1913,9076870068535266394247),(1914,98967388422196),(1915,609138439122582330599483760816),(1917,311992928795593608199726792726),(1918,4685936917166730846270),(1919,995412629462950021),(1920,59927746158624),(1921,14905446626656480772140),(1923,51682885427219),(1926,534850247008262334054359171206),(1927,35737819324436),(1928,32946955245681382145564691),(1930,123709488275639),(1931,32947139744644019507281964),(1932,17614137148688570892724093505833017390),(1934,14905446628856175190060),(1935,1148545463832297670),(1936,7248502869),(1937,391858252255666183),(1938,262474118187664802384907116550),(1939,122060287959238),(1940,7248248883),(1942,1035941177416278183),(1943,105007051874326),(1944,9150598490336890814584),(1946,8523710524),(1948,2576140873485902440565880637571116),(1949,572010485164728400),(1950,50583374045252),(1951,463922444504735795),(1952,1035941177416278159),(1953,454910297112125460),(1954,391858251249393671),(1955,572024229798355023),(1956,8302025743299115614368),(1957,1002768005627685544232784904196),(1958,6107603012),(1959,572013783632502857),(1960,76775939671074799834636341),(1961,105007722962976),(1962,15089936610131060293671),(1963,1121520017173192864),(1964,7248240693),(1965,14647012043646870560774),(1967,3837377684225433083974),(1968,32040297616812779986280454),(1969,14905541226988472623148),(1970,292768064666312721),(1971,468426593351049284),(1972,67076048461901),(1973,68010268667072701447536797),(1975,631416522281496055744790970503),(1976,9445881507354093748381),(1977,981897982156111924),(1978,972863841108107399),(1979,1837528578062385196),(1981,50581561843748),(1983,67623992074276),(1984,4021845122213212553269),(1985,73752555643291296035217556),(1986,8560271153680745021573),(1989,3837359656632313847816),(1990,1747451633954234372),(1991,102266461036706),(1992,123705863176220),(1993,105563250786368),(1994,9445854485756463677600),(1996,954875284611965063),(1997,571992890495205405),(1998,963883583378350223),(2001,837764099563708551),(2002,9408884439714115485872),(2003,382838957366747165),(2004,981897982156275784),(2007,1013432525530955944),(2008,1148540514352070824),(2009,2576128490155799620174094575067180),(2010,2150158270771006118239079124811820),(2011,3579091739246523310141),(2012,1130507972356915350),(2013,8191340761509778399382),(2014,4685909879624235933725),(2016,7969714098256210960517),(2017,6715425576530815139861),(2018,7379508363184359145493),(2019,8486204891529061244949),(2021,1035953269896061033),(2022,1026930677478531177),(2023,954878033323925636),(2024,53332018831392),(2025,9224371956933029675195),(2026,9371981942711529709673),(2030,1035937873579024485),(2031,1035953272043544681),(2033,8302025743848468381841),(2036,66498779238544706290983045),(2037,8191286718314249896081),(2039,1031444175731146949),(2040,51683154124822),(2041,14315051718961883398148),(2042,3099179116718851145732),(2044,7674566190327542120583),(2045,1076480171736342663),(2046,73752444949314398044528692),(2050,8560262141533687955592),(2051,65894242622850078675615876),(2052,122106193731488467680346156),(2053,604181237950562666751932416148),(2054,73752592523262044281241748),(2055,860240859504279581),(2056,123314344747336098625716290),(2057,8560248631284561641617),(2059,1031441426750709908),(2061,105009199374355),(2062,17046528094),(2063,2150187986168168849249794175631432),(2064,990909029500354717),(2065,88859885128365020432375862),(2069,802216581217963559589350285382),(2070,118780872779649556926545964),(2071,1182081069604079713180101155827970467391127618),(2072,7969714102104635801733),(2073,9003056068993060839629),(2074,8486529200182671515712),(2075,8412616123098266935360),(2076,8486403099393105141824),(2077,65894242622850079749456006),(2078,9371981927318366920809),(2079,8486403092796035375156),(2080,572024229798092847),(2081,123706333732928),(2082,140202431127709),(2083,1182079706313987707294388824990926874981056516),(2084,119860794826885),(2085,609138438975003871660595593416),(2086,968372886065676340),(2088,3099179117818564100100),(2089,1144014372185055295),(2090,69825297080375),(2091,17614340000019892293845105676510470190),(2092,1008927826794610843),(2093,36059609722020470617676920475280834696),(2094,1040449725517078711),(2095,9408852905719624179910),(2096,77076990962261284754079877),(2097,1103503968993730758),(2098,1013431426018992285),(2099,76775349870719781553152165),(2100,262471398731841019023376564228),(2101,8302021240249244057760),(2102,32040223829836485148057621),(2103,923334141617086609),(2104,609138438975003871658447847592),(2105,486445391383535689),(2107,9076811512392852299977),(2108,3984965150914137202761),(2109,88255274455431388474875908),(2110,1013429776953016372),(2112,9445746396616157929665),(2114,9408884439714182652111),(2115,2576128491667288936085707815362606),(2116,140203236565127),(2120,999917878962077875),(2121,1581108),(2122,8043721781721263382580),(2123,7896071221203576725568),(2124,131400163139671),(2125,127007083225174),(2127,7748474768760792842387),(2128,31435871780660140451684425),(2129,35737819324452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506320 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8de48e89290e39 0xf3c2df831705be 0x11433f8aa10a62 0x96c3c68f690cb6) (w 0x11da12bc4430a1e 0x1cfc2ff82f5183e 0x387c45088730dfe 0x184221825708e2)) (q (w 0x143c3c68f6904b6 0x6432d80450cfe 0xdc00c892f04ea 0xe1c64d8be48033) (w 0xc8c0aa8973063e 0x1864c78fcd0cfe 0x1a2c12bc32f17c9 0xc5c16c80611336))) (q (q (w 0x1acc4f2898f08ee 0x1e347b480450cfe 0x143c6e885ff04b6 0x26547e682330d56) (w 0x6413a8083006e 0xb7e70f825680c3 0x1faa171cfcd008a 0x2a845a4865d18fe)) (q (w 0x21b423b8b7705c6 0x26c44bf89ad07a2 0x374412d85ff00c2 0x2654119878d1ed2) (w 0x143c02280191f9a 0xdc13a80830d56 0x3b45bb40198cfe 0x18643683d10fd6)))) (q (q (q (w 0x4dc171c3271335 0xefc0e943099f9a 0x22e404980cb0192 0x222c08f8b630352) (w 0x2ddc026804b0f82 0x1cfc1a780610612 0x2d24332865d1e6a 0x16dc4d6867f1542)) (q (w 0x23942ea88d71036 0x26c441e887709d2 0x1e347b4897f04f6 0x12e287808304b6) (w 0xcd408786a712d5 0x4003897f1362 0x200c43589ad1f9a 0x12c4bf89b11072))) (q (q (w 0x23942ea88d703b6 0x3da433f8ea10be6 0x143c12d827b0f1a 0xdc00c8083132a) (w 0x12c16f862b04ea 0x17542f988d703b6 0x9ec4728ea108ee 0x19fc31589b112fe)) (q (w 0x1e347b48fcd0032 0x20c01b899504b6 0x1f02025c50f04ea 0x326297804d8b6e) (w 0x20c13a82571f99 0x2cc471686ee83a7 0x41470f90691132 0x17c212bc78d021a))))) (q (q (q (q (w 0x2cc43d487e304f2 0x1e342ea81090206 0x3da412b81d28207 0xdc4ca825b0f1a) (w 0x263c4f2850f04ea 0x426041804b0d66 0x2ddc18b80ed0e39 0x2a8429884450b7e)) (q (w 0x20c3598f690a1e 0x11dc2ff86fe81db 0x42407641d39142 0x12c35989e5131e) (w 0x26543c6850f04b6 0x9d401b867f0106 0x42454d82e28213 0x143c0418fcd0096))) (q (q (w 0x3e3c395404b84ea 0x136c060867d02f2 0x11240e881c1037a 0x1ba43778f01070e) (w 0x1e0c57d8e331f86 0x2a4c1978d351936 0x20c32d86ab14ae 0x20842f98b770266)) (q (w 0x257c41c889503a6 0x154c2ff878d1ed2 0x23cc0f0850f04b6 0x1aac2a4862b09a2) (w 0x195c00c82750106 0x34d2084c04b0cfe 0xc9413489170dde 0x327c44a88cb07e2)))) (q (q (q (w 0x24540f088390f06 0x42447689290886 0x1e3412d85ff1ed2 0x12c32b865b0d56) (w 0x17cc5bb81330106 0x2592084c50f0aa6 0x11c084892f09a2 0x152420b8a9b16ee)) (q (w 0x9d404186ab0a1e 0x12c32b8019006e 0x9a41f841098012 0x254c3778145193e) (w 0x396c17a8c411e6a 0x1cec44a88d7021e 0x20242ea85f31542 0x3a8457f83171072))) (q (q (w 0x96c7b481d308b2 0x23fc4db8caf0f1a 0x143c31581091362 0x9d401b80830d56) (w 0x12c32b865b0cfe 0x2600080070012 0x42649484d112bd 0x1e3455083cf01d9)) (q (w 0x220a076c50f04b6 0xb8e16d82df86be 0x21fc0e0855f1a1d 0x17cc21d8e5b130e) (w 0x7442a981330182 0xf1c258841101d2 0x2074535882d070e 0xb8c134826b0b6e)))))) (q (q (q (q (q (w 0x3ae429787eb0fce 0x3fc0868105040e 0x428c1af8e3311d2 0x252c76d82db15f6) (w 0x259419a897d065e 0x18ac4fc892f09a2 0x6433f86ab0a1e 0x11c400486570cb6)) (q (w 0x14a413a80370096 0x2352171c0830a92 0x8c01685f30192 0x23340a4810f198e) (w 0x95c41a880914fe 0x1b7407681d30206 0x143c12d8471065e 0x19fc182878d1ed2))) (q (q (w 0x13443840c98cb6 0x43c11b80230a5e 0x301c2f985ff1196 0x331c08182571012) (w 0x245c07681d3071e 0x196c33f80c91252 0x3da4287825b08e2 0x95c549404d8f1a)) (q (w 0x1524026810901da 0x195c32d867f0d56 0x143c12d808308e2 0x24c2026c78d1ed2) (w 0x95c22184d10656 0x1aac2a4810901da 0x11c432b865b0cfe 0x3da4287825b0106)))) (q (q (q (w 0x24064804d0f1a 0xb8c13a80190096 0x3b412b8a7e8193 0x1341dd80c91252) (w 0xb8c3c6825b1ed2 0x196c00c867f0a1e 0x9d402584710012 0x8c3e0888a809b)) (q (w 0x17542f9806111ae 0x239480f83170b6e 0x32bc3c6825b1ed2 0x11c402689b1136e) (w 0xdc28780830012 0x196c00c867f04ea 0x26cc0e940098096 0x12e197903e8033))) (q (q (w 0x646b08a9b0d16 0x27b43c68f691326 0x2481e850f04b6 0x9d401b80830d62) (w 0x641938e108033 0x2404182751ac2 0x241938d608033 0xbf2026c2750106)) (q (w 0x96c16d8dbf1da2 0x254c02580618a1e 0x32bc4728477009a 0x96c00c89b112fe) (w 0x40f47ee878d1ed2 0x9d401b80091ac2 0x2bf2004c0830a1e 0x661b48f3504ee))))) (q (q (q (q (w 0xde3c785990f51 0x261c0d482830085 0x25ba025c49f093a 0x1364bd896d0012) (w 0x2d4415084b71c5d 0x3265018cfb0c66 0x3b60a0814b114d 0x40e19f833d061d)) (q (w 0x3ea2084c5dd1c29 0x37e20e9c5db0bc2 0x3f3c73142378236 0x1dec34f821f0432) (w 0x1adc6f38d6b0cae 0x1b1470742578ed2 0xbd63428a8a85c7 0xc2630988fb1741))) (q (q (w 0x2ae2124c4b90491 0x33ea18bc18f0322 0x1a5218fc4b7096a 0x112a191c2990542) (w 0x3eea195c44d091e 0xefe30f83b183aa 0x19321e7c60d1201 0x127c32640cf819e)) (q (w 0x21c81843d18c92 0x117c2518cf487e3 0x10de55a8b74881b 0x323221dc5e31b59) (w 0x17742da44458d26 0x15f4264447582f6 0x108c42b8d3a893b 0x39dc6038b770d0a)))) (q (q (q (w 0x108e041850f026a 0x99a264cd1f208d 0x1c0c01f44d1813e 0x187c3e4403f8fa2) (w 0x11c38044e98f2e 0x19763eb8c508be3 0x18742b585371d5d 0x195c29bc5210ef6)) (q (w 0x14742ed8da88cbf 0x131620884c48d0b 0x14c428885130e39 0x148c5f0468b8a6a) (w 0x314a353c5790282 0x126c1e946dd8d5a 0xf4e1f385351e86 0x1c062df85d110e9))) (q (q (w 0x11dc6fa88131d1d 0x1c5e39e85110a26 0x336a38ec7eb1a81 0x28d40488ee91596) (w 0x204e49c893b0786 0x38455980a11ee5 0x22bc047850703ae 0xd8c1e382b70576)) (q (w 0x24e44a288131e3a 0x30e44998a91119a 0x18bc2fc886b208a 0x24d44a288f10be6) (w 0x172c2dd85b71226 0x4449e85cf119a 0x2b2c09848139276 0x24ec2db85cf1dd2))))))) (q (q (q (q (q (q (w 0x37ea410c9130122 0x411456583fd2092 0x24449d88cd0262 0x18ec25a82388263) (w 0x1eb401b83c31b02 0xd940e58e3d078e 0x24d44a28c430262 0x2ab211cc8211226)) (q (w 0x8e449f48218a0a 0x8e649c8a351042 0xa3614684ad0ded 0x285a256c7df1b09) (w 0x9fa41acb3d08aa 0x168431a8ab90316 0x348243ac5fb0b76 0xea4407487b8bf6))) (q (q (w 0x22867aa88a0901f 0x19fc220903f1481 0x384c7788b3c9173 0x1f5473348f38faa) (w 0xf8c586844e91eb 0x23fe2088c7087c7 0x14fa480cb87061d 0xb44163490d8806)) (q (w 0xb4638d8644858f 0x24f238dc1db174d 0x1d8417149618c26 0x10bc0468f0c85c7) (w 0x37bc46a498f8ac6 0x148c265842f191a 0x23c42b285630356 0x11e424185e89327)))) (q (q (q (w 0x26ce2e38f3c9363 0x33624f2c1cb1c99 0x1bbc79049fb8bf2 0x3cd253bc89908ee) (w 0x9943d44a8b9e02 0x35aa132c78d1662 0x395479a4a918ece 0x30d41104aa19572)) (q (w 0x325c1fb8db920ce 0x15f44c742218d8e 0x2abe08f8fc0931f 0x18ea559c1cd19c5) (w 0x173c1b28ab5850e 0x23ce2c288f29597 0xa5e14982970d29 0x18ca568c323078a))) (q (q (w 0x14d257dc5cb196e 0xe343f74b0d831e 0x61e39e81869693 0x29f25b1c7491725) (w 0x4449e8b879c32 0x2e4e74a8931127e 0x994540818b10f1 0x280c31984b7072a)) (q (w 0x2bec663905519f6 0x9e449a89450c6a 0x1e345d885c71662 0x2c3225bce951262) (w 0x9946fa8fd1092e 0x24d44a2838f072a 0x2ec42e38b3104f2 0x17dc74a89310f1a))))) (q (q (q (q (w 0x22ba132c4b70bfa 0x1ca442582b708a2 0x1b4c53e83bb0fc2 0x2fd437c8b310dd2) (w 0x2e4c49d85c704ca 0x24fc77287af1226 0x25045048b5084cb 0x1ca436086c91286)) (q (w 0x1fa43f088af05aa 0x244c49a83bb1886 0x99449c893f0f5e 0x3b9459886e91276) (w 0x2cc413c8a7f0df2 0x2fd4008878d0f52 0x29f2132c93f059a 0x99474a8931071e))) (q (q (w 0x114627c909484cb 0x24fc13285c71275 0x24245b942658022 0x3a545c38930896f) (w 0x99649f8265127a 0xb540458451179d 0x3dcc31c81cd115e 0x24ec11c904509ba)) (q (w 0x9944a58913127e 0x18ca425c1d50962 0x212c51c85c70966 0x20444998e3d119a) (w 0x34ea425c93f0bf2 0x33a43fa85171782 0x22e45368c109213 0x22e674a8931082a)))) (q (q (q (w 0x1cdc4a084891e39 0x7e407490890626 0x30fc28c88b91286 0x212c132894b128a) (w 0x3a54498889f1066 0xc4e1f58e9e83f3 0x25048159089207d 0x23540fc85510626)) (q (w 0x11dc43589090046 0x172c41c885910da 0x212c2dd8945126a 0x252c40984410c5a) (w 0x3b944a485c704ca 0x7e649f8e951262 0x1134189c6b307e5 0x420b85f10892))) (q (q (w 0x1f0461c893303f2 0x23c42f9862d1026 0x252c4898e951262 0x23342e385b704ca) (w 0x172c41c88590b9e 0x24fc2dd8945126a 0x7e64258ee51292 0x38406f80a10c85)) (q (w 0xfae0ea82d50116 0x244c49c8a350261 0x22ba098c2651296 0x24fc26d84e707d6) (w 0x7e409886391226 0x24ec132894b208a 0x24fc2e788cd0b8e 0x105c2f8844c8263)))))) (q (q (q (q (q (w 0x11441f541f99212 0x22bc1f9d04507d7 0x4c419a8933039a 0x171c2e7893b119a) (w 0x9944a58913127e 0x252c1f989128263 0x17d456543f384ca 0xfcc46681cb1c7a)) (q (w 0x24fc49a87e9115e 0x33221f9c1311096 0x1dd44a786270aba 0xf7c59d86570e06) (w 0x14bc3558be5207e 0xfcc49d8c370a1e 0x23c422088111266 0x1524132894b1226))) (q (q (w 0xfce0988ee51292 0x3a1c228c1cb1595 0x34c231840f0aae 0x14c429783df005a) (w 0x24d411c850f04f6 0x9944a58e951262 0x212c49f8ee51292 0x24e436980910262)) (q (w 0x244c77a891307e6 0x3844c084d081a7 0xafc2e3863309b6 0x23c43128147166e) (w 0x244c04582651296 0x233455988af03d2 0x24f4008893b015a 0x244c77a893f01a6)))) (q (q (q (w 0x303461f8f188263 0x37ec4c983df0266 0x24d44a2857d0da6 0x9944a587771226) (w 0x12d426d8fd10be6 0x24c449d85c70c76 0x34c49e80111d2a 0x4c449f88111266)) (q (w 0x2cc5c0856a8473 0x9944a5877709a6 0x24f482681310be6 0x165c17840b381a6) (w 0x38405080b31ee6 0x7a416a86290102 0x24e427388af0116 0x18ec26d84b50472))) (q (q (w 0x251446685c71fa2 0x994489893f126a 0x24f4008893b0262 0x12d4565408181a6) (w 0x29fc1b280370c76 0x2042e48131126a 0x34c49e80111276 0x2546b34011927e)) (q (w 0x14841df8b61075e 0x22c16a83eb028e 0x7340e588af119a 0x440e288111266) (w 0x9944a580d3127a 0x46478893f1226 0x15e459e408191e6 0x24ec004893d0c22))))) (q (q (q (q (w 0x1f5477289490102 0x20600881e10022 0x24c204ac1e10021 0x2044a58e951bc6) (w 0x14e40b740b3934a 0x191c7b981b5013a 0x442c2816920d6 0x24ea069c0b70162)) (q (w 0x22c31480d30d36 0x71c457850903e6 0x443c689a50166 0x2ce46680811296) (w 0x66446a808502dd 0x51c1f5801d02ee 0x12ac2ee8f731c12 0x34e05980110bca))) (q (q (w 0x14840a38d4708e9 0x44309864720fa 0x252c74a8931071e 0x34e05980d30102) (w 0x14147b58ac5142d 0x24f40048a711276 0x44772894901a6 0x308a098c0b30312)) (q (w 0x1f3428e84cd0512 0x17cc323850920fa 0x178c46481311406 0x24f4004893b14e2) (w 0x24c41c7801101a6 0x2524040894b1d2a 0x25405981891dca 0x2449e40819266)))) (q (q (q (w 0x25242c285791276 0xcea04ac0111dca 0x3b9474a80950102 0x1f7c04a88348103) (w 0x18ac04083bb153a 0x244b040b38022 0x25459e80b31276 0x2a7477289490fbe)) (q (w 0x4431580810776 0xcec04290308023 0x1112040c1471c2e 0x80c21e40958aea) (w 0x2ce2bc8ecf028e 0x2e7a069c4d31e81 0x185434341318c2a 0x6661b8801082d3))) (q (q (w 0x32820f9c4951685 0x6a101c60b0c2a 0xd1211ccc6718ae 0x9963ca82e10726) (w 0xa260b7808b0675 0x444603838d1ba5 0x8444148827100e 0x2d944e842bf8056)) (q (w 0xcee2ef8ba285c3 0x75c0cd8d5706e5 0x1d9c5f88c148337 0xfae2f0890c868b) (w 0xfce2fd825b203d 0x20640e784e50ddd 0x111642087ef1132 0x30aa23ac60d08e9)))))))) (q (q (q (q (q (q (q (w 0xac4e8449586ae 0x134624b885c8957 0x38c47bd87ad0cd2 0x2b7c39a810d0a5e) (w 0x139616d85c71762 0x14d4017866910b9 0x3ab228cca7916aa 0xb6c50d83110532)) (q (w 0x1ddc30d81aa8a73 0xa7e2f0829e8c53 0xd32321c58f0252 0x19a613383a9164a) (w 0x13560de84d50371 0x33ca18ec31d0021 0x271a343c6bf085a 0x23623cac9d50012))) (q (q (w 0x362a408c8db0012 0xa7a409cca10012 0x244df429f8b02 0xbb40bf4819939a) (w 0xbb6427839682ff 0x3cd41cbc2770601 0xdcc5df482786d2 0xb160ec82c519ce)) (q (w 0xd6443a8afb0191 0x173c3c68ab906da 0x171c2e788d88193 0x20d6646856a9067) (w 0x3ce2019c0330901 0x20dc176484b8b96 0xbb62fd887b1406 0x70242cce1b07a9)))) (q (q (q (w 0x1ffc00f406380c6 0x217630f8fba8fff 0x34d2202c4050029 0x76c4c348af8e6e) (w 0x211602288449173 0xbf2466c3631081 0x140432348af915e 0x52280c61302b2)) (q (w 0x10da46ac5e50bba 0xce448a44378a0a 0x136c79d48f18652 0x244e20889e691e7) (w 0x14474d493196f6 0x1c1421986a280a3 0x24ce0ed81be8e0b 0x2b2a49ad0590341))) (q (q (w 0x1cc1ed4939806e 0x35f249dc16f155e 0x3fc249ec987016e 0x3bfc486493f8bea) (w 0x105c2ac490d802a 0x5240884941826e 0xa4e14990569287 0x3c7409b802b0fe1)) (q (w 0x39dc17d82fd1112 0xc140028b070622 0x13c424494585b6 0x34f458982ff1093) (w 0xc324a4c2db071e 0x212616d830f1092 0x7f470f8a6b0d15 0xc140028c4110e6))))) (q (q (q (q (w 0x252e27f8c1490e7 0x23ee2c888fb1f29 0x248a4a7c35f1dc9 0x2a1475249618672) (w 0x192427f8fae9303 0x29bc0f68d9b1ca2 0x247c55c85d50b6e 0x1f6c1c08a3f01f2)) (q (w 0x1dbc3c0835f0d7a 0x264e19c89610b22 0x264c00887651bfd 0xce448b89610b22) (w 0x51c6144961866e 0xcde19b8a2a9327 0xeba4d2c51d1f05 0x7745064a178502))) (q (q (w 0x5c60b88196941b 0x65e2878bef1dc9 0x333a515c05917bd 0xce4490461f8c3e) (w 0xe3c01f80f8946b 0xcdc4b088f1070e 0x48c4654a6d8d7a 0xccc694801094df)) (q (w 0x362a538c33714da 0x187c3138cfd0a06 0xeec005876f1176 0x1f4435e8337039a) (w 0x187e3818961199e 0x171c31984db142d 0xfc38185f30c3e 0xeec00587d1199e)))) (q (q (q (w 0xcdc35e8a7112c2 0x171c48f403f8b16 0xfc07c861f9572 0xd7c4b083390b16) (w 0x386407c8381066e 0x28d419b896111e2 0x38ec0d1403f9dca 0x37423d81b10226)) (q (w 0x140c0508cf9141a 0x3540a382b3155e 0x22b446587050afe 0xeec0058b13044a) (w 0x7146e486bd007e 0xf0415b83c3039a 0xccc008835f12c2 0x23c419c833714da))) (q (q (w 0xfc2bf83808017 0xfc00580f8807f 0xfe3ac8cc28017 0x3e648e83e7123d) (w 0x6fa0d8c5b71e75 0xb9a19bc0b5076e 0xe0619b81a1013e 0x1af646a8b4b07b1)) (q (w 0x13ec2778e232075 0x10c402c84648e0b 0x1dbe00a900680b3 0x2ae446ace0d122d) (w 0x25862868b1091e3 0x1dba50bc4bf02bd 0xbbc3ff476f8036 0x1ffe30e8eba85df)))))) (q (q (q (q (q (w 0x37d251ac5cb1a9d 0xd7c6f14a6d87c2 0xda425e87a694e3 0x2ae40c882fc897b) (w 0x29f61b282db1f36 0x2d6c17e852d0f59 0x95437b8d78950b 0x33d45908a270552)) (q (w 0x7b42f742a98a0a 0x120c23c86450c9a 0x289e2f182368def 0x2a7629181510ac9) (w 0x2b2e4918c6f125d 0x2c8a586c3891691 0x18340844b118ee2 0x3e5427a82b28213))) (q (q (w 0x42451c85f311f6 0x2c49384150b22 0x42084c7db03da 0x42419988cb17de) (w 0xff46dd43338a1e 0x23ee30482b28b23 0x2c8e290861d1fa5 0x2cf63c083bb1459)) (q (w 0xaca5a1cba50565 0x410c1e784551b6a 0x2d6421f4b498776 0x2d2e2f98cb2887f) (w 0x425acc625125d 0x1d0c3b587c91e5e 0xe1c50a87a896c3 0x32242a085a70f92)))) (q (q (q (w 0x624315836b131a 0x15940998b611c0a 0x28562e787770a36 0x32242a085a71495) (w 0x2d8450a8011025e 0x4cc70281890c56 0x1f5c28d87770aca 0x21b2097c92f16b2)) (q (w 0x38d43f58eb90dd6 0x1cd43c78101020e 0x38c43d48ac30f5a 0x28022d3c2db06d6) (w 0xdac2d387a90e6a 0x3f2c65a4a158b9e 0x19a4103821d124a 0x285400883710606))) (q (q (w 0x32242a185b107be 0x1f24493874f0ea2 0x24643eb8bcb1b46 0x62431588ed1252) (w 0xdc607f8b3d125a 0xdc43aa87971911 0xea40c4862b01fe 0xdc4406909286e3)) (q (w 0x1d043a18c8286e3 0x181a1b8c3a906e2 0xdac2d387a90966 0x17cc31990930c0f) (w 0x173c097892106e2 0x4be49789291232 0x247c1b8cedb2125 0x2854849412f825e))))) (q (q (q (q (w 0x29fa334c9291232 0x1c0c5a586330c0e 0x24643eb8669124e 0x24842e783bb1252) (w 0x4bc1b8891f0ae6 0x23b4372412f925e 0x2b121b8c7771196 0x18941b846698246)) (q (w 0x1d3e5e6801086e3 0xdc6497812f06e1 0x36c415983f52041 0x1ea450ac5b7208a) (w 0x106c07441038206 0x213c429883d1062 0x1cd457d81030732 0x155448f80530532))) (q (q (w 0x24fc2ac8d751432 0xeec4948919140a 0x4bc46583711242 0x5dc26a4103925e) (w 0xfc403d82b310e2 0x48c2c4816f158a 0x59c3568e9a89ab 0x18cc0168c470966)) (q (w 0x20c4d98e4f1472 0x217426a891f0b8e 0x24a448c8133026e 0xc3a0b3cf070882) (w 0x24b40b38a190206 0x24840ec83a9167a 0x4bc465892f06e2 0x59e50d90928207)))) (q (q (q (w 0x3da43d2866508b1 0xbd418846658a1e 0x2ddc01686650e6e 0x20c4d98e4f0846) (w 0x123449542f58b8e 0xe64427883d0847 0x1cdc3c883110532 0x247c82281670776)) (q (w 0x40c2fc85f505ea 0x24a459e892d0882 0x24bc1b889211232 0x3072332c12f1196) (w 0xb6c00882e7059e 0x308414882990622 0x1ea43d2834f04f2 0xbd448f8665142a))) (q (q (w 0x23b4494891902ce 0x76459e892d0776 0x110409788cb125e 0x248408185f50bf2) (w 0x108c76e416786e2 0x26cc727802d19d2 0x4cc42e84d5123e 0x24a448c810302ce)) (q (w 0xdc449081d90752 0x40e09788cb125e 0xdcc5de8ce71839 0x1b94681874b0ea2) (w 0xea447685f30fae 0x4bc465892f03b2 0x1eb438583b282cf 0x78c16b834f06e6))))))) (q (q (q (q (q (q (w 0x136c27388ad0fae 0x232c47681670c66 0x40c48e892f025e 0x78e25582fa82cf) (w 0xde400882db1586 0x48c16242cf869e 0x76447682cf183a 0x24844658941123e)) (q (w 0x16dc081891d06e2 0x24bc09781670b8e 0x7e41898448858b 0x216c00085f1082e) (w 0x99c05482b283f3 0x2cdc05c80bb06e6 0x8c4388d450382 0x48c3e081f91212))) (q (q (w 0x17e43168edd08ee 0x247c82282c50be6 0x16dc2dd85c70b96 0x764081891d02ce) (w 0x232c1b889210752 0x23b44948919025e 0x2a64978b3d125a 0x3ec205cc3251229)) (q (w 0x189c7f541038c4e 0x1d0c3aa8542825f 0x2a60548a5482cf 0x19343278615197d) (w 0x14a40548a3a83f3 0xacc3058648858b 0x384c0fc84f5197e 0x1f641628b48859f)))) (q (q (q (w 0xb1649780a91246 0x234c5d682051a5d 0xe9c5d284ff0566 0x18443bb857903ea) (w 0xb1448f80091242 0x248c3ec8b3d125a 0x247a162c92f0152 0x16040fc42d78012)) (q (w 0x246d7892083f3 0x410c28281f9123e 0x2a449187d9058a 0x2cf449683bb125e) (w 0x247c2c08b488153 0x24b43ef892104ea 0x33ca0fcc4ad167a 0x4cc6a28559081e))) (q (q (w 0x232c0e488ac84eb 0x9d40e084d5016e 0xb160e285890906 0x156449f868115cd) (w 0x18d42e788ca8627 0x4cc0ef82c509aa 0x280c57d83870626 0x247c3c68e4b10f6)) (q (w 0x12c424189291232 0x1ebc5c886ab09e2 0x7e449180a91242 0x3da413d88e4858b) (w 0x143c189c5c70f1a 0x110449082c506e3 0x2cf449681f91246 0x354a162c4b10152))))) (q (q (q (q (w 0x109c704856319e6 0x1aac27882c50afa 0x232a1bcc623058b 0x23426a88ad1996) (w 0x280c2338275070e 0x77c054891f0b12 0x133c1bc892106e2 0x110435582c50be6)) (q (w 0x2cf449681f91246 0x13c425884830152 0x109c2be899284eb 0x24b40418921058b) (w 0x264a13ac275167a 0x14546204371884e 0x2a04176865310ea 0x2cc457d86ed1c5e))) (q (q (w 0x27bc43d8e4b0f1a 0x2e3c22242ed9572 0x18d443d89ef05da 0x2ae459882791e76) (w 0xbb4064827e85db 0x232c6a284d484ff 0x9fc2db85cf1dd2 0x24845c88a03070e)) (q (w 0x247c2c481df06e2 0xeec494891904ea 0x2a40fc89230f5e 0x36320efc4b10906) (w 0x280c05442758d7e 0x23bc0c580e684ff 0x2a0440b851110f2 0x18d44f78279107e)))) (q (q (q (w 0x171c5988bb115f6 0x24a448c827f0f66 0x1bf437d81f91246 0xcfc5a840e78152) (w 0x29fa0c5ce790e7e 0xeec48c8b5106ae 0x1ec45d882790bee 0x9fe05485c71662)) (q (w 0x38ac0de86d11229 0x9fc24682b302f6 0x76405487b70be6 0x2d3c2be805484ff) (w 0x14d40bd86c701fe 0x28240f982b3124a 0x2cc437481df091a 0x2a40fc89230b8e))) (q (q (w 0xc3c38b813303b2 0xe741d2891519ce 0x23b4494827f0742 0x1bec33f854903be) (w 0x62c39e87b70be6 0x2ec42e38b3104f2 0x39c2fb87b10d12 0x246405481f91246)) (q (w 0x24543f9818680ab 0x2ebc616831d107e 0x62c39e80551196 0x171c5988bb104f2) (w 0x152429489291232 0x7e449185f70dfa 0x2a407387b10f6e 0x2c1c53f40558d12)))))) (q (q (q (q (q (w 0x1540c3c0b90776 0x15605480e70f6e 0xdbc5018cd51099 0x4cc52c40d181a2) (w 0x398406882db0622 0x1d641dd89291232 0x1dec21686bf0d3e 0x2ec40c48275044a)) (q (w 0x2cc43768a090f1a 0x2a40fc89230b8e 0x1544938c63124a 0x417448a40d18df2) (w 0x1be434f875901a2 0x249c3bd842d0d7e 0x136c10040d180aa 0x17240c387b70c66))) (q (q (w 0x1d6411280d11196 0x10b43bd869f04ea 0x1be402a89270d7e 0x15605481f91246) (w 0x248c0548b8f2125 0x6f2068c8cb03f2 0x51c1f88a651a9a 0x2fd42f983870afa)) (q (w 0x15406881d919f6 0x92418940558152 0x24840418b030a1e 0x7e4491844100aa) (w 0x1560548b3d125a 0x21ec57d89ef1501 0x24a448c89211722 0x1e943d482790f5e)))) (q (q (q (w 0x102a068c0a90f1a 0xaca073ca031bea 0x76419d876b1bca 0xd5c465801100b6) (w 0x194c2108b5106b2 0x30f453289271f96 0x196c43080e70be6 0x24a448c8c93107a)) (q (w 0x2a459e892d0882 0x152413c834f03be 0x15448f856f0a36 0x29944c68e4080b7) (w 0x2bec37585f3124a 0x247c068856f00b6 0x248c3d287a900aa 0x16e054878d03f2))) (q (q (w 0x31540e484d71195 0xa841fa883710ee 0x33ec31a863313de 0x165c2fb82cd0566) (w 0x247c0ef84411252 0x1e943d4827900aa 0x2a43c681f91246 0xc7c2fe863281a3)) (q (w 0x7e449180d100b6 0x3f4438405b8152 0x1d1c3a4807b02f6 0xfd4805816f0566) (w 0x3ba481081231a8a 0x2aa068c8ed0b12 0x76419d84cd06f6 0x76406840ab88fa))))) (q (q (q (q (w 0x16c2db85cf1196 0x247c0ef81f91246 0x3dc7e6405b80aa 0xa5c5b541879ac2) (w 0x24820c5cdc9078a 0x2cc20e4c91f0106 0x171c2498bb1192a 0x77e2fe85f70f1a)) (q (w 0x7e67f48b8b10e1 0x38213fca8b1ec5 0xdc14342978a06 0x62e3db818a850f) (w 0xbb6493800b1259 0xc4e1af8f7f1a69 0x16342c082d71259 0x311c5008c3a85af))) (q (q (w 0x16c13d8917039a 0x143c22089291232 0xc742c9892c863b 0xcfe16b89230882) (w 0xb407284b300a1 0x26cc47785530aaa 0x162448f833f0a1e 0x14622082d71246)) (q (w 0x71c6358f011d39 0xcfe24d86010bb2 0x71c7808913194d 0x414c0a283b11196) (w 0xcfc5018c5d070e 0x34d44bc8ab90936 0x1a143c6801106be 0x22b448b892f0b2e)))) (q (q (q (w 0x1f7c3ea82b3123a 0x192427f85050a12 0x28ec49489190c8e 0x248c0f08cbf0a52) (w 0x28dc25e801086df 0x92439e850d13ce 0x408a1bcc78d1daa 0xdee41e8ae7105a)) (q (w 0xc8413484a71171 0x232c71788c90246 0xdec28a85c313fe 0xc8624689291232) (w 0x3cd451b806919b5 0xc7c1bc850d089a 0xde62948ed50492 0x2ae474689ff16cd))) (q (q (w 0xde41bd83210a2a 0x12343c689291232 0x245c1c58391071e 0x33ec0a28a0308aa) (w 0x2114492432183c2 0x4411080ff131a 0x190c14f803d11aa 0xe44190891d01a2)) (q (w 0x280c22a891720a6 0x1864306892f0566 0x24a448c836f0be6 0x78465f85291476) (w 0x10c47e5403d9246 0x4a403d8697152e 0x16241fa853f131a 0xfec34b42218d56))))))))) (q (q (q (q (q (q (q (q (w 0x2ca443843218b12 0xdbe28d8de51d8a 0xdbc29e80571d85 0x1ddc1598d7307ea) (w 0x34bc28d856f181e 0x235459a436f8ade 0x2921cec8cb06f3 0x23c2052c5730a36)) (q (w 0x2cc71b892f0792 0x178c0f0890b1446 0x146c30780a50b6e 0x10f448540a58ae6) (w 0x42052c98d014a 0x23541af80b3825a 0x344c324412d922e 0xb421d3c5b70baa))) (q (q (w 0xed46ea87cb197e 0x78416742d18c32 0xf2664582b28767 0x3882205c7471cb1) (w 0x1e24362892501f2 0x2cf448b835f0afe 0x102c772891f0ee2 0x382a205c7d115d6)) (q (w 0x1f442058dcd0c4a 0x102e3b884790016 0x97c64b879d1cbd 0xb64541815b1e5a) (w 0xe1c18082fd040e 0x24540ac8d730786 0x11f423c800b1586 0x245c205835f0ee2)))) (q (q (q (w 0x146c6f280ff167a 0x29ba0adc5710ec6 0x146c6f2815b0396 0x2cf448b87630ae2) (w 0x2cf448b835f0c3e 0x1b820adc40b125e 0x56c772440b96a2 0x10862c38ac482b7)) (q (w 0x108e1af85cf15bd 0x8dc222ce2910e1 0x232c09185e7121a 0x1d8c23e84790846) (w 0x11562c58b3d122e 0x11f423c890d0889 0x1d8c07f8de50a3e 0x107c79144458b16))) (q (q (w 0x232c2e781010e3a 0x946f2850d088a 0x2464034845501fe 0x2c493848d1252) (w 0x245220fc58b0ec6 0x3b743f583290426 0x249c49489190c6a 0x173c08081070016)) (q (w 0x2494357844a820f 0x24741ef8401082a 0x10862f384210a7e 0x379428681071196) (w 0x2c493848d01fe 0x41e20f858b0ec6 0x108c46581230841 0x2cf448b841f020e))))) (q (q (q (q (w 0x24842c5800b124e 0x8dc6a2893a820f 0x48c2f3890d1bca 0x72c0e688cb115a) (w 0x3b942c58107038a 0x2cf448b88ed0ec6 0x41e0ad847d08f2 0x1fc02581ad155d)) (q (w 0x261c0bb827d10e2 0x3dd405081a30352 0x10c1038f7a8097 0x27fa20fc0a100fe) (w 0x245410981c31dba 0x35145648329123a 0x246402584a3083e 0x123400589271252))) (q (q (w 0x72c46581c50a1e 0x2b7c17981cd115a 0x171c59e891706be 0x41c48f815b1242) (w 0x24943c38e328097 0x2b7c2878e211602 0x2cf448b85c706be 0x2484083891f083f)) (q (w 0x12e025859302b6 0x290220fc41f0b25 0x70a025c7810096 0x143c6718edd0426) (w 0x111619489148843 0x11561af8adf0842 0x245c49489191dca 0x2c493848d167a)))) (q (q (q (w 0x2484083891f0b8e 0x1152025c04b02b6 0x2c49389291232 0x11562e38b3d122e) (w 0x42253ce4f1241 0x3fc25344ab8242 0x12b61af8ade894f 0x41c48f84a70095)) (q (w 0x3fc727404b82b6 0x48c21188ca820f 0x245c083891f14f6 0xaca083c0ff167a) (w 0x38140a58ddd0c3a 0x56e48f851b131a 0x15fc06a83710565 0xe7659e839c86e3))) (q (q (w 0x18a415986211c11 0x21c40a5839d125e 0x440928121022a 0x15fc0ad85c7095a) (w 0x245c08389210ee2 0x41e07f804b167a 0x30a208ac7d109d1 0x23b408e82b3191a)) (q (w 0x49602583708243 0x49609285c51239 0x15fc6ad893b1aa1 0x232c456814706e2) (w 0x23b40e281cb039a 0x1dc459e89170016 0xdc60ee8fc082b7 0x21c41b887e91159)))))) (q (q (q (q (q (w 0xacc6ad86231c12 0x245c00580d5028e 0x12c08385c7167a 0x35648f857f123a) (w 0xdc66ea84e90565 0xb3455c83630815 0x2bac49790530f1a 0x4840ac89151956)) (q (w 0x245c00589271232 0x171c0ad8771167a 0x56c09280d50af6 0x3560258107123e) (w 0x1e5c31480f310e1 0xdbc32c82b3085e 0x146c7208c0f07fa 0x120c30d80ee81e7))) (q (q (w 0xacc0a38dde81df 0x12c00580f301de 0x26442b887630ee2 0x2902079c10701aa) (w 0x1e046aa891514e2 0x146c2b88b3d122e 0x168c31182b28243 0x1954025815b0242)) (q (w 0x3cc497810701aa 0x3ce663891481ab 0x1fda090cb89125d 0xbf2092c1771a8a) (w 0xf1c14a868d1f6a 0x16ec31a41598786 0x24bc70c844482b7 0x12c59e89170206)))) (q (q (q (w 0x1f2a1b7c0d51242 0xacc3e887091ea6 0x247c59e8917208a 0xe762e788cb0b8e) (w 0x13e41d58d2b027d 0xaec45681d7016e 0x3d8c13483c7056e 0x24a448c84b110d6)) (q (w 0x232c2e585bb11da 0x2cf448b8efd0b9e 0x269209fc00b124e 0x4fc15983ab8b16) (w 0x24bc5c88efd20a6 0x232c59e8917073a 0x171c48f87630b9e 0x24840058927123a))) (q (q (w 0x3541b7804b1dca 0x230c540413f820e 0x24bc84c84d8873b 0x2ec2158de109e2) (w 0x269411b88710566 0x12c09f85871b5a 0x41c06a892106de 0x1d8c2e788cb0b6e)) (q (w 0x245c4a785c7123e 0xd2406b40bb967a 0x31ec01d893c827f 0x269443881f90566) (w 0x162c3e08f750a7e 0x73477288ad05e6 0x232c3b180bb038a 0x16dc2e385cf123e))))) (q (q (q (q (w 0xdbc0258b3d122e 0xec09f40bb820e 0x7e4179887118f6 0x71477287c10a7e) (w 0x232c1b7858b1eea 0x245c0e688ad0396 0x35a09fc107167a 0x67c13e8a751abe)) (q (w 0x1fc662419f813e 0x67c0d0817710e2 0x232c7ba862b013e 0xdbc05b813f0396) (w 0x22b40e281070b16 0x4fe59e8917039a 0x365c13387111889 0x2ae4497813f075e))) (q (q (w 0x2dc05d88ed06be 0x232c1b78f750482 0x41c2c583290396 0x245c0e688ad038a) (w 0x1e04520800b167a 0x19c2638a0c827f 0xedc1d7823d013e 0x164c48a8a31125e)) (q (w 0x1cc7ba81c10652 0x2c47688711a8a 0x2dc0e588cb038a 0x2cf448b81cd115a) (w 0x19c27c852680cf 0x4fc48f89b10f82 0x24841b7862b016e 0x72c465810701aa)))) (q (q (q (w 0x2cf448b81cd115a 0x6fc54680d680cf 0x24bc3b6811480e7 0x99c48a83471c32) (w 0x2cf448b88ed0652 0x10c1ef89b281af 0x1cc05a80d70506 0x23b403f80990342)) (q (w 0x2484465817b115a 0x1ce20f816e8087 0x35bc3d686eb1db9 0x2474204867b124a) (w 0x6841458073011a 0x12b41d781c3013e 0x1d6c50e821306be 0x24540088a070e92))) (q (q (w 0x21c40bf812501fa 0x389405880b50b4a 0x10c6a283b10376 0x24a448c891f0a1e) (w 0x714005892711da 0xacc0bd81cd115a 0x2cf448b81cb1196 0x1d8c1d540739242)) (q (w 0x19c159807300ff 0x2cf448b81cb1196 0xdbc06a81070096 0x3d4c00840678176) (w 0x351429287f70762 0x3047ba804310e2 0x39f40bd8b3d122e 0x10e03f891f0312))))))) (q (q (q (q (q (q (w 0x24bc6f087e91239 0x245459e89171c32 0x248402188ad0652 0x30041be83808087) (w 0x22b422a87d10022 0x39f447687e90b8a 0x2c0c4978d6d0312 0x245c0058927082a)) (q (w 0x2c0c4978797167a 0x5ec0058927082a 0x1082039c07f123e 0x24941af84ad1946) (w 0x24543b287610022 0x1cc2c983290086 0x24a448c807f123e 0x2cf448b800b124e))) (q (q (w 0x3752021c2b31242 0x2e4469483870fa2 0x290459e89170c6a 0xdbc02580430f02) (w 0x19c05d810701aa 0x1f446ca87c48087 0x18d45c8876d0e12 0x1f22039cb3d122e)) (q (w 0x1db43cb87d1201e 0xacc0908b3d122e 0x2354465892100e6 0xdbc05d80670086) (w 0x10e59e804b01aa 0x2e345ee80b110e1 0xdcc1bf827d0516 0x68c0d4817702f2)))) (q (q (q (w 0x6e2025c0a111da 0xb1c0bc81a7151a 0x2c47fc80dd00ae 0x12c095811b10e2) (w 0x12e05088ed1a02 0xfaa02bc76717e1 0x1912033c585024e 0x9ac7bf40738c32)) (q (w 0xd6c78083c71a6a 0x13ac1b28c1480ff 0x2ee0a58c7c8143 0x4206bc1290021) (w 0x1dac00840dd8606 0x4563b48010820f 0x4208dc32f0021 0x864008412185ca))) (q (q (w 0x4a610e8010824b 0x88a09fc21f0021 0xbcc12c417f85e6 0x6861ba8010833f) (w 0x420d1cb850021 0x46400841a79562 0x6e621a80108233 0x420dfc2e90021)) (q (w 0xb9c00841f99b22 0x8761798dfc8433 0x5aa10fc2f31f89 0x2d14008416b85e6) (w 0x8de60580108447 0x1f3201cc2f30071 0xbcc60b423d85e6 0x95e12b80108483))))) (q (q (q (q (w 0xa22040c2f30101 0xe04008425985e6 0x9f617983208023 0x323a025c2f30095) (w 0x3fca144c3ef1556 0x3ba116c22d01d6 0x285c50142e58af2 0x2482173c78d0f76)) (q (w 0x3a0c18042e9866a 0x16740af42f3821a 0xc862e785a68607 0xc842fc86070c65) (w 0x142e787a90dbe 0x372190c36b060a 0x2c3c10c432f869e 0x15d465e43478342))) (q (q (w 0xdbe1aa88cc8693 0x6821b9c6251e4d 0x25a2008c011066e 0x23d21bac60b0bba) (w 0x33dc6b9437d8c32 0x341ec437f885e 0xeae77481170703 0x3ba408b800d08f5)) (q (w 0x146c530874106fe 0xa7c2ba84fb07ea 0x282c5e9801a86ff 0x2b3a1f5c42f0aea) (w 0xeac1eb8d7302ba 0xdfc28d85750472 0x57600681171dd2 0x14f41eb814b07d5)))) (q (q (q (w 0x45c006815d0e82 0xdfc28d85751dd2 0xeae00683d682bb 0x8e429f83d787fa) (w 0x146c0ae85410e82 0x16d211cc57506fe 0x7c30481ab01ea 0x1d043a190770472)) (q (w 0x15d41bf815d0a82 0xdac56f40f58a36 0x7c0a88a0a82bb 0x8e607a85e10bb6) (w 0x14ec2308e910065 0xcc51484808067 0x3421390630a36 0x3d42ba860f1c12))) (q (q (w 0x282019c5050472 0x30643c687a90586 0x122c00a83d920be 0x8e428280330036) (w 0x16dc2ed85e10bc6 0xce2ba851b01ea 0x2ae479a80371ca9 0x3d60ed8e8a8143)) (q (w 0x8e66ba8a5d0ab1 0x2f842078df11425 0x1f542ba861117aa 0x28f414082a68587) (w 0x159441a845d08ae 0x1f1450987970f32 0x2fd2153c7770f96 0x1d7462c437f9bea)))))) (q (q (q (q (q (w 0xd144b943eb8efe 0xd16005897b0d66 0x15e400586130101 0x33e30880ce8103) (w 0x10265aa8c050a31 0x3052205c1d502d5 0x107e47b8c8d200a 0x2932210c81111cd)) (q (w 0x5ba211c3e718ea 0x52e03d857d0296 0x47e08f811308f5 0x14c429a84970e2d) (w 0x10ae5868f8c884f 0x10d6086884915fa 0x3882222c38f1091 0x171c256835f1c66))) (q (q (w 0xa741508b0688ab 0x48c40688da88af 0xba44b7445d81fe 0x129e09190168917) (w 0x232c31a85f91271 0x135e490892311aa 0x7fc2658589126d 0x1b1c13e44d991f2)) (q (w 0x127c278876e84fb 0x23e428e84d909d3 0x131c3b7427d84fa 0x1b3452884650942) (w 0x1d642c483fb0ece 0x23e40ff84cb0a3a 0x6e213ec27d09b2 0x147426c827d09d2)))) (q (q (q (w 0x1ae419641b991f2 0x117c03d83d884fb 0x71421f432d88d2 0x57446e443f8c76) (w 0x168c2d4842f087e 0x1ec00d827d08ca 0x16dc52180ff094e 0x14146db849f09b6)) (q (w 0x345c363832d09e2 0x68c0ff88f90ece 0x1ee1fd85890372 0x141403d84870bd9) (w 0x345c363832d093e 0x16240dc84a71b6e 0xfec3b381ff11f2 0x147c28e876e80f7))) (q (q (w 0x1bcc094867682bb 0x6e63a68cac8347 0xddc33b41ff8c4e 0xcb61d687c684fb) (w 0x22ba1d6c39f0f8d 0x246426b43fb86be 0x248c48b88cb0396 0x18ac0c485cf087f)) (q (w 0x28fc2c182d088bf 0x247a168c7d50ef2 0x1e2c56682d10f06 0x18643bc87d50f92) (w 0x1ebc054845f1246 0x32fc18a42d1876a 0xb444968009123e 0x1f546ea837109fe))))) (q (q (q (q (w 0x18644908779076a 0x1ebc054845f1246 0x3a2c1b842d19e2a 0x232c0ed86190faa) (w 0xb461da877905a2 0x1f3c49386f91cc9 0x31b4576431588da 0xae41cd854b0686)) (q (w 0x3341e186391d3e 0x4bc45681cd09ce 0x215440082b3012e 0x3afc43584770806) (w 0xd7c48c892907be 0x41143d780a9122e 0x2be401185bb1196 0x1e9c51a805d10e2))) (q (q (w 0x1e2c7dc84890f52 0x2bc18a87430eaa 0x3a541af83050382 0x48c0a789170ef2) (w 0x13547e68925123a 0x5141da88cb208a 0x248c490845f1cfa 0x1ebc054826d05a2)) (q (w 0x2ed4486405d925a 0x25e0918403014e 0x5541128bc7124d 0x29e3bc83b50636) (w 0x29c16c81e305f9 0xe404b8871008a 0xd7c2f981030c4e 0x245c74a805d0246)))) (q (q (q (w 0x41140a78529124a 0xb44491845f1196 0x1163d780a90a92 0x1767e5807b1ac1) (w 0x2d2204bc27f0785 0x245c2c280a78fbe 0x248c5c780c8815f 0x24a448b80a9015e)) (q (w 0x412a057c8cb1232 0x35847e6877d0cae 0x78407d803d0d56 0x1be41c385b7028a) (w 0x33ec5018ab920a6 0x28ec49185490f5e 0x1f541d940c98a52 0x248c51d80c9125e))) (q (q (w 0x14a405783651c7a 0x15c15940af9196 0x3266b08fcd030e 0x3b3c3ef8e2701ad) (w 0x242c3bd80a51c6e 0x78478a8a5b0c26 0x15b428d80330f02 0x178c0f78fe2814b)) (q (w 0x235455c847e819b 0x3f8c32685b70fbe 0x13dc06681e50c2e 0x5563ea8d9e819b) (w 0x2ae42eb85c31f65 0xaec1c38155125e 0x23540e389990786 0x12c448c8929122e)))))))) (q (q (q (q (q (w 0x2e7405741879196 0x29449084f50fbe 0x22b40c381f500b6 0x76c6e040cd819a) (w 0x33606685e30c2e 0x48c01e8e011f99 0x33405289210c56 0x61e06682b30882)) (q (w 0x3fc09688450165 0x10ec14f892510e2 0x53c0c3891d00f6 0x17cc5338d21122a) (w 0x24a415984ff1b9e 0x245c3c680cd1232 0x48c4d240b3814e 0x2cc28e84750e86))) (q (q (w 0x143417e82228167 0x170c435825b0e7a 0x53e3c687a9012e 0x53a01ec2210079) (w 0x123414f83f501fe 0x24644948cdd0566 0x235446580cd197e 0x245c05980a51242)) (q (w 0xaca0a7c505014e 0x18ac0e2906b007a 0x29449080cd197e 0x22b201ec14f0a0a) (w 0x3cd44bc8509067e 0x17fc3d481e10c8e 0x235401e80af0be6 0x2464494878d0166)))) (q (q (q (w 0x294490862b0a52 0x29c48b80cd197e 0x4b403f891a807b 0x1ac29f822301fe) (w 0x113456883df0052 0x249c02e8415088e 0xacc0ae88ad11a6 0x24a426d84ff0a12)) (q (w 0x245c0668cbf1232 0x1f5416781c5014e 0x294490803d125e 0x33465f891d00e6) (w 0xdf401e892f0faa 0x33465f803d125e 0xf63b389248053 0xa2035c78d1261))) (q (q (w 0x179c1e440298b0a 0x41140fc8347013e 0x4032039c8ed0432 0x2bcc31a891d0b6e) (w 0x35c08388ed039a 0x15241dd845f1cfa 0x296014892314fe 0x4cc097906f0565)) (q (w 0x2d415a82251aea 0x7e403983b70e16 0x294456904511da 0x232c70c892f01ae) (w 0x15241dd845f1cfa 0xa44918a9314fe 0x8dc2868a9a814b 0x123401184031212))))) (q (q (q (q (w 0x21c46a28bc48047 0x40343e0891d0046 0x12342f38edd08ee 0x41c48c88ed1252) (w 0x17d42fc85f301ae 0x7e404c8c8a8047 0x21041b78d2c814f 0x7346308cab08ee)) (q (w 0x7046a280a7115a 0xedc01182b3017a 0x246447689290522 0x17d42fc85f3208a) (w 0xf1415c836e8047 0x21ac23b8f1d0786 0x9a445681cd18c2 0x17d4011821900e6))) (q (q (w 0x232c73e80a50bf2 0xeec70c845f125e 0x24a406b8a9314fe 0x248c2a4891911da) (w 0x33a449f40238052 0xac270883b10d6 0x2b0c5db83891e3a 0x2c9c14a8c612146)) (q (w 0x1ce1af81cd0786 0x27ec022865b1925 0x13542db85bb123a 0x94c0a28c430dae) (w 0xa541c38073122a 0x318403f8b270786 0x1e0448c8929039a 0x41140ea80291246)))) (w 0x1ebc054891706be 0x458046 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1491011),(4,123703179010133),(5,2040039),(6,163),(8,5172564143276018026594486747013172),(9,50583239565331),(10,119860593524869),(12,69822679785517),(13,119860593524871),(14,549710667369788644338594611334),(15,119860593524883),(16,702641815212294172),(17,959359087727534132),(20,123709353689209),(24,515045625780947561594479673489),(25,123709488275657),(27,6376087612),(28,544751651923758013832393556021),(30,134704469966948),(31,604183656318778312108790677636),(33,16711483489),(34,77076880070099067338416145),(37,4462657538131809606989149176471605),(38,9150598488138068787264),(40,65591642061867684251443233),(42,110513871978581),(43,8523427206229543993549),(44,609136625549358438072846942343),(45,13490462888),(46,1035945023558852713),(48,8295819996703477396029534514896949),(49,8191250689517230866567),(51,123709353992325),(53,95042640127790018065732510252620055329378461091741740),(59,8560262138234951311495),(61,15369674953),(63,35737685041184),(64,4685793756448061462810345623232565),(65,66527433515093),(74,4564091872093458728512109260570781),(75,14905541226988472598560),(80,2576128491969815574929938617696284),(84,12953387134),(85,66196547806157397262729348),(86,436900846606229533),(92,12953387062),(93,1040449725718405255),(97,382843356084346909),(99,2988665306904222900233),(100,65894390228325668196655209),(103,77380661308242536896782496),(104,66498779319632040310341789),(105,126457260597391),(106,136903627440225),(107,14295408692),(110,9002857882567748780084),(115,2576128491365168170659189658984492),(116,10847144912743133528070),(118,1008924524165496928),(119,77078097834465200302645448),(120,1013427024684040328),(121,819747499681759297),(122,1153045214564819101),(123,127008962699471),(124,954873083440439365),(125,68010194893606654997430422),(129,140202699489448),(131,16443416628),(132,75263934062534890323877961),(138,16443547700),(140,118208037281844),(141,1384500),(142,1108005919353659542),(143,923326994590113926),(144,12282388532),(146,125905424130100),(148,125905692565556),(151,9408771827179080302737),(152,9445881507353825239200),(156,100062739447861),(159,125905155432500),(164,1324114371378864147),(165,968384431541878919),(169,999917878961954963),(170,140202833731774),(171,1040450275608510599),(172,17614096554156082120668584334258864148),(173,53332622925856),(174,117112150016204),(175,262472306053458114634320543810),(177,8560194581488607092818),(179,1130522268021588116),(180,9445881507354093674656),(181,5030569956678113783759648618348597),(184,5718905027003175641100),(185,698236568946338024480699547666),(186,5719867316400044381368080398434316),(191,1026915284114505781),(197,4504923411990770345786010889291210364274606109),(201,418865005472260125),(202,418870503634346005),(203,136895036825629),(204,869298643609600052),(205,477902286114187410320435323021),(207,105565801119797),(208,851275997957562420),(209,1044961020786090036),(210,105015239254048),(211,118211795779636),(213,9076798003793396162710),(214,7674638251220450508936),(216,995365343147515984),(220,1148548762098712766),(223,118207835955252),(225,14647097636781151133702),(228,963886879765110888),(233,8302030245798761529416),(239,21103644626025281455358577397369192514),(249,8187912261),(251,32040223829836485148057604),(252,9408636703796895031348),(253,118210050556051),(254,218259904036963),(255,1148548762098589886),(256,70126220901799928511668391),(257,9408852910117939150934),(258,1035942826683719814),(263,1315079681447600132),(264,1315106069726666756),(265,463918595878346759),(268,9408623198495906701364),(270,604186074354943536044338118709),(271,7379400237759766896661),(277,32038674285319895036256262),(278,28110698524368806665691140),(282,8781695141208258961583),(283,990909030104334388),(284,70126220505419381507285014),(285,819750800968704134),(286,4462617919213631675222523984871477),(287,17047003262),(288,7896161312436369399858),(289,1035927981531652230),(292,8523472967),(296,17614096561584327188257083269163991089),(299,589330793846625478553500041268),(300,5030572429837740226421119087943733),(301,69824827506767),(302,77379554463064067738771616),(304,38552277361872608571644550915801882760),(305,9408807865323961450646),(306,571990141984759834),(307,102266259734690),(310,17114521813),(312,67074571878445),(314,1071983719337238694),(317,544985588530061384),(318,8560320682279045922876),(320,1153052362061512877),(323,235236415746797245701980389408),(324,454910295165534213),(326,15906668685),(329,144296673280162957671179105701973771821095),(331,7563957791725995524232),(333,30239925592079),(335,1013427027905683604),(338,631425288912419899384035377314),(339,5192928279894140762294291977748630),(340,42540448171630335332982523550735368393),(343,609136625549358428175966994566),(344,3837386691972967055367),(345,119860593524904),(350,91880760588143072981032989),(351,17614299400537457159210365072445767701),(353,631417430045902520780191490146),(354,14430101705),(355,102266460979345),(358,69825498669118),(363,1013429226660233303),(367,247607957531455678260759904262),(368,232759024621528839717965176836),(369,136904567431383),(370,77078097834468499038855368),(371,314468810054886610900305330238),(372,14362878038),(373,74357940935341591244529847),(374,11275272294),(375,74357940935334443680751763),(376,311992929939422362203222278210),(377,46733271146501),(378,164714279828294953510145559443962702782486),(385,2150173131189781296628164591108116),(388,9445746394417134674080),(393,59377990410276),(395,69821203193877),(396,105014636109975),(398,4077180314760992152504478632386593),(399,8523489359),(400,436896996302168093),(401,468430990793498671),(405,802216581217963555740656402436),(406,633902378359595186575514108066),(407,9002812838873819226164),(408,869275001425002550),(409,9187491950988330967113),(411,9408839372927153684625),(413,8080633274370245238932),(418,571994192466255506777087483968),(419,5172559195142712144406017662394420),(420,70126220946838673564442760),(421,1130525566757953671),(439,1842030526073380910),(441,140202229817542),(442,1148541614735728785),(443,15905554492),(444,7084306414812296552477),(445,1237835655523894776825894525714334831935406126),(447,2576138398512259912545276376047660),(448,109411205955716),(449,414377899324579860),(450,8301953676907440742550),(459,490925348289355796),(462,2190762707686417882119096800493612),(463,1148524020670759074),(465,15905841212),(467,77379554490087312286523477),(469,108311694327940),(470,633902378359595186576185196706),(471,140200551743650),(472,999919526551462038),(473,9445881507353825288360),(476,38387896273771601955930159),(479,1148538314254688406),(486,80273342496835),(487,9445746396066469290144),(488,9445746397715736666272),(489,2211045120614873819911350741155844),(490,981897982156128310),(491,959377234770149510),(492,896305396087570564),(493,950348591616016516),(494,124804368744580),(497,468429891751714824),(498,314470321507367581710836752428),(501,1013428126410530982),(504,7969898751339095310469),(505,2576128493783278118354723858382920),(509,59377990410260),(514,1031444175261311109),(516,27808430121918414939586580),(517,5030569956678113783757999350906933),(518,574473095154568256077478568134),(526,3837386691974577856580),(527,4706058835194243242142126646034496),(528,9150598488138068492316),(529,3837377677628094783524),(530,12027736550504854511622),(531,172881555277442533867509609379641036210196),(533,262473513872351470606270898180),(538,17614299398061879312117032226465873941),(539,633895426113660070443569381512),(540,8560329705974398378119),(542,1035941177416278150),(543,8265105220906528243804),(545,11274731572),(546,38386567995586860485615637),(552,3579073717151499558941),(554,8560320627847918526517),(555,61026586763311),(556,247615816471723975772100722760),(558,7896165812187706089525),(559,963875884648636445),(566,1148555359436914878),(568,67),(570,1126023616599310493),(571,15053020595190753755202),(573,923326993851793540),(576,932334193106534532),(578,6107603004),(579,986377388634980484),(580,67076987822125),(581,14362001472),(583,11953940565911451246596),(584,468425493705203782),(585,572014332448677958),(586,6174498869),(590,118210990080145),(597,10537312308),(598,50581897388052),(599,4685945929314257789010),(603,31435871762645741338091575),(605,38387896246746154290192452),(606,67073766473773),(608,17046683702),(609,38387453479846891496267846),(610,33248928419145313048666126),(612,144296839149656702550584573363150118862852),(614,8080633258976881049740),(616,4021840607618468773892),(626,3579051195854425088053),(633,65289632116567778966773893),(640,4990029902014879386033711494602885),(659,936835043887792261),(665,136349576364152),(667,70126220951344472684806312),(668,17614360195764928077464281604348329988),(671,990910679573102740),(675,9261364524272049627284),(685,8302025743298780012704),(686,1148553160883421371),(687,113260906021007),(689,999917878962077846),(691,1000293939048493144323469443104),(692,1148536666665328775),(712,4706088545755149238312969694134405),(714,8302030241949530955840),(717,80273342496822),(718,52232909922324),(720,572007736318550042),(723,262471096832436540633604595741),(725,864776894657568821),(726,1099005318041018564),(727,127008023060627),(728,9002997515050206584980),(732,572010485097603104),(734,572010485097168925),(736,38387305941911552959955004),(738,436895898267099168),(742,436891499951816733),(745,140202699489376),(748,2150173130585465956269840052797468),(757,123160135106716),(760,47832446869511),(770,1103486374928408733),(788,1148538315999994006),(798,14462814842529937571886),(814,9408884439712974512304),(815,70126220964855271566917800),(817,15033172032),(820,972894631259349149),(824,32644834507272616415928373),(827,1062977070777794724),(830,131401304367238),(835,8523368657784785150085),(837,32039928803546089866297350),(838,292763115857379348),(841,68010268680581851062206621),(844,68010194893611054185111712),(845,67075914039325),(846,9002984003701568995476),(849,1071984270166769830),(851,140202833797267),(862,68010231742054406217244806),(874,65289853238753650522161189),(875,7248248891),(878,544994935452770372),(880,572024230267854903),(881,12885778485),(883,906210194384796718875747663942),(887,1639370194458083372),(891,77379554490087315240255695),(895,13503588686185123004494),(896,262472305979648617592566333456),(898,68010121084113462272213138),(903,936844940499099784),(905,1144045712428351662),(909,9445746394416664912029),(912,77380070940361938091606176),(914,1148555359436914881),(915,8486403079601895841820),(935,64383048409769162318782516),(969,3837377671029682577413),(970,9371959417022582866041),(975,9076843046387410395302),(976,15033172022),(981,1576329145255452749),(986,9150598491985956544632),(992,122060555919507),(997,1153061708313116862),(1006,47834460495901),(1009,1751936540138848260),(1010,617050328453922884),(1011,1769950938648330244),(1012,436899746289295377),(1013,1787965337157812228),(1014,414377898519330836),(1015,1751958533056086060),(1016,1823994134176776196),(1017,3318039),(1018,1842008532686258180),(1021,31435871731116695655735312),(1022,3318025),(1023,8265145765950108827744),(1026,3252501),(1027,3318037),(1028,3350805),(1030,30240126771220),(1031,140203236507841),(1032,8301998720048258031644),(1033,68010121097625910757654649),(1035,3318043),(1036,8486515701484524347494),(1039,3318049),(1040,140202833805513),(1042,3219749),(1043,69822545502228),(1045,3350821),(1047,3252519),(1049,116558702321757),(1051,1769972931565568044),(1052,14352044320389790793794),(1053,1783483730447679532),(1054,14499618272979467206722),(1055,1819512527466643500),(1056,1842030525603495980),(1057,3910970979345934680080),(1060,3173222820734921252885),(1061,314470321470447075263718572076),(1067,436895898602676297),(1068,4564086920333338493991056819093558),(1070,9408825870374608806038),(1073,3252551),(1074,3318087),(1076,14794766178158820032578),(1077,14942340130748496445506),(1078,14610298737421724516418),(1079,7248552027),(1080,92368775725188),(1081,166075409397415513578469527327716187480070),(1085,69825498636335),(1086,3318111),(1087,116561655931021),(1089,2028404388097684947838993942331398),(1090,80273342496875),(1091,1026900988382969956),(1092,454899300049502253),(1093,900800198816596040),(1094,954843394345042004),(1095,864771401797632064),(1096,1143994578694602878),(1102,963850593599782998),(1104,13540410107939457957927),(1105,819735405523927094),(1106,1035908187637710950),(1107,1008886589873487968),(1108,10804756496),(1109,657604719426961424),(1114,59379802447925),(1115,69218973125751839574630450),(1121,7248289851),(1124,123709353918621),(1129,140203236532443),(1130,105564391833661),(1135,8412417925680925843484),(1141,9445854497301805670601),(1143,53332018872340),(1145,941322147619110999),(1146,9408852909568586064073),(1149,8302039254097527931048),(1150,3837377668281373466660),(1151,3837359664329499680776),(1152,391851654649405462),(1153,1148536114761842854),(1155,633893310308999296356407574662),(1157,15101255878),(1158,65894427121817113412665477),(1159,9408947481311798935702),(1160,74356870735914802328141919),(1176,778599035955807762952635420869437931649118533343051628588),(1177,8302034736750716469390),(1178,4543806984795933870967810870640780),(1183,53332421566486),(1184,423386198628032519),(1185,5963711797206095146526712759754756),(1186,262473816915472123455556984870),(1187,71335183677961896652873934),(1188,38386567995586860485615652),(1189,8302016732800856096832),(1192,1117012568181407864),(1200,8523409190731657109587),(1212,572024227247915055),(1216,1204384537726240838788763832915610643194134574),(1218,9445804950009323200717),(1220,1148541615004549255),(1223,67103315993876210384027793),(1225,118761685901510),(1226,9371972920119112179817),(1227,1117016417612955768),(1229,8412616117600708796470),(1230,8412670170691841892436),(1232,1116972980930379896),(1233,8302021209458690121872),(1234,9002997515050206601364),(1240,123160135106767),(1241,53332153114692),(1246,1148541614803321039),(1249,1148554259388268664),(1256,28412966872730374338822148),(1262,1031448023216472260),(1266,53331683188765),(1275,140203236565190),(1277,436896997912944672),(1279,463922444504809545),(1280,463924093772251215),(1281,8523595838),(1282,51682885672982),(1284,6778691661),(1285,1013428127551529110),(1286,114358941220999),(1287,463922444504735766),(1288,1071984270166614182),(1289,1153061708313116883),(1293,34088551882774),(1295,10134519862),(1296,9408839395470833500310),(1297,140202229817554),(1298,10134519894),(1299,9003024536647970824339),(1301,609136625549358438073316745351),(1302,983104),(1303,11274813492),(1304,4685909891720541708343),(1305,495453140528439366),(1308,51682885673030),(1310,1153052362061488304),(1314,119303454752840),(1315,468430991934496847),(1316,119303454769224),(1318,3837377681477190885412),(1319,977386677893398592),(1321,12885426230),(1323,524342),(1325,135255031472338),(1327,7933005284632488460420),(1329,807168341448901064183173947460),(1330,999917878962102407),(1331,572024229194113079),(1332,8486529217774857560160),(1333,14610298739071461736514),(1334,172881056492408227286786146725565334741036),(1337,10469507100),(1338,999885439275024526),(1339,1010191112280821755587106193452),(1340,30240126828564),(1342,571992890495377437),(1343,524340),(1344,262470492037476332793191841836),(1346,32644834507272614939369522),(1347,8264789916149140955165),(1348,32989308690452),(1351,1004420927826411592),(1352,1062976521022120100),(1353,442420),(1354,10469425180),(1355,8560262140434176327816),(1356,876598),(1358,1108007568621101203),(1359,88521222914112),(1360,2576128491969631107489201522180124),(1361,1031448024156020871),(1362,1148552610657673382),(1363,73752777022235678772707524),(1364,968371786755506323),(1366,140202833805520),(1369,436900846606229521),(1370,240188176235980160128348815392),(1371,75566055071188231870718099),(1372,8523579452),(1373,1040445326731427912),(1374,292763116192899092),(1375,292764215905853460),(1376,67076719288349),(1377,32989040254996),(1379,46734747344916),(1380,972888030498160785),(1381,75264635327072508467724384),(1384,3837386676580475330592),(1385,69825162911797),(1386,628941247698974383220416757902),(1387,8560262140434176311432),(1388,4990042282019735149658621567631494),(1389,8560320698775009263749),(1390,8560262144832491298952),(1391,50581561843732),(1392,414377898989232148),(1393,70126220757660545743331415),(1394,9408852908468738433169),(1395,274854729019115366590001463342),(1396,887266306565939270),(1398,3959857188),(1399,122060220833975),(1400,292763116058705949),(1401,436900845800923153),(1402,1918587496001439842308),(1403,144296838723723621971026709771024144056324),(1405,67076719624269),(1406,32989040255012),(1407,262473514794756239832910438404),(1408,454914145604223049),(1410,436900847076106313),(1411,34088551882790),(1412,628940642424331266672850813070),(1413,81919790981188),(1414,14352044306644888641580),(1416,9187491979034535583942),(1417,571992890495377446),(1418,436895898602479645),(1419,69822679752751),(1420,572010484694786101),(1421,68916151280405058473836608),(1422,9003056068993060806852),(1423,77380034150470326601253037),(1424,9445804950009255952588),(1425,1126020867820282043),(1426,1148555905367113890),(1427,35737685065760),(1429,972895730301067411),(1430,572010485164662857),(1431,114905475416096),(1432,8523710556),(1433,454914145604149268),(1434,69824693108765),(1435,9408839379524223475862),(1436,4464566976134219612168),(1437,9408879935014238273736),(1438,2040001),(1439,2555838656236901012812690897838146),(1440,8412616117598292582454),(1441,633893310235221335507496927392),(1443,2150175606767148711559750597574688),(1446,75566940623001156505264275),(1448,314470321470415540720478142508),(1449,468430989786751023),(1450,59379802611732),(1451,7248511027),(1452,122609976279166),(1453,486445941139210300),(1454,6174695484),(1455,50583239688252),(1457,9039850438361158418579),(1458,423386197420032007),(1459,314468810276252043934337310764),(1460,436900846605959197),(1462,4990047236500343779694526687797298),(1463,50582702825532),(1464,1148553160883396798),(1465,3837386689776091471910),(1466,8560302678878136598664),(1467,47834460635158),(1468,6715317457704702353462),(1470,30240126844950),(1471,9002984002601855197205),(1473,1040457422434017446),(1478,62870636653085369849487502),(1479,69825498357789),(1480,1144031964371361887),(1482,887284450118410310),(1484,972894630654484501),(1485,1040437078246555702),(1489,8117553784115428565140),(1490,9445746394417134690464),(1492,9445746394416463216797),(1493,83016819294246),(1496,67076719550524),(1497,77379554476576516559077533),(1500,2474701587461975524706185548251208),(1501,468430991934283783),(1504,463918595878494230),(1505,1044961021390258340),(1507,463926292795432998),(1508,8191340761509778399374),(1509,1153061709118496990),(1512,127558852305022),(1515,1013406682913554568),(1516,62870636617056572025143429),(1521,544992186539229222),(1523,1148544911525945506),(1524,8523409190730717511816),(1525,680100174420942921),(1526,14905446628856040955950),(1529,954868684588482621),(1530,8523726910),(1531,8523409190730717003911),(1533,77380661402821425928437922),(1534,77380661402821421431185430),(1535,9445881510652762488994),(1537,382843355748802580),(1539,47832917008403),(1540,17614218290707897049534109230584750124),(1542,53332421550148),(1545,1117015317564457080),(1546,981897982156210240),(1548,1144034165945630846),(1549,995351048691007561),(1551,876604),(1552,38085074315869460290191404),(1553,4462664967283387205360403575185556),(1555,53881573171255),(1558,6174498845),(1559,9408965508355497582782),(1560,1117010915222388856),(1561,69827176046639),(1566,1040453574143418569),(1568,549493036112338997),(1569,6174548027),(1571,5704917069),(1572,4501496501875354517541),(1573,1004420927289540672),(1574,468430992672219143),(1575,3837386691975651647561),(1580,968378385771675814),(1581,8523702366),(1582,69825297129531),(1583,21103969156960153774326526741991374892),(1584,53331481591825),(1585,1071983720276877513),(1586,1148544913740849353),(1587,9076811514592278274183),(1588,572010484829118496),(1589,69823350923296),(1590,4021845122763840700453),(1593,108312969494662),(1595,3837359656632179630088),(1598,1040449725718405270),(1600,9408879931166014644392),(1602,9408947493956987895931),(1603,69826370871355),(1604,604182447060917304153515196564),(1606,8043748802220925706402),(1608,4415991295129868275898312370162379153788649478),(1609,269902968788186869195566759980),(1611,125907840344228),(1612,6174761020),(1613,4685932398172464201781),(1614,571992890025566240),(1615,1044962122311065775),(1616,981902380337037398),(1617,55531511849020),(1618,69825297113135),(1619,21103644601263457654040081686669410348),(1620,1004420928631717972),(1624,74961370777932934717407352),(1626,468430992873914404),(1628,8781650092015966797966),(1629,105011884048467),(1632,1117012568382709880),(1633,604183655912936430039030988932),(1635,69825297129527),(1638,4949472509843348838667799039115412),(1640,633902378211985201893505482950),(1641,67076719386653),(1642,122408425186410819356295234),(1643,119688342092277903713206338),(1646,1013430327178862800),(1647,571993587560425658023180025988),(1648,123709488177287),(1652,14647106643980540108804),(1654,35738288914461),(1655,67625804152854),(1656,574473094970082794893887996036),(1658,574473094970082798742581878982),(1661,8523726942),(1663,1148545463630962895),(1665,140754602934447),(1666,6493974569610130817159),(1667,1842000837849948164),(1668,311992929939422362203423604802),(1670,468429893161033801),(1672,1639370194458026028),(1674,3837386693624919089225),(1675,9002984002601856082053),(1679,463906499438460975),(1681,279253416822349843),(1682,515041091276020755919761637440),(1683,140202833780893),(1684,35738289086496),(1685,7674638256168252850309),(1688,88255422209552704338296836),(1689,9408947490108965724358),(1690,67077457584181),(1691,1076486768202145926),(1692,9445746393866841956512),(1694,571992890495377430),(1695,1035950524204638342),(1697,905315893877219460),(1698,11275526276),(1701,572004986733994039),(1704,4990042280206309504225031604060308),(1706,999917878962176183),(1708,9150598491986426708088),(1710,756685011478978694),(1712,1035937876733272169),(1714,436895897461628957),(1715,62870636653085369849487496),(1716,92369514045574),(1717,1099008066954502308),(1721,9076770979996407218326),(1722,423386197419933718),(1723,3837377684775725768740),(1725,7563957791726800871560),(1727,53332421566496),(1728,50581897322528),(1729,9445746397715736633504),(1731,81917978796085),(1732,7969930299079227113605),(1735,9445746397715736690881),(1737,46732935602205),(1740,382841706145816605),(1742,1153045214564942040),(1744,65287897829834795034271829),(1746,8302034753247350751389),(1747,86321663098964),(1749,9445746397716005183689),(1750,8117540287063193264261),(1753,9408884439714182586569),(1756,125909182521477),(1758,53331481927712),(1759,123615875171906914477318165),(1762,140203236565158),(1763,9076811514592278274198),(1764,436884902144081949),(1765,1121522216464916676),(1771,292768064196575261),(1772,571992890495352854),(1773,1108004270018969747),(1774,9076770979996205965462),(1778,9002984002601856114836),(1779,1099008066954502340),(1780,1148555359436914863),(1781,1182071540035946371523825441805585645364953132),(1785,1153061706366836926),(1786,2576128490155799620174094440783916),(1787,77380661308244735987212496),(1792,8449622214436684669076),(1793,9408852906269715611783),(1795,122105418783589787157012497),(1796,999917878962151559),(1798,92369446248509),(1800,8486403093895547002934),(1801,9445746394417000456352),(1803,8523395679932774629508),(1804,572010484829003831),(1805,8302025743848468717728),(1807,15089819494550180372486),(1808,53332018757692),(1810,67103500285673813031698580),(1811,1116998272919339061),(1814,67076383744045),(1815,4095636594410358423596),(1816,50581092057133),(1817,70126146529278156947759125),(1818,391858251249369095),(1820,105007723020320),(1821,14832099388),(1822,53332622712861),(1826,121502545199184),(1827,77077839584549018143350918),(1828,631423777755100336306609701014),(1829,69826371133527),(1831,53332153114644),(1833,1040450275608510665),(1837,10805313564),(1838,140202833797265),(1840,33539064520742),(1841,4990062093292194452270971035762856),(1844,54432000286740),(1845,1324087980348203017),(1846,1099005318040944749),(1847,1144032512986611838),(1848,311992929976338370547801489474),(1849,1148538315932745878),(1850,495452590638293065),(1851,47832447107091),(1852,67075914219597),(1853,1918587497101152796676),(1854,11275608092),(1855,232759024658543935502294417429),(1856,53331213131793),(1858,981897982155816976),(1859,215421516141055859897210675204),(1860,9408852905719624155286),(1861,9445746397714998100125),(1862,67076383842349),(1863,10256777048639016419346),(1865,1040455223477985427),(1866,1499188),(1868,1112516666678870180),(1870,2576128491667288936085707345477676),(1871,4464566973385440542788),(1873,119311306784854),(1875,30830043577577798159613956),(1876,8486529194685113376822),(1882,17046683712),(1883,1071984268623061157),(1884,247607957346947703477347958790),(1885,1008926177124515936),(1886,9408848375174713344096),(1888,572013781216305199),(1891,139648111247486),(1892,9445746396616157954241),(1893,8744747577974843482260),(1894,74958714018885524955668545),(1895,8191327264454791561351),(1897,31435871780652443064893447),(1898,572004986935435337),(1899,25389656068923176257732614),(1901,5704687645),(1902,119687567288493311217205314),(1904,414377898989232157),(1905,46733271146525),(1906,2039860),(1907,1031445275242733716),(1908,120960574890117),(1909,468430992672546863),(1910,680100174420918345),(1911,262471398990104467996261335084),(1913,9076870068535266394247),(1915,609138439122582330599483760816),(1917,311992928795593608199726792726),(1920,59927746158624),(1921,14905446626656480772140),(1923,51682885427219),(1927,35737819324436),(1928,32946955245681382145564691),(1931,32947139744644019507281964),(1934,14905446628856175190060),(1935,1148545463832297670),(1936,7248502869),(1938,262474118187664802384907116550),(1940,7248248883),(1942,1035941177416278183),(1944,9150598490336890814584),(1946,8523710524),(1949,572010485164728400),(1951,463922444504735795),(1953,454910297112125460),(1954,391858251249393671),(1955,572024229798355023),(1956,8302025743299115614368),(1957,1002768005627685544232784904196),(1958,6107603012),(1959,572013783632502857),(1960,76775939671074799834636341),(1963,1121520017173192864),(1964,7248240693),(1965,14647012043646870560774),(1967,3837377684225433083974),(1968,32040297616812779986280454),(1969,14905541226988472623148),(1970,292768064666312721),(1971,468426593351049284),(1972,67076048461901),(1975,631416522281496055744790970503),(1976,9445881507354093748381),(1979,1837528578062385196),(1981,50581561843748),(1984,4021845122213212553269),(1986,8560271153680745021573),(1989,3837359656632313847816),(1992,123705863176220),(1993,105563250786368),(1996,954875284611965063),(1997,571992890495205405),(1998,963883583378350223),(2001,837764099563708551),(2002,9408884439714115485872),(2003,382838957366747165),(2011,3579091739246523310141),(2014,4685909879624235933725),(2019,8486204891529061244949),(2021,1035953269896061033),(2022,1026930677478531177),(2023,954878033323925636),(2024,53332018831392),(2026,9371981942711529709673),(2031,1035953272043544681),(2037,8191286718314249896081),(2039,1031444175731146949),(2042,3099179116718851145732),(2045,1076480171736342663),(2046,73752444949314398044528692),(2052,122106193731488467680346156),(2056,123314344747336098625716290),(2057,8560248631284561641617),(2061,105009199374355),(2062,17046528094),(2070,118780872779649556926545964),(2071,1182081069604079713180101155827970467391127618),(2073,9003056068993060839629),(2074,8486529200182671515712),(2075,8412616123098266935360),(2076,8486403099393105141824),(2078,9371981927318366920809),(2080,572024229798092847),(2081,123706333732928),(2082,140202431127709),(2084,119860794826885),(2085,609138438975003871660595593416),(2088,3099179117818564100100),(2089,1144014372185055295),(2090,69825297080375),(2093,36059609722020470617676920475280834696),(2094,1040449725517078711),(2096,77076990962261284754079877),(2097,1103503968993730758),(2098,1013431426018992285),(2100,262471398731841019023376564228),(2102,32040223829836485148057621),(2104,609138438975003871658447847592),(2105,486445391383535689),(2108,3984965150914137202761),(2109,88255274455431388474875908),(2112,9445746396616157929665),(2114,9408884439714182652111),(2115,2576128491667288936085707815362606),(2116,140203236565127),(2120,999917878962077875),(2121,1581108),(2123,7896071221203576725568),(2125,127007083225174),(2127,7748474768760792842387),(2128,31435871780660140451684425),(2129,35737819324452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506320 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e2f385030095 0x2cdc1d782c71719 0x13e42938d45025e 0x12c1598103016e) (w 0x8c4768045115a 0x116465904503aa 0x31a459382510c71 0x31740e68af30b76)) (q (w 0x1e3457d835f1572 0x1ac425b837a80e7 0x415441f40a595ce 0x11c0368a570fe2) (w 0x101c05540a791fe 0x3f343b385451fde 0x145c2ac84bd014e 0x3b54208873d0a1a))) (q (q (w 0x16dc2dd80a50962 0x16c48e84e71e76 0x24a40608073122e 0x392c09180231232) (w 0x1e3457d8a0310f6 0x248c2a48b91125e 0x4cc0cd40738052 0xacc2ac833b099a)) (q (w 0x48c47684b10822 0x29e02d891d03aa 0x38b43d483411c5d 0x14542dd85a113fe) (w 0x24a402580a7014a 0x392c0ea80231232 0xe1c3c68afb10f6 0x247401489231406)))) (q (q (q (w 0x2e44497891700b6 0x22b401489230a92 0x3b9c492404b80e6 0x329c0528489123a) (w 0x16dc57d8a031252 0x1e341af8ab90b76 0x248c725887b0046 0x1aa039c9190052)) (q (w 0x247454884bd1f9a 0x96c06889270e7a 0xe403984b11e8e 0x317469a85b70dd2) (w 0x12c1dd835f1572 0x2e443c6887b15f6 0x24a40ea8045125e 0xa449185491232))) (q (q (w 0xe646581230046 0xe422f8b8f0151 0xa449185490046 0xe663e805c8047) (w 0x24bc011826d1241 0x12e2fb815a808b 0x1fbc66a8ca50599 0x2cb444a88971926)) (q (w 0x1eea02ec7a30dde 0x31b401e406b88ae 0x16dc015822d0a82 0xb7457687a905fa) (w 0x146c29483570dae 0x8c49085730f1a 0x1145c788cb0246 0x31b201ec0291246))))) (q (q (q (q (w 0x1ce17d820d045a 0x19bc0a680391f99 0x1cec16d82f7122a 0x14fc1ef852900e6) (w 0x16dc2a08767124a 0x15cc46581230a36 0x247201cc0231242 0x249c573905d0976)) (q (w 0x33ec5018b510542 0x199c48a8d550be6 0x1bb401c83011586 0x1e3448c89291e6a) (w 0xf7c2dd85cb007a 0x15043b389250a7e 0x232c091851b0b6e 0xa44918045171e))) (q (q (w 0xe601189210ae6 0x245c02d81eb1845 0x16dc01c834f06be 0x8c49085730a36) (w 0x1145c788cb0246 0x1a7201cc0291246 0x1d04034844b07be 0x377401ec16f081e)) (q (w 0xacc06481471326 0x247461185e70bbe 0xd7c48b805b03d6 0x48c01c87a9069e) (w 0x8c490851b0ae6 0x1145c788cb0f1a 0x31ca01cc0291246 0x299c2f98ecf0232)))) (q (q (q (w 0x1e3455c834f01ba 0x1163a88777125e 0x1ce01181471241 0x1cc6ee8e7d0089) (w 0x26941598e95122a 0x248c7fe81a70312 0x35c2b98de50052 0x41c01189210a36)) (q (w 0x24ba022c9170072 0x11446a8ab904da 0xe408385731ffa 0x248428d80291246) (w 0x8e01c90930046 0x18ec22884b51c79 0xa62e787a90f1e 0x367201cc3df1ecd))) (q (q (w 0x8c49687db0b06 0x112039ce3b008b 0x2cf403988d50bc6 0xeca022c023125a) (w 0x160c022892f0fa6 0x248a022c023125a 0x8c49680450086 0x24bc8298a02808b)) (q (w 0x2cf448b80450be6 0xca41d98023125a 0x24b402189230b06 0x10c49187db0046) (w 0x3ca011c023125a 0x1c1479640458652 0x296c07d864702a6 0x784485861307d6)))))) (q (q (q (q (q (w 0x414c3bf814d1b8e 0x24842bc8a03070e 0x8c48f88ed0012 0x1ef2039c92d0f5e) (w 0x248c5d885c71f6e 0x8c48f878d00e6 0x248a022c67f008a 0x23ea039c2e301aa)) (q (w 0x3b243248ba509fe 0x2963ef81f50af2 0x15433f8d610392 0x2cf44968023123e) (w 0x172053c045122e 0x2cc457d833d04f2 0x1e345018bb10b8e 0x29c057c9230157))) (q (q (w 0x11448b8055123a 0x8c48f89191252 0x357407040458cb6 0x3dbc43840a7941a) (w 0xb1c0538099013e 0x18940a387c1166e 0xc746b040b391da 0x22b405989210392)) (q (w 0x18d426d81c5039a 0x24bc33f85c70c66 0x2a448b80ad1196 0x2f6011891f008a) (w 0x2f4064c0431259 0x13fc2bc8644817b 0x26f415940cd8c22 0x36ac3bb857905ca)))) (q (q (q (w 0x1f5406686110cfe 0x248c022892f019b 0xccc49640d1817a 0x356011891f0012) (w 0x1f4c47589ff1239 0x143c004892d0eda 0x2f449180d11242 0x8c48f8045125e)) (q (w 0x243098920808b 0xaca05ec023123e 0x1c0c46987d5130a 0x2449080f70d6e) (w 0x2c4968023123e 0x70428080be81a3 0x53421c81e11c2e 0x2f41c39053193e))) (q (q (w 0x1adc32b88ed1406 0x15e407b877b0f5e 0x2449080a5122e 0x2c4968023123e) (w 0x24a40578045124e 0x247c48e865b1232 0x2acc48f40af8046 0x136c05940bd8046)) (q (w 0x232c51c86331242 0x171c31a81c50396 0x3a52059c023123e 0x2cc45640bf88aa) (w 0x245c2078923017a 0x24bc05489f701a2 0x2be0228927015e 0x11544d98e7f11dd))))) (q (q (q (q (w 0x143c004892308be 0x247c005892d1242 0xaba059c9170046 0x5e3bd80171656) (w 0x21c402c8ffb1455 0x1ae432b80171f0a 0x15f42168c630ef6 0x1ae402d80b3002f)) (q (w 0x14dc0228927015e 0x1ae402d80b3085a 0x1144938657015e 0x10b435c865e808b) (w 0x414c5fa4017802e 0x1be43818059925e 0x2f6381892e815f 0x8c48f80bf015d))) (q (q (w 0x8c05f891e815f 0x321449740d7922e 0x95a079cb310f4a 0xaac22a80f30dd2) (w 0x2bc35080d720e2 0x195c02285f3122e 0x8c48f85c70ef6 0x1cf45d581c081af)) (q (w 0x2a047e88857038a 0xe9415689151cc2 0x24644948291046a 0x2cc43c68bb104f2) (w 0x8c48f80a90b8e 0x195c3509071044a 0x2e8c46540f3864a 0x3dc07f818f0566)))) (q (q (q (w 0x3f441f081c50a6a 0x1be45fa8df5091a 0x9e4192891501e6 0x17f45988bb1069e) (w 0x35c054878d0bee 0x17cc48c89290b8e 0x5c48e877b008a 0x99a00bc023123e)) (q (w 0x1dec32b823505d6 0x3ce3ab847481af 0x3cc3af85b31265 0x35c11d82ab055a) (w 0x2cc429085d51196 0x1bcc378892f0566 0x17cc47686e901a2 0x248c011891f008a))) (q (q (w 0x1a7c2198ef3002e 0x3463bd86570d42 0x398c74a8eb70439 0x19cc33a80411f9e) (w 0x195c34f802301a2 0x15e46aa40418ef6 0x5c49180450be6 0x702068c0410e8e)) (q (w 0x2df448b813303e2 0xab43e7892f1626 0x34448a823b0556 0x1d0c08a8edb1196) (w 0x3bcc35082250082 0x1dec32b80450be6 0x5c4918023123e 0x191c38f86488083))))))) (q (q (q (q (q (q (w 0x3b6c465857903da 0x8c48f80450be6 0x34602080171246 0x1f7c0cc87210c95) (w 0xe1c48b90430e0e 0x23b43d78bf500b2 0x5c49180450be6 0x34474a80410df2)) (q (w 0x5e35b8041017a 0x15dc5888c670879 0xe5405c40418ee2 0x5c49386fd17ea) (w 0x245c1c88bf480b3 0x5c49386fd00b2 0xf84271844680b3 0x2f642489148173))) (q (q (w 0x192455c81ed11a9 0x17cc2bc80a5074e 0x296011891f008a 0x943f88f0315e9) (w 0x17142278513031e 0x324c1f084e31cf2 0x2cc420c82790d16 0x17f42e38bb103be)) (q (w 0x3463c686b10bee 0x144c22784191eb5 0x14d42978c470926 0x1ac45988d110dde) (w 0x1a54735844c81af 0x2d4425c84b50dc2 0x35c2e885991dde 0x20dc41d8899105a)))) (q (q (q (w 0x1ac41aa836306de 0x89462c40d78f1a 0x1edc82986950242 0x1ebc4138271070e) (w 0x12fc64340f38f1a 0x3ca081cc931e2e 0x57c25c8f670a5a 0xdc55c85d10206)) (q (w 0x1f7c48b80d71e6a 0x1640688923014a 0x24a4039892d0d62 0x196c011891f1232) (w 0x5c4938549008a 0x17cc2828da480b3 0x175446585c71246 0x248c2ba8023123e))) (q (q (w 0x16448e80450b8e 0x22b2039c023123e 0x14d40e680ff093a 0x125c44086031fa2) (w 0x3c5c41b846b08de 0x245c62185491252 0x4104011891f00b6 0x2cc413c805b122e)) (q (w 0x196c3c680730f52 0x249c02c891d008a 0x51c4c74059802e 0x7340e588ad1196) (w 0x235434d407391da 0x1e340ed80a59196 0x11a48198c8c81e7 0x1d1c33c803508ca))))) (q (q (q (q (w 0x1b1c1ff85210eb2 0x29941ed403591da 0x17cc4768523006a 0x1644978a23008a) (w 0x215c64940358afa 0x2d747bd803704ee 0x2464494835f116a 0x8c48f85c70cb6)) (q (w 0xa441a34103923a 0x3fc46a81d71e2e 0x167401b8f211d1a 0x23b449482f10b3e) (w 0x171c621892f1232 0x8c48f80a9122e 0x10640128af4820f 0x114422785350a26))) (q (q (w 0xf8442b84e30172 0x41c05cc5c708de 0x1ac43f488ad0206 0x246402185c7125a) (w 0x249c2a480450cb6 0x1640548917002e 0x8c48f8035123a 0x2a4c73d830e8207)) (q (w 0x1243d4835f077a 0x1cec3998e6907d2 0x1a543478f67089a 0x24b4358863b0396) (w 0x12e426e80430b8e 0x8c48f8103097e 0x245c00b8927008a 0xd448e80590152)))) (q (q (q (w 0xd40668922806b 0x5c4938059125e 0x2342838260802f 0x73412f88ad058e) (w 0x68c7e88219038a 0x19fc3588d6108b2 0x171c287865b11da 0xf7c0e486ab08aa)) (q (w 0x247c00489231366 0x2dda01ac9210046 0x1ba47438b5716da 0x1dd474a8673122a) (w 0x45401a89270cae 0x393c22a83df005a 0x10fc48b845f1366 0x17e42fa85c70152))) (q (q (w 0x1aac49185fb1722 0x11448c81c90012 0x8c48f80171242 0x23ac06a891c806b) (w 0x248c490876d0fa6 0x5c01a892d0086 0x4247ab891c80b3 0x248c0ed891f0be6)) (q (w 0x8c01a892d0086 0x29402280171242 0x2cf402c892f0f1a 0x8c48f8035125a) (w 0xb8c0cb8920802f 0xd64658023123e 0x10600584830081 0x8c48f83831195)))))) (q (q (q (q (q (w 0x3baa022c0170b6e 0x379c78b89271ac2 0x317c374865b1252 0x1ce428883df07c2) (w 0xdb41ac8ac70a6a 0x245c054878d0f52 0x24644948b55008a 0x45400b85b70cb6)) (q (w 0x24b448e88cb1db6 0x116011891f006a 0x3b6c02cc36514fd 0x296011891f1196) (w 0x1ba433d813f07b5 0x1eb41ef87591d9e 0x1a9c5af8a2303c2 0x29455c892f0c22))) (q (q (w 0x45402280ff0af2 0x5c2db88ed1db6 0x24b400489211196 0xd6011891f006a) (w 0x2c24493829101ad 0x242c0a3843309a6 0xd7c74a8915198e 0x247c48c89291572)) (q (w 0x5c2db865b0046 0x11630787af0776 0x247402282e31259 0x5c2f285dd0566) (w 0x24b2022c03503da 0x8c48f80090212 0x24bc3ea80ce814b 0x2944908579008a)))) (q (q (q (w 0x1774159891d03da 0x11600b80350bca 0x21ca052c6fd17e9 0x20ec760892712c2) (w 0x2464494868b0386 0x247c00b85b70cb6 0x3363c684b10046 0x33e583804f1435)) (q (w 0xe1c48581470709 0x28bc1ab80cd019e 0x9e42bc8325122a 0x243d489211662) (w 0x2cf4054892d0f1a 0x17741598045122e 0x8c48f80350bca 0xd648e80170b6e))) (q (q (w 0xec41c383a10179 0xf840a385e90a6a 0x17cc2fd8b91091a 0x9e41ab80ab00ba) (w 0x2a43d78ab91662 0x16dc32d89191252 0x5c2f5891f123a 0x11601a89230046)) (q (w 0x12b416d8e310869 0x20ac7bb40ab86be 0x3dec42b88b50422 0xd7c32d8bb10e6a) (w 0x38c205ec4ad021a 0x2ec405e80cd8e6e 0x11448b80bd86be 0x5c2db8023123e))))) (q (q (q (q (w 0x11601a8923123a 0x38843d683df1cd9 0x248c2db891f022a 0x1140118035002e) (w 0x16a40df887081ab 0x17a409f904b1de6 0x1adc2d68679015e 0x8c00b89b11246)) (q (w 0x195c0228115006a 0x21fc2518934815f 0x2e4405940d78bd6 0x2bc35b877b0eea) (w 0x12ac06a834f01ae 0x1fa445681e90776 0x248c2db891d008a 0x8c01a80170bd6))) (q (q (w 0x3a3405c805c815f 0x1e3455c8b31165a 0x674053405d9886 0x7e408c86250022) (w 0x12ac476863309b6 0x16dc3f488ad03d2 0x4640fc80a68167 0x16a40ce82b3093e)) (q (w 0x24b40e481e911da 0x23b400880230086 0x1fa445681e90956 0x72405985f30b6e) (w 0x24bc0118043125a 0x2bc4938d6100ba 0x16dc32d89191252 0x11400b89b10bd6)))) (q (q (q (w 0x24b4011891f123a 0x29fc01a89230086 0x70c3454035808a 0x2ae41af8e94808b) (w 0x21c202ec0170b6e 0xfc425581190296 0x29e0a381d50afa 0x386449080af9632)) (q (w 0x8c48f805d122a 0x2c5c6f5405d806a 0x3ef41e2836106a6 0x2464494891520a6) (w 0x2da42fe85bd0f5e 0x3a540e58023123e 0x72c6b280b38c76 0x8c48f805d1196))) (q (q (w 0xd422080170b6e 0x18ac2f5801680bb 0x17d422c40b98046 0x3f4405389210a1e) (w 0x16dc32d84b50c62 0x2e401a8441002e 0x368206ac023123e 0x234053892100a2)) (q (w 0x18d40e281cd115a 0xd400b85b701aa 0x146011891f0172 0x17d42f4848d08b1) (w 0x24842d4850f0bf2 0x22b403984ab0022 0x18cc0e281cd0be6 0x196c47680510c76)))))))) (q (q (q (q (q (q (q (w 0xd422080170b6e 0x2e402e892f0c56 0x1152008c023123e 0x8c48f81c90d56) (w 0x24a405540518022 0x245400b85b70cb6 0x15240088023123e 0x1745ac401180a2)) (q (w 0x12d41af828680a3 0x16dc31d86351232 0x14401a8073002e 0x3564768218811b) (w 0x4a41ef8b0b01b9 0xa440d080d50346 0x310c3638a771082 0x4540908fd11b02))) (q (q (w 0x18d431d84b5011a 0x23b4494805100e6 0x5c2db865b1232 0x247c02e892f006a) (w 0x14600880b90046 0x1440e486ab017d 0x324011891f0022 0x4402a89168023)) (q (w 0x4601a8023123e 0x3d5a028c50f1771 0x245466385f301e6 0x2b2c3ed88eb0ee6) (w 0x2cf43b086cb122e 0x247c00482d7125a 0x4449180350046 0x17942ee82b280bb)))) (q (q (q (w 0x1ce0088923002e 0x21c2046ce3b002d 0x23449786a71b72 0x248400889231546) (w 0x23646a803500ba 0x50443883ff1b11 0x23205cc4ef1416 0xd4011891f00aa)) (q (w 0x1cc64680b8811b 0x2a8c04685e50bba 0x248c02e89210aea 0x23b400b80350022) (w 0x24bc1978ab88023 0x31cc02d87d51c4e 0x21c404384610f0a 0x5040a690911ad2))) (q (q (w 0x382469c9063081a 0x32342778a0b0c1e 0x16dc2f285dd0566 0x15f4008802311da) (w 0x116c2ad401783da 0x35a40a3816f1216 0x338400b81ed0afa 0x16c0578916802f)) (q (w 0x8c48f80171246 0x376c6a18cf0806b 0x1762be80110046 0xd7c45a8f811c41) (w 0x245c05380738b8e 0x8c48f80350152 0x5c4918011124a 0xd6579806e802f))))) (q (q (q (q (w 0x2c12037c10d0511 0x83c41188391ece 0x14d452683630056 0x171c0398e211412) (w 0x10c4968fcd181a 0x24a43d780a9122e 0x4449280f91232 0x8c48f8017123a)) (q (w 0xac17c8d06811b 0x2934606853508ee 0x2cb47e686eb0dda 0x171c4968b311572) (w 0x3e448c89290086 0x247c48e8011124a 0x23449780a78046 0x282448f408d802e))) (q (q (w 0x2be00889250046 0x24947e686af05d9 0x2d0a05cc91d0022 0x1f6c30981db01ea) (w 0x248c2bb80170082 0x2ea41594041811a 0xd7c60140bf974a 0x3562958b5c8193)) (q (w 0x35606a8c6d0a5d 0x32417c80dd85ee 0x2ce4207890a8193 0x11dc4158d31004e) (w 0x32d420e80c91e9a 0x194c020892d0dba 0x247448f89191252 0x44492802301f2)))) (q (q (q (w 0x5c05c808d1246 0x109459c4041815e 0x21846988001004e 0x144423b883d1056) (w 0x2ce2079c7391aee 0x2a4a081c44f0966 0x1f8c02380490622 0x40c013820f1046)) (q (w 0x35dc335827701e6 0x24a439e87390a26 0x24742a4891f1232 0x44492802301f2) (w 0x249c005892d015e 0x3ce00b80b90082 0x20a44038f11021d 0x14bc0c4866b1a62))) (q (q (w 0x24947a1802b01f2 0x8c48f80b90022 0x43a081c017123a 0x201c549838d1a46) (w 0x83c41188290fde 0x1ccc33084891186 0x62449481030e76 0x24940798f430056)) (q (w 0x2474011891f0022 0x1c0874103802e 0x29ac4028863084a 0x31606280c6820f) (w 0x2ce408380010849 0x21dc53184ed018a 0x3d34535883d10c6 0x1aa418c8e88818b)))))) (q (q (q (q (q (w 0x1f543818a130f96 0x103c124892f0c22 0x2b9449740c78ef6 0x3a7c26f831f115a) (w 0x194421180c5018e 0x14bc2db81030cde 0x246449480f31e86 0x24742a48189123e)) (q (w 0x44492802301f2 0x24b4057808d1246 0x2e402089270016 0x3746014041802e) (w 0x247c1af8b5b11fa 0x44492802301f2 0x5e02080170172 0x7c43ef8bb3017d))) (q (q (w 0x245c2bc808d1246 0x5e0468923002e 0x1f6c3678cff0551 0x1912020c2b30016) (w 0x11f42ee82a90c16 0x8c020408d8a0a 0x1b3c046871b0022 0x2c00882d70a0a)) (q (w 0x247c004892d0fb6 0x2e00b89210046 0x2449681091239 0x5c4908023123e) (w 0x17e417a400b8016 0x110c7278e87140a 0x245c297807307de 0x3f34359805b04f6)))) (q (q (q (w 0x10c2e3892d0392 0x2484287800b1246 0x24644948189002e 0x8c48f8011124a) (w 0x24b476d8ee48017 0x15241dd843f0012 0x232c011891f0baa 0x2e40e440178016)) (q (w 0x245c59e8055125a 0x1524011891f002e 0x3b9455f8914802f 0x245c00588cb0652) (w 0x42c7724041967a 0x232c011891f0082 0x1a1c02e40418016 0x1aac7e5877b085a))) (q (q (w 0x24b400b89210022 0xde448f40438082 0x16c00588cb0046 0x5345fe891480bb) (w 0x1ddc00588d50f52 0xb0c09980171242 0x249c7e585b70ca6 0x24bc3088c811b56)) (q (w 0x44492805b00ba 0x10449680171242 0x23542ea8b5e8083 0x3e400588cb0152) (w 0x8c48f8011124a 0x16455c40418082 0x247c02085d51db6 0x10600588cb0046))))) (q (q (q (q (w 0x18ec26e8c0d08a1 0x249448c891d01f2 0x8c48f85c90022 0x16600588cb0396) (w 0x15f451180b3125d 0x5c490852f0a1a 0x72c011891f0b92 0x164220800b1196)) (q (w 0x24bc66a818a80b7 0x249c51986f9054e 0x51c2b1840f085a 0x17cc26d857d0086) (w 0x23b449480ad0c76 0x248400889251232 0x8c48f85c9002e 0x16400588cb0396))) (q (q (w 0x16c1f680411246 0x8c48f8011124a 0x232c6b280411246 0x247c02089230016) (w 0x29c05440438046 0x248c021891700aa 0x106011891f0082 0x2a43ef80a71245)) (q (w 0x8c48f891700aa 0x2cd449740438082 0x8c48f87d51c1a 0x10c020800b1196) (w 0x72c2e480b28083 0x248c6b280590882 0x10c011891f0082 0x342202ac00b1196)))) (q (q (q (w 0x1ea4056863b0f1e 0x16c1f680551c1a 0x248c2e481cb1aca 0x246449480430082) (w 0x8c48f8011124a 0x2e00b800b1196 0xe348164011866a 0x3940748a1b105a)) (q (w 0x2f0200bc2db000e 0x14264830b0a2e 0x211c15e4023860a 0x301c6748ff50083) (w 0x8c48083c30782 0x1468f8bbb082a 0xe540354043860a 0x1bec30084c280ab))) (q (q (w 0x2dfc3d44059863e 0x2b7c8368f7a80b7 0x2aa202ec35f1886 0xe3c64d406b82ee) (w 0xe5400c9008811b 0x2a62e38954814f 0x38c4583838d00b9 0x2de44aa405d85b6)) (q (w 0x1a8472386a4815b 0x2ce06b81a8815f 0x25644aa800912ad 0x542028bc28173) (w 0x41a410981fc817f 0x2ae4242886d0cc2 0x3da46208afd1a6a 0x434287835f0f1a))))))) (q (q (q (q (q (q (w 0xd7c5618d4b020a 0x31e193800a818b 0x3faa06bc58f1041 0x30cc64e40dd83ba) (w 0x21ac23b809706de 0x1e340e68c610096 0x25e169800a8097 0x337a079c1250015)) (q (w 0x17cc72240f9a136 0x41e46f88d68207 0x18d2084c0b11341 0x862087c5c505e2) (w 0x46638781f91ace 0x27ac4d68a3112b5 0x1ec4d5412193ae 0x40f404141259376))) (q (q (w 0x1e4005412993fa 0x4b619c800a80f3 0x2b0a097c5e52101 0x1ec4a9405b80b6) (w 0x173c3d6413f92b6 0x16bc07c414586d6 0x203a07cc57d0a92 0x37cc75d414b8c4a)) (q (w 0x24145f38a3d0cba 0x1dd41d487c70f2e 0x2a0a6c7d70e06 0x5360a6814f8d82) (w 0x26aa0a9c293160d 0x28f20afc9d70d66 0x1ffa0c3c7c7034a 0xe7c1e5418b8c46)))) (q (q (q (w 0xac828418f8fae 0x286c0ccc0cf032f 0x16fc2e882e68337 0x1bac0f986dc833b) (w 0x1bec84380a08343 0x1e343dd8a030dfa 0x2124067868a8143 0x6961ec890a8347)) (q (w 0x56a0d4c7d51bed 0xf4c839415b806e 0x726369800a837f 0x77e3bb8147121d) (w 0x2c8a0f1c6110405 0x184c0c541e58f36 0x5a63ea81688317 0x15a095c12b1219))) (q (q (w 0x160412e405788f2 0x3be3bb80ee83d7 0x345a0f7d0650d79 0x1ddc17241f18b12) (w 0x80e3bc832c83f3 0x324a107c6d91e2d 0x1dd405742138db2 0x86635686e6815f)) (q (w 0x25e210ec5c70e01 0x106c02c42218f1a 0x88e35883e480b3 0x2d9a116c6b307c5) (w 0xb24005423588e6 0x946165800a8477 0x2a10ac2150015 0x1aec00542538d92))))) (q (q (q (q (w 0x96e361800a84af 0x2a12ec2d50015 0x934005425f8582 0x91e123800a849b) (w 0x2a045c08b0015 0x244005408f811e 0x216042800a8123 0x2a03ac0750015)) (q (w 0x8bc005407d80fa 0x8ce119800a845f 0x2a118c2310015 0x86c0054217842e) (w 0x226044800a8437 0x2a125c24b0015 0x46c0054245848a 0x2e127800a8237))) (q (q (w 0x229a073cc5b01cd 0x3cc33c424f9216 0x63c4484115822a 0x1ba47bd8b31069e) (w 0x19e43398207042e 0x25c1ee83ab022a 0x986008888e831f 0xeac08a827788aa)) (q (w 0x29e4198427987ba 0x63c2db854501fe 0x19e410383db03b2 0x4540a280210ece) (w 0x22344a386e90756 0x121c24083dd04f2 0xc4c447418f84a6 0x19e43748207031e)))) (q (q (q (w 0x9e44468767128e 0x94c08a8481090e 0xf6412783dd0756 0x15f40488464831f) (w 0xeac44581c903b3 0x31dc75d424f87b2 0x121c23d83e7034a 0x221c12786b30902)) (q (w 0x40c8314279831e 0x846d38ccd0a7e 0x69475d84e71d02 0xf641d58279111a) (w 0x1204243847b07b6 0x40e0c7824f0882 0x223475d83e718ed 0x11ec08185730af2))) (q (q (w 0x93c3598481090e 0x40e034818f110e 0x25b213cc6fd0771 0x9fe4b9896b00f6) (w 0xa1e04881c908c9 0xa2612987670cf1 0x22ac08180431139 0x2c048808b1116)) (q (w 0x2bf41068af7044a 0x1ab456182b11112 0x14a414488870ca6 0xf741d58885079a) (w 0x44447835f001a 0x31c451811b05b6 0x2a12081c12d1342 0x2bf444383e70192)))))) (q (q (q (q (q (w 0x20c44e818f049e 0x229a148c2db06be 0x221c44584e513ba 0x223414886ad0d62) (w 0x228c4d0835f0206 0x31c08d812d111e 0x341ec83ab0022 0xa463ba8d328207)) (q (w 0x22c3fd84db0231 0xa1a08cc1891152 0x20c44e42878b12 0x221c3568293849e) (w 0xa8436382768543 0xf64143888d0882 0x77c44e42a18756 0x221c35682a78106))) (q (q (w 0xa1c44682a101e6 0xa4445283db0756 0xa9a150c3dd07b2 0x221a153c3d907b6) (w 0xa9c35586ad022a 0xf6414888a50756 0x1c541d6411587ba 0x223c3a186f30e46)) (q (w 0x19e433b8e9908c6 0x1ab4443809108aa 0xa4445283ab0d56 0x45415083dd07b2) (w 0x223208ac4410526 0xf641d58115050e 0x1fac616883a822b 0x82c0cb80e50b9e)))) (q (q (q (w 0xa4657e8ac3041a 0x1072149c35f04c1 0x1e3c2b98a810daa 0x2f0439f8c27113a) (w 0x194c6868885079a 0x173c7fa42a18d62 0xa82153c0eb16ba 0x82c44283cd0522)) (q (w 0x2bf410682a701fe 0x194c16d82b11586 0x1a42148c5290d62 0xa44150c457044e) (w 0x1ac406388a30526 0x194c45381151116 0x3a5408c88a28553 0x17b444e87e91d0a))) (q (q (w 0x424c11b81a7111e 0xf6c1d582a90e9e 0x1ac4240848708f6 0x46645381151116) (w 0x81c374831304c1 0x1d9c12982890ce6 0x22920d3c3dd0756 0xf641ee81191e3e)) (q (w 0x15140d8889c846f 0x6c61d587410ef6 0x392c3dc89111139 0xf740d8869f0df2) (w 0x6c63c683d907b6 0x95412f817f0205 0x40e45284810e26 0x21bc7ac89811e69))))) (q (q (q (q (w 0x1f8404b872b0dd2 0x3d1c13c81031642 0x48c0d888a50ca6 0x22443c68e810042) (w 0x1e0444283cd046e 0x142c0d388870d66 0x1104240862b08f6 0x166a081c8ab09ce)) (q (w 0x1e3413c82930522 0x229432981191122 0x69c44386b30c56 0x1cc400887e08233) (w 0x6c426d80e1051a 0x2e3c010812303d2 0x40c448825d0116 0x1e0408c814f046e))) (q (q (w 0x40e31581a7110e 0x10c0b38bcb1149 0x222407f86190faa 0xb6c40689451832) (w 0x14a41d5888514fa 0x22742cd836b0d66 0x843598793034a 0x40c45385851192)) (q (w 0xeac1ec82871116 0x3423d84870902 0x8613081a7110e 0x46a081c8f31121) (w 0x242c40940218042 0xbe45994119914e 0xf9c2e38a4d1c42 0x221c0d2c6b302cf)))) (q (q (q (w 0x118a0c7c24f031e 0x222c04881150206 0x171c1ec83ab0d66 0x63c44e80830d56) (w 0x84446811b001a 0x40c13b88868207 0x63c44e80830d56 0x3408d8021111a)) (q (w 0x11ec24384810232 0x86010800d07b2 0x86010812d1341 0x1c0c5e883d90d3d) (w 0x40e0a7889107ba 0x2ad208acc331085 0x18d431d84b5006e 0x94410b800a8233))) (q (q (w 0x69e2828348831f 0x15920d8c25d052d 0x99a11bc56b08a6 0x842127c25104be) (w 0x1fbc09d88230006 0x2fb41a8835b0fe6 0xc3c11482fd05fe 0xe16d830d1092)) (q (w 0x5ba09dc5c71169 0x16242c842298122 0x7242334255801e 0x54010425f8122) (w 0x19da00ac01f0036 0x372a00dc6f10802 0x274c2c1853d0eb2 0x7e3b384010bc2))))))))) (q (q (q (q (q (q (q (q (w 0x2c72130c51b154d 0x1d9c200853d0eb2 0x2cec4e642778d56 0x9dc2c089a90d62) (w 0x1d9c1308479003e 0x84200fc5e10802 0xb7457682fd0056 0x846412883706ae)) (q (w 0x9de0a1813d0041 0x1cc20bec17d213d 0x5f4127872b0f86 0x3b401085231442) (w 0x11a408f83f9094a 0x241454b84fd085e 0x3aea076c1c90122 0x5f651182c50a42))) (q (q (w 0x1a8a13cc35d1dc5 0x3f2143c4310466 0x7c42d88103027a 0x1a8450887591912) (w 0xa1c3ba87af154a 0x86c56d40fd8e06 0x702081c2570cae 0x2b5a0f8c56301a6)) (q (w 0x237210dc3f70d8e 0xa140bf4289957a 0x17c032800b01b6 0x3c283807704ba) (w 0x5e47d1802080bf 0x1960de81c102ee 0x1de07f81230511 0x2842838a8719d9)))) (q (q (q (w 0x275c56e81a11642 0x291409280910392 0x9c437c82231356 0x31c4ac838f0dc2) (w 0x276c4c583bb0fc2 0x20c4dd878d0f5e 0x286331812d13be 0x11dc02880610235)) (q (w 0x262c13d8f6900b2 0x26ec356878d13b6 0x29a435889ab00f6 0x19fc09689df0142) (w 0x23433140618f42 0x31c4ac898b0143 0x220a030c11b00c2 0xf046038d1f02a6))) (q (q (w 0x36e1c682db019e 0xbe017802d14f1 0x2a22092c8370c79 0x12e42aa415386ae) (w 0x1acc75e417f8aae 0x2c04889ab0d62 0x1aac08d90a3040e 0x1844f0812d13be)) (q (w 0x31c4ac801112e2 0x2bc3a28cc28343 0x2be010851f1b8a 0x112c42f86d5091d) (w 0x2eec20a87f5089a 0x8407180af13b2 0x244042816d1356 0x262c005806900f2))))) (q (q (q (q (w 0x1dc1af806113c2 0x68404189bb05b6 0x428c787802b040e 0x152406389590236) (w 0x444b8812d13be 0x2514444804280ef 0x53c4d589d713b2 0xac03b81c904a6)) (q (w 0xd7c16d90a31e1e 0x31c4ac89db0236 0x684041801112e2 0x8a021c12d13be) (w 0x2f1c4ec4023860e 0x94c0a789ab13ae 0x1bc475d40778392 0x217453586770962))) (q (q (w 0x23740cb80c1047a 0x206c0e2819103a2 0x33a4134807f0b6e 0x275c75c805d0fce) (w 0xac1c38133026e 0x2c1c5be894501fe 0xd7c16d90a31e1e 0x39dc03b811b048a)) (q (w 0x31c4ac8043044a 0x1844f089db1316 0x3022021c01112e2 0x145c01b87ab02fe) (w 0x21f4030898b1e0e 0x444b889db1e3a 0x1fc42878f4480bb 0xc2c403805d0222)))) (q (q (q (w 0x262c10589451e3a 0x428c015835f13b6 0x6f202ec01112e2 0x325c11e85d302c6) (w 0x1ac45af89ab0b6e 0x92c041850f1c66 0x5e41d781c5049a 0x37144ec80ff11ba)) (q (w 0xbf41e0805d13ae 0x2c9c0e3835f05b6 0x31c4ac88bf056e 0x4b44ef801112e2) (w 0x93c12e82470236 0x27840218251120a 0x3bb40de407780c2 0x12f42e989ab0e6a))) (q (q (w 0x26ec15f801b00f6 0x275c6e289d900ee 0xbf41e0817900ba 0xb6c85183af11ba) (w 0x2c9c4ac81c5038e 0x31c125824d06be 0x97445f82470236 0x10c15b8251049e)) (q (w 0x1844f089db120a 0x39c200dc01112e2 0x1d468240398072 0x1761c880a48087) (w 0x186376820b0cd9 0x1d60e48703050d 0x1de0a7822f0f3d 0x1cc2052c24f0e59)))))) (q (q (q (q (q (w 0x2be12986f304a2 0x7e40d489bd1295 0x13d437b40c18af2 0x94c079867681c7) (w 0x18447018ad881e7 0x2a8c01041638eee 0x5840d5416d9b72 0x297c5ba83f90bde)) (q (w 0x18440e4825f0122 0x1a9c28285750eee 0x228410c416183da 0x26120bccbe31466) (w 0xa0415241918d6e 0x520d0c7031f4a 0x13d400a41ab8262 0x53c04b865d147a))) (q (q (w 0x1cb20e8c70311a6 0x363a10cc4ff0dea 0x176c00a422f8b0a 0x8bc709864909ea) (w 0x52117c58503ea 0x8f618483cf174a 0x8f20f3c56d03ce 0x185c00a423d8ada)) (q (w 0x4bc00a4247879e 0x4be0fa8ba51766 0x8be1178e13048d 0x2a42125c1f50b0a) (w 0x360a126c2170de6 0x21401042718b02 0x425c4b6408580f2 0xa1e00d89c8850b)))) (q (q (q (w 0xa264aa808312ad 0xf9c037841d037d 0xb6c68f80030ca6 0xe1c42440039092) (w 0x1cc2e380aa80df 0xd2c69b85608157 0x1ddc3e487cb0eaa 0x2f4039895a837f)) (q (w 0x171c08c40bd8152 0xa46238828d86be 0x46c06380bd12a5 0xa4e0638e10817b) (w 0x98e131885d0029 0x20c05e86e30155 0x115408d40bd8236 0x2f605e86ab1fbe))) (q (q (w 0x14d41a780ff0165 0x171c1ef887f1c42 0xa5e06389548167 0x10ac5a38d151501) (w 0x1fc6de815b0712 0xb6c68f835f1a52 0x1ac478790a30056 0xe1c6bd826282b7)) (q (w 0x23640cd825d0116 0x7140e681cb1176 0x428c787814702b6 0x260c4e080c712aa) (w 0x4620adc9bf134e 0x4664c1883317e6 0x56e05e815b0235 0x35fc59f82130739))))) (q (q (q (q (w 0x1fc6de89fb15a2 0x2742152c6b1082a 0x2eec3fd802b0c62 0x31c4aa90a31e1e) (w 0x270415281cd0396 0x26e408d86b11306 0x269c4df87af02b6 0x1ccc15840bd817a)) (q (w 0x21b410980450f4a 0x56e16d8e310d62 0x56c2cb80b71829 0x23440f48d7b01be) (w 0x9740458a571b26 0x136c26e84e71166 0x25dc4b385c50c76 0x56e35881670b8e))) (q (q (w 0x21fc059819f051d 0x94437982170cee 0x1c2c72442a584a6 0x2cdc0e0826701a6) (w 0x1ebc6258147075e 0x364c468877711ee 0x56c0e282a514ae 0x1ac4142816712e6)) (q (w 0x2f44b6896b12ea 0x3d2c29c40bd8236 0x56e1c48f1d0856 0x428c1af807f0786) (w 0x99c156800a8553 0x7040428269049e 0x1f041c3842b166e 0x16dc42481470c4a)))) (q (q (q (w 0x196c1298e3316be 0xd7c4e4890513b6 0x428c1038edb11ba 0x32483942699e1e) (w 0x71413489d707ce 0x428c78781050552 0xd7c17980c712b2 0x20c4b889db1316)) (q (w 0x26ac4ec811b0d62 0x5205ec0bd1376 0x7e407181ed07a2 0x32630887d50af2) (w 0x9a676d80bd119e 0x1f542bc806f037d 0x9a456186110012 0x1be05e835f018e))) (q (q (w 0x2f241ba81430cf9 0x3a2c3e58813077e 0x18640aa81ed0faa 0x2b0c42483870287) (w 0x3b6c408800906be 0x9a606380b882ab 0x2f4315806f02aa 0x2dc00a406f8236)) (q (w 0x2fcc7b288d882ab 0x6fc45d83870192 0x18443ea85791cba 0x3fd20dfc06f017a) (w 0x26e40c481432036 0x169c52387fa8287 0x4041548193038e 0x2b0c01581430842))))))) (q (q (q (q (q (q (w 0x27043c0835f2146 0x1ac44dc8bbb1306 0x26fc0df82970236 0x1be05e806f134e) (w 0x364c28680f31635 0x23440b184a30952 0x253406480e30bde 0x7e406080c70b6e)) (q (w 0x13430887d50af2 0x1bc4b680bd0f02 0x11544ad406f8022 0x25640e480bd80e6) (w 0x306063806f129a 0x8a4314811f1919 0x342b4814706e6 0x1022079c1d50afa))) (q (q (w 0x8a208fc2db1c62 0x58e099814383aa 0x15246cc88e30155 0x6fc76d88d0837f) (w 0x3ce060806f01e6 0x366446e80ed02f9 0x1bc2be80f312e2 0x4cc29c40c18182)) (q (w 0x3ce0b0864c81db 0x3428287d51b56 0x1bc06085750c22 0x15d428280f28183) (w 0x3ce30887d51b56 0x1e0456180ff0815 0x25b20b0c955028e 0x9ac0ad417d86be)))) (q (q (q (w 0x72c5788dc90202 0x2bf40b0802b11b2 0x31c4aa817d1586 0x56e4b689831382) (w 0x5860a9820f07f5 0x26fc037815b1375 0x3403780f30182 0x31c05582888183)) (q (w 0x20c4e48083139e 0x56e22a89ca81e7 0x1b8c500849715fd 0x143c13d89b30276) (w 0x72422082f302b6 0x278a0adc6ad06be 0xa1c0ad807308aa 0x30403781c901e6))) (q (q (w 0x9e40f6881081e7 0x163c048825f086e 0x1bc3ea81c90a0a 0x32a079c0c101e6) (w 0xa6c0388b07052a 0x20ec3fc81cf044e 0x3d140e187e3103a 0x1e4471880c7129a)) (q (w 0x3f4462384990e6e 0xb457f810500a2 0x3b6c4d98e4f1402 0x25dc238844104f6) (w 0x25c435685c70a1e 0x25d4026828512de 0x304037878101e6 0x23640e58118805b))))) (q (q (q (q (w 0x18bc718405192da 0x1bac45a407180fe 0x2a0415f85cb0197 0xe2449f817f00e2) (w 0x66c0cb82a713a2 0x3c3c68f8bbb0056 0x31c4aa82db2146 0x27041af80510312)) (q (w 0x25b44dc89bf1306 0x3ce01689bb0182 0x3ce07980d700dd 0xb6c15f807105c1) (w 0x1c678790a30056 0x26ec0288189052e 0x35c4b689b91382 0xb44df80f30d5a))) (q (q (w 0x9f2016c06f0182 0x46a037cb5f07be 0xda40fb402d805a 0x3065618a7902a6) (w 0x77a016c0110059 0x3ce84284330eb2 0x2440ec83ff01f1 0x2e0c119842d04b6)) (q (w 0x56e22a89588233 0x18943e080bf08f5 0xe1c72d83bf04c6 0x2df458385b70266) (w 0x115410388dd00de 0x3b6c1af815b2146 0x3dc844814f001a 0xb46e28231044a)))) (q (q (q (w 0x2d040548b5e817f 0x3545ad40a992b2 0x26ac4eb83e70d66 0x428c78786e30156) (w 0x2a20adc35f05b6 0xd7c0ad80a9818e 0x240a05fc549017e 0x35aa0bec2311422)) (q (w 0x1d0c59282170de6 0xc341c38c4b185e 0x1dc1128b9b05b6 0x343d786571b8a) (w 0x5fe01687030eea 0x25c40bf81a512e5 0x3e205fc0bf12d6 0x2442be820120c2))) (q (q (w 0x1c0c13a8075029e 0x2fc6328759085a 0x53c22a40bf805a 0xd7c01680a902ff) (w 0x220c718842a8153 0x143c71a86b30272 0x1394082810d0106 0x56c18282db2146)) (q (w 0x5fc0548471095a 0xb41af82870b8e 0x31c05e40a9817e 0xa1c272814f017b) (w 0xb4054844106be 0x1fd453b40a9817e 0xfa41f081351c62 0xb6c7a2852f16ee)))))) (q (q (q (q (q (w 0x2cec2078b9b0962 0x1acc4b989f71b8a 0x143c4bb896712d6 0x2a4529410592de) (w 0x1ad41f68c908273 0x36fc0e188671126 0x4e47a2852f023e 0x143c2e381050882)) (q (w 0x25dc4b8828512de 0x19fc05f80a912ce 0x13fc00a40a9805a 0x1d4c0d09085017f) (w 0x234c3ea86111796 0x78c1288218820b 0x1a843a987c50406 0x53c38187750462))) (q (q (w 0x16dc48341398faa 0x1f5484489f700de 0x1acc06a8a8480df 0x7b403789cb07ce) (w 0xd7c8518f0f040e 0x41400489a90482 0x1f1a037c2db001a 0x14140d08281075e)) (q (w 0x1f54381877500de 0x414004813912ae 0x34016814f0152 0x53c0548105009a) (w 0x1be016800d0f02 0x18cc3c585f30e49 0x136c37485c70f4a 0x53c0a6865d0e52)))) (q (q (q (w 0xb404b87d70e06 0x1f640e8409780de 0x46c016806f012e 0x27c11d80e080df) (w 0x1dd4668409783ae 0x1dc3a98de88153 0x2c3440140d58eea 0x38601581110336)) (q (w 0x1c41058105802e 0x20bc0a487ea8273 0x53c381817c8293 0x22c6bd414d805a) (w 0x70412786a10abe 0x3cc2ae81b904c6 0x66c1c38ca903aa 0x428c00687af028e))) (q (q (w 0x1c0c02881891e1e 0x5344aa8775029e 0x52c037896d1376 0x4e47874051805a) (w 0x19fc079c3212146 0x26e44dd89c1005a 0x1bc063895500a2 0x4e6008896c80a3)) (q (w 0x2c7a028c06f00a2 0x15745ff80a9049e 0x53c38187750c32 0x144037c7d511a6) (w 0x14608d800d005a 0x2a671884d10275 0x1f5446981910029 0x66c851413b8e06))))) (q (q (q (q (w 0x9b4028414b9e1e 0xa61b28028829b 0x18e06980630879 0x3c3a014c1cb0051) (w 0x4168518029020a 0x11b40dc80771649 0x217a0adc00d0e06 0x49c010417d9012)) (q (w 0x6460f48d7a82ff 0x6960e4809115b9 0x11a20dfc35f0b55 0x38b410941c38392) (w 0x359447441d19662 0x18ea0efc97d138e 0x165c00a41f98b8e 0x64406f810f016e))) (q (q (w 0x231c04581e904ba 0x136c27384dd0c5a 0x5344fc854903f2 0x139c26e821c821f) (w 0x271c08786390c6a 0x43e238814d13f2 0x1b840f4c01112ed 0x80636f86db1532)) (q (w 0x7ea101c38f0345 0x349438782670226 0x22cc045825d012e 0x4400681891152) (w 0x139c26d8291012f 0x159c65341f983f2 0x12422541fb90d6 0x1bfc20c8ed28093)))) (q (q (q (w 0x9ac17d87370e76 0x1a341e38e1f0a5a 0x11dc31a81fb06b6 0x18e426e886b113e) (w 0x4520fdc5c50b72 0x2c9c03f8c6b0096 0x55406f41158f1a 0x11c408a40df8322)) (q (w 0x55609c85fd1382 0x137409c89c10229 0x43c0fc81550c72 0x75c06f410f88e2) (w 0x456045825d01bf 0x25aa0aac97f0519 0x269c0aa81918022 0x440ef410f821e))) (q (q (w 0x20cc31d4155829a 0x80c6b28a9483f3 0x2b82101c5fd0a92 0x42c59987ed20f6) (w 0x59c0e8420b94e6 0x7462fb85fd0f1a 0x11400082030415 0x335c41481f90c5a)) (q (w 0x17f42e2847110d6 0x80408781550bee 0x29ca022c10f02aa 0x11480e8b6903f6) (w 0x43c0a6847102aa 0x3ef406380ac808b 0x18ec056c8d906ba 0x5d20fcc14d138e)))))))) (q (q (q (q (w 0xe2c7b1810104de 0x7e41e181590c5a 0x444b6835d15e2 0x33542fe8869102a) (w 0x16f42e689831382 0x56646c814d138e 0x5344e380ad0c69 0x43c02281590272)) (q (w 0x1cf455e8190808b 0x269c46b821f162a 0x52022c10f008a 0x9746bd80df09f2) (w 0x31c0558964815b 0x3ad40a689f90a92 0x3c9456140df829a 0x1efc424800308ae))) (q (q (w 0x2524589838f009e 0xe62e82db1bb2 0x1b7c36d86e11531 0x43e58c80de809f) (w 0x5660de81770109 0x3441f0886514c5 0x2cb40e88167014e 0x152431881a3072a)) (q (w 0x25a068cb2d08e2 0x34431984db09ce 0x171c0f48a5701be 0x26da04bc10f008a) (w 0x1f9a068c14d1632 0x21244058535005e 0xb6c23880cf1d1e 0x3440c840138026)))) (q (q (q (w 0xe3c0a54097812e 0x4e40a689c70312 0x25e04b80c712aa 0x25c52b81cb1529) (w 0x18bc00940d1808a 0x235c471838f0006 0x15241dd81cb03be 0x34404b8045029a)) (q (w 0xc0c98a728007 0x37e022809701a2 0x14d4288836714d9 0x42c58a8fa70346) (w 0x25ac4688977165a 0x37c0088305000a 0x25c068800302aa 0x72c09c40038a92))) (q (q (w 0x11404b800311b2 0x1606389528007 0xc52b86ab0179 0x15244fc80aa808b) (w 0x25e58c8045029a 0x99a055c14d1d69 0x2cc1c386730c0a 0x4c1a786e9054a)) (q (w 0x171c55c8b3103aa 0x40e432b877b00ee 0x1aac3158549206e 0xc02280970156) (w 0x554009c011001a 0x8b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,64987585124560023898038325),(2,13422362678),(4,123703179010133),(5,1044931881714614408),(6,163),(8,193),(9,532378297340557854705164394549),(10,14631420108),(11,262474118335225248024327528467),(12,69822679785517),(13,15033172055),(14,549710667369788644338594611334),(15,77077470622645396767055958),(16,9798992004),(17,17614360247762943568253731528771952644),(20,53330743664669),(22,140203169316985),(23,37936842579973),(24,515045625780947561594479673489),(25,123709488275657),(26,653661660662123124269149896708),(27,6376087612),(28,32734795242288337422743018450180448322),(30,41044295902712265871849412552695808073),(31,604183656318778312108790677636),(32,119686054439279543999275037),(33,792721505079361671),(34,532378297340418243116715909173),(36,3837251568591855476743),(37,38387305919400151960002577),(38,9150598488138068787264),(39,8523702337),(40,17114497145),(42,572024226576769071),(43,1040457422635442381),(44,69825901289551),(45,604180029024783562522459824181),(46,69825901109295),(47,574473094970033224507500585013),(48,468429893160837165),(49,69521425910061392343842976),(50,549702807765550169408197017732),(51,123709353992325),(53,968371786956832915),(55,140203236532386),(56,2150183035314595378455077928214556),(57,454916894383153205),(58,140203236335751),(59,135255434215599),(60,1122439),(61,15369674953),(62,13490004103),(63,35737685041184),(64,4685793756448061462810345623232565),(65,66527433515093),(66,1196169),(68,13490004101),(69,1187977),(70,4685932398172464144437),(71,13490069641),(72,1646729),(74,4564091872093458728512109260570781),(80,67704531830833898989215797),(82,9445804952206936850594),(83,14905541226988338339893),(84,16617317568849662182147423314429493252),(86,981872690234269832),(87,140752857989293),(89,554661218047874865082946822229),(92,7896161326732369723446),(93,1040449725718405255),(95,123709689569486),(96,32040223816329534690721796),(97,382843356084346909),(98,314468809722822688579541983285),(99,183),(100,77077507516134644168327325),(101,454914145067212853),(102,67626139557933),(103,34088551882759),(105,126457260597391),(106,140203236507823),(107,17114603721),(109,262469584900340221157644345391),(110,999912929481638033),(112,17613974827505671848963242545522057234),(113,9445746397715736723663),(115,314465183056012789434508877868),(116,10847144912743133528070),(118,25091328610893871687006314351854501892),(119,9408875425917187055816),(120,1013427024684040328),(121,262474119515961000973654482997),(122,1153045214564819101),(123,127008962699471),(124,8523364146483743998084),(125,68010194893606654997430422),(126,42373848456668246602044129121129431188),(129,127008962683013),(130,2150187987074641758446941974732844),(131,8412616103307057635356),(132,9150242665829724356728),(138,119860727357585),(140,127008962699465),(141,52),(142,1108005919353659542),(143,3394583755116994011156),(144,628942456993733378521336307797),(146,38085074315869460088864812),(148,76775940166527386445865045),(149,8043753310768690602117),(150,249),(151,9445746394417134575773),(152,9445881507353825239200),(156,14227767360),(157,1148544913942257870),(159,959366782899519542),(161,972888030967939220),(162,59380137893917),(164,119989651124392437494104068),(165,3099345772447535636508),(166,17114521721),(167,1908967),(169,3959857172),(171,1040450275608510599),(172,8191210140627708854409),(173,9408947490108697198764),(174,117112150016204),(175,8412724213887370338400),(176,30225949688228049144086548),(177,972888030967922711),(180,1148541614803247264),(181,5030569956678113783759648618348597),(182,1031448024156020882),(184,5718905027003175641100),(185,698236568946338024480699547666),(188,20937795367649191050651043086161362988),(190,2662677),(191,117107988775046),(195,5192928283521803768453551821955104),(197,122609976574048),(199,1044961019242528904),(201,418865005472260125),(202,418870503634346005),(203,3099219652964123844614),(204,207992666979528472166406479893),(205,25389729855899471700000789),(206,314468810054900121699791421502),(207,105565801119797),(208,633902378396425620482678194338),(210,118761551667401),(211,8560329705424642711688),(212,9408852908468806017232),(213,77380661308243636475494560),(214,7674638251220450508936),(216,923325894273106056),(220,1148548762098712766),(223,105563585749045),(225,972891882211803272),(228,1908937),(233,8302030245798761529416),(236,1044953324540444868),(241,1148541615004549206),(242,120960977658043),(243,1153045214095122625),(245,9445746392767196111008),(247,8302030241950000717958),(248,569519521424225362099119063190),(249,8187912261),(251,32040223829836485148057604),(254,218259904036963),(255,1148548762098589886),(258,1035942826683719814),(263,4021840609816753848364),(264,14499618278475347378220),(266,11611185285),(267,15369347237),(269,1031443075682607240),(272,69823350931503),(273,314473344080171035315707240492),(276,972888031169265812),(277,32038674285319895036256262),(278,544991085417013256),(279,9445746394417000358048),(280,15503646887),(282,38387305941925298331689004),(283,74357129229057803381416086),(284,70126220505419381507285014),(286,1153045214095122592),(287,17047003262),(289,1035927981531652230),(290,1368229),(291,77379554494590914934702240),(292,8523472967),(293,140752589594817),(294,127008962683053),(295,12483698850),(297,1908965),(298,70126184003809830262341765),(299,15638257893),(300,5030572429837740226421119087943733),(301,15638257865),(302,1450129),(303,118761216090310),(304,9003024538847128756420),(306,571990141984759834),(307,102266259734690),(308,963886876610789430),(310,17114521813),(312,9445746397715535306912),(315,1237124),(316,46733606690845),(317,544985588530061384),(319,864746109674258496),(323,15034138720),(329,1035937873579024438),(333,30239925592079),(335,1013427027905683604),(336,3837386691972967079983),(339,29319550552490896521216004),(344,3837386691972967055367),(354,14430101705),(367,247607957531455678260759904262),(368,232759024621528839717965176836),(371,314468810054886610900305330238),(372,14362878038),(375,74357940935334443680751763),(385,2150173131189781296628164591108116),(395,69821203193877),(399,8523489359),(400,436896996302168093),(401,468430990793498671),(405,802216581217963555740656402436),(411,9408839372927153684625),(418,571994192466255506777087483968),(443,15905554492),(447,2576138398512259912545276376047660),(448,109411205955716),(459,490925348289355796),(465,15905841212),(471,140200551743650),(487,9445746396066469290144),(488,9445746397715736666272),(490,981897982156128310),(491,959377234770149510),(504,7969898751339095310469),(505,2576128493783278118354723858382920),(509,59377990410260),(526,3837386691974577856580),(527,4706058835194243242142126646034496),(531,172881555277442533867509609379641036210196),(533,262473513872351470606270898180),(546,38386567995586860485615637),(554,8560320627847918526517),(555,61026586763311),(558,7896165812187706089525),(566,1148555359436914878),(568,67),(570,1126023616599310493),(578,6107603004),(581,14362001472),(584,468425493705203782),(585,572014332448677958),(586,6174498869),(598,50581897388052),(599,4685945929314257789010),(606,67073766473773),(608,17046683702),(610,33248928419145313048666126),(612,144296839149656702550584573363150118862852),(614,8080633258976881049740),(626,3579051195854425088053),(633,65289632116567778966773893),(665,136349576364152),(668,17614360195764928077464281604348329988),(675,9261364524272049627284),(689,999917878962077846),(714,8302030241949530955840),(736,38387305941911552959955004),(748,2150173130585465956269840052797468),(760,47832446869511),(817,15033172032),(820,972894631259349149),(824,32644834507272616415928373),(827,1062977070777794724),(830,131401304367238),(841,68010268680581851062206621),(844,68010194893611054185111712),(849,1071984270166769830),(874,65289853238753650522161189),(875,7248248891),(881,12885778485),(895,13503588686185123004494),(915,8486403079601895841820),(970,9371959417022582866041),(986,9150598491985956544632),(992,122060555919507),(1006,47834460495901),(1010,617050328453922884),(1012,436899746289295377),(1013,1787965337157812228),(1016,1823994134176776196),(1018,1842008532686258180),(1022,3318025),(1026,3252501),(1030,30240126771220),(1035,3318043),(1036,8486515701484524347494),(1039,3318049),(1043,69822545502228),(1047,3252519),(1051,1769972931565568044),(1053,1783483730447679532),(1055,1819512527466643500),(1056,1842030525603495980),(1060,3173222820734921252885),(1061,314470321470447075263718572076),(1068,4564086920333338493991056819093558),(1077,14942340130748496445506),(1085,69825498636335),(1092,454899300049502253),(1108,10804756496),(1115,69218973125751839574630450),(1124,123709353918621),(1129,140203236532443),(1146,9408852909568586064073),(1157,15101255878),(1176,778599035955807762952635420869437931649118533343051628588),(1184,423386198628032519),(1185,5963711797206095146526712759754756),(1186,262473816915472123455556984870),(1192,1117012568181407864),(1220,1148541615004549255),(1226,9371972920119112179817),(1227,1117016417612955768),(1229,8412616117600708796470),(1230,8412670170691841892436),(1233,8302021209458690121872),(1246,1148541614803321039),(1249,1148554259388268664),(1266,53331683188765),(1275,140203236565190),(1279,463922444504809545),(1281,8523595838),(1285,1013428127551529110),(1287,463922444504735766),(1293,34088551882774),(1295,10134519862),(1298,10134519894),(1299,9003024536647970824339),(1302,983104),(1304,4685909891720541708343),(1316,119303454769224),(1319,977386677893398592),(1323,524342),(1325,135255031472338),(1327,7933005284632488460420),(1337,10469507100),(1338,999885439275024526),(1340,30240126828564),(1342,571992890495377437),(1344,262470492037476332793191841836),(1351,1004420927826411592),(1352,1062976521022120100),(1354,10469425180),(1355,8560262140434176327816),(1358,1108007568621101203),(1359,88521222914112),(1360,2576128491969631107489201522180124),(1361,1031448024156020871),(1366,140202833805520),(1371,75566055071188231870718099),(1372,8523579452),(1373,1040445326731427912),(1375,292764215905853460),(1376,67076719288349),(1377,32989040254996),(1380,972888030498160785),(1385,69825162911797),(1386,628941247698974383220416757902),(1391,50581561843732),(1393,70126220757660545743331415),(1396,887266306565939270),(1398,3959857188),(1399,122060220833975),(1401,436900845800923153),(1403,144296838723723621971026709771024144056324),(1405,67076719624269),(1406,32989040255012),(1408,454914145604223049),(1411,34088551882790),(1417,571992890495377446),(1420,572010484694786101),(1426,1148555905367113890),(1427,35737685065760),(1431,114905475416096),(1432,8523710556),(1434,69824693108765),(1435,9408839379524223475862),(1437,9408879935014238273736),(1439,2555838656236901012812690897838146),(1443,2150175606767148711559750597574688),(1446,75566940623001156505264275),(1448,314470321470415540720478142508),(1449,468430989786751023),(1454,6174695484),(1455,50583239688252),(1457,9039850438361158418579),(1458,423386197420032007),(1463,50582702825532),(1464,1148553160883396798),(1465,3837386689776091471910),(1466,8560302678878136598664),(1470,30240126844950),(1479,69825498357789),(1482,887284450118410310),(1484,972894630654484501),(1501,468430991934283783),(1504,463918595878494230),(1507,463926292795432998),(1509,1153061709118496990),(1515,1013406682913554568),(1516,62870636617056572025143429),(1524,8523409190730717511816),(1525,680100174420942921),(1530,8523726910),(1531,8523409190730717003911),(1533,77380661402821425928437922),(1539,47832917008403),(1540,17614218290707897049534109230584750124),(1545,1117015317564457080),(1549,995351048691007561),(1551,876604),(1552,38085074315869460290191404),(1560,1117010915222388856),(1566,1040453574143418569),(1569,6174548027),(1572,4501496501875354517541),(1574,468430992672219143),(1575,3837386691975651647561),(1581,8523702366),(1582,69825297129531),(1589,69823350923296),(1590,4021845122763840700453),(1612,6174761020),(1613,4685932398172464201781),(1616,981902380337037398),(1617,55531511849020),(1619,21103644601263457654040081686669410348),(1624,74961370777932934717407352),(1628,8781650092015966797966),(1629,105011884048467),(1632,1117012568382709880),(1641,67076719386653),(1646,1013430327178862800),(1652,14647106643980540108804),(1655,67625804152854),(1656,574473094970082794893887996036),(1658,574473094970082798742581878982),(1663,1148545463630962895),(1665,140754602934447),(1670,468429893161033801),(1679,463906499438460975),(1683,140202833780893),(1684,35738289086496),(1685,7674638256168252850309),(1690,67077457584181),(1694,571992890495377430),(1695,1035950524204638342),(1704,4990042280206309504225031604060308),(1708,9150598491986426708088),(1721,9076770979996407218326),(1722,423386197419933718),(1728,50581897322528),(1731,81917978796085),(1737,46732935602205),(1740,382841706145816605),(1750,8117540287063193264261),(1753,9408884439714182586569),(1756,125909182521477),(1758,53331481927712),(1763,9076811514592278274198),(1771,292768064196575261),(1772,571992890495352854),(1774,9076770979996205965462),(1779,1099008066954502340),(1792,8449622214436684669076),(1795,122105418783589787157012497),(1800,8486403093895547002934),(1801,9445746394417000456352),(1804,572010484829003831),(1805,8302025743848468717728),(1810,67103500285673813031698580),(1814,67076383744045),(1816,50581092057133),(1820,105007723020320),(1822,53332622712861),(1826,121502545199184),(1829,69826371133527),(1833,1040450275608510665),(1837,10805313564),(1847,1144032512986611838),(1849,1148538315932745878),(1850,495452590638293065),(1865,1040455223477985427),(1870,2576128491667288936085707345477676),(1873,119311306784854),(1875,30830043577577798159613956),(1876,8486529194685113376822),(1882,17046683712),(1884,247607957346947703477347958790),(1891,139648111247486),(1893,8744747577974843482260),(1894,74958714018885524955668545),(1899,25389656068923176257732614),(1901,5704687645),(1902,119687567288493311217205314),(1904,414377898989232157),(1908,120960574890117),(1915,609138439122582330599483760816),(1917,311992928795593608199726792726),(1920,59927746158624),(1923,51682885427219),(1927,35737819324436),(1934,14905446628856175190060),(1940,7248248883),(1944,9150598490336890814584),(1946,8523710524),(1949,572010485164728400),(1951,463922444504735795),(1955,572024229798355023),(1956,8302025743299115614368),(1959,572013783632502857),(1960,76775939671074799834636341),(1967,3837377684225433083974),(1968,32040297616812779986280454),(1969,14905541226988472623148),(1972,67076048461901),(1976,9445881507354093748381),(1981,50581561843748),(1989,3837359656632313847816),(1992,123705863176220),(1993,105563250786368),(1996,954875284611965063),(1997,571992890495205405),(1998,963883583378350223),(2019,8486204891529061244949),(2026,9371981942711529709673),(2031,1035953272043544681),(2056,123314344747336098625716290),(2057,8560248631284561641617),(2071,1182081069604079713180101155827970467391127618),(2074,8486529200182671515712),(2075,8412616123098266935360),(2076,8486403099393105141824),(2078,9371981927318366920809),(2082,140202431127709),(2084,119860794826885),(2085,609138438975003871660595593416),(2090,69825297080375),(2093,36059609722020470617676920475280834696),(2100,262471398731841019023376564228),(2108,3984965150914137202761),(2116,140203236565127),(2128,31435871780660140451684425),(2129,35737819324452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2506320 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x11458c8b8f14e5 0x23409c40138026 0x25540a689c71306 0x4c4d386b1018e) (w 0xebc03240038006 0x4e0068099013e 0x27a2022c1d70159 0x454462406584a6)) (q (w 0x258a04bc4db09ce 0x1d046a84099818e 0x48c0a381d50a82 0x27e28d85491d46) (w 0x4ac3a4806b0041 0x55c2a08ddd023a 0x15247518123028e 0x1ae04f877b0a36))) (q (q (w 0x30c42b781230285 0x16dc035856f1b5a 0x171c4e285cf11ce 0x1414031409f825a) (w 0x18e32380fb0ac6 0x5a43ea80f50029 0x1d2c23a40ab83b6 0x2fc05ec5211b8e)) (q (w 0x242c0a386470d32 0x2fe0f685790c26 0x4b42db809f13be 0x27c30989de81a3) (w 0x142446240df825a 0x3e6c0e281c70c8e 0x16dc06f8aef12c6 0x271404f89df0af2)))) (q (q (q (w 0x4b406888e70baa 0x5446980ee81a3 0x6a44de850509fe 0x277c2bc80d113fa) (w 0x27e2db809f025a 0x346069820501b1 0x28b206cc5c7138d 0x1f7c097409f813e)) (q (w 0x177c00a40df8af2 0xda441d40ef8bce 0x2f44a8410b86ae 0x11a2087c5751416) (w 0x371c00a41158c82 0x99a095c5751416 0x34592412f801a 0x50e0068bfa8273))) (q (q (w 0xeba0aac00d1c49 0x3404a4167801a 0x2060068080812b 0x93a0b4c00d14bd) (w 0x340d04175801a 0x29600680a48323 0x258a006c00d00dd 0x1f7c0f3406f9b26)) (q (w 0x68e04f8ad28343 0x6a64ef8b8f11cd 0x27f20e8c36b1dc1 0x6a60d481d784da) (w 0x27c0d481d11389 0x3b6c4e241a991ce 0x271403788e683a3 0x6a40fa87df047a))))) (q (q (q (q (w 0x68c4bd832512f6 0x1be47381d103ae 0x6a63bd851b14b5 0x5dc2b580d314e9) (w 0x28b2069c1470a46 0x720e8c9fd0346 0x21403c8c1302ee 0x31c0b785e704b2)) (q (w 0x48c0ea814700d6 0x342035c3bb00de 0x2b40098e730086 0x3b343128b3702ea) (w 0x51c31280d3010a 0x26d4037809f03aa 0x2b60e88777145a 0x2140b780ff0959))) (q (q (w 0x7540a38625153a 0x3463bb806f013e 0x32c2056c0ad13bd 0xfc40898169152e) (w 0x1bc0ea814702d6 0x72404880c70afa 0x2b4069ca2d0776 0x44e03780df015b)) (q (w 0x178c06481a313f9 0x2b4089897b017e 0x1a4c08740c980de 0x7b42bc81470c26) (w 0x2b603780ad0192 0x15cc4e28f511459 0xa0c05986768193 0x22c82d89e90516)))) (q (q (q (w 0x1fa4462801300e6 0x5d409784ad01fe 0x3243128b3701aa 0x53c037809f03aa) (w 0x2b44da89df145a 0x27a2009c573138a 0x271204fc07308aa 0x28b44fe806b1632)) (q (w 0x277c516801301a2 0x10cc3da4013828e 0x2b403780bf1216 0x52009c0d30026) (w 0x4b4009406b8bc2 0x1be3a185468027 0x3e72056c23115c5 0x1502059cad509a6))) (q (q (w 0x49c08440bf9c8a 0x32656481c1022e 0x274c4fe8e191459 0x45c0bf40d18026) (w 0x26206ac0b101a7 0x32ec2a9409981a2 0x28b2059c40f0166 0x3464da84e713ca)) (q (w 0xa3a04ec09d0361 0x26e04d821506ee 0x254405a8185025d 0x77406e81c1037a) (w 0xc627c80308213 0x43e0d78b2f1a55 0x1c6438f8bd90015 0xd343a881430f9e)))))) (q (q (q (q (q (w 0x43c19b812f0486 0xc44a8879708da 0x27404d81670212 0x22c0ee8189001e) (w 0x5c2007c25d0b9e 0x2c402181bb0126 0x254405181b08063 0x2d40c08183025e)) (q (w 0x77406e81c1037a 0xc40108e390116 0x173c12e800f0a66 0x34446281dd033e) (w 0x62404c83bb0be6 0x38f4516835d0396 0xf1a018c0c7145a 0x21ac1af8d291c0e))) (q (q (w 0x24e2fc85f50087 0x18e204dc08b0089 0x36f404d88c50126 0x27d44cf9045012e) (w 0xc447389b50132 0x24e516801313a6 0x28b404f807300c9 0x258c0498065938a)) (q (w 0x26c82280648127 0x231401888e70132 0x31c5168093039a 0x2a043c88cd28063) (w 0xd74651804280cb 0x10e2fc85f50b9e 0x17c29980d304b1 0x10c462800f03ba)))) (q (q (q (w 0x274c1dd89f5133e 0x1ec4f4801312c6 0x270c0488a2d06ba 0xc40e48589034a) (w 0x1bac0a2400f8132 0xb6c718838d00ca 0xec29940438b9e 0x141c06481ad2026)) (q (w 0x17e46281dd04ba 0x1965168dd711cd 0x173c516835d1931 0x10c27086368127) (w 0x27a44fa899f0126 0x258c2e7803100f6 0x1941c3805f145a 0x7244e1819f001e))) (q (q (w 0x28b41dd8091034a 0x239c01885890132 0x21c1fe81c2801f 0x41141148cc10a66) (w 0x264007812303aa 0x13ca007c0310b12 0x8a44a8853307fa 0x239c0918669208a)) (q (w 0x7140e681cb118a 0x2645168589001e 0x1cc054400f8062 0x12b4086835f16be) (w 0xc422080438b8e 0x2714516896305b6 0x5ba007c0c7001e 0x35412c403182b2))))) (q (q (q (q (w 0x161412e808b17ae 0xf3c798405f83c2 0x16143ea8aad1c26 0x3564323406583c2) (w 0x2f5c02f81b5016e 0x2314284825d0116 0x1944fe8f9b038e 0x28b41dd896303c2)) (q (w 0x17e00789df0b0a 0x265c2668f310c8d 0x7b42c280670076 0xee09188c90bc6) (w 0x214513851f16c5 0x161401d853301e2 0x239c091800f13be 0x3e6433b403b80be))) (q (q (w 0x63c10b86f30486 0x5ec0aa405f84a6 0x3fc60d86190156 0x4bc02f89e91e1e) (w 0x3472d850f166e 0x1f5430c80f51a06 0x27d44cf80c513fa 0x1f74473800f13be)) (q (w 0x27144b18a2d136a 0x2fac00989d30076 0x3144fe800d13e2 0x27d400789df133e) (w 0x28b44da801313a6 0x17e01d89c512c6 0x27a437486ab20f1 0x19f405780a50e5e)))) (q (q (q (w 0x6ec31f8175025e 0x5940bb87c1166e 0x17c04280790116 0x340c3ee88e71cb6) (w 0x344f887d50c32 0x27d44cf80c513fa 0xec4e28963145a 0x4c4e9800f13be)) (q (w 0x38c3da405f936a 0x1f5430c805f1ee2 0x3143ee89fd11ce 0x27d44cf803b138a) (w 0x4c00789df13a6 0x3762009c963145a 0x27f46c382290266 0x28b416d81e101ae))) (q (q (w 0x277c009858f12c6 0x1502007c0c7001e 0x1f4010401382ba 0x4b4007403b8112) (w 0x17e316902e801f 0x19609a81371dad 0x1ce2fa85f9167d 0x1f61af878d00b5)) (q (w 0x21e0a98b990929 0x2fd2044cf2905f9 0x209c5a88a810646 0x1ac402c8f4f0926) (w 0x22e0078153082a 0x1cfc074854f0895 0x7f4000802f004e 0x20bc53c82db0182))))))) (q (q (q (q (q (q (w 0x2732049cac30216 0x259204bc9f3029a 0x5204cc957029a 0x3bc09781e500ae) (w 0xc7c37f405780ee 0x195c1268056813b 0x3cd202bc77b01ee 0xc3204fc3690dda)) (q (w 0x25ba051cc211ec2 0x2782052c97d029a 0x27e2054c9c9029a 0x222055c9cf029a) (w 0x29e2044c369072e 0x3022057cac304e6 0x33c11686010bf6 0x8d40a485f11282))) (q (q (w 0x2b0c049820d1076 0x1e3402a8a7902a6 0x2742244093801e 0x1cfc074854f0a9a) (w 0x7f4000802f004e 0x29e40a9883b03ee 0x844416889b05b6 0x1122013c78d00aa)) (q (w 0x92418f802f004a 0x8e437f883b19d2 0x963c6805520aa 0x83c74e86b31261) (w 0x664187409d8f1a 0x2c616d839315da 0x2bf40678445032d 0xe3c69e8a7d1e1e)))) (q (q (q (w 0x18bc63540b586be 0x3d1c2dd8ca71502 0x88c1bf40b78f1a 0x3d3c20a849300b2) (w 0x41a2060c00f0d62 0x124439987352142 0x4d471884bd0412 0xb6c5dd80af15fa)) (q (w 0xda400786b1082a 0x3b5c3f58040815f 0x8c6038d290782 0x3c3c851802b15ee) (w 0x11c416d8bbb1a3e 0xd7c00786b10106 0x3d8c0ca8aa08047 0x174045886b016e))) (q (q (w 0x1642498f4f1572 0x3c3588083082a 0x124402f404186be 0x10545078bc116ba) (w 0x17600786b10106 0xbf405bc05f1e7d 0x1ac4041841515be 0x2dc7bd40c5801e)) (q (w 0x20c20a81971d72 0x314072800f0d62 0x111a064c47100ba 0x34627185cb16de) (w 0x3d3c04583171541 0x3c358808300b2 0x33bc25e408b86be 0x2be20a82db015e))))) (q (q (q (q (w 0x8841c5849b0139 0x2762e08f351572 0x272a06acc4905f5 0x11206ec9eb029a) (w 0x1c340ff4045811e 0xcc4e3408f9b66 0x38e0a689b713c2 0x160413881eb048d)) (q (w 0x26a40a689b681df 0x23a40a688da81e3 0x42602889c681eb 0x43604790450029) (w 0x38b2087c5cb2021 0x11d400a40cd819a 0xa7c70d806f02ba 0x2552037c5e30b02))) (q (q (w 0x1ba019c9570066 0x344db406f83b6 0x176c47a4113935e 0x23a467f8619002a) (w 0xa7c0e4807b00de 0x33fc2ed806a80df 0x1ae0e4807b11ea 0x72044c08902c1)) (q (w 0xf5a00ec17702a2 0x72401d8b7517ee 0x143c257403b8b02 0x1acc4e540838106) (w 0x2344ea41179352 0x25bc55d801511a6 0xa1c4ab801117d2 0x69404880c708e2)))) (q (q (q (w 0x30f2093c4411492 0x29240d281270316 0x23424541278882 0x50e4ab812d93aa) (w 0x516007805108e2 0x28605480a112b1 0x1aac2388145034e 0x31c00781270122)) (q (w 0x49c0d48116824f 0x23481b4145801e 0x11c46c9810701be 0x3c0a689951336) (w 0x45c0638145133a 0x49c0af800f024e 0x11c40464107801e 0x25740088975022f))) (q (q (w 0x31c0078107012e 0x4640288142820f 0x49e238800f00f6 0xbec10383a31521) (w 0x2f2a0a1c2db06be 0x78c27a81458322 0x275459d87d5003e 0x1aac008896f0286)) (q (w 0x7c028812c803f 0x11c4007828712ae 0x7e0638107024e 0x34c0108e0105dd) (w 0x93428d812f02ae 0x3dc2bc87670206 0x863bd865700ee 0x233c07bc1ed0101)))))) (q (q (q (q (q (w 0x255452b83bb1db6 0x3a4c042816e824f 0x4b62bc814703c2 0x3b6c4688f910101) (w 0x50e008811712da 0x271c76d80f701e9 0x8409380110286 0x11c4050800f029a)) (q (w 0x31c007801f020e 0x2860f78ab6803f 0x2844708fc7157d 0x5409586090e96) (w 0x26fc23389750282 0x2a8c0b682c50436 0x1ec04885050022 0x6844ba40f78af2))) (q (q (w 0x15e43b3851b00fa 0x23406f897480fb 0x1f44df8edb0e4e 0x1aac07b800f08e2) (w 0x276404b89cd12ba 0x31c0078107003e 0x2aec2778466803f 0x234c0d2801480fb)) (q (w 0x255c04689d500a2 0x163c03e896f018e 0x3c22080910022 0x1f64e6814f08e2) (w 0x412c0338745007d 0x1c0c67f8585002a 0x275402888d30eea 0x255c56180ff011a)))) (q (q (q (w 0x11c4007835f018e 0xfe03e89cd029e 0x122a033c7df0495 0x69a01fc287007e) (w 0x255207bc14f0122 0x20454a851b1db6 0x11c40468a5b03c2 0x2061dd80c70ef6)) (q (w 0x41e78780ff0259 0x3c06380810132 0x19c43d180d4824f 0x143428d896d1602) (w 0x25344b582db14b6 0x1dec3c6801112e6 0x29206ac0f7018e 0x49c06a80f78022))) (q (q (w 0x7e01f801f001e 0x25c06380b512b9 0x2cd44df40d5801e 0x1f7c470823d06d6) (w 0x3544ba80df03ea 0x3c00f80d5812e 0x45c054401f807e 0x198c00780c712b2)) (q (w 0x51200fc01f007f 0x1f5406fc4f50c2a 0x122c04689d51676 0x95c063807d12ae) (w 0x1f600f8471139a 0x444a680210285 0x1f400f80c70102 0x3c06a807c803f))))) (q (q (q (q (w 0x44083897c8043 0x84063801f0132 0x7e007807d029a 0x234010c0c712ad) (w 0x7c01f407d88e2 0xfe2c28cdc803f 0x2fa40d28429002a 0x2062c280910a0a)) (q (w 0x254c04ec09f0139 0xd7c04080c712b6 0x7c00d86e308e2 0x1524134800f0776) (w 0x35652b800f003e 0x161401d813d0451 0x1f7c117403b83c2 0x1614007903703ea))) (q (q (w 0x17c42a880e8820f 0x9474e822d0926 0xb6c41b882d1136 0x64049878d00aa) (w 0x1252012c00f08e2 0xd5c13280b1031a 0x25dc4b58093004a 0x6c004847112e6)) (q (w 0x3c06a801f0032 0x45c0338081020e 0x7c06a801b029e 0x156008804c804b) (w 0x1e0406a8025022e 0x3c00f801b0a92 0x6440e28186804b 0x33fc00a84ff1c26)))) (q (q (q (w 0x234c3ea87750e06 0x16140a780c712ca 0x2652049c00f0212 0x424007800d0102) (w 0x122040c00f0012 0xec7538113082e 0x3fc00b802b0daa 0x3c3c06d894515fa)) (q (w 0x344f5888906be 0x1b8c16d858508e2 0x9408480930102 0xeec00f801b0012) (w 0xff408a403b801e 0x25f2040c5851dd2 0x24084800d00ce 0x6c012803b001e))) (q (q (w 0x3fc009400d803e 0x379c04480fb0802 0x1ba424d81e1143e 0x16dc1c383911a6a) (w 0x1e341af8ab91936 0x16143b3865b08e2 0x33c60382de8027 0x11c400982db071e)) (q (w 0x40c00f865b0036 0x6fc02d4013801a 0x5bc042851f144e 0x7847c9802701fe) (w 0x25dc4b5878d0032 0x196c0638011129a 0x34081876700f6 0x4c00f801b0b0a)))))))) (q (q (q (q (q (q (q (w 0x1f5406f813a8027 0x5bc28f8084804b 0x16dc0f08ec70a82 0x1ba41fd87ad01fe) (w 0x9411f835f1522 0x1614081876704ae 0x4c00f801b001a 0x95c0128eb4804f)) (q (w 0x48c40688d0804b 0x9c012403b81fe 0x3400f801b0026 0x4e134800e801b) (w 0x3c3c012c0ff0451 0x19e2388c9a804f 0x271c2a481170025 0x6c004800d00a2))) (q (q (w 0x3402a800f003e 0x7c00d85490f02 0x9dc013400d801e 0x3c40c858503c2) (w 0x72412a895d0a92 0x1524007800d1032 0x31c048801f0036 0x9e063895c8027)) (q (w 0x14c0244055801a 0x83436a80171d4e 0x2b0c4a280db1112 0x15416d8d8715fa) (w 0x278c00989af1fbe 0x20642c289ed08e2 0x1524006835f0036 0x7da009c00f003e)))) (q (q (q (w 0x16dc3c881c71b02 0x289c2a0805b11c2 0x96404288c10a3e 0x101c0f0827702de) (w 0x3c3c45b802b01fe 0x257416d90a301b6 0x4c32d8767018e 0x11c43c083bb06be)) (q (w 0x3440c858513da 0x7c00d8549001e 0x4c00889748027 0xff407c400d801a) (w 0x24421680bb03b2 0x5e010801384b6 0x2bcc45881dd04b1 0x254c0a385650be6))) (q (q (w 0x146c0ab80d3018e 0x1e04010877b0ae6 0x3400b800f0776 0x147c5a640178cfe) (w 0x9341c0812f0272 0x1dd44fb908900ee 0x40c3b380c712ca 0x91433a401b8cae)) (q (w 0x1be405986e90d46 0x2e3c72588a91e6a 0x254c50f8af306be 0x6c3d785fb015a) (w 0x1d9c081865704ae 0x19fc00685490c56 0x3b2c77b401b802e 0xe1c0dc815b2096))))) (q (q (q (q (w 0xf0c2db85f3056e 0x7343f48af3164e 0x1c0c0a7809b1162 0x1dd44a981d5208a) (w 0xa4467812306be 0x3400b84710a92 0x12606389650cfe 0x256c4a9835f0139)) (q (w 0x11c400d8049018e 0xeec00b867f0dc6 0x734458401b801e 0x41141c380450786) (w 0x233c0d2825b021a 0x11c44b2835f0052 0x6c2c4867f001a 0x287c1144045818e))) (q (q (w 0x3ba4024c12303aa 0x2ae45c785b7119e 0x96c02280ad06be 0x3400b801b0b12) (w 0x59c0ad40178cfe 0x27dc59d824d099e 0x3cc006401b8eea 0x19fc029c6e3008b)) (q (w 0x15600b83bb0a52 0x3d402b801b13a9 0x3402a84710052 0x41202bc00f0cfe) (w 0x374444800d08e2 0x19fc02a80ab00ae 0x3c00b82db0a52 0xbec0cb82fc80ab)))) (q (q (q (w 0xe3c33f806680af 0x15600b805500cf 0x52033c067002d 0x2c1c1c3808f16e2) (w 0x5c31580fd044a 0x16240d2877504b6 0x15403a80d30e06 0x275433f800d0312)) (q (w 0x32e203bc0550026 0x32840d981b71576 0x4340ea90450452 0x3d438185890882) (w 0x1d40d280d300ee 0x4c2c4800f13aa 0x19fc029805504b6 0x19c00b83bb0a52))) (q (q (w 0x14e00780f7002f 0x156402882f1285 0xbf417d802b05c1 0x172c24a406785b6) (w 0xa640338edd0732 0x21440328a1b16fa 0xbf460f802b00aa 0xc8416d847105f6)) (q (w 0x15447af4055801a 0x131408740759dba 0xa6c22b80750c66 0x22cc3fa80a309ce) (w 0x4dc6748973206e 0x411400d809b026a 0x152416d84711df6 0x234402a835706d2)))))) (q (q (q (q (q (w 0x25f4006800f0642 0x14a4029897712d6 0x113a03ac0170cfe 0x26a03bc4e700da) (w 0x1dc4594089a08a 0xbc00d8089206e 0x23444be896b00ea 0x3c00683210a92)) (q (w 0x4433f801700a6 0xec0b18efa8037 0x162416d897711a2 0x1541b4800d0642) (w 0x14c00d80110a52 0x5c52b80170cfe 0x1124124810e8037 0x73c273806d1e76))) (q (q (w 0x207c4208471168e 0x6462d887b107e 0x14e01785fb20aa 0x14c527822912d5) (w 0x7540a48d750266 0x2344033810b1ec2 0xec190887b0032 0xb6c5b2852908e2)) (q (w 0x342fd905518b6 0x19fc00d80170022 0x3e2a029c01714ae 0x103c1a288b300d2) (w 0x377408e825902de 0x23440ea81471ae6 0x55c4b580d31582 0x15cc28d80130ef6)))) (q (q (q (w 0x19fc006878112de 0x3c1828053002e 0x295c008801b0f1a 0x28c44b54013802e) (w 0x48200bce1912da 0x26dc28784551602 0x5c4e380d912fa 0x3c18280510c56)) (q (w 0x275403e896e802f 0x19fc0068051002e 0x5e0a7800f0026 0x1444e3804312f9) (w 0xfca00dc00f05b6 0x25bc287827b1ed2 0x6c3c6808d12da 0x110400786e308e2))) (q (q (w 0x4c33f800d002e 0x41242908e52802f 0x2446788a9719ea 0x96c21681190afa) (w 0x3400980170006 0x5e008800f0cfe 0x2534021cb1912a9 0x340098017018e)) (q (w 0x14426040538cfe 0x14c0078013002e 0x1144ba40138022 0x43c06540178026) (w 0x17e42fa884110d6 0x52c03383891e3a 0x347c038888906be 0x14619082db08e2))))) (q (q (q (q (w 0x1ccc67482a10215 0x1b406881f31df6 0x139c7c5902f088e 0x11c404481791166) (w 0xc84468897d05b6 0x5c20a80af00a2 0x17e4294800f0dc6 0xa9c636805e80a7)) (q (w 0x54c24a80d10056 0x14c1ab86d715da 0x10545dd82db08e2 0x14e29486e3002e) (w 0x2a043f8802f0839 0x89c1ab8afb107e 0x19c39a87390a2a 0x14c4ff8b731e0e))) (q (q (w 0x40e44b58bbb015e 0xc84009847100a2 0x14a400786e3002e 0x115c19182a2802f) (w 0xb6c113829b16a6 0xbc3f2816e80a7 0xc3c60387f10266 0xb6c2388125107e)) (q (w 0xdc24d8038805f 0xd5c36b8495010e 0x161423881e1005e 0x2bc5dd803b0dc6) (w 0xde20a80530dc6 0xbc0b78b95010d 0xdc507813303c2 0x2eec057841500a6)))) (q (q (q (w 0x161481c803b12d6 0x8a017c00f0dc6 0x74c3244023815e 0x78430c87d50262) (w 0x4c0178023136e 0xa1c3718585001a 0x113200bc011002e 0x104c26e8c4f006a)) (q (w 0x343439f878f1502 0x1ff400380eb0ca6 0x347c41f80e10856 0x3c3c851802b05b6) (w 0x11c4014814b0712 0x22f2003c00f0d62 0x1c03f81cd0112 0x14a4238802901ea))) (q (q (w 0x25c07889cf13aa 0x1e0078013002e 0x3282011cd2713a9 0x268c3ea813107a2) (w 0x1e0412c816f010a 0x18640f0800f060a 0x64c1e3402f93aa 0xe2429c8e3104d6)) (q (w 0x40401781331436 0x2bf4015802311b6 0x161422e835f1e1e 0x11c44b780071392) (w 0x5c04b89cf05b6 0x5c174800f0026 0x25d44f68044800f 0x21c09240178026))))))) (q (q (q (q (q (q (w 0x4cc13b8a1b07fa 0xec2c481d50452 0x234432982a100c2 0x1104294903504fe) (w 0x14400786e300f6 0x5c00983210dc6 0x35c4be40238a52 0x33462180ec805f)) (q (w 0x11c40e281930452 0xd61af8ac30202 0xf1c694826b0991 0xac0378101006a) (w 0x361c5618afd0dc6 0xd7c2c482db08e2 0xa1c2948017005e 0x8e00880070046))) (q (q (w 0xf1c0e28a250451 0x954112800b056e 0x81c01581c915ee 0x11741af8f0f15fa) (w 0x273c048858908e2 0x25bc44486530562 0x1ec06e86ad05b6 0x4c0118097000e)) (q (w 0x1e01182e9001e 0x4c013400b94ae 0x11c40398a0e8047 0x15c16e822a804f) (w 0x343414e8027189a 0x194c0308e75178e 0xa41af8529000a 0x5f4088402788e2)))) (q (q (q (w 0x39400080470656 0x15c05b80cc8003 0x34406280010192 0x6238841500ba) (w 0xd7c2948027000a 0x1b8c14984710052 0x2c011800f0026 0x384c0d54005800e)) (q (w 0x1f542c281e1079e 0x1414380c712ca 0x1244674005800e 0x9e2c484710052) (w 0x14144c48d3f08cd 0x954013828700d6 0x4c4b281c9034a 0x140488589000e))) (q (q (w 0x1600880c70016 0x1600280070041 0x25344b580190445 0x1e0078e4b12ea) (w 0x1643768f4f1501 0x317470889530002 0x38641af80231a6a 0x1b8c43d8afb000e)) (q (w 0x4c23885fb1582 0x143c6800f0a52 0x25ac05780c08003 0x2e2388977129a) (w 0x18042ff81930bb1 0x280c1e186d90936 0xd7c2388f351572 0x2c2948023871e))))) (q (q (q (q (w 0x22c7804027801a 0x257c4a98f350082 0x34005835f004e 0x4400284710002) (w 0x39c40b81728003 0x41540538f471096 0x5c00c8f0700ce 0x1e343de8e4b08e2)) (q (w 0x212c55c40178bf6 0x4fc1af8c5d013e 0x2bec00b895d129a 0x17ec56086e31c96) (w 0x1e34294801308e2 0x9dc0e48080804f 0x78401d822901de 0x2442c485290046))) (q (q (w 0x9c1438441004e 0xae00280010882 0x16dc0f0803f10b1 0xd7c55c81a50a0a) (w 0x9c143802b129a 0x42c48441000a 0xb9a000c0c70022 0x280c24d85990c5e)) (q (w 0x11c41e18f351572 0x841c7835f139e 0x42458001000a 0x1609489c68003) (w 0x1e0038e190085 0x34f453e835f00c9 0xa1c05c800b0012 0xb40028007001a)))) (q (q (q (w 0x3c00980010f02 0x4400d40058022 0xb43ca8965050e 0x110400780130002) (w 0x2344ba4005800a 0x2552003c47112ba 0x2bec0038083002e 0x4c2fd8ac10dc6)) (q (w 0x143c6800f0002 0x24011804c8017 0x1e0400582870172 0x4400780050002) (w 0x6743d44005818e 0xd7c58c878d08e2 0xb44ea89cf071e 0x44dc800f0026))) (q (q (w 0x84002848b000a 0x2bcc4634001800a 0x5ac12c85f3151e 0xe1c0a381d50062) (w 0x1e0401480f50336 0x3fc57e852908e2 0x2940a6835f1586 0x42a480990ae6)) (q (w 0xf452d4005801e 0x38c485814703c2 0x3fc29480050152 0x15cc052835f1586) (w 0x42a480990a36 0x17cc05f4005801e 0x3544273801d0e82 0x22cc042807912d6)))))) (q (q (q (q (q (w 0x51c12c816f02d6 0xec5c788d103aa 0x15cc00780130f02 0x253400280010a36) (w 0x48c12c88b08013 0x233c025814703aa 0x2d400380291e8e 0x11c42b987810f1a)) (q (w 0x140098009009e 0x2600780010a92 0x150402d85e3037d 0x296c3c6803b0e82) (w 0x25344b8851b0ae6 0x136c57482608017 0x296c7a4840f0e82 0x254c28d890b03c2))) (q (q (w 0x256455c80330b6e 0x152429480b506be 0x4004800b0002 0x2d44aa4005800a) (w 0x139404c40099632 0x15241af8009138e 0x40018441029a 0x5aa004c00f000a)) (q (w 0x51c0ea842701fe 0x644688b311e8e 0x253476d85c70f1a 0x25b44ba897712fa) (w 0x11c43c080030012 0x4c000814d0a92 0x18a001c005001e 0xb9c0a38613070e)))) (q (q (q (w 0x9e42bc85b71cb6 0x256455c84850936 0x2d41af8d3512aa 0x42a4801308e2) (w 0x1bec18140098f1a 0x124c5fa8a031092 0x2544b581f1070e 0x51c30980bd081e)) (q (w 0x15e44688f911216 0x25b44a689711db6 0x7c00284710012 0x437185490006) (w 0xe1c01840098026 0x7b442481470c26 0x3c3c2bc80f501fe 0x26405280a91b32))) (q (q (w 0x140018009138e 0x3c000814d0a92 0xe3c3418bf48007 0xc0098b13000e) (w 0x1d2c05088ce800b 0x97c1ef82370186 0x14145ba86090282 0x14844ac816d1546)) (q (w 0xb144aa83d508aa 0x15f4048807b0436 0x40028e111d52 0xc355800f0026) (w 0x47c0a38024800b 0x23442be85c703aa 0x191a003c94d1b26 0x2a7c28286090b2a))))) (q (q (w 0x107c468800712e2 0xb1413f821b1b26 0x1ab4358857d0122 0x25d44a690352072) (w 0x4009800f000a 0x3d2002c0030d56 0x8dc3a580a10186 0x1824737825f07be)) (q (w 0x5b4551850516ea 0x148422a80a91b72 0x271c10d82c5002a 0x40f403d857d0122) (w 0x1aac00280a51faa 0x5342a480130006 0x31c008800f0002 0x236)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h44 h58 h59 h62 h64 h76 h79 h92 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506320 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3380,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 (R u65 Z868 65) 85),Z1755,Z2399⟩,⟨⟨Z179,Z3752,Z179,Z179⟩,(R u85 Z1106 85),(R u101 Z1894 101),Z2600⟩,⟨⟨Z465,Z3996,Z465,Z465⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2052,(R Z2830 u56 56)⟩,⟨⟨(R u79 Z656 79),Z4080,(R u79 Z656 79),(R u79 Z656 79)⟩,(R Z1549 u126 126),Z2260,Z3052⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3475,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z930,Z1787,Z2425⟩,⟨⟨Z288,Z3825,Z288,Z288⟩,(R u21 Z1144 21),(R u101 Z1934 101),Z2642⟩,⟨⟨(R u76 Z497 76),(R Z4024 u20 20),(R u76 Z497 76),(R u76 Z497 76)⟩,(R u92 (R u76 Z1423 76) 92),(R u121 Z2102 121),(R u120 Z2895 120)⟩,⟨⟨Z718,Z4098,Z718,Z718⟩,(R u79 Z1585 79),(R Z2299 u173 173),(R u62 Z3168 62)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3525,(R u65 Z71 65),(R u65 Z71 65)⟩,Z986,Z1818,Z2475⟩,⟨⟨Z353,Z3911,Z353,Z353⟩,(R u120 Z1215 120),(R u37 Z1973 37),(R u120 Z2680 120)⟩,⟨⟨(R u76 Z542 76),Z4042,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u21 Z1455 21),Z2166,(R u121 Z2930 121)⟩,⟨⟨(R u79 Z775 79),Z4118,(R u79 Z775 79),(R u79 Z775 79)⟩,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2336,Z3240⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3644,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1068 85),Z1866,Z2548⟩,⟨⟨Z405,Z3954,Z405,Z405⟩,(R u57 Z1248 57),Z2020,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4060,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,Z1514,Z2217,(R u121 Z2974 121)⟩,⟨⟨(R u79 (R u76 Z810 76) 79),Z4140,(R u79 (R u76 Z810 76) 79),(R u79 (R u76 Z810 76) 79)⟩,Z1723,Z2366,(R Z3313 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3420,(R u1 Z11 1),(R u1 Z11 1)⟩,Z900,Z1760,Z2409⟩,⟨⟨Z183,Z3757,Z183,Z183⟩,(R u85 Z1110 85),(R u101 Z1901 101),Z2607⟩,⟨⟨Z477,Z4004,Z477,Z477⟩,Z1353,(R u120 Z2057 120),(R u120 Z2840 120)⟩,⟨⟨Z671,Z4084,Z671,Z671⟩,Z1554,(R u76 Z2264 76),Z3099⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,(R u1 Z39 1),(R u1 Z39 1)⟩,Z956,Z1797,Z2429⟩,⟨⟨Z293,Z3896,Z293,Z293⟩,(R u85 Z1159 85),(R u101 Z1939 101),Z2646⟩,⟨⟨(R u76 Z501 76),(R Z4028 u20 20),(R u76 Z501 76),(R u76 Z501 76)⟩,(R u92 (R u76 Z1430 76) 92),Z2117,(R u120 Z2907 120)⟩,⟨⟨Z723,Z4104,Z723,Z723⟩,(R u79 Z1589 79),(R u101 Z2311 101),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3550,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1022,(R (R Z1840 u44 44) u164 164),Z2484⟩,⟨⟨(R Z375 u136 136),Z3942,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1220,(R u101 Z1986 101),(R u120 Z2686 120)⟩,⟨⟨(R u76 Z546 76),Z4047,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u85 Z1481 85),Z2170,(R u121 Z2934 121)⟩,⟨⟨Z792,Z4124,Z792,Z792⟩,(R u92 Z1639 92),Z2342,Z3260⟩⟩,⟨⟨⟨Z141,Z3661,Z141,Z141⟩,Z1076,Z1870,Z2560⟩,⟨⟨(R u1 Z414 1),Z3960,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1271 121),(R Z2032 u56 56),Z2753⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4066,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R u62 Z1518 62),Z2221,(R u121 Z2981 121)⟩,⟨⟨(R u76 Z814 76),Z4145,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1727,(R Z2376 u126 126),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3428,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z906 u20 20),Z1770,Z2414⟩,⟨⟨(R u76 Z187 76),Z3774,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1129,(R u37 Z1907 37),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R Z481 u12 12),Z4016,(R Z481 u12 12),(R Z481 u12 12)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u57 Z2070 57),Z2852⟩,⟨⟨Z684,Z4088,Z684,Z684⟩,Z1562,(R u76 Z2268 76),(R u62 (R u57 Z3112 57) 62)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3503,(R u65 Z62 65),(R u65 Z62 65)⟩,Z971,Z1801,Z2444⟩,⟨⟨(R u79 Z331 79),Z3902,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1169 85),Z1958,Z2655⟩,⟨⟨Z510,Z4034,Z510,Z510⟩,(R u92 Z1435 92),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z2911 120)⟩,⟨⟨(R u79 Z765 79),Z4108,(R u79 Z765 79),(R u79 Z765 79)⟩,(R u79 Z1596 79),(R u101 Z2320 101),Z3225⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3609,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1052 21),Z1845,Z2488⟩,⟨⟨Z386,Z3946,Z386,Z386⟩,(R u120 Z1224 120),(R u101 Z1996 101),(R u120 Z2691 120)⟩,⟨⟨(R u79 Z551 79),Z4052,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1501,Z2188,(R u121 Z2938 121)⟩,⟨⟨(R (R Z799 u12 12) u15 15),Z4128,(R (R Z799 u12 12) u15 15),(R (R Z799 u12 12) u15 15)⟩,(R u37 (R u1 Z1672 1) 37),(R u62 Z2346 62),(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3668,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,(R u21 Z1080 21),(R u37 Z1878 37),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u65 Z437 65),Z3984,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1282,(R u120 Z2043 120),(R u120 Z2791 120)⟩,⟨⟨Z618,Z4070,Z618,Z618⟩,Z1527,Z2252,(R u121 Z3028 121)⟩,⟨⟨Z819,Z4151,Z819,Z819⟩,Z1735,(R Z2381 u126 126),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3469,(R u65 Z26 65),(R u65 Z26 65)⟩,Z924,Z1775,(R u79 Z2418 79)⟩,⟨⟨Z284,Z3817,Z284,Z284⟩,(R u21 Z1140 21),(R u37 Z1912 37),Z2630⟩,⟨⟨Z491,(R Z4020 u20 20),Z491,Z491⟩,Z1384,Z2086,(R u120 Z2890 120)⟩,⟨⟨Z704,Z4092,Z704,Z704⟩,(R Z1577 u15 15),(R u37 Z2278 37),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3519,(R u65 Z67 65),(R u65 Z67 65)⟩,Z982,Z1811,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u79 Z343 79),Z3906,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1190,(R u37 Z1969 37),Z2676⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4038,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,(R u92 (R u76 Z1440 76) 92),Z2158,(R u57 Z2926 57)⟩,⟨⟨(R u79 Z771 79),Z4114,(R u79 Z771 79),(R u79 Z771 79)⟩,Z1601,Z2330,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1062 85),Z1850,Z2537⟩,⟨⟨Z401,Z3950,Z401,Z401⟩,Z1235,Z2009,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u79 Z557 79),Z4056,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u62 Z1510 62),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2942 121)⟩,⟨⟨(R u79 Z806 79),Z4134,(R u79 Z806 79),(R u79 Z806 79)⟩,(R u101 (R u65 Z1698 65) 101),Z2351,Z3300⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3696,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1085 21),(R u101 Z1889 101),Z2591⟩,⟨⟨(R u65 Z449 65),Z3989,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1305,(R u120 Z2047 120),Z2806⟩,⟨⟨(R u79 Z647 79),Z4074,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1538,(R u76 Z2256 76),(R u121 Z3038 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4160,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1751,Z2387,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 (R u65 Z873 65) 85),Z1756,(R Z2404 u15 15)⟩,⟨⟨Z180,Z3753,Z180,Z180⟩,(R u85 Z1107 85),(R u101 Z1895 101),Z2601⟩,⟨⟨Z466,Z3998,Z466,Z466⟩,Z1339,(R u120 Z2053 120),(R u120 Z2837 120)⟩,⟨⟨(R u79 Z657 79),Z4081,(R u79 Z657 79),(R u79 Z657 79)⟩,(R Z1550 u126 126),Z2261,(R u92 Z3091 92)⟩⟩,⟨⟨⟨Z35,Z3488,Z35,Z35⟩,Z934,Z1788,(R u79 Z2426 79)⟩,⟨⟨Z289,Z3854,Z289,Z289⟩,(R Z1154 u151 151),(R u101 Z1936 101),Z2643⟩,⟨⟨(R u76 Z498 76),(R Z4025 u20 20),(R u76 Z498 76),(R u76 Z498 76)⟩,(R u92 Z1425 92),(R u121 Z2106 121),(R u120 Z2899 120)⟩,⟨⟨Z719,Z4101,Z719,Z719⟩,Z1586,(R u101 Z2304 101),(R u62 Z3178 62)⟩⟩,⟨⟨⟨Z87,Z3545,Z87,Z87⟩,Z988,Z1819,Z2476⟩,⟨⟨Z369,Z3913,Z369,Z369⟩,Z1216,(R u37 Z1974 37),Z2683⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4043,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R u21 Z1458 21),Z2167,(R u121 Z2931 121)⟩,⟨⟨(R u79 Z776 79),Z4119,(R u79 Z776 79),(R u79 Z776 79)⟩,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u62 Z2339 62),Z3245⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1069 85),Z1867,Z2551⟩,⟨⟨Z406,Z3955,Z406,Z406⟩,(R u57 Z1251 57),Z2022,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4062,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,(R u62 Z1515 62),Z2218,(R u121 Z2975 121)⟩,⟨⟨(R u79 Z811 79),Z4141,(R u79 Z811 79),(R u79 Z811 79)⟩,Z1724,Z2368,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3424,(R u1 Z16 1),(R u1 Z16 1)⟩,Z901,Z1761,Z2411⟩,⟨⟨(R u76 Z184 76),Z3765,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1111 85),(R u101 (R Z1904 u69 69) 101),Z2610⟩,⟨⟨Z478,Z4007,Z478,Z478⟩,Z1358,Z2059,(R u120 Z2841 120)⟩,⟨⟨Z674,Z4085,Z674,Z674⟩,Z1557,(R u76 Z2265 76),Z3105⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z957 u20 20),Z1798,Z2435⟩,⟨⟨(R Z296 u69 69),Z3899,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1166 85),(R u101 Z1940 101),Z2647⟩,⟨⟨Z503,(R Z4029 u20 20),Z503,Z503⟩,(R u92 Z1431 92),Z2124,(R u120 Z2908 120)⟩,⟨⟨(R u79 Z753 79),Z4105,(R u79 Z753 79),(R u79 Z753 79)⟩,(R u79 Z1591 79),(R u101 Z2313 101),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3598,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u92 Z1026 92),(R (R Z1842 u44 44) u164 164),Z2485⟩,⟨⟨(R Z376 u136 136),(R Z3943 u20 20),(R Z376 u136 136),(R Z376 u136 136)⟩,(R u120 Z1221 120),(R u101 Z1987 101),Z2687⟩,⟨⟨(R u76 Z547 76),Z4049,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u85 Z1487 85),Z2181,(R u121 Z2935 121)⟩,⟨⟨Z793,Z4125,Z793,Z793⟩,Z1656,(R u62 Z2343 62),Z3261⟩⟩,⟨⟨⟨Z148,Z3663,Z148,Z148⟩,(R u21 Z1077 21),(R u37 Z1873 37),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u1 Z415 1),(R Z3981 u20 20),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u121 Z1274 121),(R Z2034 u56 56),(R u62 Z2770 62)⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4067,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,(R u62 Z1519 62),Z2222,(R u121 Z2982 121)⟩,⟨⟨(R u76 Z815 76),Z4147,(R u76 Z815 76),(R u76 Z815 76)⟩,Z1728,(R Z2378 u126 126),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3430,(R u65 Z22 65),(R u65 Z22 65)⟩,Z920,Z1771,(R u79 Z2415 79)⟩,⟨⟨Z247,Z3800,Z247,Z247⟩,(R u21 Z1130 21),(R u37 Z1908 37),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u76 Z486 76),(R Z4017 u20 20),(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u57 Z2074 57),Z2858⟩,⟨⟨Z687,Z4089,Z687,Z687⟩,Z1566,(R u76 Z2269 76),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,(R u65 Z63 65),(R u65 Z63 65)⟩,Z972,Z1808,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z333,Z3903,Z333,Z333⟩,(R u85 Z1171 85),(R u37 Z1959 37),Z2661⟩,⟨⟨Z512,Z4035,Z512,Z512⟩,(R u92 (R u76 Z1436 76) 92),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2923 57)⟩,⟨⟨(R u79 Z767 79),Z4109,(R u79 Z767 79),(R u79 Z767 79)⟩,Z1597,(R u101 Z2322 101),Z3226⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3610,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1846,(R u57 Z2490 57)⟩,⟨⟨Z389,Z3947,Z389,Z389⟩,(R u120 Z1226 120),(R u101 Z1997 101),(R u120 Z2692 120)⟩,⟨⟨Z554,Z4053,Z554,Z554⟩,Z1503,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2939 121)⟩,⟨⟨(R (R Z800 u12 12) u15 15),Z4130,(R (R Z800 u12 12) u15 15),(R (R Z800 u12 12) u15 15)⟩,(R u37 (R u1 Z1677 1) 37),Z2347,Z3296⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3670,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1081 21),(R u37 Z1879 37),Z2588⟩,⟨⟨(R u65 Z440 65),Z3986,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,Z2044,(R u120 Z2792 120)⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4071,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1529,(R u76 Z2253 76),(R u121 Z3029 121)⟩,⟨⟨(R u76 Z821 76),Z4153,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1737,Z2382,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3470,(R u65 Z27 65),(R u65 Z27 65)⟩,Z925,Z1782,Z2420⟩,⟨⟨Z285,Z3820,Z285,Z285⟩,(R u21 Z1141 21),(R u37 Z1913 37),Z2636⟩,⟨⟨Z492,(R Z4021 u20 20),Z492,Z492⟩,Z1393,(R u121 Z2093 121),(R u120 Z2891 120)⟩,⟨⟨Z705,Z4093,Z705,Z705⟩,(R Z1579 u15 15),(R u37 Z2281 37),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3521,(R u65 Z68 65),(R u65 Z68 65)⟩,Z983,Z1813,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u79 Z344 79),Z3907,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1196,(R u37 Z1970 37),Z2677⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4039,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R u92 Z1442 92),Z2161,(R u57 Z2927 57)⟩,⟨⟨(R u79 Z772 79),Z4115,(R u79 Z772 79),(R u79 Z772 79)⟩,Z1606,(R u62 Z2332 62),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1064 85),Z1851,Z2541⟩,⟨⟨Z402,Z3951,Z402,Z402⟩,(R u57 Z1239 57),Z2011,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z558,Z4057,Z558,Z558⟩,Z1511,Z2201,(R u121 Z2943 121)⟩,⟨⟨(R u79 Z807 79),Z4135,(R u79 Z807 79),(R u79 Z807 79)⟩,(R u101 (R u65 Z1703 65) 101),Z2356,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3697,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1103 85),(R u101 Z1890 101),Z2592⟩,⟨⟨(R u65 Z450 65),Z3991,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2048,Z2823⟩,⟨⟨(R u79 Z648 79),Z4076,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1540,Z2257,(R u121 Z3039 121)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4161,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1752,Z2388,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3415,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 (R u65 Z875 65) 85),Z1757,(R Z2406 u15 15)⟩,⟨⟨(R u76 Z181 76),Z3755,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1108 85),(R u101 Z1896 101),Z2604⟩,⟨⟨Z469,Z4000,Z469,Z469⟩,Z1341,(R u120 Z2054 120),(R u120 Z2838 120)⟩,⟨⟨(R u79 Z660 79),Z4082,(R u79 Z660 79),(R u79 Z660 79)⟩,(R Z1552 u126 126),(R u76 Z2262 76),(R u92 Z3096 92)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,(R u1 Z37 1),(R u1 Z37 1)⟩,Z936,Z1791,(R u79 Z2427 79)⟩,⟨⟨Z290,Z3866,Z290,Z290⟩,(R u85 Z1156 85),(R u101 Z1937 101),Z2644⟩,⟨⟨(R u76 Z499 76),(R Z4026 u20 20),(R u76 Z499 76),(R u76 Z499 76)⟩,(R u92 (R u76 Z1426 76) 92),(R u121 Z2109 121),(R u120 Z2905 120)⟩,⟨⟨Z720,Z4102,Z720,Z720⟩,(R u79 Z1587 79),(R u101 Z2307 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨Z88,Z3546,Z88,Z88⟩,(R u92 Z1017 92),Z1821,Z2482⟩,⟨⟨Z371,Z3915,Z371,Z371⟩,(R u120 Z1217 120),(R Z1983 u167 167),(R u120 Z2684 120)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4044,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R Z1470 u157 157),Z2168,(R u121 Z2932 121)⟩,⟨⟨Z777,Z4121,Z777,Z777⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2340,Z3258⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1073 85),Z1868,Z2553⟩,⟨⟨(R u1 Z408 1),Z3956,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1265 121),Z2026,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u76 Z600 76),Z4064,(R u76 Z600 76),(R u76 Z600 76)⟩,(R u62 Z1516 62),Z2219,(R u121 Z2976 121)⟩,⟨⟨(R u79 Z812 79),Z4142,(R u79 Z812 79),(R u79 Z812 79)⟩,Z1725,Z2370,Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3425,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z903,Z1763,(R u79 Z2412 79)⟩,⟨⟨(R u76 Z185 76),Z3769,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1112 85),Z1905,Z2613⟩,⟨⟨Z479,Z4008,Z479,Z479⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2064,Z2849⟩,⟨⟨Z678,Z4086,Z678,Z678⟩,Z1558,Z2266,(R u62 (R u57 Z3106 57) 62)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z959 u20 20),Z1799,Z2437⟩,⟨⟨(R Z298 u69 69),(R Z3900 u20 20),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1167 85),(R u101 Z1941 101),Z2649⟩,⟨⟨Z504,(R Z4031 u20 20),Z504,Z504⟩,(R u92 (R u76 Z1432 76) 92),Z2135,(R u120 Z2909 120)⟩,⟨⟨(R u79 Z755 79),Z4106,(R u79 Z755 79),(R u79 Z755 79)⟩,Z1592,(R u101 Z2316 101),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3603,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u92 Z1033 92),(R (R Z1843 u44 44) u164 164),Z2486⟩,⟨⟨(R Z377 u136 136),Z3944,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1222,(R u101 Z1988 101),Z2689⟩,⟨⟨(R u76 Z548 76),Z4050,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1496,Z2183,(R u121 Z2936 121)⟩,⟨⟨Z797,Z4126,Z797,Z797⟩,Z1659,Z2344,Z3262⟩⟩,⟨⟨⟨Z154,Z3665,Z154,Z154⟩,(R u21 Z1078 21),(R u37 Z1874 37),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u1 Z420 1),(R Z3982 u20 20),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u121 Z1277 121),(R Z2035 u56 56),(R u62 Z2771 62)⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4068,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,(R u62 Z1520 62),Z2250,(R u121 Z3026 121)⟩,⟨⟨(R u76 Z816 76),Z4148,(R u76 Z816 76),(R u76 Z816 76)⟩,Z1729,(R Z2379 u126 126),Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3446,(R u65 Z23 65),(R u65 Z23 65)⟩,Z921,Z1773,Z2416⟩,⟨⟨(R Z270 u5 5),Z3810,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1131 21),(R u37 Z1910 37),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u76 Z488 76),(R Z4018 u20 20),(R u76 Z488 76),(R u76 Z488 76)⟩,(R u92 Z1372 92),(R u57 Z2076 57),(R u120 Z2888 120)⟩,⟨⟨Z690,Z4090,Z690,Z690⟩,Z1571,Z2270,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,(R u65 Z64 65),(R u65 Z64 65)⟩,Z980,Z1809,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u79 Z334 79),Z3904,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1180,(R u37 Z1960 37),(R (R Z2670 u20 20) u56 56)⟩,⟨⟨Z528,Z4036,Z528,Z528⟩,(R u92 (R u76 Z1437 76) 92),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2924 57)⟩,⟨⟨(R u79 Z768 79),Z4111,(R u79 Z768 79),(R u79 Z768 79)⟩,(R u79 Z1598 79),Z2325,Z3227⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3611,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1060 85),Z1848,Z2511⟩,⟨⟨Z397,Z3948,Z397,Z397⟩,(R u120 Z1227 120),(R u101 Z1999 101),Z2697⟩,⟨⟨(R u79 Z555 79),Z4054,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u62 Z1504 62),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2940 121)⟩,⟨⟨(R u79 (R u76 Z804 76) 79),Z4132,(R u79 (R u76 Z804 76) 79),(R u79 (R u76 Z804 76) 79)⟩,(R u37 (R u1 Z1678 1) 37),(R u62 Z2348 62),(R u120 Z3298 120)⟩⟩,⟨⟨⟨Z173,Z3689,Z173,Z173⟩,(R u21 Z1082 21),(R u37 Z1885 37),Z2589⟩,⟨⟨(R u65 Z443 65),Z3987,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1294,(R u120 Z2045 120),(R u120 Z2795 120)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4072,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1532,Z2254,(R u121 Z3036 121)⟩,⟨⟨(R u76 Z822 76),Z4156,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1749,Z2383,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3471,(R u65 Z31 65),(R u65 Z31 65)⟩,Z927,Z1784,(R u79 Z2421 79)⟩,⟨⟨Z286,Z3823,Z286,Z286⟩,(R u21 Z1142 21),(R u101 Z1932 101),Z2639⟩,⟨⟨Z495,(R Z4022 u20 20),Z495,Z495⟩,(R u92 Z1421 92),(R u121 Z2096 121),(R u120 Z2892 120)⟩,⟨⟨Z706,Z4094,Z706,Z706⟩,(R u79 Z1582 79),(R u37 Z2287 37),(R Z3155 u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3522,(R u65 Z69 65),(R u65 Z69 65)⟩,Z984,Z1814,Z2466⟩,⟨⟨(R u79 Z346 79),Z3908,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1205 u20 20) u56 56),(R u37 Z1971 37),(R u120 Z2678 120)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4040,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R u21 Z1449 21),Z2164,(R u57 Z2928 57)⟩,⟨⟨(R u79 Z773 79),Z4116,(R u79 Z773 79),(R u79 Z773 79)⟩,Z1609,Z2333,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1065 85),Z1852,Z2544⟩,⟨⟨Z403,Z3952,Z403,Z403⟩,(R u57 Z1242 57),Z2016,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u76 Z593 76),Z4058,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1512,Z2207,(R u121 Z2944 121)⟩,⟨⟨(R u79 (R u76 Z808 76) 79),Z4136,(R u79 (R u76 Z808 76) 79),(R u79 (R u76 Z808 76) 79)⟩,(R u101 (R u65 Z1704 65) 101),Z2359,(R u120 Z3308 120)⟩⟩,⟨⟨⟨Z177,Z3703,Z177,Z177⟩,(R u85 Z1104 85),(R u101 Z1891 101),Z2593⟩,⟨⟨Z455,Z3992,Z455,Z455⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u120 Z2049 120),Z2824⟩,⟨⟨Z650,Z4078,Z650,Z650⟩,Z1543,(R u76 Z2258 76),(R u121 Z3040 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4166,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1753,Z2390,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R u1 Z9 1),(R u1 Z9 1)⟩,Z883,Z1758,(R Z2408 u15 15)⟩,⟨⟨(R u76 Z182 76),Z3756,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1109 85),(R u101 Z1898 101),Z2606⟩,⟨⟨Z476,Z4002,Z476,Z476⟩,Z1352,(R u120 Z2056 120),(R u120 Z2839 120)⟩,⟨⟨(R Z669 u69 69),Z4083,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1553,Z2263,(R u92 Z3098 92)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,(R u1 Z38 1),(R u1 Z38 1)⟩,Z954,Z1796,(R u79 Z2428 79)⟩,⟨⟨Z291,Z3868,Z291,Z291⟩,(R u85 Z1157 85),(R u101 Z1938 101),Z2645⟩,⟨⟨(R u76 Z500 76),(R Z4027 u20 20),(R u76 Z500 76),(R u76 Z500 76)⟩,(R u92 (R u76 Z1428 76) 92),Z2112,(R u120 Z2906 120)⟩,⟨⟨Z721,Z4103,Z721,Z721⟩,Z1588,(R u101 Z2310 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3547,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u92 Z1020 92),(R (R Z1839 u44 44) u164 164),Z2483⟩,⟨⟨Z372,Z3917,Z372,Z372⟩,(R u120 Z1218 120),(R u101 Z1985 101),(R u120 Z2685 120)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4045,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R u85 Z1475 85),Z2169,(R u121 Z2933 121)⟩,⟨⟨Z791,Z4123,Z791,Z791⟩,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u62 Z2341 62),Z3259⟩⟩,⟨⟨⟨Z139,Z3651,Z139,Z139⟩,(R u85 (R Z1075 u69 69) 85),Z1869,Z2554⟩,⟨⟨(R u1 Z411 1),Z3958,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1268 121),Z2029,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4065,(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,Z1517,Z2220,(R u121 Z2980 121)⟩,⟨⟨(R u79 Z813 79),Z4143,(R u79 Z813 79),(R u79 Z813 79)⟩,Z1726,Z2373,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3427,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z904 u20 20),Z1765,Z2413⟩,⟨⟨Z186,Z3773,Z186,Z186⟩,Z1128,(R u37 Z1906 37),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R Z480 u12 12),Z4012,(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u57 Z2067 57),Z2850⟩,⟨⟨Z683,Z4087,Z683,Z683⟩,Z1560,(R u76 Z2267 76),(R u62 (R u57 Z3111 57) 62)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3501,(R u1 Z45 1),(R u1 Z45 1)⟩,Z969,Z1800,Z2439⟩,⟨⟨Z300,Z3901,Z300,Z300⟩,(R u85 Z1168 85),Z1957,Z2650⟩,⟨⟨Z505,(R Z4033 u20 20),Z505,Z505⟩,(R u92 (R u76 Z1434 76) 92),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z2910 120)⟩,⟨⟨(R u79 Z761 79),Z4107,(R u79 Z761 79),(R u79 Z761 79)⟩,(R u79 Z1595 79),(R u101 Z2317 101),Z3211⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3608,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1038,(R (R Z1844 u44 44) u164 164),Z2487⟩,⟨⟨Z383,Z3945,Z383,Z383⟩,(R u120 Z1223 120),(R u101 Z1995 101),(R u120 Z2690 120)⟩,⟨⟨(R u79 Z550 79),Z4051,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1500,Z2185,(R u121 Z2937 121)⟩,⟨⟨(R (R Z798 u12 12) u15 15),Z4127,(R (R Z798 u12 12) u15 15),(R (R Z798 u12 12) u15 15)⟩,(R u37 (R u1 Z1666 1) 37),(R u62 Z2345 62),Z3263⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3666,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u21 Z1079 21),(R u37 Z1875 37),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u65 Z434 65),Z3983,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1280 121),Z2042,(R Z2776 u56 56)⟩,⟨⟨(R u76 Z613 76),Z4069,(R u76 Z613 76),(R u76 Z613 76)⟩,Z1521,Z2251,(R u121 Z3027 121)⟩,⟨⟨Z818,Z4149,Z818,Z818⟩,Z1732,(R Z2380 u126 126),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3447,(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,Z1774,(R u79 Z2417 79)⟩,⟨⟨(R Z272 u5 5),Z3816,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1133 21),(R u37 Z1911 37),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u76 Z489 76),(R Z4019 u20 20),(R u76 Z489 76),(R u76 Z489 76)⟩,(R u92 Z1376 92),(R u57 Z2080 57),(R u120 Z2889 120)⟩,⟨⟨(R Z695 u142 142),Z4091,(R Z695 u142 142),(R Z695 u142 142)⟩,(R Z1574 u15 15),Z2276,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3517,(R u65 Z65 65),(R u65 Z65 65)⟩,Z981,Z1810,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u79 Z335 79),Z3905,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1182,(R u37 Z1961 37),(R u120 Z2674 120)⟩,⟨⟨Z532,Z4037,Z532,Z532⟩,(R u92 (R u76 Z1439 76) 92),Z2154,(R u57 Z2925 57)⟩,⟨⟨(R u79 Z769 79),Z4113,(R u79 Z769 79),(R u79 Z769 79)⟩,(R u79 Z1599 79),Z2329,Z3231⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1061 85),Z1849,(R u121 Z2516 121)⟩,⟨⟨Z400,Z3949,Z400,Z400⟩,(R u120 Z1228 120),(R u101 Z2000 101),Z2700⟩,⟨⟨(R u79 Z556 79),Z4055,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u62 Z1507 62),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2941 121)⟩,⟨⟨(R u79 Z805 79),Z4133,(R u79 Z805 79),(R u79 Z805 79)⟩,(R u101 (R u65 Z1692 65) 101),(R u62 Z2349 62),(R u120 Z3299 120)⟩⟩,⟨⟨⟨Z174,Z3690,Z174,Z174⟩,(R u21 Z1083 21),(R u37 (R Z1888 u5 5) 37),Z2590⟩,⟨⟨(R u65 Z446 65),Z3988,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1296,Z2046,(R Z2804 u126 126)⟩,⟨⟨(R u79 Z645 79),Z4073,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1537,Z2255,(R u121 Z3037 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4157,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1750,Z2385,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3473,(R u65 Z32 65),(R u65 Z32 65)⟩,Z929,Z1785,(R u79 Z2424 79)⟩,⟨⟨Z287,Z3824,Z287,Z287⟩,(R u21 Z1143 21),(R u101 Z1933 101),Z2641⟩,⟨⟨(R u76 Z496 76),(R Z4023 u20 20),(R u76 Z496 76),(R u76 Z496 76)⟩,(R u92 Z1422 92),(R u121 Z2100 121),(R u120 Z2893 120)⟩,⟨⟨Z707,Z4097,Z707,Z707⟩,Z1583,(R u37 Z2290 37),(R u62 Z3166 62)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3524,(R u65 Z70 65),(R u65 Z70 65)⟩,Z985,Z1817,Z2472⟩,⟨⟨(R Z349 u69 69),Z3909,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1214,(R u37 Z1972 37),(R u120 Z2679 120)⟩,⟨⟨(R u76 Z541 76),Z4041,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u21 Z1452 21),Z2165,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u79 Z774 79),Z4117,(R u79 Z774 79),(R u79 Z774 79)⟩,Z1620,(R u62 Z2335 62),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1066 85),Z1865,Z2547⟩,⟨⟨Z404,Z3953,Z404,Z404⟩,(R u57 Z1245 57),Z2018,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4059,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,(R u62 Z1513 62),Z2214,(R u121 Z2945 121)⟩,⟨⟨(R u79 (R u76 Z809 76) 79),Z4138,(R u79 (R u76 Z809 76) 79),(R u79 (R u76 Z809 76) 79)⟩,Z1712,Z2362,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3742,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1105 85),(R u101 Z1892 101),Z2594⟩,⟨⟨Z459,Z3994,Z459,Z459⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u120 Z2051 120),(R Z2829 u56 56)⟩,⟨⟨Z651,Z4079,Z651,Z651⟩,(R Z1548 u126 126),(R u76 Z2259 76),(R u121 Z3041 121)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1754,Z2394,Z3372⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
