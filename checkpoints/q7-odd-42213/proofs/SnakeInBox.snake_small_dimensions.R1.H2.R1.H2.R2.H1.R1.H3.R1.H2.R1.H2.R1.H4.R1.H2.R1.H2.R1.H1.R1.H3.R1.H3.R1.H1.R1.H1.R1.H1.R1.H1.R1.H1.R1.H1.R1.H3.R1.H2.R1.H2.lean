import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136352864600136) (lf 57349) (lf 57349)) (lf 11437260579666835947542) (lf 6510321741) (lf 3424565)) (node (lf 30238650327059) (lf 17181425852) (lf 55531981545509) (lf 3473761)) (node (lf 1026919682631049378) (lf 15638012103) (lf 909415) (lf 13087408144)) (node (lf 3288719399) (lf 123709085556937) (lf 25502122044) (lf 1335403))) (node (node (node (lf 1630343) (lf 15033262176) (lf 1630343) (lf 1630343)) (lf 1405189058262892584) (lf 995415378645057692) (lf 3326269)) (node (lf 102815008776339) (lf 42336097181701) (lf 56631493189671) (lf 3408231)) (node (lf 127004935774343) (lf 1053962173398220994) (lf 811091) (lf 13087506460)) (node (lf 12819226767) (lf 14698569875) (lf 3260675) (lf 136350717116456))) (node (node (lf 94568470151309) (lf 4094124061) (lf 123710025195679) (lf 3457353)) (node (lf 104464276209806) (lf 1630279) (lf 136904835916005) (lf 3252619)) (node (lf 11879653543) (lf 5436465223) (lf 1728691) (lf 13087522846)) (node (lf 1466419) (lf 1540278906820018198) (lf 3326231) (lf 116560447045686))) (node (node (lf 936845489248256140) (lf 4228309039) (lf 1585320401457250336) (lf 3490133)) (node (lf 1466531) (lf 127007083520135) (lf 909419) (lf 3539325)) (node (lf 1925295) (lf 16040845519) (lf 25233924152) (lf 1597475)) (node (lf 33538930286629) (lf 16846135515) (lf 3424553) (lf 15301640259)))) (node (node (node (node (lf 1335431) (lf 126458065109076) (lf 1335431) (lf 1335431)) (lf 105015642841255) (lf 6241820701) (lf 3359031)) (node (lf 47830836371463) (lf 1597507) (lf 1603336999258325028) (lf 3162467)) (node (lf 56628003282983) (lf 876623) (lf 909359) (lf 123154966773776)) (node (lf 3154436111) (lf 1728595) (lf 25636487262) (lf 98967321215016))) (node (node (node (lf 1187975) (lf 15301697636) (lf 1187975) (lf 1187975)) (lf 11584834534455804051482) (lf 6510338135) (lf 3547567)) (node (lf 33537319477275) (lf 55531042086981) (lf 13208364209366475784230) (lf 3539303)) (node (lf 6715398561535624495238) (lf 7315529805) (lf 2023669) (lf 123155772080156)) (node (lf 1450033) (lf 186922681647172) (lf 3416479) (lf 109963242962996))) (node (node (lf 96217938927759) (lf 4094009373) (lf 122610245099679) (lf 3195211)) (node (lf 18144022470673) (lf 56630687899719) (lf 136904835915945) (lf 3449251)) (node (lf 15637815465) (lf 7449731143) (lf 16712114357) (lf 123155906297886)) (node (lf 3959873587) (lf 122060220809414) (lf 3293473) (lf 126456051843126))) (node (node (lf 1466515) (lf 12819325111) (lf 141302345474257) (lf 3424599)) (node (lf 55528357437477) (lf 7896134315035445444742) (lf 1925347) (lf 3441023)) (node (lf 1417261) (lf 5436465225) (lf 141303956300009) (lf 13423108168)) (node (lf 1387141674136125476) (lf 14698569883) (lf 3195179) (lf 1925187)))) (node (node (node (node (lf 106663500726406) (lf 123159664394326) (lf 106663500726406) (lf 106663500726406)) (lf 135252682399922) (lf 123709890977949) (lf 3506487)) (node (lf 10256777031044682629126) (lf 811075) (lf 9003074085041039229124) (lf 3342691)) (node (lf 56628540203047) (lf 1679555) (lf 131407344681134) (lf 136349106503696)) (node (lf 91277957943850287122137102) (lf 6107619411) (lf 210014103650366) (lf 109962437656616))) (node (node (node (lf 1646737) (lf 15772467302) (lf 1646737) (lf 1646737)) (lf 12819325083) (lf 6376087639) (lf 3342661)) (node (lf 12684861595) (lf 117111747322053) (lf 128108608413863) (lf 3441009)) (node (lf 31338833174565) (lf 14027432133) (lf 2007219) (lf 15771861020)) (node (lf 3288670225) (lf 1098999269653364932) (lf 3547567) (lf 125356405981236))) (node (node (lf 113811198828687) (lf 12685058221) (lf 1004422578034032798) (lf 3359055)) (node (lf 1297054836638056464) (lf 56630687883271) (lf 128108474212521) (lf 3187075)) (node (lf 876603) (lf 100949364644900102929432590) (lf 16712130791) (lf 15771877406)) (node (lf 12282405043) (lf 1108007568553951430) (lf 3309861) (lf 13422362691))) (node (node (lf 1482899) (lf 12819226783) (lf 140752589652176) (lf 3391835)) (node (lf 55528894275589) (lf 1477224663142154308) (lf 893005) (lf 85771570872336)) (node (lf 4094009381) (lf 6510223437) (lf 140754200477940) (lf 14362632278)) (node (lf 1098981675319574692) (lf 53332555817045) (lf 3457327) (lf 16644595832)))) (node (node (node (node (lf 4764917767) (lf 15772336214) (lf 4764917767) (lf 4764917767)) (lf 31339772813353) (lf 121510330736797) (lf 3326265)) (node (lf 87421711769747) (lf 1859779) (lf 9003074083391570215076) (lf 3457381)) (node (lf 88859811120685952352403462) (lf 1794255) (lf 202317522370608) (lf 92369446043676)) (node (lf 16040468655) (lf 14698586323) (lf 3187075) (lf 125355600674856))) (node (node (lf 24740957921293) (lf 9224227824150620029082) (lf 6376054815) (lf 3342663)) (node (lf 34636831121435) (lf 954875284611965122) (lf 8781695141208057757862) (lf 3539313)) (node (lf 1333091880732508196) (lf 13758931085) (lf 2023603) (lf 92369580261406)) (node (lf 11879686313) (lf 47834326425623) (lf 3522833) (lf 136351522422836))) (node (node (lf 10035389090458612408334) (lf 1564735) (lf 53332689952801) (lf 3375445)) (node (lf 417827) (lf 118211393167559) (lf 1117020816129196200) (lf 3416479)) (node (lf 1532077) (lf 14027448463) (lf 16577781943) (lf 12080021539)) (node (lf 12282388627) (lf 6376087635) (lf 3309863) (lf 14362001475))) (node (node (lf 1745053) (lf 17248542909) (lf 15504023779) (lf 3318163)) (node (lf 125906229469349) (lf 180325276262470) (lf 7315693613) (lf 92368640737296)) (node (lf 15906250925) (lf 6510223377) (lf 138004414546106) (lf 15302156388)) (node (lf 34638307680279) (lf 6241869853) (lf 3277107) (lf 125357748158536))))) (node (node (node (node (node (lf 155655) (lf 117661971955796) (lf 155655) (lf 155655)) (lf 11437233557518980268054) (lf 6510321693) (lf 3473717)) (node (lf 47830836371475) (lf 140750240579760) (lf 59930162274341) (lf 3490145)) (node (lf 1368103) (lf 15638012101) (lf 7449927759) (lf 109960827043856)) (node (lf 4228259887) (lf 123709085556881) (lf 208914457788476) (lf 1925283))) (node (node (node (lf 11208351879) (lf 15772418144) (lf 11208351879) (lf 11208351879)) (lf 4228358203) (lf 1008927826794610844) (lf 3211583)) (node (lf 981871590655615122) (lf 55531042054213) (lf 61029808136231) (lf 3424615)) (node (lf 100617059360903) (lf 1679437) (lf 811059) (lf 109961632350236)) (node (lf 16040583343) (lf 1744981) (lf 3293443) (lf 100067638165556))) (node (node (lf 112160656195725) (lf 33538661785629) (lf 123710025162959) (lf 3490121)) (node (lf 122056462254222) (lf 47834058006599) (lf 128108608659657) (lf 3375481)) (node (lf 128104984289447) (lf 6376005711) (lf 9224480056518695862450) (lf 109961766567966)) (node (lf 3691421747) (lf 1540282755446259734) (lf 3490077) (lf 117659958689846))) (node (node (lf 1204243) (lf 4228309023) (lf 1585320401323032608) (lf 3539285)) (node (lf 1859747) (lf 127008023109831) (lf 876643) (lf 3359103)) (node (lf 1532067) (lf 14966972559) (lf 25233924152) (lf 1335363)) (node (lf 11363464596172608782372) (lf 14832853147) (lf 3457321) (lf 15302418532)))) (node (node (node (node (lf 1597575) (lf 14227955796) (lf 1597575) (lf 1597575)) (lf 135802505322663) (lf 6241755165) (lf 3408183)) (node (lf 47832447049751) (lf 565315) (lf 1603340847750348836) (lf 3195235)) (node (lf 30239321546759) (lf 876635) (lf 7449927759) (lf 125353990062096)) (node (lf 7449468967) (lf 5839167571) (lf 25636487230) (lf 100066832859176))) (node (node (node (lf 1384583) (lf 15772450916) (lf 1384583) (lf 1384583)) (lf 12819341499) (lf 53332690001951) (lf 3178821)) (node (lf 51131384602653) (lf 55531042021381) (lf 1612345298024710182) (lf 3285391)) (node (lf 8486285992611741450374) (lf 6241755205) (lf 2056437) (lf 125354795368476)) (node (lf 3288719401) (lf 1531274456545771588) (lf 3449251) (lf 116560312827956))) (node (node (lf 113810124972175) (lf 11658617006051033448476) (lf 122609976598687) (lf 3244363)) (node (lf 53328528793629) (lf 47833655336967) (lf 128108608430249) (lf 3473785)) (node (lf 1044931881915957412) (lf 7449862223) (lf 16443547861) (lf 125354929586206)) (node (lf 3691405331) (lf 135254830145746) (lf 3326241) (lf 12214689846))) (node (node (lf 1728659) (lf 12819325087) (lf 123709958095056) (lf 3473751)) (node (lf 29139809902597) (lf 8486430125394151096454) (lf 2056427) (lf 3473791)) (node (lf 3288703013) (lf 6510223439) (lf 141303956283625) (lf 14227767331)) (node (lf 1387141674337476644) (lf 16846119067) (lf 3244331) (lf 1597547)))) (node (node (node (node (lf 4630814725) (lf 125358687682646) (lf 4630814725) (lf 4630814725)) (lf 135252212596902) (lf 123709890928845) (lf 3522871)) (node (lf 1269787) (lf 1614019) (lf 9003074085041039229092) (lf 3375461)) (node (lf 56628540137479) (lf 1794253) (lf 7449976913) (lf 86871887822876)) (node (lf 11879702695) (lf 5839151123) (lf 17249018081) (lf 116559507521576))) (node (node (node (lf 1646761) (lf 136354877866086) (lf 1646761) (lf 1646761)) (lf 16845889723) (lf 6376087583) (lf 3211591)) (node (lf 14832345243) (lf 125907840344261) (lf 131407143297191) (lf 3457393)) (node (lf 31339370061863) (lf 14832771277) (lf 2056439) (lf 136349911810076)) (node (lf 11215841098488869093392) (lf 1761367) (lf 3383707) (lf 126455917625396))) (node (node (lf 927837190414786694) (lf 12685058205) (lf 1843297) (lf 3211601)) (node (lf 1335331) (lf 98530627489893313900199942) (lf 136904835670185) (lf 3219847)) (node (lf 10994736881380318609442) (lf 14027448519) (lf 16712130775) (lf 136350046027806)) (node (lf 12550840499) (lf 1794139) (lf 3326245) (lf 13423370312))) (node (node (lf 1745043) (lf 105015642808479) (lf 1859683) (lf 3440987)) (node (lf 88255274378863047984037892) (lf 1477224663142154308) (lf 892973) (lf 86871082516496)) (node (lf 7315234853) (lf 6510223433) (lf 136905708437736) (lf 15033172003)) (node (lf 1499191) (lf 6510321755) (lf 3522863) (lf 116561655005256)))) (node (node (node (node (lf 4765048839) (lf 136353804124246) (lf 4765048839) (lf 4765048839)) (lf 66524279136309) (lf 1008927827197329612) (lf 3391803)) (node (lf 102815008792731) (lf 1613893) (lf 9003074085041038983332) (lf 3506533)) (node (lf 100617059377319) (lf 1925327) (lf 1657385143260282928) (lf 98966515908636)) (node (lf 12819226791) (lf 14295916691) (lf 3195139) (lf 126455112319016))) (node (node (lf 42333143965709) (lf 1548349) (lf 6375989279) (lf 3375433)) (node (lf 34636831121431) (lf 1026932878649893058) (lf 9076843046387410583718) (lf 3359091)) (node (lf 1333096278779019300) (lf 15906611405) (lf 2056371) (lf 98966650126366)) (node (lf 11879686289) (lf 52232641372183) (lf 3211543) (lf 12214362166))) (node (node (lf 10035389090458612408332) (lf 4228341815) (lf 1585320401457348688) (lf 3391829)) (node (lf 811043) (lf 127007486189767) (lf 1117020815994978472) (lf 3441021)) (node (lf 1925293) (lf 14966972615) (lf 16577650871) (lf 12080930868)) (node (lf 6863008549520194945170) (lf 12765570287955625000986) (lf 3326247) (lf 14362894422))) (node (node (lf 1745077) (lf 17248542897) (lf 1876069) (lf 3375457)) (node (lf 125906229502117) (lf 180325276262468) (lf 130307497500845) (lf 98965710602256)) (node (lf 11611185293) (lf 101553310987325458780586000) (lf 7315628093) (lf 15435874339)) (node (lf 30239992635415) (lf 53332555767885) (lf 3326259) (lf 126457259802696))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123159530176596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11437260579666835849238) (lf 6241820749) (lf 3506485)) (node (lf 47832446984211) (lf 17181425840) (lf 1603340847750594628) (lf 3514795)) (node (lf 30239724216359) (lf 15638077641) (lf 7449927727) (lf 116557896908816)) (node (lf 7449485359) (lf 123709085524113) (lf 208914457788476) (lf 16643981347))) (node (node (node (lf 13355835527) (lf 136354475212896) (lf 13355835527) (lf 13355835527)) (lf 4094124083) (lf 1826911) (lf 3277119)) (node (lf 981886983818403986) (lf 46734143692805) (lf 1612349146651181126) (lf 3457383)) (node (lf 127005875364007) (lf 5436448837) (lf 679987) (lf 116558702215196)) (node (lf 16040452239) (lf 1531274456545771588) (lf 3326211) (lf 12080144436))) (node (node (lf 9961593105864873598982) (lf 4094074925) (lf 123710025162911) (lf 3539273)) (node (lf 122058542669978) (lf 56630151028807) (lf 128108608659625) (lf 3408249)) (node (lf 15637749927) (lf 7449747535) (lf 16712114405) (lf 116558836432926)) (node (lf 3959857203) (lf 12617996332616565440534) (lf 3522845) (lf 123157516910646))) (node (node (lf 3422740499) (lf 4228243487) (lf 141302345490653) (lf 3359063)) (node (lf 1351717) (lf 118211393151111) (lf 1941739) (lf 3383707)) (node (lf 1925307) (lf 1712209) (lf 25233924152) (lf 1597603)) (node (lf 1387141674337476658) (lf 14967070931) (lf 3522857) (lf 15435874371)))) (node (node (node (node (lf 1335443) (lf 15772319828) (lf 1335443) (lf 1335443)) (lf 104465887019174) (lf 105180088500219139439820828) (lf 3424567)) (node (lf 47832446984199) (lf 581699) (lf 125909316706469) (lf 3228003)) (node (lf 56628540153895) (lf 12175328519692063703106) (lf 7449927727) (lf 126453501706256)) (node (lf 4228243471) (lf 6107603027) (lf 25636356158) (lf 11274838056))) (node (node (node (lf 1646727) (lf 136354743648356) (lf 1646727) (lf 1646727)) (lf 12685107355) (lf 6510338127) (lf 3227973)) (node (lf 10478164998020239958042) (lf 97926681079912863791333380) (lf 1612349146650951718) (lf 3375473)) (node (lf 1384489) (lf 7315497029) (lf 2007267) (lf 126454307012636)) (node (lf 3288703017) (lf 186923151433796) (lf 3482023) (lf 117659824472116))) (node (node (lf 96217938911367) (lf 12685107381) (lf 1008928926708973774) (lf 3293515)) (node (lf 53328528793617) (lf 56629748359175) (lf 136904835899593) (lf 3506553)) (node (lf 385069) (lf 6375989263) (lf 16443547829) (lf 126454441230366)) (node (lf 3959840787) (lf 135254360342726) (lf 3178789) (lf 15772074038))) (node (node (lf 14161240211) (lf 12819292335) (lf 140752589668572) (lf 3490135)) (node (lf 55528894308389) (lf 1646665) (lf 1941613) (lf 3506559)) (node (lf 4094042157) (lf 53331750395977) (lf 1153058410315284712) (lf 14228414548)) (node (lf 12685058213) (lf 9224371956933029675162) (lf 3309867) (lf 1925315)))) (node (node (node (node (lf 1105927) (lf 126458199326806) (lf 1105927) (lf 1105927)) (lf 135252682399910) (lf 123709890928797) (lf 3227961)) (node (lf 32437673631771) (lf 1630403) (lf 8707908163813707907236) (lf 3391845)) (node (lf 88858040197222780681601030) (lf 1925325) (lf 7449976881) (lf 10469269532)) (node (lf 12819243183) (lf 102157552558725185994768402) (lf 17249009888) (lf 117659019165736))) (node (node (node (lf 109962438246534) (lf 16643981419) (lf 109962438246534) (lf 109962438246534)) (lf 12550824091) (lf 6376054863) (lf 3227975)) (node (lf 990895282651873420) (lf 125908377215173) (lf 9076870068535266394310) (lf 3482023)) (node (lf 31339370061861) (lf 15906513101) (lf 2023651) (lf 10603487262)) (node (lf 11879702697) (lf 52232641470535) (lf 3326223) (lf 12080472116))) (node (node (lf 927837191354310790) (lf 12684992669) (lf 53332690051153) (lf 3227987)) (node (lf 303139) (lf 98531217785703672605851654) (lf 1049465172316979368) (lf 3375485)) (node (lf 1433773) (lf 14966989007) (lf 16712130743) (lf 11274616867)) (node (lf 12148170899) (lf 6376104027) (lf 3211559) (lf 14227767363))) (node (node (lf 14295474323) (lf 860289795624386718) (lf 6913040483) (lf 3178845)) (node (lf 88255274414894044026257412) (lf 1477224663142154308) (lf 7315497005) (lf 9663963152)) (node (lf 7315365933) (lf 53331750363153) (lf 140754200477928) (lf 15033720928)) (node (lf 34638441930791) (lf 6241869909) (lf 3178801) (lf 117661166649416)))) (node (node (node (node (lf 1171591) (lf 125359358771296) (lf 1171591) (lf 1171591)) (lf 66524279136297) (lf 1008927827197329564) (lf 3178813)) (node (lf 120407194837147) (lf 46734412161093) (lf 1892455) (lf 3539301)) (node (lf 100616656707719) (lf 1794243) (lf 202317522141232) (lf 100066027552796)) (node (lf 11745419407) (lf 14698602707) (lf 3227907) (lf 11275165736))) (node (node (lf 112710479126669) (lf 33539064504349) (lf 105784551419033653416149022) (lf 3408201)) (node (lf 34636696870935) (lf 1026937276696404162) (lf 9076870068535266164902) (lf 3391859)) (node (lf 1333096279248805926) (lf 8707854109071898083468) (lf 1859795) (lf 100066161770526)) (node (lf 11879653521) (lf 1540282755446358086) (lf 3227927) (lf 13087719478))) (node (node (lf 11879456911) (lf 4228341791) (lf 1585320401457348640) (lf 3424597)) (node (lf 1351843) (lf 127008023060679) (lf 1925227) (lf 3473789)) (node (lf 1433763) (lf 16040714439) (lf 2039929) (lf 12214255651)) (node (lf 1482805) (lf 14967087323) (lf 3375401) (lf 15033172035))) (node (node (lf 14295670941) (lf 17248526513) (lf 59930162520133) (lf 3408225)) (node (lf 810742502202319010) (lf 114912455614661) (lf 130307833036972) (lf 100065222246416)) (node (lf 15906218149) (lf 123709085573321) (lf 25502253148) (lf 15436374118)) (node (lf 34638307581975) (lf 6510321749) (lf 3375413) (lf 13422649416))))) (node (node (node (node (node (lf 1204359) (lf 125358553464916) (lf 1204359) (lf 1204359)) (lf 11437260579116744491030) (lf 51132995575837) (lf 3522869)) (node (lf 30238650327047) (lf 17181409456) (lf 1603340847750594596) (lf 3539297)) (node (lf 25841275035655) (lf 1044949476249747652) (lf 909391) (lf 117657408552976)) (node (lf 4228243495) (lf 941365585509941392) (lf 7449862207) (lf 16644333688))) (node (node (node (lf 13356032135) (lf 126459138850916) (lf 13356032135) (lf 13356032135)) (lf 4228341811) (lf 6510338139) (lf 3350935)) (node (lf 1286173) (lf 55530236715013) (lf 1612349146651181094) (lf 3506535)) (node (lf 127005875298439) (lf 6241787981) (lf 203416228479026) (lf 117658213859356)) (node (lf 8781505959783715618958) (lf 186923151433810) (lf 3350935) (lf 13087703092))) (node (node (lf 87420906365063) (lf 4094074909) (lf 123710025097375) (lf 3162443)) (node (lf 122058542669966) (lf 43435608825863) (lf 136904835915977) (lf 3424633)) (node (lf 128104984289445) (lf 6375989319) (lf 16712114389) (lf 117658348077086)) (node (lf 3557187603) (lf 1108007568553951430) (lf 3211553) (lf 125356540198966))) (node (node (lf 1269907) (lf 11732412989545260630046) (lf 141302345490641) (lf 3408215)) (node (lf 29140078370853) (lf 127008023044231) (lf 1958123) (lf 3408255)) (node (lf 1053944579064430754) (lf 53331750412361) (lf 25233924152) (lf 13422362659)) (node (lf 1387139475112869924) (lf 14967070875) (lf 3162411) (lf 15436636262)))) (node (node (node (node (lf 1597587) (lf 136353669906516) (lf 1597587) (lf 1597587)) (lf 1107989974220161190) (lf 123709890978005) (lf 3473719)) (node (lf 10256632915856606773254) (lf 680003) (lf 128108474179749) (lf 3309923)) (node (lf 56627600613383) (lf 1695949) (lf 131407344877774) (lf 15771762704)) (node (lf 7449600047) (lf 5704933395) (lf 210014103650366) (lf 13087604776))) (node (node (node (lf 1384593) (lf 15435915366) (lf 1384593) (lf 1384593)) (lf 16845873339) (lf 6510338079) (lf 3293509)) (node (lf 10478164998020239958028) (lf 97926681115943859833552900) (lf 135805324288167) (lf 3408241)) (node (lf 26940786663461) (lf 7315628109) (lf 2007251) (lf 10469859356)) (node (lf 3288702993) (lf 14832804037) (lf 3514795) (lf 123157382692916))) (node (node (lf 113810124955783) (lf 12685107357) (lf 1008928926708908190) (lf 3342667)) (node (lf 53328528777233) (lf 56630687948871) (lf 136904835899561) (lf 3539321)) (node (lf 876591) (lf 7449731087) (lf 16443416757) (lf 10604077086)) (node (lf 92484965266054652776169490) (lf 135254830145734) (lf 3227941) (lf 136351656640566))) (node (node (lf 1286291) (lf 12819292319) (lf 140752589668560) (lf 3539287)) (node (lf 55528088969221) (lf 44535120453701) (lf 893029) (lf 3539327)) (node (lf 7315267629) (lf 5436448841) (lf 1153058410315284712) (lf 14362001443)) (node (lf 16443220149) (lf 1810525) (lf 3326251) (lf 16643981379)))) (node (node (node (node (lf 2617434119) (lf 14362173526) (lf 2617434119) (lf 2617434119)) (lf 1107989974220161190) (lf 123709890863261) (lf 3309881)) (node (lf 50029859676187) (lf 1728707) (lf 9003056068993060733092) (lf 3424613)) (node (lf 88859811084653856798556166) (lf 1695939) (lf 202317522370640) (lf 10940022812)) (node (lf 11879702671) (lf 14430150867) (lf 3162371) (lf 123156577386536))) (node (node (node (lf 1155085) (lf 16644923512) (lf 1155085) (lf 1155085)) (lf 16845856923) (lf 52232641437727) (lf 3293511)) (node (lf 1302559) (lf 125908377247941) (lf 9076870068535266394278) (lf 3506545)) (node (lf 10920724719606218145828) (lf 15906480325) (lf 2023635) (lf 10940039198)) (node (lf 11879702673) (lf 52232641470487) (lf 3375377) (lf 15772057652))) (node (node (lf 1187857) (lf 851282596235411612) (lf 53332690051105) (lf 3277139)) (node (lf 319523) (lf 98531217821735768159698950) (lf 9150634525732254580904) (lf 3391869)) (node (lf 1417379) (lf 16040730831) (lf 16577781975) (lf 11275624488)) (node (lf 12550856883) (lf 6241869907) (lf 3227943) (lf 14228676692))) (node (node (lf 1482909) (lf 12819341489) (lf 106993846205060452603936802) (lf 3211615)) (node (lf 99517413531813) (lf 180324806475844) (lf 7315693645) (lf 10939924496)) (node (lf 11879686309) (lf 5436416017) (lf 140754200461544) (lf 15301640227)) (node (lf 34638441930775) (lf 51133398294557) (lf 3211569) (lf 123158724870216)))) (node (node (node (node (lf 1368199) (lf 126458870415456) (lf 1368199) (lf 1368199)) (lf 66524279119913) (lf 1008927827197264028) (lf 3244349)) (node (lf 120407060603027) (lf 55530505183301) (lf 61029808365607) (lf 3359079)) (node (lf 127005875314855) (lf 1925339) (lf 202317387923504) (lf 10469531676)) (node (lf 16040452263) (lf 14430134419) (lf 3252619) (lf 15771959336))) (node (node (lf 112711552868493) (lf 4094124085) (lf 123710025195735) (lf 3424585)) (node (lf 122608365592731) (lf 1026937276964839618) (lf 9076870067985174806694) (lf 3506547)) (node (lf 1333096279248805924) (lf 1695823) (lf 1859763) (lf 10603749406)) (node (lf 797232803100295312) (lf 1540282755446358038) (lf 3277079) (lf 109963377180726))) (node (node (lf 14027202705) (lf 34638307647519) (lf 12986944728738600452128) (lf 3473749)) (node (lf 1368227) (lf 118210990497927) (lf 893035) (lf 3506557)) (node (lf 1532079) (lf 13893165199) (lf 3080313) (lf 12215148598)) (node (lf 33538661834789) (lf 14832853203) (lf 3408169) (lf 15033983072))) (node (node (lf 116560313417874) (lf 12752224432) (lf 59930162520101) (lf 3440993)) (node (lf 1026915284316102818) (lf 128107132035271) (lf 1957999) (lf 9664225296)) (node (lf 8707709976289488437388) (lf 123709085573265) (lf 25502253116) (lf 1925155)) (node (lf 11437260579666835947558) (lf 53332555767837) (lf 3391797) (lf 15772221512))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4241cc2c90779 0x14e410a483b8052 0x744108420d841a 0x20f6131858c842b) (w 0x15f241fc38b077d 0x1a5c420c5ab0db6 0x13bc151848b1087 0x211e0168010908b)) (q (w 0x1abc424c6d90d29 0x213637286649097 0x1b94304484f8c76 0x2146217883c8c13) (w 0x19f4429c6d90dad 0x126a42bc57d10ab 0x7fa24ac4950a5a 0x3cc0a98261020a))) (q (q (w 0x16642cf85cd0bd6 0x126e00285970b3a 0x173629c853f096d 0x163242cc5010b15) (w 0x216e33485ab0dd2 0x80242ec525077d 0x2186045885f8386 0x42431c38b074d)) (q (w 0x1b94371486580e2 0x1634434c6d510cf 0x21b621c886b8b02 0xf261e48537079d) (w 0x1aba437c44305b2 0x145c2be887190a6 0x9ac138816690e7 0x21d623a84a484d7)))) (q (q (q (w 0x21de37186e50d85 0x1b9432c48798ac6 0x15d243ec66510f7 0x19222bac5770a52) (w 0x1b9433d45778da6 0x21f41d4487f8dc6 0x149a440c38b077a 0x180235dc5b30d76)) (q (w 0x1ad433546018d92 0x134c2ba48838d4a 0x221e3e787bf110b 0x1ce2444c5210911) (w 0x222e3a98743110a 0x19f4446c6d90cb5 0x22462688490911f 0x1a0a449c21b03cd))) (q (q (w 0x156c10846838d0a 0x225e16e83cc912b 0xf2a44cc6c90cb9 0xac41d8489b888a) (w 0x227e16f83c8913b 0x23a450c6e50da9 0x1ec39248a38b76 0x16ec04848a58e36)) (q (w 0x22a60dc8166914f 0x6260c6818903fd 0x1e220c6c1c31125 0x1ea2449c79300f6) (w 0x1ab2455c7f300f6 0x22be34f88ad8dca 0x22c63d1807b0f81 0x203a459c5550ae5))))) (q (q (q (q (w 0x170a45ac7b900f6 0x19e432645af8b5e 0x170e0a9830d0bda 0x1fd445bc5530ae1) (w 0x47410948b99002 0x22f62aa85709177 0x162245fc3890799 0x134c2b9434f869e)) (q (w 0x230e16f80109183 0x17be0a985a70bdd 0x1b12462c52f0799 0x158c463c5ff0db2) (w 0x47410648c9831a 0x2322466c26f1197 0x76410848cf8436 0x234e291848891a3))) (q (q (w 0x1eaa2dec6c10b79 0x2296452807700f2 0x59a2e0c5a70b81 0x1b642ff48d582ee) (w 0x1e1c3f8801091af 0x1984342860491b3 0x23761d481e711b7 0x1a6446fc6b50cbd)) (q (w 0x1224471c3a911c3 0x239e16f83cc91cb 0xeaa474c11b0419 0x1982475c1e90a4a) (w 0xa5446148ed8d0a 0x23be2a083cc9187 0x1b12478c6c90d8d 0x23d61d488f3911a)))) (q (q (q (w 0x1a7a47bc4450791 0x23ee34988f98dca 0x23f629b85410425 0xea247fc0670181) (w 0x17b40a949018a4a 0x240e1f784708bdb 0x1474456c8ad0dc5 0x162a483c58f120b)) (q (w 0x16b43654909915a 0xfb22d6c6b30ac2 0x157a04fc3a1013e 0x1d0400843a191e6) (w 0x156c10947418e6e 0x37c070875f1217 0x180630086da921b 0x1602487c6c90db5))) (q (q (w 0x100c2c049118c02 0x24562a385729227 0x201a48bc8690afd 0x16042bf83fd09de) (w 0x66c0c9827e9233 0x247603780109237 0x17fe2ff86d90bbd 0x113248fc06f108d)) (q (w 0x31c060835b07ce 0x248615a849687cf 0x91c201891103c5 0x249614d82f09247) (w 0x19a2493c3ef0761 0x24ae37489298d92 0x1b2431f492d877a 0xbe4498c67f125f)))))) (q (q (q (q (q (w 0x183249ac4611267 0x7fc306c6e90d92 0x18fc17c49378b1a 0x1b042ce49398b56) (w 0x24f600285eb1277 0x124424b817d09f9 0x25062bc8542927f 0x178635886c90bc1)) (q (w 0x192a4a1c51f026e 0x24ee18680051276 0x100442bc85708b5 0x16a436b8580928b) (w 0x252642a8580928f 0x70c0f1494b88c6 0x253e360864a929b 0x18f24a8c4290779))) (q (q (w 0x7fa4a9c65b0db2 0x3b424449558386 0x16962d385a492af 0xe942d3c5210909) (w 0x16a432d869512b3 0x1bb4341845a92b7 0x16224aec851085e 0x1ba422d857d0a26)) (q (w 0x16cc2d5867b0daa 0x19b22d9c6650cd2 0x184630886658d0a 0x59a336c0ed026d) (w 0xffc1d3495f83ae 0x258e131893692c3 0x13bc3e34965885e 0x25a61c583bc92cf)))) (q (q (q (w 0xf0a4b5c94908b9 0x1844101496d8c22 0x25be34286428c23 0xa1c142825504d5) (w 0x25ce1bc846092e3 0x1f0c4bac2dd0f7d 0xe9c1d6838b0546 0x25e615183a492ef)) (q (w 0x1b6a4bdc5490add 0x25dc3e3497d9132 0x167c2ce800492ef 0x16ac32e83a68b3b) (w 0x16040f286db0a4a 0x1514248459f9222 0xeb44a982f28b57 0xe9c43e895085e7))) (q (q (w 0x14941d3497f8716 0x13bc3fc498183ce 0x1ea415187b09307 0x1f1c15187be930b) (w 0x2626196857c930f 0x37c092895f0421 0x257e0e881f0824b 0x17924c5c3750df5)) (q (w 0x263609e85e58b62 0x1ec24c7c5b10c25 0x13bc3cc499189de 0x9fc12c858a9327) (w 0x265e1b982f8932b 0x21022d8c5b10c0d 0x181e4bb865d12ce 0x54a420c1bd04fd))))) (q (q (q (q (w 0x18f4178493d927a 0x15f436b83730b52 0xff43d48991130a 0x266607d895e92ef) (w 0xbc24cdc91103c9 0x17ac0a9499d86e6 0x267e29181fe8bd7 0x15f44d0c97d074d)) (q (w 0xc324d2c5251347 0x9340b3464b8c96 0x15f4429863c934f 0xdcc27782a305e2) (w 0xff439587231353 0x26b635a86b29357 0xa8c17849af8d02 0x18f24d9c3731363))) (q (q (w 0x1ad432049b59092 0x26e64a983a8936f 0x26ee1b983790e05 0x165e2cc85970009) (w 0x9fa2ccc6b50bc5 0x26f60d485e38476 0x2542308c6110781 0xffc38e49bf8716)) (q (w 0x270e0e182029383 0xf024e2c3730f51 0x1b5c2be49c78a4a 0x272627785a98b52) (w 0xf2a4e5c5310421 0x9641f349cd884a 0x6ec03049cf83fe 0x274e214879493a3)))) (q (q (q (w 0xe6e1cd81d90a85 0x16024eac0c70e75 0x15442b949d78dbe 0x1a6c24549d98962) (w 0x91c4cd49db8d0a 0xff4160897e9337 0xcc4d987f493bb 0x15f436b86d90c7a)) (q (w 0xb0410c879509de 0x277e2a2881307fa 0x277c4cd891d0e4d 0xa5406f83fd13ba) (w 0xba24eec1c3004e 0x6741af81290066 0x1b5c36c860b139e 0x9c14a80df0206))) (q (q (w 0x277e48e8724939f 0x1d144e78919048e 0xa5406f810312ca 0x70c2a28453004e) (w 0x19c06149cf8a8e 0x441ad835f13c3 0x278e14a803305d2 0x22c377898f040d)) (q (w 0x278c3a2883d04c6 0x10a44e782190f26 0x37c08189dd1006 0x273e0e18547004e) (w 0x1b5c36c863d132d 0x247439282471232 0xa5416080df0fe6 0x27762a38545004e))))))) (q (q (q (q (q (q (w 0x674029802f0251 0x1b9c2c682590182 0x4436b80670db2 0xb044d582471232) (w 0x9c48e85470a8a 0xf2c21280df052a 0x1bc24f1c9dd0a5e 0x264c066802f123a)) (q (w 0x24642be845d048e 0x86437286d50cf6 0x10bc42889650dc6 0x9c14a80df0206) (w 0x24660e185470a8a 0x24643a589a90e85 0x278c160854507fa 0x273c16e82e313ba))) (q (q (w 0x151430349198aa2 0x24642a387c107fa 0x154413789ca8c0f 0x264e48881e89233) (w 0x26a61fe840313bd 0x273e12380cb12d5 0x26ac16e897f0e4d 0x26a44e789df123a)) (q (w 0x151c2a282950582 0x13bc2be497f885e 0x24444d281e89353 0x2474389824709de) (w 0x1d2c07683fd0e96 0x24644bf87450e72 0x15142a38607023e 0x2764013829501be)))) (q (q (q (w 0xff42d989be8c0f 0x24661cb83ca8b67 0x24524bfc80d1032 0xfbc2be49a58aa2) (w 0x8dc11a85429357 0x8de21485b2846b 0x15fa2d9c1c312c9 0x19da4ecc4f3048a)) (q (w 0x14a2bbc30d0aee 0x18ec1784677833a 0x277e2a4857293bb 0xb042b9854512ed) (w 0x24543d5497793be 0xb744ef897713c7 0x25de30384b10aa2 0xb043d682370f55))) (q (q (w 0x12c448a89770c0e 0x9444d346078aa2 0x12c44ef860692ef 0x22b428c46078aa2) (w 0x14240d589a78b12 0x279e222846a93cb 0x4f24f4c35308d5 0x13b424945e18bc2)) (q (w 0x266e204899a93d7 0x79c4f6c523090d 0x3b42fe869313df 0x25f42c049f189de) (w 0x91c4f9c40910c6 0x122c0f0857e93eb 0x1524fbc6950dae 0x5dc14349f9833a))))) (q (q (q (q (w 0x242428c49fb81fe 0x27f61e387ac9213 0x27fe1e085210949 0xa1414081b712ed) (w 0x280e20488629403 0xa044fd80fb04d5 0x14042c44a0583e2 0x282620483a6940f)) (q (w 0x25e04a80970b85 0x1ba2482c9050b11 0x151c2b84a0b8d92 0x12ea507c593141b) (w 0x28462a884c108f2 0x22da509c95305f5 0x285e2a48a158b26 0x15fc50cc90f0d2d))) (q (q (w 0x110c1e34a1b8916 0x287e50a87ac943b 0x28861ce843f078d 0x156c511c39f0799) (w 0xa8c44483a8944b 0x93c12a81669113 0x28a614d8498944f 0x129c2bf88a10d3d)) (q (w 0x1602450c47509de 0x28ae20489a19342 0x220e25688830781 0x5640e980ff03e1) (w 0x74e013821281ff 0xbda516c35d0a21 0x14044844a2f936a 0x14342e14a3189de)))) (q (q (q (w 0x14842554a338a16 0x28de2638572946b 0x146451cc6c90d61 0x66c0954a3b8d46) (w 0x150447e8211147b 0x98421885c2947f 0xd0c19484f304b6 0x147428c858b0b12)) (q (w 0x1b9436486ad0dd2 0x434256869f0d46 0x1ab428e4a418a02 0x28ee51d84a69487) (w 0x84c10881d31479 0x7c0954a3d879a 0x228628088a0948b 0x11d428084ef1475))) (q (q (w 0x291e21c883c9477 0x1a8c36486e90b21 0x121c42585188b23 0x29262c985749097) (w 0x23ae123840911d5 0xa14143826d144d 0x9ac1288a049497 0x1f8c0168864949b)) (q (w 0x184c1034a4f8ff2 0x1bbc25386290a46 0x22c21c8a470b22 0x11040524a5184c6) (w 0x295606380c114a7 0x295e1428071032e 0x59c5288743149a 0x28ec52784cd0ffe)))))) (q (q (q (q (q (w 0x140429c85290b26 0x28ec2668778949f 0x9341288a4f0ed2 0xe042384a4f84a6) (w 0x133445087b094b3 0x293e11d8a4f0f52 0x1ea42668a3b0f61 0x2814528874294b7)) (q (w 0x3744fd84cd0ffe 0x14045278a5b03e2 0x27ee29c85290b26 0xeac527c97d0b05) (w 0x2976364869694b7 0x43409682c913f5 0x148417783a493f7 0x1abc32e84a70a3a))) (q (q (w 0x1b6c36c86c90d42 0x177409c4a5f8dae 0x3942c586e30dca 0x14a414081f104b2) (w 0x297c2c041398a72 0x1ec4014a5f8812 0x8ec129872714be 0x204c26688b90272)) (q (w 0x154c294855d1476 0x164c4fd87ad0a02 0x121209cc10d0aa6 0x86409c49fb91c2) (w 0x4c442541399492 0x140423a8a3b09de 0x1efc26687c71097 0x292409c87c30592)))) (q (q (q (w 0x1a8a09cc5550aa6 0x10942374a0b9416 0x21ec3714a5f86ca 0x9642c5886310f7) (w 0x27cc38e4a618502 0x22c4530823b04a6 0x297c2c44a618f46 0x1abc3738a5f8a3a)) (q (w 0x218c20a87c094c7 0x1b5c2c082470e3a 0x298453186d90cb6 0x154c3e1859307de) (w 0xef2530c5550a02 0xd944824a638cd6 0x29842368471084a 0x1a92530c5930a02))) (q (q (w 0x295c4bb4a658d6a 0x28145268253049a 0x1ab43748a5e940b 0x1a7c35186e50d92) (w 0x295252bc501095a 0x1dc0388865003a 0x4342c98a5694ab 0x28f209cc13914c2)) (q (w 0xd944814a3d921a 0x1f1c10c87b094af 0x844533c84b14c3 0x15c42a485450a62) (w 0x19a41df4a698b26 0x15145334a6b8d92 0x299e2c985710a92 0x91c536c40910d9))))) (q (q (q (q (w 0x1d2c48f872b14df 0x1de43d887e31026 0x1bb42c74a719096 0x28f41378a7094e7) (w 0x14bc0968a6703e6 0x15c42a485450a62 0x299e53482590b26 0x1354533884b100d)) (q (w 0x4e42b885450a8e 0x4e62c9812d1492 0x1f2410c807b0f65 0x299e2a385710aaa) (w 0x8ec534c4ef0afd 0x291c53586e894e3 0x28143a684390116 0x1f241c582190f66))) (q (q (w 0x14e42a98555102a 0x20c43be812d0a52 0x28162c98a671012 0x20543a68a6f0e59) (w 0x1f2451e826f123e 0x152426a87b30432 0x15c429785310a8a 0x1f9c3be812d140a)) (q (w 0x164c53388090aea 0x8643e44a6784b2 0x14c42a482110f66 0x164c5338a050ae2) (w 0x12fa09cc139140b 0xd942384a678582 0x15f452b851e94d7 0x1b2435786db14af)))) (q (q (q (w 0x1a5453ac6970db2 0x1f044c389670916 0x1a56530821901da 0x109453bc2590b19) (w 0xfbc11d846d0502 0x1b74375857d0afe 0x1ace28f86b30d6a 0x1b2432e869712b1)) (q (w 0x1976277857d0db6 0x1acc1b2847107de 0x1a543d5898509de 0x15d426384c114c2) (w 0x164c2b885490a8e 0x13bc50d46958aa2 0x27d438946978546 0x1982359c4390e8a))) (q (q (w 0x3b415184ef13b6 0x14c4108869492b3 0x276e2a885930ae2 0x122a50dc1bb1495) (w 0xa8c27789f714ea 0x286c0b349f781da 0x197c30188ea9437 0x29d646d83aa91d7)) (q (w 0x29e61e684b10425 0x204c50d89f50e55 0x21b43fa4a7b9056 0x286c39182470812) (w 0x29ec4fb87ff0e86 0x1634123891694f7 0x286c27784390e4a 0x203440388030e8a)))))))) (q (q (q (q (q (q (q (w 0x27dc3b44a1b94f6 0x295a53dc7790eda 0x1b8c37286d50d5a 0x1d0c52bc4390b1a) (w 0x27de4fb84ef0fea 0xd253ec1030425 0x2a061098a7f803e 0x2a02541c8ad0a3d)) (q (w 0x9640968a7b1436 0x1304136826904de 0x29e44ed8547098e 0x15c429785310d2a) (w 0x286e2a885930aea 0x1eb439d84ef14ad 0x9bc53c8a1b0f62 0x152434a89db04b2))) (q (q (w 0x15c4260852f0a62 0x1a562a885930aea 0x15ca4edc6b50d31 0x15442608a1b8a8a) (w 0x29ee038883a94af 0x18fa09cc6950271 0xbec28f863f9472 0x64c142469586ee)) (q (w 0x9444bb826b150b 0xa1c0dd826a950f 0x1240d34a898502 0x25dc543826b036e) (w 0x7a2543ca8904a2 0x255c34285230c0a 0x1ad41d286990cc2 0x3b415188eb0812)))) (q (q (q (w 0x198648786c68c0b 0x243e2af86998b02 0x1b0a51aca350781 0x10244874a8b909a) (w 0x2a3e43b855e951b 0x20fa548c26902cd 0x2a3c2c6492b9256 0x1ac0e980109527)) (q (w 0x29ea1e7c3cb079e 0x2a560df812b0016 0x157c54bc8f3074d 0x85254dc38b1533) (w 0x5dc54a8a9d8ab2 0xe9a54ac12d12be 0xe2c523887b90f6 0x1f3c40d87530812))) (q (q (w 0x2a6a54fc8b50e66 0x7c0944aa18812 0x246c13f8a951547 0x48c4bb4a95825a) (w 0x1c843988aa590ca 0x1f6a553c2530e3a 0x2a6c40c4aa99536 0x2a9c11d8a8c9557)) (q (w 0x203455287c0954f 0x874553807b0fae 0x2a9400f88d8954b 0x250254aca9500e2) (w 0x250614b8299063a 0x20b2552c4991059 0x2a9e41980fb1462 0x157a556c01f10c9))))) (q (q (q (q (w 0x66c5514aaf8d8a 0x1fb45564aa3825a 0x2ace28088089563 0x2ab255ac4391525) (w 0x9a41058ab11282 0x82e54a8aa303a2 0x257c07d884b1025 0x9a4136816712ee)) (q (w 0x2a9c4af49419032 0x96441b816712ee 0x1f32551c26d04d2 0x2352553c837043a) (w 0x24ac52348d5832a 0x12ea495c08b0872 0x10940634aad8042 0x1dc550871c9563))) (q (q (w 0x1a1432182f8956f 0x1a14366855e9573 0x156440a46438c86 0x834109855b1282) (w 0x196c504468583a2 0x1b1438989418db2 0xe2c549855f0872 0x2aec55a87449577)) (q (w 0x1ec03b826f04b2 0x2a2c2af46858d0a 0x1a16342820c957b 0x2a4a55fc23b121d) (w 0x14044824ac1884a 0x155c1e487c9084a 0x1bf455b87c306ee 0x1efc432802114f6)))) (q (q (q (w 0x8743de8071108e 0x21c428f4ac38d0a 0x11e425f4ac58afa 0x155c27f82bd158f) (w 0xc84280833d1066 0x110c2338465120a 0x2a7c1e48425087e 0x13b43f8826b0082)) (q (w 0x1c444008377158a 0x2b2645a87330812 0x14fc02183390931 0x2b2407d81f102fe) (w 0x2194010807b04f6 0x2b14277882d09da 0x1c4423880106ee 0x10243f88a7b0e22))) (q (q (w 0x77445a80770e66 0x15041e68a9e8087 0x10c0f88a550a72 0x840ac825101f6) (w 0x20b42a68865003e 0x1c441bb8ac509de 0x1ccc20487f114f6 0x10e0ee88b500ee)) (q (w 0x124c19cc4bf09b1 0x6fc29c853f0332 0x2b2e2a6827f03e2 0x1b6413186e70b15) (w 0x69c36b875309fe 0x25dc13e858114aa 0x7c00e823b049a 0x1ccc20487f110ca)))))) (q (q (q (q (q (w 0x69e0ee88b500ee 0x20cc246848f0971 0x24141908501067a 0x10fc221846708ca) (w 0x295454f83c9084a 0x2b2c0df815f0332 0x10456481a704fe 0x2b14277882d0086)) (q (w 0x1ccc00f83770812 0x22d443280210e22 0x77453d807700f6 0x10617687cf0fe2) (w 0xddc02084ed1589 0x1c4439984091002 0x1dc45a8865005a 0x2a9c0ee812d14f6))) (q (q (w 0x2b1a020c1390fe2 0x14042a687c91586 0x2b14482896709fe 0x1efc1e48377084a) (w 0x102400f80210f86 0x2adc37e871d108e 0x1dc03888b110ca 0x10410e87bd14f6)) (q (w 0xddc17d404183ba 0x69e2ab84be8087 0x25a233c5a50009 0x32405680af0072) (w 0x25e21f83c88073 0x20b427783771589 0x123640087330812 0x14044198479034d)))) (q (q (q (w 0xf24212890509fe 0x169611d8a2a891f 0x3ec36bc1790931 0xa041438195037e) (w 0xb2441984790b4a 0x18f417d82f90536 0xe2c431865b0db2 0x15341bb848f1036)) (q (w 0x7c0108801091a 0x1c4439988470812 0x1dc03888b510ca 0x1040ee812d14f6) (w 0xe92246c1390fe2 0x157a247c64111be 0x96414045a58cc2 0x2a4c32dc23b0c83))) (q (q (w 0x237e1e48425121e 0x8446f8a9b0f85 0x22c4432871d0812 0x8743de81dd00ee) (w 0x83a020c041091a 0x2a8a246c26d150a 0x2a0410685290ab2 0x219453d8847003e)) (q (w 0x1fc40e8812d00e2 0x1a12458c0410272 0x82e02081390416 0x1c841e684091551) (w 0x7c43282950fae 0x1a160e880770426 0x237e294852f0a9e 0x10645880410416))))) (q (q (q (q (w 0x84a105c01f0425 0x152445e48b1824e 0x9b40b3883714ab 0xa1c142824d04a2) (w 0x6c453d8710953f 0x2aa62c98aa38fe2 0x2a7e02081a9153e 0x1a1400f829710c9)) (q (w 0x1a1603d81d10426 0x2a7c2ae8a950419 0x2a560d8870690cb 0x1c1255bc7db1076) (w 0x1f5c41d8ac38362 0x9641378ab71576 0x1ec342855b10ca 0x2a7c46f807700e2))) (q (q (w 0x21b43a946858082 0x148c103871c90cb 0x1a8c2c084a70812 0x18a436486d50c26) (w 0x1b8c37786e90dca 0x2942309c5010b16 0x200c3a2886d8a02 0x1c02309c6130f82)) (q (w 0x237e42380310362 0xee44558a2b0e45 0x1b2435184ad0592 0x184c280858b0dd2) (w 0x1262309c07b03ba 0xc5427287ed0572 0x237c26a861304d6 0x2adc29a8551140a)))) (q (q (q (w 0x2a8c2ba88b70ae2 0x1c403d81ef03da 0x8ec3428133025a 0x964143825104a6) (w 0x7b602081a9050a 0x1d4a0f7c2c90959 0x2aa40f646139256 0x29ec37e41ed8082)) (q (w 0x7b410e87bd0362 0x1602020c0410d0a 0x67c10741ed8812 0x8540cd82128d0b) (w 0x18fc17c48df83a2 0x18fe1bb85010a3a 0x1b1a502c475094d 0x26e417b4a399472))) (q (q (w 0x294612c820c9373 0x140428c4a7b8206 0x2a8e164863e953f 0x834554c19d018d) (w 0x64c106427384e6 0x2b1e23a84aa956f 0x10e44824ac98592 0x140416488829597)) (q (w 0x2b362c988bc9107 0x6c43864acf8a92 0x2b4e0d4827e95a3 0x1c2a56ac1b10e05) (w 0x1b243514ad78362 0x2b6e0f9890c95b3 0x1c5c03d8aa10ed9 0x2b7656d877104a6))))))) (q (q (q (q (q (q (w 0x2b744af85290425 0x2b7606f80e101ba 0x2b7656e8acf0f0d 0x1dc438b89f30ed9) (w 0x22dc11d825300f6 0x1e1c2a4859303e2 0x38456e875f043a 0xa12020c04101ba)) (q (w 0x2ada56ec26d156e 0x1c6c5258a27032a 0x2ade11d87b7151a 0x2a4c56fc42508d9) (w 0x243c12c8ae187de 0x1cc008801f041a 0x42571c7ab0f4e 0x48c48e4ae5803e))) (q (q (w 0x9e4106871b144e 0x1edc3d38ab7151a 0x211c53f41238476 0x9e410680731076) (w 0x4b409187ab15c6 0x8ec020821f0f4e 0xf3401080108247 0x29fe2ad854103b2)) (q (w 0x9641378ab50e75 0x8340ec8ae4956f 0x1e9c55b8ae38422 0x2752573c041043e) (w 0x162401184250872 0x83437481930256 0x2adc28086c904fe 0x15643d9855f0d8e)))) (q (q (q (w 0x10410f812d15ce 0xe0c4e841238246 0x27e416e8035007e 0x59c512812b0642) (w 0x2b9400f843f0886 0xf3c137826904da 0x156c53f82110426 0x1edc09187ad0327)) (q (w 0x104096821f0f4e 0xf3e25f88328247 0x95a363c3650a3d 0xe9a4e8c15502be) (w 0x9bc43249d58cb2 0x764108886584b2 0x8ec1d1840900fe 0x20dc56e8a270e66))) (q (q (w 0x13fc28083ce94ff 0x6c41e7c377120a 0x9bc29f87530872 0x84c01087111002) (w 0x4441d8847041a 0x29fc407807315ca 0x29fe09180410fe2 0xea44fb829b1549)) (q (w 0x247c54085310a7e 0x4b41c58a6f0e66 0x23540d483b30fe2 0x9a40b381790376) (w 0x1b9432c828715ba 0x10e441b858d0dc6 0xa0412c826f0ea6 0x48c02087b914fe))))) (q (q (q (q (w 0x200429f83ce93ef 0x4442382130042 0x27dc407807315ca 0x1d4c21c81a90fe2) (w 0x59c0dd871104de 0x20dc56e828104d2 0xf3e0918a7f050e 0x20cc4fbc4ff097d)) (q (w 0x6c41bb82c90a3a 0x84c38883bd0a7e 0x200400f80210052 0x29bc399891f123a) (w 0x1b8c37286ad0716 0x163437486c90cd2 0x1fc457182590872 0x39401b817e923b))) (q (q (w 0x15fc0f4805b09da 0x3240e081b106ee 0x84c3888801048e 0x2b9441d88470e66) (w 0x2474407807300f2 0x1b9436a85b70bfa 0x59c21c858d0dc6 0x9b413c827b0ea6)) (q (w 0x2b8c12c826f04d2 0x1ee41e787f1106e 0x83201bc1230082 0x1c204812b10ca) (w 0x8ec513873300fe 0x16e1d18add106e 0x124c24c83031001 0x212c482882d06ee)))) (q (q (q (w 0x10e40dd81790e22 0x1d4c0b388d50a02 0xa040d4826f04d2 0x24120bcc837050e) (w 0x14040bfc1b106ee 0x200413787530872 0x20ec423820d0e22 0x16c407807315ca)) (q (w 0x1fc40968add02f2 0x156441985350a52 0x16e0918041006e 0x7c03789d10255) (w 0x5e613c820d15ca 0x200213cc91b1489 0x29bc399891f1072 0xc0e21c87f10716))) (q (q (w 0x211c388817f1001 0xc0c40780731076 0x1ba421c86c90cd2 0x964137858b0ea6) (w 0x14040bc8279041a 0x1ee43f8812d00b6 0xdc2ac88330082 0x9bc10640378246)) (q (w 0xdc0c9881a80b7 0x48c09688370fe2 0x292c536871a806f 0x1043db87ab0e76) (w 0x9642aa85710a8e 0xa1c11d828504de 0x48e01b81390352 0xc456888a115ad)))))) (q (q (q (q (q (w 0x15d42b88545098e 0x6a4143823b0266 0x29bc39141798272 0x9643ff87431496) (w 0x1caa0c9c28504de 0x1a5c41542798d2e 0x64c51582791496 0x15c42a2838b02f2)) (q (w 0xa1c11d81350aaa 0x48c01b81390352 0x13bc48b858c8247 0x1d1440384390327) (w 0x964137823b0246 0x4e40d48285050e 0x15542b885450a8e 0x1cc41d4123806e))) (q (q (w 0xdc2c9812284f3 0x14c453c8a3c8247 0x7cc45b85750a5e 0xc43fa43038aaa) (w 0x8ec0d887070d2e 0x151c14388131006 0xc0c0d481350a8a 0x48c2c981390ae2)) (q (w 0xde09680370aaa 0x48e3dc821d0f45 0xc0e10f82190f9d 0x27cc38d41238246) (w 0x1edc495873b12e2 0x164c0d482870476 0xdc09187a30272 0x9e43d543cf8082)))) (q (q (q (w 0x1e9c0d886fb079e 0x10401b81230272 0xc434b87a884f3 0x29843d581b10df6) (w 0x9e450f85450a8e 0x4d42c982870476 0xdc09181390352 0x1a5c53042798082)) (q (w 0xf3e11d81230a8a 0x218c1de83ef15bd 0x1b9435a86590cd6 0xb24256869f0d4a) (w 0x15c42a887c90a02 0xe2c01887bf079e 0x6a41438133026a 0x4e40d886fd0b26))) (q (q (w 0x86401b80410246 0x1ba42c543cf84f2 0x12b42dbc6a30d92 0x15443e485010592) (w 0x151c01885710f7e 0x96409983cf0f82 0x1bf42c981a9050a 0x10409181390362)) (q (w 0xf3e13c8219006e 0x1f0401886970f7d 0x22dc2a2854714c2 0x6c437e83cf0f86) (w 0x4d42c982870476 0x9e410c81390352 0xde02080370246 0x1de40bc86970ed1))))) (q (q (q (q (w 0x28342a2823b0eda 0x4d42aa8571050e 0x4e43af85930352 0x1d6c10f82190f0e) (w 0x18b201bc041006e 0x106156830d129e 0x163209cc4ef09e2 0x8c4fc41798872)) (q (w 0xf3e011867684f3 0x15e20edc0e103b5 0x139c287457989d6 0xbae14a82ea8a1f) (w 0xafa174c29505d1 0xa4c15c42bf8526 0xaee14982ba8573 0x4a215ec2930579))) (q (q (w 0x37c095412981be 0x144627385108257 0x3f227ec4e509f9 0x37408040fd81ba) (w 0x19a62a4895e8203 0x245234fc5550429 0x139c51646a38aa6 0x45606b81148d4b)) (q (w 0x45a08cc0d70231 0x3640e7411781ae 0xe561478394839f 0xab2157c28b055d) (w 0xa3416942ad8516 0xb5e14682d685a7 0x11da16ac28d05a9 0x354079447789c6)))) (q (q (q (w 0x3d606a80f481e7 0x842364c54b1241 0x15544e546e38aaa 0x20ee2a88a368fe3) (w 0x3fa092c5590249 0x14dc51f40ff82c6 0xd3e21a834e908f 0x29e2425c403139d)) (q (w 0x6c434a48658aae 0x4e626f81388d2b 0x28f246ac4e11465 0x35424d491d83e6) (w 0x168e2d180048937 0x122cdc59b0009 0x179c0a940058b42 0x54e2f481528b43))) (q (q (w 0x6422f3c5f10321 0x17e40e741918be6 0x73e2fd81ce8bd3 0xc32114c61b0451) (w 0x192418645f18c8e 0x17e6326830c8be7 0xd42186c64f0619 0x19541ca43518ca2)) (q (w 0xe5632b83948bf7 0xf6a30dc67107b5 0x1a3423b43db8ce6 0x192634884768c8f) (w 0x11da326c68b08ed 0x1a2423b464f8d1e 0x194635e852688ef 0xd42293c6bf0a4d))))))))) (q (q (q (q (q (q (q (q (w 0x1b6411443518dca 0x186e36c861a8453 0x179a328c6d90ca1 0x18a42e245e78d6a) (w 0x16e631485b88b8b 0x16820c8c6290321 0x1b442f845a18da2 0x11de36884768be3)) (q (w 0x54a2cdc6d30b35 0x1b4c2f941538da6 0x18a6369864c8be7 0x175a2e7c6c10b9d) (w 0x1b0430a45d78d82 0x18b6360862c8c2b 0x17ea31ac6c10c69 0x1b0432345fb8d82))) (q (q (w 0x1635580048c8f 0x18ba2e4c6790b91 0x19e431b462f8cf2 0x168e33c85a28c6f) (w 0x16d22fcc6790bf1 0x189c2e945b58c4e 0x176e31385da8ba7 0x172a310c6270c41)) (q (w 0x189c30c45cb8c4e 0x73e31381ce8c33 0x42313c7ed0021 0xa5c0084317862e) (w 0xa4e1498010852f 0x42326c7610021 0xa2400846558fd6 0xa5614a80108513)))) (q (q (q (w 0x4214cc2990021 0xc7400843118622 0x195e3c78010863b 0x42338c7e30021) (w 0x1f5c00846738fa6 0x1a263ed80108cf3 0x42345c7bd0021 0x1f7c008468d8fce)) (q (w 0x1a463d380108d1f 0x42355c7010021 0x3c19040118e42 0x1ad63b28320801f) (w 0x1ad2005c00b0641 0x1e0c31343218f06 0x1936069864c8c4f 0xa2232ac7810ca9))) (q (q (w 0x38c14c42898ec6 0x192606d86488533 0x11da327c0db0c9d 0x36c314447781b6) (w 0x191e06d86468c53 0x19c232bc7570cad 0x1da433946718ef2 0x19e63b686788ce7)) (q (w 0x1a2a344c7710d11 0x1df4346468b8ebe 0x1a3e3ba868e8d1b 0x1aaa348c75b0d21) (w 0x1c5c00846ab8dee 0x496092820c8023 0x181209cc28b0271 0x156c48e4605848e))))) (q (q (q (q (w 0x1af607689ee8d6b 0x24f235fc0ed0915 0x3ac360c1c7038a 0x2362368c1eb03ca) (w 0x1b4e41b800b001e 0x16c452e89ed03c5 0x13bc2bf86e10db6 0x156425d46d981da)) (q (w 0x263c10046e5823e 0x86c380c6ef0def 0x22c0e18263148e 0x98c10d88608e43) (w 0x158446381e48ebf 0x1d9610d87618386 0x1eca3c7c0730cad 0x16723d3c7a90592))) (q (q (w 0xefc1e183930596 0x1f4e28087b28f7b 0x1f5e47e811d052d 0xddc2af8a390a3d) (w 0x6dc0dd8a908fb7 0x1123efc2870502 0xe3449d40458b6a 0xdcc17d45b5871e)) (q (w 0x1f9e44683ac8fc7 0x235c446890103c9 0x424087893c8fd7 0x6ec0db81668fdb) (w 0x247612c827e9203 0x11d4280810d094d 0xdac1b8830c923f 0x24ee0868a049243)))) (q (q (q (w 0x24f626f84e10a31 0x253e06b80d5026d 0x1e1c41b89010e21 0x273e16e84be9397) (w 0xc324f6c38d074d 0x118c23083fb085a 0x72c10049ef9242 0x287e137821093f3)) (q (w 0x1172516c55b03a2 0x1632519c3f1084e 0x28de22e867b10ce 0x1aea51cc5250401) (w 0x28cc4f74a3d88fa 0x11e023829293df 0x80a519c10d0955 0x14042524a3f8216))) (q (q (w 0x118a530c475148b 0x9742c64a6d86e2 0x137c270851694f3 0x36c243877694ff) (w 0xb743964a8181aa 0x13bc2424a918e46 0x2a9614582910fc2 0x201a55bc4df0afd)) (q (w 0x18741254ad194d2 0x13bc1fe85a88c3b 0x2b8e22583c895bf 0x162a572c2410b01) (w 0xe92573c183030a 0x163a574c28f0516 0x121a575c183030a 0x148c2554aed89c6)))))) (q (q (q (q (q (w 0x2bc626f857c95df 0x2bce27b82a912b5 0x12aa57ac4f70af9 0x6045024af78032) (w 0x5c57b4af9830a 0x2bee23a848495ef 0x12d257ec4e10b11 0x13e42454aff85ba)) (q (w 0x2bb626f8aec9603 0x13e4581c16d0afd 0x2c1e1b382f8960b 0x19c2584c4750d75) (w 0x225a585c00f0016 0x156c10a4b0d872e 0x2c464b786cc961f 0x10941e44b1385f6))) (q (q (w 0x2c5e2a083ca962b 0x121258cc2c11629 0x1b2a58dc4df09c6 0x2c7e2b28b1d94ca) (w 0x1a22590c00f0529 0x2c8e40c800f0016 0x24c6230893105f5 0x118a473c55b11cd)) (q (w 0xe341d249339266 0x2c9e086813a964b 0x12aa594ca190909 0x43423a893b0692) (w 0x2cb616083c89657 0x1aa207fc22f01fd 0x109c2fc422f931e 0x109c3254b2f885a)))) (q (q (q (w 0x68c4bb4b31885a 0x28065448a871402 0x2a1e07080dd03e1 0xf32599c1f90d75) (w 0x13bc4ad4b3585ce 0x94c543495b87fa 0xb7c5904b378e2e 0x67c0944b2185b2)) (q (w 0xc1a59cc4bb096a 0x243442342bf857e 0x223c1d3430783e6 0x14043a64b3b88ba) (w 0x28140978518967b 0xa5a59fc9ad090e 0x21fc2c44b41873e 0xff44224b4388ba))) (q (q (w 0xa7c27b8484968b 0x2d1e57487d489ef 0x1f425a4c01b05a5 0x2d2e146828b05e2) (w 0x157a08dc11b041d 0x11745a6c67f11e2 0x2d461b9845a969f 0x107621183130839)) (q (w 0x23a211c6830d99 0x832047c0050b7e 0xdf423745bf8206 0x21ca5aac44716a7) (w 0x6840294b578a02 0x11040d0c0c50186 0x19443734b598632 0x269e28089a696b7))))) (q (q (q (q (w 0x1e6c14281a909de 0x15d42668799098e 0x11ba5aec4250b26 0x164c2ba8b5d060a) (w 0x140448b858a860b 0x9645aec4ef122f 0xa1c11d84cd0f32 0x15d4263879b0352)) (q (w 0x13bc4844b5f8b26 0x1e645af8a309213 0x15d426384cd0f36 0xc1618282590b26) (w 0x1c45afc02d0cad 0x2d7e0378b5e96c3 0x1e5435a82dd1449 0x764035879314de))) (q (q (w 0x1c6401686570f1e 0x96410d878b16be 0x2d865b0878894df 0x1ce418287a114de) (w 0x4ac4e8891a94df 0x195c0ec82110ab2 0x1e2c5af820d005a 0x1e845b081dd0436)) (q (w 0x19da48dca6f060a 0x30410680c506c6 0xc432b806704de 0x86c5b04677805a) (w 0x1e8448d86770f16 0x7c32b4305860a 0xf34010878e8cef 0x12b248dc55b072e)))) (q (q (q (w 0x15644584a6f8a02 0x13bc24c87989163 0x27d43ca4b6389da 0x1e4c0378a250e32) (w 0x4ac3c786570962 0x844109801f0336 0x1e6427f890896cb 0x296a5b3ca57097e)) (q (w 0x1b742c14a5b8a42 0x296c5b4c48513b6 0x1e825b5c2470812 0x1dc38c4b6d8abe) (w 0x15f43c4840916df 0x2aba0f0c48b03c2 0x29ec2c54b719092 0xb245b9c501095a))) (q (q (w 0x9bc0bc873896eb 0x1e2a5bbc20d04b2 0x16c3c54b799256 0x1e2432b821b003e) (w 0x2a8438c807700de 0x1b8c298857096f7 0x240c2c14b7d8aaa 0x7a417d847f06ca)) (q (w 0x16c435d89b70dbe 0x198c32c865f11da 0x289a23fc2a30752 0x18fc38c86f9036e) (w 0x295c3cd8a2b0592 0x1e2c0e1847f0f32 0xa1411d81a916fa 0xe2c3ab879f0502))))))) (q (q (q (q (q (q (w 0x28ac38c447f8b26 0x240e1c5823b04aa 0x15445b3852d0ae1 0x7c0108aa30f36) (w 0x2a240d486f9006a 0x9641358903050e 0x1e443ab879f08fe 0x8b4052447f8b26)) (q (w 0x31c06082810882 0xd429c801d149a 0x1dc50080710ae2 0x164c23f87890a92) (w 0x1d5c3cf8b7b0f42 0x76432b447f860a 0xb243cd85590422 0x213410683bd003e))) (q (q (w 0x2a4c361878b04b2 0x10e41c5855f1256 0x1e242988b649207 0x1e2c2aa8acf0ae2) (w 0x240c3d08a490b26 0xc143c8847f0e72 0x293615182f69207 0x11fc39c892b1205)) (q (w 0x240e01082ea88ff 0x2d961e583cd0886 0x212442981e114d1 0x1b9c41e41e189de) (w 0x2924432878b03c2 0x15143cc82a30a62 0x226c39c83050f22 0x154c2c988b70a5e)))) (q (q (q (w 0xc1426a847f0f2a 0x164c45b85451492 0xf2a0f0c47f0f2a 0x2d9e45b852f0aa6) (w 0x164c5b3842503c1 0x19da0f0c47f0f2a 0x19de108820d03b2 0x31c035801d052d)) (q (w 0x1ce42228b679136 0x155c33b878b04c6 0x162412c85010f36 0x1b0c43387571526) (w 0x2d9c39c4b7b8abe 0x1d5c33b878b04c6 0x2cb42564b6784b2 0x1e2c3cd81f516fb))) (q (q (w 0x161c5b3855b0aae 0x2cb417c41f5884a 0x11aa596c3050f22 0x26ae1b285131356) (w 0x10940fa858b165a 0x23e4433896f16f6 0x1b1436186cd10a6 0x1e540f087a10abe)) (q (w 0x7c55641e188fe 0x1e2c10d889283eb 0x2dda556c1e108ff 0x1b0c433878f003e) (w 0x1e4c3ca8aad0abe 0x11fa556c7a103c2 0x1e4c3d08aad1236 0xcc41c3447f83c2))))) (q (q (q (q (w 0xa4238846d06aa 0x7a21d7c78f075e 0x2d8c37080e50b62 0x1be41bb8b570b02) (w 0x1e3c38c8029048e 0xebc1d883ef082a 0x1e2c3cd88930386 0x14d429b85550aa2)) (q (w 0x11fc2c98a0d0a8e 0xc143c881e10f26 0x24c21280c283c3 0x33c1ba80ad08be) (w 0x7401487910df2 0x1a0c4288739005a 0x1b5436f85c510ce 0x91c20185810dc2))) (q (q (w 0xc16016878e8127 0x1e3c0f080930f2d 0x24d21d7c0790e32 0xdd44e9879b0592) (w 0x84c37c8559019e 0xb400f80290f22 0x1c643c7891b0f2a 0x27dc2c7447f80f2)) (q (w 0x19ec16488670f36 0xdd42148461126a 0x83437c8259019e 0x7c01480210f22) (w 0x1e5429c853f005a 0xebc3c5891b08fe 0x1c643c781e10f2e 0x2d3423043af80f2)))) (q (q (q (w 0x108e211846088ff 0x212a2e2c3750f21 0x251c373484b885e 0x21ae123886a9237) (w 0x156c33b49358806 0x11fe1b9847e8cef 0x1c6436f82470b01 0x195c1d3806f11da)) (q (w 0x1e541c5820d003e 0x7843cb83fd0cee 0x28da33bc3af0f26 0x1bc32b49f787fa) (w 0x33437c8029155b 0x1e4c42589f70e32 0x1ce42178259075e 0x19dc0f0879704de))) (q (q (w 0x27de47e83cc8cef 0x219c1df81f70b19 0xe2c1fe89d5109a 0x1e4c0f0879713a6) (w 0x19dc3c58795075e 0x2d8e1bc851e965b 0x2d9e1e680211559 0x1e425bbc9c90dcd)) (q (w 0x295c16e87991366 0x10942c485010f36 0xe7c1e683cb0582 0x219c49780930cae) (w 0x91c2c086d50db6 0x24e2a9879307fa 0x19f41e4842508b5 0xe9c14b888d0042)))))) (q (q (q (q (q (w 0xdcc5b38389073e 0x1e4c1fe87570f22 0xe7c01682969367 0x286a5b3c75716ce) (w 0x2d9c4d94b7b899a 0x2cb42a980930e32 0x19dc3c5821b0f42 0x24e0f08797075e)) (q (w 0xebe04980770f11 0xf2c33bc35b05d5 0x154c1cf89b3879a 0x140c16284a4965b) (w 0x2dfe280858e96cf 0xa45c0c0710cad 0x14744d784629707 0x33c5c186f8935f))) (q (q (w 0xb42e286f89707 0x2d342318b810052 0xebc38c8b8307fe 0x1e5c04987890f26) (w 0x1b0c2af45c583c2 0x2e1601083c89703 0x17ac59785091685 0x16042be824909e2)) (q (w 0x27bc33e885315ca 0x1e743c6875507fe 0x186430a87931706 0x1c642e282210c2e) (w 0x1e240f08797075e 0x24c3c4807b0126 0x8865a684628127 0xebe2cb862b0559)))) (q (q (q (w 0x1716067837908c5 0x18560ce85590255 0x185e065842f08fd 0x2d4230cc5510add) (w 0x181c25b49ef8d06 0x19945394b4d896a 0x2e0e41c850114e7 0x2e1e26084790b55)) (q (w 0xf32342c1a30d09 0x24044b84b89872e 0x11e45a6424f849e 0x15ba5c5c5510982) (w 0x16225c6c5510982 0xd3c1a84b8f8a0e 0x219c28382c3069f 0x22b6456851686a3))) (q (q (w 0xec25c8c501140e 0x93c5444b93872e 0x2e5615a83b0849f 0x27fe42688f913fd) (w 0x21aa5cbc63b05f1 0x27ec1d4486b8812 0x220e1c588829733 0x121a5cdc2a30759)) (q (w 0x21e42c54b9d88ea 0xf541ec83a6973f 0x2e8e54585629743 0x158a5b8cb711549) (w 0x182436148f391e6 0x2e9e2c9846c974b 0x2ea626984c905d5 0xf125d5c3fd15d1))))) (q (q (q (q (w 0xa225d6c43910b6 0xa344ce4baf80ce 0x2ec64db899d8516 0x13fc5c54bb38cd6) (w 0x2ede2048ae8976b 0x25ca46dc8db03c9 0x1c41444973819a 0x1aec36185629773)) (q (w 0x2ef61b2846a9777 0x11aa4f4c44313d1 0x2bfa5dfc44306fa 0xa345d64bc18aae) (w 0xbda5d6c08b051e 0x3c1444bc39622 0xd661ac80c6978b 0x1b142b14bc788de))) (q (q (w 0x2f2e10d85629793 0x8b611682530149 0x2f36145828d05ed 0x255a5e7c5570799) (w 0x2f225e8c2910516 0x3f25e4cbd11092 0xffc5a3417d82fa 0x225e2ab889697a7)) (q (w 0x28ce148828d1465 0x19ba5eac3a90fa9 0x131c3f2466f8dee 0x2f5e2d8869c8def) (w 0xd6c1e64bd983ce 0x29d40f24bdb8796 0x1aea53ac28b051e 0x15145524bdd8386)))) (q (q (q (w 0x2f8650584a497bf 0x2a943d28bdd0d25 0xa4414785490a8a 0x2f8e12c828497bb) (w 0x2f845034be58352 0x2f86148828d0a02 0xa4414781c30a4d 0x2a9447d8a3297cf)) (q (w 0x3b45ec4be98f1a 0x2ec432f4bd997a2 0x2f82574c3fd15d2 0x134c5f44beb884a) (w 0x2fb65f58b8497d3 0x219c222883d0e7d 0x2a9457486930fba 0x2fb43f284c70fa2))) (q (q (w 0x2ba65c284250faa 0x2ba42608beb0fc9 0x2f843f24ae9970a 0xf3421282e717c3) (w 0x1eec57483970796 0xf22574c553175e 0x154c48c42e585ca 0x14bc01083cc97db)) (q (w 0x12925f7c5530ae6 0x2fbc5d74bf18b22 0x2ec45314ae995d2 0xa34531c4c70fa2) (w 0x21f45d54bb1851e 0xa342a387d512d2 0x10a45d8857312d3 0x164c3ee4bef8aa2)))))))) (q (q (q (q (q (q (q (w 0x2f742b84bef97de 0x1eec5f7855117bb 0x255a5f7cae90fb2 0x1e343f0899d136a) (w 0xa4414584c90982 0xbc44da8aa497e7 0x31a4dac28b051a 0x2c0278231088e)) (q (w 0x1e32051c0a3014a 0x196447c8a330056 0x28a5a3c3a3168e 0x2d1c3ea8413082a) (w 0x1c3f483ef07c6 0x2fac23640a38fba 0x1f943ee85930146 0x28e3dd8baf17de))) (q (q (w 0x2eba1f1c4cd17d1 0xa344a84b47805a 0x2d1c3e88bb3051e 0x28e0518ae90fb2) (w 0x158a321c6431339 0x1f42574c201174a 0x86c5dd4b47805a 0x2ece148828f0386)) (q (w 0x7925ddc26b04fd 0x70c3284be9848e 0x2fbe222889e97d7 0x2f325fac1c303c9) (w 0x8745e6c5651622 0x2fa25fbc02b0f1a 0x2d1a5fcc1c30436 0xe042354b4797ee)))) (q (q (q (w 0x28c5a387ee97ef 0x1592051c7bb175e 0x21dc41e4b47843a 0x2c5e248778ac6) (w 0xb45dc4baf8fd2 0x2f16223846a9773 0x157a5fdc02d0511 0x2ff6145828d1786)) (q (w 0x1f4403d89b90fa9 0xa2c147828d1772 0x10fc2218bae9373 0x1e945d987ba9773) (w 0x91c53a49b99372 0x29225d9c71f14eb 0xdc0f08bff89a6 0x300e2c9846e9803))) (q (q (w 0x15d44ed84cf1549 0xeac01b81e10cbe 0xa2c14781c314ea 0xef443e8bb683c3) (w 0x1e942a488b70fb2 0x11943ea871f03c2 0xa341f78413082e 0x7866018425051e)) (q (w 0x7860f0859308e1 0x2d243eca6514c1 0x105c235403d807a 0x29d651987e4816b) (w 0x26e43f781e10f75 0x26e42b887ee83c3 0x23e41468a60980b 0xdc5ec4c078fc2))))) (q (q (q (q (w 0x301c3f284c90f1a 0x15143d287e10386 0x1fbc3dd8c050a92 0x29143f24bd99372) (w 0xa441468bd90aa2 0x2f6647c89b90fde 0x2ece1f784111765 0x26e43f78bd90ae9)) (q (w 0x26e42ba87ee97b3 0x22c223873e980b 0x10941ee83c5175e 0x22dc3ec846f08e2) (w 0x140425286a70cca 0xa44147828d17be 0x7844dc87ef0f76 0x15c20f0cbd90d26))) (q (q (w 0x255c3d28bdf8a92 0x130426487e10f1a 0x30140f087e50aa2 0xa441458bd90d26) (w 0x1fbc2c989b90fde 0x1cc14441e19372 0x11a6234857092af 0x11a44dc8ba70fdd)) (q (w 0x11a60f089b90fde 0x2a921f1c3e30ded 0x28cc08187e51422 0x179442488f9027a) (w 0xbd4322863d0c76 0xd4c3e886ff0362 0xa345d7837d06fe 0x1bde01b83650516)))) (q (q (q (w 0x28cc350888d176d 0x103c20887d50e3e 0x14dc2a883ed0fca 0x1fbc05187bb0a66) (w 0x70c5d94bb79372 0x151c1f687a50faa 0x11a4295852f0a92 0x28c3dd86f7176e)) (q (w 0xdc0f089b90fde 0x1cfc1318bac8147 0xd543ec8baf0882 0x7843dd80a31772) (w 0x11a626485728147 0x1fbc3dd859317b9 0x25bc5a546f79372 0xbb439fc4a50d4e))) (q (q (w 0x1f942808291051a 0x22143e84bad8aa2 0x1e340f08365175a 0x26e43f786f70146) (w 0x28e4dc87ef0b26 0x1fbc2ba84cf1369 0xe043e883651372 0x2a9237bc1e10146)) (q (w 0x23e451987e5170e 0xbd431e863b1092 0xa2c14686f70f1a 0xd944dc87ef0f76) (w 0xe043e883350662 0x1fbc2c981e10146 0x29d43c640a39372 0x10a45d88be083c3)))))) (q (q (q (q (q (w 0x2f8237bc0a30fba 0x25a437b85730aa2 0x1bde05187dd0852 0xdcc41c884f1695) (w 0x782427c28f0fa2 0x23e455284cf0982 0x2d2c31e863b1092 0x15cc2a289b483c3)) (q (w 0x154c3dd87d103c2 0x2f9a0f0c6f70fb2 0x15245d587a511da 0x1eec35185730faa) (w 0x1f642a980a30fba 0x7841f1c3e30dee 0xf8c3e841e18f76 0x1f743dd81e106e6))) (q (q (w 0xe7c44b41e18146 0x2ce400f84ba87c7 0x1bde26382dd0aa6 0xa4414685010e7d) (w 0x1eee03d87a48e7f 0x1f524b4c02b0511 0x2af44a849b597a6 0x1f74147828d12a3)) (q (w 0x26e60f087ef0146 0x28ce36188f91489 0xa3444b87e50abe 0x1f7432187d10522) (w 0x1f640f087ef0146 0x2fec3e84a759372 0x1fbc05187dd0c86 0x1f6453a839f03c2)))) (q (q (q (w 0x225c35a40a39372 0xa240f0c1d9073e 0x190e0518033005a 0x2f524dcc39d0795) (w 0x7641094a7580f6 0x2d2e5fe87d0957b 0x156c50d87ef0c86 0x5f424846438146)) (q (w 0x14bc29e849702fb 0x223403d89b4975b 0x10a438f83bd0cce 0x1f64147828d00ee) (w 0x1f624dac7dd0c86 0x22025d7c6430852 0x1f741468baf0516 0x1f42321c6430fb2))) (q (q (w 0xb410f8881979a 0x1cc4b482890f1a 0x190c3ea89b50f4a 0xa2c1478a748c87) (w 0xb401b8880936b 0x1cc4b482890f1a 0x1b1444683a90faa 0x157c321828b051e)) (q (w 0x22062aa8a1a8c87 0x190e05186430fde 0x25a6051801f11f9 0xddc17a896f13ad) (w 0xa2c14680290dfe 0xec412383ef0fa2 0xa243d2871f12d2 0xbd6039807b00f2))))) (q (q (q (q (w 0x196447c886716e9 0xa2c14783a90146 0xd6c48146ff8fa2 0x2fc238fc3cd0796) (w 0xf2412c84250a02 0x211c2a081d30422 0x1f5437f87d90e3e 0x295c26687e505ea)) (q (w 0xa342aa8545099e 0x190c05182910ec6 0x23d647a855e85eb 0x15824b4c28b051e) (w 0xa44146821f1466 0x13443f2878d0f76 0xbd43f786430986 0x134447a87d489a3))) (q (q (w 0xbd43f7828b051e 0xbd617a87ef1696 0x2eaa268c55b042d 0x19aa321caa511c2) (w 0x2f443d2466b90fa 0x2304424878d00f6 0xa34530884f0d42 0x155421485470fc2)) (q (w 0xbd432187d50146 0x1eec53187e48f77 0x190c3ea89150852 0x28c147828d0aaa) (w 0x25443f747bb85ea 0x1eee147828d0f76 0xe5c1e6802112ad 0x1eec3ec80a30ab6)))) (q (q (q (w 0x21f64b487d4909f 0x23863ea888d1755 0x21f24a8cb1d0abd 0x9c1444969909e) (w 0x8442a081d9079a 0xa26051855b041a 0x131c460802d0255 0x28ce2ad85730336)) (q (w 0x181c17580330255 0xf2c1e6835b03a6 0x28c104855b0a5e 0x25a43f782890336) (w 0x18f2531c7bb0fb2 0x28cc3e8899d11c2 0x1fbc14480a314c6 0xa263dd87d912d2))) (q (q (w 0x1f9439fc3730e7d 0x2982470c7d117e6 0x1e345e888fb91f6 0x238426388c10fca) (w 0x14c40e885730f4a 0x156c14682890426 0x1fbc17a87e10146 0x213c3dd87d912d2)) (q (w 0x1eee52487dc8513 0x1f72427c5930ae1 0x23860518289159a 0x23b4145828f0751) (w 0x1f5417a8aa50d36 0x2f22470c8e10a8e 0x1f74019878d006e 0x1f8447087ef0512))))))) (q (q (q (q (q (q (w 0x1504108428985ea 0x1fbc1448b4a85eb 0x22344da428991c2 0x84a144c2890f4a) (w 0xa245574969823e 0x27da144c8e10fde 0x23862ad801f0042 0x2d2a4cec4c71491)) (q (w 0x1f724dac289056a 0x28343f285930e7e 0xad43e8855514ae 0x1fba39fc0a30512) (w 0x255a39fc73f136a 0x40c25587e5024e 0x255e0518291051a 0x255c10981c10d75))) (q (q (w 0x1554552869311f2 0xa441478b710fde 0x246239fc73f0146 0x155450649578ab6) (w 0x295c37f87e4936b 0x1cfc3ea8289057a 0x23f400f88468dff 0x295c50d84cf0e3e)) (q (w 0x1d8c37f87d9057a 0x28c2aa873f0512 0x1f8447d8aa48513 0x28c2aa8b7b051a) (w 0x15545bd42bd8512 0x131c32187ba8dff 0xa2437f82bd0fca 0xa26051873f0faa)))) (q (q (q (w 0xa243f7873f10f9 0xa441468a448513 0x5ee0bd80fc857b 0x2034005800f0cf1) (w 0x1c7e03886788c87 0xf241e582e71681 0x1bc33c473f8aae 0x1f860cc85108f77)) (q (w 0x22a23f2c2cf137d 0x1564107487d836a 0x12e42ab82e89153 0xf5418648fb896e) (w 0x155c58649bf865e 0x96c13085c29467 0x12ac0c58114948b 0x11e43724115894a))) (q (q (w 0x29d611880a494c7 0x7921e7c3cf0419 0x29d406146c18d82 0x244e123891294eb) (w 0x1182552c2450b01 0x23a586c375019a 0x7ac0e181c70026 0x1314531408f83ca)) (q (w 0x2276209889c94c7 0x173c0468a3f01e5 0x2c762f685eb0b46 0x9140f181730b09) (w 0xf022c2c85311ae 0x263c42682030036 0x2d2e04686cf0d86 0x46a5b8c2c10785))))) (q (q (q (q (w 0x10bc22e411b84da 0x35c16484aa96eb 0x13bc2434bab81b6 0x162c12c86e2975f) (w 0x14042538a650dd6 0x7445d8c0db01ae 0x15544ef4bb38ef6 0x1c54201857c976f)) (q (w 0x2a044ed80770dba 0x2edc260877709de 0x2ece56787731766 0x1ddc27788431501) (w 0x2ede43286b49087 0x1dec5dcc501094d 0x1ddc2778a809793 0x2f3603d876a9503))) (q (q (w 0x6c44a74bd18546 0x1664365856097a7 0x2f66015864c97ab 0x1c43264bdd80e2) (w 0x2f86136820c8c9b 0x1c543b583ff1535 0x156c03b876f00f6 0x2f743aa80370ee6)) (q (w 0x28da5f3cbb30f0a 0x2fc61ff8a378196 0x1ec03b876b0e2a 0x9641378735085e) (w 0xdc3b98be7042a 0x28da5f3cbdd0eaa 0x4ea51bc3ff085e 0x1e142b386cf0bca)))) (q (q (q (w 0x35406b8be71766 0x2ee25d9cbdd0eaa 0x2bfa5dcc0db01ae 0xcb41784aff88f2) (w 0x2f9e07b814a97bb 0x22da2c8c591094d 0x18342c54bf38a92 0x253e2ef894e97f7)) (q (w 0x194219bc3370571 0x19343508021117e 0x13043bd8501094e 0x36406b83fd1086) (w 0x154c2a4857301b6 0x28543b948bf979a 0x1dea45fc549117e 0x2ff62a88bcd9772))) (q (q (w 0x1aec1c5876b141a 0x301606d80d911f2 0x13bc6028693090d 0x1cd2602c0db01aa) (w 0x2f4c04586f51402 0x1aa44c785e50406 0x1dec3b380371756 0x133c26084cd0eaa)) (q (w 0x1dfc06980d901ae 0x22fc3b78a490b26 0x1dda354cbb30eba 0x22fc3b786a9180a) (w 0xe2c32846a98b26 0x2ee237ac0db01b2 0x121c3498bd391f2 0x13343bd877709de)))))) (q (q (q (q (w 0x301606d80d5098e 0xb24353896f132d 0x2f4417d4c079756 0x13bc243869b12de) (w 0x301c3bd84c10eee 0x22fc3b780db01aa 0x1d9c354877306e6 0x10a45034bd1980a)) (q (w 0x1dea602c5510ef6 0x301e2c48a07176a 0x1dac5dc89a50ef5 0x1b9c3748ad90dea) (w 0x30265e888bf0ede 0x15ca605c4290b11 0x1dbc2a48c09180a 0x1aa43b98bd1117e))) (q (q (w 0xa8c3f38aae8d53 0x1936173864c917f 0x1dac5e8c3fd16a1 0x109403d86cd0d06) (w 0x30162ab864d078e 0xf1c39a84251079 0x1cd65d9875d1136 0x155c39a8c050ee5)) (q (w 0x157c36188670c9a 0x1d9a326c6a90f0a 0x1b12326c64d112e 0x1dc38a855f1282) (w 0xe5c3b586a90f0a 0x1c52326c64d0712 0x1ec03b876b1406 0x1dbc2af86c5111a)))) (q (q (q (w 0x193635487850c9a 0x19343bd8bd30d85 0x193635487850abe 0x1c52354c38d0ca1) (w 0x36403c81e9048e 0x1cd6326875901aa 0xd7625b835d05d1 0x250646b87350ed5)) (q (w 0x210c22d887f180d 0x2f4e2678a809767 0x2aba602c35d0dc9 0x131c5e64c099282) (w 0x1a742d88734979b 0x2eac3bd84c11502 0x2ff448a8bcd0ece 0x30243c289410d42))) (w 0x301c42149418ed6 0x25041fe86e70852 0x179b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372529668),(5,1053962173398220935),(7,1053962173398220947),(8,85771705958428),(27,15099961385),(28,3166850113202627131669033295454383770228203537),(30,8117490733720444027025),(32,2150183033198643116711202311913476),(33,180324806459409),(34,15089787958356128948230),(35,7268746835602170847375),(45,12282282143),(71,51176677487408134211294285634868535302),(73,11274756136),(75,123709756727494),(79,9224371956933029240979),(81,1491011),(90,1013431975909367965),(121,10773348923201055662084),(122,10773348927599370608644),(126,98967590600869),(127,9261364528668149719208),(128,125356406571173),(138,886453927976544622506294968326),(139,10847144907794660253702),(140,10847144912193109417990),(141,1107986125593895081),(145,1116992775226073129),(146,1053969319149887660),(148,819750800968704134),(149,1035923583082487942),(156,4021795574920931483652),(169,14499618255385133416482),(188,210012559884319),(189,98967322140813),(190,604184865318429929681886445733),(191,495447640956542993),(196,11437233557518980341775),(198,1387175209375014948),(200,130870278536229392593764366),(201,55531645943868),(208,8191282197671789592710),(211,8781690634858913120422),(231,15089697890763104739346),(233,1107994922022486151),(237,837769598330101906),(240,968384433085546643),(246,208912914022429),(247,13208364209365737611302),(250,1108013067185963143),(261,135252212596871),(262,12752183462),(266,135252682399925),(272,544988887400448032),(276,15384863813639971684378),(278,981888634763567250),(279,2941239),(282,9076897086833086128283),(283,53332153114694),(295,9445786897123208568977),(309,1053947327709200543),(313,122058073039007),(316,113260906135695),(324,67),(329,108312768168070),(330,109412279795846),(331,116009349562502),(332,15234908294),(342,11953940561512800755716),(343,11953940565911115702276),(348,116561924391109),(349,125358017413317),(350,24025817155),(351,70126110207823587592184006),(361,12027664488512367419398),(362,12027736546106405347334),(363,12027736550504854511622),(370,122060220784775),(372,963883583378350214),(373,1035941177416278150),(377,3394583759516248621124),(378,135254091743415),(385,1116992766971650089),(386,117111478616104),(387,8486470663837037428870),(390,15053020595190753755202),(392,112710814679174),(395,113810326306950),(398,120407396073606),(400,119860593524899),(411,130306356609221),(412,5030646720144626139966433471561894),(423,1022653928924204386568060395590),(424,15237433991083187626057),(428,999914030134444191),(430,4990047236500344315685013342699654),(458,14757800630218742456338),(461,75566940623001156706558099),(464,2793593),(471,2028429149014349121198275170451460),(484,14899929286),(487,927845989125062799),(493,15495688410864638640154),(497,127008023060627),(499,8265105224756295360654),(526,123160135106716),(529,1697910392141512736),(563,15089733908562725355524),(564,1121531563521925289),(571,1751956336851836994),(575,544988887534608416),(582,1153056756819443887),(583,1481734860644696132),(586,1062977070777794724),(589,28317776298905680239081928889019472716925268705284),(616,968378385771675814),(635,1603336999258398793),(638,15906472108),(647,16040902862),(648,16040706222),(659,235302065684530),(698,17181909224),(699,12950091770787864870978),(700,16846110906),(706,15384998919429366890541),(712,4058747620860099018790),(715,14351864145614343290884),(716,3481897),(717,14499438098204019703812),(718,14647012050793696116740),(719,414377898989256757),(720,14352044302795457003554),(721,14942159955973048942596),(722,3121273),(723,1603340847750471748),(724,27985281116),(725,9187541525778134745284),(726,24764162104),(727,3514653),(728,3547445),(729,3578920582118912606239),(730,2150145892881844370974053398265860),(731,24092983358),(732,3547409),(734,3252503),(735,12752183335),(736,3350807),(737,2150158270771006118241827568320546),(738,1585320401322614801),(740,3318049),(741,3350817),(742,1071984270166614182),(743,3252517),(745,3350821),(747,3252519),(749,3350823),(752,1661859052046852134),(753,12752126013),(754,3547433),(755,128452426897000134244352014),(756,14757656497436332810258),(757,14610298719827390726178),(758,14905446625006743552034),(759,15089914065743839068194),(760,14352044320389790793794),(761,14499618272979467206722),(764,14942340130748496445506),(765,14647120165776485146642),(767,2531625),(768,3121461),(770,30528513261097222461005853),(771,1121523314164293729),(772,3383607),(774,3137847),(776,215426352397754669868924583958),(777,9150296695277598974007),(778,9113515823514512384134),(779,544988886124978205),(780,1153058410180968679),(781,15385007946422381330458),(782,14314948152665208881180),(784,3350845),(787,15771779206),(788,1769970735361318978),(790,3252549),(791,3318085),(794,3252551),(795,3318087),(799,463910898491588625),(800,17181409343),(801,981901280825409620),(803,1787985133870800962),(804,1837524729771876418),(805,14610298737421724516418),(806,1482787),(807,1819510331262394434),(808,229254751731762),(810,9798991979),(811,92368775725096),(813,17180385341),(814,55531511914564),(816,3121529),(818,3514711),(820,1121499673590669476),(821,188573157204038),(822,89464237146016167670128678),(823,12654745688531666354198),(824,125354124558436),(825,109960961769544),(827,1035950523265114246),(828,116558031536212),(833,3514721),(834,1108016912255041711),(836,117657543163990),(837,100065357119542),(838,126453636186214),(839,123155101302880),(840,98965845491764),(842,486428896494166033),(843,454910296508039204),(844,25300795452),(847,136901949841589),(849,136904768676053),(850,16040648878),(852,1878054926790860850),(853,80274013601808),(857,7822131141762257444917),(858,8486470663287281696936),(861,227055728476210),(862,107605761626495690484391977),(863,13134568224770857803817),(864,419245489656327940694835022079389685825540),(867,202324166148144),(868,8560320698775009566884),(872,419245489656327940694835022079390155816966),(873,1117012568181407864),(875,73752924623199418436657316),(876,454896551471783977),(881,136901949841586),(882,8560329705973257527465),(890,229254013558819),(891,75264155684704446714396840),(895,136904567234743),(896,14130485214428430483478),(911,116560380346452),(912,544983387359059999),(922,20671275043),(927,127008492937378),(928,86871217586206),(943,11437526309087281061919),(944,544968544019210293),(946,66524480462901),(967,117109263745064),(979,8486403092793753395252),(989,116558769733716),(990,8052963392049551181626759792738308),(1001,126455917699124),(1003,950360138031841426),(1005,544994933439070225),(1007,9445786911418470383761),(1008,16040706225),(1009,180326417113156),(1010,12618036870511105581135),(1011,229254349103172),(1013,15384967400829514874933),(1014,17614360195764927671581866039235985412),(1016,136905640886455),(1052,12618036868861838114889),(1053,136905574113481),(1054,210013029589023),(1055,1540282755446382614),(1056,104466222489745),(1057,15301574691),(1058,454914145604149284),(1059,8486452634044358475910),(1060,3416421),(1061,53329870970909),(1062,3383639),(1063,136905708437729),(1064,210013230915615),(1065,3416445),(1066,3121505),(1067,486442092378947664),(1068,25636429886),(1069,23019110462),(1070,1540282755446104086),(1071,11437260579666835972118),(1072,93694961032856553415680031),(1073,186923151450197),(1074,8597223188074167984306),(1075,3383679),(1076,3137917),(1077,423385098378190877),(1078,463918594066268191),(1079,123709488226505),(1080,3121521),(1081,60480388038736),(1082,1612349146651205702),(1083,544987235716882463),(1084,25703686200),(1085,210562651430994),(1086,1053944579265732770),(1087,3137889),(1088,136904768790711),(1089,3800421139085892304918),(1090,140754200109225),(1091,9445552713788258058294),(1092,13135613059885548773412),(1093,9445444600455944798238),(1094,3416405),(1095,2892117),(1096,73753182891143743537709225),(1097,92364614303784),(1098,118210252169394),(1099,127008023134409),(1100,3449173),(1101,1108009217821393055),(1102,9003024534998502449353),(1103,122060220735623),(1104,56631627317286),(1105,14462490564662384541702),(1106,5637570588),(1107,14462634679850460397574),(1108,1040435979809603750),(1109,109956800512052),(1110,210563859578960),(1111,3023207),(1112,127005875388551),(1113,136905574121655),(1114,136347495596084),(1115,140754200461527),(1116,9445831954007585374280),(1117,1107986125593845895),(1118,140754200461495),(1119,544991086423744585),(1120,1121531563521679529),(1121,968384434159239314),(1122,135256373649606),(1123,3088693),(1124,544966344928829476),(1125,104465886945415),(1126,100616656642183),(1127,66524144902180),(1128,135252682399891),(1129,1603336997244919844),(1130,274853821881965740856030101538),(1131,3416373),(1132,136349240836216),(1133,1535760462040703026),(1134,25692699239114522872922148),(1135,135252212621487),(1136,14429905031),(1137,196268530483268),(1138,3726683702387559399460),(1139,968389382095954055),(1140,104465886994601),(1141,15643221817860978671645),(1142,3514709),(1143,135254360244403),(1144,3449209),(1145,22885113912),(1146,66526158405700),(1147,123709488152735),(1148,3383655),(1149,589329584920792348176835461254),(1150,14161469606),(1151,104464276152462),(1152,1053944579265675409),(1153,126457663258823),(1154,60479448416304),(1155,495447641426477104),(1156,60479918030896),(1157,118209782366374),(1158,14429741110),(1159,8120926268),(1160,20737392700),(1161,208913719271453),(1162,136905708339413),(1163,59380540620860),(1164,135254830145749),(1165,25703448636),(1166,12617908287),(1167,1612345298225913897),(1168,15053020599039849799746),(1169,3578920581019199635485),(1170,1477288985042165830),(1171,1098995421161226333),(1172,3449175),(1173,47834460512287),(1174,1724930340168548422),(1175,3449161),(1176,3579091732649990455328),(1177,3579082725450735730720),(1178,436900845062627357),(1179,3468267139824309649446),(1180,231452566954054),(1181,13208364209366676987945),(1182,24696938544),(1183,73753109117679898526843076),(1184,5839159331),(1185,32643948860874751408914468),(1186,486442092378849357),(1187,27985150012),(1188,23690182716),(1189,436899746759016480),(1190,11363464596172743024676),(1191,1873528234533265443),(1192,2941049),(1193,2793801),(1194,11437260579666835972134),(1195,122060220833975),(1196,12581134368566422183977),(1197,1878056576460955716),(1198,436899746758975519),(1199,1098981675453816996),(1200,1531277205324840989),(1201,3468240117676453969951),(1202,3578920582118711279647),(1203,125356540272694),(1204,1108012514208530601),(1205,436900847075950624),(1206,1400671166997774358),(1207,3514697),(1208,9445786904819991306397),(1209,1585320401456848913),(1210,8523364145387318870070),(1211,1053946228801650850),(1212,12544240884268099321929),(1213,1153058410315186357),(1214,3121493),(1215,1108014715848278100),(1216,102770058275970783654617124),(1217,125357748232264),(1218,8412616116498780954676),(1219,8412616117598292582454),(1220,208913383923781),(1221,6641476438213530296372),(1222,1950089428198563878),(1223,3547447),(1224,125356406054964),(1225,414364154624098340),(1226,210019338813550),(1227,180326417113158),(1228,9003042535651304448173),(1229,382836758209249309),(1230,136904701649097),(1231,11437427216151650689062),(1232,50583239802940),(1233,59379802611794),(1234,136904768807125),(1235,59380540882992),(1236,25502195804),(1237,1711491568357990481),(1238,3481969),(1239,4058720595962860273696),(1240,12101519022650443767878),(1241,9076834030390989095046),(1242,140754200207543),(1243,3481929),(1244,135254830178519),(1245,109960827248721),(1246,12751183921),(1247,123314455468334038047637570),(1248,6715317457704702353462),(1249,11437233557519181594646),(1250,900818888030822452),(1251,1540278906014556182),(1252,27985223772),(1253,1116994974048518160),(1254,135254360342623),(1255,74357719596934553157574822),(1256,103915929854108),(1257,963862685744357416),(1258,226505570033746),(1259,28723347516),(1260,25501802541),(1261,3481957),(1262,1855527031841275972),(1263,136905708339381),(1264,122056462196878),(1265,9187586561771118952500),(1266,59379936518185),(1267,1013430876867526815),(1268,1013430876867518663),(1269,9003056068993060470893),(1270,186923151482965),(1271,1932097572764876873),(1272,1855538575572377641),(1273,47834460553245),(1274,47834460495901),(1275,1108003719122182310),(1276,11437260579666835718163),(1277,1535786853340037188),(1278,74357129206533206764601396),(1279,15237506057473788264470),(1280,9445786907568770375825),(1281,186922815889437),(1282,1612349146651205670),(1283,25636429918),(1284,186922681647133),(1285,3137895),(1286,140754200477909),(1287,136905708282069),(1288,1121523316177813670),(1289,187472101843012),(1290,136905574064343),(1291,136904298913973),(1292,3121509),(1293,136905708339429),(1294,9076811512392852299974),(1295,135252212596895),(1296,1108009218089869510),(1297,135254360244371),(1298,118210789040275),(1299,1053946228331790493),(1300,9003074083391569952837),(1301,46734747598877),(1302,118209782390943),(1303,196267725078596),(1304,56631627333680),(1305,127008023158985),(1306,108211478892374323542409238),(1307,436895897260122141),(1308,11437355158557612761110),(1309,56631627218982),(1310,15237501552774313713714),(1311,93693817303195486557224967),(1312,2150190459931889271331356940771362),(1313,226506777952304),(1314,2150158270771006118244576951369762),(1315,210012559826975),(1316,16712007905),(1317,9445786908669221552285),(1318,1477236208819576902),(1319,187473981046844),(1320,12282282047),(1321,68010305438936717872816274),(1322,140754199961781),(1323,16711999717),(1324,1153045214430601417),(1325,3984942626867612516412),(1326,3449189),(1327,14094969937729558528048),(1328,196819494412358),(1329,1040457421293019305),(1330,3481959),(1331,9076870067985174544455),(1332,25502195772),(1333,140752589652049),(1334,1585320401323008032),(1335,196819494158374),(1336,25502916709),(1337,188573626908734),(1338,67103426629303007033049230),(1339,25637150814),(1340,210013029621791),(1341,12281438247),(1342,135252212596775),(1343,24696938576),(1344,23892623395),(1345,210563725131824),(1346,140750240473255),(1347,134153036538019),(1348,9445786911417061073041),(1349,3088727),(1350,66526158225437),(1351,3137657),(1352,7932996253789706584092),(1353,8120942654),(1354,963849490866249769),(1355,207264116547666),(1356,66526628192338),(1357,66526628208725),(1358,127006345191605),(1359,202317388111920),(1360,66526292647965),(1361,463918595274309649),(1362,208913383727149),(1363,1117021912418426921),(1364,999903582626308255),(1365,1058463568297164885),(1366,92369513922600),(1367,3407993),(1368,104464276111455),(1369,126458065182804),(1370,66526292459551),(1371,25502244924),(1372,235850613465158),(1373,5829873755360380756030),(1374,135252212498579),(1375,12684566620),(1376,14966267966),(1377,954842291477291049),(1378,59379802570800),(1379,1612345298226036774),(1380,13208332683068834390054),(1381,495443793135665183),(1382,136905574064311),(1383,136904298651829),(1384,1711493216954122300),(1385,12752224305),(1386,900799095143538729),(1387,1026899886588960809),(1388,3449191),(1389,14429905059),(1390,17181368495),(1391,229254953181269),(1392,1153045207785906238),(1393,118211393142943),(1394,208913383776285),(1395,25635987503),(1396,4464391319804625436694),(1397,210013029539887),(1398,195720251220004),(1399,1612345296145506342),(1400,25502244956),(1401,1878056576125411405),(1402,208913988026445),(1403,1612345298024325127),(1404,1612345298225864751),(1405,1603340847884836932),(1406,25636462686),(1407,74357719601440902503653577),(1408,1603336997244870692),(1409,208914457436205),(1410,208913987674157),(1411,1477234009393668166),(1412,1860043277731512370),(1413,8634103167071704154212),(1414,12986944728737324982289),(1415,118210252169397),(1416,3088713),(1417,207263311142980),(1418,14430027871),(1419,135254830145715),(1420,14429184071),(1421,195720251220036),(1422,1900373798425918812705989290977632890515336705685357477892),(1423,24093073464),(1424,70730204196258027646017698),(1425,981902380337037398),(1426,1531274456948449348),(1427,10920936393187690618916),(1428,1715930838434857028),(1429,13208332683068297371689),(1430,9187514494832574881926),(1431,14942340134597927993410),(1432,14610298741271156064322),(1433,15237452002731776991255),(1434,1108012516356276359),(1435,134152566628380),(1436,609136625549358428175966994566),(1437,3579091739247865643040),(1438,126454441304094),(1439,8620910554218544978298013603348521),(1440,118211661283462),(1441,495449291633688608),(1442,454916894383218724),(1443,206716306645033),(1444,12027664488512367419431),(1445,113944468601473584639393799),(1446,75264709141079201391853665),(1447,544988887534764064),(1448,1585320401457348681),(1449,1153045214564835529),(1450,1153045213558153375),(1451,59380540866640),(1452,8302021208909202718854),(1453,210563054059570),(1454,56631627333692),(1455,110512194166824),(1456,110512193306664),(1457,1657384043010195473),(1458,9076834035888882860232),(1459,1612345298024783945),(1460,3984951637365871902780),(1461,3984951630217435586589),(1462,206724830396456),(1463,99517076930588),(1464,1540340480276619286),(1465,1720571882518667334),(1466,1585320401322639391),(1467,25703522396),(1468,6715371495402135420959),(1469,136905708314825),(1470,13208868674098198011942),(1471,210013633888318),(1472,3375225),(1473,3800452665383399792702),(1474,14899929223),(1475,1121526065091354820),(1476,135254360367302),(1477,1121527164602982497),(1478,1153058410180960485),(1479,25636356175),(1480,59380540883024),(1481,1098999269787607236),(1482,9003042553245503996105),(1483,226504764629062),(1484,3984951637365402255428),(1485,1531279404817883209),(1486,1603340847884836900),(1487,66527835963448),(1488,186923352809557),(1489,23019331640),(1490,3088695),(1491,136904298971356),(1492,9187528000683587739782),(1493,1612345297286537251),(1494,8560320690527531335848),(1495,195719848542244),(1496,1121496924475416611),(1497,9186915449554432819235),(1498,1121523316177100897),(1499,8597151127729539006632),(1500,24025817123),(1501,8633922999994583105695),(1502,123709958094929),(1503,1013430876867518665),(1504,8781695141208057897161),(1505,207262841356356),(1506,1013430876397756575),(1507,9445746397715132563615),(1508,1612415117012811811),(1509,206716306645045),(1510,1873634340694056995),(1511,127008023134406),(1512,1585320401457291337),(1513,1603418372179304483),(1514,19932323896),(1515,2924853),(1516,11342594083),(1517,135254360342735),(1518,12101555048698482335814),(1519,140754200477877),(1520,12282355878),(1521,17181311039),(1522,17180385329),(1523,8560104498502420471974),(1524,1387139475112869917),(1525,1878054926186635317),(1526,136904097587413),(1527,1013428127148531847),(1528,3579091735398031024157),(1529,140754200223925),(1530,1387141674337493045),(1531,1013431976714674377),(1532,1387175209375014941),(1533,20871757886),(1535,136904298799273),(1536,136904298799161),(1537,136904298971344),(1538,40878466961410820634091620507504132230),(1541,210014103674967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ff63bb88450ecd 0x1bd45248bcd0ee5 0x2502604c941180f 0x86409d4c0d8dea) (w 0x2eac3bd84c90eaa 0x35c60685df0d42 0x3024326875901aa 0x8642d881e69757)) (q (w 0x134c54087550d3a 0x3645d58767099a 0x19343ac8c0901aa 0x159437a86c49757) (w 0x2eac3c2821b1282 0x83a37ac64d0eb2 0x194455741d783ae 0x25041c580db01b2))) (q (q (w 0x91c2048992955f 0x19343ac80d501b2 0x1ddc34b87669327 0x1a4c5e94bab89a6) (w 0xff43b986bb1492 0x2ff25e9c0db01b2 0x301c06a84cf09a6 0x1e144a0838b17a6)) (q (w 0x19445e64bd3955e 0x1e141c580db01b2 0x253a5e6c941155e 0xdc52581a90ca2) (w 0x1c545e687730b26 0x1dfc06980d91326 0x1e144a0838b01b6 0x1d5437a875d155e)))) (q (q (q (w 0x231c0f340d397a6 0x1c561fd8a6c8deb 0x35406c86f50ac5 0x238a37ac64d0eb2) (w 0x3640f3477f8546 0x231e326875901aa 0x1e124a0c23b0501 0xd5423846f58dea)) (q (w 0x14bc29886b486ab 0x2a042608bc8929f 0x17f430188f913b6 0x1cd406dc0db01ae) (w 0x34c3b78553122a 0x13bc50d87768e6b 0x164c3b983fd0afa 0x1dac069876f0aa6))) (q (q (w 0x264e2d886e10e6a 0x180c4ed85451501 0x154c4c9856c94db 0x36c53680d30ede) (w 0x15b62128b1681b7 0xdcc3ae8bb31762 0x1d543b3877b0432 0x210c26784cd0982)) (q (w 0x1d642c9877307fa 0x34c3b785530c9a 0x1cd43b580db118e 0x22dc2a28baa8ecf) (w 0x34c3b780d50ece 0x28ea463c7350ed6 0x231c11d82870352 0x1ddc06b84c90ef6))))) (q (q (q (q (w 0x1dbc3b388b70a8a 0x6a4143477781a6 0x8640f181370476 0x1ddc3aa8bb70eba) (w 0x1514540869d0bca 0x35c45b852f0a62 0x34c3b780d501b2 0x1d9c06d864d0eb2)) (q (w 0x15141fe884281ab 0x154c52485730ee6 0x1cd43b580d30ede 0xe2444d40d581aa) (w 0x36606a86f481af 0x47c10981d917b1 0x87c10d87550eba 0x1e14326875901b2))) (q (q (w 0x34c3b7855701aa 0x1e144a88bb881a7 0x34e069877b01aa 0x13f206ac23b050d) (w 0xa4432740d98676 0x191e148864681b7 0x11da324c2910c91 0xa4431444778522)) (q (w 0x18a603d871e8523 0x2e52326c5511699 0x154c44d464f8a96 0x1c7e2ad8b888deb) (w 0x26fa39ac55b1175 0x1014579475589be 0x1d762ad89f68eb3 0xd423b3c0071659)))) (q (q (q (w 0x14d425e4351886a 0xc9c57a44b98972 0x1dae2148b82897b 0x233a1a8c36906a1) (w 0x24343eb476f81da 0x1dce512855b079a 0xfc61f883fb0619 0x70c2ef88d703cd)) (q (w 0x3b4086813b01da 0x119c32486ba87f7 0xb2c164808503f2 0x219c1de83bf0b1a) (w 0x34c0f980a3109a 0xa8c15289d50eef 0x13bc324477b8716 0x9840ba85270bde))) (q (q (w 0x160416481f90446 0xefc2c68afd0afa 0x213443386df077a 0x1dec1d2865911da) (w 0x79a293c0d30716 0x284c1d2477b81e2 0xeba3c2c38b0546 0x15542b743af81a6)) (q (w 0x79c5eb84888faf 0x210e267814a8913 0x14942c0897d1411 0x88c11281fe9177) (w 0x25464cf84a6918f 0x12920c1c1850306 0x267e23a89938592 0x2a624dfc82b1615)))))) (q (q (q (q (q (w 0xb241e049d58a42 0x284e29084f693ef 0x29b604281cb0405 0x223420289890749) (w 0x5ac07a498990a6 0x2a665d1883e9503 0x100c1ba80cf0441 0x10bc2148746955f)) (q (w 0x2c2e589855e95eb 0x2a4a589c4ef0fb5 0x1c4a596c43904c6 0x1bc25a6c6f3019e) (w 0x1bc65a680cb019a 0xde43ff89010e05 0x14a44b44b4d86e6 0x3c3554b838a62))) (q (q (w 0x11b25d1c70f0016 0xa942da435586aa 0x15ec27883a7075a 0x62c28e4bab81a6) (w 0x212435e4bb18302 0x1b3c36285b11767 0x87c27785611773 0xe561ec83949793)) (q (w 0x24234cc6990ac5 0x2f3610081ff002e 0x1cfa5e9c21b10ed 0x2f660068bd7888a) (w 0x28862ab82dd1441 0xb525fec4310b11 0xcc0494c078c72 0x23cc1d34c09806e)))) (q (q (q (w 0x10d42e148f387de 0xe2606c0d30862 0x34c520403981a6 0x235606988d49483) (w 0x1fb2368c0d30da1 0x34c2cb47ed81a6 0x1606980048b2f 0x16d22cdc0d30b35)) (q (w 0x34c23345b581a6 0x1676069859c88cf 0x17b22d1c0d30b45 0x34c2f745ed81a6) (w 0x17ae06985ea8bdf 0x54a2d0c0d30b41 0x34c3de415381a6 0x170e06985c28f7b))) (q (q (w 0x23a522c0d31489 0x34c360408f81a6 0x34e0698b1c8d83 0x209a58ec06f11b1) (w 0x1f22607c4c9099e 0x304645985730aa2 0x12aa57fc4c315fd 0x2241df42cd859a)) (q (w 0x30562e682129827 0x11e408f84c5096d 0x204c0768794982f 0x306e1b9851c9833) (w 0x1a3a60ec02b11b1 0x307e411800f0016 0x21ee1c5887b1815 0xa1a610c4670619))))) (q (q (q (q (w 0x87c2b24c23944e 0x80c29184a6984b 0x2552613c98f11f2 0x444286826117f6) (w 0x30a62ad83ca97f7 0x3b40f34c2b873e 0x28be5178484985b 0x1b603683e90149)) (q (w 0xfa62a085370421 0x30be2f886750819 0x30c639f82eb0791 0x170c5cf818b12a9) (w 0x8fc20283f5148a 0xd0c28b4c33848a 0x1b0c43385070b12 0x23d261ac6cb135a))) (q (q (w 0xb0c1de4c378546 0x166c4514c39886a 0x48417384ba9147 0xd9c2da41218aae) (w 0xa741528221074e 0x30f642981ec9877 0x30fe19d833508d5 0x25a2620c29d1841)) (q (w 0x3b45a249698ab2 0x31160818a669887 0x2f7e2a8827b17bd 0x1a7401b85e5027d) (w 0x3b462186bf1046 0x1ffc3cf84ef0546 0x26fc26384c9101a 0x15c452b85750a8e)))) (q (q (q (w 0x6a42a88bdf0f6e 0x9ec18f831b062a 0x6f45898ba297bf 0xc540d48bc90f3e) (w 0x2f7c41b831f0636 0xe2c54b8bca9627 0x2f0408f88190f9a 0x13a427384cb096e)) (q (w 0x22344c04bc9906e 0x159436786c50b62 0x2f243cf821f01da 0x155c5554981906e) (w 0x2b844c0c8371302 0x2f7c41b827b04b2 0x23ca570cb130ffe 0xe143cf8471043e))) (q (q (w 0x6fa479c27b037a 0x20641c588f30066 0x139c0ad84c31782 0x2b8441584e902c2) (w 0x11ba479cbdf106e 0xc541c38ac19582 0xae42484ae18636 0x20dc12c8ae09627)) (q (w 0x23ce13d88f317be 0x13a427283151625 0x23cc02f8ac095c3 0x2f7c41b827b04b2) (w 0x109c11f85c280bf 0x1fa426e8509121e 0x13c4279845b0696 0x26b460d851f07fa))))))) (q (q (q (q (q (q (w 0x23ce36686cb0d06 0x1e0c0d48b4d0ace 0x1e7c10f87ff02ca 0xc6c60f8bdf106e) (w 0x157a560c31f062a 0x6f45d1837511e6 0xc6c60f81a91582 0x2f7c41b831f062a)) (q (w 0x2f0455548f38ffe 0xff44c0882b0986 0x139c02f8c1f11e6 0x13a418f831b062a) (w 0x163202fcbdf106e 0x157c36188670852 0x10945a848f384b2 0x1a0c51983cb0ffe))) (q (q (w 0x155c10d85610d9a 0x113c4ab4981872e 0x2aae18f831b04de 0x12fc17380750c4d) (w 0x1cc44c789550206 0x26042b084030d9e 0x155c55587cd0436 0x13a427388f31646)) (q (w 0x20345ef883704b2 0xc5418d8c1f00be 0x111413a4075863e 0x14a40b281610796) (w 0x2e0c3cf49818a5e 0x10942c64aab843e 0x1584361886712ae 0x260612c89811556)))) (q (q (q (w 0x1604555c2470e61 0x1b9c1f7841510a6 0x1d44228817908da 0x96418f831b04de) (w 0x841744ac19032 0x40c25b84bf0602 0x1584367898f12aa 0x260456087cd0436)) (q (w 0x13a418d84e70a52 0x2aac3b2498184b2 0xecc56087cd00f2 0x76c5ec82749583) (w 0x189a0edc16502c2 0x76c1cd83cd05ce 0x2c8c2ab83970a86 0xc5427589811582))) (q (q (w 0x774274831f0636 0x20345ef883700ea 0x1d4202fc27b00be 0x3b409f407582f2) (w 0x12dc01384b483b7 0x2b0627484e71303 0x17c589c07b0f6d 0x49c0e984be9707)) (q (w 0x1b3a0e9c4e909ce 0x2f062b2898d931a 0x40c0a1879f154e 0x12fa5e4c8370352) (w 0x2b040e98bc90042 0xbc20e9c4e909ce 0xff44b7882314d6 0x157c45f86cd07de))))) (q (q (q (q (w 0xc7c2a689bf0546 0xb043ff831b062a 0x189a535c8370602 0x13a4275854300d6) (w 0x12fc0a1812880d7 0x13a40b084e714d6 0x50409444eb83e6 0x58427384eb096e)) (q (w 0x2e0c406827b09d2 0x2f7c0f9805f0f6e 0x2a8403b873089d7 0x74c275806a94d7) (w 0xf2c59144eb97be 0xc6c18a84250872 0x9bc3a88a93063e 0x1ac29784eb0f9a))) (q (q (w 0x2f7c41b825903a6 0x192c31a82d480d7 0x155c535881883a7 0x1edc5ef883700d6) (w 0x1ae5c1880d00be 0x29ac59182e707a1 0xc6c18a8a93084a 0x2f7c41b8259063e)) (q (w 0x1edc2a08b83101a 0x189c035853900be 0x17c3db806b03aa 0x1ec535880c80bf) (w 0x756214852680d7 0x189c0a38029037d 0x15c429c807103e2 0x5840ad85490aea)))) (q (q (q (w 0x2f020a3c27b04ee 0x1f343cf8aa7021a 0x1c431388e10056 0x51c41b806b1646) (w 0xc7c18d83150352 0x2f2a0a3c05f1062 0x4340ff86090d86 0x206213bc21f0386)) (q (w 0x9bc3a888e1156a 0x9de12c82770f9a 0x13ae10d81c315d1 0x20c413b802b0f3d) (w 0x9de0a387b700be 0xbaa535c38b152d 0x2aac0f24a978066 0x158436785b100de))) (q (q (w 0x206255ac21b0386 0x1ffc17587731546 0x2e8c55a87cd0066 0xc6c18a81a9037a) (w 0x1edc02f8831063e 0x1dce13b8627028e 0x1bc40c8abb1019 0x76447e86b500e6)) (q (w 0x4f235ac25904de 0x4344aa860f0b32 0x87c35a87cd156b 0x189c3b9879f0256) (w 0x9640b081a904ee 0x51c3db805f1062 0x1e7c10c8ab484ef 0x20c412c81a90292)))))) (q (q (q (q (q (w 0x15d40a387b700be 0x51e13d8277106e 0x84c00f81490255 0x1f342aa85710a62) (w 0x9dc41b8575028e 0x17e02f827b02c2 0x91c20484ef16d1 0x9de0868954828f)) (q (w 0x124235ac1d10a85 0x13a427282b50a96 0x163421988d48ee7 0x2f5409f4ab58b16) (w 0x43410787cc9577 0x98c42c4ac18206 0x2da609e879e95d3 0x4345c1c20d0f99))) (q (q (w 0x6a45b48bc18206 0x2dea5b4c79f00be 0x2c8c5a68b7b8aa6 0x307c280851d1816) (w 0x1ae42b088370b26 0x16642f288670d96 0x1e0c0d48b690bba 0xc7c18d831502ca)) (q (w 0x1a8c5704b699056 0x4245be4ae18a8a 0x5d411184f10b86 0x20341fe85810afa) (w 0x219c591885917da 0x109c216885311f2 0x1abc35684250852 0x1ffc5a68c1b120a)))) (q (q (q (w 0xc540b287830352 0x1fa426e831f0636 0x22341d24bc98a02 0x203437383fd0716) (w 0x16ac3b98c0b0536 0x2f245bd84cd1032 0x165427484e50a02 0xc545b48037183e)) (q (w 0x20ac3cf831f0636 0x11544a0890e8ee7 0x219c4d685890a3a 0x250628086c30d96) (w 0x1b2c43389ad14bd 0x1e7c01b85610d86 0x25042af4a5f906e 0x20dc2808a5f183e))) (q (q (w 0xc7c18d83150352 0x170a4a0c77300be 0x151445b4a5f89e6 0x2f26266857496d3) (w 0xb2452088bd0f99 0x2da440c8bc90ffe 0x1e7c3f484dd0352 0x20ac4a085450ee6)) (q (w 0x79429189928ee7 0x189a4a0c5b111f2 0x43409e4b6980e6 0x23840954bd5843a) (w 0x5845ea87cd041a 0x17c0d4879f093a 0x2c8c2af86cf0bca 0x2f6618a831b063e))))) (q (q (q (q (w 0x2b062ad81d11581 0x11d42ef8849175d 0x2f7e3b9879f01da 0x3b45ef8bc1026d) (w 0x1e7c3b9805f0352 0x43456087cc9783 0xc7c5918ac19476 0x1eda5efc3150636)) (q (w 0x17c0d48bdf1782 0x4aa5e0c7730f3e 0xfa410683cd004e 0x1e7c0b082190f9a) (w 0x2b043db4bdf8aa6 0x2f6441b8bc117be 0xc6c18a81a91646 0x1e7c24e805f063e))) (q (q (w 0x8ec4504ac18ee6 0x1f340868a3a9783 0x1dcc3cf805f0d3e 0x17945ea469f8352) (w 0x2f660d48b470d9e 0x1a7c035c06b106d 0x16fc09b469f9582 0x6a42b286cf0bca)) (q (w 0x87c3b980ed00be 0x2f7e34f87b70f3e 0x307c2778429134d 0xc7c18d83150b26) (w 0x8442988571188f 0x6a45ef88370aaa 0x2b063b98ac100be 0x1f345efc21907f5)))) (q (q (q (w 0x1dcc34f87b71582 0xcc3ff469f8f3e 0x26b428e83770ee7 0x170a560c55f0d96) (w 0x121c0b8822307aa 0x29a45b381870afa 0x11d451d84ef09ee 0xbc2624c7e909ba)) (q (w 0xa6c40c8c4b8592 0x139426785ab15c2 0x26fa2d5c2ed09d2 0x24bc2c585ab1892) (w 0x212442988f910ce 0x147435786ad0d62 0xc6c18a8377120a 0x2e8c3b98501063e))) (q (q (w 0x16ae18a831f0636 0x2e8c2d58ac1106d 0x140418a831f0636 0x16ae34f81bd0352) (w 0x2d3234fc467180d 0x307a3b9c1650f06 0x1eda560ca490c9a 0x15c411d85490db2)) (q (w 0x2b862c980370502 0x20345a6c0790e61 0x215c5d1c3fd0806 0xc5418f89bf09de) (w 0x31262148c078636 0x1e7c5708c1f0ee6 0x130426484c7137e 0x157c41b85511582)))))))) (q (q (q (q (q (q (q (w 0xc7c18d831509ce 0x16ac418805f09d2 0x10941fe897e989b 0x307c3b98c07158a) (w 0x26fc3cf8ae109de 0x2b0426084c9098e 0x17c27484e70352 0xc6c18f8b230aae)) (q (w 0x1dce2d58831062a 0x1dcc4bfc55f106d 0x14a42494773989a 0x39407684b71056) (w 0x139c09e813f0206 0x124a272c4e909ca 0x8447d4ae181fa 0xc6c27381410972))) (q (q (w 0xcc2d5883109d2 0x1e7c10f84e48283 0x6a456088370282 0xc7c18d831509ce) (w 0x17942d5883109d2 0x19420a0c7730d9e 0x8644c643158726 0x139616089968973)) (q (w 0xb5c325829d05ed 0x19441db83d9072a 0x162c100858d0a0e 0x126c06d863904b6) (w 0x16742d18467000a 0xf660148626872b 0x130c3ff839500c6 0x3b407380eb1056)))) (q (q (q (w 0x6a425c810b027e 0x16ac41887e909ba 0x1b0c433898f0d8a 0x6fc0e186cd12de) (w 0x17940a0879f0432 0x5840ad87730d9e 0x189a0adc05f1706 0x12bc093839591a2)) (q (w 0x5042d5883102b6 0x12e43e644af80be 0x1e7c0ad8103095e 0xefa0adc7730352) (w 0x5240ad44af810a 0x17c54e41418282 0x5043db85ab1062 0x56e038862680bf))) (q (q (w 0xa5225cc0370125 0x1eda468c78300e2 0x2692468c8d10282 0x8446848fb898e) (w 0x26362a88a0e91a3 0x7b24d2c1411625 0x280c3984ac18476 0x2c4e2ab80771032)) (q (w 0x12d40a1801f0251 0x1b144468b13097e 0x5043b9805f0f6e 0x20c4274816109ce) (w 0x269440688d10b56 0x50647e83ca80bf 0xef20a1c1d1041d 0x5d4243420f8722))))) (q (q (q (q (w 0x23451a45ab82e2 0x1bc313477385a2 0x26962e785ea91a3 0x7fa51ac3f50af9) (w 0x2bbe4c788f915de 0x2c4e294853903e1 0xbaa5c1c0270799 0x140443d4c07804e)) (q (w 0x13a4273864d1062 0x15d42c9882307fa 0x313e2a98572989b 0x1ec3db89131699) (w 0x3134373880d10a6 0x140462788191816 0x164c411864d1062 0x31362ba84e909ce))) (q (q (w 0xde43ff80310e1d 0x13bc1fe887306e6 0x15142a3882b101a 0x19344188501189a) (w 0x13a427385931046 0x256c33e4c4d8aea 0x27be21489ee989f 0x1ffc1b9847b1891)) (q (w 0x314603883d89893 0x2b141fe807b1019 0x3146628870f0362 0x1b6440682471699) (w 0x13bc62887b71886 0xec25a6c7ff06e6 0x2d343cf4c538576 0x2d3662684c9098e)))) (q (q (q (w 0x3156277837316ad 0x2b645ce812f094d 0x1ba43cf8c579092 0x312460584d30dce) (w 0x13bc23a8c4d188e 0x2fb44064c478a02 0x31545c883fd084a 0x13bc41887ff06e6)) (q (w 0x23e452e8b3e98b3 0x11d436a86db0dba 0x2cfc5d1857c967f 0x206462c84d30f3e) (w 0x14042778c4d188e 0x2d342b88ba39062 0x1e7c62187fe969b 0x316e62684c9098e))) (q (q (w 0x313e1518c4f08b5 0x1ffc59f84d30f3d 0x13bc2808c550afa 0x20341fe8c5b1062) (w 0x2d342a485470f6e 0x213c4114b4d989a 0x8ec34b4c55969a 0x1e7c3ff80ed050e)) (q (w 0x313402f84c9098e 0x208c2c98a0d101a 0x31542a487b7169a 0x317e1648a6098bb) (w 0x1a4c433825910b1 0x11d427782a3090a 0x318e02f828498c3 0x2e74349886710b1)))))) (q (q (q (q (q (w 0x1ffc269879f01da 0x13bc631825918c2 0x15243db8c5d1062 0x164c506880d18aa) (w 0x2d366268b4d1046 0x2282353cab90d4d 0x291255cc05f01aa 0x21645fe816b06d2)) (q (w 0x13dc5ce85170a32 0x299442486ad0dd6 0x1ffc4cf86a111f2 0x2ae4086879f110a) (w 0x206423a84ef0a02 0x15542a988310f9a 0x13745a685510ad2 0x15c24cfcc4d0fd2))) (q (q (w 0x2ae64cf882b0a8a 0x29943758be310b1 0x43416484ad169b 0x154c3e688190a02) (w 0x1e7c02f8ab90aaa 0x1ffc2608831099e 0x31344cf882b099a 0x20e429089929573)) (q (w 0x302c374892915b2 0x6c44824be38852 0xa45c2870f084a 0x133c3cf87670c4e) (w 0x14045f1881906e6 0x1ffc55c85931046 0x20ac2608831099a 0x8324cfcc4d133e)))) (q (q (q (w 0x113c1e6826f0c0e 0x20343e6839712ae 0x31443db8c5b0432 0xc7c18d8c491032) (w 0x208c1b9879f0aa2 0x131c3ff84c90972 0x130441584ef133e 0x8ec5ae4ab9989a)) (q (w 0x17c142828704b2 0x133c4158ab91062 0x3545344b5d989a 0x35602f84ef167e) (w 0x22dc3ff8be31031 0x3544158545099a 0x2ae44188c4d0a02 0x2d7425c88230f3e))) (q (q (w 0x311c40c40d5933e 0x133c269882b18b2 0x164c4118c4d1062 0x1d9c1ec870e96bb) (w 0x1e7c21289050362 0x2f8c40c837316ba 0x2e8c41584cd0ffe 0x20c428085931046)) (q (w 0xf6662680d51572 0x8643db8b8502b5 0xf2401388468e1f 0x1f34423c1410796) (w 0x2f8c40c83d90e1e 0x2e8c41584cd0ffe 0x31342b4899f0f06 0x20c428085931046))))) (q (q (q (q (w 0x2ae406a8b5d0f3e 0xf66214845a81ab 0x1e420f456986e6 0x306a387c3b1083f) (w 0x217438047838946 0x20ae4be89788e03 0x24b4503485d8afa 0x148456c8992925b)) (q (w 0x1404503892d0dd2 0x2384313499f8592 0x2d7601282ea9573 0x2e8e23a80ed175d) (w 0xbe25d7c0e50931 0x22fa588c5631622 0x7140f14c4787fa 0x10b428585889893))) (q (q (w 0x2c961fa8b24989b 0x11aa628c4a30275 0x61c09e4c55870a 0x17ac085859c98b3) (w 0x31761ea857c98b7 0x170c630c23f0afd 0x319628485ea98c7 0x1632633c16d0b85)) (q (w 0x5bc28b487990f2 0xc9c28b4c698a3a 0x214c2788c6b8afa 0x31b636589ad0d8a) (w 0xb243ff802d02b5 0x1564081883114de 0x2622537c215041a 0x9bc03a4c6f8716)))) (q (q (q (w 0x29be537807584b2 0x29bc40c80711571 0x1ae06a806a94df 0x1094222883d0ea1) (w 0x31c65c286269573 0x1ac40c80711572 0x23e44338a6f0f9a 0x35441b85610d86)) (q (w 0x1cc461e880c80d7 0x189c537c06f00e6 0x3543b2883698e7 0x31de03587b718eb) (w 0x31ca0f7c50103dd 0x9fc11d820d003e 0x219c362805f00ea 0x35441b85610d86))) (q (q (w 0x29bc0378aaa80eb 0x1d440c88e10c4e 0x1ac3db85610d8a 0x1f3203ac0d5106e) (w 0x3032537c07518ee 0x21e44aa858b0316 0x2034637827f04b2 0x8fc123873100f2)) (q (w 0x1374537823b048a 0x263c362805f0fd2 0x158436188670d9e 0x35441b806b0f6e) (w 0x31c2537c0750f9a 0x31d4123873100de 0x1f3453788191572 0x1584361886700ea))))))) (q (q (q (q (q (q (w 0x20dc411806b0f6e 0xac0ad406b81aa 0x12b2537c4b900eb 0x91c5464aab8206) (w 0x1cc398880d1573 0x12e4015862700de 0x35441b8a6f0f6e 0xe52035c82300d6)) (q (w 0x834011812b0ab2 0x5860b0826f018e 0xa12141c5950505 0x1ac229805f0b2a) (w 0x1ac479839581aa 0xe52313c0d5106e 0x157c361886714ee 0x16721cac0d5106e))) (q (q (w 0x44c3b94823811a 0x61c0c784a68ee7 0x155c27284be91e7 0x139c081810d1062) (w 0x189c40c806b09d2 0x25fe06a897e89cb 0x4344188557139d 0x139e27484e70206)) (q (w 0x2a4a274c25910f1 0x12ac41849cf84b2 0x7fc16082dd0a46 0x189c40c84e70792) (w 0x1d42273c395084a 0x1ac5168831885e 0x28b61ca86271032 0x29be02f8ac104fd)))) (q (q (q (w 0x8042cd80cb114d 0x14941c782a51876 0x1fa426e83a7075a 0x1b3c4c783ff0c4e) (w 0x20dc2b386c5111a 0x56c00a806b01aa 0x29bc12c84e70ffe 0x1b0c47c86c510a6)) (q (w 0x2a9c2b386cf131e 0x20dc3988a2d0f9a 0x56e3cf807701aa 0x109403581611061) (w 0x17e02f827e82c3 0x139c4aa84e50ffd 0x1b3c4c7821f04b2 0x1b344b786c311f2))) (q (q (w 0x137606a88371796 0x17c11d83fd121d 0x35441b879f09ba 0x1f340ad87b700d6) (w 0x30a02fc39502c2 0x1cc5b480a5004a 0xf24217875100f2 0xc7c0b2805f101a)) (q (w 0x1094313881900d6 0x23344184025872a 0xac468405f80d6 0x1d401240a5804a) (w 0xf4408f8a9680eb 0x1d441c4826f041a 0x1b14446842f12c2 0x206418d855b12fe))))) (q (q (q (q (w 0x1ac1ca84250c4e 0x1ae0528731004a 0x2f2c36785b117d1 0x58610d815b8386) (w 0x1d43db80d5106e 0x1aa03ac0a50e62 0xe5403a87cd00be 0xac5b4405f804a)) (q (w 0x96012805f101a 0x17e1a583430a39 0x1ae0a885e90d75 0xef403ac3490b11) (w 0x13e42bf40a5886a 0x29b42708c2081ab 0x4620a8c10d1276 0x59609d813f0302))) (q (q (w 0x35200dc01b0275 0x3562188a450b56 0x3d409e814d0231 0x147a07ac1651502) (w 0x2a0409e411982da 0xd242e1414d8276 0xc6e146858915fa 0x10c421a8c6f0619)) (q (w 0x17542528164863f 0x6042e181530696 0xc6a1cac13b027e 0xc6e2c48a93031e) (w 0x18d40328b0905a9 0xd24186864b08ce 0x137600c88670b12 0x84c09380710d1d)))) (q (q (q (w 0x1ca2272c1d10ab2 0xfd426e44e780ee 0x21341de8a990512 0xaac1d3832b0d86) (w 0x1b1444683a90546 0x1a7a26ec38b0aca 0x194002806b02a2 0xc2418584e30d76)) (q (w 0xa2415582a309ba 0xcac47c86cf131e 0x1b1444683a70752 0x1b0c42683bd0032) (w 0x1ae54c838b0aca 0x104164877701e9 0x3d618685db0ba6 0x30820a8c0130275))) (q (q (w 0xdea184c2a50586 0x314416a430b8362 0x3d431a82a50026 0x17942c483490c96) (w 0xef400c88670d9e 0xe2c2b286c3109a 0xfd419582891532 0x1b1444683a70752)) (q (w 0x1ae035838b0aca 0x1ed403b8a090e5d 0x1b14446806b01eb 0x170a035c38b0aca) (w 0x145a1bdc2cf0212 0x1cba1a4c3410692 0x281a26ec7b500ee 0x157c36185e990ce)))))) (q (q (q (q (q (w 0x1f14272881f0c4f 0xdc10e83fd0f5e 0x12ea035ca9b00d6 0x29dc10844e5824e) (w 0x59a398c5330d3f 0x84c134826d01be 0x1aea3a8c0250422 0x774035477789c6)) (q (w 0x39c0b681ea8f3f 0x1edc57585ea8f6f 0x17ac073813e8f9b 0x29e43e6858d04ca) (w 0x1fa612d858c8f9b 0x63407680e70936 0x16c44c781c3010a 0xef400c88670d9e))) (q (q (w 0xe2c54c86c3109a 0x1ffe0c680eb0aca 0x1b3c2d885e50f99 0xef400c859d10ce) (w 0xe2c2b286c3109a 0x6414488a31532 0x1594361884d077a 0xa023e6ca990716)) (q (w 0x39c24d480d84de 0xc6a40cc0ed0386 0x71c0f283f5047e 0xef443386cf0b62) (w 0xea419586c3109a 0x1b14446838b074e 0x128c2c4431b8aca 0x1edc2f585d702ca)))) (q (q (q (w 0x4ec09f81c50302 0x16c42f280eb03ce 0xef400c88670d9e 0xe2c54c86c3109a) (w 0x39c18d44a38aca 0x128c3e681c703ce 0x219c57e86cf0b62 0x1ffa18dc5650d86)) (q (w 0xc6c2b286cf0b62 0x1b0c433806b15fa 0x1eba035c2890aca 0x1e7c0358037043e) (w 0xdec2eb816480d7 0x163218dc13b0bd6 0xff41d344a38446 0x1b14446838b0f3f))) (q (q (w 0x36a035c06b0abe 0xb0c16487b78bf2 0x18ac16784768f9b 0x1aec3e682ad0082) (w 0x36c35d44778656 0x6b40d585ea8fff 0x10141fa864a9063 0x17ac0c0813a906f)) (q (w 0x3122453c2890b3a 0xc2c28b48d1847e 0x24ee075818c8617 0x7e40fd81910bd5) (w 0x8c09541918392 0xa74165830883f3 0xf0400b813a92ff 0x5ec24c401b8036))))) (q (q (q (q (w 0x39c12181ea82f7 0x1d540e38466945b 0xea435e81e70556 0xf023aac0ed074e) (w 0xd1c21bc4371146 0x79c3aa82ab038e 0x3b4144838b0752 0x6323aac0ed0036)) (q (w 0x99c5cf48a381da 0x53e0a784e10872 0x53c18484370619 0xebc00284670c4a) (w 0xa241c581c7038a 0x42446a84ac800b 0x53e32585c30c8e 0x25bc31882f90559))) (q (q (w 0x10d40a743098d9a 0x39c11f84770d76 0x143bb81e703ca 0x2e841d3840511f2) (w 0x1b0c426888d0752 0x159436785b10d8a 0x161c58289043e 0x170c08381ab0279)) (q (w 0xab43168830820f 0xf0400b82f9027a 0x2adc08383470686 0x39c14481c503be) (w 0x36a0efc21f0036 0xbe425682ad0c5e 0xf041a1834b002e 0x8fc23b81070d76)))) (q (q (q (w 0x39c0ef877703ca 0x25bc47c80050036 0x2e841d384050d9a 0x1b0c426888d0752) (w 0x17942d886c510a6 0xa2410f85650d9e 0x24745cf40058716 0xc6c1ca410789c2)) (q (w 0x9140d48181020e 0x4fc29181c50476 0x3ac0f381eb0276 0x2e8420280050002) (w 0x16c42f28289074e 0x223436188f90d9e 0xe2c10f85650d8a 0x1ac1c5875500d6))) (q (q (w 0x223436785b10bca 0x1b0c42686c51092 0xc22002c21f0aca 0x53c042834308ce) (w 0x8fc23b86bb0782 0x2e840f2840501ce 0x21341d383a9031a 0x24ec362888d11f2)) (q (w 0x1b0c3bb86cf0b62 0xe2c2b281c31696 0x4342564107843e 0x1ac1448106829f) (w 0x16c400288a3000a 0x1610f85650d9e 0x41e1a3834305f1 0x17420efc5010ffd))))))))) (q (q (q (q (q (q (q (q (w 0xbe40a682ad0c5e 0xd1c1a183c1002e 0x5c1e043098002 0x1042e882cb029a) (w 0x10600083090bf2 0x27e2184c0230c29 0x72c35d431b810a 0xb540fd83c0872b)) (q (w 0x119c00982a50276 0xe2c06d83950d76 0x119a0fdc435109a 0x59a0a8ca6d02a2) (w 0x941354167804a 0x496012812484d7 0x24fa1cac02512e1 0x944bb4437804a))) (q (q (w 0x18560128a2688ef 0x2a22312c0251495 0x943ef462f804a 0x1d5601289008c63) (w 0x3a005c0250015 0x94500400f804a 0x1ffe0128b208fbf 0x21f2127c025049d)) (q (w 0x945dd487d804a 0x960128c229147 0x1ca2480c1c90d75 0x4340fd493b951a) (w 0x31a0a8c1510c6a 0x9bc10682110612 0x1c7438981fb83a2 0x1a42184c12d00ee)))) (q (q (q (w 0x31406380990046 0x1c6c39d826f041a 0x542184c3090f46 0xc7c41b85f90082) (w 0x10c414480050716 0x1014362806b086a 0x213436785e5131e 0x157c366896f0d86)) (q (w 0xea418484dd043a 0x2a6c55086c5111a 0x1094002838b0abe 0x92a020c06b0872) (w 0x2be409b41518b56 0x139c3d7424b86f6 0x73412585ec8613 0x23e424384f90d76))) (q (q (w 0x168430e424b88ea 0x15fc241824a89bb 0x73403281510782 0x73642684750d76) (w 0x19435d848102c9 0xc0e681d30782 0x19614485f9109a 0x1aec2bf8225039d)) (q (w 0x119c00d84810906 0xc7c2ed862100ca 0xea415582a3086a 0x22344248853109a) (w 0x1b3c36286c30bca 0x101418484b90aca 0x2a6c1fe83d50812 0xa24002806b0716))))) (q (q (q (q (w 0x2bc2032c041025a 0x12e42b286c510a6 0x1cbc20484291042 0x1403287b500ee) (w 0x218a032c12d00d6 0x29ac5a341cd911a 0x3a458041cf80ca 0xd1c0e982a3148a)) (q (w 0x29b418d83c1021a 0xa241c58003010a 0x2124367898f043a 0x1b0c42686c50eb2) (w 0xf540208065168e 0x229c0c8400380d6 0x11f427c8a3d1202 0x145c144859d0bca))) (q (q (w 0xd0c1a6834b0782 0x6c2ce8837068e 0x87403582890716 0x1b0c42686cf0bca) (w 0x1945a386cb135a 0x10415581cf0006 0x187c0a8857e8037 0x214c42482890b3a)) (q (w 0x73c00180050d8a 0x120448084830556 0x1045a386c30036 0x352001c38b00ca) (w 0x42c1e08205068e 0x6c2408003011a 0x263c10e82890716 0x1d6442988490d9e)))) (q (q (q (w 0x2d1c361884d0d8a 0xe035804100ca 0xea200dc4ef0915 0x1b14446838b0006) (w 0xe2c5048065168e 0x1945a386c5111a 0x2234002838b01ea 0xe0328b470d8a)) (q (w 0x16007800b0d19 0x1060e1821b1695 0x1961a3834305e1 0x1ae007800b0d21) (w 0x195a06ac87d04fd 0x9a443e40f5801e 0x31a0a8c2870502 0x452027c04f14ea))) (q (q (w 0x17bc324411595ee 0x73e25081168323 0x89604682cb0781 0x1a3a125c00d0e81) (w 0x73c35d434d80de 0x153407c895e839f 0x35604d80d488fb 0x122e007800b0021)) (q (w 0xfdc1c5897f0751 0x139e0ec896887ef 0x59a07ac00b01e9 0xc5b044f984d2) (w 0x18760c381168b57 0x2144fb8a6d0636 0x17643c5822508ce 0x1ce42fc830d03f6)))))) (q (q (q (q (q (w 0x1e3421284390862 0x29dc54e42258126 0x2dba30fc2c90f36 0x187c3c5808507ee) (w 0xa941128a99077a 0x30e41d483a70656 0x213443385ab0f22 0x1b14361898f111a)) (q (w 0x24c3c485650d9e 0x896001838b0f1a 0x73a1fbc0670189 0x73e100820304c2) (w 0x422d5c7cd0d75 0x1dc30fc0710056 0x9aa310c2251542 0x1f3614082870372))) (q (q (w 0x1c6c037802b0d21 0x89611286211542 0xea227cc26d09f1 0xa946204621854a) (w 0x24fe284858a914f 0x1886362888d0c41 0x16aa4b8c0330e45 0x16ae146838b07ea)) (q (w 0x305a4bbc0330f7d 0x27e62ac8a630d4a 0x35247ac38b11e9 0x7bc39640d58c2a) (w 0x40c06f811f01aa 0x9cc137805b018a 0x10242af86c311f2 0x233433940d5884a)))) (q (q (q (w 0xcc204897100de 0x298c3a640d581aa 0x7be1e089f70582 0x1d3432881c112d1) (w 0x7bc1dd8b7301b6 0x10e41c582a30e96 0x219c47c884d0d8a 0x1d0a0f7c55f0d86)) (q (w 0x17e421c81ef0066 0xa2c21a84310656 0x35654d88f501aa 0xa2c4bf81c70b55) (w 0x60460641ef8546 0x8fc2bd8519095a 0x1aec0f481df01b6 0x1a2c00a88a7038e))) (q (q (w 0x7bc4ec80f300de 0x16c400182a50546 0x1b0c47c88530d9e 0x31bc2fc86cb135a) (w 0xc7c2e98431086a 0x2234504871d0516 0xe2c112855f0d8a 0x3544bb88f501aa)) (q (w 0x142428c40d59536 0x8c04c865681b7 0x9bc10680c7018a 0xe2c50487190f16) (w 0x223421c8739084a 0x35404985650d8a 0x1bc39140d58006 0x25dc46580330ce6))))) (q (q (q (q (w 0x31bc12c83f503de 0x21341de83a91412 0x22341d3838b111a 0x2a4c2af86c50d86) (w 0x60606a82250716 0xc7e07089690ef9 0x2406f805b0495 0x406080814a8497)) (q (w 0x31bc1d483f503dd 0x1b14112838b111a 0x1594361884d077a 0xc0c080930716) (w 0x282438c40d581aa 0xb432b806f0297 0x1b1444680d50f22 0x604049838b0aca))) (q (q (w 0x1b1444683a70006 0x604049838b0aca 0x30dc32440d58006 0xb240e785db0ca2) (w 0x70c10d838b0776 0x7be19382f08303 0x21423388a7061a 0xc0c083c10c42)) (q (w 0x7cc051838b0082 0x2134367898f0d8a 0x2f2c366896f0d86 0x10d4218822501aa) (w 0x194425082d48303 0x73c10185d90c6e 0x30820e7c4350776 0xea40f3832b0026)))) (q (q (q (w 0x6040e783c1010a 0x86c0018431086a 0x28c1c580410386 0x1b1444685b103e6) (w 0x1b3c4c786c3109a 0xe06a82251796 0x16742f582610b19 0x79c251801302e2)) (q (w 0x2a6404283a9011e 0x1040e1821b0006 0x16c40f980a30716 0x1b0c43386c5111a) (w 0x2f2c367898f0ebe 0xe2c1d380d5044a 0x8945e586c5111a 0x2b4c49e400381aa))) (q (q (w 0x162c12c8ab70476 0x1b2c4298867135a 0x13842af86c50d86 0x6d430a40038006) (w 0x23e0a886250083 0x28242048247149d 0x13241ae84ba81ab 0x73e35284b68303)) (q (w 0x1eca112c49f0b15 0x68c35242d58992 0x25e44be89a886bb 0xa1402081508783) (w 0x1ebc39d859304de 0x23a250c4290872 0x5d426e45ab8b26 0x15f411185d3831e))))))) (q (q (q (q (q (q (w 0xff42c685890b02 0x46e08d84768bb3 0x23a2310ca0b0959 0x18de128847709f2) (w 0x19643a9886702f1 0x854504825904de 0x236247ac38b0a52 0x59c08e823900ce)) (q (w 0x13e429988e9041a 0x23d44af80f70ea2 0xc3c387330c6e 0x74408d463783a2) (w 0x1d4407b86688237 0x155410980df0236 0x3de0e880770c6e 0x46e33286ed140d))) (q (q (w 0x13242e6835d0dc9 0x1554109853f041a 0x219c36f85d88b9b 0xff41d3865911da) (w 0x29c2d584a10f5e 0x268a250c75b0716 0x1ec420485d989de 0x133c4c846378a8a)) (q (w 0x302a334c5930fae 0x219c33487af0fa6 0x102450486591346 0x19a600187b90716) (w 0x19a42e6c11f0b99 0xc3dc838b0c6e 0x3dc3dc84a10e36 0x132430c40f78006)))) (q (q (q (w 0x16245da87b28943 0x21c45344619940e 0x19a620483c08c6f 0x23d600180711839) (w 0x2e5a178c32905e1 0x160249ec3510586 0x2c4c2b8482b9056 0x102441585930476)) (q (w 0x187e2a4838b0c3e 0x1c8c4c184091345 0x11ec1c5861f1057 0x9ac140461f80ee) (w 0xa8c471801a92bf 0x1dc23d838b1056 0x187e47a861f01ca 0x1b7c23d89670af9))) (q (q (w 0x1f141fe897911da 0x187c07b838b0f7e 0x7561fe81d49057 0xe2c0ea86690e51) (w 0xe2c4c189a28cd3 0x1c8c3fb83ff08f6 0x20ac30f80770cd2 0x20ae01586708c3f)) (q (w 0x14d424b83370925 0x20ac26789df066f 0x187c03885490746 0x1c441548e391ea) (w 0x187e30f88e301f2 0x187a415c92b0e99 0x14045f1461f8066 0x1efc3e287c911c7))))) (q (q (q (q (w 0x25c657380da91eb 0x162a234c55108d1 0x297a4bbc1c916b6 0x11d4517497d89e2) (w 0x1ec43d487b30f4e 0x1324524497f930a 0x1ebc277897f1307 0x25fe3d880030f72)) (q (w 0xff4017898b0f09 0x1ec43d4897f0c3e 0x105c00747858c3e 0x133c524497f8822) (w 0x262c0ea87ae9317 0x1e143d480f70f46 0x3de001861f0f72 0x3da30fc9fb0749))) (q (q (w 0x62c2c540f78066 0x262e15c84368f0b 0x10d42858a730779 0xcdc4bd49fb859e) (w 0x3e62a484cf01f2 0x60219bc2cb1841 0x4c3f5497b823e 0x14a429a84968fd7)) (q (w 0x132426987fa892f 0x289e31e89b09403 0x27e608f8be113f1 0x1bb44ec8a450b15) (w 0x10d421886d518de 0xb244ff86670cca 0xe2c28089f7133e 0x12b40fe858a8ccb)))) (q (q (q (w 0xea432c88f910ce 0x10d42188085114e 0x14044cf82c90cca 0x1bc60e4a2f8716) (w 0xc07b89f50e66 0x19940468a2e947b 0xac1a646658512 0x28f42c989f50e52)) (q (w 0x141c2e14a2f81ee 0x10141fa85c29497 0x286e2678a1a949f 0x247252fc36300a5) (w 0x73433e491d8476 0x7361fe837308b6 0xe2c60585131345 0x219c33e845b07fa))) (q (q (w 0xe2c1d38659111a 0x10a45178a6387fa 0x10a45314a2f945e 0x21f413d81d694c7) (w 0x9ee30987ce83af 0x184e1d3888f08b5 0x1f5a447c55512f5 0x15d23ebc4cf0a8a)) (q (w 0x514109497b8992 0x15540fa888e94d7 0x223e26484a10a5a 0x15be26785450add) (w 0x13bc2048a5b0c3d 0x1fec396823b0546 0x1df444285ab02a2 0x14c45354151903e)))))) (q (q (q (q (q (w 0x16ae2aa8a490ae2 0x51c3ba808f0e51 0x51e23a82a30b56 0x187e44285ab0fed) (w 0xbb40a3888f02a1 0x51e1c583b30c3e 0x1063e680410729 0x35441581518e5a)) (q (w 0x1f24277877d0716 0x1043a4461f828e 0x1f143ba892b0cd2 0x187e30f81471306) (w 0x187e30f8a010ae9 0xe2c27782a31731 0x1f32334c61f08ea 0x1aec44586d514e2))) (q (q (w 0xc096838b1256 0x3dc51781c308ea 0x19a444288870ed2 0x3dc00181470c3e) (w 0xf020a3ca3d145e 0xe2c0a3861f87fa 0x20ae1fe887a8cd3 0x1284296864d09fe)) (q (w 0x21ee50088850ff6 0x21ec415c5011055 0x28f451781470cd2 0x6062a88180828f) (w 0x19a624980e503d1 0x207243dc8850ff1 0x1f1a2d5c7d70b56 0x3dc2678c0f0cca)))) (q (q (q (w 0x221e524881c8faf 0x292447a8665103d 0x221c2a284a105da 0x28f40a385ab0fae) (w 0x15d2250c0f7145e 0x199643d85ab899e 0x51c51e8a2f0942 0x19bc41f414794c6)) (q (w 0x19be4d280f28943 0x18423ebc52303d1 0x12fa43dc11305a2 0x1a945c542e985d2) (w 0xd4435685169117 0x20660758818911f 0x21ea47ac0eb0935 0xb2c308487b811a))) (q (q (w 0x206409d42cb8216 0x13343e349a584b6 0x17945934a018f7e 0x11d407684870d3a) (w 0x1d2c127872a945f 0x229a51ec7790e16 0x98c25048a78516 0x276c35e44a18872)) (q (w 0x197e331865f0b62 0x16c435eca2d0da1 0x29ae40c81e6945b 0x492250c08b0941) (w 0x33c59d412589f2 0x29c6018871094df 0x1da2539c21f0125 0x16645934a758066))))) (q (q (q (q (w 0xe2540c0ed0c1e 0x12ea01cc0af0076 0x9bc3a4403b839e 0x3c0058672815f) (w 0x2a265f587b4839f 0x2fd254bc447178d 0x156460a4a998436 0x9dc3068b7e9537)) (q (w 0x2a8640c81e28c1b 0xda41a885071485 0x78e07381e29487 0xb2a553c02911b1) (w 0x69417442cb811a 0x1eea026c051009a 0x155c57f405180f2 0x1eee2a28b8c85d3))) (q (q (w 0xeba2dac28f0b69 0x156c0a0428b8516 0xebe21789728283 0x74a45dc4091175) (w 0x1c02741d3851a 0x25ce26f897c809f 0x1324bec2191501 0x4440c1404d833a)) (q (w 0x14ee29d87308307 0x25da398c3691279 0x3b4593493d84b6 0xdee146837a92ef) (w 0x9da40cc2191031 0x91c61e42778432 0x13e18c804e9503 0x18324bbc21912ed)))) (q (q (q (w 0x137c5d5460d8432 0x2bae10d8c3289bf 0xd3257cc2a30751 0x16644bb4aff805a) (w 0x28065008a4892ef 0x2bbe3318aef0cb1 0x183a117c22f0955 0x5a42f544ab935a)) (q (w 0xbf419882b882d3 0x2c061be8bc48573 0x2c2629a853f0421 0x84a590c8d71765) (w 0x182593c0e101be 0x96449f4b478eaa 0x3ac0b246d18da2 0x12e02580c682cb))) (q (q (w 0x1b2623c84c30d91 0x30120b3c19502cd 0x1b925a5c11f0ab2 0x792372c299052a) (w 0xe441ed4b5b838e 0xa9c46943db8862 0x192a078c0f10ef6 0xefc3de83911426)) (q (w 0x284e0e281e491a7 0xc84005800f0525 0xa7c19b4b61856e 0xef219bc2fb05f2) (w 0x108a146c28d051e 0x34a147c56706e6 0x28c0e180ed01ce 0x27c007442383e6)))))))) (q (q (q (q (q (q (q (w 0x2da61bb82f8813f 0x2dbe2188391077d 0x147c28e84f518c9 0x13d6325883106de) (w 0x2262ce80890f79 0x2552257c393095d 0x1a3a418c261020a 0x23451f4b7380e6)) (q (w 0x16341db81de947f 0x168c12d858b0402 0x70c51f88671032 0x4fc2ff81ea83bf) (w 0x28a62768a288bff 0x21825bfc3990761 0x25b6131808b12da 0x2e360aa815904e9))) (q (q (w 0x8ba5cbc2190125 0x8be30882030a42 0x2e6647c8a7d1591 0x16324b6c43912d9) (w 0x22c380c85b0e02 0x4bc5024bab84c6 0x96c550412f973a 0x16340e18a3f095e)) (q (w 0x14040974a0595fa 0x23e43628849153e 0x4be36589ad0d86 0x157c3628a731641) (w 0x2ece01886fa9543 0x2a1c3ad4bb58f52 0x2eee03c8718950f 0x2263de80830111)))) (q (q (q (w 0x1ef6039802d0d21 0x74a5e2c2a70fc5 0x661de83bf0032 0x1cb20e9c0790e45) (w 0x11e426c4bc780f2 0x13b40728499092a 0xbec28f813f0536 0x1ea25f0c2ed0362)) (q (w 0x2ac3b24c058f7a 0x30562808bfc8157 0x234a60bc0790e25 0xbc35548d38586) (w 0x1c6a60ec00d0012 0xcc3d44c2180f2 0x208e04288229847 0xed629083b50949))) (q (q (w 0x30ce19a83310921 0x2c7e10e8b1f029d 0x27da61bcc5f0ed1 0x7f42564c399472) (w 0xf0a0fec8f913fe 0x13fc48348d391a6 0x47c2ac814293ff 0x17d62d085f48287)) (q (w 0x256a5d5c4391755 0xdcc53f495b8546 0x122429288e49877 0x1582244c0ed0546) (w 0x238432a46618cc2 0x2396123872f00de 0x31a61ec2f50795 0x15b41084c4186be))))) (q (q (q (q (w 0x2a3c57e456d8ab6 0x2a3c2c5456d8ada 0x1f2c270856d04b2 0x964212858e8adb) (w 0x1952624c20d0282 0x8442a081d91706 0xa8c4054c518ab6 0x20a43fe83971636)) (q (w 0x20bc52b883b10ca 0x2124271856b0b22 0x15ae270858f0dce 0x20a43da88e514d1) (w 0x214c2b5888113be 0x156c270858f0dce 0x314410482590206 0x20bc2db84a88ad7))) (q (q (w 0xb0429788b30962 0x15ac21283c90796 0x40c2ad84e309c2 0x2ea2254cc5104b2) (w 0xf2c1e68b8306b6 0x22dc2ba852f176e 0x156c62882090952 0x214c4728ab68413)) (q (w 0x7443da8c490dce 0x156c27082090426 0x12a61cf8b648413 0x1f2c104856d1069) (w 0x15ae29783c68413 0xf42104c209102d 0x131c25a456d8712 0x1646123896a8b1f)))) (q (q (q (w 0x8a22dbc10518b5 0x103c2354095812a 0x2eb41d842298882 0x111c1ac846a9167) (w 0xe1c033804686b3 0x110423580c5018e 0xadc15a835916c2 0x19e40ec8a1e808f)) (q (w 0x5e21acc5550056 0x201c5648a650dd6 0x40c0a282591102 0x202410982111006) (w 0x1fcc27381d90ece 0x1554019802b0cf2 0x29a20a2c3590e8a 0x13bc28c43598daa))) (q (q (w 0x109427788569103 0x14bc2a283cb0ce2 0x75434485530ae6 0x1a3c33983fd06f2) (w 0x2c740378a490d56 0x2104019814900a2 0x8e2472c25904fe 0x15cc03380690a56)) (q (w 0x1c9c2a9814900fe 0x21f4391872903aa 0x1ccc38b80330b26 0xa0413f88e50e4a) (w 0x154c1e6423984b2 0xa541428593089a 0x5740da831d052e 0x314060836300a6)))))) (q (q (q (q (q (w 0x964472806f0162 0x297a226c02b005e 0x8e406280c113a2 0x1134008807100ce) (w 0x8e6015802f04b2 0xac11c8b1d0e65 0x12d401381288473 0x18042c1444d896e)) (q (w 0x14ae123840903ca 0x23722c1c8db1411 0x2a1246dc0eb054a 0x14d421b48dd8336) (w 0x38c2a1496b8a52 0xb641e34a5f81c2 0x2b261518afa950b 0x2a1258dc63d1092))) (q (q (w 0x13fc19c4a858886 0x99449f43398582 0x2d4e2218b529753 0xf325d6c1b11575) (w 0x14f425f4c518ab6 0x2e965d2895498b7 0x15aa632c23b1531 0xf942274c718a52)) (q (w 0x1ba21f2c3c9079a 0x14044d386e718ae 0x113e2778475140e 0x6fa44ac26f1129) (w 0xec20afc15902be 0x78a4d3cb610826 0x2ccc1df41e3848a 0x25cc2f583d70c8e)))) (q (q (q (w 0x281c3f48507031e 0x219c42685890b1a 0xedc10043bf89e6 0x191c2f681c91202) (w 0x192c2fc893f10b2 0xefc21a83d5148a 0x1b0c43386cf131e 0xcbe279832f0ac6)) (q (w 0x4dc19381710b85 0x102c26e43278a3e 0xc9e19381ad0b86 0xf1a1dfc3f30619) (w 0x2f821ebc295052e 0x82c3144b3386ee 0x287a105c1d10aaa 0x10bc49a4c578aaa))) (q (q (w 0x31d612386d898e7 0x1d1463988050972 0x1c9452b880718ae 0x964093879300a2) (w 0x1554108821312d2 0x2b42639c20b0f56 0x3b412381e90c02 0x295c23488070f26)) (q (w 0x14c40e0820b0f56 0x27fc25f4ad198e6 0x10bc01480211586 0x1e4c12c855506e6) (w 0x1d1426387f30992 0x27fe093820d04de 0x14c44ff8acd1009 0x1c940288c730a7e))))) (q (q (q (q (w 0xd7425d49ff95a2 0x14fc2aa89ff1536 0x144093820d18e6 0x2b121aecad10e4a) (w 0x211c401453f8806 0x211e3b684250872 0x27fe60d85931009 0x244c01480510e49)) (q (w 0x27fc5618593100a 0x151437f85710fe6 0x1bac4038853135a 0x1eac503844f0dce) (w 0x2acc40487930416 0x15541ae8145108e 0x83400f8678828b 0x155450f826f03b2))) (q (q (w 0xa020a2c1450e8a 0x10c441c420b8c2a 0xac372435d8722 0x2ebc0f546e589ce) (w 0xfbc2768b950a7a 0xad42a585810afe 0x12242908af8908f 0x37c07184ba8913)) (q (w 0x27fe3b8855705ba 0x54a54dc4110641 0xb4c2da86331202 0x29142418a3485a7) (w 0xb4c57b82050276 0x1b0c4c785e510a6 0x1d8c2b086cf0d8a 0xaac15482ed0f02)))) (q (q (q (w 0x2b1c595821d0006 0x11d408684a70a1a 0x2e740b781368557 0x212436785e501d2) (w 0x23e415541378d8a 0x8742b086c3026e 0x37c0d34137821a 0xacc27e41a781c6)) (q (w 0x133c3bc42ab8926 0x37c4458a108567 0xcc0c042d382ba 0x60607180df0012) (w 0x7ba319c4171535 0x15dc21e41ef8656 0x69e16e81a6887b 0xf322bbc0030ed9))) (q (q (w 0xe5c2ad89570cee 0x222e20b8bf68cef 0x116c597829d0759 0x1d8c2f685ef07e2) (w 0xe3c1d343f18f02 0x31c1af83c89537 0x1fa563c2590896 0xc8422480c5013a)) (q (w 0xe8c0ee800d158e 0x23cc2e14ac784b2 0x1e043b18521071a 0x79c11181710f3e) (w 0x1b3c2d881c31532 0x1b0c47c86c5111a 0x6c45ea4ad18aca 0x2b1c1918ad095ef))))))) (q (q (q (w 0x2400686890e6e 0x3154059807e958f 0xf241af805305d6 0x3422280c7018a) (w 0x17a2568c15d0012 0x4f406385dd084a 0x43413f81a900ba 0x2cac11d859e9657)) (q (w 0x34004802f0cae 0x31422580529657 0x31ce0ae80090182 0x2c413f8239037d) (w 0xff40538b2b18e6 0x2b443ba8ac700fe 0x12740ae815704b2 0x34344873703ba))) (w 0x11cc3a30012 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,1035947774888738918),(5,119860593524871),(7,119860593524883),(8,85771705958428),(12,56826647007791321735487001621160362056),(13,195719848296484),(18,1153018273308360861),(27,15099961385),(28,386578382959305066761281567925472439017489),(29,9076843046387410387110),(30,8117490733720444027025),(32,1153014424212332701),(33,180324806459409),(34,15089787958356128948230),(35,567044548187584256262356091039),(37,999912929481711761),(38,609136323133382041685091147919),(39,999912927401312391),(40,10537189460),(45,12282282143),(47,202316515500080),(50,1477232909882040388),(53,981897982156111924),(54,116010960257179),(58,210013029785671),(68,983027757818548728225922801668),(71,1153022121263513757),(73,11274756136),(74,126032804361338648038465565),(75,123709756727494),(79,75566055071188231870718099),(81,1491011),(82,1720563079983022159),(85,4464530930843183751197),(87,1008911332173152286),(90,1013431975909367965),(105,231979223440663917566649083371293077455485437705601028),(106,486435494503555101),(107,1108009217820975187),(108,15906611372),(109,202317387661359),(120,107605761594955099930009605),(121,10773348923201055662084),(122,981897982156013608),(123,761166616981053492),(124,77380439965325850861543593),(126,98967590600869),(127,9261364528668149719208),(128,70126110063690805182537894),(131,180326282944585),(138,886453927976544622506294968343),(139,10847144907794660253702),(140,1657384041869451309),(141,23019184222),(144,8560329705974398263431),(145,1116992775226073129),(146,127005875339426),(148,819750800968704134),(149,1035923583082487942),(151,1697916440059617321),(155,4077167935360599316715027565043753),(156,4021795574920931483652),(160,122060220588198),(161,1040435979809628329),(162,136903426236500),(163,92915846799445),(165,12544542660627505233960),(166,732948758531378035581132259332),(167,13208364209364596613161),(168,77379738718807581713547292),(169,1769972931565568044),(173,544966344928829469),(175,102816216842384),(176,66524144902173),(178,6004321182253668927822846178148357),(179,860289795288826018),(180,1783520567308533806),(188,210012559884319),(189,604186074244249544311061151885),(190,604184865318429929681886445733),(191,495447640956542993),(192,1121523315170943139),(193,108210298300736562694332463),(196,11437233557518980341775),(198,1387175209375014948),(200,32040297805993102333558828),(201,55531645943868),(208,8191282197671789592710),(211,1071983719337238691),(230,436900846740611145),(231,981897982156275784),(233,117111410720796),(234,436896998315597879),(235,77682560532580239504883874),(237,10920927385988301717545),(239,37728467773406044511877833267575299326162176720900),(240,968384433085546643),(241,11363446580124630491177),(246,208912914022429),(247,1477231810236194886),(250,1108013067185963143),(252,1035923583082487951),(253,999899734738272415),(254,124825649622825273462874167),(260,7181353014),(261,1153025969889755293),(262,12752183462),(263,1540282755714834502),(266,135252682399925),(272,544988887400448032),(274,1720431689148645415),(276,1013430326977495199),(278,981888634763567250),(279,255041944812161356952164941846),(282,9076897086833086128283),(283,53332153114694),(284,27085109715258216341196786637937745950),(293,12282257438),(295,1153010575720292497),(309,105014904504479),(313,122058073039007),(315,11437445230550093045801),(316,113260906135695),(317,9150404802561591402581),(321,1117015865642418352),(324,67),(325,30225949719762040749342724),(326,188022797295683),(327,4464548966683512340512),(328,216060880781411),(329,108312768168070),(330,109412279795846),(331,116009349562502),(332,15234908294),(341,604184865318429932431806398628),(342,11953940561512800755716),(343,11953940565911115702276),(345,1121524411662622820),(348,116562259927237),(349,125358017413317),(350,24025817155),(351,70126110207823587592184006),(357,215426352508435134311181918215),(358,13208332681418627137543),(361,1121523316177526881),(362,9187527986387922763828),(363,12027736550504854511622),(370,122060220784775),(372,1071983720276877513),(373,1035941177416278150),(376,12101555047048946434116),(377,3394583759516248621124),(378,135254091743415),(385,1116992766971650089),(386,117111478616104),(387,8486470663837037428870),(388,123151745187868),(389,61151302968112410296877011224295252009),(390,15053020595190753755202),(392,112710814679174),(394,1878054926522138643),(395,113810326306950),(397,11437373172956122243091),(398,120407396073606),(399,100616656674918),(400,119860593524899),(403,2256054939517047290581659141443461270534648353613335044134),(407,2454441465010640321682558985633847),(411,446468079719961639672241948653068447006724),(412,5030646718633210493919930423828551),(420,202317387915335),(422,123155839500384),(423,1022653928924204386568060395590),(424,227054990254153),(426,140752589652175),(428,27649679420),(430,1540287703517159497),(445,17614360255194815450199064448174727207),(458,1153018272503029917),(461,75566940623001156706558099),(464,2793593),(471,193520556302353),(474,13208364209366274596947),(479,123314344747336098625716290),(480,454914145604223049),(484,14899929286),(487,927845989125062799),(491,9076798001590748463238),(492,1585320401323090000),(493,1891562427138105370),(497,127008023060627),(498,9076807008792956420254),(499,8265105224756295360654),(500,14161526967),(504,479174068120775166936498999124294438862892),(507,122058542669971),(509,3800484173536549052457),(526,123160135106716),(527,1008927827197337804),(529,3456759799952352037430425803351889702669139972),(539,9003056068993060798660),(542,2150173131189928875084353894891550),(550,609138438975003871658447847592),(551,56631627595817),(563,1842008532686258180),(564,136905574113449),(571,103915996954786),(574,1031427681043259561),(575,544988887534608416),(580,102762421292392473438887977),(581,981897982155915292),(582,1153056756819443887),(583,1481734860644696132),(586,1062977070777794724),(587,1112516666678870180),(589,28317776298905680239081928889019472716925268705284),(592,3210116305583805448223),(593,210013029638203),(596,9076834035888882778259),(597,3023159),(599,1540282755446136851),(604,15100870713),(606,208913987936333),(616,968378385771675814),(622,32038784983802034472189980),(623,841832173078940899014577987590),(626,74357498236005667501957255),(627,127005875314835),(628,105011481395256),(629,544969643463712790),(634,8032745358954830512807285652668457),(635,1603336999258398793),(636,105015642783906),(638,15906472108),(647,16040902862),(648,16040706222),(659,3468402264857574449207),(661,3984879556679472398365),(669,210023566729310),(671,486442091439063069),(692,1585320401323089993),(693,1108020213407473862),(694,1108007568553853011),(695,1153058410315161769),(698,17181909224),(699,116559172280407),(700,16846110906),(705,25692699203085725853958173),(706,15384998919429366890541),(711,75264709141078651300290758),(712,3579091739245717749789),(715,1751936540138848260),(716,3481897),(717,1769950938648330244),(718,1787965337157812228),(719,414377898989256757),(720,1751958533056086060),(721,1823994134176776196),(722,3121273),(723,1603340847750471748),(724,27985281116),(725,140754200338601),(726,24764162104),(727,3514653),(728,3547445),(729,3578920582118912606239),(730,32039670540121858879045636),(731,2150098843603716459575852614696964),(732,3547409),(734,3252503),(735,12752183335),(736,3350807),(737,262470492037476332793191841836),(738,1585320401322614801),(740,3318049),(741,3350817),(742,136904701305001),(743,3252517),(745,274855635860932423614562992156),(747,3252519),(748,55531511914578),(749,3350823),(752,1661859052046852134),(753,12752126013),(754,3547433),(755,128452426897000134244352014),(756,27716804702),(757,1783483730447679532),(758,1819512527466643500),(759,1842030525603495980),(760,14352044320389790793794),(761,14499618272979467206722),(762,1373656164356964396),(764,14942340130748496445506),(765,14647120165776485146642),(767,2213861519564558639140),(768,3121461),(770,30528513261097222461005853),(771,1121523314164293729),(772,3383607),(774,3800452651637692342313),(776,215426352397754669868924583958),(777,3579091739247865643088),(778,103915527094429),(779,544988886124978205),(780,115461603283169070765817908),(781,15385007946422381330458),(782,10847144917140509089798),(783,454916894383292489),(784,1724939137335214118),(786,1153022121733275805),(787,8121016414),(788,12147802196),(790,3252549),(791,1153024869572796561),(792,1153024870982107281),(793,1013431426018992285),(794,3252551),(795,24763998268),(799,463910898491588625),(800,17181409343),(801,981901280825409620),(803,218259904036963),(804,224307217989731),(805,14610298737421724516418),(806,9187550532977523703905),(807,1031445275242807497),(808,229254751731762),(810,9798991979),(811,92368775725096),(813,17180385341),(814,55531511914564),(815,12581165902558765948969),(816,25569468472),(818,1153058405146722376),(820,6247586343999069434111790217076786),(821,188573157204038),(822,89464237146016167670128678),(823,262473513614020486333089488900),(824,125354124558436),(825,109960961769544),(827,8486470664937690030214),(828,116558031536212),(833,3514721),(834,1108016912255041711),(836,117657543163990),(837,100065357119542),(838,126453636186214),(839,123155101302880),(840,98965845491764),(842,486428896494166033),(843,454910296508039204),(844,66526627987512),(847,1720510309868126302),(849,136904768676053),(850,16040648878),(851,197367706492998),(852,1878054926790860850),(853,80274013601808),(857,7822131141762257444917),(858,75566940623001156505231541),(861,227055728476210),(862,51177427936563469323099978280974131206),(863,13134568224770857803817),(864,51177427936563469323099978281175269380),(867,202324166148144),(868,1040457422299799716),(872,520002635807234388968430633480711903191046),(873,1117012568181407864),(875,73752924623199418436657316),(876,454896551471783977),(881,136901949841586),(882,1044962119425269922),(888,711654512695975969),(890,1121520016703504543),(891,75264155684704446714396840),(895,136904567234743),(896,3468379733113595944982),(903,73752740119739232385859780),(906,1585320400853245984),(911,118211795796151),(912,544983387359059999),(920,5839118409),(922,968374537145360519),(927,127008492937378),(928,86871217586206),(936,135252212596908),(938,102266460979345),(940,229254953082957),(942,118210789040294),(943,11437526309087281061919),(944,544968544019210293),(946,66524480462901),(947,1121522765482492051),(949,3800466176182281904190),(951,544991083940454441),(953,13209409044479287418887),(955,227056332455986),(957,11363649243757330972677),(959,1607840598013395017),(961,111224975870714369035075623),(962,210010882039847),(967,117109263745064),(975,186923486978130),(979,8486403092793753395252),(987,262474119626695511910847709250),(989,140754200355045),(990,117111478714420),(998,1153024870042583199),(1001,126455917699124),(1003,1387163115082653732),(1005,544994933439070225),(1007,1153021021282099345),(1008,16040706225),(1009,180326417113156),(1010,12618036870511105581135),(1011,229254349103172),(1012,210013029621815),(1013,126033652911564389611773957),(1014,2150190453584585897409895756611588),(1016,136905640886455),(1023,8043748802220925706402),(1030,140750106321055),(1036,51509734935509093791522631834990166022),(1041,14647106643980540108804),(1045,56631359103061),(1048,11437233557519181668393),(1051,14610298739071461736514),(1052,12618036868861838114889),(1053,136905574113481),(1054,210013029589023),(1055,1540282755446382614),(1056,104466222489745),(1057,9187509969790390550692),(1058,454914145604149284),(1059,940927525594567498354336923701),(1060,3416421),(1061,53329870970909),(1062,3383639),(1063,136905708437729),(1064,210013230915615),(1065,3416445),(1066,3121505),(1067,486442092378947664),(1068,25636429886),(1069,23019110462),(1070,3984951634066867372105),(1071,11437260579666835972118),(1072,93694961032856553415680031),(1073,186923151450197),(1074,8597223188074167984306),(1075,3383679),(1076,3137917),(1077,423385098378190877),(1078,463918594066268191),(1079,123709488226505),(1080,3121521),(1081,60480388038736),(1082,1612349146651205702),(1083,544987235716882463),(1084,66526762221624),(1085,31133049957871486172020743),(1086,102266461036706),(1087,3137889),(1088,202317522313264),(1089,3800421139085892304918),(1090,140754200109225),(1091,1121523865865715808),(1092,13135613059885548773412),(1093,1013431975708008605),(1094,3416405),(1095,4058770132809982533705),(1096,73753182891143743537709225),(1097,92364614303784),(1098,118209782366367),(1099,127008023134409),(1100,3449173),(1101,1108009217821393055),(1102,9003024534998502449353),(1103,122060220735623),(1104,56631627317286),(1105,846773498512949407),(1106,5637570588),(1107,262470492295739760873408970758),(1108,1040435979809603750),(1109,109956800512052),(1110,210563859578960),(1111,3023207),(1112,127005875388551),(1113,604184865318402917431044898984),(1114,136347495596084),(1115,140754200461527),(1116,9445831954007585374280),(1117,46733271130141),(1118,140754200461495),(1119,544991086423744585),(1120,1121531563521679529),(1121,968384434159239314),(1122,135256373649606),(1123,11437256077716543168550),(1124,544966344928829476),(1125,104465886945415),(1126,100616656642183),(1127,66524144902180),(1128,1387141124581662756),(1129,59157582658987022389330030969271533572),(1130,33551491928950896100589612),(1131,3416373),(1132,136349240836216),(1133,210474592351293612112073793541),(1134,17181302951),(1135,135252212621487),(1136,14429905031),(1137,56631359103049),(1138,56825749228523301869445175),(1139,968389382095954055),(1140,104465886994601),(1141,15643221817860978671645),(1142,3514709),(1143,135254360244403),(1144,3449209),(1145,1612345298024652847),(1146,231979223440635332518559161459754436254229501485137926),(1147,123709488152735),(1148,3383655),(1149,136904701550793),(1150,14161469606),(1151,104464276152462),(1152,1860040527677186103),(1153,126457663258823),(1154,60479448416304),(1155,495447641426477104),(1156,60479918030896),(1157,118209782366374),(1158,14429741110),(1159,8120926268),(1160,20737392700),(1161,208913719271453),(1162,136905708339413),(1163,59380540620860),(1164,135254830145749),(1165,25703448636),(1166,11811676221),(1167,1612345298225913897),(1168,15053020599039849799746),(1169,3578920581019199635485),(1170,1477288985042165830),(1171,1098995421161226333),(1172,3449175),(1173,47834460512287),(1174,463922444504809542),(1175,3449161),(1176,3579091732649990455328),(1177,3579082725450735730720),(1178,436900845062627357),(1179,3468267139824309649446),(1180,231452566954054),(1181,8264843973090645549116),(1182,495449840583925815),(1183,25636093999),(1184,8783305930102883478211016738144309),(1185,32643948860874751408914468),(1186,486442092378849357),(1187,27985150012),(1188,23690182716),(1189,436899746759016480),(1190,11363464596172743024676),(1191,1103508366972870824),(1192,886458763938100011655152197670),(1193,2793801),(1194,11437260579666835972134),(1195,122060220833975),(1196,12581134368566422183977),(1197,1878056576460955721),(1198,436899746758975519),(1199,1153024870243909791),(1200,1531277205324840989),(1201,3468240117676453969951),(1202,3578920582118711279647),(1203,125356540272694),(1204,127005875388585),(1205,1112516666678935748),(1206,3210048751589394915359),(1207,3514697),(1208,210031417851951),(1209,4021795574920528740398),(1210,8523364145387318870070),(1211,15680196388943766659113),(1212,12544240884268099321929),(1213,140754200354985),(1214,11474338740137988890665),(1215,1013431426018943123),(1216,9076870068535266394247),(1217,136904701649065),(1218,8412616116498780954676),(1219,8412616117598292582454),(1220,229253879316557),(1221,73753035317191154599559368),(1222,136904701649109),(1223,3547447),(1224,125356406054964),(1225,13208364209366475923529),(1226,210019338813550),(1227,180326417113158),(1228,9003042535651304448173),(1229,382836758209249309),(1230,136904701649097),(1231,56631157776457),(1232,50583239802940),(1233,59379802611794),(1234,3457018417708290717260125234832200190864277510),(1235,604183958476455246671172452557),(1236,25502195804),(1237,1711491568357990481),(1238,3481969),(1239,4058720595962860273696),(1240,12101519022650443767878),(1241,9076834030390989095046),(1242,140754200207543),(1243,3481929),(1244,135254830178519),(1245,109960827248721),(1246,12751183921),(1247,1026940575633997924),(1248,6715317457704702353462),(1249,11437233557519181594646),(1250,900818888030822452),(1251,1540278906014556182),(1252,27985223772),(1253,1116994974048518160),(1254,135254360342623),(1255,12818784350),(1256,103915929854108),(1257,963862685744357416),(1258,66527098011733),(1259,28723347516),(1260,25501802541),(1261,3481957),(1262,1855527031841275972),(1263,136905708339381),(1264,122056462196878),(1265,9187586561771118952500),(1266,59379936518185),(1267,1013430876867526815),(1268,1013430876867518663),(1269,9003056068993060470893),(1270,186923151482965),(1271,1932097572630618185),(1272,1855538575572377641),(1273,47834460553245),(1274,47834460495901),(1275,12618036865013211799574),(1276,127008962437289),(1277,463918595878543422),(1278,74357129206533206764601396),(1279,1044962120633180246),(1280,9187491958685784670262),(1281,186922815889437),(1282,4259907890711128915433778833520477408720232489),(1283,25636429918),(1284,186922681647133),(1285,3137895),(1286,140754200477909),(1287,136905708282069),(1288,1121523316177813670),(1289,1387141674538827829),(1290,136905574064343),(1291,136904298913973),(1292,3121509),(1293,136905708314793),(1294,9076811512392852299974),(1295,135252212596895),(1296,1040455223679312073),(1297,135254360244371),(1298,118210789040275),(1299,15348145979623324852294),(1300,9003042556540749717573),(1301,46734747598877),(1302,71946615370702779837221963597854515206),(1303,32644797613768524266119209),(1304,56631627333680),(1305,127008023158985),(1306,208914457780309),(1307,436895897260122141),(1308,11437355158557612761110),(1309,56631627218982),(1310,9445759841431925784592),(1311,93694961005834405560000519),(1312,262474421378404452066816032809),(1313,47834058006576),(1314,262470492037476332793527459884),(1315,210012559826975),(1316,16712007905),(1317,274854728576330451827911147564),(1318,1477236208819576902),(1319,262471398990104467996261335084),(1320,12282282047),(1321,68010305438936717872816274),(1322,140754199961781),(1323,16711999717),(1324,1153045214430601417),(1325,3984942626867612516412),(1326,3449189),(1327,1126035163149123747),(1328,196819494412358),(1329,6510272597),(1330,3481959),(1331,9076870067985174544455),(1332,25502195772),(1333,3457034751261902909926971083959559114750836742),(1334,11437373169657520111635),(1335,29319919527918515347759121),(1336,136352931708944),(1337,92367097372725),(1338,11342733384),(1339,25637150814),(1340,210013029621791),(1341,12281438247),(1342,135252212596775),(1343,24696938576),(1344,229253879078941),(1345,210563725131824),(1346,9076811512392852299977),(1347,134153036390452),(1348,15385395264237142163511),(1349,3088727),(1350,66526158225437),(1351,3137657),(1352,7932996253789706584092),(1353,8120942654),(1354,963849490866249769),(1355,1153045213558063263),(1356,1387175209710575669),(1357,186923151433747),(1358,127006345191605),(1359,202317388111920),(1360,6198651003701727502377),(1361,463918595274309649),(1362,208913383727149),(1363,136349240926328),(1364,999903582626308255),(1365,1612380483202375750),(1366,92369513922600),(1367,544988886124961809),(1368,104464276111455),(1369,126458065182804),(1370,945817322658087977592191025183),(1371,25502244924),(1372,66526158168093),(1373,544966344458969124),(1374,135252212498579),(1375,12684566620),(1376,208919893549085),(1377,954842291477291049),(1378,59379802570800),(1380,13134568225872584286281),(1381,495443793135665183),(1382,136905574064311),(1383,136904298651829),(1384,569520428081683068626469675167),(1385,12752224305),(1386,900799095143538729),(1387,1026899886588960809),(1388,3449191),(1389,14429905059),(1390,17181368495),(1391,229254953181269),(1392,604186074354943536044875022504),(1393,118211393142943),(1394,208913383776285),(1395,25635987503),(1396,210013633568799),(1397,51510039270698930917248289199731695669),(1398,195720251220004),(1399,103064726466712383846277158),(1400,25502244956),(1401,1878056576125411405),(1402,117658348167263),(1403,10921017483819506540561),(1404,1531279404348096585),(1405,1603340847884836932),(1406,25636462686),(1407,123158792478816),(1408,1013430876330598559),(1409,208914457436205),(1410,208913987674157),(1411,1477234009393668166),(1412,15235268791),(1413,66525822787652),(1414,12986944728737324982289),(1415,118210252169397),(1416,544979540276461624),(1417,135802303979684),(1418,14430027871),(1419,135254830145715),(1420,14429184071),(1421,12138444045892268499017),(1422,136349979033720),(1423,4464607518426269147177),(1424,15385071001762617794601),(1425,981902380337037398),(1426,186923084324932),(1427,16510279843),(1428,1715930838434857028),(1429,31572471326365907057900135892010852405),(1430,66526292402207),(1431,14942340134597927993410),(1432,14610298741271156064322),(1433,500950148459655934462180834256782610472977),(1434,1108012516356276359),(1435,134152566628380),(1436,609136625549358428175966994566),(1437,3579091739247865643040),(1438,126454441304094),(1439,14056914439506230026281),(1440,118211661283462),(1441,495449291633688608),(1442,454916894383218724),(1443,7674683293264038183052),(1444,12027664488512367419431),(1445,574474002033391393988452622470),(1446,197379518496871),(1447,544988887534764064),(1448,1585320401457348681),(1449,1153045214095073481),(1450,1153045213558153375),(1451,59380540866640),(1452,8302021208909202718854),(1453,1387141674337476627),(1454,1035941177416278159),(1455,110512194166824),(1456,1031444175731146949),(1457,1657384043010195473),(1458,9076834035888882860232),(1459,1612345298024783945),(1460,180324806475793),(1461,3984951630217435586589),(1462,206724830396456),(1463,188022595969046),(1464,1540340480276619286),(1465,123159597596768),(1466,1585320401322639391),(1467,25703522396),(1468,6715371495402135420959),(1469,136904567349449),(1470,13208868674098198011942),(1471,1098999270056042692),(1472,3375225),(1473,1108003719927357575),(1474,14899929223),(1475,1121526065091354820),(1476,135254360367302),(1477,1121527164602982497),(1478,105015575683230),(1479,25636356175),(1480,59380540883024),(1481,1098999269787607236),(1482,9003042553245503996105),(1483,92362802389045),(1484,1022612828139940435103916417097),(1485,1531279404817883209),(1486,1603340847884836900),(1487,66527835963448),(1488,186923352809557),(1489,1603338098971156521),(1490,13909124285543915888678),(1491,136904298971356),(1492,25635971103),(1493,47832514355231),(1494,544966343989166097),(1495,9003074083391570214949),(1496,202315508604967),(1497,110512998613008),(1498,98960878764048),(1499,8597151127729539006632),(1500,13909331475865853665321),(1501,117109262975004),(1502,123709958094929),(1503,1013430876867518665),(1504,103910761865254),(1505,207262841356356),(1506,1477236209624883205),(1507,126458132217884),(1508,140754200338633),(1509,206716306645045),(1510,6288235297788053273067978110517266),(1511,127008023134406),(1512,1585320401457291337),(1513,544987235649757215),(1514,10921017483819506597929),(1515,1040455223410442399),(1516,797203661410721833),(1517,135254360342735),(1518,12101555048698482335814),(1519,463926290647785513),(1520,4103783616181501415114185394263097689241886737),(1521,495452590369857609),(1522,17180385329),(1523,8560104498502420471974),(1524,1387139475112869917),(1525,1878054926186635317),(1526,136904097587413),(1527,1013428127148531847),(1528,3579091735398031024157),(1529,140754200223925),(1530,1387141674337493045),(1531,1013431976714674377),(1532,1387175209375014941),(1533,463901551636160559),(1534,210014103625815),(1535,136904298799273),(1536,136904298799161),(1537,136904298971344),(1538,117110068543540),(1539,1035941177416278183),(1540,15101141049),(1541,210014103674967),(1542,262472003526792244406432153644),(1543,1121524411662123108),(1544,1121530463203934262),(1545,12617996332616565121031),(1546,210013633863767),(1547,117108591804444),(1548,8412679160296561352741),(1549,1657385142522028080),(1550,11342733328),(1551,1008926177124515936),(1552,117110068379676),(1553,98967388487732),(1554,206716306628649),(1555,1072180899670762126292667383830),(1556,122060220809399),(1557,122060220588179),(1558,11363649243757330972713),(1559,2150173130585465956269840052797468),(1560,8191322755910046335110),(1561,9003056068993060839629),(1562,25300926543),(1563,13208769566318623760471),(1564,6937351638406278138102785524555798),(1565,202317320953929),(1566,1108007568553787575),(1567,130307229204685),(1568,999912930085945503),(1569,3726679198787327926313),(1570,9076870067985173766183),(1571,544991086759288905),(1572,1720493267437797486),(1573,12101528030949210136644),(1574,210013633912911),(1575,30528956037008634526957641),(1576,118211594469559),(1577,73752887702699021317013704),(1578,1013431976714641553),(1579,136901480038559),(1580,10920756249202126086185),(1581,9076870067984168173734),(1582,208914457813083),(1583,1612345298226176073),(1584,208914457518133),(1585,63140520562491190380812954459311554604),(1586,1387212597199560757),(1587,2150158270771006118243477641109550),(1588,202317522141229),(1589,1711570175923159117),(1590,25300942925),(1591,229254013558861),(1592,134705074331846),(1594,454894352247103517)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15cc2a28a310ce1 0x2b1e004800d0aa6 0x25bc4d6878305f1 0x23642af86cd0d96) (w 0x6a40a48375158e 0x1274568827f0eea 0x2401986730746 0xa8c3384783801a)) (q (w 0x15cc17984cf15a3 0x154c1e5852f07fa 0x1dd41ba8b110f0e 0xf2416082eb13d2) (w 0x2cc0588783017e 0x240198673093a 0x2c600683a300fe 0x196443382250d75))) (q (q (w 0x16ec048838f074e 0x167c122823f02a6 0x44408981c307fa 0x22dc29786f48123) (w 0x2443ba85930167 0x3434487370f02 0xd7c06140918012 0xfc205fc3c90342)) (q (w 0x11143ba83750fd2 0x79c0b880bf084a 0x223443386831532 0x1b1436186cd0b62) (w 0x24446c85650d9e 0x19cc08881c30162 0x1aac39b86890066 0x1d5c0ee800d0012)))) (q (q (q (w 0x24402b8c1c8123 0x9dc10089550eae 0xbea048c1c30472 0xddc15184ef1636) (w 0x2400688430ce2 0x2392058c0df01ba 0x5242ba8ac704fa 0xbc35580b10352)) (q (w 0x1e1c019867300fe 0x24006821b172e 0x2312061c3a303ba 0x52417c85730582) (w 0xddc2b287870aa6 0x3400480330ce6 0x159405887868227 0x2401986730226))) (q (q (w 0x4f2058cc1d001a 0x247442c41138352 0x195c086811303ca 0x26dc36186ef0162) (w 0x18244c788d70b32 0x30c048860b0c1e 0x2400686890386 0x2c618082ea8123)) (q (w 0x24545f683cd0896 0x42061c3970aa6 0x3403c811397d2 0x1b3c2d881c30012) (w 0x30c46c81a18aca 0x86c004800d093a 0x24433c80c311b2 0x1274004800d0d12))))) (q (q (q (q (w 0x91c00840918e6e 0x3402881128187 0x180448941138012 0x441d181c30226) (w 0x896006800900f2 0x52430482770cad 0xa0414385fd04b2 0x164c52482570226)) (q (w 0x1e1c03c82250eea 0x2400681570342 0xe8c0e181dd02c6 0x30dc1bb86a68293) (w 0x19cc16484cf0ce2 0x1dd20d0c00d0012 0x1aac0d08a4911c6 0x1e1c0198673005e))) (q (q (w 0x340a4821b172e 0x125a0a4c0910012 0x151426685730556 0x25f416487790ed2) (w 0x3740ab82030c22 0x4341c581c301c6 0x292441587748343 0x2cac12c8aee844b)) (q (w 0x236c2ce8837074e 0x21ec3c08763006a 0x214086838b0386 0x5243b686570342) (w 0x2433982c90e6e 0x19c211cc091001a 0x8e4266827d87f6 0x240068657044a)))) (q (q (q (w 0x89604881490eda 0x51a11cc2ed14e9 0x2e5c11242ab8f02 0x5243b680910556) (w 0x5243b680030f0e 0x2e5c0d040918122 0xaac004800d0cae 0xdcc4ae41498116)) (q (w 0x8e433981a187fa 0x1aaa112c00d0012 0x24006802f0086 0xa8c564869b12de) (w 0x164c2b7867109de 0x8e433982250eea 0x2440a486890aa6 0x1dd2112c009001a))) (q (q (w 0xaae45b859312ca 0x434155854504f9 0x1a241128657172e 0x70c004800d0292) (w 0x1bbc52341498122 0x9dc155898f0ee2 0x3432b8b97021a 0x151c13181c30012)) (q (w 0x9f60288716844b 0x242c987751096 0x19c433583c28557 0x133c04584390592) (w 0xaac45b85750ee2 0x151c11282390ce6 0x2400681490cf2 0xcc3ab41498122)))))) (q (q (q (q (q (w 0xaae4338ae8844b 0x24410d85650d86 0x24006814911b2 0x5262098a588123) (w 0x345bd8bdf0ce1 0x15543a842f38012 0x1a2c1f8c0e102ae 0x24221fdc00d0012)) (q (w 0x2c9c34544978352 0x8922b7c00d0012 0x10e41254225889e 0x1a2c56d8771044a) (w 0x1262112c009001a 0x1de415a8b9501b2 0x15bc2948537044a 0x19e407180dd02ae))) (q (q (w 0x1a2c56d87710006 0x2400683fb11b2 0x219c528885881b3 0x92e0bc8740844b) (w 0x24006825904de 0x1b0c433820d0adf 0x1dc41fd88d90abe 0x34048868b15b6)) (q (w 0x2bda048c0df0012 0x158435586cf0bca 0xcc60480310cae 0xc3448adb0d16) (w 0x24006807b0eda 0xeb409b86708b33 0xcc54386570a9a 0x243c362823b111a)))) (q (q (q (w 0x16643ba83fd0abe 0xc3448adb0d16 0x34004807b0eda 0x153454341378eb6) (w 0x311c48787790476 0x2d922ccc75b07fa 0x282456083891626 0x16643ba80770022)) (q (w 0x157c362888d10a6 0x1a2424e81370ce6 0x37403d876d0006 0x4de00680090eb6) (w 0x27cc3b845998122 0x1db459b859317e6 0x1524543823b00f6 0x2443ad85990f0e))) (q (q (w 0x13f418985788c1f 0x1de42a9849914be 0x2e6c344829b0712 0x226443183ad074e) (w 0x340ab8ac10db6 0x58c07180dd0012 0x2a1c3b684090a92 0x1e1c2a4807b166e)) (q (w 0x1846048875b0b32 0x24345bd891f0ce1 0x23e44338c0b0d12 0x195c2808ac10daa) (w 0x1dd430887690472 0x152459b8a870c1e 0x1ec3b685990f0e 0x2400680910eb6))))) (q (q (q (q (w 0x16244348ac08123 0x15243b68b37150e 0x1422ccc75b00f6 0x9fc3b882570fca) (w 0x1ab428e81a905e6 0x18342f482590236 0xdac2cc81dd01b2 0x340ab82390cae)) (q (w 0x142c3b481630012 0x162212bc091085a 0xbce2b086c310ce 0x142c06c85998436) (w 0x236409b8091085a 0x1da4004800d04ae 0x1b0c4338c4c84af 0x2e42307c0910abe))) (q (q (w 0x1514267849309da 0x53c43a87570ef2 0x1622249c0e301ba 0xfec2498a650dd6) (w 0x142c216860f0f0e 0x24412b8367058a 0x29943758a0684af 0x21d415987568927)) (q (w 0xf2434442b3829e 0x240068425086a 0x292424982b28c1f 0xbac307850b058a) (w 0x1274004833f05da 0xfec04882570eea 0x15245e08a868567 0x13bc0868a2f0eb6)))) (q (q (q (w 0x2f2432b84b90ce2 0xfec15987690472 0x1dd4004800d0b26 0xd1c2c4423984ae) (w 0x1d5a12bc50b029e 0x23e4433825714ea 0x4dc06c8bcb0d86 0x8e446c87690122)) (q (w 0x162206cc009001a 0xace21a8257951e 0x2b6c345860f0b31 0x142c09b82b30d12) (w 0x236406c82ed05d6 0x1274004800d0472 0x1342048c091067e 0x1a3206cc0df01c2))) (q (q (w 0x38400688a911c6 0x3643b880df0012 0x1d0421789ce81b3 0x3400480d904de) (w 0x3641f8878681b3 0x366004800d0d16 0xb4c09bc0910d19 0x31d211cc009001a)) (q (w 0x1e43488011172e 0x34004865700f6 0xb161fe8c4e8567 0x60433882b30eda) (w 0xdcc004800d05a6 0x364048877d0766 0x116c201827c8303 0xc2af86cd0d06))))))) (q (q (q (q (q (q (w 0x24006818111b2 0x2ac008418186e6 0x116c03d869100a2 0x157c23f86cd0d06) (w 0x3433c80d906e6 0x249424c40ab8012 0xff422d427d8582 0x157c1f8c6cd0d06)) (q (w 0x6ca055c3730156 0x295c3be43fb8bea 0x2ac3c384938122 0xb161b982c48b33) (w 0x15e418983e118a5 0x19e41cb854714be 0x154c2cc8671058a 0x60434480ab0f0e))) (q (q (w 0xbb40b18009001a 0x1df423482b28157 0x36433885470122 0x1d6a0c0c009001a) (w 0x1c5c2e18c6100fa 0x1d8c2be84030802 0x19c42778c5d0f02 0xd2c0c28009001a)) (q (w 0x26b428f8517160a 0x157c36286cb10a6 0x19c4277818111b2 0x2ac1b98009001a) (w 0x2400681368303 0x13f413e84be826f 0xc64189896f0a22 0x297c2af85790d9a)))) (q (q (q (w 0x4dc169855711b2 0x152c2148689072e 0x2400681570302 0x57407180df01ba) (w 0x55e055837302c6 0xbe20b1c25b0b15 0x299c3be41818582 0x21cc5ab89b109fe)) (q (w 0xff44ad84ef0c7a 0x37c21486890aa6 0x19c4055837301c6 0x55c3b68009001a) (w 0x61458588d8830b 0x2400686710546 0x6160ab876d06e6 0x96c13ec26112e5))) (q (q (w 0x2164213842d0afa 0x2400685570d1a 0x86c42f42b38ec6 0xf86278857c85a7) (w 0x3411c800311b1 0x6140ab876d0012 0x13b42b584988473 0x3741fe82b30afa)) (q (w 0x1a240c2842501c6 0x219c36288530472 0xb0417d829b0d86 0x157c366896f05f2) (w 0x236406c81570eda 0x2ac1b98009001a 0xea055c1850926 0x2443be84c70aa2))))) (q (q (q (q (w 0x3660ae80e301be 0x55e2538b490949 0x130c364857713fd 0xfcc2be418581ba) (w 0x158c2d486c48473 0x2440c2877c8567 0x236405587690ef2 0x2432249c009001a)) (q (w 0xc1598689043a 0x1d6c03d876d07fa 0x3401986571542 0x236424984ef0012) (w 0x2ac3b48009001a 0x15ae4bb86028927 0x2ac3b480d90925 0x1a6c47684888157))) (q (q (w 0x122615184ef0d7e 0x1a440558775006e 0x28343b685710a92 0x164c048877d0aa2) (w 0x2ac3ba80d90ce6 0x366004800d0ce2 0x24452484c90ef9 0x2ac3ba80d90eae)) (q (w 0x124e131860c81b3 0x164c06c87bb026d 0x146206cc0ab0eea 0x15de27785010c6e) (w 0x2a140ae8511034d 0x1db20aec52f0a52 0x36446c8011151a 0x1ec11d8009001a)))) (q (q (q (w 0x1666207846c834f 0xc2fac07b0cf1 0x2400680d911b2 0xeb456886728c1b) (w 0x1db40ae854d0812 0x24403d877d150e 0x1dd42af86c5111a 0x69c00881dd0156)) (q (w 0x36446c860d0d12 0x57603b8009001a 0x15bc06f80e11151 0x1b0c433868b01c3) (w 0x3406c88d90ac2 0x89434641a78012 0x15fc197868b034e 0x1b0c4298a690b02))) (q (q (w 0x1d8c06f85610d8a 0x3406c88d90f02 0xc7c34540df8012 0x3425c821b0122) (w 0x219c07041a78012 0x1a440d385610d86 0x3406c88d902ba 0x38605587750012)) (q (w 0x38434581c30225 0x158436785b10006 0x23640ae8691034e 0x1dd4006800901b2) (w 0x1472070c77d0156 0x10946068ae7177a 0x3842808a0718da 0x219c4d68717082a)))))) (q (q (q (q (q (w 0x1b2c1228247047e 0x69c2b080df0d86 0x1e043b180030cf2 0x57434880ab0eea) (w 0x2400680d911b2 0x3865e9874081bf 0xe5c48c889b084a 0x109422280e08227)) (q (w 0x2d415c849881c3 0x14bc1718321187e 0x1cdc44d83c91372 0x1a242ab80e301ba) (w 0xe9205ac009001a 0x794453838915d6 0x13ac04380810796 0x2f4c13184330876))) (q (q (w 0x1d8c0c28673016a 0x16c44c781c30f02 0x2a0438b888d0d9e 0x1b142ab81130eda) (w 0x1a24070821b0ac2 0x2baa05ac00d0012 0x13bc53489a9186a 0x44c3b680b50ce2)) (q (w 0x1b3c362898f10a6 0x2b6c345821b0ac2 0x1d8c048877d0aae 0x1a4405587750f02) (w 0x236406f868902ba 0x26004800d01b2 0x362ad826f042d 0xf82055c2ef0909)))) (q (q (q (w 0x2d9c2e140b5880a 0x116c2f4867a81b3 0x2364313868c81bb 0xa541e685530aae) (w 0xf242128009052e 0x15f206fc009052a 0x67c28840e192e6 0x281a071c4bb096a)) (q (w 0xf5a089c98f0dde 0x153c1d8415d884a 0x69e028848a830b 0x92a15cc4c71671) (w 0x219c140880d04b2 0x1b6434586930476 0x1a343388bdf1746 0x29242c984c7099a))) (q (q (w 0xc4418b80df1646 0x92e01b8009063a 0x1440088247108d 0x13bc59042ef8cf2) (w 0x16c442982ef0ce2 0x158400186cf0d8a 0xc4418b80df1646 0x10da177c009063a)) (q (w 0x1b4a18fc4cd0a8a 0xc5c18e82ef0496 0x92e01b80090622 0xc862a384150761) (w 0xc7c1fe85d90ce1 0xa4c14c86790716 0x92c60f80df1646 0x2418e8311062e))))) (q (q (q (q (w 0xc4418e841e89d7 0xa5c2a383b10496 0x92e27580090526 0x92c46c821f05dd) (w 0xc4418b831d039e 0xcc0e7424b8012 0x241888317063a 0x92e125865705df)) (q (w 0x107e32a80f70be9 0x19e4125807b0d21 0xc5c06f8b230006 0x13ae004831d0622) (w 0x247c34685510571 0x7cc4d486d511f2 0x19c41778657052a 0x73c27586d3063e))) (q (q (w 0xa4c1888317063a 0x15e215cc2990012 0xa4c18f80ff81fe 0x1a440e8854305de) (w 0xc740e785550496 0x2414b8311062e 0x1b4c15c868b0532 0xc4418b831d09d6)) (q (w 0x3fc34842b98012 0xa4c14c831f0496 0xc5c18e81cf05de 0x307a07fc0090622) (w 0xec433c83fd109e 0xc4418b8293052e 0xae41f78009063a 0x6b449e84dc89d7)))) (q (q (q (w 0x28ec45085010356 0x15443468475021a 0x92c32a868b09d6 0xc7c33882ef0cae) (w 0x37c591838b0532 0xfbc1d886790812 0xc4418b831d039e 0xae40048293052e)) (q (w 0x73c2aa86b4839f 0x2414b829901fe 0x19e207fc24b0d22 0x3fc46c80030762) (w 0xa5c14982b907de 0xc5c18e80df1646 0x19e207fc0090622 0x15242a788d90006))) (q (q (w 0xc5c06f8b2301fe 0x1a44004831d0622 0x133c21b40ff8496 0x2c8c0ee841e839f) (w 0xc74188831701be 0x238c07f424b8012 0xc4418b80df1646 0x84215cc009063a)) (q (w 0x150c18e85790466 0x2414b855503a2 0x26fa119c5490532 0xbbe27684ef170e) (w 0xc7e20480770915 0x1304338838b10ba 0xa5414c85511672 0xa4c177824b0466)))))))) (q (q (q (q (q (q (q (w 0x37c591807b0cf2 0x2418e8311062e 0xc7c33c441f81fe 0xc7418b831100f6) (w 0x123c17b431f8012 0xe2c0468085114e 0x220c21a8431011b 0xb24086831f133e)) (q (w 0x8cc345841f0d1a 0x92c32b807b0cf2 0xc5c06f8b230caa 0x3fc004831d0622) (w 0x37c2188b228467 0x241888317063a 0x37c21a8b228497 0x241888317063a))) (q (q (w 0x1954125808c863f 0x2c8c18f80ff0592 0xc7418b831101be 0xfbc5d3408d8012) (w 0xc4460f8425011a 0x267c004831d062e 0xc5c06f8b2301fe 0x236004831d0622)) (q (w 0x37c5918655028d 0x2418e8311062e 0x4ac02d87408497 0x164c56e899f0872) (w 0xc4418b80df1646 0x127407f8009063a 0x3f427e8498863f 0x1a2c125831e81fb)))) (q (q (q (w 0xc4418b8c1f011a 0x23615c8009063a 0x92e1b9895b144d 0x1afa15cc88d15f1) (w 0x38a18fc2a30efe 0xc7c20fc6570992 0x8cc34882950532 0xbbc2a880ff0716)) (q (w 0x37c591808d0d1a 0xc7414983170622 0x130421b431f8012 0x1a3418f89bf0a8a) (w 0xc5c1498299011a 0x236004831d0622 0x307a0bbc1770dad 0x9fc2c982590ed6))) (q (q (w 0xc5c06f8b23004a 0x3fc004831d0622 0x122c0bb815504aa 0x27dc333888d1412) (w 0x1304267868d01fa 0xa4c14c8545086e 0x2c8c07f82330716 0xc74188831701be)) (q (w 0x1142012c08d0012 0x164c1f78ba7049e 0x307c422848b0d56 0x310c07686050d2a) (w 0x9433884ef0546 0xc5c06f8b230716 0x1a44004831d0622 0x154420f80ff0466))))) (q (q (q (q (w 0xae433389f70d1a 0xe2c04680250ce2 0x37c59182950532 0x2418e8311062e) (w 0x132448a402581fe 0xc84061408d8aa2 0x2f8c47c8c1f06b2 0xa5c149850118be)) (q (w 0xc4418b80df1646 0x8cc3488009063a 0x19c407f80250cf2 0x19e414c8547039e) (w 0x241888293004a 0x3f4046868c81fb 0x1b52046c0250cf2 0x14042c086e11282))) (q (q (w 0x26fc21b84c10d1a 0x441f782470db2 0xa6425c83210762 0x37c59182970526) (w 0x2418e8311062e 0x19e42a382330d22 0x3fc0468657004a 0xbbc4938856811b)) (q (w 0xa4c47184290d1a 0x9433c8547052e 0x307c1b980df1646 0xc741888317011a) (w 0x1c3a012c0ff0012 0x25c42e1408d8a8e 0x102c1fc82410492 0x12d408f84da81fb)))) (q (q (q (w 0x27bc3664177897e 0xc5c06f8b230abe 0x2364004831d0622 0x69a0e7c0ff004a) (w 0x2c8c00181cf0806 0xc74188831701be 0x69e01288d90012 0x19c4008824714d1)) (q (w 0x214c1d8854b00f2 0x1ec348855f0d8a 0x23640018679052e 0xc5c06f8b23004a) (w 0x24149831d0622 0x105406185808023 0x1ec348801107de 0xc33c81a7183e))) (q (q (w 0x2c8c2af86c510a6 0xc74188831701be 0x4601288d90012 0xf2a012c447009d) (w 0x254c62540c38886 0x2e3a0d3c38b074a 0x9242bf405f80be 0x146a0e7c5ef12e6)) (q (w 0x95627789a910e2 0x15f461a80fd14d1 0x219c362885309de 0x3f636589ad0d86) (w 0x22fa14cc0710d11 0xa434442ef8812 0xc7e0158688863b 0xafe26382db057d)))))) (q (q (q (q (q (w 0x24440f485251341 0xd6612385828643 0xdb61b6840108c5 0x18521d2c10d1385) (w 0xb2411741b7836e 0xd841e3422f821a 0x28721b0c557096a 0x16da1e3c55705c6)) (q (w 0x1654140441f847e 0x123e19282ae8917 0x11aa24cc43f1371 0x111461844db882a) (w 0x146e59785ec89d7 0x38c1878357057d 0x100c45242bf8b1e 0x28c22b7c3a30a9f))) (q (q (w 0x245a2bbc5770cb6 0xa1c142823b04b2 0x15de27785770352 0x164c2c1c5510f66) (w 0x17d63d8858f941e 0x1ecc26085d90f61 0x1eca2ecc38b133e 0x133426387b1089e)) (q (w 0x10942ecc5d90f52 0x15d407b878908de 0x181605987ad0f6a 0x1ed407b85d90f11) (w 0x1f4c0d882548bb3 0xe1426387b10df6 0x220a12ac365099a 0x192c3d18823021a)))) (q (q (q (w 0x151414e82a5117a 0x1e943d984d5034e 0x1ea43da80f70f12 0x13041e087b0834f) (w 0x10d412a87a9034e 0x1e241c585d90862 0x1eb43da857501ee 0x69e30283650166)) (q (w 0x29040a781a91699 0x133c3d3878904ab 0x1ecc3e985f51792 0x283445e85510f46) (w 0x1eb40d387ab0a8e 0x1ed43d285750166 0xe0c1bf806a8167 0x1f4c3d38254834f))) (q (q (w 0x1ed43d288b70f5a 0x22f43d187bb0f66 0x13342d587890a8a 0x1eaa12ac5931492) (w 0x2ddc41e45ab941e 0x17d62c985768bb3 0x131c44c89790f51 0x113c4d487b30db6)) (q (w 0x1eac1c580f70f12 0x160c2b846058f6a 0x9543d886050a8e 0x292423283ef084a) (w 0x18362ec873a8b07 0x109412a87b1088a 0x183e2c187ad07de 0x2edc432803316c9))))) (q (q (q (q (w 0x14bc298860f0f46 0x1eb42a985750ae2 0x2c2232c4650b06 0xe7c51281d910ca) (w 0x292422188e10d22 0x283c30240b18f46 0x155405887ad1492 0x9543d884250f46)) (q (w 0x164c059860c8163 0x9543d884250162 0x261434a87888163 0xb401586fb0f52) (w 0x1bc45286910052 0x16aa2c1c255014e 0x15542c1871b0812 0x1ec427780b10f46))) (q (q (w 0x163c3d5458384aa 0x9543d8871b0812 0x16322c7c0790162 0xa1c12c81a91506) (w 0x141c52745ab8502 0x219c3f485890c0b 0x29a434b86d501d2 0x1ea41b285ab0476)) (q (w 0x29242c984c708e2 0x11944f2844f0f66 0x160c2c787ab09de 0x9543d884250162) (w 0xb52058c7a50f6a 0x1ec452485930aee 0x2c43c482d584aa 0x1e22232cba70163)))) (q (q (q (w 0x1bec56282d50362 0xd9412a87b109de 0x119405883ef08de 0x14c45db87ac8b07) (w 0x8ac2b8817904ea 0x1544433825913a2 0x1ecc36a8285050e 0x2d5c16a89a90352)) (q (w 0x1cec3d884ef158a 0xd942ba82550166 0xf7c20880b108de 0x2c42378583034e) (w 0x2dfa058c46507de 0x164c05840b38a8e 0x18d45988a068163 0x8ae05887ae834f))) (q (q (w 0x2cc212ac42517d9 0x25420a6c14d0b9e 0x4ba13ac98f15b2 0xddc611412f89de) (w 0x6a40de851d0df6 0x2c240238490837b 0x13cc2a58a450f46 0x15fc3d883ef09da)) (q (w 0x9fc11d8a69121e 0x1ed43d2875b037a 0x40c112404784b2 0x1cea112c4ad037b) (w 0x281c21c8435008e 0x219c4d68bfd0b16 0x1b0c3658c6d10a6 0x1f4c3d9855f0d8a))))))) (q (q (q (q (q (q (w 0x2c43dc80030f56 0x1944113837a808f 0x124423984a5094e 0x2a7a113c4ed09e6) (w 0xbb415a82270616 0x6f43d142278a96 0x89c3d38b1f095a 0x17cc329812f0f62)) (q (w 0x2ff45038435076a 0x31b447c8867135a 0x2e7c36286c30d96 0x11c3c484b90ac2) (w 0x1e943e980030f56 0x1ee422987b30f6a 0xb0447b40478162 0x1b0c47c87ad029e))) (q (q (w 0x1cec3c484b90ac2 0x40c58b800c837b 0x23dc2ad82c1095a 0x1eb439d81bd0f46) (w 0x281c21288f90fa6 0x12e42b086c310ce 0x363d980b10f72 0x25cc2e18b03153d)) (q (w 0x99412e84330876 0x219c4d68a07001a 0x1b0c3658c6d10a6 0x1e942b08b9f0d8a) (w 0x1ecc25c80470f6a 0x3605887b90fa6 0x23e452e80ab10e9 0x11e23a86d50db6)))) (q (q (q (w 0x3dc21282c113f9 0x1ec43d582c50496 0x14a429785450a8e 0xb042b640ab8f6a) (w 0xff4277824b10ba 0x1ec42678572837b 0x109405587ab037a 0x1ebc21487ad0aa6)) (q (w 0x1eb45f687b90162 0x2c43d784250852 0xff43d540ab8f72 0x1a8c113c45b037b) (w 0x238c37687ad0d06 0x186216ac373140e 0x116c3d8867b10ce 0xc2e1b983fd058a))) (q (q (w 0x219c4d486190f61 0xdee33e867b10a6 0xc2c4f143df8ad2 0xb5616a87b30aa2) (w 0x1ecc3d884ef1721 0x2ac16a84c9099e 0x1ee405887af06e6 0x2d1409a8ac48157)) (q (w 0xb56277837307fa 0xf7c232c3fd0a9d 0x37a2c1c0b10f5e 0x1eac1cb8073166a) (w 0x154c52b87b1058a 0x89c2a98b8881bf 0x2b6434184ad0582 0x241437486ed0266))))) (q (q (q (q (w 0x37c3d987d3140e 0xb9c38f40df86e6 0x160c06f87ac8267 0x37e05887af0f12) (w 0x10a4113c2550f59 0x1d9c5c282968b07 0xb543d883cb14ae 0x1eb42a985830f56)) (q (w 0x1e2406f84250852 0xbb405887af0156 0x6f2055c7b90eb6 0x6c407f8ac500e6) (w 0x1ea45da802d06f2 0x1ea45bd87b109de 0x37e01987888163 0x29ba058c7a90162))) (q (q (w 0x1eac38d83fd0716 0xb407f807300de 0x1eb421487a9176a 0xe2c59d40b18162) (w 0x2c43d740ff87fa 0x1ee405587a91802 0xb7453087b28157 0x2cfc3c442d58582)) (q (w 0x15cc3d987d309a6 0x23e416a8c711076 0x1ec427785530daa 0x252422d458f96f6) (w 0x1b522e7c3fd0b57 0x16da306c6e1184e 0x13343d445b78392 0x9d437444cd8f62)))) (q (q (q (w 0x271213ac58b0dde 0x15f45ab858f8b1e 0x1094213842d12e6 0x9d4130825b0f4a) (w 0x2dec5a887a88c1f 0x183c1bd844f0f62 0x30843d5460f821a 0x183e30783fd0806)) (q (w 0x18463d68be30161 0x1f4c3dc80ab0c1e 0x249c4d4460f893a 0x182c3d68853072e) (w 0x72449b81ff0852 0x1eac52285c30a8e 0x121c14d898501d2 0x1ed43d284ef090a))) (q (q (w 0x12163d487b109ee 0x26a453488c7064d 0x263c2f286af0dba 0x121434e884913b6) (w 0x1ec427787b50f4a 0x6b44a143278a0e 0x2514522448581d2 0x1cfc3d644f78b0e)) (q (w 0x13dc49b84250852 0x1ed43d283270a46 0x142428387b30eb6 0x13bc3d48373090a) (w 0x109c42b43278f62 0x1ec4277832707e6 0x295c05587a906e6 0x2ae3dc860f0f66)))))) (q (q (q (q (q (w 0x1544326852d0ae5 0x15f449c86da864f 0x219c2c1858c890b 0x6b417c84f70c76) (w 0xfcc28387b50f4a 0x265a242c373090a 0x121428f86b1125e 0x1ec4277824b0f56)) (q (w 0x131c3d4837314ae 0x183c3d984ff064e 0x27f2242c2c10f72 0x1eaa27bc4250852) (w 0x13dc42b856f058a 0x40c24284bf0a7a 0x131c3d480ab06e6 0x154427f84ef064e))) (q (q (w 0x183c3d98a570f62 0x295c4c840ab8f72 0x13de1b98516890b 0xff43d588fb0f52) (w 0x1bac42989ad0afa 0x160e3dc84850dce 0x9561fe82550f55 0x9544d4858f10e5)) (q (w 0x302c2c487ad084a 0x1ec405584850b06 0x1ee430787b314ae 0x9561378c3c8157) (w 0x1216212842f0e76 0x117a2c1c0b10f71 0x1eaa1bdc56f06f6 0x32c38d430b8616)))) (q (q (q (w 0xdcc185807906f6 0x1ee42aa84850b06 0x281a1bdc0ab0f46 0x12c43d987d30c42) (w 0x40c2b983cd0582 0x287c10685310a82 0x12141bd873b04de 0x1ee405587a30aaa)) (q (w 0x2f8c22784cc86f7 0x113e21487b30fa6 0x10a43dc830b0161 0xf7c2018c208163) (w 0x15cc22784c70f52 0x1eb421480b10a8e 0x2ac3d1855506f6 0x55408040ab8f72))) (q (q (w 0x1ea416a82be8163 0x1eb436a837311f2 0xff407b89a910e6 0x14b42a384ff0f56) (w 0x154423484c9064e 0x4063d884ef0f6a 0x219c0d3c1a702ad 0xdc41b582d591f2)) (q (w 0x26a443986d5008e 0x1ed43d283fd01ee 0x1842023c47509de 0x1f4c02387ab0d46) (w 0x1e243d881010f66 0x2e42185c7b90156 0x1ea41b98be3044e 0x11c3d5830b09a6))))) (q (q (q (q (w 0x13bc08087b30fa6 0x2ac3c487b90f62 0x25ac19d83b0808f 0x1ea43d582b51122) (w 0x154c3d68be301ee 0x1ecc3e985350a6e 0x15142678a570ae6 0x1e243dc87b5008e)) (q (w 0x6b428f40478156 0x4062908b288157 0x6de31281b70c61 0x8d42a183eb0af1) (w 0x1ee4023822a844f 0x152c4d3806a808f 0x8d603986908457 0xf42185c83d0e75))) (q (q (w 0x154c4dc436b8ab6 0x1124225806a86f7 0x13fc17487d287bf 0x10bc0658b4e87d7) (w 0x130c0cf84ba889f 0x14442ab82dd08f2 0x109c522419f8a1e 0x10b41b3845a8977)) (q (w 0x15f42e9858886cf 0x1b0c111885310ce 0x157c549890f0d8a 0x134e21c85d8899b) (w 0x2af2287c2e7179d 0x135c00645438ab6 0x143c04b84430456 0x8d40158021170a)))) (q (q (q (w 0x1c6a006c55d072e 0x8ae1f78079089e 0xf7e1ef8b850469 0x113e2c4851308b5) (w 0x1bec0148c31084a 0xc3c20c871b155e 0x219c341857d07be 0x1b1436186cd10a6)) (q (w 0xfbc3ad82ed0abe 0x8ac60283df8e76 0xec414d89308457 0x33411584198a52) (w 0x1bec1e6842506ea 0xe5c0148021170a 0x32115c235180a 0x8ac3d7800d8f7a))) (q (q (w 0xdd406784188457 0x8437d83cd162a 0x229403986910052 0x343d78c0507be) (w 0x361cb83a30456 0x154c1e680210469 0x361cb800d0f72 0x1aa115c8af0a2d)) (q (w 0x310417543758826 0x16c13788cd023e 0x10662a383b087bf 0x16421bac40f06e9) (w 0x8c40b344d78806 0x8c60d1851082cf 0x13bc2b7c5a715f1 0x15e6424888d0546))))))))) (q (q (q (q (q (q (q (q (w 0x160e54f89bd0afd 0x2f6c1e683011205 0x5ee0bd833c8603 0x15041608aab042d) (w 0x45210bc3cb0792 0x21341e183bd0a42 0xb84272411591f2 0x11dc4cc42e18ab2)) (q (w 0x237c19ec54d09f2 0x11de0048559153a 0x1c9a272c8bb1335 0x200c3d6858f9336) (w 0x1ee44cd87328b23 0xc3d645a7901e 0x186a2e9c7ab0f72 0xc5a307c38d07ea))) (q (q (w 0x104c07a431780e6 0x132c3724611881e 0x80430e82028c33 0x25a417583cc8c37) (w 0x1a4230ec7350ab6 0xbc2310cb65073e 0x7bc2d1857d0542 0xa8628688d50bda)) (q (w 0x724480849f03fd 0x30e421882a1076e 0x28c27088790636 0x214c367898f03e6) (w 0xb24366896f0d8a 0x1b0c47c884d0ee6 0xe4415042f18ac2 0x96c2c384af1072)))) (q (q (q (w 0x1384164877305e2 0x1b1442981f30146 0x25bc36188f9109a 0x2f72150c5610d9a) (w 0x214c0f7857d0652 0x157c366896f0d8a 0x16340c7858883df 0xe460e1896285e3)) (q (w 0xdea2d1c55313bd 0x9b4474437b8892 0x194e10c8a2e8c6f 0x20c219ec26d0679) (w 0xb8c1b046558432 0x139612384e486c3 0x22ca044c28d0111 0x15640bb466b8a96))) (q (q (w 0xe6064803882ef 0xafa064c2190845 0xa3446942bf8aa2 0x108e0968b32851b) (w 0x9a427c887d17cd 0x50e004811f0286 0x9a62fc893f0bd9 0x138e2718a890f95)) (q (w 0x42210c30f0841 0x1edc32846718132 0x5cc4a646798eee 0x1b3c2d882450afe) (w 0x15f2346c6c510a6 0xc344b981cf081a 0x30ba0e7c5f10cea 0x10362be857f0492))))) (q (q (q (q (w 0x1a622f8c3fd0d31 0x1a2a33ac23b14e6 0xa5e14a829718a2 0x26fa34ac3d50b01) (w 0x1a6e23883550706 0x121a353c53118ad 0x1b6c52e851f02d6 0x5ae29086dd135a)) (q (w 0x2532355c4250e7d 0x1fca2b5c0ed0ad6 0x22e43fe80f700f6 0x3de3d485490aba) (w 0x3dc3c8810d10d9 0x1ea42a4855d1172 0x18341dd85e88d63 0x102452085810daa))) (q (q (w 0xa043918ad50476 0x9d412c80770fbe 0x43435887430a02 0x1e4403d87fb0fe6) (w 0x3dc3df85510972 0x164c52a85711172 0x1ff43b4855d0a92 0x13aa07bc7a90fa2)) (q (w 0x156c3e444eb8056 0x1d61a380748c1b 0x1622195c32b07c1 0x158a1a1c3450686) (w 0xf8610d83478d1a 0x61e0c3818f0959 0x70c100865b03c9 0x166622085988cb7)))) (q (q (q (w 0xcce236833308dd 0x22f2358c38b15f1 0x108422846a78d4e 0xf76237847107ba) (w 0x108644688491111 0xfb2228c88b0ffd 0x193a04ec09d0822 0x1b8a35ac399081e)) (q (w 0x68c1f346d783b2 0x262a026c6a5009a 0xf9e23c80e3061e 0x11e436482b502f9) (w 0xe3c453417d8a96 0x1b261d683a7071a 0x1b22371c1d11215 0x1fd21d0c4090742))) (q (q (w 0x1c434486e5805a 0x29142e08bcc8deb 0x14941c6838f061a 0x243c05484cc8b83) (w 0x23c41f983db08ba 0x2a621486cd0d06 0x133628f80e51451 0x5da387c55d008d)) (q (w 0xbe423987b30582 0x13fc09a8487173a 0x25bc4d685170a3e 0x1b1436686cb1092) (w 0x11ec3d483730abe 0x4b425c87af0246 0x5de277870f0f72 0x1c5e0bb81b11765)))))) (q (q (q (q (q (w 0x26b438b8b631769 0x12e43d7855f0d96 0x13bc38787b9025a 0x1eaa0bbc17705da) (w 0x128c26e4717801a 0x136a38fca6901fa 0xcac58587a9070a 0x10d438d8c2f097a)) (q (w 0x1e943da857d01fa 0x317421287af0f56 0x1584362885309de 0xe160d886fb02ee) (w 0x174c2b080fd1841 0x5dc3d287b50766 0x2aea25ec0470aba 0x279411184dd01d2))) (q (q (w 0x1ed42048a6910f2 0x1eac02384ef02ee 0x26a425e87ad001a 0x3a602381770cc2) (w 0x2ed226dc561008d 0x343d5895b06f2 0x11ac1f789c889bb 0x136c36284dd0f5e)) (q (w 0x147c1b280e9084a 0x5dc25e87ad0b5a 0x128a074c04709de 0x15f45348a4f0d56) (w 0x1b0c61a885310ce 0x1ed43ad85610d8a 0x1ecc27781770f4a 0x174c07481ad0356)))) (q (q (q (w 0x128e023855d0746 0x11c2b089c90d89 0x12f6251854f02ee 0x219c25e83850e3d) (w 0x158436286c310a6 0x128c3d5800d0f5a 0x11c07481ab035a 0x3a60bb87a50f6a)) (q (w 0x5dc023812f0ac1 0x424253404781d2 0xb0c58340e98a0a 0x5de02387b0825f) (w 0x182442689c70401 0x15f450c8ac8870b 0x10941608c708947 0x106a25ec2c50496))) (q (q (w 0x2d2a20dc30f0632 0x156423c84c503ea 0x9bc0bc873a89b7 0x23c0eb827f04b2) (w 0x29a407e823b0e36 0x1ed43ad84db0f62 0x214c1d985590f4a 0x47c36188670d8a)) (q (w 0x764212869e83af 0x1d6c47086910e7e 0x158436188670ab2 0x4b425c870f0f72) (w 0x49c34844dd8f5e 0x9bc10680730a0b 0x49c274820c8a9f 0x1c3c3dc80730d22))))) (q (q (q (q (w 0x153c39d84390972 0x13743d680030f56 0x1c3c3dc87af025a 0x13a6284897289bb) (w 0x2a4c44b825907d1 0x153e38787b90ba6 0x174c2a782dd1629 0x49c0ae454f8e1e)) (q (w 0x9bc44a820d03b2 0x1d6c2ac842f0e76 0x174c366868317a2 0x1eac2a787a90abe) (w 0x57638787b909ba 0x9641cd85050419 0x10a42ac858d0a76 0x11e400684dd0f5a))) (q (q (w 0x1b0c433815d0a96 0x5dc38787b90abe 0x1d74173869082bb 0x5743c4811f09ce) (w 0x18640eb855e82ef 0x1eb40ae87890eb6 0x57638787b902ee 0x19ac248833b086d)) (q (w 0x1c3c2e9854b056a 0x1ee45478c0a82ef 0x27da0ebc7d30e1e 0x15f215ac55f1516) (w 0xca6200845b0652 0x1ee219dc3e91851 0x306a1cdc70f0abe 0xf7c095443795a6)))) (q (q (q (w 0x83413983d10046 0x9bc063855b07d2 0x1eb42ad848487bf 0x1b0c43381d7140e) (w 0xe6e1cd815d0f66 0x1b0c47c87d30449 0x343d687a70abe 0x1c3c3dc815d0f66)) (q (w 0x1ebc4708620890b 0x12142e9855b0736 0x2fda242c70f02ba 0x85a26ec06b06ea) (w 0x1ecc3e9885904b2 0x219c47c855b02ba 0xe8c2e984250d86 0x281c38787b90ac2))) (q (q (w 0x1ecc2b086c310ce 0x85e38787b902ba 0x12e4282c0330909 0x85e1cd87af042e) (w 0x11c06f453b8e2e 0x1eac242864f0f62 0x13e42c140df842e 0x214c4d684ed09f6)) (q (w 0x1ec436286cb02f6 0x1e2425c80470ac2 0x1ee40ae87b30eb6 0xe0429e852f0e1e) (w 0x37c1cc806b0562 0x1eac1cd87af06ea 0x1ae2828485042e 0x1ecc2358425140d))))))) (q (q (q (q (q (q (w 0x1214035837d02ba 0x316206fc39b0f5e 0x13cc57285c315ce 0x21642be871b18da) (w 0xfbc20a87d317fa 0x1794429886701be 0x158436786c50d86 0xcfc28287890972)) (q (w 0x1eac29d87ad00d6 0x1ed41cd87af042e 0x1ee40ae87b30f4a 0x42c0a6406b8e1e) (w 0xeb4364829d054a 0x48c3d187a50f6a 0x159a06fc06b0e1e 0x1ac3c4812307e2))) (q (q (w 0x5361b9870f0f72 0x534216845701bd 0x1b3c2f280470f56 0x48c2b386c5111a) (w 0x1c3c3dc806b0f12 0xff423140df8f5e 0x1a0c3d5837301be 0x48c3d785670d9a)) (q (w 0x1c3c3dc806b0f12 0x984636851a81bf 0xff42be84f30b12 0x1ea41f58b9f02c6) (w 0x1e8c3d287b501be 0x11c3d885d30f56 0x1b0c43386c510a6 0x1e2409187af0ace)))) (q (q (q (w 0x37e38787b900d6 0x2aa0a6c0131575 0x130c0be40ab89e6 0x130c23c817682bb) (w 0x1eb402387b103ae 0x2912023c789001a 0x1ea41b985070156 0x2a42c68329008e)) (q (w 0x343d684291816 0x214c4338683135a 0x1b1436186cd0d96 0x1e8c3d287b50ac6) (w 0x1e2409187b90f5e 0x11e06f806b0e1e 0xa743f140df8066 0x5de21389728247))) (q (q (w 0x243c2ca823b0f99 0xdcc22d842f0e76 0x1b3434180470eb6 0x1ee406f87a90abe) (w 0x340de87af0e1e 0x4642bf40478f5e 0x26b41948973148a 0x98442983510d06)) (q (w 0x1b3436580a904b6 0x157c54986c50d86 0x1ea43d287b506e6 0x1ee403587a30852) (w 0x37c02387ad0e1e 0xac11a40478f5e 0xc3d580470972 0x2a638787b90f5a))))) (q (q (q (q (w 0x1d42e18a45127d 0x282405a82f9071a 0x2234429886712de 0x1b341bb82410492) (w 0x102448786c50d86 0xbc38d855f0df6 0x1a44604806f0f52 0x12e401587a50f6a)) (q (w 0x1e8c023800d0f56 0x2a438787b900d6 0x14740b783fa8153 0x219c18540df8a2e) (w 0xf243618425088a 0x11c03587a30ac2 0x46638787b90152 0x1ed40bec0fd1149))) (q (q (w 0xa437d41bd8f4a 0x1e240ae87a90846 0x25bc36785e50056 0x152c36589ad0d9a) (w 0x2a42b080030f56 0x1eac11a870f0f72 0x1eb438787b90006 0x6f43d8415d8232)) (q (w 0x2a42b0815d03af 0x1ee408c87ad0006 0x23dc2e941198e1e 0x13cc206415d8746) (w 0x1eb46068bfd086a 0x1e943da87ab001a 0x31b410bc04708a6 0x214c5cf826104b6)))) (q (q (q (w 0x1b0c43385890d8a 0x1e8c3e980a90ac2 0x57438787b900d6 0x1f4c5cf82630e76) (w 0x11c03587a30232 0x46638787b90152 0x137435a817d0f61 0x4643d287b505b6)) (q (w 0x11c38787b90006 0x7240de867882bb 0x7bc1c281cf076e 0xc218815d0f52) (w 0x1e943da87ad0ba6 0x464160804708a6 0x214c2838509093a 0x1e8c2b086c30d8a))) (q (q (w 0x2a443c842500d6 0xbe20aec70f0f72 0x1b1442980471356 0x10942b086cd12de) (w 0x1c3c3dc80a910f2 0xb743d481190582 0x27b20aec11902ba 0x1ed42798973149e)) (q (w 0x223428385090f4a 0x1c3c3dc85610d8a 0x26ac28f417d8152 0x15fc51a85c302da) (w 0xe8c2e9844502fa 0x141c28487a50f6a 0x1b2c4d686c510a6 0x1cec02380a90ac2)))))) (q (q (q (q (q (w 0xb0438787b903de 0x83c3d6416d8232 0x5b43d581cf001a 0x114c3d287b503de) (w 0x142408c82c1008e 0x213436288530a0e 0x1c3c3dc85610d86 0x193c0eb416d8152)) (q (w 0xdd400183bd0712 0xb7416d87ad0ba6 0xb04023816d0f52 0x1584361884d0232) (w 0x96c054870f0f72 0x1e8c0ae82630b0e 0x85c2c4415d80d6 0x11c3ad8bd682db))) (q (q (w 0xe8c2e982630e76 0x214c361886702da 0x2e7c12d82610d8a 0x1ac3d1856118da) (w 0x57438787b90152 0x1d6c17684ea82bb 0x2c7c3c48353008e 0x7f43d682630e76)) (q (w 0x46416088670b16 0x159c36187b30fa6 0x1c3c3dc80a902ba 0x1ffa0b6c06b0f46) (w 0xe0417e896b0932 0x1eb40b687a905fe 0x29843d8858b03fa 0x159c36188f910ce)))) (q (q (q (w 0x11c03587a30eb6 0x1ecc08c82c10152 0x1c3c3dc815d0fa6 0x344ea87aa82db) (w 0x12942c581fd0f5a 0x464160886711f2 0x159c36187b30fa6 0x1c3c3dc80a902ba)) (q (w 0x11aa006c06b0f46 0x10940b6800d07de 0x1ecc4338047140e 0x2a40ae85670d86) (w 0x2d72006c70f0f72 0xd14522404786be 0x2a642c685890486 0x1b3c36185b110ce))) (q (q (w 0xeb41c68563064a 0x116c47689610436 0xa62035c3ff0d06 0xe8437240a98052) (w 0x5440188170a0e 0x1c1c1bb86f48233 0x1a2408c851d063a 0x1b2c4d681a900e2)) (q (w 0x1dc393807b0abe 0x46411d899482bb 0x102436288530b02 0x1a240ae855f1006) (w 0x1dc393807b00e2 0x2e945e54119951e 0x1264061800a82bb 0x110422389be8187))))) (q (q (q (q (w 0x112c22489be82db 0x162c1a5826882fb 0x2e3c52241bd8b1a 0x143c00841c98b1a) (w 0x83e039801083af 0x252a10bc1cb0b6d 0x4211ac3fd048e 0x1804552424380e2)) (q (w 0x14b437b426983c6 0x3fe21480fe85b7 0x291204ec4410139 0x214c1f088790652) (w 0x158c36686830d8a 0x60c2f342fd8436 0x9840c4850d0222 0x120c00a828a8223))) (q (q (w 0x441c7832d0026 0x233c3cf82b3075a 0x1b1444683fd00de 0x420c1c21b0ac6) (w 0xc2e1f1828b805a 0xc9612384091221 0x1c4145434597f2 0xd7e4c78a3886a7)) (q (w 0x421bac1d90021 0x786016803303c2 0x3021c2c3750421 0xc521b1c0c506c6) (w 0x19842bf4315838e 0x1caa1cdc2470733 0xe6c2b087191772 0x1c9c00187248743)))) (q (q (q (w 0xfae00f820c876f 0x20541f8c0031011 0x219c217844e87f7 0x15f436686830d86) (w 0xff42af86c510a6 0x1f603e800c881b 0x9142bf817303d5 0x97413285c282e7)) (q (w 0xf8e1f1812a8883 0x1126549891d121d 0x112e1fe84030e49 0x99a1f1c3e3052d) (w 0x204a133c1530c46 0xdcc16286130716 0x2564358444f87fa 0x1fdc408881d0f2e))) (q (q (w 0x121627e8ae08907 0xd8425e897501c5 0x1b544338c0b0f86 0x1f041fe84ff1352) (w 0x14bc2a387c50c9a 0x25ec60885930a5a 0x1f1c2648551093a 0x15b2252c5cd14ae)) (q (w 0x20ea25ec2c1084a 0x1b9c60542db85b6 0x131c19384ff15be 0xe2c1fe83c10f7e) (w 0x213a26eca570f8e 0x13ae26e87c50aa2 0x197c358899d0f7d 0x12e42758549001a)))))))) (q (q (q (q (q (w 0x1e2c27784dd0f8a 0x137652b87c7094a 0xfbc0d486c708e1 0x149411d83ab050e) (w 0x164c2d88c2d03d6 0x197c35f86af0d3a 0xeae27780ed1642 0xeac275ca170019)) (q (w 0x261c3e384b90f16 0x129426e87c305b6 0x12f430f43ab94ae 0x1f14125c2c50496) (w 0x1f0c16d87bf0756 0x1f1c252855109ba 0x1cc14b42c594ae 0x1f0400483970a1e))) (q (q (w 0x19f41ec4297858a 0x1e438e84030b52 0xa5c3e184ef0f82 0x1f141b98a570f8e) (w 0xb143e088fb0f7e 0xeae4568c0a852f 0xb143e08a0f052d 0x1b7c2bf42978aa2)) (q (w 0x19040bc42c591da 0x197c16287390476 0xe2c15c86b10dce 0x1b9c320858c8573) (w 0x1b6459084390476 0x1a9c15c87910e86 0x3427784b90b26 0x26342528145159e)))) (q (q (q (w 0x23aa15cc99d052e 0xb1607686bf13b6 0xa1c2f281a903b5 0xa8c00d823b0d3a) (w 0x1e543fa8c190d2e 0x14bc29884b9176e 0x2b3c2b88575001a 0x51415c8593133a)) (q (w 0xa5c52b8551131a 0x29f409e41db894a 0x9640bc86ef0bca 0x6dc30a8ad70502) (w 0x123440989f50e56 0x14bc2988145176e 0x15c44da800d0e96 0x221c2c98acf0d4e))) (q (q (w 0x12e422980090aa2 0xa5c52b81db0f32 0x151c56641db894a 0x131c16e82be8573) (w 0x123641d852d07b3 0x154451186070a85 0x4409388fc897b 0x12f614b84bd03ae)) (q (w 0x2942246c8fb0919 0x1c8c0088935024e 0x514214807900e6 0x13bc1fe89a289bb) (w 0x1fd426e84fb8716 0x1e439344dd8ff2 0x17e4283888e89fb 0x215c2f6840107e6))))) (q (q (w 0x42282c37313ca 0x1b5c106850d824e 0x4bc2e1451b84de 0x1004055851f0356) (w 0x26b4576823918c2 0x212442985a9125e 0xdcc33e867f0d02 0x12fa11cc4ef01da)) (q (w 0x18c16084730a1a 0x4bc19b8997090e 0xdcc4db89db178a 0x1b74630850480c7) (w 0x2ac28b84ff00c6 0x13bc07685511876 0xdcc11c845b07e6 0xc7))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8120885333),(2,1035947774888738918),(4,163),(5,119860593524871),(6,1474612),(7,119860593524883),(8,1196166),(12,56826647007791321735487001621160362056),(13,195719848296484),(18,1013423726283423879),(27,15099961385),(28,47189744013587044282383003897085272081),(29,9076843046387410387110),(30,8117490733720444027025),(32,1153014424212332701),(33,180324806459409),(34,15089787958356128948230),(35,126457260597391),(37,999912929481711761),(38,4990064567660894356052554852917407),(39,999912927401312391),(40,10537189460),(45,12282282143),(47,210031417614384),(49,4103676076152258222092303624213521219509985321),(50,1477232909882040388),(53,71282305708000763784584952374337380381),(54,116010960257179),(58,25636233287),(62,14295474228),(68,119998505593084561550729220),(70,75263897394257518854242500),(71,1153022121263513757),(72,1335399),(73,11274756136),(74,126032804361338648038465565),(75,123709756727494),(78,9224385467181551575197),(79,75566055071188231870718099),(81,1491011),(82,1720563079983022159),(84,117659892064342),(85,202315508588585),(87,1008911332173152286),(88,70126110063690805383864486),(89,1121517268192895172),(90,25502064717),(95,8191322730068435927174),(97,9076811512392852275335),(100,421967749017621098016838501415330152333316),(105,231979223440663917566649083371293077455485437705601028),(106,486435494503555101),(107,1108009217820975187),(108,487301963791058882442325576713708761366572),(109,202317387661359),(110,463924094242095184),(111,911157118285149348113598971920),(112,114851347469666186001072174),(113,9076843046387410649286),(116,1612345298024521769),(120,107605761594955099930009605),(121,10773348923201055662084),(122,981897982156013608),(123,1121520015695740980),(124,77380439965325850861543593),(126,1697915340413485085),(127,53332153114656),(128,1715930838434734148),(131,180326282944585),(136,1052357243690873970226949931055),(137,20871700574),(138,1022627332297918447693611843624),(139,10847144907794660253702),(140,117659891867734),(141,23019184222),(144,8560329705974398263431),(145,1477234009796354121),(146,127005875339426),(148,819750800968704134),(149,1035923583082487942),(153,1040449725718257799),(155,1884323),(156,4021795574920931483652),(160,122060220588198),(161,1044962119425368233),(162,136903426236500),(163,92915846799445),(164,1153045213960839369),(165,12544542660627505233960),(166,4464422845001547194373),(167,13208364209364596613161),(168,77379738718807581713547292),(169,1769972931565568044),(171,886463599641378489965073776712),(173,544966344928829469),(174,4464391319804625461286),(175,102816216842384),(176,66524144902173),(177,210014103363639),(178,6004321182253668927822846178148357),(179,860284847150874779),(180,1783520567308533806),(181,14056905428457342238765),(182,8412728730136951906404),(185,1711537186949996589),(187,32946807680733794647097390),(188,210012559884319),(189,40546241087151246336802813209816236200),(190,8412719718539650654308),(191,495447640956542993),(192,180333262274633),(193,47454802968835930750115893),(194,990909030104334517),(195,1612345296145604655),(196,11437233557518980341775),(198,1387175209375014948),(200,32040297805993102333558828),(201,55531645943868),(207,1076486219453022409),(208,436895897998516255),(211,4259929635547814936418852426430562624873234498),(219,1153022120793710737),(222,945818229869006560823505010732),(228,945818230016643569305791160364),(230,436900846740611145),(231,63140479972913182513134442649026510894),(233,117111410720796),(234,436896998315597879),(235,127008023134354),(237,136904701648950),(239,37728467773406044511877833267575299326162176720900),(240,14430052535),(241,11363446580124630491177),(246,208912914022429),(247,66525621461062),(250,1108013067185963143),(252,1035923583082487951),(253,999899734738272415),(254,124825649622825273462874167),(260,7181353014),(261,1153025969889755293),(262,12752183462),(263,1745030),(266,135252682399925),(267,262463237633895815541051154436),(272,544988887400448032),(274,15238622994163385032774),(275,9076897086833086054555),(276,1013430326977495199),(277,197369720045648),(278,981888634763567250),(279,255041944922841821394422276118),(280,16040706239),(281,136901345558662),(282,3579051200252001648669),(283,53332153114694),(289,1482886),(293,9076766413716831510601),(295,1153010575720292497),(298,1108007568553730207),(299,8121073758),(307,32038858770779428822024222),(308,3394453140282104193065),(309,105014904504479),(313,122058073039007),(314,4058747601066339524646),(315,11437445230550093045801),(316,113260906135695),(317,9150404802561591402581),(318,32946549349748971776983095),(321,1117015865642418352),(324,67),(325,1646738),(326,7221384601927126756510013545693188),(327,4464548966683512340512),(328,216060880781411),(329,108312768168070),(330,109412279795846),(331,136904701296694),(332,117659891974230),(336,299615040998977464972867985452),(341,227056063799327),(342,11953940561512800755716),(343,11953940565911115702276),(345,66527701991480),(346,4464575984433589985302),(348,136904298897591),(349,125358017413317),(350,24025817155),(351,616564265785079732419792806086),(354,32644723754741232325435421),(357,215426352508435134311181918215),(358,13208332681418627137543),(361,11437526295343385714710),(362,562164749188522847492178768360566237495362),(363,12027736550504854511622),(365,9187518998432269648040),(368,8560329705973458854023),(370,122060220784775),(372,1071983720276877513),(373,1035941177416278150),(375,544991085953884189),(376,25636356143),(377,66527836225592),(378,135254091743415),(382,2454434034650100140823362748735541),(384,1108013616874578130),(385,1116992766971650089),(386,117111478616104),(387,8486470663837037428870),(388,123151745187868),(389,15503909065),(390,15053020595190753755202),(392,112710814679174),(394,1878054926522163219),(395,117111881220230),(397,11437373172956122243091),(398,117657543254102),(399,117659086766166),(400,414377898989232164),(402,169880251179037),(403,1121527164670107745),(404,1711561378957606989),(405,25501999173),(407,2454441465010640321682558985633847),(409,140752589668557),(412,5030646718633210493919930423828551),(413,122060220645559),(414,1031429330310701218),(417,25636249679),(418,544982287847432221),(419,544966344928829485),(420,202317387915335),(422,123155839500384),(423,1022653928924204386568060395590),(424,227054990254153),(425,1646773),(426,140752589652175),(428,3136315818489950912541),(430,1540287703517159497),(431,15975254200690162458646),(432,8560329705974398599375),(433,113812205461658),(435,1585320401323024457),(437,999917328870719671),(438,1585320400316342304),(442,12282388614),(445,136903896260767),(450,135252682399878),(456,3468240117676655296543),(458,1153018272503029917),(460,66527701729336),(461,544994932298260509),(464,68914970526670698939088949),(466,93695551301644764466978838),(469,495455339148927056),(471,193520556302353),(474,13208364209366274596947),(475,963886878959804444),(479,123314344747336098625716290),(480,454914145604223049),(483,1040455223410835663),(484,14899929286),(487,927845989125062799),(491,9076798001590748463238),(492,75264155693717694222860489),(493,1891562427138105370),(494,77379554454056318929191068),(495,8486502191234593251487),(496,66524144902189),(497,532374971835372787531068260406),(498,9076807008792956420254),(499,609140252363733295253490827462),(500,14161526967),(501,12752183431),(504,1035944470648766551),(507,122058542669971),(509,1035945576267456614),(518,66526963736607),(524,1121517267790217412),(525,123160135106767),(526,123160135106716),(527,17613609734229285804612571495567343620),(528,1878056575655551012),(529,61151141169391593562277881641292865553),(539,13577659425540906164297),(542,2150173131189928875084353894891550),(544,262470492037476332793527369759),(548,96765144186972),(549,116558702321757),(550,609138438975003871658447847592),(551,8412679121264435699785),(552,557140121105158536195325837469),(562,6510321716),(563,1842008532686258180),(564,136905574113449),(571,127008962437301),(574,1031427681043259561),(575,544988887534608416),(577,564568365656139100426366263349),(578,604184865318429934079932989608),(580,3726625148993588863017),(581,136354475786428),(582,1121523316110844105),(583,11953940565911451246596),(585,3800452647789267329055),(586,1062977070777794724),(587,97314161860670),(588,135255031505111),(589,28317776298905680239081928889019472716925268705284),(592,3210116305583805448223),(593,3984960646214394224713),(594,136904701190198),(596,9076834035888882778259),(597,3023159),(599,1540282755446136851),(604,15100870713),(605,2150175607069564678944540447924268),(606,1121523315237462070),(614,911197621838663017965268893733),(616,968378385771675814),(617,454914145738219551),(619,436900844458475549),(621,8523427204029648134313),(622,5050891988524083606567816910143541),(623,841832173078940899014577987590),(625,1878101112252096594),(626,46733002711069),(627,127005875314835),(628,4095668126206162124858),(629,136904298913844),(634,8032745358954830512807285652668457),(635,1657385143260422217),(636,105015642783906),(637,55531847475285),(638,117662039064604),(642,17946728118703131949453318724493082665),(647,127008023134343),(648,16040706222),(653,136904701304991),(659,3468402264857574449207),(661,3984879556679472398365),(671,486442091439063069),(673,118209782268051),(692,1585320401323089993),(693,31133566367626358237339689),(695,107606942218116409842016324),(698,17181909224),(699,17180713061),(700,229254953082953),(706,15384998919429366890541),(711,64683287120889959183458354),(712,64685353579603614302142514),(715,1751936540138848260),(716,1153045214363558047),(717,1769950938648330244),(718,1787965337157812228),(719,414377898989256757),(720,1751958533056086060),(721,136904768676021),(722,3121273),(723,74961223046327964568846386),(725,436900847076114492),(727,3514653),(728,3547445),(729,3578920582118912606239),(730,32039670540121858879045636),(732,3547409),(734,3252503),(735,12752183335),(736,3456759799786746229872324207853986988958253086),(737,262470492037476332793191841836),(738,1585320401322614801),(740,3318049),(741,3350817),(743,436900846606352444),(747,3252519),(748,454915245585391647),(749,3350823),(752,1661859052046852134),(753,12752126013),(754,3547433),(755,128452426897000134244352014),(756,27716804702),(757,1783483730447679532),(758,1819512527466643500),(759,1842030525603495980),(760,544988886930522168),(761,14499618272979467206722),(762,136904297996389),(764,14942340130748496445506),(765,14647120165776485146642),(767,2213861519564558639140),(770,274854728687051448666814791724),(772,3383607),(774,1112515566226948150),(775,1878052727767605274),(776,8302030245798761267240),(777,3579091739247865643088),(778,103915527094429),(779,544988886124978205),(781,6288274916704792318260057989103622),(782,64987511364648762835615913),(783,454916894383292489),(786,1153022121733275805),(787,8121016414),(788,12147802196),(790,3252549),(791,1153024869572796561),(792,1153024870982107281),(793,1013431426018992285),(794,3252551),(795,12282355881),(799,463910898491588625),(801,981901280825409620),(803,218259904036963),(804,224307217989731),(805,14610298737421724516418),(806,9187550532977523703905),(808,229254751731762),(809,3984960646211910934569),(810,1396146124611772457),(811,92368775725096),(813,93703115367435460747370518),(814,55531511914564),(815,12581165902558765948969),(816,25569468472),(818,1153058405146722376),(820,6247586343999069434111790217076786),(822,89464237146016167670128678),(823,262473513614020486333089488900),(824,87421711769734),(825,109960961769544),(826,851272696670683189),(827,8486470664937690030214),(828,69294386168025042495487246363901050930),(833,3514721),(834,1108016912255041711),(836,117657543163990),(837,100065357119542),(838,1697887849535676461),(839,123155101302880),(842,208913585365052),(844,66526627987512),(845,77379665184064755805069412),(849,136904768676053),(850,16040648878),(851,140754199961759),(852,1878054926790860850),(853,127008022741087),(856,1531279404482338889),(857,7822131141762257444917),(858,1031448024424554697),(861,227055728476210),(862,51177427936563469323099978280974131206),(864,51177427936563469323099978281175269380),(868,102762605791365006472323078),(872,520002635807234388968430633480711903191046),(873,1117012568181407864),(876,454896551471783977),(881,118209782390950),(888,711654512695975969),(895,136904567234743),(896,3468379733113595944982),(906,1585320400853245984),(912,544983387359059999),(920,5839118409),(927,127008492937378),(928,86871217586206),(936,135252212596908),(938,102266460979345),(940,229254953082957),(943,11437526309087281061919),(944,544968544019210293),(946,66524480462901),(947,1121522765482492051),(951,544991083940454441),(957,11363649243757330972677),(962,210010882039847),(967,117109263745064),(975,186923486978130),(989,140754200355045),(1003,1387163115082653732),(1005,544994933439070225),(1008,16040706225),(1011,229254349103172),(1013,126033652911564389611773957),(1014,2150190453584585897409895756611588),(1016,136905640886455),(1030,140750106321055),(1036,51509734935509093791522631834990166022),(1041,14647106643980540108804),(1051,14610298739071461736514),(1052,12618036868861838114889),(1053,136905574113481),(1054,210013029589023),(1055,1540282755446382614),(1056,104466222489745),(1060,3416421),(1062,3383639),(1064,210013230915615),(1065,3416445),(1066,3121505),(1067,486442092378947664),(1068,25636429886),(1069,23019110462),(1072,93694961032856553415680031),(1073,186923151450197),(1075,3383679),(1077,423385098378190877),(1079,123709488226505),(1080,3121521),(1081,60480388038736),(1083,544987235716882463),(1084,66526762221624),(1086,102266461036706),(1087,3137889),(1088,202317522313264),(1090,140754200109225),(1091,1121523865865715808),(1093,1013431975708008605),(1094,3416405),(1097,92364614303784),(1098,118209782366367),(1100,3449173),(1101,1108009217821393055),(1102,9003024534998502449353),(1103,122060220735623),(1105,846773498512949407),(1106,5637570588),(1107,262470492295739760873408970758),(1109,109956800512052),(1112,127005875388551),(1114,136347495596084),(1115,140754200461527),(1117,46733271130141),(1118,140754200461495),(1120,1121531563521679529),(1121,968384434159239314),(1123,11437256077716543168550),(1124,544966344928829476),(1125,104465886945415),(1127,66524144902180),(1128,1387141124581662756),(1131,3416373),(1132,136349240836216),(1133,210474592351293612112073793541),(1134,17181302951),(1136,14429905031),(1137,56631359103049),(1139,968389382095954055),(1142,3514709),(1143,135254360244403),(1144,3449209),(1145,1612345298024652847),(1146,231979223440635332518559161459754436254229501485137926),(1147,123709488152735),(1148,3383655),(1149,136904701550793),(1151,104464276152462),(1154,60479448416304),(1155,495447641426477104),(1159,8120926268),(1160,20737392700),(1161,208913719271453),(1162,136905708339413),(1164,135254830145749),(1165,25703448636),(1168,15053020599039849799746),(1169,3578920581019199635485),(1172,3449175),(1173,47834460512287),(1174,463922444504809542),(1175,3449161),(1177,3579082725450735730720),(1178,436900845062627357),(1179,3468267139824309649446),(1181,8264843973090645549116),(1183,25636093999),(1187,27985150012),(1188,23690182716),(1189,436899746759016480),(1191,1103508366972870824),(1194,11437260579666835972134),(1195,122060220833975),(1197,1878056576460955721),(1198,436899746758975519),(1199,1153024870243909791),(1200,1531277205324840989),(1203,125356540272694),(1206,3210048751589394915359),(1207,3514697),(1208,210031417851951),(1209,4021795574920528740398),(1215,1013431426018943123),(1216,9076870068535266394247),(1217,136904701649065),(1220,229253879316557),(1221,73753035317191154599559368),(1223,3547447),(1225,13208364209366475923529),(1230,136904701649097),(1231,56631157776457),(1233,59379802611794),(1234,3457018417708290717260125234832200190864277510),(1235,604183958476455246671172452557),(1236,25502195804),(1238,3481969),(1239,4058720595962860273696),(1241,9076834030390989095046),(1243,3481929),(1245,109960827248721),(1248,6715317457704702353462),(1253,1116994974048518160),(1254,135254360342623),(1257,963862685744357416),(1259,28723347516),(1260,25501802541),(1261,3481957),(1262,1855527031841275972),(1263,136905708339381),(1264,122056462196878),(1266,59379936518185),(1267,1013430876867526815),(1269,9003056068993060470893),(1270,186923151482965),(1271,1932097572630618185),(1272,1855538575572377641),(1274,47834460495901),(1276,127008962437289),(1277,463918595878543422),(1280,9187491958685784670262),(1281,186922815889437),(1282,4259907890711128915433778833520477408720232489),(1283,25636429918),(1284,186922681647133),(1285,3137895),(1286,140754200477909),(1288,1121523316177813670),(1289,1387141674538827829),(1290,136905574064343),(1291,136904298913973),(1293,136905708314793),(1295,135252212596895),(1296,1040455223679312073),(1297,135254360244371),(1298,118210789040275),(1301,46734747598877),(1302,71946615370702779837221963597854515206),(1305,127008023158985),(1306,208914457780309),(1307,436895897260122141),(1310,9445759841431925784592),(1311,93694961005834405560000519),(1312,262474421378404452066816032809),(1313,47834058006576),(1314,262470492037476332793527459884),(1315,210012559826975),(1316,16712007905),(1317,274854728576330451827911147564),(1318,1477236208819576902),(1319,262471398990104467996261335084),(1321,68010305438936717872816274),(1322,140754199961781),(1323,16711999717),(1325,3984942626867612516412),(1326,3449189),(1329,6510272597),(1332,25502195772),(1333,3457034751261902909926971083959559114750836742),(1334,11437373169657520111635),(1336,136352931708944),(1339,25637150814),(1340,210013029621791),(1341,12281438247),(1343,24696938576),(1344,229253879078941),(1346,9076811512392852299977),(1350,66526158225437),(1352,7932996253789706584092),(1353,8120942654),(1354,963849490866249769),(1355,1153045213558063263),(1356,1387175209710575669),(1357,186923151433747),(1359,202317388111920),(1361,463918595274309649),(1363,136349240926328),(1364,999903582626308255),(1366,92369513922600),(1367,544988886124961809),(1368,104464276111455),(1369,126458065182804),(1370,945817322658087977592191025183),(1371,25502244924),(1372,66526158168093),(1375,12684566620),(1377,954842291477291049),(1378,59379802570800),(1381,495443793135665183),(1383,136904298651829),(1385,12752224305),(1386,900799095143538729),(1387,1026899886588960809),(1388,3449191),(1389,14429905059),(1390,17181368495),(1393,118211393142943),(1394,208913383776285),(1395,25635987503),(1397,51510039270698930917248289199731695669),(1398,195720251220004),(1399,103064726466712383846277158),(1400,25502244956),(1401,1878056576125411405),(1402,117658348167263),(1404,1531279404348096585),(1405,1603340847884836932),(1406,25636462686),(1407,123158792478816),(1408,1013430876330598559),(1414,12986944728737324982289),(1415,118210252169397),(1418,14430027871),(1420,14429184071),(1422,136349979033720),(1424,15385071001762617794601),(1426,186923084324932),(1430,66526292402207),(1431,14942340134597927993410),(1432,14610298741271156064322),(1436,609136625549358428175966994566),(1437,3579091739247865643040),(1438,126454441304094),(1440,118211661283462),(1441,495449291633688608),(1443,7674683293264038183052),(1448,1585320401457348681),(1449,1153045214095073481),(1450,1153045213558153375),(1451,59380540866640),(1452,8302021208909202718854),(1453,1387141674337476627),(1455,110512194166824),(1456,1031444175731146949),(1460,180324806475793),(1461,3984951630217435586589),(1462,206724830396456),(1463,188022595969046),(1464,1540340480276619286),(1465,123159597596768),(1466,1585320401322639391),(1467,25703522396),(1468,6715371495402135420959),(1469,136904567349449),(1470,13208868674098198011942),(1472,3375225),(1473,1108003719927357575),(1474,14899929223),(1476,135254360367302),(1477,1121527164602982497),(1478,105015575683230),(1479,25636356175),(1481,1098999269787607236),(1483,92362802389045),(1484,1022612828139940435103916417097),(1487,66527835963448),(1488,186923352809557),(1489,1603338098971156521),(1491,136904298971356),(1492,25635971103),(1493,47832514355231),(1494,544966343989166097),(1495,9003074083391570214949),(1496,202315508604967),(1501,117109262975004),(1502,123709958094929),(1503,1013430876867518665),(1505,207262841356356),(1507,126458132217884),(1508,140754200338633),(1509,206716306645045),(1510,6288235297788053273067978110517266),(1512,1585320401457291337),(1513,544987235649757215),(1514,10921017483819506597929),(1515,1040455223410442399),(1516,797203661410721833),(1517,135254360342735),(1519,463926290647785513),(1520,4103783616181501415114185394263097689241886737),(1521,495452590369857609),(1522,17180385329),(1525,1878054926186635317),(1526,136904097587413),(1527,1013428127148531847),(1528,3579091735398031024157),(1530,1387141674337493045),(1532,1387175209375014941),(1533,463901551636160559),(1534,210014103625815),(1535,136904298799273),(1537,136904298971344),(1539,1035941177416278183),(1540,15101141049),(1541,210014103674967),(1542,262472003526792244406432153644),(1543,1121524411662123108),(1545,12617996332616565121031),(1546,210013633863767),(1547,117108591804444),(1548,8412679160296561352741),(1549,1657385142522028080),(1554,206716306628649),(1556,122060220809399),(1557,122060220588179),(1558,11363649243757330972713),(1561,9003056068993060839629),(1562,25300926543),(1565,202317320953929),(1569,3726679198787327926313),(1570,9076870067985173766183),(1572,1720493267437797486),(1574,210013633912911),(1578,1013431976714641553),(1579,136901480038559),(1580,10920756249202126086185),(1581,9076870067984168173734),(1582,208914457813083),(1584,208914457518133),(1585,63140520562491190380812954459311554604),(1586,1387212597199560757),(1587,2150158270771006118243477641109550),(1588,202317522141229),(1589,1711570175923159117),(1590,25300942925),(1591,229254013558861),(1592,134705074331846),(1594,454894352247103517)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bb463089d90a09 0x18c357884910a6 0xa2421484ef01da 0xa5c52b84bd09ba) (w 0x100c54a8ac480c7 0x1c9c03984ef063a 0x310c0a2412f80f2 0x14fa097c373025e)) (q (w 0x18c097423989de 0x295c14b84bd09ba 0x4be06784d680c7 0x3fe07f80790289) (w 0x3fc066851b0e95 0x3fe214812f0e56 0xc764098429089d 0x1cc19bc0290021))) (q (q (w 0x1c2c18e8145089f 0x1374031881301fe 0x18e25e829714ae 0xb0441d852d057d) (w 0x131c4098807046e 0x13ec0a240ff91f6 0x12f403180ff11f6 0x268a18eca57052e)) (q (w 0x1b6c52e84870a42 0x200c27783fd1352 0x3fc07688fb063a 0x18e52b84bd00c6) (w 0x274c42b84031775 0x23ec3c8837309de 0x295c0318799097a 0x1a9415f40ff894a)))) (q (q (q (w 0x14c4342831d898e 0x131c41d83270a5a 0x1e4c1c5861f0f22 0x18c3cc879501fe) (w 0xa5c2528a570aa2 0x22c41214063897a 0x18c00680ff83a2 0x23841a64063852e)) (q (w 0xa8c16284830e52 0x20743cb84ef05da 0xd361a68728858b 0xd3443582590fe1) (w 0x315c40887490872 0x14b429882e107b2 0xb143fb84c71076 0xb1607f800d0746))) (q (q (w 0x121a170c0790e51 0x1b6c2d88a5d0fae 0xb841238a690dc2 0x343cb80ed09de) (w 0xb14402881d01fe 0x76c52b84a5052e 0x251c333406380c6 0xa8c4db82fa81ff)) (q (w 0xc3c02680e283b7 0x276c00d404d9316 0x1524234401b8c06 0x3b400d8c2c852f) (w 0xb162a38b928037 0x132241c3f30b55 0x151423c8b8b1182 0x318a026c4c90aa2))))) (q (q (q (q (w 0x5ac0e4448793b2 0x121c36a88670d76 0x1424283864d08e6 0xfcc20083ab09fe) (w 0x7cc051837310ae 0x13bc21480630386 0x11ce01987f282d7 0x134403816b82d6)) (q (w 0x2014401800d1016 0x5aa252c4c91492 0x132452488051016 0x2dc4508416b801a) (w 0x5ae0b58806897b 0x24a41038103097a 0x98c37786e9131e 0x12943a2883d0116))) (q (q (w 0x292440288030852 0x18c00681c30992 0x14b40908050840f 0x81a252c4c908d2) (w 0x5aa103c4a500ee 0x219c60584ff1716 0xa5c00689130daa 0x201410387251006)) (q (w 0x21ca0b5c4c91492 0x13fc27787f306e6 0x295c1938807091a 0x2014103844b02d6) (w 0x154448a84c91492 0x81e531816b8992 0x26a214bc0330fe9 0x187c15184ef0202)))) (q (q (q (w 0x25743a3804d1026 0x114c031829706e6 0x5ac10383a307fa 0x4065248810809b) (w 0x296a103c821028d 0x16c435d81e90902 0x91c2c086e10daa 0x81c0b542978812)) (q (w 0x13408084c91492 0x13bc06a404d8992 0x1f8425980b081ab 0x154419380e30d4a) (w 0x14bc1b08a570b46 0x13426484690a5a 0xa8c5b5834c8163 0x221c1ec84ef0fee))) (q (q (w 0x3409080b11306 0x11a42d18a570a5a 0x13240b583a3009a 0x295c32e881c809b) (w 0xb6c40e87f70546 0x2c652b806303e6 0x38e0e185b11859 0x70c090c2a30035)) (q (w 0x18c50b800d02d7 0x13c411f81bc86c3 0x15f413485810866 0x7cc0518263107a) (w 0xf6637786e10386 0x7940f3823f11e9 0x2554100810b0102 0xf64134898f0b62)))))) (q (q (q (q (q (w 0x28c414874b04c6 0x1b821ecc1c303e6 0x295c1ec89a901c6 0x285c006800917ae) (w 0x27342ec43d980c6 0x14bc1ec87390f32 0x2c450a8bd70972 0x295c02680630aa2)) (q (w 0x141c24340b18012 0x214c4d68bb10a2e 0x13bc37386eb0722 0x1ce43ce8799107a) (w 0x20f21ecc1f30146 0xd843a189f110ce 0x340048bd700c6 0x2042334361942e))) (q (q (w 0x141c10080eb061a 0x42c4c785e5027e 0x2b5c1c886ef120a 0x1d2c34d8263107a) (w 0x70c1ec83611052 0x34212843f06ca 0x2f5c25c8ba708e2 0xb6c0518593142e)) (q (w 0x2452b806303e6 0x70c5cb801a86c3 0x1fdc18483d98546 0xfd41b0881d0f2e) (w 0x2c41f78409080a 0x18c0f982db14ae 0x102418440b1809a 0x20743cb83d90782)))) (q (q (q (w 0x70c14b834c86c3 0x131c01689df001a 0x1342a883610fee 0x2c4408838b00c6) (w 0xa5e52b881d09de 0x621a6c1c30035 0x2e9c21283bd0692 0x12741d383ef07ea)) (q (w 0x199c357838b0ffa 0xd34154865f1642 0x13bc25c81210fea 0x152400681c3133a) (w 0x18c2c985510ae2 0x18bc02186f88033 0x794045823b0e72 0x182c31e85b10cb6))) (q (q (w 0x2435885790cc6 0x1e443ca82a30386 0x344ce84b90032 0x164c2a885710a92) (w 0x13414b80b100c6 0x19e42188a048033 0x16c44c4884d10ce 0x191431e863b131e)) (q (w 0x290c25f82c105f2 0xe540d883770332 0x2374495874b147a 0x154424e823b0c2a) (w 0x1cac00481f30146 0xe2c03181c306b2 0x191c41b86c88243 0x7cc051888d17d6))))) (q (q (q (q (w 0xbe41dd858c8553 0x18f437382010693 0x28f41bb82a90c16 0xd64414892b1486) (w 0x6a41c581c30596 0x484140828704b2 0x1fe42968549001a 0x221c3cc84c70ae2)) (q (w 0x154424e87bb1026 0x12e42c980b100c6 0x6600c804d052e 0x2c652489151009) (w 0xa041438259092d 0x1c02090c6d90476 0xa04606882304b2 0x8ec122823f0bd6))) (q (q (w 0x28c09086d90a12 0xa7c153880b03e6 0x70c25c87930036 0x18c2b88549001a) (w 0x164c2a88a0d0fe6 0x59c20b803c852f 0x2e340ca8643037e 0xa04143872507a6)) (q (w 0x914123823f0b86 0x1b6428485070476 0x200c5eb83c70242 0x70c00d829f052e) (w 0x1fcc2978549001a 0x15c44058793100e 0x7cc0518551141a 0x131c00484c100c6)))) (q (q (q (w 0x6e02684b90b26 0x2e5c36c824705c1 0x1ec006403d8f2e 0x201440e803d0243) (w 0x6405884c10036 0x6602680630aa2 0x28c10082170409 0x143c149401b83e6)) (q (w 0xf61cb82c500e6 0x7cc0518245083d 0x1fe40d088068163 0x6562f186d882cf) (w 0x1c43a082e707c9 0x114c39c8195001a 0x4400e80c08343 0x29a20dfc071045a))) (q (q (w 0x70c0f285b10dc2 0x9fc11d81bf001a 0x18c2a881a106f6 0x1e4a0d0c019009a) (w 0x1c644ad820580f2 0x70c49a8c2d0f22 0x163437785b10dce 0x143c00f8c5a842f)) (q (w 0x8b6038801105ce 0x1cfc2128217001a 0x96411882178012 0x1340f982db0aa2) (w 0xf2118c01900c6 0xdcc562874507de 0x15443a184ef0496 0x214c24342878012))))))) (q (q (q (q (q (q (w 0x138428383f30802 0x241456288a50d5e 0x8e627782390a3e 0xdcc4dd844f0fe5) (w 0x28406042398472 0xa43aa805d0022 0x8e41fe8ac51376 0x1cfc21281a909de)) (q (w 0x1f84143821704c2 0x154411881a10352 0x1340f982db0146 0x17600c80630012) (w 0x1d141cb82bb0119 0xb8c57187430496 0x154402e830f0632 0x7cc16d801908a6))) (q (q (w 0x17652b804d00c6 0x1e4c03b80e30019 0x100c1fe803d0e4a 0x1bbc004804d07de) (w 0x18c00c805d10a2 0x18c02e842f0bb2 0x219c0e4403d8032 0xc8c1c684f30cf6)) (q (w 0x5f4309885708b6 0x59c3a5873f084a 0x7cc05183a307fa 0x1fe41b988290012) (w 0xe5c287820e80bb 0xf402e8807011b 0x1340f982db0032 0x112a01ec06314ae)))) (q (q (q (w 0x13fc11640a180ee 0x1b5443386ab0b12 0x201a071c0091352 0x1ec05080e300ba) (w 0x154401e8b97001a 0x18c0f982db0032 0x1b7201eca57009a 0xff4277857d03b6)) (q (w 0x298c00c405d86e6 0x3b449181d28143 0x22ac3c881c3172e 0x1343fc801900c6) (w 0x1fd405087f314ae 0x65440340a1807a 0x204a071cb970f26 0x38c11b8795032a))) (q (q (w 0x2e5c0cc81a30582 0x14b4006831d057e 0x245441d89df064e 0x18c2a880a1098e) (w 0x295c01e8019009a 0x75402e88128143 0x295c01e801900c6 0x6bc06840e38142)) (q (w 0x163428f8461148a 0x1b7c43389ad0d06 0x121c5d586d50dba 0x171c2848429172e) (w 0xeac27085070be6 0x100445281f30146 0x10a442b840307e6 0xdcc071804d00c6))))) (q (q (q (q (w 0x28605084ef0032 0x2e5c60c892309f9 0x200c03d800d0386 0xf402680630142) (w 0x13600c80e314ae 0x4409780290e15 0x3403c80730e56 0x201c409807b0852)) (q (w 0x38c52b803d009a 0xa8c3c940198032 0x25fc14a403d8f22 0x18e0058010809b) (w 0x1ee20b897f0822 0x2cba007c00f00c5 0x141c4b9406389e2 0x15f413e858a8143))) (q (q (w 0x7cc05186df0dda 0x219c476816301c7 0x19c14941678cb2 0x14aa033c3b107da) (w 0x141c522417d89de 0x420cac4f107f2 0x15dc332419980de 0x645ff87fb0b26)) (q (w 0x2ce20780b28343 0x21cc36a837105a9 0x11d428084ef1352 0x115411581a6835f) (w 0x281c62681af0802 0x76e28084ef08ea 0x15d42b8854509a9 0x18fc37c42178032)))) (q (q (q (w 0x1d5c1ca824f0352 0x1ce400c879b0592 0x1e6c164809312da 0x155410b422b8032) (w 0x164c176822b0f16 0x8b603b800c8457 0x59c501422b8456 0x10c40068a550f16)) (q (w 0x24b428084e5086a 0x1e6c164838b0126 0x6411587190812 0xe0421f80f48457) (w 0x8c65a9847108da 0x1e5211bc2530019 0x164c1154239916e 0xdfc01280348457))) (q (q (w 0x96236846f0c22 0x1844129cb610761 0x111c20a8024850f 0x15d426a828706aa) (w 0x151c50685990a6e 0x164c00c822b0f26 0x154c10b402585da 0x164c17680250f2a)) (q (w 0x8ae5e48798804b 0x1e4400c879b0bea 0x3d2012c593004a 0x8aa0a4c5930292) (w 0x9439c859309a6 0x2a12115c2b90f16 0x8aa14ac553072e 0xa543ca847107de)))))) (q (q (q (q (q (w 0x1a4a115c59306fa 0x1e642778afb0556 0x52405986b50536 0x1ce400c879b0456) (w 0x2ce15c878b004a 0x216c377835f0789 0xb24045843910b2 0x98c00c879b0126)) (q (w 0x9439c85930472 0x1e4415c878b0a8e 0x8c410b40b38166 0x1b9c540871900f6) (w 0x164c00c879b140e 0x342a980b30f26 0xbfc6384149942e 0x15d445b846f042e))) (q (q (w 0x522115c5530b26 0x52611584250886 0x22f42a285770f31 0x2de400c879b0b26) (w 0x2cc3c980250e72 0x7c2012c1490f2a 0x8ca059c0fb04a2 0x1c6406786f90052)) (q (w 0x943cb807100ee 0x94531879681f7 0x8ae1c486128293 0x154c5c283cd084a) (w 0x841fe81490f2a 0x139438c806f0022 0x943cb80fb001a 0xb43c883730126)))) (q (q (q (w 0x139438c806f0022 0x943cb80fb001a 0x1d9c1eb40fb8126 0x154c00c80290062) (w 0x6bc5bd87988293 0x1e6c3ce878d0f22 0x274a0d7c3fd0032 0x14045a184250292)) (q (w 0xff400c879b0eae 0x52607d80250f2e 0x96411d8437035d 0x21644a58c4d13a6) (w 0x1e6c2808b431816 0x26b433d88670032 0x1be41bc84630d02 0x1e5c1fe80fb0292))) (q (q (w 0x1a0c38a40fb804a 0x10b421385c301c6 0xff42808b4317f6 0x526014878e81c7) (w 0x1be20d7c0fb0409 0x6bc38c80cf0292 0x3ec3c980250f2e 0x10945f689d2835f)) (q (w 0x1e5c38c84031686 0x1e400c879b0a02 0x9407d8793035e 0x3ee5bb81da804b) (w 0x1e820d7c5b117f1 0x158a0edc0250006 0xc3ca42058126 0x8ce16c8ae28463))))) (q (q (q (q (w 0x2e41a1860f0b85 0x116c194817504ca 0x15f42c6869908ba 0x1a0c362885307fa) (w 0x1b0c4338a790d9a 0x116a05cc42f0ac6 0x19a11cc343085a 0x10bc5e94067913e)) (q (w 0xa5e2808b9e852b 0x31b421a8261039d 0x2ff42c48b9f02c6 0x1b0c43386c510a6) (w 0x22343cf429f8ac6 0x8c43c942a78d8a 0xaee16481148557 0x2db215fc0250f41))) (q (q (w 0x235c36282c5804a 0x70c38c824703ca 0xe8c049889300f2 0x1e840b0889285ab) (w 0x109443b42d9804a 0x340388657170a 0xb6449583450f2a 0xb6601287a10126)) (q (w 0x8fc1a58a4f0d91 0x255454c858d0316 0x263c2d8888d10ce 0xf8436786c50d86) (w 0x2f4a16dc563173e 0xb6c3c882df162a 0x195c49580150f2a 0x1bc03b8793001a)))) (q (q (q (w 0x1e8416c871900f2 0x1e74049878d004a 0x9c183407784c6 0x9e61481410792) (w 0x5062848ae70a39 0xb66195836f05f5 0x1c9c16dc2470241 0x198434a42ff80f2)) (q (w 0xbfe218803705fe 0x320c4c1890bcd 0x85400641f183e2 0x936126800c842b) (w 0x1fa128c2510019 0x1c4006407f83ba 0xc1e2a4800c80e3 0x3218cc54d0019))) (q (q (w 0x2c3c00641d183a2 0xc8e314800c863b 0x320fdc1fb0019 0x3e4006432788fa) (w 0xca62d1800c81f3 0x169a0c2c1850019 0xcf4006434d83ba 0xd7e0ee84e2867b)) (q (w 0x5ea0a1c1430019 0x7742c8417b83ba 0xdbe23b800c86c3 0x321b8cacf0019) (w 0xd4c006437d8dc6 0x46608c800c86a7 0x3214cc2990019 0x90c00640a98152)))))))) (q (q (q (q (q (q (q (w 0x7760ee84848487 0x320dfc1bf0019 0x64404400d8166 0x9ec40d40b3901e) (w 0x20407580b084f7 0xb4c4aa8a99119e 0xf1601682988757 0xf1e016806f0d11)) (q (w 0x50a1ebcabf064d 0x26a20a1c8150996 0xf5e1eb88130b4a 0x50c23a850102ad) (w 0x23e432587f50c6a 0x1b143618c350af2 0xc9c40984ef0abe 0xfd420283b7046e))) (q (q (w 0x1f6440b83d70812 0x121a0a1c4b91006 0x13bc61a8a3512e2 0x1b0c43386c510a6) (w 0x1d640abc6cb135a 0xf962af83d98d8a 0xfb640187d9102e 0x1484504806f076d)) (q (w 0x8343448103094e 0x140442c82591196 0x223425c89f9102a 0x1b0c43388f90d8a) (w 0x50c1f688130abe 0x10cc22041439006 0x86c08c441f8876 0x31920a1c1430f86)))) (q (q (q (w 0x10de2b186cf0b62 0x30d2220c7610f85 0x1f6440b8aeb0af6 0x14a227c6cf131e) (w 0x26c1b180c10056 0x9fc420887d036a 0xd8e5d081bc80a7 0x1d1c029825910f2)) (q (w 0x1b1444687d9102e 0x1dc41f086c310ce 0x158c08c81c306c2 0x14e3e181431006) (w 0x20f413184330379 0x113c2be84f100a6 0x214c3ec8441047e 0x158c36188670d8a))) (q (q (w 0x1f0c08c843707c2 0x14e40b88030286 0x163421bc34b0879 0x219c02f44418b16) (w 0x17e36589ad0d86 0x25cc2bf8171027d 0x9fc0d4805f148a 0x1b3c2f287d9102e)) (q (w 0x50c2b186c510a6 0x10141fa80530f2a 0x1f0c12d826104b2 0x200c20483b7046e) (w 0x30d42bd8a9882e3 0x96c0b883e1149e 0x1f0c3ec881704c2 0x50c2b186cf0b62))))) (q (q (q (q (w 0x263c1d541719006 0x8b42b186cf0b62 0xedc02987950f86 0x219c0b884410812) (w 0x114c0a185630d86 0x200c1fa87d9080a 0x1d417c4171902e 0xe9c15685c10686)) (q (w 0x46446780eb075a 0x98412d85a10c56 0x1f0c3ec881704c6 0x219c44686cf131e) (w 0x5d4366896f0d86 0x26a402987950b02 0x214c0b8857d09e2 0x50c40185630d8a))) (q (q (w 0x1f6440b8362855b 0xd8e433858d02ea 0x2e8426f814d0271 0xd8c463810b075a) (w 0x162c2c685150a0e 0x16042be84f1055a 0x263c3e187d902e2 0x1b14429888d0d9e)) (q (w 0x200c2b186c310ce 0x14e02987950286 0x82a09cc0eb119d 0x1fac0f5414d95ba) (w 0x5c636785b10d8a 0x14b408183390929 0x394276851d05f2 0xddc211813d0536)))) (q (q (q (w 0x6c40218bad0fb6 0x1b3c2f282ed0aba 0x1b2c4d686cd12de 0xbe2105c12d0ace) (w 0x205423c813d188a 0xab627f85010a26 0x2e7c12c85bf0279 0x25bc36785e5055a)) (q (w 0x121a156c5670d9a 0x17c1568a3501b6 0x55c40986cb135a 0x159c3628853016a) (w 0x121a06dc8170fb2 0x1b144298a35186a 0x293c12e843c855b 0x10ec13987468673))) (q (q (w 0x185433a86950672 0x109412c827f0476 0xab428a8589173e 0x1dc440b81a915ce) (w 0x2d436188670fb2 0x159c362885313b2 0x13644f58a9e86c7 0x14d42ac80e5102a)) (q (w 0xd8c06d813f0a52 0x13940ab83b71026 0x1f6440b855d08a6 0x1b3c2f282ed00a6) (w 0x214c05a86cb135a 0x200c0a185670d8a 0xeda06dc119025a 0xf5c1938409046e)))))) (q (q (q (q (q (w 0x1b1440185791026 0x36c3ca81430ace 0x18dc30a415780a6 0x14545cf825904fe) (w 0x205c0d48ae7055a 0x1b0c43387d90ee2 0xddc0178706864f 0x205419385010a3a)) (q (w 0xedc1f6881309b6 0x36c3ca815709ca 0x1b2c42989ad016a 0x200c17685670d8a) (w 0x7aa029c0530286 0xf1c1db40db81ce 0x1fd40a1880309ca 0xf143fa414380a6))) (q (q (w 0x281a029c0530286 0x11c421283ef1236 0x20620a1c38108de 0x7c18b415784b6) (w 0x1dc40298317841a 0x16041238726864f 0xc7a1b1c3ef082a 0xe06280881509ce)) (q (w 0x1f644b9839b09f9 0x284a1d5c5090a0e 0x16c41d583c5847e 0x140440a836f0d9e) (w 0xeae40880530ac2 0xc9c5b082f50761 0xf4c17f858d04b2 0x152c1b783630756)))) (q (q (q (w 0x219c362885300a6 0x15841c087950d86 0x204428088150ab2 0x1c9c590807c85eb) (w 0xbd440980fd09de 0x1f6440b83810f2a 0x20442b086c500a6 0x88c5738c6680fb)) (q (w 0xe6461a851918ba 0x1b2c4d686c510a6 0x1b0c4338589173e 0x73a17ac56118da) (w 0xbfe21e825d04ca 0x31c039801d0d11 0x10cc21d82fe864f 0x96421283270e8e))) (q (q (w 0x1f45cf858918da 0x1b14361885310ce 0xe8c3ec88170ac2 0x1a2203ec81100a6) (w 0xbfe1068073003e 0x1cc18f84b900f9 0x204a03ec81100a6 0x20542a283278aee)) (q (w 0x206c00c8593117a 0x114c03ec81100fa 0x406267810086c7 0x114c03e87650f85) (w 0x170a1c0c0530242 0x214c51a8a4f15e6 0x152c12943ab89de 0x10244078253872e))))) (q (q (q (q (w 0xc4c187858107de 0x1b9c4298a69105a 0x10a42f4430f8b1a 0xe5c4738010878f) (w 0x14cc03343d780e6 0x10fc3be84990a52 0x1d32033c3971442 0x2464212844517a6)) (q (w 0xac40c283d70f92 0xf5e1cb889d0a52 0x19e5df8067001d 0xac420c83d71065) (w 0x19e519839700ce 0xc42158c2df1711 0x14a415880730122 0xac60338397113a))) (q (q (w 0xb7c43780970015 0xe5c0618010812f 0xa4a061c0730562 0x30c29483b1012e) (w 0x19c1cb80730122 0x98c5cf40678562 0x103c437800e8187 0xa7a033c0670826)) (q (w 0x158c36188671816 0x70c10d82028527 0x9d46378a44853f 0x290408686a1035a) (w 0x10c421a8501029e 0x7b612381ec8563 0x73216fc835028d 0x29e427a41cd8856)))) (q (q (q (w 0x1abc3738089014a 0x292a1ebc4390cce 0x10e42c48a7905e2 0x20c16188a687db) (w 0x24a441f8c13077a 0x214c4ec83ed0dd2 0x10141fa82a507ae 0x10e41c588630752)) (q (w 0x293c1ed80e08107 0x29e417889d9017a 0xd4436f883f02f2 0x23b444c884d10ce) (w 0x136c3d080830cb2 0xbb421c899f1066 0x20e3f788350766 0xdbc4198439133d))) (q (q (w 0x8b439940838106 0xe2c1e0840901c3 0x12e424442c3905a 0x20b416181470f42) (w 0x73441288350106 0x73600187cf0107 0x156c3c3833d0429 0x8563e781cd1036)) (q (w 0x38441684090cb9 0x2dd2161c82d0546 0x85416143a98196 0xe0c01f8b46842b) (w 0x15430e86d3006a 0xe7c3c3849917b6 0x7643a8815902aa 0x1cca02ac55b11b2))))))) (q (q (q (q (q (q (w 0x84412c8b1d17e2 0x154412842f0ab6 0xbb446c81d9016e 0x7343e7881b11c2) (w 0x56605e895480ab 0x21e08580870405 0x5660e181590405 0x17020e6c06f0621)) (q (w 0xb0e1d383ad065a 0x5da188c2470701 0xd9c22d81778282 0x219c34189ad0afa) (w 0x1b34365823f10a6 0x157c48786c50d86 0xc9c40a438186e6 0xc9e40d85930032))) (q (q (w 0x109428e83651805 0x17742f285e90d72 0x96414281a9027a 0x4342c984b904ea) (w 0x1e54229807d0f86 0x206c00c88150a02 0x206c22983270202 0xff427784a28203)) (q (w 0x8d2193c3fd01f6 0x1c9c4018235819e 0x1bc03987071376 0xac18f802f0532) (w 0xa6608088110066 0xc7e08084651021 0x14040d88379135d 0x20540548707019e)))) (q (q (q (w 0x1e5408088110032 0x2a618f881b0532 0xbfc3e18b9717e9 0x6440a885904b2) (w 0x219c40d88030532 0x244c37086d50b62 0x2a40808811048e 0xc7e086827485ff)) (q (w 0x2e5c0e180a70b1d 0xef617f82990152 0x22ec1b081350641 0x26b437f87f51836) (w 0x244c19386dd1026 0x1f6440b8501048e 0xa643ca8019102a 0xef43e183a3014e))) (q (q (w 0x204405482ff07fe 0x306a054c81b0202 0x2ac42f441358bc2 0x1e440142ff8daa) (w 0xef605487270643 0x2a402b80d101c5 0x17b42e4810d0b66 0x1f641de83fd04d2)) (q (w 0x96c0e181011022 0x2fec3ca8501063e 0xa645cb8019102a 0x2b1202bc8171036) (w 0x6c41bc890500c6 0x9a42f680570e0e 0x2fec12d83bd07fa 0x70c5cb8501063e))))) (q (q (q (q (w 0x40440887d9102e 0x6440a82990f2a 0x7e406340579036 0x18e137820d04e6) (w 0xdcc06e842515ea 0xc9c40986ff0fea 0x6440a87d9102e 0x20441fe881b0532)) (q (w 0x2a439383210202 0x2a4116872681c7 0x15e07187c300ae 0x86c0c5818f02b9) (w 0x38e0d5851d0153 0x15c03c8bf90e4d 0x46608c80568203 0x1f3c38881b11481))) (q (q (w 0x57641a881b1066 0x1b020c7c2470e39 0x39c075852301d2 0xa2a073c1eb03ca) (w 0x4cc3c740e980e6 0x1b0c4338a070f36 0x1e2c4ab84250ac2 0xc5a099c09305aa)) (q (w 0xfb43c5873904de 0x102c1fc832f09e6 0x3f416d890f0732 0x1e343ab879d0e32) (w 0x24c2b086c310ce 0x7e603c81330f2a 0xc140fc8149070d 0x1e6427783a08293)))) (q (q (q (w 0x6141d8854b00f2 0xcc404981f90c22 0x2ebc3cc41858292 0x1c6416d80fd03d6) (w 0x1e343ce80790242 0x24c2b086cf0b62 0x14bc0a483350662 0x2eea0a4c1850a7a)) (q (w 0x15843c6879d01fa 0x13b41cd41858126 0x1e438c812102f6 0x152c15b82870a7a) (w 0x184418981850f32 0x5ee0a4809303f2 0xe6c39c84f107d9 0x1e74090822913b2))) (q (q (w 0x219c36288530f1a 0x52404985610d86 0x3c1e981330f2a 0x5265dd81f902f6) (w 0x165417e814d0f15 0x1e343ab879d06a2 0x274c2c682590aba 0x81436188670766)) (q (w 0x1e442b483f30f2e 0x8143668683060a 0x1c640a487970242 0x1b1442981211226) (w 0x5260a48797040a 0x1e520bdc42f14f1 0x145a099c1490266 0x4cc15f41499242)))))) (q (q (q (q (q (w 0x942b087a08267 0x24c50386e911e2 0x7e65278698830b 0xfa4108806903ad) (w 0x1ce2034c5570f16 0x964034883d17ae 0x1d5c5e8879710f2 0x1a0c36188670556)) (q (w 0x1e4c3c885670d9a 0x1e6c00c87a10266 0xbca034c093030a 0x1e8404982e909fe) (w 0x643d082ab0032 0x289459c41d78266 0x195a003c557000e 0x130c23c800703ea))) (q (q (w 0x1a2003c2dd0aae 0x1a60c2879b03ae 0xdba0c2c2711551 0x1e841fe878d0702) (w 0x75e09987930032 0x11e425b81850899 0x58c13e418583ae 0x1e2c0c284ff173e)) (q (w 0x1ce4361886703ae 0x158c213842d0566 0x1e3404983fd085e 0x1e442ab8069084a) (w 0x1e4c00c87a1000e 0x28d421b41858266 0x1e343ce81ef05ea 0x214c27683b300d2)))) (q (q (q (w 0x1c3c885670d8a 0x643d081330f26 0x1ce20ebc0b70126 0x1de3c581d700ee) (w 0x7bc17a85090559 0xda428b41d78ace 0x1dc0eb836e83eb 0x1e443c680930f3a)) (q (w 0x1e4c00c87a1000e 0x12d416081850266 0x1de276855708f2 0x1e440498bc30ac9) (w 0x12d416080190f42 0x1c03b84910536 0x30a203bc55708f2 0x1dc2978069084a))) (q (q (w 0x98c063873883af 0x674367898f12aa 0x1e2c09485630336 0x40c03b831903ae) (w 0x10940498981096e 0x1e842ab847900d2 0x226c39c40778032 0x155c094c78b04c6)) (q (w 0x2e7c29781850f2e 0x1e84049807709fe 0x1a42128c290032 0x5540ee41d78a5e) (w 0x11ac1ab8c330a22 0x1e5c23c8069084a 0x5560eb8077030a 0x6162ab82e307cd))))) (q (q (q (q (w 0x96428881a5018d 0x13fc5cf82630e72 0x1e2c00c87a10126 0x1a42128133030a) (w 0xdbc0eb8077000e 0x12c41e4407782aa 0x556137820d084a 0x8fc468817101e5)) (q (w 0x121c2fc89730ba2 0x1ce4219843b1752 0x1e7405a89d902aa 0x1b3c2d8847b0f1a) (w 0x1b0c43386c510a6 0x4cc3c980930ace 0x1a41b780190f42 0x8b40a5407780ee))) (q (q (w 0x159c362888d0a4a 0x1e4c00c87a10126 0x1aa42f940f38266 0x5c08b85d50522) (w 0x3ca08bc1ff0402 0x24fc1a581170386 0x1e343ce80b5173e 0x263c24e806908f6)) (q (w 0x219c36288530d9e 0x1e4c04985670d86 0x1e2c00c87a10266 0x35c5f540f380ee) (w 0x1e741f085eb0c8e 0x1e8404985670d8a 0x2da40d940d78f16 0xf444b982c100be)))) (q (q (q (w 0x1b344b78389071a 0x2d04113411789e6 0x5408b86510382 0x159c36284790eae) (w 0x109406281330f26 0x98c39c80d70632 0x155c003879104b2 0x17ac32381530bee)) (q (w 0x643d082f509e6 0x1a42c3878d0126 0x3cc12d82610f3a 0x127423d80770f16) (w 0x1945928a4481af 0xe3c0e5865080cb 0x35c03282a50b3a 0xbd427985eb0c8e))) (q (q (w 0x11ec3c6879d016a 0x1b14429888d093a 0x24c2b386cd12de 0x4cc3c980070f22) (w 0x1a42c380190f42 0x1e2c079825b04c2 0x25cc27b406580ee 0x1e5c213842d01af)) (q (w 0x161c130825b00ca 0x26b403b878b01e6 0x1c3c885670d96 0x1e3404980190f42) (w 0x26b406b400780d2 0x943d082050d96 0x14043c68427085a 0x10945de40658f36))))))))) (q (q (q (q (q (q (q (q (w 0x7e206bc06900ef 0x145c0d4816f0bc6 0x162c12c80d70a3a 0x14043c680930f3a) (w 0x219c03480650f2e 0x157c36589ad0d86 0x1e4c003879b0f42 0x1b344b781070266)) (q (w 0x9403487a10abe 0x1ba447882c480cb 0x3ce3cd85010b16 0x9743c583df0e71) (w 0x109417680f304b6 0x219c4d6814081e7 0x814083c6c30d96 0x45e1b980250f42))) (q (q (w 0x1e842af80d7020d 0x3cc03281170f2e 0x1960128069000e 0x222c07a867116b1) (w 0xcfc21d873917de 0x1e44034842518aa 0x2ea419c406580ca 0x21642798065087a)) (q (w 0x1e5c38c850105ea 0xff420283d50812 0xecc034878d0f3a 0x1e4c2b086c310ce) (w 0x1c3cd80930266 0x98419d878a80cb 0x2b4c28e40d784b2 0x1b2c4d689e706ca)))) (q (q (q (w 0x1e5c12c80930ac2 0x10ec18640f38e72 0x2cbc07981078866 0x88c06b85ed0bde) (w 0x1e742808c6d10b2 0x1b0c43384250f1a 0x15f42c081750476 0x24c2b086c510a6)) (q (w 0x1c3cd806900ca 0x4cc3c98231057e 0x23cc06c4007857e 0x155c1b7812880cb) (w 0xa740de80650f36 0xeb41c48521071a 0x223447c88671412 0x1b1436182490482))) (q (q (w 0x1e343ce85630d32 0xc3ca800707de 0x1e44049871909ca 0x4cc3c980250f42) (w 0x255400b82d280cb 0x110c1728aac802f 0x943d080030f2a 0x19420b841101ea)) (q (w 0x19600381330f26 0x1e441f7878d0701 0x1e5c01287a1000e 0x1c20e822d00ca) (w 0xa9a032c0650266 0x140462681a70a42 0x67c27882e90f36 0x1e743ca841b0566))))) (q (q (q (q (w 0xbb400383ef0f1a 0x219c47c806508a6 0x1e8404985630d86 0xc0998793004a) (w 0x4cc3c980250f42 0x4cc0ed879280d3 0x105c20880f481af 0x1e0348797000e)) (q (w 0xd4c2b08a810d89 0x24c38c80250f42 0x36603281330f26 0x1e5406c886f000d) (w 0x194034879701ae 0x223401e856e800f 0x1e4c2b386c51092 0x1e643c880930266))) (q (q (w 0x1e642778b5f000e 0x293201ec2bf000e 0x1582032c2fb0682 0x1c3cc809301fa) (w 0x943d0879d0f1a 0x12003c03d0e32 0x2552002c6d30032 0x98430488670f0a)) (q (w 0x2f84294820a804b 0xd3a01ec12d0aba 0x219c1a1850b086a 0x39c3f682cc80d3) (w 0x148c0e281c701d6 0xaca049c1e503d6 0x27043e040d787fa 0x1f0400187c281b3)))) (q (q (q (w 0x1f0441e874481cf 0x206c4cf883281e7 0x1c212817e81eb 0xa40158b850e12) (w 0x140408bc02d0fee 0x2072094c019103e 0x8dc49d413385de 0x556412814b8476)) (q (w 0x14bc2a080e503e1 0x1c287821d027e 0xc64099416f8056 0x1b3c2f2816e8267) (w 0x209413f81a90abe 0x554094831d0f8a 0x1a0aac8050252 0x9fc5ec81718056))) (q (q (w 0x1f140aa881f0296 0x20140948825063a 0x7c4072813a82ab 0x159436785e50266) (w 0x263c0ff81c10612 0x87408685650d9e 0xb43fb802b000e 0x4ce094882504b2)) (q (w 0x4fc0d880290e11 0x159407286cf0bca 0x7c2072c129104a 0xb9c2ab831911de) (w 0x101c03285b482eb 0x2be421087e701de 0x3940ba881d0546 0x22344b7822d0e52)))))) (q (q (q (q (q (w 0x8742b286c50d9a 0x4cc40f8821002a 0x4a4412802d0fee 0x1960b8880502aa) (w 0xb9c25f853d0799 0x7c1be40e58aae 0x48412180650f8a 0x4a4412814b0232)) (q (w 0x90c0908119100a 0x1c4c43b871c80cb 0x1d1443b87c081df 0x4a625c80ef151a) (w 0x1ccc3a98263061d 0x13ac11d81290f9e 0x140407288328253 0x6c41bb890709fe))) (q (q (w 0x1d4c1318801000e 0x7c27587110f9e 0x2e1421284450052 0x39601688e10056) (w 0x1bf40d8805f0d91 0x17e362888d0f7e 0x21e45ea82630e99 0x4ce015800702de)) (q (w 0x17c09981a90891 0x219c0798afd0812 0x158436786c30bca 0x2c09480e501de) (w 0x111421f80070972 0xa401584250886 0xb44708b85045a 0x484121801500ca)))) (q (q (q (w 0x26ec22d400b8232 0x8422583c9084a 0x1b3434180350242 0x1c10e822d0ac2) (w 0x17e01482428043 0x2c08c83530042 0x196038868a8043 0x94401a85950c61)) (q (w 0x19456d831d09f2 0x1c72072c55d08a6 0x1efc37e8aaf045a 0x394014801f06fa) (w 0x1960168064803f 0xdf418e826d07c5 0x7c016806515b6 0x7e00581190042))) (q (q (w 0xa2420682390b81 0x1b0c43386cf131e 0x10343a140218ac6 0x39619e831c80cb) (w 0x1c8a032c0650fe5 0x42094c7f307fe 0x52e03881338056 0x3ec3fd401f803e)) (q (w 0x20043fe87f90032 0x5562a98a1a81f7 0x38410a8263146d 0x48440783531002) (w 0x11431c40e18ea6 0x14242dc82d700b2 0x24cc34385070a02 0x6c40678463135e))))) (q (q (q (q (w 0x1ccc1ff80290e22 0x20041b980b7002a 0x8b4005801f06a6 0x2c03888d901c2) (w 0x484407814b000e 0x2cec079401f803e 0x1bc422f867b10ce 0x1b2022c9bb0896)) (q (w 0x6fc06088a302be 0x1094006804504d6 0x2e142a08389073a 0x44072801d0602) (w 0x4dc1a9807109aa 0xca42a98121045a 0x7c02f8019060e 0x2e00581190296))) (q (q (w 0xc0738b2d0e89 0x9ec407401f8766 0x1fca00fc3b3003e 0x11655980b317c6) (w 0xb2436188f90449 0x22ac02cc5010abe 0x2c0018323005a 0x302415a88aa80bf)) (q (w 0x9844b982f503ee 0x21640b18435076a 0x23e44338a07182a 0x484001880b0512) (w 0x17c3e08b810a02 0x17e090800b0006 0x1c40082c902b9 0xa24015802d0052)))) (q (q (q (w 0x1c4008849d0766 0x1d4a036c00b00be 0x20c16f842503f6 0x1b40168801133e) (w 0x4402f800b116a 0x934529405f80e2 0x9ac4af80c70182 0xb426a801d001a)) (q (w 0x24424e822d0056 0x14e452480710022 0x17c2c983070ae2 0x764cf800a801b) (w 0x1d3c39e82b10e89 0x1c25c801d0872 0x17c1b881210512 0x7600582c9001a))) (q (q (w 0x1d2c3e3892b100d 0x2c07b801d01f2 0x17d42c983710242 0x1d2a00ec00d00be) (w 0x2f240038ad71596 0xd9400e88850062 0x164c2fa800d07ba 0x8b41d9850100be)) (q (w 0x22aa006c00b0242 0x484402835311c6 0x6f200ec00b001a 0x303447c8867030e) (w 0x90432c843109e2 0xb244cf89a30492 0x1fdc2048a2b1406 0xe2c53188210e52))))))) (q (q (q (q (q (q (w 0xd4c006822d0512 0x22c2006c00b003a 0x13a40b3401d83a2 0x2944d185270862) (w 0x2134204838b15ca 0x23b436f865910ce 0x1ccc144805f9406 0x20cc00e87cf045a)) (q (w 0x200403888d9001a 0x2364016800b0006 0x76038800b0006 0x201455780290e09) (w 0x74014832280db 0x1c25c8be080e3 0x201c18c802b06ee 0x1b4038870501fa))) (q (q (w 0x1b2c2f2896f135a 0x22ac2af86cf0d9a 0x202c452828906a6 0x74191800d0166) (w 0x17c3e4401d8242 0xd4c3fd828906e2 0x6439681211012 0x2c006822d003a)) (q (w 0x1d340e88c568057 0x10240ea83a90f92 0x1fec501888d0cfa 0x1cb4090880906a6) (w 0xac40f800b045a 0x2e00e8019001a 0x70c0038b97045d 0xa8c5cc89dc801b)))) (q (q (q (w 0x14c42a283650e56 0x1a9c2aa88bd07ba 0x1cb4391871d0592 0x761d983a30032) (w 0xae21c811b1071 0x189439e87bf0f92 0xe2c00c8137072a 0x1f241c5802a80bf)) (q (w 0x18fc37e402b8032 0xb24015873d049e 0x6409b87bf0f92 0x155404782168057) (w 0x7402f81a90056 0x1caa00ec019026e 0x662015c72d0aee 0x2f24015805f805a))) (q (q (w 0x1fda00ec019003a 0x15dc40e8bc91546 0x6dc31287090352 0x7440f87c50e52) (w 0x765318019026e 0x742c98a630e51 0x10e4031874880db 0x207c4cf8147084a)) (q (w 0x18e2c988210032 0x18c038caff0fed 0x164c0368a630f8a 0x7600589f5003a) (w 0x742fa892b0e95 0x1044fa802a80c7 0x2c00c813700c6 0x10652484cf0b26))))) (q (q (q (q (w 0x24ac06a81510e99 0x29242c98041181e 0xe2c00c81370016 0x1065318207003a) (w 0x1c416482b1133d 0xa2440f88210e52 0xd640038a630032 0x70c1c58041172e)) (q (w 0x9da036c00b003a 0xd7c30481e702ae 0x4f42ef85dd11ae 0xa24086800d010a) (w 0x2e5c1c582cb03e6 0x1c6003800b0386 0x1abc09f84cd0085 0x290c15485df0c7a))) (q (q (w 0x1c4417870d06ee 0x85c23d85450a6a 0xe5412781a909aa 0x29242c98019026e) (w 0xe2c16582ed00da 0x2c00e81c3172e 0x218a041c041000e 0x9644fd8aef106e)) (q (w 0x1c441181a9050a 0x36086800d0592 0x64144872d0e5e 0x236c036859306b2) (w 0x1045cb81c3000e 0x1c6005838b003a 0x20c3a6874f0019 0x6414488db00e2)))) (q (q (q (w 0x2e5c25080070716 0x7400581c30082 0x18a006c06d0b26 0x2e5c25087431792) (w 0x7400581c30082 0x18e006806d0b26 0xac0b6807b174d 0x645e4814316aa)) (q (w 0x293a015c5f50b26 0x16043fe8a41059e 0x18540cb82ff13b2 0x6a4031802b0e46) (w 0x96c14082850476 0x14045fd831f04b2 0x1c00c81370512 0xe2c0208b9706b2))) (q (q (w 0x164c005801d0386 0x1fea015c00d00da 0x34015872d00be 0x640208b9706b2) (w 0x2c00e81c30716 0x1fdc1fe80fa801b 0x5540d0855d0066 0x2c1448b97003b)) (q (w 0xae2ae800d00ae 0x3402b82890039 0xb40e6401d8aba 0x2b2020c019026e) (w 0x275c30585af02b2 0x1cac12380cb1502 0x2f7c40e874b07fa 0x31d44134063821a)))))) (q (q (q (q (q (w 0x2412031c0630e5a 0x26ec56a806d884a 0x1d9c3398029170a 0x643fb87fb0a02) (w 0x282c0a74071800e 0x209a03dc501140e 0x109403d8a9102fa 0xe7c51183cb0582)) (q (w 0x8cc00780110082 0x154c00c802d06f6 0x2dec003800b0386 0x15c015801d00e2) (w 0x18a020c55d001a 0x1c45bd804100be 0x64005801d000e 0xac2ae800d00ae))) (q (q (w 0x91c1928bf4803b 0x292429783008057 0x154c00c801d142a 0x762ae800d00ae) (w 0x17d4020c3270f89 0x2dec0f087c90f8e 0x7410480190512 0x17e2ae800d00ae)) (q (w 0x1efc47087670021 0x3402b801900be 0xcda00ec01d0aba 0x1f2202fc0190ece) (w 0x207a020c2090082 0x253c0208bdf00ba 0x85c26a85930ae6 0x640058289025a)))) (q (q (q (w 0x157400680570aa6 0x10623d801d05da 0x17600c87670265 0x172031c0190ecd) (w 0x1574006805705da 0x10600e8041000e 0x15142b9822b0601 0x154c00c80dd104e)) (q (w 0x1042ae800d00ae 0x1c600e837307fa 0xbb4041cb850069 0x1c4212805d00be) (w 0xbb42ae800d00ae 0x151450a4071803a 0x21600c881f104e 0x85c2c981170021))) (q (q (w 0x1c4042850100ba 0x7417680630082 0x157400680570aa6 0x760998006801b) (w 0x1062a980190601 0x18e35183970601 0x11ca038ca6d1349 0x15c524880511c6)) (q (w 0x340598155099e 0xb4403840858aba 0xf1c03d81130bba 0x2e5c13a82890852) (w 0x1c60038501021a 0xdcc561806d0105 0x15c5bd87f300be 0x164c402850100e2))))) (q (q (q (q (w 0x214003800b1016 0x5143e0855d0166 0x2f9413a405f801a 0x15c16485011482) (w 0x17c5e488b70fe6 0x2140038b97021a 0x202c00582890a8a 0x5143e0855d0166)) (q (w 0x15dc403405f801a 0x342ae80b300be 0x11402e805680db 0x13bc32980070032) (w 0x201c00581450f82 0x20142ae80b300be 0xcc006806d0b26 0x201c2778653000e))) (q (q (w 0x2cc0a287c100be 0x36006855d0016 0x11600680730265 0x6450a80270f89) (w 0x2dca013c00d0a8e 0x3a02ec7c507d6 0xccc39e840f152e 0x1742c982b9174e)) (q (w 0x109401380570872 0x157442c8a0704b2 0x1af2013c045001a 0x1ca412381e90262) (w 0x148c084810f00f2 0x1fdc1648993095a 0x2c144882101d2 0x63c049405d801a)))) (q (q (q (w 0x12e450087cb00f2 0x34144805d0572 0x2b6437785b10a02 0x1c4248ba30dd2) (w 0x1b9c42989d9008a 0x18a013c00b004e 0x6401380570aa6 0x1a8a013c00d0aba)) (q (w 0x34020c3970082 0x214c3568c6a80bb 0x23e40d689730b86 0x290421a84310d42) (w 0x1fdc164807b095a 0x1404144882101d2 0x235c5fa405f821a 0x53c1dd8a0680c7))) (q (q (w 0x182c35086e70406 0x8ec031810d0a02 0x15c02f85930502 0xc7c12c825b00ba) (w 0x9c0e18b9717f6 0x1404006800b0aba 0x1c72013c045000e 0x3a43df405f80f2)) (q (w 0x1c6074800c80db 0x1b9c429891303a6 0x17402b8c0b11c6 0x15740058501004e) (w 0x1e40064027801a 0x100c4f786de80f7 0x15c03d872d1226 0x207c2ae800b00ba)))))))) (q (q (q (q (w 0x643fd800d0572 0x17600680e9004e 0x1a0c2b4804100ad 0x2c48984030dbe) (w 0x1c43fd800d0aba 0x345e380270032 0x2f1a020c0270032 0x303c534807b848e)) (q (w 0x263c42982010972 0x22c52386ef0dce 0x20e0e1801904c6 0xd2002c9a70009) (w 0x1054237804f06fe 0x13540028355088e 0x20c3a68599008a 0x164c50680570a6e))) (q (q (w 0x10440f8a151492 0x9c02e87c900e2 0x151c2ae80190016 0x238433b4005801a) (w 0x661dc82f6801b 0x38c315829f091e 0x3b406485970162 0x26b4366896f01d6)) (q (w 0x1b3c4c78a3f0d96 0xe4c10d81c3184a 0xa243b2818d047e 0x9e61286cf0b62) (w 0x70c2f586470ca1 0x204535404181da 0x13e0168b1c808b 0x15e278840116ad)))) (q (q (q (w 0x1a32026c6330099 0x2439f405d8436 0x20e28480a080e3 0xc7a042c21902d5) (w 0xb3c034408f8432 0x24607580c880d3 0x1a050c1830459 0x6d400340a58372)) (q (w 0x2c62628006815b 0x1a017c02f000d 0x47c00340338066 0x1e08e80068167) (w 0xd2060c12d0255 0xc1494035825a 0x32e10c81de8193 0x4206ac0b30419))) (q (w 0x5042e140e18a86 0x38e200842d08aa 0x19a2072c50303e9 0x13b42a584790162) (w 0x3b6534857f105a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,8120885333),(2,249),(3,100616522227752),(4,163),(5,52),(6,1035946126091026615),(7,14631420108),(8,1196166),(11,93696215411453565665189895),(12,12101455971155679150103),(13,6287809439160762819127105703559172),(14,1196072),(15,1117009268035534935),(16,3925095869221217972815254487254693226547175468),(18,1860017436121014319),(19,2454434031627416625377368712060969),(21,382836758343491613),(23,1187880),(25,1646632),(26,109960827551785),(27,15099961385),(28,47189744013587044282383003897085272081),(29,9076843046387410387110),(30,61151141169385846626064633675685109777),(32,567608602364078326462591771223744233938981),(33,180324806459409),(34,28320028682337508638121747119796708268039727144966),(35,126457260597391),(37,999912929481711761),(38,8302030241950000717958),(39,136352932012152),(40,10537189460),(41,1013427578130604118),(42,9150125539249365631007),(43,56631359045709),(44,824225259175206985),(45,12282282143),(46,1697923583663579181),(47,117110202613788),(49,1878034033720877109),(50,7822320294047863545928),(51,123709488275657),(52,227056064061519),(53,71282305708000763784584952374337380381),(54,117110202761270),(56,15503966423),(58,25636233287),(59,123709822853201),(61,1035945019129176117),(62,117660025880662),(63,116558702723125),(65,499959488062177338),(66,3726625148993521754153),(67,93693817303195486557298695),(68,119998505593084561550729220),(70,15503909077),(71,4058747601066272399401),(72,51509734987502575441508606129801043986),(73,487335526858812054641160536120630352117801),(74,126032804361338648038465565),(75,1013428127350202503),(78,9224385467181551575197),(79,75566055071188231870718099),(80,5792822628031729827895),(81,1491011),(82,11879686184),(84,544996581498593327),(85,202315508588585),(86,11879702568),(87,1008911332173152286),(88,128108608659496),(89,127005875298344),(90,25502064717),(92,36573917189982056488566815),(95,8191322730068435927174),(96,1035923583015108649),(97,544996031809904671),(100,36574064804468142322942007),(101,4605525851245855042953837031893310962013454340),(105,231979223440663917566649083371293077455485437705601028),(106,127006345191464),(107,544994935049986104),(108,7822239228153448603702),(109,11363464596172608741417),(110,463924094242095184),(111,911157118285149348113598971920),(112,118209782268038),(113,63478100987936485030799331005573840940),(114,1657384043413102665),(115,963886880704634934),(116,1745097),(118,63144577396029511487906212645976817704),(119,55011954666220988299411484),(120,107605761594955099930009605),(121,14094267335501262078036),(122,9150621006130030821449),(127,23019094076),(128,11364158236829101252661),(131,15053020597939398524959),(136,1052357243690873970226949931055),(138,1022627332297918447693611843624),(145,1477234009796354121),(146,127005875339426),(148,7822320292946741272648),(151,436900844458450961),(154,33249039036546164302618662),(156,544965795038699525),(164,1010270297291044993458242273346),(166,1153025970493735069),(167,13208364209364596613161),(169,1769972931565568044),(173,544966344928829469),(176,66524144902173),(178,6004321182253668927822846178148357),(180,1783520567308533806),(184,1105960),(185,1711537186949996589),(187,7748791625410659822565070710784058),(188,210012559884319),(189,210013230948383),(192,180333262274633),(196,70621525095416336825116922681294708774),(198,1387175209375014948),(199,819740898182479925),(200,32040297805993102333558828),(201,55531645943868),(202,2251617368973865241415669722218525),(204,1286278),(215,1950125162796326941),(219,1153022120793710737),(228,945818230016643569305791160364),(231,63140479972913182513134442649026510894),(232,12282388532),(233,117111410720796),(240,14430052535),(241,11363446580124630491177),(246,208912913965085),(247,66525621461062),(254,124825649622825273462874167),(260,7181353014),(262,12752183462),(263,1745030),(272,544988887400448032),(281,118211393167519),(282,3579051200252001624081),(293,9076766413716831510601),(297,8449599697538193727694),(298,1108007568553730207),(299,8121073758),(307,32038858770779428822024222),(309,105014904504479),(315,11437445230550093045801),(316,113260906135695),(321,1117015865642418352),(324,67),(326,7221384601927126756510013545693188),(327,4464548966683512340512),(330,544988884917198879),(331,66527366201400),(336,299615040998977464972867985452),(340,567608602364122900465251564097202676998150),(343,11953940565911115702276),(345,66527701991480),(349,1022627332297918447693813170216),(350,24025817155),(353,31060366557168185373083195852162999512685491879966),(357,215426352508435134311181918215),(364,208929221615689),(365,14294687773),(368,123159597285404),(373,1035941177416278150),(376,25636356143),(382,2454434034650100140823362748735541),(385,1116992766971650089),(389,15503909065),(390,15053020595190753755202),(392,8301998670015780790301),(394,1878054926522163219),(397,11437373172956122243091),(405,25501999173),(418,544982287847432221),(419,544966344928829485),(420,115464517229166592596099095),(422,74961222938221778007662642),(424,227054990254153),(430,1540287703517159497),(432,64685353471478738324987954),(433,123709420920918),(435,1585320401323024457),(437,999917328870719671),(438,1585320400316342304),(442,12282388614),(450,135252682399878),(456,3468240117676655296543),(458,1153018272503029917),(461,544994932298260509),(466,93695551301644764466978838),(469,8458027278539588310483258397016108),(471,193520556302353),(475,963886878959804444),(479,123314344747336098625716290),(482,169328750559285),(484,14899929286),(487,927845989125062799),(492,13909322468668545187893),(493,1891562427138105370),(496,66524144902189),(498,4464589502929254760501),(500,14161526967),(501,12752183431),(504,1035944470648766551),(507,122058542669971),(509,1035945576267456614),(518,66526963736607),(527,32040039443471537736613919),(529,61151141169391593562277881641292865553),(549,116558702321757),(552,557140121105158536195325837469),(563,1842008532686258180),(575,544988887534608416),(577,436900847009005628),(579,7707583076475975388282831354896430),(581,136354475786428),(585,3800452647789267329055),(588,135255031505111),(589,28317776298905680239081928889019472716925268705284),(596,9076834035888882778259),(597,3023159),(599,1540282755446136851),(605,2150175607069564678944540447924268),(616,968378385771675814),(626,46733002711069),(634,8032745358954830512807285652668457),(636,105015642783906),(638,117662039064604),(647,127008023134343),(673,118209782268051),(693,31133566367626358237339689),(700,229254953082953),(706,15384998919429366890541),(717,1769950938648330244),(718,1787965337157812228),(719,414377898989256757),(727,3514653),(728,3547445),(734,3252503),(737,262470492037476332793191841836),(738,1585320401322614801),(740,3318049),(741,3350817),(743,436900846606352444),(747,3252519),(749,3350823),(754,3547433),(756,27716804702),(757,1783483730447679532),(758,1819512527466643500),(759,1842030525603495980),(760,544988886930522168),(761,14499618272979467206722),(764,14942340130748496445506),(765,14647120165776485146642),(767,2213861519564558639140),(770,274854728687051448666814791724),(772,3383607),(774,1112515566226948150),(778,103915527094429),(779,544988886124978205),(781,6288274916704792318260057989103622),(786,1153022121733275805),(787,8121016414),(790,3252549),(803,218259904036963),(804,224307217989731),(808,229254751731762),(810,1396146124611772457),(822,89464237146016167670128678),(823,262473513614020486333089488900),(833,3514721),(839,123155101302880),(857,7822131141762257444917),(861,227055728476210),(868,102762605791365006472323078),(872,520002635807234388968430633480711903191046),(873,1117012568181407864),(876,454896551471783977),(888,711654512695975969),(896,3468379733113595944982),(912,544983387359059999),(920,5839118409),(936,135252212596908),(943,11437526309087281061919),(946,66524480462901),(951,544991083940454441),(957,11363649243757330972677),(1030,140750106321055),(1036,51509734935509093791522631834990166022),(1041,14647106643980540108804),(1054,210013029589023),(1055,1540282755446382614),(1060,3416421),(1062,3383639),(1064,210013230915615),(1065,3416445),(1066,3121505),(1068,25636429886),(1072,93694961032856553415680031),(1075,3383679),(1077,423385098378190877),(1079,123709488226505),(1080,3121521),(1087,3137889),(1088,202317522313264),(1093,1013431975708008605),(1094,3416405),(1098,118209782366367),(1103,122060220735623),(1121,968384434159239314),(1124,544966344928829476),(1127,66524144902180),(1128,1387141124581662756),(1132,136349240836216),(1133,210474592351293612112073793541),(1136,14429905031),(1137,56631359103049),(1144,3449209),(1147,123709488152735),(1148,3383655),(1151,104464276152462),(1154,60479448416304),(1155,495447641426477104),(1159,8120926268),(1160,20737392700),(1161,208913719271453),(1168,15053020599039849799746),(1175,3449161),(1179,3468267139824309649446),(1183,25636093999),(1188,23690182716),(1194,11437260579666835972134),(1200,1531277205324840989),(1203,125356540272694),(1207,3514697),(1208,210031417851951),(1209,4021795574920528740398),(1223,3547447),(1236,25502195804),(1238,3481969),(1241,9076834030390989095046),(1245,109960827248721),(1253,1116994974048518160),(1259,28723347516),(1260,25501802541),(1264,122056462196878),(1266,59379936518185),(1270,186923151482965),(1274,47834460495901),(1283,25636429918),(1295,135252212596895),(1298,118210789040275),(1301,46734747598877),(1302,71946615370702779837221963597854515206),(1314,262470492037476332793527459884),(1315,210012559826975),(1319,262471398990104467996261335084),(1329,6510272597),(1332,25502195772),(1336,136352931708944),(1339,25637150814),(1340,210013029621791),(1341,12281438247),(1343,24696938576),(1344,229253879078941),(1353,8120942654),(1356,1387175209710575669),(1357,186923151433747),(1361,463918595274309649),(1363,136349240926328),(1370,945817322658087977592191025183),(1371,25502244924),(1372,66526158168093),(1388,3449191),(1390,17181368495),(1400,25502244956),(1406,25636462686),(1408,1013430876330598559),(1414,12986944728737324982289),(1418,14430027871),(1420,14429184071),(1422,136349979033720),(1431,14942340134597927993410),(1432,14610298741271156064322),(1438,126454441304094),(1448,1585320401457348681),(1453,1387141674337476627),(1463,188022595969046),(1465,123159597596768),(1470,13208868674098198011942),(1472,3375225),(1473,1108003719927357575),(1479,25636356175),(1487,66527835963448),(1492,25635971103),(1493,47832514355231),(1509,206716306645045),(1510,6288235297788053273067978110517266),(1512,1585320401457291337),(1513,544987235649757215),(1515,1040455223410442399),(1519,463926290647785513),(1525,1878054926186635317),(1530,1387141674337493045),(1532,1387175209375014941),(1534,210014103625815),(1539,1035941177416278183),(1542,262472003526792244406432153644),(1547,117108591804444),(1549,1657385142522028080),(1557,122060220588179),(1558,11363649243757330972713),(1562,25300926543),(1565,202317320953929),(1572,1720493267437797486),(1574,210013633912911),(1580,10920756249202126086185),(1584,208914457518133),(1588,202317522141229),(1590,25300942925),(1594,454894352247103517)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xb6c07bc0790e65 0xdc005859301da 0x263c2d8885310c2 0x70c37786e701ea) (w 0x7c52382630872 0x20043e787530016 0x2a00fc5931036 0x58400540ed8436)) (q (w 0x305c3a240f5803e 0x14a07cc0031756 0x3d407c80fb89fa 0x25ca07ac01f01da) (w 0x63c2bf858107f2 0x141c42980790e3a 0x95c362826504ba 0x2c21c855f1526))) (q (q (w 0x3d43e180e70e7a 0x73a00fc0a3003e 0x974270850710a6 0x95c36283f90816) (w 0x10e42af890f1526 0x3f61f5801081eb 0xc144845301e9 0xdc368410f848e)) (q (w 0xa2400a817107d6 0x43a089c0730022 0x44c359874505e2 0xc0538247156e) (w 0x49c1ba40a793b2 0x43e2ac820d0422 0x5e42f4825907f6 0x219c00187450872)))) (q (q (q (w 0x5e412c80fc822f 0x1e4389811980e6 0x214c43380a7022e 0x1b3c36286c30b62) (w 0x7c229807d0abe 0x5e459e858a803f 0x2cc53b820c814f 0x3d438e411790ce)) (q (w 0x7c14080790476 0xa2405d847f0f8a 0x10e417880030f82 0x86c1d9817904b2) (w 0x7e2af86c310ce 0x2ee4ec82d90b85 0xbc405d801f16dd 0x25bc53c8afd022e))) (q (q (w 0x214c426886706a2 0x157c36286c30d9a 0x7e21c821f0512 0x1efc05dc1171701) (w 0x87c10d8439003e 0x3d6039801c803f 0x7c00181178e8a 0x10e408b401f843e)) (q (w 0x40b241178176 0x5a2044c5d70112 0x13d45fe81250a12 0x10e453c8afd0112) (w 0x1c4a044c1f30012 0x16543798913036e 0x44c2a584230e92 0x242ae8a690e96))))) (q (q (q (q (w 0x219c36785b10bca 0x26b4366896f0d86 0x214c4ec874f0d96 0x305a089c55f0d8a) (w 0x2243a28113048e 0x1b3c2f28289022e 0x1b0c1a88867109a 0x2262af86cb135a)) (q (w 0x3e639e816101f1 0x2f41ed83f900bd 0xb642fc40bd96de 0xbc44ec85ed017a) (w 0x29e457e87c102f2 0x22407c84390ebe 0x2134433835112de 0x1b34478898f10a6))) (q (q (w 0x157c36786c50d86 0x22600f80030512 0x219c5d581190f7d 0xc3f985630d86) (w 0x7e00f80890e86 0x219c00181191011 0x1c843e4855f0d86 0x29a00fc01f0e9a)) (q (w 0x23e443384ad14f6 0x1d0c164855f0d86 0x140424e86270872 0x86c0644089803e) (w 0x1404144874f0e7a 0x189a044c089003e 0x7e00f80890872 0xec25b81a30419)))) (q (q (q (w 0x22605984790077 0x26ca053c8e10331 0x156c10683e91706 0x3e6003820c817b) (w 0x44e10d807d0f85 0x3124212810316f9 0x140447c8867140e 0x45e02380c68207)) (q (w 0xd6c60341198792 0x47605980e08237 0x150c108819b0181 0xcc3fb411f83b2) (w 0xa840fe8b9e8243 0x86c1f081210592 0x20942af86c30f8a 0x2dca092c00b000a))) (q (q (w 0x1d24137820d000e 0xc342ed82bb0872 0x1f74164835d03de 0x213400188051042) (w 0x20942af86c300d2 0x48409281f3000a 0x201407487f6800f 0x48600288250006)) (q (w 0x4fc08481ad0b85 0x208407588d10276 0x91c5ad41098fba 0x1e400a872908ce) (w 0x7bc186810916e6 0x1f7409082c906ba 0x179400188051042 0x1a442686cf0b62)))))) (q (q (q (q (q (w 0x1c10f855f0d86 0x1e0058005104a 0x9bc3a484390175 0x1c40f80b3041a) (w 0x2ba05dc005104a 0x158c361886702f2 0x84c12c81d1043e 0x2be40f8559041a)) (q (w 0x844084c1d90d1d 0x5e412c80af024e 0x157c36188670ab2 0x2094003881f0176) (w 0x49c0844121800a 0x1441280bb015e 0x1d2450f8007103e 0x1c40f85590242))) (q (q (w 0x2ee11f81e4815f 0x56c17041098386 0x209405787c501da 0x4860058805000a) (w 0x945f581090321 0x4841c5800b07c2 0x16c4003882108f6 0x158c36186c50d9e)) (q (w 0x209405787c501da 0xb844024007800a 0x15f42bf8a4f048e 0x1b14429882109de) (w 0x941f08007103a 0x3b43ee85630d86 0x2bc3e28005104a 0xf0c3bd88228213)))) (q (q (q (w 0x17ac084843500ea 0x213436785b11042 0xf84003881d10ce 0x158c36180250386) (w 0x2bc3e287dd01da 0x70c05d8005104a 0x3b42b186cf0b62 0x1441280af0f8a)) (q (w 0x62c33640078016 0x63203ac1ab1102 0x1c40840af8026 0x289408d8c2a800f) (w 0x3b613182768177 0x2faa084c24717e9 0x914337411b871e 0x86c3b288cf078a))) (q (q (w 0x22605880888243 0xbe2060c19d0181 0x17c2092c369058e 0x46c2ce4127847e) (w 0x2a6411f85eb0c8e 0x6ac12f81888237 0x263c36581050152 0x70c10f85670d9e)) (q (w 0x2a43b7811a8153 0x1b14144898f010e 0x1b3c2d881e30272 0x2a60e1821f0ace) (w 0x46e0e5838f0d75 0x302095c21d1191 0x70c0f140238046 0x4b611f85808183))))) (q (q (q (q (w 0x882098c02f0de1 0x16a099c3730896 0x1bc00e41378166 0x26ea099c1330277) (w 0xbc3814141805e 0x4ec39181290b8a 0x4cc2af86cd0d06 0x4ce13780f88253)) (q (w 0xe120a1c2eb06d5 0x4207cc55b01f2 0x51603786c9002a 0x29120a3c26f01f1) (w 0x512091cc690246 0x2234366868306ce 0xff461d855f0d8a 0x5162af86cb135a))) (q (q (w 0x51407c826f00c9 0xeb4057859a8297 0xa2400b8bcd0b76 0x5e54d81c30436) (w 0x96c2c389730a2d 0x109c217801704c2 0x263c1d98459085a 0x1b1444686cf0b62)) (q (w 0xff42af86cb135a 0x50422d41518512 0x52c3df83fd02a2 0x5142af86cd0d06) (w 0xbc38241418252 0x9bc3a280cd028b 0x141c12b40cd81f2 0x202c22b83f305fa)))) (q (q (q (w 0x944b940f98faa 0x1f54213857d025a 0x86c36288530d86 0x157c366868306ce) (w 0x3343e080f916a2 0x1b3434187f30252 0x1c72066c1410abe 0x6041b540f99572)) (q (w 0x22341d383890283 0x157c366896f0d8a 0x115c22c80f9084a 0x50a0a5c0cd0252) (w 0x4cc38183890096 0x33c4b0813704de 0x3e40a587230e86 0x1b144468425085e))) (q (q (w 0x12e09480cd0abe 0x3663df80d916a1 0x1a0c06c81470261 0x334025855f0d9a) (w 0x28c091404b8252 0x26b4366896f03e6 0x10b422c8bcb0d96 0x26b461d8587084e)) (q (w 0x37a06ccbcb0d96 0x3643fe8723019e 0x5c130825b0b0e 0x16c44c78459085e) (w 0x26b4362888d0d9e 0x12c1fe8bcb0d96 0x3661d98129019a 0x1ac22d83730e45))))))) (q (q (q (q (q (q (w 0x7cc05180d915fa 0x1b3434186c310ce 0x33402583fd1796 0x1c9406781448097) (w 0x12e09480cd0096 0xd9c1b9817717a1 0x1b3434186c310ce 0xacc2b386cb135a)) (q (w 0x28e1fe821f024e 0x28c3df880d00c9 0xff448785950476 0x12c14484530aba) (w 0x12c14480a280cb 0x35c19680208147 0x16c41d683a702e6 0x2234366868310a6))) (q (q (w 0x87c2b386cf0d8a 0x28c3fe83fd0766 0x306a032c04b00ca 0x170a051c5090356) (w 0xf1407180cd971e 0xa240b9840107e6 0x1b1442986cf0b62 0x28c40586c310ce)) (q (w 0x1b2c4d680650fe6 0x35e025821f0ace 0x336217817b0199 0x3661bf8383001d) (w 0xe7424c85330139 0x36e12280da813b 0x722009c013055d 0x19ec429886713b2)))) (q (q (q (w 0x110c12940df8cfa 0x279452740e3887e 0xf14049857b01ca 0x16c456c89ad01b6) (w 0x281c37786e90dd6 0x36e28486048127 0x2431280a509f1 0x3e607a880e81cb)) (q (w 0x2c72091c02f0e21 0x4c6399812982e2 0x203a099c42f0925 0x1ccc1fe813780f2) (w 0x51641281438806 0x3d440784090261 0x15fc041814e8263 0xf2413b82c104b6))) (q (q (w 0x38c30488f90dc2 0x2fd441685fd0b62 0x20cc00687cf0ad6 0xdc14483ef011a) (w 0x19c1fc82470262 0x51e0a28409101e 0x45c3a9414b81ee 0x109412c82630792)) (q (w 0x20cc2808093011e 0x1f3c01b88350512 0x20040a5880f014e 0x4c40a281470e66) (w 0x3041e281908127 0xe442d88beb020a 0x1d4c41e86ef0dce 0x1c41c488f7084a))))) (q (q (q (q (w 0x24c24e850f05ce 0x4c401b8835005a 0x2c740a280a70f9e 0x2002049c1470e66) (w 0x2f7c04288330616 0x29c3e781310126 0x52c40781470e66 0x4c60048bd68127)) (q (w 0x17aa049c0050125 0xe20a2c23f048a 0x8c26840398a0e 0x8e023836b0a82) (w 0x51e437809d0da5 0x52e2ad844504a9 0x5464378499001d 0xe520aac00904d5))) (q (q (w 0x2430a41578012 0x576004862482b3 0x11420afc009036d 0x240a641638012) (w 0x2600488c2829b 0x436280810d0269 0x28e32a84ab0145 0x372011c023018d)) (q (w 0x8d40914135884a 0x3d4407882506e6 0x1f3a091c7331002 0x281c42c8c4d0976) (w 0x20d4419800d00ae 0x23440083730fde 0x1ccc48986d510ce 0x1b744d680ab104a)))) (q (q (q (w 0x209440083731226 0x50418141658e66 0x28ac27284250712 0x1a0c0b2880f17a2) (w 0x244c36d86df125e 0x2094399824706e6 0xcc091c1231002 0x596074880e8283)) (q (w 0x117c0a7cb19029d 0x23e408186830f9e 0x6c428e86ad0d6e 0x24c0188711019e) (w 0x29c2067c7330a02 0x20cc067810386f2 0x33e41281230282 0x5060e182191859))) (q (q (w 0x33e091830b019d 0x1f3c181891117e9 0x45c47b4123848e 0x2f43e782630ea6) (w 0x21645038259084a 0x20cc2c086d510ce 0x109403840bd8126 0x4c43a9883d022f)) (q (w 0x24c2c086d510ce 0x15407c4167848e 0x2f4098875302ce 0x203a07cc2471002) (w 0x52c3a9808d00aa 0x1b842d881090f9e 0x3e401b80bd0b02 0x1ccc4008093048e)))))) (q (q (q (q (q (w 0x48c01940bd819e 0x1ccc05e81e10126 0x5640aa8280817b 0x2960ab80ad014a) (w 0x4a405e40ad8b2a 0x3e60d8810c819f 0x272c02481590505 0x31404d80f90e22)) (q (w 0x37412c8425018e 0x24c3e78303011e 0x209405e850106e6 0x9bc09a80228093) (w 0x20041b980930092 0x8e4128833019e 0x1543e7800d101d 0x33c01187530266))) (q (q (w 0x3640088251066 0x8e58a806f0011 0x17a433d810308b5 0x209405e80930046) (w 0x462006c833001a 0x9641318753088a 0x29c3e78501011e 0x20cc06780bd001a)) (q (w 0x111444581468047 0x1404131808e8093 0x20cc06780a70f9e 0x3401180490ea6) (w 0x37c5e8400d817a 0x194405a838d165e 0x2f2011c1c310a6 0x1924011404980f2)))) (q (q (q (w 0x4b405185ed0bde 0x1fbc04988530b0a 0x70c181849d106a 0x92c05e80a70f9e) (w 0x2f42011c00d0aae 0x34011867d022e 0x20944008049101e 0x4b40224023819e)) (q (w 0x263c2d888530402 0x24dc37786e70216 0x45c13181c3107a 0x4c401b87cf0ea6) (w 0x1fbc04980cf014e 0x2f4011800d106a 0x8c185800c8047 0x38c209800e801b))) (q (q (w 0x96408c40238886 0x36002800c808b 0x109c597892100ad 0x1564059803a8093) (w 0x2d4201dc4790162 0x15e201891310aa 0x1c4441e887f1619 0x206c2148801005e)) (q (w 0x3940a6408f801a 0x2943a9808f0f9e 0x10a42ca80570e66 0x2004229800d1036) (w 0x24e4a48b50811f 0x20fa047c033011d 0x21c4055409b81fe 0x1cc452240a393b2))))) (q (q (q (q (w 0x24c24184010146 0xc0c1b984290e02 0x200441a87ef0f9e 0x562053c00d1036) (w 0x332055c80d15ba 0xebc284867b10ce 0x1d4c0d48711120a 0x29c055815d02be)) (q (w 0x120c05187330802 0x165421480570126 0x3440d88350fde 0x23c400837308a6) (w 0xff4214809a811f 0x26e07b880e8127 0x206c0498429025e 0x23c0188711001a))) (q (q (w 0xb403988d8811f 0x15c05287328127 0x206c22985950852 0x206a053c801001a) (w 0x20b2058c00d11c6 0x35401d82590326 0x1f3c40080b11066 0x29c3a9842b0116)) (q (w 0xcc047800d1036 0x15c2e7809a8077 0xdcc006881b0852 0xff42cf40579002) (w 0xec10c80e9101e 0x43c419403b80ae 0x219c2c68a0704b2 0x1f3c0a185810daa)))) (q (q (q (w 0x3440d84290076 0x4f408280908077 0x4da02bc1b1027e 0x1ccc006881b14c6) (w 0x206a01dc03b048e 0x3d4407800d13ea 0x6a045c13b0e66 0x182c31e86e70692)) (q (w 0xddc3988aa30552 0x236c16580850362 0x12ba00dc1c30716 0x96c28e80570b0e) (w 0x182c2ef86670d5e 0x2a8c05182a90036 0xb2c04281b106ee 0x6e39881c30716))) (q (q (w 0x147c2c081950635 0x1b8407580cb0a3a 0x17fc0518609135a 0xddc2fe86030b62) (w 0x91c3888bf50362 0x1cc3998aa718ea 0x206c41a87ef00f2 0x20940458037001a)) (q (w 0xa458e40578076 0x203c1a6801b0e22 0xdc40d883500ae 0x200401d88250116) (w 0x6e3e781c3001a 0x241c37785091459 0x543a9843902f2 0x3f401a825904de)))))))) (q (q (q (q (q (q (q (w 0x3440d88350fde 0x2094123801b006e 0xddc04581b10076 0x1cc4008aa70e22) (w 0x5640780f7101e 0x6c0f980551001 0x9bc03780fc8053 0x27d439980290ea6)) (q (w 0x3440d80150036 0xdc0158164802b 0x5401d88250116 0x16bc01c85888037) (w 0x2a0413289d70dce 0x203c123886b0812 0x5441a87ef0126 0x36006881b0872))) (q (q (w 0x9bc1e788ff01f9 0x9bc1fb80fc8053 0x343a98029088e 0x2094399801b0f9e) (w 0x52006c7110076 0x52006c00d009e 0x16002800d0062 0x10041f98c350bf1)) (q (w 0x8fc4d484ef0bda 0x281a006c6c510a6 0x10b42c440158092 0x316449f401b8a0e) (w 0x13bc009402b8356 0x17b424382fb11a2 0x2cbc21383fd0c5a 0xdb414784631662)))) (q (q (q (w 0x1832009c373000a 0x6430d40378aae 0x191c00080af0ca2 0x175c10d81c30242) (w 0x60028a99028a 0x208c14685870401 0x940a2800101e2 0x70c10d80c91532)) (q (w 0x212436785b1131e 0x25bc361884d0d8a 0x6002855f0d9a 0x2f341c681251489) (w 0x191c08d86510936 0x6341e281450b7a 0x16c436182891532 0x70c4ec86cd12de))) (q (q (w 0x2d4367898f0caa 0x1594362857910a6 0x1409c80a9043e 0x36c4f685c28033) (w 0x17bc08382570a0e 0x2ea401cc005078a 0x1b0c43386cf0b62 0x223442980b513b2)) (q (w 0x1410f85650d8a 0xf1401380408077 0x16c406086c5031a 0x1594367898f0caa) (w 0x2a4a013c005043e 0xb640158c0d04ce 0x1b0c43386cf0bca 0x214c4ec86cd12de))))) (q (q (q (q (w 0x1410f85650d8a 0x10603287c08057 0x12024c3470009 0x7643a8404f87c2) (w 0x29145cf40558ab6 0x7bc034821b0542 0x1b0c426835d0592 0x1202bc0050abe)) (q (w 0x8f40f240698eca 0x1943f9406f838a 0x10041df4085800a 0x23e04e81628117) (w 0x24600284ef0735 0x24e3e180670f81 0x276415e841f140d 0x31b442988f910ce))) (q (q (w 0xa5c2b086c50d86 0x3204dc0050a02 0x1b3c2f286d900ea 0x214c4ec86cb135a) (w 0x26405f400d8d8a 0x2660a785e880eb 0x8e038843f0045 0x472026c04d013d)) (q (w 0x24407d407191c2 0x140898007000a 0x3d43e040919026 0x31844b883ab013b) (w 0x8243e38967186a 0x1b0c43380710512 0x214c4ec86cb135a 0x27e00285610d8a)))) (q (q (q (w 0x3ba051c15b0009 0x1c409880a3022e 0x24404f813b000a 0x157c1ec809c813f) (w 0x27c10d82090f8e 0x14048828900e2 0x3d41f288088123 0x14048882f104e)) (q (w 0x10c38440918512 0xcc3fb82a3005e 0x1b344b780f5100a 0x14048881d0abe) (w 0x1e41888726805f 0x1c72021c00500a6 0x143e08ab90276 0x2460b0800480f3))) (q (q (w 0x1cbc39280b50071 0x4c4048813b0e26 0x1b0c144805d004a 0x214c44686cf0b62) (w 0x1e410d85610d8a 0xbc011800500e2 0x12a403f40238086 0x1f2401b80f503c2)) (q (w 0x1cb412387650276 0x10c00280230276 0x29401c87488047 0x7b42ca80250e52) (w 0xa242ae804f016a 0x223436785b11042 0x157c36186c510a6 0x23440280050436)))))) (q (q (q (q (q (w 0x207c2ab80890f8a 0x8e0178023000e 0x2cc02d8033003d 0x43f94025800a) (w 0x202c01280e70066 0xc1d9828901ea 0xfea000c0050046 0x8c1d9800101ea)) (q (w 0x8ec2454001800a 0x15742c6806904b2 0x1b0c433842908a6 0x4012c0051796) (w 0x2943a3402f893a 0x21442ca802f06c2 0x219c0e1821b0aba 0x42298bcb0d86))) (q (q (w 0xbe00280f5093a 0xbc01bc0330095 0x1407a849d0002 0x2cc02d801e805f) (w 0xbc07a80050f82 0xe601980050006 0x1fd409d86170e4d 0x2cc02d80330e8e)) (q (w 0x127400080390f86 0x3d401b802f000a 0xbe002849d0002 0x21342ea835d0be5) (w 0x1b0c28581ef022a 0x1efc2af82570592 0x10a401287c90f96 0xde0178289000a)))) (q (q (q (w 0xf8440580570fe5 0xdc00080e70006 0xcc00280f50512 0x1401783f08003) (w 0x164000403781ea 0x1fca000c005006e 0xc07a80010066 0x2b43a34001800a)) (q (w 0x1c9c02980070172 0xa242ae821b068a 0x3d400088171006 0x16540554037800a) (w 0x103455c87470e4e 0x14c00280070aba 0x200c00280370f86 0x12a000c00101ea))) (q (q (w 0x14000803301ea 0x101419583ac806f 0x8fc0a28ab50bf6 0x127c040865103ca) (w 0x2554100843309c2 0xa241318bd3173e 0x214c44685b10766 0x23e408888670d8a)) (q (w 0x1b3c4c781c30d86 0x13c10d85610d96 0x1fa01cc0050002 0x3d4222804713c2) (w 0xbc389872911ee 0x145fc813b0002 0x1b3c2d880330072 0x8c002821b0ac2))))) (q (q (q (q (w 0x8e01b80010766 0x1c7407a8ab90f81 0x8e00280230276 0x238400e80bb01c1) (w 0x4011802f0066 0x206411e80948003 0x21c100812b0102 0x1b1414481c304c6)) (q (w 0x87c2b086cf131e 0x1d2200ec0050002 0x440f87c501da 0x1b0c47c80988047) (w 0x14000821f0ac2 0x10bc2f4402f8a02 0x1584017873d0d86 0xce0028001043e))) (q (q (w 0x20bc00e81990e59 0xb4019874d0f92 0x1584367898f0046 0xc2c0028001043e) (w 0x24299804c8047 0xf244378151012e 0x20f439684251116 0xbc3a6882f003a)) (q (w 0x87c2b086c310ce 0x260118001000a 0x1f2c39e809b0f91 0x4002821f0012) (w 0x522004c1e10616 0x5c2f782c30b0e 0x124037842d084e 0xa24396806b07fe)))) (q (q (q (w 0x1b1444685b10d9a 0x263c32a86cb135a 0x410f85610d9e 0x20240508005105e) (w 0xecc017881f01d2 0xbb40028009016e 0xc403a8010802f 0x281c38e8425113e)) (q (w 0x5c3e487c51226 0x219c36288530012 0x410f85610d86 0x23a00bc30b000a) (w 0x2a04396401d888a 0x2a0404940239012 0x74011802f0e3a 0x5c47b806705ba))) (q (q (w 0x410f85610d8a 0x5e00280090766 0x5c00ec0310051 0x18a004c0090466) (w 0x14000821f00f6 0x6440440178d8a 0xbc3fd882f002e 0x87c2b080090766)) (q (w 0x1200bc0050002 0x1cf2011c0090082 0x14000821f0136 0xa600b87c90f96) (w 0x214c017c91300bd 0x410f85610d8a 0xa5a018c017000a 0x1f14222811904b2))))))) (q (q (q (q (q (q (w 0x24000821f0062 0xa400b87c9000a 0x111402288588063 0x2401880230f8a) (w 0x87c2b086c310ce 0x5c3e480050002 0xa604680178052 0x4b2018c2950009)) (q (w 0x171c2e581530116 0x201c01e801301a2 0x244c00683730036 0x195440580310182) (w 0x24144808500ca 0x1b3c2d885e5131e 0x1b0c43386c510a6 0x26b4366868312de))) (q (q (w 0x410f85610d96 0x3ca019c029000a 0x15843618867022e 0xa400b8001043e) (w 0x643a14037800a 0x127400483b30152 0x140008037002e 0x1384061874e806f)) (q (w 0x14000821f006e 0xe60988804806f 0xecc41080190fed 0xdc01c849d0012) (w 0x400b80290066 0x6600b80370262 0x1b14429802f0045 0x14000821f0ac2)))) (q (q (q (w 0xec3e040238032 0x4144873d0052 0x1f12014c0190f96 0x6401480230262) (w 0x23841074017802e 0x1a0c06b8b508033 0x159c3a286cd085e 0x87c00c808500ca)) (q (w 0x5c00480050002 0x22540ec80fc8047 0xec402402984de 0x414480190e92) (w 0xecc00b81f30412 0xfc03040198046 0xb8c0dd8279001e 0x289408f80550a86))) (q (q (w 0x238401a801101b2 0x2400080190932 0x5c01480170ab6 0x172406880128013) (w 0x410f82890bda 0x25bc36785b1000a 0x214c48986cd0d06 0x87c1e2400f8d8a)) (q (w 0x3a008c0050002 0x6c1b98813007a 0x4407487f5001a 0x17944c782890caa) (w 0x1b344b786c310ce 0x16c406086cb135a 0x410f85610d9e 0x240188817000a))))) (q (q (q (q (w 0x16c4080400d804a 0x410f85610d9e 0x74a007c009000a 0x6bc002401381d2) (w 0x15c01340178d9e 0xe8c14480170026 0x87c36785b10182 0x1da009c001000a)) (q (w 0x2bc457e8a7f07de 0x219c36288530026 0x158436589ad0d86 0x1c0028001043e) (w 0x360078009001a 0x243e1801f0009 0x1b3c2d88010801f 0x3a400780b70056))) (q (q (w 0x343e587c300da 0x87c00485610512 0x2faa006c0050002 0x5432484f10042) (w 0xf642f685ef0566 0x195406083fd024e 0x1b1414488171006 0x219c36785b1131e)) (q (w 0x158436686830d86 0x1c0738001043e 0x940028009001a 0x2400680e7000e) (w 0x240068053000a 0xe94323400f800a 0x3ac0698823062a 0x14000821f0512)))) (q (q (q (w 0x1b140c685eb0386 0x202c2d880c10022 0x39c32a800f0006 0x1584367898f001a) (w 0x14000821f0012 0x16c400680e70282 0x410f85610d9e 0x13f2006c009000a)) (q (w 0x2ac3a3400f8012 0x3c4018595081a 0x34002855d000e 0x341b180090e4e) (w 0x100c487400f8012 0x34004800500fa 0x3f2007c00f048e 0x3a4039801f04de))) (q (q (w 0x46002800f001a 0x2ac38283af0e89 0x244c2ca872502be 0x1b14429855d08a6) (w 0x87c2b086cd0d06 0x4400780030002 0x1622009c00d000a 0xa2421c8a790106)) (q (w 0xfe41cd86c310ce 0x1b1442982470b02 0x410f800f0ac2 0x2c0400e4015800a) (w 0x16041f780150e8a 0xb402883b7048e 0x158436288530fe6 0x1c0068001043e)))))) (q (q (w 0xc00880130012 0xaa003c005001e 0xbb400f80b7078a 0x16c4008880b000e) (w 0x3c00185610d9e 0x87c144800d03e6 0x580050002 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  intro h44 h52 h56 h58 h59 h62 h63 h64 h75 h76 h80 h92 h96 h108 h120
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u74 := (R (R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92) u108 108)
  have u68 := (R (R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92) u108 108)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4111,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1364 u59 59),(R u62 Z2343 62),Z3566⟩,⟨Z524,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2551,Z3761⟩,⟨(R Z934 u66 66),(R u68 Z1854 68),(R u63 (R u56 Z2811 56) 63),Z3905⟩,⟨(R u21 Z1130 21),Z2048,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z4007⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4135,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R (R Z1420 u12 12) u32 32),(R Z2380 u126 126),Z3604⟩,⟨Z656,Z1725,Z2610,Z3786⟩,⟨Z972,(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57),Z3948⟩,⟨(R u85 Z1169 85),(R u121 Z2109 121),Z3323,Z4031⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u62 Z1510 62),Z2412,Z3656⟩,⟨(R (R Z771 u75 75) u80 80),Z1765,Z2675,Z3854⟩,⟨(R u68 Z1021 68),(R u37 Z1959 37),(R u121 Z2944 121),Z3968⟩,⟨Z1235,(R (R Z2194 u44 44) u59 59),Z3430,Z4054⟩⟩,⟨⟨(R Z403 u80 80),(R u63 Z1571 63),(R (R Z2460 u44 44) u64 64),Z3713⟩,⟨(R u85 (R u65 Z873 65) 85),Z1801,(R u37 (R u21 Z2716 21) 37),Z3879⟩,⟨(R u85 Z1068 85),(R u101 Z1998 101),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3990⟩,⟨Z1299,(R u101 Z2310 101),Z3510,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4117,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1378,(R u62 Z2348 62),Z3572⟩,⟨Z530,Z1659,(R (R Z2565 u52 52) u58 58),Z3765⟩,⟨Z943,(R u37 Z1880 37),(R u63 (R u56 Z2815 56) 63),Z3909⟩,⟨(R u21 Z1141 21),Z2064,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4017⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),Z4142,(R u76 (R u68 Z172 68) 76),(R u76 (R u68 Z172 68) 76)⟩,(R Z1470 u61 61),(R u63 Z2388 63),Z3620⟩,⟨Z674,Z1729,(R Z2617 u52 52),Z3792⟩,⟨Z983,(R u37 Z1908 37),(R u121 Z2930 121),Z3952⟩,⟨Z1182,(R (R (R Z2141 u10 10) u44 44) u58 58),Z3331,Z4038⟩⟩,⟨⟨Z334,(R u62 Z1520 62),Z2421,Z3663⟩,⟨Z779,Z1773,Z2682,Z3861⟩,⟨(R u68 Z1034 68),(R u37 Z1970 37),(R u121 Z2976 121),Z3972⟩,⟨(R u57 Z1248 57),(R (R Z2218 u75 75) u108 108),Z3473,Z4058⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R u96 Z1580 96),Z2475,Z3719⟩,⟨Z896,Z1813,(R u101 (R u85 Z2745 85) 101),Z3883⟩,⟨Z1076,(R u56 Z2017 56),Z3083,Z3994⟩,⟨(R (R Z1313 u10 10) u58 58),(R u101 Z2320 101),Z3519,Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4124,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R (R Z1390 u75 75) u92 92),Z2359,Z3578⟩,⟨(R Z534 u12 12),(R u37 (R u1 Z1678 1) 37),Z2588,Z3774⟩,⟨Z954,(R u101 Z1890 101),(R (R Z2856 u120 120) u127 127),Z3915⟩,⟨Z1154,(R u57 Z2076 57),(R u63 (R (R Z3237 u59 59) u61 61) 63),Z4022⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z4149,(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,(R u85 Z1487 85),(R u63 Z2394 63),Z3641⟩,⟨(R u74 Z703 74),Z1749,Z2630,Z3828⟩,⟨Z991,(R u101 Z1932 101),(R u121 Z2934 121),Z3956⟩,⟨(R u56 Z1201 56),(R Z2164 u108 108),Z3339,Z4042⟩⟩,⟨⟨Z346,(R u96 Z1537 96),(R Z2434 u127 127),Z3680⟩,⟨(R (R Z798 u12 12) u32 32),Z1785,Z2689,Z3866⟩,⟨(R u21 Z1057 21),Z1983,(R u121 Z3027 121),Z3976⟩,⟨(R u121 Z1265 121),(R Z2222 u75 75),Z3495,Z4079⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),(R u96 Z1587 96),(R (R Z2487 u80 80) u108 108),Z3735⟩,⟨Z903,(R (R Z1839 u44 44) u52 52),(R u62 (R u56 Z2767 56) 62),Z3896⟩,⟨(R u21 Z1081 21),(R u56 Z2025 56),(R (R Z3101 u92 92) u108 108),Z3998⟩,⟨(R Z1336 u92 92),Z2330,Z3540,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4128,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1396,Z2373,Z3587⟩,⟨Z645,(R u101 (R u65 Z1704 65) 101),Z2592,Z3780⟩,⟨Z962,(R u101 Z1895 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3943⟩,⟨(R u85 Z1159 85),(R u121 Z2096 121),Z3318,Z4026⟩⟩,⟨⟨Z261,Z1496,(R u63 Z2401 63),Z3651⟩,⟨Z727,(R Z1760 u66 66),Z2643,Z3832⟩,⟨(R (R Z1012 u4 4) u52 52),(R u101 Z1938 101),(R u121 Z2938 121),Z3963⟩,⟨(R u96 Z1219 96),Z2185,Z3399,Z4047⟩⟩,⟨⟨(R Z378 u4 4),Z1553,Z2444,Z3707⟩,⟨(R u21 (R u1 Z847 1) 21),Z1796,(R Z2698 u120 120),Z3875⟩,⟨(R u85 Z1062 85),(R u101 Z1988 101),(R u121 Z3040 121),Z3983⟩,⟨(R u121 Z1277 121),(R u37 Z2287 37),Z3505,Z4083⟩⟩,⟨⟨(R u76 (R u74 Z498 74) 76),(R u96 Z1636 96),(R u121 Z2516 121),Z3756⟩,⟨Z924,(R (R (R Z1843 u4 4) u44 44) u52 52),(R u62 Z2771 62),Z3900⟩,⟨(R u85 Z1106 85),(R u56 Z2031 56),(R (R Z3155 u126 126) u127 127),Z4002⟩,⟨Z1353,(R u62 Z2339 62),Z3559,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4114,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1365 u59 59),(R u62 Z2345 62),Z3568⟩,⟨Z525,(R u96 (R Z1656 u80 80) 96),Z2560,Z3762⟩,⟨Z936,(R u68 Z1860 68),(R u56 Z2812 56),Z3906⟩,⟨(R u21 Z1131 21),Z2052,(R u62 (R (R Z3183 u58 58) u61 61) 62),Z4008⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4136,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1449 21),(R Z2381 u126 126),Z3608⟩,⟨(R Z666 u69 69),Z1726,Z2613,Z3787⟩,⟨Z979,Z1905,(R u57 Z2927 57),Z3949⟩,⟨(R u85 Z1170 85),Z2117,Z3325,Z4034⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1517,Z2413,Z3658⟩,⟨(R (R Z772 u75 75) u80 80),Z1770,Z2676,Z3858⟩,⟨Z1022,(R u37 Z1960 37),(R u121 Z2945 121),Z3969⟩,⟨(R u57 Z1239 57),(R (R Z2195 u44 44) u59 59),Z3456,Z4055⟩⟩,⟨⟨Z406,(R u63 Z1572 63),(R (R Z2461 u44 44) u64 64),Z3715⟩,⟨(R u85 (R u65 Z875 65) 85),Z1808,(R u37 (R u21 Z2719 21) 37),Z3880⟩,⟨(R u85 Z1069 85),(R u101 Z1999 101),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3991⟩,⟨(R Z1310 u58 58),(R u101 Z2311 101),Z3512,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4118,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1385,(R u62 Z2349 62),Z3574⟩,⟨Z531,(R u37 (R u1 Z1666 1) 37),(R (R Z2567 u52 52) u58 58),Z3767⟩,⟨Z944,(R u37 Z1885 37),(R u63 Z2823 63),Z3910⟩,⟨(R u21 Z1142 21),(R u57 Z2067 57),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4018⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z4143,(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,(R u85 Z1475 85),Z2389,Z3632⟩,⟨Z687,Z1732,(R (R Z2618 u52 52) u59 59),Z3823⟩,⟨Z985,(R u37 Z1910 37),(R u121 Z2931 121),Z3953⟩,⟨(R u56 Z1189 56),(R (R Z2142 u10 10) u58 58),Z3333,Z4039⟩⟩,⟨⟨Z335,(R Z1521 u32 32),Z2426,Z3665⟩,⟨Z781,Z1774,Z2683,Z3862⟩,⟨(R Z1037 u92 92),(R u37 Z1972 37),(R u121 Z2980 121),Z3973⟩,⟨(R u57 Z1251 57),(R (R Z2219 u75 75) u108 108),Z3475,Z4059⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R u96 Z1582 96),(R (R Z2483 u80 80) u108 108),Z3721⟩,⟨Z897,Z1814,(R u101 (R u85 Z2746 85) 101),Z3884⟩,⟨(R u21 Z1077 21),(R u56 Z2019 56),Z3089,Z3995⟩,⟨(R (R Z1314 u10 10) u58 58),(R u101 Z2322 101),Z3521,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4125,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1391 u75 75) u92 92),Z2366,Z3579⟩,⟨Z618,(R u101 (R u65 Z1692 65) 101),Z2589,Z3775⟩,⟨Z956,(R u101 Z1891 101),(R u56 Z2862 56),Z3940⟩,⟨(R u85 Z1156 85),(R u57 Z2080 57),(R u96 Z3309 96),Z4023⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z4151,(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,(R u85 Z1488 85),(R u63 Z2398 63),Z3644⟩,⟨(R u74 Z704 74),Z1750,Z2639,Z3829⟩,⟨Z994,(R u101 Z1933 101),(R u121 Z2935 121),Z3958⟩,⟨(R Z1203 u32 32),Z2170,Z3341,Z4043⟩⟩,⟨⟨(R Z349 u69 69),(R u96 Z1538 96),Z2435,Z3690⟩,⟨Z830,Z1787,Z2693,Z3868⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),(R u121 Z3028 121),Z3978⟩,⟨(R u121 Z1268 121),Z2276,Z3496,Z4080⟩⟩,⟨⟨(R u76 (R u74 Z489 74) 76),Z1596,Z2488,Z3737⟩,⟨Z906,(R (R Z1840 u4 4) u44 44),(R u62 (R u56 Z2768 56) 62),Z3897⟩,⟨(R u21 Z1083 21),(R u56 Z2028 56),(R (R Z3102 u92 92) u108 108),Z3999⟩,⟨Z1341,(R u62 Z2332 62),Z3543,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4130,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1398,(R Z2376 u126 126),Z3591⟩,⟨Z647,Z1712,Z2593,Z3782⟩,⟨Z967,(R u101 Z1896 101),(R (R u56 Z2883 56) u64 64),Z3944⟩,⟨(R u85 Z1166 85),(R u121 Z2100 121),Z3319,Z4027⟩⟩,⟨⟨Z262,Z1500,(R u63 Z2402 63),Z3652⟩,⟨Z730,(R Z1761 u66 66),Z2644,Z3833⟩,⟨(R (R Z1013 u4 4) u52 52),(R u101 Z1939 101),(R u121 Z2941 121),Z3964⟩,⟨(R u96 Z1222 96),Z2188,Z3424,Z4051⟩⟩,⟨⟨(R Z379 u4 4),(R u63 Z1566 63),(R (R Z2456 u44 44) u64 64),Z3708⟩,⟨(R u21 (R u1 Z849 1) 21),Z1797,(R Z2699 u120 120),Z3876⟩,⟨(R u85 Z1064 85),(R u101 Z1995 101),(R u121 Z3041 121),Z3984⟩,⟨Z1282,(R Z2299 u61 61),Z3506,Z4084⟩⟩,⟨⟨(R u76 (R u74 Z501 74) 76),(R u96 Z1641 96),Z2541,Z3758⟩,⟨Z927,(R (R (R Z1844 u4 4) u44 44) u52 52),Z2798,Z3901⟩,⟨(R u85 Z1108 85),Z2033,(R u62 Z3178 62),Z4003⟩,⟨Z1355,Z2340,Z3561,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4115,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1366 u59 59),(R u62 Z2346 62),Z3569⟩,⟨Z528,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R (R Z2562 u52 52) u58 58),Z3763⟩,⟨Z941,(R u68 Z1863 68),(R u56 Z2813 56),Z3907⟩,⟨(R u21 Z1133 21),Z2055,(R (R u62 (R Z3184 u58 58) 62) u64 64),Z4011⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4138,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1452 21),Z2382,Z3610⟩,⟨(R Z669 u69 69),Z1727,(R (R Z2615 u52 52) u59 59),Z3789⟩,⟨Z980,(R u37 Z1906 37),(R u57 Z2928 57),Z3950⟩,⟨(R u85 Z1171 85),(R (R Z2138 u44 44) u58 58),Z3327,Z4036⟩⟩,⟨⟨(R Z326 u5 5),(R u62 Z1518 62),Z2415,Z3660⟩,⟨(R (R Z773 u75 75) u80 80),Z1771,Z2677,Z3859⟩,⟨(R u68 Z1025 68),(R u37 Z1961 37),(R u121 Z2974 121),Z3970⟩,⟨(R u57 Z1242 57),(R Z2196 u59 59),Z3458,Z4056⟩⟩,⟨⟨(R u1 Z420 1),(R u63 Z1573 63),Z2464,Z3716⟩,⟨Z883,Z1809,(R u101 (R u85 Z2736 85) 101),Z3881⟩,⟨(R u85 Z1073 85),Z2011,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3992⟩,⟨(R (R Z1311 u10 10) u58 58),(R u101 Z2313 101),Z3515,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4119,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1388 u75 75) u92 92),Z2351,Z3575⟩,⟨Z532,(R u37 (R u1 Z1672 1) 37),Z2577,Z3769⟩,⟨Z945,(R u37 (R Z1888 u5 5) 37),(R u63 Z2824 63),Z3911⟩,⟨(R u21 Z1143 21),(R u57 Z2070 57),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4020⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z4145,(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,(R u85 Z1481 85),(R u63 Z2390 63),Z3635⟩,⟨(R Z694 u10 10),Z1735,(R (R Z2619 u52 52) u59 59),Z3826⟩,⟨Z989,(R u37 Z1911 37),(R u121 Z2932 121),Z3954⟩,⟨(R u56 Z1195 56),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3335,Z4040⟩⟩,⟨⟨Z343,(R u96 Z1527 96),(R Z2429 u127 127),Z3668⟩,⟨Z786,Z1775,Z2687,Z3863⟩,⟨(R u21 Z1044 21),(R u37 Z1973 37),(R u121 Z2981 121),Z3974⟩,⟨(R u57 Z1254 57),(R (R Z2220 u75 75) u108 108),Z3488,Z4060⟩⟩,⟨⟨(R u65 Z450 65),(R u96 Z1584 96),(R (R Z2484 u80 80) u108 108),Z3722⟩,⟨Z898,Z1818,Z2753,Z3885⟩,⟨(R u21 Z1078 21),Z2022,(R Z3099 u108 108),Z3996⟩,⟨(R u74 Z1331 74),Z2325,Z3524,Z4094⟩⟩⟩,⟨⟨⟨⟨Z88,Z4126,Z88,Z88⟩,(R (R Z1392 u75 75) u92 92),Z2368,Z3583⟩,⟨Z621,(R u101 (R u65 Z1698 65) 101),Z2590,Z3776⟩,⟨Z957,(R u101 Z1892 101),(R u56 Z2863 56),Z3941⟩,⟨(R u85 Z1157 85),Z2086,(R (R (R Z3311 u120 120) u126 126) u127 127),Z4024⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z4156,(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,(R u85 Z1490 85),(R u63 Z2399 63),Z3645⟩,⟨(R Z721 u80 80),Z1752,Z2641,Z3830⟩,⟨Z1000,(R u101 Z1934 101),(R u121 Z2936 121),Z3961⟩,⟨(R u96 Z1213 96),Z2181,Z3390,Z4044⟩⟩,⟨⟨(R Z352 u69 69),(R u96 Z1540 96),Z2437,Z3701⟩,⟨(R u21 (R u1 Z836 1) 21),Z1788,(R Z2696 u120 120),Z3873⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),(R u121 Z3029 121),Z3981⟩,⟨(R u121 Z1271 121),(R u37 Z2278 37),Z3500,Z4081⟩⟩,⟨⟨(R u74 Z492 74),(R Z1605 u127 127),(R u57 Z2490 57),Z3742⟩,⟨Z908,(R (R Z1841 u4 4) u52 52),(R u56 Z2769 56),Z3898⟩,⟨(R u21 Z1085 21),Z2029,(R (R Z3103 u92 92) u108 108),Z4000⟩,⟨Z1346,(R u62 Z2335 62),Z3545,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4133,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1403,(R Z2378 u126 126),Z3598⟩,⟨Z648,Z1723,Z2594,Z3783⟩,⟨Z970,(R u101 Z1898 101),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3945⟩,⟨(R u85 Z1167 85),(R u121 Z2102 121),Z3321,Z4028⟩⟩,⟨⟨Z288,Z1506,Z2404,Z3653⟩,⟨Z736,(R Z1762 u66 66),Z2645,Z3835⟩,⟨(R (R Z1014 u4 4) u52 52),Z1957,(R u121 Z2942 121),Z3965⟩,⟨(R u96 Z1225 96),(R (R Z2191 u44 44) u59 59),Z3425,Z4052⟩⟩,⟨⟨(R u68 Z385 68),(R u63 Z1569 63),(R (R Z2458 u44 44) u64 64),Z3710⟩,⟨(R u85 (R u65 Z862 65) 85),Z1799,Z2700,Z3877⟩,⟨(R u85 Z1065 85),(R u101 Z1996 101),Z3052,Z3985⟩,⟨Z1288,(R u101 Z2304 101),Z3508,Z4085⟩⟩,⟨⟨(R u74 Z504 74),(R u96 Z1647 96),Z2547,Z3759⟩,⟨(R Z930 u66 66),Z1845,(R (R Z2803 u120 120) u126 126),Z3902⟩,⟨(R u85 Z1109 85),Z2042,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z4004⟩,⟨Z1358,(R u62 Z2341 62),Z3563,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1367 u59 59),Z2347,Z3570⟩,⟨Z529,(R u96 (R (R Z1658 u80 80) u92 92) 96),(R (R Z2563 u52 52) u58 58),Z3764⟩,⟨Z942,(R Z1865 u108 108),(R u63 (R u56 Z2814 56) 63),Z3908⟩,⟨(R u21 Z1140 21),(R Z2060 u120 120),(R u63 Z3231 63),Z4012⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4141,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1458 21),(R u63 Z2385 63),Z3613⟩,⟨Z671,Z1728,(R (R Z2616 u52 52) u59 59),Z3791⟩,⟨Z982,(R u37 Z1907 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3951⟩,⟨Z1180,(R (R (R Z2140 u10 10) u44 44) u58 58),Z3328,Z4037⟩⟩,⟨⟨Z331,(R u62 Z1519 62),Z2417,Z3661⟩,⟨(R (R Z775 u75 75) u80 80),Z1772,Z2681,Z3860⟩,⟨Z1028,(R u37 Z1969 37),(R u121 Z2975 121),Z3971⟩,⟨(R u57 Z1245 57),(R Z2217 u108 108),Z3470,Z4057⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z1574 u32 32),Z2469,Z3718⟩,⟨Z894,Z1811,(R u101 (R u85 Z2742 85) 101),Z3882⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2016,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3993⟩,⟨(R (R Z1312 u10 10) u58 58),(R u101 Z2317 101),Z3517,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4121,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1389 u92 92),Z2356,Z3577⟩,⟨(R Z533 u12 12),(R u37 (R u1 Z1677 1) 37),Z2583,Z3773⟩,⟨Z946,(R u101 Z1889 101),(R (R Z2853 u120 120) u127 127),Z3913⟩,⟨(R u21 Z1144 21),(R u57 Z2074 57),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4021⟩⟩,⟨⟨⟨(R u76 (R u68 Z184 68) 76),Z4148,(R u76 (R u68 Z184 68) 76),(R u76 (R u68 Z184 68) 76)⟩,(R u85 Z1482 85),(R u63 Z2392 63),Z3639⟩,⟨(R Z697 u10 10),Z1737,Z2629,Z3827⟩,⟨Z990,(R u37 Z1913 37),(R u121 Z2933 121),Z3955⟩,⟨(R u56 Z1198 56),(R u74 Z2161 74),Z3337,Z4041⟩⟩,⟨⟨Z344,(R u96 Z1529 96),(R Z2432 u127 127),Z3670⟩,⟨Z792,Z1782,Z2688,Z3864⟩,⟨(R u21 Z1052 21),(R u37 Z1974 37),(R u121 Z2982 121),Z3975⟩,⟨Z1256,(R (R Z2221 u75 75) u108 108),Z3491,Z4062⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),(R u96 Z1585 96),(R (R Z2486 u80 80) u108 108),Z3724⟩,⟨Z899,Z1819,(R u62 (R u56 Z2764 56) 62),Z3886⟩,⟨(R u21 Z1080 21),(R u56 Z2023 56),(R Z3100 u92 92),Z3997⟩,⟨(R u74 Z1333 74),Z2329,Z3525,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4127,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1393 u75 75),Z2370,Z3586⟩,⟨Z622,(R u101 (R u65 Z1703 65) 101),Z2591,Z3778⟩,⟨Z959,(R u101 Z1894 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3942⟩,⟨(R u85 Z1158 85),(R u121 Z2093 121),Z3317,Z4025⟩⟩,⟨⟨⟨Z247,Z4157,Z247,Z247⟩,(R u85 Z1493 85),Z2400,Z3649⟩,⟨Z724,Z1755,Z2642,Z3831⟩,⟨(R Z1011 u52 52),(R u101 Z1937 101),(R u121 Z2937 121),Z3962⟩,⟨(R u96 Z1216 96),Z2183,Z3392,Z4045⟩⟩,⟨⟨Z353,(R Z1551 u126 126),Z2439,Z3703⟩,⟨(R u21 (R u1 Z842 1) 21),Z1791,Z2697,Z3874⟩,⟨(R u85 Z1061 85),(R u101 Z1987 101),(R u121 Z3039 121),Z3982⟩,⟨(R u121 Z1274 121),(R u37 Z2281 37),Z3501,Z4082⟩⟩,⟨⟨(R u76 (R u74 Z497 74) 76),(R u96 Z1634 96),Z2511,Z3752⟩,⟨Z920,(R (R (R Z1842 u4 4) u44 44) u52 52),(R u62 Z2770 62),Z3899⟩,⟨(R u85 Z1103 85),(R u56 Z2030 56),(R (R Z3104 u92 92) u108 108),Z4001⟩,⟨Z1347,Z2336,Z3546,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4134,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1409,(R Z2379 u126 126),Z3601⟩,⟨Z651,Z1724,Z2607,Z3784⟩,⟨Z971,(R u101 Z1901 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3947⟩,⟨(R u85 Z1168 85),(R u121 Z2106 121),Z3322,Z4029⟩⟩,⟨⟨Z289,(R u62 Z1507 62),Z2409,Z3654⟩,⟨Z766,(R Z1763 u66 66),Z2646,Z3840⟩,⟨(R (R Z1015 u4 4) u52 52),Z1958,(R u121 Z2943 121),Z3967⟩,⟨(R Z1231 u120 120),(R (R Z2193 u44 44) u59 59),Z3427,Z4053⟩⟩,⟨⟨(R u68 Z398 68),Z1570,(R Z2459 u64 64),Z3712⟩,⟨(R u85 (R u65 Z868 65) 85),Z1800,(R u37 (R u21 Z2710 21) 37),Z3878⟩,⟨(R u85 Z1066 85),(R u101 Z1997 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3986⟩,⟨Z1293,(R u101 Z2307 101),Z3509,Z4086⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2548,Z3760⟩,⟨(R Z932 u66 66),Z1850,Z2806,Z3904⟩,⟨Z1128,Z2046,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z4006⟩,⟨(R Z1363 u59 59),Z2342,Z3564,Z4109⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
